import Gln.AnabelianGeometry.ReciprocityLaw.Local.CuspsStatement
import Gln.AnabelianGeometry.ReciprocityLaw.Local.GeometricField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local.Ascent
open AbsoluteGrothendieck.ResiduesAndForms.C Function
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (InAll IsCompatiblePrimitiveRootSystem₃ NuA IsQuotE)
open scoped Pointwise

theorem exists_action {L Ω N X : Type} [Field L] [Field Ω] [Algebra L Ω] [Field N] [Group X]
    (u : N →+* Ω) (q : (Ω ≃ₐ[L] Ω) →* X) (hq : Surjective q)
    (h : ∀ z, (∃ w, u w = z) ↔ ∀ s, q s = 1 → s z = z) :
    ∃ Φ : X →* RingAut N, ∀ s z, u (Φ (q s) z) = s (u z) := by
  have stable (s : Ω ≃ₐ[L] Ω) (z) : ∃ w, u w = s (u z) := (h _).2 fun t ht =>
    s.symm_apply_eq.1 ((h _).1 ⟨z, rfl⟩ (s⁻¹ * t * s) (by simp [ht]))
  choose f hf using stable
  let g (s : Ω ≃ₐ[L] Ω) : RingAut N :=
    { toFun := f s
      invFun := f s⁻¹
      left_inv := fun z => u.injective (by rw [hf, hf]; exact s.symm_apply_apply _)
      right_inv := fun z => u.injective (by rw [hf, hf]; exact s.apply_symm_apply _)
      map_mul' := fun x y => u.injective (by simp only [map_mul, hf])
      map_add' := fun x y => u.injective (by simp only [map_add, hf]) }
  let ψ : (Ω ≃ₐ[L] Ω) →* RingAut N := .mk' g fun s t => RingEquiv.ext fun z => u.injective <|
    (hf (s * t) z).trans ((hf s (f t z)).trans (congrArg s (hf t z))).symm
  have e := q.liftOfRightInverse_comp_apply _ (rightInverse_surjInv hq)
    ⟨ψ, fun s hs => RingEquiv.ext fun z => u.injective ((hf s z).trans ((h _).1 ⟨z, rfl⟩ s hs))⟩
  exact ⟨_, fun s z => by rw [e]; exact hf s z⟩

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [CharZero L] {Γ : Subgroup (padicAbsGaloisGroup p)}
  {F E : Type} [Group F] [TopologicalSpace F] [T2Space F] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] {ι : F →* E} {π : E →* Γ} {n : ℕ}
  {x : Fin n → F}

theorem isQuotE_of {C : FieldCurve L} {θ : Qb p →+* C.Ω} {M : Type} [Field M] [CharZero M]
    [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M]
    [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (D : GeometricField C θ M) (hι : Injective ι)
    (hπ : Surjective π) {f : (C.Ω ≃ₐ[C.F] C.Ω) →* E} (hfc : Continuous f) (hfs : Surjective f)
    (hθ : ∀ s c, θ ((π (f s)).1 c) = s (θ c)) (hone : ∀ s, π (f s) = 1 ↔ ∃ δ, D.r δ = s)
    {ρ : GaM M →* F} (hρc : Continuous ρ) (hρs : Surjective ρ) (hρ : ∀ δ, ι (ρ δ) = f (D.r δ))
    (hker : ∀ γ, ρ γ = 1 ↔ InAll D.S γ) {P : Fin n → Res.Place (Qb p) M} (hP : Injective P)
    (hS : ∀ V, V ∈ D.S ↔ ∃ i, P i = V) {ε : ℕ+ → Qb p} (hε : IsCompatiblePrimitiveRootSystem₃ ε)
    (hx : ∀ i, ∃ γ, NuA ε (P i) γ ∧ IsConj (ρ γ) (x i))
    (rational : ∀ (s : C.Ω ≃ₐ[C.F] C.Ω) i (z z' : M),
      D.e (algebraMap M _ z') = s (D.e (algebraMap M _ z)) → (z ∈ (P i).1 ↔ z' ∈ (P i).1)) :
    IsQuotE p ι π x (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen (Qb p) M) True := by
  let N := AbsoluteGrothendieck.CrossedProductExtension.Fx ρ
  let u : M →+* C.Ω := D.e.toRingHom.comp (algebraMap M _)
  let v : N →+* C.Ω := D.e.toRingHom.comp (algebraMap N _)
  have fixed (δ z) : D.r δ (D.e z) = D.e z ↔ δ z = z := by rw [D.apply, D.e.injective.eq_iff]
  have one (δ) : f (D.r δ) = 1 ↔ ρ δ = 1 := by rw [← hρ, map_eq_one_iff ι hι]
  obtain ⟨a, ha⟩ : ∃ a : Γ →* RingAut M, ∀ s z, u (a (π (f s)) z) = s (u z) := by
    refine exists_action u (π.comp f) (hπ.comp hfs) fun z => ⟨?_, fun h => ?_⟩
    · rintro ⟨w, rfl⟩ s hs
      obtain ⟨δ, rfl⟩ := (hone s).1 hs
      exact (fixed δ _).2 (δ.commutes w)
    · obtain ⟨z, rfl⟩ := D.e.surjective z
      obtain ⟨w, hw⟩ := Weights.CurvePlace.mem_range_of_fixed M (x := z) fun δ =>
        (fixed δ z).1 (h _ ((hone _).2 ⟨δ, rfl⟩))
      exact ⟨w, congrArg D.e hw⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E →* RingAut N, ∀ s z, v (Φ (f s) z) = s (v z) := by
    refine exists_action v f hfs fun z => ⟨?_, fun h => ?_⟩
    · rintro ⟨w, rfl⟩ s hs
      obtain ⟨δ, rfl⟩ := (hone s).1 (by rw [hs, map_one])
      exact (fixed δ _).2 (w.2 ⟨δ, (one δ).1 hs⟩)
    · obtain ⟨z, rfl⟩ := D.e.surjective z
      exact ⟨⟨z, fun δ => (fixed δ.1 z).1 (h _ ((one _).2 δ.2))⟩, rfl⟩
  have isOpen (z : N) : IsOpen {e : E | Φ e z = z} := by
    have : f ⁻¹' {e : E | Φ e z = z} = {s | s (v z) = v z} :=
      Set.ext fun s => v.injective.eq_iff.symm.trans (Eq.congr_left (hΦ s z))
    rw [← (hfc.isClosedMap.isQuotientMap hfc hfs).isOpen_preimage, this]
    exact stabilizer_isOpen_of_isIntegral (K := C.F) (v z)
  have hΦa : ∀ e z, Φ e (algebraMap M N z) = algebraMap M N (a (π e) z) :=
    hfs.forall.2 fun s z => v.injective ((hΦ s _).trans (ha s z).symm)
  have hΦρ (δ : GaM M) (z : N) : ((Φ (ι (ρ δ)) z : N) : AlgebraicClosure M) = δ z := by
    rw [hρ]
    exact D.e.injective ((hΦ _ z).trans (D.apply δ z))
  have hac : ∀ (σ : Γ) c, a σ (algebraMap (Qb p) M c) = algebraMap (Qb p) M (σ.1 c) :=
    (hπ.comp hfs).forall.2 fun s c => u.injective <| (ha s _).trans <|
      (congrArg s (D.constants c)).trans ((D.constants _).trans (hθ s c)).symm
  refine ⟨M, _, _, ‹_›, _, ‹_›, P, D.S, ρ, a, ε, Φ, ⟨rfl, hP, hS, hρc, hρs, fun γ => (hker γ).2,
    (hπ.comp hfs).forall.2 fun s => ⟨hac _, fun i z => rational s i _ _ (ha s z)⟩,
    (injective_iff_map_eq_one Φ).2 fun e he => ?_, isOpen, hΦρ, hΦa,
    fun T hT => AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections.exists_eq_aut_of_fixes_fixedField Φ isOpen T fun z hz => ?_, hε, hx⟩,
    fun _ _ _ _ _ _ h γ => h γ ((hker _).1 γ.2), fun _ γ => (hker γ).1⟩
  · have hz (z : N) : Φ e z = z := DFunLike.congr_fun he z
    obtain ⟨s, rfl⟩ := hfs e
    obtain ⟨δ, rfl⟩ := (hone s).1 <| Subtype.ext <| AlgEquiv.ext fun c =>
      (algebraMap (Qb p) M).injective <| (hac _ c).symm.trans <|
        (algebraMap M N).injective ((hΦa _ _).symm.trans (hz _))
    rw [← hρ] at hz
    exact (one δ).2 <|
      (InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.ker, isClosed_eq hρc continuous_const⟩).le <|
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z h =>
        (hΦρ δ ⟨z, h⟩).symm.trans (congrArg Subtype.val (hz _))
  · obtain ⟨y, hy⟩ := Weights.CurvePlace.mem_range_of_fixed M (x := z.1) fun δ =>
      (hΦρ δ z).symm.trans (congrArg Subtype.val (hz _))
    obtain rfl : algebraMap M N y = z := Subtype.ext hy
    exact hT y (hπ.forall.2 fun e => (algebraMap M N).injective ((hΦa e y).symm.trans (hz e)))

theorem inertia_smul {k : Type} [Field k] (C : FieldCurve k) (s : C.Ω ≃ₐ[C.F] C.Ω)
    (W : ValuationSubring C.Ω) : C.inertia (s • W) = (fun t => s * t * s⁻¹) '' C.inertia W := by
  ext t
  rw [C.mem_inertia_smul]
  refine ⟨fun h => ⟨_, h, by simp [mul_assoc]⟩, ?_⟩
  rintro ⟨t, h, rfl⟩
  simpa [mul_assoc] using h

theorem model_surjective {Y : Extension L} (Z : Y.Model L) :
    (∀ z, IsAlgebraic L z ↔ ∃ c, Z.θ c = z) ∧ Surjective Z.f := by
  refine ⟨fun z => ?_, fun e => ?_⟩
  · let _ : Algebra (AlgebraicClosure L) Z.C.Ω := Z.θ.toAlgebra
    have : IsScalarTower L (AlgebraicClosure L) Z.C.Ω :=
      .of_algebraMap_eq fun c => (Z.θ_algebraMap c).symm
    exact Weights.CurvePlace.isAlgebraic_iff_mem_range L (AlgebraicClosure L)
  · obtain ⟨s, hs⟩ := Z.C.exists_lift ⟨Z.θ, Z.θ_algebraMap⟩ (Y.proj e)
    have h : Y.proj e = Y.proj (Z.f s) :=
      AlgEquiv.ext fun y => Z.θ.injective ((hs y).trans (Z.proj_apply s y).symm)
    obtain ⟨t, -, ht⟩ := Z.map.ge (Y.proj.eq_iff.1 h)
    exact ⟨s * t, by rw [map_mul, ht, mul_inv_cancel_left]⟩

theorem image_procyclicClosure {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (f : G →* H)
    (hf : Continuous f) (y : G) : f '' procyclicClosure y = procyclicClosure (f y) :=
  Layers.Riemann.image_closure_zpowers f hf y

theorem curveAscends_of (cusps : CuspsOfPresentation p) : CurveAscends p := by
  intro hp L _ Y Γ F E _ _ _ _ _ _ _ _ _ _ _ _ ι π g n a b c x m hgn habc hxc keep Z
  have : CharZero L := (m.θ.toRingHom.comp (algebraMap L _)).charZero
  obtain ⟨halg, hsurj⟩ := model_surjective Z
  obtain ⟨θ, hθ⟩ : ∃ θ : Qb p →+* Z.C.Ω, ∀ z, θ (m.θ z) = Z.θ z :=
    ⟨Z.θ.comp m.θ.symm.toRingHom, fun z => congrArg Z.θ (m.θ.symm_apply_apply z)⟩
  replace halg (z) : IsAlgebraic L z ↔ ∃ c, θ c = z := by
    simp only [halg, m.θ.surjective.exists, hθ]
  obtain ⟨f, hfc, hfs, hf⟩ : ∃ f : (Z.C.Ω ≃ₐ[Z.C.F] Z.C.Ω) →* E, Continuous f ∧ Surjective f ∧
      ∀ s, m.j (f s) = Z.f s :=
    ⟨m.j.symm.toMonoidHom.comp Z.f, m.j.symm.continuous.comp Z.continuous,
      m.j.symm.surjective.comp hsurj, fun _ => m.j.apply_symm_apply _⟩
  have hact (s) : ∀ c, θ ((π (f s)).1 c) = s (θ c) := m.θ.surjective.forall.2 fun z => by
    rw [← m.apply, hθ, hθ, hf, Z.proj_apply]
  obtain ⟨M, _, _, _, _, _, ⟨D⟩⟩ := exists_geometricField Z.C θ halg
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have hone (s) : π (f s) = 1 ↔ ∃ δ, D.r δ = s := by
    rw [← D.mem_geometric, Z.C.mem_geometric]
    refine ⟨fun h z hz => ?_, fun h => Subtype.ext (AlgEquiv.ext fun c =>
      θ.injective ((hact s c).trans (h _ ((halg _).2 ⟨c, rfl⟩))))⟩
    obtain ⟨c, rfl⟩ := (halg z).1 hz
    exact (hact s c).symm.trans (congrArg (fun σ : Γ => θ (σ.1 c)) h)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : GaM M →* F, ∀ δ, ι (ρ δ) = f (D.r δ) := by
    choose ρ hρ using fun δ => MonoidHom.mem_range.1 (m.range.ge ((hone _).2 ⟨δ, rfl⟩))
    exact ⟨.mk' ρ fun γ δ => m.injective (by simp only [map_mul, hρ]), hρ⟩
  have hρc : Continuous ρ := (m.continuous_ι.isClosedEmbedding m.injective).continuous_iff.2
    ((hfc.comp D.continuous).congr fun δ => (hρ δ).symm)
  have hρs : Surjective ρ := fun y => by
    obtain ⟨s, hs⟩ := hfs (ι y)
    obtain ⟨δ, rfl⟩ := (hone s).1 (m.range.le ⟨y, hs.symm⟩)
    exact ⟨δ, m.injective ((hρ δ).trans hs)⟩
  have hker (γ) : ρ γ = 1 ↔ InAll D.S γ := by
    rw [← D.mem_kernel, ← Z.ker, ← map_eq_one_iff ι m.injective, hρ,
      ← map_eq_one_iff m.j m.j.injective, hf]
    exact (and_iff_left ((D.mem_geometric _).2 ⟨γ, rfl⟩)).symm
  have inE {W : ValuationSubring Z.C.Ω} {V : Res.Place (Qb p) M}
      (h : (W.comap D.e.toRingHom).comap (algebraMap M _) = V.1) (y : F) :
      ρ '' {γ | Ine V (W.comap D.e.toRingHom) γ} = procyclicClosure y ↔
        f '' Z.C.inertia W = procyclicClosure (ι y) := by
    rw [← Set.image_eq_image m.injective, image_procyclicClosure ι m.continuous_ι, ← D.image_inertia h]
    simp only [Set.image_image, hρ]
  have inY (W) (e : E) :
      f '' Z.C.inertia W = procyclicClosure e ↔ Z.f '' Z.C.inertia W = procyclicClosure (m.j e) := by
    have : m.j '' procyclicClosure e = procyclicClosure (m.j e) := image_procyclicClosure m.j.toMonoidHom m.j.continuous e
    rw [← Set.image_eq_image m.j.injective, this]
    simp only [Set.image_image, hf]
  have groups := m.cuspGroups.symm.trans Z.cuspGroups
  have place (i d) : ∃ V ∈ D.S, ∃ W : ValuationSubring Z.C.Ω,
      (W.comap D.e.toRingHom).comap (algebraMap M _) = V.1 ∧
        f '' Z.C.inertia W = procyclicClosure (ι (d * x i * d⁻¹)) := by
    obtain ⟨W, hW, hc, h⟩ := groups.le ⟨i, d, rfl⟩
    obtain ⟨V, hV⟩ := (D.mem_places W).1 hW
    exact ⟨V, (D.mem_S W V hV).2 hc, W, hV, (inY _ _).2 h.symm⟩
  obtain ⟨hg, P, ε, hP, hS, hε, hx, unique⟩ :=
    cusps hp M F D.S ρ g n a b c x hρc hρs hker hgn habc hxc fun I => by
      constructor
      · rintro ⟨V, hV, O, hO, rfl⟩
        obtain ⟨W, rfl⟩ := D.exists_comap O
        obtain ⟨i, d, h⟩ := (Set.ext_iff.1 groups ((Z.C.inertiaGroup W).map Z.f)).2
          ⟨W, (D.mem_places W).2 ⟨V, hO⟩, (D.mem_S W V hO).1 hV, rfl⟩
        exact ⟨i, d, (inE hO _).2 ((inY _ _).2 (congrArg SetLike.coe h))⟩
      · rintro ⟨i, d, rfl⟩
        obtain ⟨V, hV, W, hW, h⟩ := place i d
        exact ⟨V, hV, _, hW, ((inE hW _).2 h).symm⟩
  rw [← hg]
  refine isQuotE_of D m.injective m.surjective hfc hfs hact hone hρc hρs hρ hker hP hS hε hx
    fun s i z z' hz => ?_
  obtain ⟨V, hV, W, hW, h⟩ := place i 1
  obtain rfl := unique V hV _ i 1 hW ((inE hW _).2 h)
  rw [one_mul, inv_one, mul_one] at h
  obtain ⟨V', hW'⟩ := (D.mem_places _).1 (Z.C.smul_mem_places ((D.mem_places W).2 ⟨_, hW⟩) s)
  obtain ⟨d, hd⟩ := keep (f s) i
  have conj : (fun e => f s * e * (f s)⁻¹) '' procyclicClosure (ι (x i)) =
      procyclicClosure (f s * ι (x i) * (f s)⁻¹) :=
    image_procyclicClosure (MulAut.conj (f s)).toMonoidHom (IsTopologicalGroup.continuous_conj _) _
  obtain rfl : V' = P i := by
    refine unique V' ((D.mem_S _ _ hW').2 ?_) _ i d hW' ((inE hW' _).2 ?_)
    · rw [Z.C.comap_smul]
      exact (D.mem_S _ _ hW).1 hV
    · rw [← hd, ← conj, ← h, inertia_smul]
      simp only [Set.image_image, map_mul, map_inv]
  have key : D.e (algebraMap M _ z) ∈ W ↔ D.e (algebraMap M _ z') ∈ s • W := by
    rw [hz]
    exact (ValuationSubring.smul_mem_pointwise_smul_iff (g := s)).symm
  exact (SetLike.ext_iff.1 hW z).symm.trans (key.trans (SetLike.ext_iff.1 hW' z'))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local.Ascent
