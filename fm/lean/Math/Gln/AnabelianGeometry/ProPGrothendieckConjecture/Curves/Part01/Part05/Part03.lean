import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Module
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.M (ciF)
variable {p : ℕ} [Fact p.Prime] {K κ Ω E Q : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group E] [Group Q]
section
variable {M : IntermediateField (Qb p) Ω} (ι : κ →+* Qb p) (h : Ge M →* Q) (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ))
def actsAsExtensionElement (γ : RingAut Ω) (e : E) : Prop := ExtendsImageOnConstants ι π γ e ∧ ActsByRelation h γ fun y z => j z = e * j y * e⁻¹
variable {ι h j π}
theorem actsAsExtensionElement_mul {γ γ' e e'} (a : actsAsExtensionElement ι h j π γ e) (b : actsAsExtensionElement ι h j π γ' e') : actsAsExtensionElement ι h j π (γ * γ') (e * e') := by
  obtain ⟨⟨g, c, d⟩, a⟩ := a
  obtain ⟨⟨g', c', d'⟩, b⟩ := b
  refine ⟨⟨g * g', fun z => (congrArg γ (c' z)).trans (c _), fun z => by rw [map_mul, AlgEquiv.mul_apply, d, d']; rfl⟩, fun u => ?_⟩
  obtain ⟨v, v1, v2⟩ := b u
  obtain ⟨w, w1, w2⟩ := a v
  exact ⟨w, fun z => (w1 _).trans (congrArg γ (v1 z)), by simp only [w2, v2, mul_inv_rev, mul_assoc]⟩
variable (ji : Function.Injective j) (pk : π.ker = j.range) (zc : ∀ c : Q, (∀ s, s * c = c * s) → c = 1)
include pk
theorem actsAsExtensionElement_galois (u : Ge M) : actsAsExtensionElement ι h j π u.1.toRingEquiv (j (h u)) :=
  ⟨⟨1, fun c => (mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_algebraMap c), fun y => by rw [show π (j (h u)) = 1 from pk.ge ⟨_, rfl⟩]; rfl⟩,
    fun v => ⟨u * v * u⁻¹, fun z => congrArg (fun w => u.1 (v.1 w)) (u.1.symm_apply_apply z), by simp⟩⟩
include ji zc
theorem injective_projection_prod_conj : Function.Injective fun e => (π e, fun y => e * j y * e⁻¹) := fun e e' o => by
  obtain ⟨c, w⟩ := pk.le (π.eq_iff.1 (congrArg Prod.fst o))
  rw [zc c fun s => ji (by
    have : e * j s * e⁻¹ = e' * j s * e'⁻¹ := congrFun (congrArg Prod.snd o) s
    rw [map_mul, map_mul, w, mul_assoc, mul_inv_eq_iff_eq_mul.1 this]
    group), map_one] at w
  exact (inv_mul_eq_one.1 w.symm).symm
theorem actsAsExtensionElement_unique (hs : Function.Surjective h) {γ e e'} (a : actsAsExtensionElement ι h j π γ e) (b : actsAsExtensionElement ι h j π γ e') : e = e' := by
  obtain ⟨⟨g, c, d⟩, a⟩ := a
  obtain ⟨⟨g', c', d'⟩, b⟩ := b
  refine injective_projection_prod_conj ji pk zc (Prod.ext (AlgEquiv.ext fun y => ι.injective ((algebraMap _ Ω).injective (by rw [d, d', ← c, c']))) (funext (hs.forall.2 fun u => ?_)))
  obtain ⟨v, v1, v2⟩ := b u
  obtain ⟨w, w1, w2⟩ := a u
  obtain rfl : v = w := Subtype.ext (AlgEquiv.ext (γ.surjective.forall.2 fun z => (v1 z).trans (w1 z).symm))
  exact w2.symm.trans v2
end
variable [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem exists_action_openSubgroup_preserving_character {R : Type} [Monoid R] (J : Set Q) (O : OpenSubgroup Q) (ψ : O.toSubgroup →* R) : ∃ (Δ : Subgroup (MulAut Q)) (c : Δ →* MulAut O.toSubgroup),
    (∀ α, α ∈ Δ ↔ (Continuous α ∧ ∀ y, α y ∈ J ↔ y ∈ J) ∧ ∀ x : O.toSubgroup, ∃ y : O.toSubgroup, y.1 = α x ∧ ψ y = ψ x) ∧ (∀ α y, (c α y).1 = α.1 y) ∧ ∀ α x, ψ (c α x) = ψ x := by
  have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let Δ : Subgroup (MulAut Q) :=
    { carrier := {α | (Continuous α ∧ ∀ y, α y ∈ J ↔ y ∈ J) ∧ ∀ x : O.toSubgroup, ∃ y : O.toSubgroup, y.1 = α x ∧ ψ y = ψ x}
      one_mem' := ⟨⟨continuous_id, fun _ => .rfl⟩, fun x => ⟨x, rfl, rfl⟩⟩
      mul_mem' := fun {α β} u v => ⟨⟨u.1.1.comp v.1.1, fun y => (u.1.2 _).trans (v.1.2 y)⟩, fun x => by
        obtain ⟨y, e, f⟩ := v.2 x
        obtain ⟨z, e', f'⟩ := u.2 y
        exact ⟨z, by rw [e', e]; rfl, f'.trans f⟩⟩
      inv_mem' := fun {α} u => ⟨⟨Continuous.continuous_symm_of_equiv_compact_to_t2 (f := α.toEquiv) u.1.1, fun y => (u.1.2 _).symm.trans (by simp)⟩, fun x => by
        have m := AbsoluteGenusZero.mulAut_inv_mem_of_finiteIndex O.toSubgroup α (fun z m => by obtain ⟨y, e, -⟩ := u.2 ⟨z, m⟩; exact e ▸ y.2) x.2
        obtain ⟨y, e, f⟩ := u.2 ⟨_, m⟩
        obtain rfl : y = x := Subtype.ext (by simpa using e)
        exact ⟨⟨_, m⟩, rfl, f.symm⟩⟩ }
  obtain ⟨c, hc⟩ := l1_res (.id _) O.toSubgroup Δ fun α u z m => by obtain ⟨y, e, -⟩ := u.2 ⟨z, m⟩; exact (show y.1 = α z from e) ▸ y.2
  replace hc : ∀ α y, (c α y).1 = α.1 y := hc
  exact ⟨Δ, c, fun _ => .rfl, hc, fun α x => by obtain ⟨y, e, f⟩ := α.2.2 x; rwa [show c α x = y from Subtype.ext ((hc _ _).trans e.symm)]⟩
variable [IsAlgClosed Ω] {B : Finset Ω} {h : Ge (adjoin (Qb p) (B : Set Ω)) →* Q} {C₀ 𝓘} (gh : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 _ C₀ h)
  (ka : ∀ (γ : RingAut Ω) (g : RingAut (Qb p)), (∀ z ∈ B, γ z = z) → (∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) → ∃ α : MulAut Q, Continuous α ∧ ActsByRelation h γ (α · = ·) ∧ ∀ y, α y ∈ ⋃₀ 𝓘 ↔ y ∈ ⋃₀ 𝓘)
include gh ka
omit [CompactSpace Q] in
theorem exists_continuous_action_preserving_sUnion {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (φ : A →* RingAut Ω) (h1 : ∀ a, ∀ z ∈ B, φ a z = z)
    (h2 : ∀ a, ∃ g : RingAut (Qb p), ∀ c, φ a (algebraMap _ Ω c) = algebraMap _ Ω (g c)) (h3 : ∀ z, IsLocallyConstant (φ · z)) : ∃ (g : A →* RingAut (Qb p)) (ρ : A →* MulAut Q),
      (∀ a c, φ a (algebraMap _ Ω c) = algebraMap _ Ω (g a c)) ∧ (∀ z, IsOpen {a | g a z = z}) ∧ (Continuous fun z : A × Q => ρ z.1 z.2) ∧ (∀ a c, ActsByRelation h (φ a) c ↔ ∀ y, c y (ρ a y)) ∧
      ∀ a y, ρ a y ∈ ⋃₀ 𝓘 ↔ y ∈ ⋃₀ 𝓘 := by
  choose g c using h2
  have i := (algebraMap (Qb p) Ω).injective
  have := gh.1.2.2.2.1
  have := compactSpace_Ge (adjoin (Qb p) (B : Set Ω))
  have hs := gh.2.2.1
  obtain ⟨r, e⟩ := exists_conj_action _ φ (fun x z o => (adjoin_le_iff (T := ((adjoin (Qb p) (B : Set Ω)).toSubfield.comap (φ x : Ω →+* Ω)).toIntermediateField
      fun c' => show φ x _ ∈ adjoin (Qb p) (B : Set Ω) from (c x c').symm ▸ IntermediateField.algebraMap_mem _ _)).2
      (fun z o => show φ x z ∈ adjoin (Qb p) (B : Set Ω) from (h1 x z o).symm ▸ subset_adjoin _ _ o) o)
    (fun x z o => by obtain ⟨w, rfl⟩ := e1_alg.1 o; exact c x w ▸ isAlgebraic_algebraMap _)
  have c' : ∀ a z, φ a⁻¹ (φ a z) = z := fun a z => by rw [map_inv]; exact (φ a).symm_apply_apply z
  have rc : Continuous fun z : A × Ge _ => r z.1 z.2 := by
    refine continuous_induced_rng.2 (e1_cont _ fun t z => ?_)
    filter_upwards [((h3 z).comp_continuous continuous_fst.inv).eventually_eq t,
      ((e1_gal (φ t.1⁻¹ z)).comp_continuous (continuous_subtype_val.comp continuous_snd)).eventually_eq t,
      ((h3 (t.2.1 (φ t.1⁻¹ z))).comp_continuous continuous_fst).eventually_eq t] with s a b c
    simp only [Function.comp, e, Pi.inv_apply] at a b c ⊢
    rw [a, b, c]
  have un : ∀ a k, ActsByRelation h (φ a) k → ∀ u, k (h u) (h (r a u)) := fun a k x u => by
    obtain ⟨v, o, x⟩ := x u
    rwa [show r a u = v from Subtype.ext (AlgEquiv.ext ((φ a).surjective.forall.2 fun z => by rw [e, c', o]))]
  obtain ⟨ρ, hρ⟩ := e1_desc h hs r fun a u hu => by
    obtain ⟨α, -, x, -⟩ := ka _ _ (h1 a) (c a)
    exact (un a _ x u).symm.trans ((congrArg α hu).trans (map_one α))
  have r : (Continuous fun z : A × Q => ρ z.1 z.2) ∧ (∀ a c, ActsByRelation h (φ a) c ↔ ∀ y, c y (ρ a y)) ∧ ∀ a y, ρ a y ∈ ⋃₀ 𝓘 ↔ y ∈ ⋃₀ 𝓘 := by
    refine ⟨?_, fun a k => ⟨fun x => hs.forall.2 fun u => hρ a u ▸ un a k x u, fun x u => ⟨r a u, fun z => by rw [e, c'], hρ a u ▸ x _⟩⟩, fun a => hs.forall.2 fun u => ?_⟩
    · have q := MonoidHom.isOpenQuotientMap_of_isQuotientMap (gh.2.1.isClosedMap.isQuotientMap gh.2.1 hs)
      rw [← ((IsOpenQuotientMap.id (X := A)).prodMap q).continuous_comp_iff]
      convert gh.2.1.comp rc using 1
      exact funext fun z => hρ _ _
    · obtain ⟨α, -, x, y⟩ := ka _ _ (h1 a) (c a)
      rw [hρ, ← un a _ x u, y]
  refine ⟨.mk' g fun a b => RingEquiv.ext fun z => i (by rw [← c, map_mul, RingAut.mul_apply, c, c]; rfl), ρ, c, fun z => ?_, r⟩
  convert (h3 (algebraMap _ Ω z)).isOpen_fiber (algebraMap _ Ω z) using 1
  exact Set.ext fun a => i.eq_iff.symm.trans (Eq.congr_left (c a z).symm)
variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [IsAlgClosure K κ] {ι : κ →+* Qb p} {j : Q →* E} {π : E →* (κ ≃ₐ[K] κ)}
  (jc : Continuous j) (ji : Function.Injective j) (pc : Continuous π) (pk : π.ker = j.range) (zc : ∀ c : Q, (∀ s, s * c = c * s) → c = 1)
include jc ji pc pk zc
theorem exists_continuous_hom_actsAsExtensionElement (L : Type) [Field L] [Algebra L Ω] [Algebra.IsAlgebraic L Ω] (h1 : ∀ γ : Ω ≃ₐ[L] Ω, (∀ z ∈ B, γ z = z) ∧ ∃ e, actsAsExtensionElement ι h j π γ.toRingEquiv e) :
    ∃ f : (Ω ≃ₐ[L] Ω) →* E, Continuous f ∧ ∀ γ, actsAsExtensionElement ι h j π γ.toRingEquiv (f γ) := by
  choose h1 f hf using h1
  obtain ⟨-, ρ, -, -, c, r, -⟩ := exists_continuous_action_preserving_sUnion gh ka (ciF L Ω) h1 (fun a => (hf a).1.imp fun _ o => o.1) e1_gal
  have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  have := krullTopology_t2 (K := K) (L := κ)
  refine ⟨.mk' f fun a b => actsAsExtensionElement_unique ji pk zc gh.2.2.1 (hf _) (actsAsExtensionElement_mul (hf a) (hf b)), (Continuous.isClosedEmbedding (pc.prodMk (continuous_pi fun y => by fun_prop)) (injective_projection_prod_conj ji pk zc)).isInducing.continuous_iff.2
    (Continuous.prodMk (e1_cont _ fun t z => ((e1_gal (algebraMap _ Ω (ι z))).eventually_eq t).mono fun s o => ι.injective ((algebraMap _ Ω).injective ?_)) (continuous_pi fun y => ?_)), hf⟩
  · exact (((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 (hf s).1).2 z).trans (o.trans (((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 (hf t).1).2 z).symm)
  · exact (jc.comp (c.comp (Continuous.prodMk_left y))).congr fun a => (r a _).1 (hf a).2 y
theorem fixing_field_iff_exists_mem_actsAsExtensionElement (lo : ∀ γ : RingAut Ω, (∀ z ∈ B, γ z = z) → (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) → ∃ e, actsAsExtensionElement ι h j π γ e)
    (W : OpenSubgroup E) (ζ : Ω) : ∃ (L : Subfield Ω) (B₀ : Finset Ω), L = Subfield.closure (B₀ ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) Ω (algebraMap _ _ c)) ∧ ζ ∈ L ∧ (∀ z ∈ B, z ∈ L) ∧
      Algebra.IsAlgebraic L Ω ∧ ∀ γ : RingAut Ω, (∀ z ∈ L, γ z = z) ↔ (∀ z ∈ B, γ z = z) ∧ (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) ∧
        γ ζ = ζ ∧ ∃ e ∈ W, actsAsExtensionElement ι h j π γ e := by
  have al := gh.1.2.2.2.1
  let _ := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  let F := adjoin ℚ_[p] (B : Set Ω)
  let N := (algebraicClosure F Ω).toSubfield.toIntermediateField (K := Qb p) fun c =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).algHom (IsScalarTower.toAlgHom ℚ_[p] (Qb p) Ω)).tower_top F)
  have l : adjoin (Qb p) (B : Set Ω) ≤ N := adjoin_le_iff.2 fun z o => (algebraicClosure F Ω).algebraMap_mem ⟨z, subset_adjoin _ _ o⟩
  have : Algebra.IsAlgebraic (algebraicClosure F Ω) Ω := ⟨fun z => (al.1 z).tower_top_of_subalgebra_le (A := (adjoin (Qb p) (B : Set Ω)).toSubalgebra) (B := N.toSubalgebra) l⟩
  have : Algebra.IsAlgebraic F Ω := .trans _ (algebraicClosure F Ω) _
  have := isGalois_of_isAlgClosed_of_charZero F
  have b1 : ∀ γ : Ω ≃ₐ[F] Ω, ∀ z ∈ B, γ z = z := fun γ z o => γ.commutes ⟨z, subset_adjoin _ _ o⟩
  obtain ⟨f, fc, hf⟩ := exists_continuous_hom_actsAsExtensionElement gh ka jc ji pc pk zc F fun γ => ⟨b1 γ, lo _ (b1 γ) fun c => γ.commutes (algebraMap ℚ_[p] F c)⟩
  have o : IsOpen ((W.toSubgroup.comap f ⊓ MulAction.stabilizer _ ζ : Subgroup _) : Set (Ω ≃ₐ[F] Ω)) := (W.isOpen.preimage fc).inter (stabilizer_isOpen_of_isIntegral ζ)
  let G : ClosedSubgroup (Ω ≃ₐ[F] Ω) := ⟨_, Subgroup.isClosed_of_isOpen _ o⟩
  have e := InfiniteGalois.fixingSubgroup_fixedField G
  have f1 : FiniteDimensional F (fixedField G.1) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact o)
  have : Algebra.EssFiniteType ℚ_[p] F := essFiniteType_iff.2 ⟨_, rfl⟩
  obtain ⟨B₀, hB⟩ := (essFiniteType_iff (K := (fixedField G.1).restrictScalars ℚ_[p])).1 (.comp ℚ_[p] F (fixedField G.1))
  have a0 : Algebra.IsAlgebraic (fixedField G.1) Ω := Algebra.IsAlgebraic.tower_top (K := F) _
  refine ⟨(fixedField G.1).toSubfield, B₀, (congrArg (·.toSubfield) hB).symm.trans (by rw [adjoin_toSubfield, Set.union_comm]; rfl), fun g => g.2.2, fun z m g => b1 g z m, a0,
    fun γ => ⟨fun m => ?_, fun ⟨o1, o2, o3, e, m, r⟩ z n => ?_⟩⟩
  · let s : Ω ≃ₐ[F] Ω := .ofRingEquiv (f := γ) fun z => m _ ((fixedField G.1).algebraMap_mem z)
    have : s ∈ G.1 := e.le ((mem_fixingSubgroup_iff _ _).2 m)
    exact ⟨b1 s, fun c => s.commutes (algebraMap ℚ_[p] F c), this.2, _, this.1, hf s⟩
  · let s : Ω ≃ₐ[F] Ω := .ofRingEquiv (f := γ) fun z => (adjoin_le_iff (T := (RingHom.eqLocusField (γ : Ω →+* Ω) (RingHom.id Ω)).toIntermediateField o2)).2 o1 z.2
    exact n ⟨s, show f s ∈ W from actsAsExtensionElement_unique ji pk zc gh.2.2.1 r (hf s) ▸ m, o3⟩
omit jc ji pc pk zc ka gh
theorem exists_hom_bijOn_comp_Hc {M : IntermediateField (Qb p) Ω} {h : Ge M →* Q} {C₀ 𝓘} (gh : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C₀ h) (O : OpenSubgroup Q) (ψ : O.toSubgroup →* ℂ_[p]) (o : IsOpen (ψ.ker : Set O.toSubgroup)) (C : IntermediateField (Qb p) Ω)
    (hC : ∀ z, z ∈ C ↔ ∀ u, h u ∈ ψ.ker.map O.toSubgroup.subtype → u.1 z = z) : Cv C ∅ ∧ ∃ f : Ge C →* ψ.ker, Function.Surjective f ∧ (∀ (s : Ge C) (s' : Ge M), (∀ z, s.1 z = s'.1 z) → (f s).1.1 = h s') ∧
      Set.BijOn (· ∘ f) (AbsoluteGenusZero.PadicComplexHoms p {x | x.1.1 ∈ ⋃₀ 𝓘}) (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C))) := by
  have : MeasureValuedCocycles.Pf Q := {}
  have ie := O.isOpen.isOpenEmbedding_subtypeVal.comp o.isOpenEmbedding_subtypeVal
  exact AbsoluteGenusZero.markedGroupProP_holds p _ Ω Q ψ.ker M C C₀ h 𝓘 (O.toSubgroup.subtype.comp ψ.ker.subtype) gh ie (fun z m => (hC z).2 fun u _ => u.1.commutes ⟨z, m⟩) fun s => by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact mem_closed_subgroup_iff_fixes_field_via_galois gh (Subgroup.isClosed_of_isOpen _ (O.isOpen.isOpenMap_subtype_val _ o)) hC s
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [IsAlgClosure K κ] in
theorem exists_actsAsExtensionElement_of_fixes {M : IntermediateField (Qb p) Ω} {h : Ge M →* Q} {C₀ 𝓘} (gh : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C₀ h) (pk : π.ker = j.range) (lo : Lo ι h j π) (T : Finset Ω) (hT : ∀ z ∈ T, z ∈ M) :
    ∃ B : Finset Ω, T ⊆ B ∧ adjoin (Qb p) (B : Set Ω) = M ∧ ∀ γ : RingAut Ω, (∀ z ∈ B, γ z = z) →
      (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) → ∃ e, actsAsExtensionElement ι h j π γ e := by
  classical
  obtain ⟨S₀, rfl⟩ := gh.1.1
  have := gh.1.2.2.2.1
  obtain ⟨S, lo⟩ := lo
  obtain ⟨_, _, bs⟩ := e1_top Ω
  have lk : ∀ z, IsLocallyConstant fun γ : RingAut Ω => γ z := fun z => e1_loc z (bs.eventually_iff.2 ⟨{z}, trivial, fun γ o => o z (by simp)⟩)
  obtain ⟨D, d1, d2⟩ := e1_cpt (p := p) bs S₀
  obtain ⟨F, hF⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed ((d1.diff (isOpen_iUnion fun u : Ge (adjoin (Qb p) (S₀ : Set Ω)) => isOpen_biInter_finset fun z (_ : z ∈ S) => (lk z).isOpen_fiber (u.1 z))))
    (fun z : adjoin (Qb p) (S₀ : Set Ω) => {γ | γ z = z}) (fun z => (lk _).isClosed_fiber _) (Set.eq_empty_of_forall_notMem fun γ m => m.1.2
      (Set.mem_iUnion.2 ⟨⟨.ofRingEquiv (f := γ) (Set.mem_iInter.1 m.2), AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩, Set.mem_iInter₂.2 fun _ _ => rfl⟩))
  refine ⟨T ∪ (S₀ ∪ F.image (↑)), Finset.subset_union_left, le_antisymm (adjoin_le_iff.2 fun z m => ?_) (adjoin.mono _ _ _ fun z m => by simp [show z ∈ S₀ from m]), fun γ a b => ?_⟩
  · simp only [Finset.coe_union, Finset.coe_image] at m
    obtain m | m | ⟨z, -, rfl⟩ := m
    exacts [hT z m, subset_adjoin _ _ m, z.2]
  obtain ⟨u, m⟩ : ∃ u : Ge (adjoin (Qb p) (S₀ : Set Ω)), ∀ z ∈ S, γ z = u.1 z := by_contra fun n => (hF.le ⟨⟨d2 γ (fun z m => a z (by simp [show z ∈ S₀ from m])) b, fun o =>
    n ((Set.mem_iUnion.1 o).imp fun _ => Set.mem_iInter₂.1)⟩, Set.mem_iInter₂.2 fun z m => a z (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))⟩ :)
  let s : RingAut Ω := u.1.toRingEquiv
  obtain ⟨e, r⟩ := lo (s⁻¹ * γ) (fun z o => u.1.symm_apply_eq.2 (m z o)) fun c => u.1.symm_apply_eq.2 ((b c).trans ((mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_algebraMap _)).symm)
  exact ⟨_, mul_inv_cancel_left s γ ▸ actsAsExtensionElement_mul (actsAsExtensionElement_galois pk u) r⟩
include gh in
theorem exists_Sy_of_character_part (O : OpenSubgroup Q) (ψ : O.toSubgroup →* ℂ_[p]) (o : IsOpen (ψ.ker : Set O.toSubgroup)) (C : IntermediateField (Qb p) Ω)
    (hC : ∀ z, z ∈ C ↔ ∀ u, h u ∈ ψ.ker.map O.toSubgroup.subtype → u.1 z = z) (θ : ℂ_[p]) (q₀ : O.toSubgroup) (hq : θ * ψ q₀ = 1) (hn : ∀ d, ∃ n : ℕ, ψ d = θ ^ n) :
    Cv C ∅ ∧ ∃ (Δ : Subgroup (MulAut Q)) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Δ →* End ℂ_[p] H) (τ : Δ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C)) (Φ : H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C),
    (∀ α, α ∈ Δ ↔ (Continuous α ∧ ∀ y, α y ∈ ⋃₀ 𝓘 ↔ y ∈ ⋃₀ 𝓘) ∧ ∀ x : O.toSubgroup, ∃ y : O.toSubgroup, y.1 = α x ∧ ψ y = ψ x) ∧
    (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ 𝓘} ∧ ∀ d x, l (MulAut.conjNormal d x) = ψ d * l x) ∧
    (∀ (α : Δ) (l : H) (x y : ψ.ker), y.1.1 = α.1 x.1 → (η α l).1 y = l.1 x) ∧ Function.Injective Φ ∧ (∀ α l, Φ (η α l) = τ α (Φ l)) ∧
    (∀ δ : Δ, (∀ q, δ.1 q = q₀ * q * q₀.1⁻¹) → Φ.range = (τ δ).eigenspace θ) ∧ ∀ (α : Δ) (γ : RingAut Ω) (g : Qb p → Qb p), (∀ c, γ (algebraMap _ Ω c) = algebraMap _ Ω (g c)) →
      ActsByRelation h γ (fun y z => z = α.1 y) → ActsByRelation h γ⁻¹ (fun y z => z = α.1⁻¹ y) → AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => C) g 1 (fun _ => γ) (τ α) := by
  obtain ⟨cv, f, -, hf, bj⟩ := exists_hom_bijOn_comp_Hc gh O ψ o C hC
  obtain ⟨Ψ, hΨ⟩ := AbsoluteGenusZero.exists_linearEquiv_curveHomProduct C _ f bj
  choose i je using AbsoluteGenusZero.exists_geometric_restriction_of_le (show adjoin (Qb p) (B : Set Ω) ≤ C from fun z m => (hC z).2 fun u _ => u.1.commutes ⟨z, m⟩)
  replace hf := fun s => hf s _ (je s)
  obtain ⟨Δ, c, hΔ, hc, cψ⟩ := exists_action_openSubgroup_preserving_character (⋃₀ 𝓘) O ψ
  obtain ⟨H, η, τ, Φ, a1, a2, a3, a4, a5, a6⟩ := AbsoluteGenusZero.character_part_of_additive_maps_on_ker ψ _ c (fun α => continuous_induced_rng.2 ((((hΔ _).1 α.2).1.1.comp continuous_subtype_val).congr fun y => (hc α y).symm)) cψ
    (fun α x m => show (c α x.1).1 ∈ ⋃₀ 𝓘 from hc α x.1 ▸ (((hΔ _).1 α.2).1.2 _).2 m) Ψ θ q₀ hq hn
  have kp : ∀ (α : Δ) γ, ActsByRelation h γ (fun y z => z = α.1 y) → ∀ z, γ z ∈ C → z ∈ C := fun α γ x z m => (hC z).2 fun u ⟨y, a, b⟩ => by
    obtain ⟨v, v1, v2⟩ := x u
    exact γ.injective ((v1 z).symm.trans ((hC _).1 m v ⟨c α y, (cψ α y).trans a, (hc _ _).trans ((congrArg α.1 b).trans v2.symm)⟩))
  refine ⟨cv, Δ, H, η, τ, Φ, hΔ, a1, fun α l x y e => a2 α l x y (Subtype.ext (e.trans (hc _ _).symm)), a3, a4, fun δ e => (a5 δ fun q => Subtype.ext ((hc _ _).trans (e q.1))).1,
    fun α γ g og x x' => ?_⟩
  have k : ∀ l (s t : Ge C), (∀ z, t.1 (γ z) = γ (s.1 z)) → (τ α l 0).1 t = (l 0).1 s := fun l s t e => by
    rw [hΨ, hΨ]
    refine a6 α l (f s) (f t) (Subtype.ext ?_)
    obtain ⟨v, v1, v2⟩ := x (i s)
    rw [hc, hf, hf, ← v2, show i t = v from Subtype.ext (AlgEquiv.ext (γ.surjective.forall.2 fun z => by rw [v1, ← je, ← je, e]))]
  have k' : ∀ z, γ z ∈ C ↔ z ∈ C := fun z => ⟨kp α γ x z, fun m => kp α⁻¹ γ⁻¹ x' _ (by rwa [show γ⁻¹ (γ z) = z from γ.symm_apply_apply z])⟩
  exact Fin.forall_fin_one.2 ⟨og, k', k⟩
end ProPGrothendieck.CurveTowers.A
