import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter Topology IntermediateField

theorem e1_cont {T A B : Type} [TopologicalSpace T] [Field A] [Field B] [Algebra A B] (φ : T → (B ≃ₐ[A] B))
    (H : ∀ t z, ∀ᶠ s in 𝓝 t, φ s z = φ t z) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro t
  have key : Tendsto (fun s => (φ t)⁻¹ * φ s) (𝓝 t) (𝓝 1) := by
    intro U hU
    obtain ⟨N, hN, sub⟩ := (krullTopology_mem_nhds_one_iff A B U).1 hU
    let b := Module.finBasis A N
    have : ∀ᶠ s in 𝓝 t, ∀ i, φ s (b i) = φ t (b i) := eventually_all.2 fun i => H t _
    refine mem_map.2 (this.mono fun s hs => sub ?_)
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have e : (φ s).toLinearMap ∘ₗ N.val.toLinearMap = (φ t).toLinearMap ∘ₗ N.val.toLinearMap := b.ext hs
    have e' : φ s y = φ t y := LinearMap.congr_fun e ⟨y, hy⟩
    simp [e']
  have := key.const_mul (φ t)
  simpa [ContinuousAt] using this

theorem e1_loc {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] (z : X) (o : ∀ᶠ s : G in 𝓝 1, s • z = z) :
    IsLocallyConstant fun s : G => s • z := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
  have c : Tendsto (fun s => t⁻¹ * s) (𝓝 t) (𝓝 1) := (continuous_const_mul t⁻¹).tendsto' t 1 (by simp)
  exact (c.eventually o).mono fun s hs => by rwa [mul_smul, inv_smul_eq_iff] at hs

theorem e1_gal {A B : Type} [Field A] [Field B] [Algebra A B] [Algebra.IsAlgebraic A B] (z : B) : IsLocallyConstant fun s : B ≃ₐ[A] B => s z :=
  e1_loc z ((stabilizer_isOpen_of_isIntegral (K := A) z).mem_nhds (Subgroup.one_mem _))

theorem e1_top (Ω : Type) [Field Ω] : ∃ _ : TopologicalSpace (RingAut Ω), IsTopologicalGroup (RingAut Ω) ∧
    (𝓝 (1 : RingAut Ω)).HasBasis (fun _ : Finset Ω => True) fun S => {γ | ∀ z ∈ S, γ z = z} := by
  classical
  let B : GroupFilterBasis (RingAut Ω) :=
    { sets := Set.range fun S : Finset Ω => {γ | ∀ z ∈ S, γ z = z}
      nonempty := Set.range_nonempty _
      inter_sets := by
        rintro _ _ ⟨S, rfl⟩ ⟨T, rfl⟩
        exact ⟨_, ⟨S ∪ T, rfl⟩, fun γ o => ⟨fun z a => o z (Finset.mem_union_left _ a), fun z a => o z (Finset.mem_union_right _ a)⟩⟩
      one' := by rintro _ ⟨S, rfl⟩ z _; rfl
      mul' := by
        rintro _ ⟨S, rfl⟩
        refine ⟨_, ⟨S, rfl⟩, ?_⟩
        rintro _ ⟨a, ha, b, hb, rfl⟩ z o
        exact (congrArg a (hb z o)).trans (ha z o)
      inv' := by
        rintro _ ⟨S, rfl⟩
        exact ⟨_, ⟨S, rfl⟩, fun a ha z o => a.symm_apply_eq.2 (ha z o).symm⟩
      conj' := by
        rintro x _ ⟨S, rfl⟩
        refine ⟨_, ⟨S.image x.symm, rfl⟩, fun a ha z o => ?_⟩
        exact (congrArg x (ha _ (Finset.mem_image_of_mem _ o))).trans (x.apply_symm_apply z) }
  refine ⟨B.topology, B.isTopologicalGroup, ⟨fun U => B.nhds_one_hasBasis.mem_iff.trans ⟨?_, ?_⟩⟩⟩
  · rintro ⟨_, ⟨S, rfl⟩, o⟩
    exact ⟨S, trivial, o⟩
  · rintro ⟨S, -, o⟩
    exact ⟨_, ⟨S, rfl⟩, o⟩

theorem e1_desc {A G Q : Type} [Group A] [Group G] [Group Q] (h : G →* Q) (hs : Function.Surjective h) (r : A →* MulAut G)
    (k : ∀ a, ∀ u ∈ h.ker, r a u ∈ h.ker) : ∃ ρ : A →* MulAut Q, ∀ a u, ρ a (h u) = h (r a u) := by
  let f : A → Q →* Q := fun a => h.liftOfSurjective hs ⟨h.comp (r a).toMonoidHom, k a⟩
  have e : ∀ a u, f a (h u) = h (r a u) := fun a u => h.liftOfRightInverse_comp_apply _ _ _ u
  have i : ∀ a b, a * b = 1 → Function.LeftInverse (f a) (f b) := fun a b o => hs.forall.2 fun u => by
    rw [e, e, ← MulAut.mul_apply, ← map_mul, o, map_one, MulAut.one_apply]
  refine ⟨MonoidHom.mk' (fun a => { f a with invFun := f a⁻¹, left_inv := i _ _ (by simp), right_inv := i _ _ (by simp) }) fun a b => ?_, e⟩
  refine MulEquiv.ext (hs.forall.2 fun u => ?_)
  change f _ _ = f a (f b _)
  rw [e, e, e, map_mul, MulAut.mul_apply]

section
variable {K Ω A : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω) [Group A] (φ : A →* RingAut Ω)
  (h1 : ∀ a, ∀ z ∈ M, φ a z ∈ M) (h2 : ∀ a z, IsAlgebraic K z → IsAlgebraic K (φ a z))
def galoisConjBy (a : A) (u : Ge M) : Ge M :=
  ⟨{ (φ a * u.1.toRingEquiv * (φ a)⁻¹ : RingAut Ω) with
      commutes' := fun c => by
        have : u.1 (φ a⁻¹ c) = φ a⁻¹ c := u.1.commutes ⟨_, h1 a⁻¹ c c.2⟩
        rw [map_inv] at this
        exact (congrArg (φ a) this).trans ((φ a).apply_symm_apply _) }, (mem_Ge_iff_fixes_algebraic M _).2 fun x hx => by
    have := (mem_Ge_iff_fixes_algebraic M _).1 u.2 _ (h2 a⁻¹ x hx)
    rw [map_inv] at this
    exact (congrArg (φ a) this).trans ((φ a).apply_symm_apply _)⟩
include h1 h2 in
theorem exists_conj_action : ∃ r : A →* MulAut (Ge M), ∀ a u z, (r a u).1 z = φ a (u.1 (φ a⁻¹ z)) := by
  have e : ∀ a u z, (galoisConjBy M φ h1 h2 a u).1 z = φ a (u.1 (φ a⁻¹ z)) := fun a u z => by rw [map_inv]; rfl
  have c : ∀ a b z, φ a (φ b z) = φ (a * b) z := fun a b z => by rw [map_mul]; rfl
  have o : ∀ z, φ 1 z = z := fun z => by rw [map_one]; rfl
  refine ⟨MonoidHom.mk' (fun a => ⟨⟨galoisConjBy M φ h1 h2 a, galoisConjBy M φ h1 h2 a⁻¹, fun u => ?_, fun u => ?_⟩, fun u v => ?_⟩) fun a b => MulEquiv.ext fun u => ?_, e⟩
  all_goals refine Subtype.ext (AlgEquiv.ext fun z => ?_)
  · simp only [e, c, inv_mul_cancel, mul_inv_cancel, o]
  · simp only [e, c, inv_mul_cancel, mul_inv_cancel, o]
  · change (galoisConjBy M φ h1 h2 a _).1 z = (galoisConjBy M φ h1 h2 a _).1 ((galoisConjBy M φ h1 h2 a _).1 z)
    simp only [e, c, inv_mul_cancel, o]
    rfl
  · change (galoisConjBy M φ h1 h2 _ _).1 z = (galoisConjBy M φ h1 h2 a (galoisConjBy M φ h1 h2 b u)).1 z
    simp only [e, c, mul_inv_rev]
end

theorem e1_act {p : ℕ} [Fact p.Prime] {Ω A Q : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] {M : IntermediateField (PadicAlgCl p) Ω} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {h : Ge M →* Q} (gh : HyperbolicCurves.IsProPCurveGroup p ∅ h) (φ : A →* RingAut Ω)
    (h1 : ∀ a, ∀ z ∈ M, φ a z ∈ M) (h2 : ∀ a z, IsAlgebraic (PadicAlgCl p) z → IsAlgebraic (PadicAlgCl p) (φ a z)) (h3 : ∀ z, IsLocallyConstant (φ · z)) :
    ∃ ρ : A →* MulAut Q, (Continuous fun z : A × Q => ρ z.1 z.2) ∧ ∀ a c, ActsByRelation h (φ a) c ↔ ∀ y, c y (ρ a y) := by
  obtain ⟨cv, hc, hs, hk⟩ := gh
  have := cv.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨r, e⟩ := exists_conj_action M φ h1 h2
  have c : ∀ a z, φ a⁻¹ (φ a z) = z := fun a z => by rw [map_inv]; exact (φ a).symm_apply_apply z
  have rc : Continuous fun z : A × Ge M => r z.1 z.2 := by
    refine continuous_induced_rng.2 (e1_cont _ fun t z => ?_)
    filter_upwards [((h3 z).comp_continuous continuous_fst.inv).eventually_eq t,
      ((e1_gal (φ t.1⁻¹ z)).comp_continuous (continuous_subtype_val.comp continuous_snd)).eventually_eq t,
      ((h3 (t.2.1 (φ t.1⁻¹ z))).comp_continuous continuous_fst).eventually_eq t] with s a b c
    simp only [Function.comp, e, Pi.inv_apply] at a b c ⊢
    rw [a, b, c]
  obtain ⟨ρ, hρ⟩ := e1_desc h hs r fun a u hu => by
    rw [hk, MaxProPUnramifiedKernel, Subgroup.mem_sInf] at hu ⊢
    rintro U ⟨k1, k2, k3, k4⟩
    refine hu (U.comap (r a).toMonoidHom) ⟨k1.comap _, k2.preimage (rc.comp (Continuous.prodMk_right a)), ?_, fun V hV _ s hs => ?_⟩
    · rwa [U.index_comap_of_surjective (f := (r a).toMonoidHom) (r a).surjective]
    have hm : ∀ x, x ∈ V.comap (φ a⁻¹ : Ω →+* Ω) ↔ φ a⁻¹ x ∈ V := fun _ => Iff.rfl
    refine k4 (V.comap (φ a⁻¹ : Ω →+* Ω)) ⟨fun o => hV.1 (eq_top_iff.2 fun x _ => ?_), fun x hx => hV.2 _ (h2 _ _ hx)⟩ (by simp) (r a s) fun x hx => ?_
    · have : φ a x ∈ V.comap (φ a⁻¹ : Ω →+* Ω) := o ▸ trivial
      rwa [hm, c] at this
    · have := hs _ ((hm x).1 hx)
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
      rwa [hm, map_inv₀, ← map_eq_zero_iff _ (φ a⁻¹).injective, map_sub, e, c]
  refine ⟨ρ, ?_, fun a k => ⟨fun x => hs.forall.2 fun u => ?_, fun x u => ⟨r a u, fun z => by rw [e, c], hρ a u ▸ x _⟩⟩⟩
  · have q := MonoidHom.isOpenQuotientMap_of_isQuotientMap (hc.isClosedMap.isQuotientMap hc hs)
    rw [← ((IsOpenQuotientMap.id (X := A)).prodMap q).continuous_comp_iff]
    convert hc.comp rc using 1
    exact funext fun z => hρ _ _
  · obtain ⟨v, o, x⟩ := x u
    rwa [hρ, show r a u = v from Subtype.ext (AlgEquiv.ext ((φ a).surjective.forall.2 fun z => by rw [e, c, o]))]

theorem totallyDisconnectedSpace_of_extension₂ {Q E G : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [Group G] [TopologicalSpace G] [TotallyDisconnectedSpace G] {j : Q →* E} {π : E →* G} (jc : Continuous j) (ji : Function.Injective j) (pc : Continuous π) (k : π.ker = j.range) :
    TotallyDisconnectedSpace E := by
  refine ⟨fun t _ ht x hx y hy => ?_⟩
  have em := ((Homeomorph.mulLeft x).isEmbedding.comp (jc.isClosedEmbedding ji).isEmbedding).isTotallyDisconnected_range.2 inferInstance
  refine em t (fun z hz => ?_) ht hx hy
  have : π x = π z := (ht.image π pc.continuousOn).subsingleton ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩
  obtain ⟨q, hq⟩ : x⁻¹ * z ∈ j.range := by rw [← k, MonoidHom.mem_ker, map_mul, map_inv, this, inv_mul_cancel]
  exact ⟨q, by simp [hq]⟩

theorem e1_kap {Q E : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : Q →* E}
    (jc : Continuous j) (ji : Function.Injective j) [j.range.Normal] : ∃ κ : E →* MulAut Q, (Continuous fun z : E × Q => κ z.1 z.2) ∧ ∀ e y, j (κ e y) = e * j y * e⁻¹ := by
  let κ : E →* MulAut Q := (MulAut.congr (MonoidHom.ofInjective ji).symm).toMonoidHom.comp MulAut.conjNormal
  have e : ∀ e y, j (κ e y) = e * j y * e⁻¹ := fun e y => MonoidHom.apply_ofInjective_symm ji _
  refine ⟨κ, (jc.isClosedEmbedding ji).isEmbedding.continuous_iff.2 ?_, e⟩
  simp only [Function.comp_def, e]
  fun_prop

theorem e1_alg {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {z : Ω} : IsAlgebraic k z ↔ ∃ c, algebraMap k Ω c = z :=
  ⟨fun o => o.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := k) (IsAlgClosed.splits _), fun ⟨_, o⟩ => o ▸ isAlgebraic_algebraMap _⟩

section
variable {p : ℕ} [Fact p.Prime] {K κ Ω E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group E]
theorem compatible_iff_isAlgebraic_eq_and_algebraMap_eq (ι : κ →+* PadicAlgCl p) (π : E →* (κ ≃ₐ[K] κ)) (γ : RingAut Ω) (e : E) : ExtendsImageOnConstants ι π γ e ↔ (∀ z, IsAlgebraic (PadicAlgCl p) (γ z) = IsAlgebraic (PadicAlgCl p) z) ∧
    ∀ y, algebraMap _ Ω (ι (π e y)) = γ (algebraMap _ Ω (ι y)) := by
  have i := (algebraMap (PadicAlgCl p) Ω).injective
  constructor
  · rintro ⟨g, a, b⟩
    refine ⟨fun z => propext ?_, fun y => by rw [a, b]⟩
    rw [e1_alg, e1_alg]
    exact ⟨fun ⟨c, o⟩ => ⟨g.symm c, γ.injective (by rw [a, g.apply_symm_apply, o])⟩, fun ⟨c, o⟩ => ⟨g c, by rw [← a, o]⟩⟩
  · rintro ⟨a, b⟩
    choose f hf using fun c : PadicAlgCl p => e1_alg.1 ((a _).mpr (isAlgebraic_algebraMap c))
    choose f' hf' using fun c : PadicAlgCl p => e1_alg.1 ((a (γ.symm (algebraMap _ Ω c))).mp (by rw [γ.apply_symm_apply]; exact isAlgebraic_algebraMap c))
    exact ⟨⟨⟨f, f', fun c => i (by rw [hf', hf, γ.symm_apply_apply]), fun c => i (by rw [hf, hf', γ.apply_symm_apply])⟩, fun x y => i (by simp [hf]), fun x y => i (by simp [hf])⟩,
      fun c => (hf c).symm, fun y => i ((b y).trans (hf _).symm)⟩

theorem e1_cpt [IsAlgClosed Ω] [TopologicalSpace (RingAut Ω)] [IsTopologicalGroup (RingAut Ω)]
    (b : (𝓝 (1 : RingAut Ω)).HasBasis (fun _ : Finset Ω => True) fun S => {γ | ∀ z ∈ S, γ z = z}) (B : Set Ω) [al : Algebra.IsAlgebraic (adjoin (PadicAlgCl p) B) Ω] :
    ∃ C : Set (RingAut Ω), IsCompact C ∧ ∀ γ : RingAut Ω, (∀ z ∈ B, γ z = z) →
      (∀ c : ℚ_[p], γ (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) = algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) → γ ∈ C := by
  let _ := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := .of_algebraMap_eq fun _ => rfl
  let F := adjoin ℚ_[p] B
  let N := (algebraicClosure F Ω).toSubfield.toIntermediateField (K := PadicAlgCl p) fun c =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).algHom (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) Ω)).tower_top F)
  have l : adjoin (PadicAlgCl p) B ≤ N := adjoin_le_iff.2 fun z o => (algebraicClosure F Ω).algebraMap_mem ⟨z, subset_adjoin _ _ o⟩
  have : Algebra.IsAlgebraic (algebraicClosure F Ω) Ω := ⟨fun z => (al.1 z).tower_top_of_subalgebra_le (A := (adjoin (PadicAlgCl p) B).toSubalgebra) (B := N.toSubalgebra) l⟩
  have : Algebra.IsAlgebraic F Ω := .trans _ (algebraicClosure F Ω) _
  have := isGalois_of_isAlgClosed_of_charZero F
  let f : (Ω ≃ₐ[F] Ω) →* RingAut Ω := MulSemiringAction.toRingAut _ Ω
  refine ⟨Set.range f, isCompact_range (continuous_of_continuousAt_one f ?_), fun γ o1 o2 => ⟨{ γ with commutes' := fun z => ?_ }, RingEquiv.ext fun _ => rfl⟩⟩
  · rw [ContinuousAt, map_one, b.tendsto_right_iff]
    exact fun S _ => (eventually_all_finset S).2 fun z _ => (e1_gal z).eventually_eq 1
  · exact (adjoin_le_iff (T := (RingHom.eqLocusField (γ : Ω →+* Ω) (RingHom.id Ω)).toIntermediateField o2)).2 o1 z.2

theorem isOpen_ker_of_eq_primitiveRoot_pow_appr {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {l : V →* Multiplicative ℤ_[p]} (hl : Continuous l) {m : ℕ} {θ : ℂ_[p]} {ψ : V →* ℂ_[p]}
    (t : IsPrimitiveRoot θ (p ^ m)) (e : ∀ y, ψ y = θ ^ (l y).toAdd.appr m) : IsOpen (ψ.ker : Set V) := by
  refine ψ.ker.isOpen_of_mem_nhds (g := 1) ?_
  have c : Continuous fun y => ‖(l y).toAdd‖ := (continuous_toAdd.comp hl).norm
  have pp : (0 : ℝ) < (p : ℝ) ^ (-m : ℤ) := zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  refine ((c.tendsto' 1 0 (by simp)).eventually (eventually_le_nhds pp)).mono fun y o => ?_
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker] at o
  exact (e y).trans ((t.pow_eq_one_iff_dvd _).2 ((ZMod.natCast_eq_zero_iff _ _).1 o))
end
end ProPGrothendieck.CurveTowers
