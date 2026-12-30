import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.Coefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineLiftingRing
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

variable {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}

theorem res_mem (hp : Presents 𝒦 k P j) (s : PadicAbsoluteGaloisGroup₂ p) : s ∈ 𝒦.fixingSubgroup ↔ DworkFamily.St.res j s ∈ AutomorphyLiftingStatement.loc k P := by
  rw [← hp.2.2]; exact Iff.rfl

theorem res_onto (hp : Presents 𝒦 k P j) {g : CharactersWithLocalConditions.G} (hg : g ∈ AutomorphyLiftingStatement.loc k P) :
    ∃ s ∈ 𝒦.fixingSubgroup, DworkFamily.St.res j s = g := by
  obtain ⟨γ, e⟩ := LarsenPink.res_surj hp.1.2.1 hp.2.1 (Subgroup.mem_inf.1 hg).1
  refine ⟨γ, (res_mem hp γ).2 ?_, e⟩
  rw [show DworkFamily.St.res j γ = g from e]; exact hg

def decompositionRestriction₂ (j : DworkFamily.St.Qb →+* PadicAlgCl p) (𝒦 : PField p) : 𝒦.fixingSubgroup → CharactersWithLocalConditions.G := fun s => DworkFamily.St.res j s.1

theorem continuous_decompositionRestriction : Continuous (decompositionRestriction₂ j 𝒦) := (LarsenPink.res_cont j).comp continuous_subtype_val

theorem decompositionRestriction_injective : Function.Injective (decompositionRestriction₂ j 𝒦) := fun a b h => Subtype.ext (LarsenPink.res_inj j h)

theorem decompositionRestriction_one : decompositionRestriction₂ j 𝒦 1 = 1 := map_one (DworkFamily.St.res j)

theorem compact_K [FiniteDimensional ℚ_[p] 𝒦] : CompactSpace 𝒦.fixingSubgroup :=
  isCompact_iff_compactSpace.mp (IntermediateField.fixingSubgroup_isClosed 𝒦).isCompact

theorem isClosedEmbedding_decompositionRestriction [FiniteDimensional ℚ_[p] 𝒦] : Topology.IsClosedEmbedding (decompositionRestriction₂ j 𝒦) :=
  haveI := compact_K (𝒦 := 𝒦); continuous_decompositionRestriction.isClosedEmbedding decompositionRestriction_injective

theorem range_decompositionRestriction (hp : Presents 𝒦 k P j) : Set.range (decompositionRestriction₂ j 𝒦) = (AutomorphyLiftingStatement.loc k P : Set CharactersWithLocalConditions.G) := by
  ext g; constructor
  · rintro ⟨s, rfl⟩; exact (res_mem hp s.1).1 s.2
  · intro hg; obtain ⟨s, hs, e⟩ := res_onto hp hg; exact ⟨⟨s, hs⟩, e⟩

theorem norm_sub_lt_one_of_residue_eq {E : PField p} (o c : LocalLiftingRing.OE E) (h : LocalLiftingRing.rs E o = LocalLiftingRing.rs E c) : ‖((o - c : LocalLiftingRing.OE E) : PadicAlgCl p)‖ < 1 := by
  have h0 : LocalLiftingRing.rs E (o - c) = 0 := by rw [map_sub, h, sub_self]
  have hm := (IsLocalRing.residue_eq_zero_iff _).1 h0
  rw [Valuation.mem_maximalIdeal_iff, PadicAlgCl.valuation_def, ← NNReal.coe_lt_coe] at hm
  simp only [coe_nnnorm, NNReal.coe_one] at hm
  exact hm

theorem lift_max {E : PField p} {n : ℕ} {H : Subgroup CharactersWithLocalConditions.G} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : AutomorphyLiftingStatement.Rep (n + 1) R.R}
    (hl : LocalLiftingRing.IsLift E H (fun _ => 1) (IsLocalRing.maximalIdeal R.R) ρ) {g : CharactersWithLocalConditions.G} (hg : g ∈ H) (i l : Fin (n + 1)) :
    ((ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R) - 1) i l ∈ IsLocalRing.maximalIdeal R.R := by
  obtain ⟨o, ho, hr⟩ := hl.red g hg i l
  have key : algebraMap (LocalLiftingRing.OE E) R.R o - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R) i l ∈ IsLocalRing.maximalIdeal R.R := by
    simp only [Units.val_one] at hr
    rw [Matrix.one_apply] at hr ⊢
    split_ifs at hr ⊢ with hil
    · have := R.lam (o - 1) (norm_sub_lt_one_of_residue_eq o 1 (by rw [hr, map_one]))
      rwa [map_sub, map_one] at this
    · have := R.lam (o - 0) (norm_sub_lt_one_of_residue_eq o 0 (by rw [hr, map_zero]))
      rw [sub_zero]; simpa using this
  have := Ideal.add_mem _ ho key
  rw [Matrix.sub_apply]; convert this using 1; ring

theorem gal_map_max {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ]
    {a : R} (ha : a ∈ IsLocalRing.maximalIdeal R) : φ a ∈ IsLocalRing.maximalIdeal S :=
  (IsLocalRing.mem_maximalIdeal _).2 fun hu => (IsLocalRing.mem_maximalIdeal _).1 ha (isUnit_of_map_unit φ a hu)

theorem gal_map_max_pow {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ]
    {a : R} (N : ℕ) (ha : a ∈ IsLocalRing.maximalIdeal R ^ N) : φ a ∈ IsLocalRing.maximalIdeal S ^ N := by
  have h1 : (IsLocalRing.maximalIdeal R).map φ ≤ IsLocalRing.maximalIdeal S :=
    Ideal.map_le_iff_le_comap.2 fun x hx => gal_map_max φ hx
  have := Ideal.mem_map_of_mem φ ha
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono h1 N this

theorem gal_mem_jac {S : Type} [CommRing S] [IsLocalRing S] {x : S} (N : ℕ) (h : x ∈ IsLocalRing.maximalIdeal S ^ N) :
    x ∈ Ring.jacobson S ^ N • (⊤ : Submodule S S) := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.smul_eq_mul, Ideal.mul_top]; exact h

theorem isLift_res (hp : Presents 𝒦 k P j) {E : PField p} {n : ℕ} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : AutomorphyLiftingStatement.Rep (n + 1) R.R}
    (hl : LocalLiftingRing.IsLift E (AutomorphyLiftingStatement.loc k P) (fun _ => 1) (IsLocalRing.maximalIdeal R.R) ρ)
    {S : Type} [CommRing S] [IsLocalRing S] (φ : R.R →+* S) [IsLocalHom φ] :
    IsLift (fun s : 𝒦.fixingSubgroup => (((ρ (DworkFamily.St.res j s.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map φ : Mat n S))) := by
  have mem : ∀ s : 𝒦.fixingSubgroup, DworkFamily.St.res j s.1 ∈ AutomorphyLiftingStatement.loc k P := fun s => (res_mem hp s.1).1 s.2
  have sub1 : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R) (i l : Fin (n + 1)),
      (M.map φ - 1) i l = φ ((M - 1) i l) := fun M i l => by
    simp only [Matrix.sub_apply, Matrix.map_apply, map_sub, Matrix.one_apply]
    split_ifs <;> simp
  have mulx : ∀ g h : 𝒦.fixingSubgroup, (ρ (DworkFamily.St.res j (g * h).1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R) =
      (ρ (DworkFamily.St.res j g.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R) * (ρ (DworkFamily.St.res j h.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R) := fun g h => by
    rw [show (g * h).1 = g.1 * h.1 from rfl, map_mul, hl.hom _ (mem g) _ (mem h), Units.val_mul]
  refine ⟨fun g h => ?_, ?_, fun g i l => ?_⟩
  · show ((ρ (DworkFamily.St.res j (g * h).1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map φ) = _
    rw [mulx, Matrix.map_mul]
  · refine DomainFamilyAlgebra.isCont_mat.2 fun i l => ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun N t => ?_⟩
    obtain ⟨U, hU, hUH⟩ := hl.cont N
    have hc : Continuous fun t' : 𝒦.fixingSubgroup => decompositionRestriction₂ j 𝒦 (t⁻¹ * t') := continuous_decompositionRestriction.comp (continuous_const.mul continuous_id)
    have hW : (fun t' : 𝒦.fixingSubgroup => decompositionRestriction₂ j 𝒦 (t⁻¹ * t')) ⁻¹' U ∈ nhds t :=
      hc.continuousAt.preimage_mem_nhds (by rw [inv_mul_cancel, decompositionRestriction_one]; exact hU)
    filter_upwards [hW] with t' ht'
    have e : t' = t * (t⁻¹ * t') := by group
    have ht : ((ρ (DworkFamily.St.res j t'.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map φ) - (ρ (DworkFamily.St.res j t.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map φ =
        (ρ (DworkFamily.St.res j t.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map φ * ((ρ (DworkFamily.St.res j (t⁻¹ * t').1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map φ - 1) := by
      conv_lhs => rw [e, mulx, Matrix.map_mul]
      rw [mul_sub, mul_one]
    show ((ρ (DworkFamily.St.res j t'.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map φ) i l - ((ρ (DworkFamily.St.res j t.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map φ) i l ∈ _
    rw [← Matrix.sub_apply, ht, Matrix.mul_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [sub1]
    apply gal_mem_jac
    exact Ideal.mul_mem_left _ _ (gal_map_max_pow φ N (hUH _ ht' (mem _) m l))
  · intro hu
    rw [sub1] at hu
    exact (IsLocalRing.mem_maximalIdeal _).1 (gal_map_max φ (lift_max hl (mem g) i l)) hu

theorem gal_lift_one {n : ℕ} {G T : Type} [Group G] [TopologicalSpace G] [CommRing T] [IsLocalRing T] {r : G → Mat n T}
    (hr : IsLift r) : r 1 = 1 := by
  have h1 : (r 1).map (IsLocalRing.residue T) = 1 := by
    ext i l
    rw [Matrix.map_apply]
    have hm := (IsLocalRing.mem_maximalIdeal _).2 (hr.res 1 i l)
    rw [Matrix.sub_apply] at hm
    rw [Matrix.one_apply] at hm ⊢
    split_ifs at hm ⊢ with hil
    · rw [← map_one (IsLocalRing.residue T), ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]; exact hm
    · rw [IsLocalRing.residue_eq_zero_iff]; rw [sub_zero] at hm; exact hm
  have hu : IsUnit (r 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    rw [show (IsLocalRing.residue T).mapMatrix (r 1) = (r 1).map (IsLocalRing.residue T) from rfl, h1, Matrix.det_one]
    exact one_ne_zero
  have h2 : r 1 * r 1 = r 1 * 1 := by rw [← hr.mul, mul_one, mul_one]
  exact hu.mul_left_cancel h2

theorem transfer (hp : Presents 𝒦 k P j) [FiniteDimensional ℚ_[p] 𝒦] {n : ℕ} {T : Type} [CommRing T] [IsLocalRing T]
    {r : 𝒦.fixingSubgroup → Mat n T} (hr : IsLift r) :
    ∃ σ : AutomorphyLiftingStatement.Rep (n + 1) T, AutomorphyLiftingStatement.IsHom (AutomorphyLiftingStatement.loc k P) σ ∧ LocalLiftingRing.Cont (AutomorphyLiftingStatement.loc k P) (IsLocalRing.maximalIdeal T) σ ∧
      (∀ g ∈ AutomorphyLiftingStatement.loc k P, ∀ i l, ((σ g : Matrix (Fin (n + 1)) (Fin (n + 1)) T) - 1) i l ∈ IsLocalRing.maximalIdeal T) ∧
      ∀ s : 𝒦.fixingSubgroup, (σ (DworkFamily.St.res j s.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) T) = r s := by
  classical
  have r1 := gal_lift_one hr
  have hinv : ∀ s, r s * r s⁻¹ = 1 := fun s => by rw [← hr.mul, mul_inv_cancel, r1]
  have hinv' : ∀ s, r s⁻¹ * r s = 1 := fun s => by rw [← hr.mul, inv_mul_cancel, r1]
  let u : 𝒦.fixingSubgroup → GL (Fin (n + 1)) T := fun s => ⟨r s, r s⁻¹, hinv s, hinv' s⟩
  let pre : CharactersWithLocalConditions.G → 𝒦.fixingSubgroup := fun g =>
    if hg : g ∈ AutomorphyLiftingStatement.loc k P then ⟨(res_onto hp hg).choose, (res_onto hp hg).choose_spec.1⟩ else 1
  have pre_res : ∀ s : 𝒦.fixingSubgroup, pre (DworkFamily.St.res j s.1) = s := fun s => by
    have hm := (res_mem hp s.1).1 s.2
    simp only [pre, dif_pos hm]
    exact Subtype.ext (LarsenPink.res_inj j (res_onto hp hm).choose_spec.2)
  have res_pre : ∀ g ∈ AutomorphyLiftingStatement.loc k P, decompositionRestriction₂ j 𝒦 (pre g) = g := fun g hg => by
    simp only [pre, dif_pos hg]; exact (res_onto hp hg).choose_spec.2
  refine ⟨fun g => u (pre g), fun a ha b hb => ?_, fun N => ?_, fun g hg i l => ?_, fun s => by simp [u, pre_res]⟩
  · have : pre (a * b) = pre a * pre b := decompositionRestriction_injective (by
      rw [res_pre _ (mul_mem ha hb)]
      show a * b = DworkFamily.St.res j (pre a * pre b).1
      rw [show (pre a * pre b).1 = (pre a).1 * (pre b).1 from rfl, map_mul]
      exact congrArg₂ (· * ·) (res_pre a ha).symm (res_pre b hb).symm)
    simp only [this]
    exact Units.ext (hr.mul _ _)
  ·
    have ev : ∀ᶠ t in nhds (1 : 𝒦.fixingSubgroup), ∀ i l, (r t - 1) i l ∈ IsLocalRing.maximalIdeal T ^ N := by
      refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l => ?_
      obtain ⟨N₀, -, -, hN₀⟩ := DomainFamilyAlgebra.isCont_mat.1 hr.cont i l
      filter_upwards [hN₀ N 1] with t ht
      have ht' := Submodule.smul_mono le_rfl le_top ht
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.smul_eq_mul, Ideal.mul_top] at ht'
      rw [Matrix.sub_apply, ← r1]; exact ht'
    have emb := (isClosedEmbedding_decompositionRestriction (j := j) (𝒦 := 𝒦)).isEmbedding
    have him : decompositionRestriction₂ j 𝒦 '' {t | ∀ i l, (r t - 1) i l ∈ IsLocalRing.maximalIdeal T ^ N} ∈
        nhdsWithin (decompositionRestriction₂ j 𝒦 1) (Set.range (decompositionRestriction₂ j 𝒦)) := by
      rw [← emb.map_nhds_eq]; exact Filter.image_mem_map ev
    rw [decompositionRestriction_one, mem_nhdsWithin_iff_exists_mem_nhds_inter] at him
    obtain ⟨U, hU, hUs⟩ := him
    refine ⟨U, hU, fun g hgU hg i l => ?_⟩
    have hgr : g ∈ Set.range (decompositionRestriction₂ j 𝒦) := by rw [range_decompositionRestriction hp]; exact hg
    obtain ⟨t, ht, rfl⟩ := hUs ⟨hgU, hgr⟩
    show (r (pre (DworkFamily.St.res j t.1)) - 1) i l ∈ _
    rw [pre_res]; exact ht i l
  · show (r (pre g) - 1) i l ∈ _
    exact (IsLocalRing.mem_maximalIdeal _).2 (hr.res _ i l)

theorem contOn_res (hp : Presents 𝒦 k P j) [FiniteDimensional ℚ_[p] 𝒦] {X : Type} [TopologicalSpace X]
    {V : 𝒦.fixingSubgroup → X} (hV : Continuous V) {f : CharactersWithLocalConditions.G → X}
    (hf : ∀ s : 𝒦.fixingSubgroup, f (DworkFamily.St.res j s.1) = V s) : ContinuousOn f (AutomorphyLiftingStatement.loc k P) := by
  have emb := (isClosedEmbedding_decompositionRestriction (j := j) (𝒦 := 𝒦)).isEmbedding
  rw [← range_decompositionRestriction hp, continuousOn_iff_continuous_domRestrict]
  have : (Set.range (decompositionRestriction₂ j 𝒦)).domRestrict f = V ∘ emb.toHomeomorph.symm := by
    funext y
    obtain ⟨x, rfl⟩ := emb.toHomeomorph.surjective y
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    change f (decompositionRestriction₂ j 𝒦 x) = V x
    exact hf x
  rw [this]; exact hV.comp emb.toHomeomorph.symm.continuous

end ArtinAllFieldsProofs.CrystallineLiftingRing
