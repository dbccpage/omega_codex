import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Projectors.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.ClusterPoint
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section gal

theorem mem_fix (x : Qb) (g : G) : g ∈ Gal (IntermediateField.adjoin ℚ {x}) ↔ g x = x := by
  constructor
  · intro h
    exact h ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  · intro h2
    have h : IntermediateField.adjoin ℚ {x} ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
      intro k hk
      have : Subgroup.zpowers g ≤ MulAction.stabilizer G x := Subgroup.zpowers_le.mpr h2
      exact this hk
    exact (IntermediateField.le_iff_le _ _).mp h (Subgroup.mem_zpowers g)

theorem fix_open (x : Qb) : IsOpen (Gal (IntermediateField.adjoin ℚ {x}) : Set G) := by
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  exact IntermediateField.fixingSubgroup_isOpen _

theorem sq_or {x : Qb} {l : ℚ} (hx : x ^ 2 = (l : Qb)) (g : G) : g x = x ∨ g x = -x :=
  ArtinGaloisProofs.B3proj.sqrt_or hx g

theorem ne_neg_self {x : Qb} (hx : x ≠ 0) : x ≠ -x := fun h => hx (by
  have : (2 : Qb) * x = 0 := by linear_combination h
  simpa using this)

variable {δ s : Qb} {F : Fld}

theorem s_sq (ok : Ok δ s F) : ∃ l : ℚ, s ^ 2 = (l : Qb) ∧ s ≠ 0 := by
  obtain ⟨l, hl, hs⟩ := ok.re
  refine ⟨l, hs, fun h => ?_⟩
  rw [h, zero_pow two_ne_zero] at hs
  have : (l : Qb) = 0 := hs.symm
  exact hl.ne' (by exact_mod_cast this)

theorem d_sq (ok : Ok δ s F) : ∃ l : ℚ, δ ^ 2 = (l : Qb) ∧ δ ≠ 0 := by
  obtain ⟨d, hd, hδ⟩ := ok.im
  refine ⟨-d, by rw [hδ]; push_cast; ring, fun h => ?_⟩
  rw [h, zero_pow two_ne_zero] at hδ
  have : (d : Qb) = 0 := by linear_combination hδ
  exact hd.ne' (by exact_mod_cast this)

theorem exists_cc (ok : Ok δ s F) : ∃ c ∈ Gal F, c δ = -δ ∧ c s = s ∧ c * c = 1 := by
  obtain ⟨d, hd, hδ⟩ := ok.im
  obtain ⟨l, hl, hs⟩ := ok.re
  have hδ' : δ ^ 2 = ((-d : ℚ) : Qb) := by push_cast; exact hδ
  let ι : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let alg : Algebra Qb ℂ := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let c : G := (Complex.conjAe.restrictScalars ℚ).restrictNormal Qb
  have hc : ∀ x, ι (c x) = starRingEnd ℂ (ι x) := fun x =>
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Qb x
  have hcF : c ∈ Gal F := by
    intro x
    apply ι.toRingHom.injective
    show ι (c x) = ι x
    rw [hc]
    have := ok.tr.2.isReal (NumberField.InfinitePlace.mk (ι.toRingHom.comp F.val.toRingHom))
    rw [NumberField.InfinitePlace.isReal_mk_iff] at this
    exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp this) x
  have sq : ∀ x : Qb, ∀ q : ℚ, x ^ 2 = (q : Qb) → ι x ^ 2 = ((q : ℝ) : ℂ) := by
    intro x q h
    rw [← map_pow, h, map_ratCast]; simp
  have hcs : c s = s := by
    apply ι.toRingHom.injective
    show ι (c s) = ι s
    have h := sq s l hs
    rw [hc, Complex.conj_eq_iff_im]
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
    have : (0 : ℝ) < l := by exact_mod_cast hl
    by_contra him
    have hre : (ι s).re = 0 := mul_right_cancel₀ him (by linarith : (ι s).re * (ι s).im = 0 * (ι s).im)
    rw [hre] at hr
    nlinarith [mul_self_nonneg (ι s).im]
  have hcd : c δ = -δ := (sq_or hδ' c).resolve_left fun h => by
    have h1 := congrArg ι h
    rw [hc, Complex.conj_eq_iff_im] at h1
    have hr := congrArg Complex.re (sq δ (-d) hδ')
    simp [pow_two, Complex.mul_re, h1] at hr
    have : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith
  refine ⟨c, hcF, hcd, hcs, ?_⟩
  ext x
  apply ι.toRingHom.injective
  show ι (c (c x)) = ι x
  rw [hc, hc, Complex.conj_conj]

def CompositumGaloisStabilizer (δ s : Qb) (F : Fld) : Subgroup G := Gal (kF δ F) ⊓ Gal (IntermediateField.adjoin ℚ {s})

theorem mem_Hp {g : G} : g ∈ CompositumGaloisStabilizer δ s F ↔ g ∈ Gal (kF δ F) ∧ g s = s := by
  rw [CompositumGaloisStabilizer, Subgroup.mem_inf, mem_fix]

theorem Hp_le : CompositumGaloisStabilizer δ s F ≤ Gal (kF δ F) := inf_le_left

theorem mul_mem_compositumGaloisStabilizer_of_notMem (ok : Ok δ s F) : ∀ a ∈ Gal (kF δ F), ∀ b ∈ Gal (kF δ F), a ∉ CompositumGaloisStabilizer δ s F → b ∉ CompositumGaloisStabilizer δ s F →
    a * b ∈ CompositumGaloisStabilizer δ s F := by
  obtain ⟨l, hs, -⟩ := s_sq ok
  intro a ha b hb h1 h2
  have e1 : a s = -s := (sq_or hs a).resolve_left fun e => h1 (mem_Hp.2 ⟨ha, e⟩)
  have e2 : b s = -s := (sq_or hs b).resolve_left fun e => h2 (mem_Hp.2 ⟨hb, e⟩)
  refine mem_Hp.2 ⟨mul_mem ha hb, ?_⟩
  rw [AlgEquiv.mul_apply, e2, map_neg, e1, neg_neg]

theorem gal_adjoin_le_gal : Gal (kF δ F) ≤ Gal F := fun g h => (ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.1 h).1

theorem flipΓ (ok : Ok δ s F) : ∀ a ∈ Gal F, ∀ b ∈ Gal F, a ∉ Gal (kF δ F) → b ∉ Gal (kF δ F) →
    a * b ∈ Gal (kF δ F) := by
  obtain ⟨l, hd, -⟩ := d_sq ok
  intro a ha b hb h1 h2
  have e1 : a δ = -δ := (sq_or hd a).resolve_left fun e => h1 (ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.2 ⟨ha, e⟩)
  have e2 : b δ = -δ := (sq_or hd b).resolve_left fun e => h2 (ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.2 ⟨hb, e⟩)
  refine ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.2 ⟨mul_mem ha hb, ?_⟩
  rw [AlgEquiv.mul_apply, e2, map_neg, e1, neg_neg]

theorem closed_Gal (k : Fld) : IsClosed (Gal k : Set G) := InfiniteGalois.fixingSubgroup_isClosed k

theorem closed_ne (x : Qb) : IsClosed {g : G | g x ≠ x} := by
  have : {g : G | g x ≠ x} = (Gal (IntermediateField.adjoin ℚ {x}) : Set G)ᶜ := by
    ext g; simp [mem_fix]
  rw [this]; exact (fix_open x).isClosed_compl

theorem cont_one {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup G} (r : G → GL (Fin n) (Ql p)) (h1 : r 1 = 1)
    (hc : ContinuousOn (fun g => (r g).val) H) :
    ∀ ε > 0, ∃ U ∈ 𝓝 (1 : G), ∀ g ∈ U, g ∈ H → Bd ((r g).val - 1) ε := by
  intro ε hε
  let O : Set (Matrix (Fin n) (Fin n) (Ql p)) := ⋂ i, ⋂ j, {M | ‖(M - 1) i j‖ < ε}
  have hO : IsOpen O := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    refine isOpen_lt ?_ continuous_const
    refine continuous_norm.comp ?_
    have : (fun M : Matrix (Fin n) (Fin n) (Ql p) => (M - 1) i j) = fun M => M i j - (1 : Matrix (Fin n) (Fin n) (Ql p)) i j :=
      funext fun M => Matrix.sub_apply _ _ _ _
    rw [this]
    exact (continuous_id.matrix_elem i j).sub continuous_const
  have h1O : (r 1).val ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_setOf_eq, h1, Units.val_one, sub_self, Matrix.zero_apply, norm_zero]
    exact fun _ _ => hε
  have := hc 1 H.one_mem (hO.mem_nhds h1O)
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 this
  refine ⟨U, hU, fun g hg hgH i j => ?_⟩
  have := hUs ⟨hg, hgH⟩
  simp only [O, Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq] at this
  exact (this i j).le
end gal
end ArtinGaloisProofs.SchurConjugationElimination
