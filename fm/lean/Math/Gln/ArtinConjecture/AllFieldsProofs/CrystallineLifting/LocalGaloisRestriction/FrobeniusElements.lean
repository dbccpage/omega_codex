import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.WeightSpaces
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalFrobeniusElements
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
open Polynomial PadicHodge PadicHodge.Z SemistableCompatibility.WeilGroupFrobeniusDegree PhiModuleTheory.G.FrobeniusAtLevel PhiModuleTheory.G.DegreeDeterminantNorm
variable {p : ℕ} [Fact p.Prime]

theorem hasDeg_of_deg {g : Γ p} {f : ℕ} (h : Deg g 0 f) : HasDeg g f := fun x hx => by simpa using h x hx

theorem exists_hasDeg (K : PField p) [FiniteDimensional ℚ_[p] K] :
    ∃ f, 0 < f ∧ ∃ s ∈ K.fixingSubgroup, HasDeg s f := by
  obtain ⟨g, hg, f, hf, d⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open (p := p) (U := K.fixingSubgroup) K.fixingSubgroup_isOpen
  exact ⟨f, hf, g, hg, hasDeg_of_deg d⟩

theorem sqrt_fixed_or_neg (g : Γ p) {r : PadicAlgCl p} {a : ℤ} (hr : r ^ 2 = (a : PadicAlgCl p)) : g r = r ∨ g r = -r := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, hr, map_intCast]

theorem mem_fixingSubgroup_quadraticField_of_fixes_root (C : Const p) {g : Γ p} (h : g (C.B.j C.B.root) = C.B.j C.B.root) :
    g ∈ (ArtinAllFieldsProofs.CrystallinePath.UnramifiedQuadraticBase C).fixingSubgroup := by
  have hle : ArtinAllFieldsProofs.CrystallinePath.UnramifiedQuadraticBase C ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    refine IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 ?_)
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have hz : Subgroup.zpowers g ≤ MulAction.stabilizer (Γ p) (C.B.j C.B.root) :=
      Subgroup.zpowers_le.2 (by rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h)
    have := hz hf
    rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact fun x hx => ((IntermediateField.mem_fixedField_iff _ _).1 (hle hx)) g (Subgroup.mem_zpowers g)

theorem norm_intCast_zmod (n : ℤ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)) n]
  exact PadicAlgCl.norm_extends p _

theorem norm_intCast_one {n : ℤ} (h : (n : ZMod p) ≠ 0) : ‖(n : PadicAlgCl p)‖ = 1 := by
  rw [norm_intCast_zmod]
  refine le_antisymm (Padic.norm_int_le_one n) (not_lt.1 fun hlt => h ?_)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Padic.norm_intCast_lt_one_iff.1 hlt

theorem root_far (C : Const p) : ¬ ‖C.B.j C.B.root ^ p ^ 1 - C.B.j C.B.root‖ < 1 := by
  set r := C.B.j C.B.root with hrdef
  obtain ⟨m, hm⟩ := ((Fact.out : p.Prime).odd_of_ne_two C.B.odd)
  let a : ℤ := -(C.B.d₀ : ℤ)
  have ha : (a : ZMod p) = -(C.B.d₀ : ZMod p) := by simp [a]
  have hr : r ^ 2 = (a : PadicAlgCl p) := by
    rw [hrdef, ← map_pow, C.B.root_sq, map_neg, map_natCast]; simp [a]
  have ha0 : (a : ZMod p) ≠ 0 := fun h => C.B.inert (by rw [← ha, h]; exact ⟨0, by simp⟩)
  have hm2 : p / 2 = m := by omega
  have hE : (a : ZMod p) ^ m = -1 := by
    have hns : ¬ IsSquare (a : ZMod p) := by rw [ha]; exact C.B.inert
    rcases ZMod.pow_div_two_eq_neg_one_or_one p ha0 with h | h
    · exact absurd ((ZMod.euler_criterion p ha0).2 h) hns
    · rwa [hm2] at h
  have hn : ((a ^ m - 1 : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    rw [hE]
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    have := C.B.seven_le
    omega
  have hr1 : ‖r‖ = 1 := by
    have : ‖r‖ ^ 2 = 1 := by rw [← norm_pow, hr]; exact norm_intCast_one ha0
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg r) (by norm_num)).1 this
  have e : r ^ p ^ 1 - r = r * ((a ^ m - 1 : ℤ) : PadicAlgCl p) := by
    push_cast
    rw [← hr, pow_one, ← pow_mul, mul_sub, mul_one, ← pow_succ', ← hm]
  rw [e, norm_mul, hr1, one_mul, norm_intCast_one hn]
  exact lt_irrefl 1

theorem resDeg_quadraticField (C : Const p) : resDeg (ArtinAllFieldsProofs.CrystallinePath.UnramifiedQuadraticBase C) = 2 := by
  have hr : (C.B.j C.B.root) ^ 2 = ((-(C.B.d₀ : ℤ) : ℤ) : PadicAlgCl p) := by
    rw [← map_pow, C.B.root_sq, map_neg, map_natCast]; simp
  have hr1 : ‖C.B.j C.B.root‖ ≤ 1 := by
    have : ‖C.B.j C.B.root‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, hr, norm_intCast_zmod]; exact Padic.norm_int_le_one _
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  have hmem : 2 ∈ {f | 0 < f ∧ ∃ s ∈ (ArtinAllFieldsProofs.CrystallinePath.UnramifiedQuadraticBase C).fixingSubgroup, HasDeg s f} := by
    obtain ⟨Fr, hFr⟩ := ex_frob (p := p)
    have d : Deg (Fr⁻¹) 0 1 := deg_inv (PhiModuleTheory.G.FrobeniusDegreeOpen.deg_frob hFr)
    refine ⟨by norm_num, Fr⁻¹ ^ 2, mem_fixingSubgroup_quadraticField_of_fixes_root C ?_, hasDeg_of_deg (by simpa using deg_pow d 2)⟩
    rw [pow_two, AlgEquiv.mul_apply]
    rcases sqrt_fixed_or_neg Fr⁻¹ hr with h | h
    · rw [h, h]
    · rw [h, map_neg, h, neg_neg]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2, hmem⟩ ?_)
  rintro f ⟨hf, s, hs, d⟩
  rcases Nat.lt_or_ge f 2 with h | h
  · obtain rfl : f = 1 := by omega
    refine absurd ?_ (root_far C)
    have e : s (C.B.j C.B.root) = C.B.j C.B.root :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs _ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
    have := d _ hr1
    rwa [e] at this
  · exact h

end ArtinAllFieldsProofs.LocalFrobeniusElements
