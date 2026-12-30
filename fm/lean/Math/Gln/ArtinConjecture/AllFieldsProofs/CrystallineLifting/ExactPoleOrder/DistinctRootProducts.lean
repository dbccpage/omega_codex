import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExactPoleOrder.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L PadicHodge
open ArtinAllFieldsProofs.CrystallinePath
namespace ArtinAllFieldsProofs.ExactPoleOrder.LineA
variable {p : ℕ} [Fact p.Prime]

theorem exists_deg (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] :
    ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s (Module.finrank ℚ_[p] 𝒦) := by
  have hp0 : ((p : 𝒦)) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨(art 𝒦 (Units.mk0 _ hp0)).1, (art 𝒦 _).2, hasDeg_artinMap ?_⟩
  congr 1
  have h1 := ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic.int_norm (p := p) (p : ℤ)
  simp only [Int.cast_natCast] at h1
  rw [Units.val_mk0]
  have e : ((p : 𝒦) : PadicAlgCl p) = (p : PadicAlgCl p) := by simp
  show ‖((p : 𝒦) : PadicAlgCl p)‖ = ‖(p : ℚ_[p])‖
  rw [e, h1]
  simp [PadicInt.norm_def]

theorem resDeg_spec (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] :
    0 < resDeg 𝒦 ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s (resDeg 𝒦) := by
  obtain ⟨s, hs, hd⟩ := exists_deg 𝒦
  have hne : ({f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f} : Set ℕ).Nonempty :=
    ⟨_, Module.finrank_pos, s, hs, hd⟩
  exact Nat.sInf_mem hne

theorem rd (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] : EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup (resDeg 𝒦) := by
  obtain ⟨h0, s, hs, hd⟩ := resDeg_spec 𝒦
  exact PeriodModule.UnitValueMap.residueDegree_of_frobenius hs h0 (fun x hx => by simpa using hd x hx)

theorem two_le (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h : UnramifiedQuadraticBase C ≤ 𝒦) : 2 ≤ resDeg 𝒦 := by
  obtain ⟨h0, s, hs, hd⟩ := resDeg_spec 𝒦
  by_contra hlt
  have h1 : resDeg 𝒦 = 1 := by omega
  rw [h1] at hd
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  have h4 : 4 ≤ p ^ 2 := by nlinarith
  have hn : 0 < p ^ 2 - 1 := by omega
  obtain ⟨ζ, hζ⟩ := SemistableCompatibility.RootsOfUnityResidueClasses.ex_root (p := p) (p ^ 2 - 1) hn
  have hζ0 : ζ ∈ K0 p := IntermediateField.subset_adjoin _ _ (show ζ ^ (p ^ 2 - 1) = 1 from hζ.pow_eq_one)
  rw [ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic.k0_eq C] at hζ0
  have hfix : s ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs ζ (h hζ0)
  have hnorm : ‖ζ‖ ≤ 1 := by
    have e : ‖ζ‖ ^ (p ^ 2 - 1) = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 e).le
  have hlt1 := hd ζ hnorm
  rw [hfix, pow_one] at hlt1
  have tζ : ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic.Tm ζ := by
    show ζ ^ p ^ 2 = ζ
    have : p ^ 2 = (p ^ 2 - 1) + 1 := by omega
    rw [this, pow_succ, hζ.pow_eq_one, one_mul]
  have tζp : ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic.Tm (ζ ^ p) := by
    show (ζ ^ p) ^ p ^ 2 = ζ ^ p
    rw [← pow_mul, mul_comm, pow_mul]
    exact congrArg (· ^ p) tζ
  have e := ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic.Tm.eq tζp tζ hlt1
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have e2 : ζ ^ (p - 1) = 1 := by
    have : ζ ^ (p - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, one_mul, show p - 1 + 1 = p by omega]; exact e
    exact mul_right_cancel₀ hz this
  have hdvd := hζ.dvd_of_pow_eq_one _ e2
  have := Nat.le_of_dvd (by omega) hdvd
  have : p - 1 < p ^ 2 - 1 := by
    have : p < p ^ 2 := by nlinarith
    omega
  omega

def ix (C : Const p) (a : Fin C.N) : Fin C.N := if h : a.val = 0 then Fin.last _ else ⟨a.val - 1, by omega⟩

open Classical in
def ex (C : Const p) (f w : ℕ) (a : Fin C.N) : ℤ :=
  if a.val = 0 then -((f : ℤ) * (C.h (Fin.last _) + ((w / 2 : ℕ) : ℤ))) else -((f : ℤ) * C.h (ix C a))

theorem alpha_eq (C : Const p) (𝒦 : PField p) (w : ℕ) (a : Fin C.N) :
    psiRoots C 𝒦 w (basePointMarks C 𝒦) a =
      (p : PadicAlgCl p) ^ ex C (resDeg 𝒦) w a * (1 + (p : PadicAlgCl p)) ^ (2 ^ ((ix C a).val + 1) * (resDeg 𝒦 / 2)) := by
  unfold psiRoots ex ix basePointMarks zs
  by_cases h : (a : ℕ) = 0
  · simp only [h, if_true, dif_pos, ← pow_mul]
  · simp only [h, if_false, dif_neg, not_false_eq_true, ← pow_mul]

theorem rootIndex_val_injective (C : Const p) : Function.Injective (fun a : Fin C.N => (ix C a).val) := by
  intro a b e
  simp only [ix] at e
  apply Fin.ext
  have hN : C.N = 2 * C.b + 1 := rfl
  have ha := a.isLt
  have hb := b.isLt
  split_ifs at e with h1 h2 h2 <;> simp at e <;> omega

theorem norm_one_add : ‖(1 + (p : PadicAlgCl p))‖ = 1 := by
  have hp : ‖(p : PadicAlgCl p)‖ < 1 := ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic.p_lt
  apply le_antisymm
  · exact (ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic.norm_add_le_max_cyclotomic _ _).trans (max_le (by simp) hp.le)
  · by_contra hlt
    push Not at hlt
    have := ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic.norm_add_le_max_cyclotomic (1 + (p : PadicAlgCl p)) (-(p : PadicAlgCl p))
    rw [add_neg_cancel_right, norm_one, norm_neg] at this
    exact absurd (this.trans_lt (max_lt hlt hp)) (lt_irrefl _)

theorem prod_inj (C : Const p) (𝒦 : PField p) (w : ℕ) (hf : 2 ≤ resDeg 𝒦) {S T : Finset (Fin C.N)}
    (h : ∏ a ∈ S, psiRoots C 𝒦 w (basePointMarks C 𝒦) a = ∏ a ∈ T, psiRoots C 𝒦 w (basePointMarks C 𝒦) a) : S = T := by
  set f := resDeg 𝒦
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set P : (PadicAlgCl p)ˣ := Units.mk0 _ hp0
  have key : ∀ U : Finset (Fin C.N), ∏ a ∈ U, psiRoots C 𝒦 w (basePointMarks C 𝒦) a =
      ((P ^ (∑ a ∈ U, ex C f w a) : (PadicAlgCl p)ˣ) : PadicAlgCl p) *
        (1 + (p : PadicAlgCl p)) ^ (∑ a ∈ U, 2 ^ ((ix C a).val + 1) * (f / 2)) := by
    intro U
    rw [PeriodModule.WedgeTwistEigenbasis.zpowSum, Units.coe_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by rw [alpha_eq]; simp [P, f]
  rw [key, key] at h
  have hn := congrArg norm h
  simp only [norm_mul, norm_pow, norm_one_add, one_pow, mul_one] at hn
  have hP : ∀ n : ℤ, ‖((P ^ n : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ = ‖(p : PadicAlgCl p)‖ ^ n := fun n => by
    simp [P, norm_zpow]
  rw [hP, hP] at hn
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic.p_lt
  have hpos : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hp0
  have he : ∑ a ∈ S, ex C f w a = ∑ a ∈ T, ex C f w a := (zpow_right_strictAnti₀ hpos hp1).injective hn
  rw [he] at h
  have h2 := mul_left_cancel₀ (Units.ne_zero _) h
  have h3 : ((1 + p : ℕ) : PadicAlgCl p) ^ (∑ a ∈ S, 2 ^ ((ix C a).val + 1) * (f / 2)) =
      ((1 + p : ℕ) : PadicAlgCl p) ^ (∑ a ∈ T, 2 ^ ((ix C a).val + 1) * (f / 2)) := by
    push_cast; exact h2
  rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_inj] at h3
  have h4 := Nat.pow_right_injective (show 2 ≤ 1 + p by have := (Fact.out : p.Prime).two_le; omega) h3
  simp only [← Finset.sum_mul] at h4
  have hf2 : 0 < f / 2 := by omega
  have h5 := Nat.eq_of_mul_eq_mul_right hf2 h4
  simp only [pow_succ, ← Finset.sum_mul] at h5
  have h6 := Nat.eq_of_mul_eq_mul_right (by norm_num) h5
  let e : Fin C.N ↪ ℕ := ⟨fun a => (ix C a).val, rootIndex_val_injective C⟩
  have h7 : ∑ i ∈ S.map e, 2 ^ i = ∑ i ∈ T.map e, 2 ^ i := by
    rw [Finset.sum_map, Finset.sum_map]; exact h6
  have h8 : S.map e = T.map e := by
    apply Finset.equivBitIndices.symm.injective
    simpa [Finset.equivBitIndices] using h7
  exact Finset.map_injective e h8

theorem alpha_inj (C : Const p) (𝒦 : PField p) (w : ℕ) (hf : 2 ≤ resDeg 𝒦) :
    Function.Injective (psiRoots C 𝒦 w (basePointMarks C 𝒦)) := fun a b e => by
  have := prod_inj C 𝒦 w hf (S := {a}) (T := {b}) (by simpa using e)
  simpa using this

end ArtinAllFieldsProofs.ExactPoleOrder.LineA
