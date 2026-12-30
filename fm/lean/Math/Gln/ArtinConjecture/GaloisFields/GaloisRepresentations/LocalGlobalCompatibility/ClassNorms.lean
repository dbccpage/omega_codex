import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.CompanionSpan
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

section norm
variable {x : LocalCorrespondence.LF}

theorem one_le_sq {a : ℤ} (h : a ≠ 0) : 1 ≤ a * a := by
  rcases lt_trichotomy a 0 with h1 | h1 | h1
  · nlinarith
  · exact absurd h1 h
  · nlinarith

theorem norm_one {f : VirtualWeilClass x} (hf : ip f f = 1) : ∃ c, f = Finsupp.single c 1 ∨ f = -Finsupp.single c 1 := by
  have hsum : ip f f = ∑ c ∈ f.support, f c * f c := rfl
  obtain ⟨c0, hc0⟩ : f.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hsum, h, Finset.sum_empty] at hf; exact absurd hf (by norm_num)
  have hsub : f.support = {c0} := by
    ext c
    constructor
    · intro hc
      by_contra hne
      have hne' : c0 ≠ c := fun e => hne (by rw [e]; exact Finset.mem_singleton_self _)
      have hle : f c0 * f c0 + f c * f c ≤ ip f f := by
        rw [hsum, ← Finset.sum_pair hne' (f := fun c => f c * f c)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => mul_self_nonneg _
        intro y hy; rw [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption
      have h1 := one_le_sq (Finsupp.mem_support_iff.1 hc0)
      have h2 := one_le_sq (Finsupp.mem_support_iff.1 hc)
      linarith
    · intro hc; rw [Finset.mem_singleton] at hc; rw [hc]; exact hc0
  have hf1 : f c0 * f c0 = 1 := by rw [hsum, hsub, Finset.sum_singleton] at hf; exact hf
  have hfs : f = Finsupp.single c0 (f c0) := (Finsupp.support_eq_singleton.1 hsub).2
  have hq : (f c0 - 1) * (f c0 + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 hq with h | h
  · have h : f c0 = 1 := by linarith
    exact ⟨c0, Or.inl (by rw [hfs, h])⟩
  · have h : f c0 = -1 := by linarith
    exact ⟨c0, Or.inr (by rw [hfs, h, Finsupp.single_neg])⟩


theorem exists_dim_of_mem_irreducibleTraces {c : x.W → ℂ} (hc : c ∈ IrreducibleTraces x) : ∃ m : ℕ, 0 < m ∧ c 1 = m := by
  obtain ⟨n, s, h1, -, h3⟩ := hc
  exact ⟨n, h1.1, by rw [← h3]; simp [WD.tr]⟩

theorem exists_rep_of_mem_irreducibleTraces {c : x.W → ℂ} (hc : c ∈ IrreducibleTraces x) {m : ℕ} (hm : c 1 = m) :
    ∃ s : WD x m, s.Irr ∧ s.N = 0 ∧ s.tr = c := by
  obtain ⟨n, s, h1, h2, h3⟩ := hc
  have : n = m := by
    have := congrFun h3 1; simp [WD.tr] at this; rw [hm] at this; exact_mod_cast this
  subst this
  exact ⟨s, h1, h2, h3⟩

theorem classTwist_zero (ha : ArtinGalois.EL.WDa) {f : VirtualWeilClass x} (hf : ∀ c, f c ≠ 0 → c ∈ IrreducibleTraces x) : twC ha 0 f = f := by
  unfold twC
  conv_rhs => rw [← Finsupp.sum_single f]
  refine Finsupp.sum_congr fun c hc => ?_
  have hmem := hf c (Finsupp.mem_support_iff.1 hc)
  rw [UnramifiedTwistClass₂, dif_pos hmem, cls_of_tr ha _ (rep hmem) (by rw [norm_twist_trace]; funext w; simp [nrm_zero]), cls_rep ha hmem,
    Finsupp.smul_single, smul_eq_mul, mul_one]

end norm
end ArtinGaloisProofs.WeilDeligneLocalComparison
