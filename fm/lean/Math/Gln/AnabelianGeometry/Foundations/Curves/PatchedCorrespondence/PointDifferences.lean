import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem padicComplex_norm_prime_lt_one₉ (l : ℕ) [Fact l.Prime] : ‖((l : ℕ) : ℂ_[l])‖ < 1 := by
  have h : ((l : ℕ) : ℂ_[l]) = ((((l : ℕ) : ℚ_[l])) : ℂ_[l]) := by norm_cast
  rw [h, PadicComplex.norm_extends]
  erw [PadicAlgCl.norm_extends]
  rw [Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem laurentRing_norm_prime_lt_one {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) : ‖((l : ℕ) : K)‖ < 1 := by
  have h1 : ((l : ℕ) : K) = C.c ((l : ℕ) : ℂ_[l]) := (map_natCast C.c l).symm
  refine lt_of_le_of_lt ?_ (padicComplex_norm_prime_lt_one₉ l)
  rw [C.nr _ _ (norm_nonneg _)]
  intro j i
  rw [h1, C.cs]
  split_ifs <;> simp

theorem unitFiltration_mono {K : Type} [NormedCommRing K] (C : Ce K) {δ δ' : ℝ} (h : δ ≤ δ') : C.G δ ≤ C.G δ' :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hu => ⟨hu.1, hu.2.trans h⟩)

theorem levelComponent_eq_of_sub_mem_filtration (hN2 : N2) {l : ℕ} [Fact l.Prime] {K : Type} [NormedCommRing K] (C : Ce K) (hl : ‖((l : ℕ) : K)‖ < 1)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (x : ℕ → C.Q) (hx : ∀ n, l • x (n + 1) = x n) (w : C.Z l)
    (hw : ∀ n, C.at w n - x n ∈ C.G δ) (n : ℕ) : C.at w n = x n := by
  have hG : ∀ n, x n ∈ C.G 1 := by
    intro n
    have e : x n = C.at w n - (C.at w n - x n) := by abel
    rw [e]
    exact sub_mem (w.1 n).2 (unitFiltration_mono C h1.le (hw n))
  let u : C.Z l := ⟨fun n => ⟨x n, hG n⟩, by
    show _ ∈ AddMonoidHom.ker _
    rw [AddMonoidHom.mem_ker]
    funext n
    apply Subtype.ext
    simp [hx]⟩
  obtain ⟨y, -, hy⟩ := hN2 l K C δ x (Fact.out) hl h0 h1 (fun n => ⟨hG n, by rw [hx]; simp⟩)
  have hu : u = y := hy u (fun n => by simp [u, Ce.at])
  have hw' : w = y := hy w hw
  have : C.at w n = C.at u n := by rw [hw', hu]
  rw [this]; rfl

theorem placeDifference_eq_sub_placeDifference {k L : Type} [Field k] [Field L] [Algebra k L] (A B C : HPlace k L) : df A B = df A C - df B C := by
  unfold df
  rw [← QuotientAddGroup.mk_sub]
  congr 1
  abel

end PadicSections.G.LocalCurveModels
