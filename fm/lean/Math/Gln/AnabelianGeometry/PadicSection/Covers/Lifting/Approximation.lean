import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Divisors.AdeleMultiplication

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Lift
open AbsoluteGrothendieck.ClassGroupPTorsion.C ProPGrothendieck.MotivicMarkedExtensions.T1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  {g m n : ℤ} {P : Place k F} {A B : Dv k F} {a b : F}

def PoleLE (P : Place k F) (n : ℤ) (a : F) : Prop := a = 0 ∨ -n ≤ ord P a

theorem mem_riemannRochSpace_iff₅ : a ∈ RiemannRochSubmodule₅ A ↔ ∀ P, PoleLE P (A P) a := (mem_riemannRochSpace A a).trans forall_or_left.symm

omit [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] in
theorem PoleLE.mono (h : PoleLE P m a) (hn : m ≤ n) : PoleLE P n a := h.imp_right (by omega)

theorem PoleLE.add (ha : PoleLE P n a) (hb : PoleLE P n b) : PoleLE P n (a + b) := ord_add_ge P ha hb

theorem PoleLE.sub (ha : PoleLE P n a) (hb : PoleLE P n b) : PoleLE P n (a - b) :=
  sub_eq_add_neg a b ▸ ha.add (by rwa [PoleLE, neg_eq_zero, ord_neg])

theorem PoleLE.mul (ha : PoleLE P m a) (hb : PoleLE P n b) : PoleLE P (m + n) (a * b) :=
  CurvesPositiveChar.rk_mul_ge P ha hb (neg_add m n).le

theorem poleLE_of_mem (h : a ∈ P.1) (hn : 0 ≤ n) : PoleLE P n a :=
  .inr ((neg_nonpos.2 hn).trans ((mem_iff_ord P a).1 h))

theorem PoleLE.pow (ha : PoleLE P n a) : ∀ i : ℕ, PoleLE P (i • n) (a ^ i)
  | 0 => poleLE_of_mem (by simp) (by simp)
  | i + 1 => by rw [pow_succ, succ_nsmul]; exact (ha.pow i).mul ha

theorem one_add_mul_mem_riemannRochSpace (hA : 0 ≤ A) (ha : a ∈ RiemannRochSubmodule₅ A) (c : k) : 1 + algebraMap k F c * a ∈ RiemannRochSubmodule₅ A :=
  add_mem (mem_riemannRochSpace_iff₅.2 fun P => poleLE_of_mem (one_mem _) (hA P))
    (Algebra.smul_def c a ▸ Submodule.smul_mem _ c ha)

theorem exists_approximation (hg : IsRiemannGenus k F g) (hA : 2 * g - 1 ≤ deg A) (α : Place k F → F)
    (hα : {P | α P ∉ P.1}.Finite) : ∃ f, ∀ P, PoleLE P (A P) (α P - f) := by
  obtain ⟨_, h⟩ := CurvesPositiveChar.finrank_adele_quotient_eq hg A
  have := riemannRoch_of_two_mul_genus_sub_one_le_deg hg hA
  have hW : CurvesPositiveChar.adelesOfDivisorSupField A = ⊤ := Submodule.Quotient.subsingleton_iff.1
    ((Module.finrank_zero_iff (R := k)).1 (by omega))
  obtain ⟨β, hβ, _, ⟨f, rfl⟩, e⟩ := Submodule.mem_sup.1 (hW.ge (Submodule.mem_top (x := ⟨α, hα⟩)))
  obtain rfl := eq_sub_of_add_eq e
  exact ⟨f, hβ⟩

variable (g A B) in
structure IsChartPair : Prop where
  nonneg : 0 ≤ A ∧ 0 ≤ B
  degree : 2 * g - 1 ≤ deg A ∧ 2 * g - 1 ≤ deg B
  disjoint : ∀ P, A P = 0 ∨ B P = 0

namespace IsChartPair
variable (H : IsChartPair g A B) (hg : IsRiemannGenus k F g) {p : ℕ} [hp : Fact p.Prime]
include H hg

theorem exists_equations [CharP F p] (ha : ∀ P : Place k F, ∃ h, a - (h ^ p - h) ∈ P.1) :
    ∃ u₁ ∈ RiemannRochSubmodule₅ (p • A), ∃ u₂ ∈ RiemannRochSubmodule₅ (p • B), ∃ h ∈ RiemannRochSubmodule₅ (A + B), u₁ + u₂ = h ^ p - h ∧
      ∃ b, u₁ = a - (b ^ p - b) := by
  have (P : Place k F) : ∃ h, a - (h ^ p - h) ∈ P.1 ∧ (a ∈ P.1 → h ∈ P.1) := by
    by_cases h : a ∈ P.1
    · exact ⟨0, by simpa [hp.1.ne_zero]⟩
    · simpa [h] using ha P
  choose α hα hint using this
  have key {D : Dv k F} (h0 : 0 ≤ D) (hD : 2 * g - 1 ≤ deg D) :
      ∃ f, (∀ P, PoleLE P (D P) (α P - f)) ∧ a - (f ^ p - f) ∈ RiemannRochSubmodule₅ (p • D) := by
    obtain ⟨f, hf⟩ := exists_approximation hg hD α ((CurvesPositiveChar.finite_places_not_mem₃ a).subset fun P => mt (hint P))
    refine ⟨f, hf, mem_riemannRochSpace_iff₅.2 fun P => ?_⟩
    rw [show a - (f ^ p - f) = a - (α P ^ p - α P) + (α P - f) ^ p - (α P - f) by
      rw [sub_pow_char]; ring]
    exact ((poleLE_of_mem (hα P) (nsmul_nonneg (h0 P) p)).add ((hf P).pow p)).sub
      ((hf P).mono (le_self_nsmul (h0 P) hp.1.ne_zero))
  obtain ⟨f₁, h₁, m₁⟩ := key H.nonneg.1 H.degree.1
  obtain ⟨f₂, h₂, m₂⟩ := key H.nonneg.2 H.degree.2
  refine ⟨_, m₁, _, neg_mem m₂, f₂ - f₁, mem_riemannRochSpace_iff₅.2 fun P => ?_, by rw [sub_pow_char]; ring, f₁, rfl⟩
  simpa using ((h₁ P).mono (le_add_of_nonneg_right (H.nonneg.2 P))).sub
    ((h₂ P).mono (le_add_of_nonneg_left (H.nonneg.1 P)))

theorem exists_add_eq (ha : a ∈ RiemannRochSubmodule₅ (p • (A + B))) :
    ∃ u₁ ∈ RiemannRochSubmodule₅ (p • A), ∃ u₂ ∈ RiemannRochSubmodule₅ (p • B), ∃ h ∈ RiemannRochSubmodule₅ (A + B), u₁ + u₂ + h = a := by
  have key {D : Dv k F} (h0 : 0 ≤ D) (hD : 2 * g - 1 ≤ deg D) (h : ∀ P, D P ≠ 0 → A P + B P = D P) :
      ∃ f ∈ RiemannRochSubmodule₅ (p • D), ∀ P, PoleLE P (D P) ((if D P = 0 then 0 else a) - f) := by
    obtain ⟨f, hf⟩ := exists_approximation hg hD (fun P => if D P = 0 then 0 else a)
      (D.support.finite_toSet.subset fun P hP => Finsupp.mem_support_iff.2 fun h => hP (by simp [h]))
    refine ⟨f, mem_riemannRochSpace_iff₅.2 fun P => ?_, hf⟩
    rw [← sub_sub_cancel (if D P = 0 then 0 else a) f]
    refine .sub ?_ ((hf P).mono (le_self_nsmul (h0 P) hp.1.ne_zero))
    split_ifs with hP
    · exact .inl rfl
    · exact (mem_riemannRochSpace_iff₅.1 ha P).mono (congrArg (p • ·) (h P hP)).le
  obtain ⟨f₁, m₁, h₁⟩ := key H.nonneg.1 H.degree.1 fun P => by have := H.disjoint P; omega
  obtain ⟨f₂, m₂, h₂⟩ := key H.nonneg.2 H.degree.2 fun P => by have := H.disjoint P; omega
  refine ⟨f₁, m₁, f₂, m₂, a - f₁ - f₂, mem_riemannRochSpace_iff₅.2 fun P => ?_, by ring⟩
  have h₃ : PoleLE P (A P + B P) (a - (if A P = 0 then 0 else a) - if B P = 0 then 0 else a) := by
    split_ifs with hA hB hB
    · simpa [hA, hB] using mem_riemannRochSpace_iff₅.1 ha P
    · exact .inl (by simp)
    · exact .inl (by simp)
    · exact ((H.disjoint P).elim hA hB).elim
  rw [Finsupp.add_apply]
  convert (h₃.add ((h₁ P).mono (le_add_of_nonneg_right (H.nonneg.2 P)))).add
    ((h₂ P).mono (le_add_of_nonneg_left (H.nonneg.1 P))) using 1
  ring

end IsChartPair
end MainClauses.AnabelianReciprocity.PadicSection.Covers.Lift
