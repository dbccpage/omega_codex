import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial
theorem natDegree_cb_eq_three {K : Type} [Field K] (c : K × K × K) : (cb c).natDegree = 3 := by
  unfold cb; compute_degree!
theorem cubicExamplesExist_of (m5 : M5) (q1 : Q1) (q2 : Q2) : CubicExamplesExist := by
  intro p _ K _ _ _ p2 p3
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : CharZero (CyclotomicField p K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨c, h⟩ := (em _).elim (q1 p K p2 p3) (q2 p K p2 p3)
  have s : (cb c).Separable := (separable_map _).1 h.1.separable
  have n := card_rootSet_eq_natDegree (K := RatFuncAlgebraicClosure₃ K) s (IsAlgClosed.splits _)
  obtain ⟨a, b, ne⟩ := Fintype.exists_pair_of_one_lt_card (n ▸ natDegree_cb_eq_three c ▸ by decide : 1 < Fintype.card ((cb c).rootSet (RatFuncAlgebraicClosure₃ K)))
  obtain ⟨u, v⟩ := m5 p K (cb c) a b p2 ⟨(IsAlgClosed.lift : K →ₐ[ℚ_[p]] Qb p).toRingHom⟩ s.ne_zero (fun e => ne (Subtype.ext e)) (aeval_eq_zero_of_mem_rootSet a.2) (aeval_eq_zero_of_mem_rootSet b.2)
  exact ⟨c, h, u.toT2Space, v⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
