import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.TowerEulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.NormalisationPoint
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Cut
open Filter Polynomial Ultra Fam
open Z (RootsPow Reached reached_K)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {D : R.Setting p} (A : R.Slice D) (F : ∀ L, Reached D L → Z.Family B.toZ L A.Λ)

variable {A}
namespace Raw

variable {F} (r : Raw A F)
include r

variable [IsIso B]

theorem clean : Clean A r.fam := fun L h cl => by
  have ne : L.U ≠ D.K := fun e => by simpa using (D.mem_Kω.1 (L.le_Kω (e.ge D.σ_mem_K))).2
  suffices k : ∀ q : Marked p, q.IsOver D.K → q.w ∈ D.R → ∃ k : ℕ, ∃ P Q,
      RootsPow (q.w.resDeg L.U / q.w.resDeg D.K) (A.Hplus q) P ∧ RootsPow (q.w.resDeg L.U / q.w.resDeg D.K) (A.Hminus q) Q ∧
      IsLimitHeckePolynomial F _ h (q.w.prime D.K) (P * Q.comp (C (A.δ q ^ k) * .X)) by
    have is (w) (hw : w ∈ D.R) : IsLimitHeckePolynomial F _ h (w.prime D.K) ((r.fam _ h).H w) := by
      obtain ⟨q, rfl, hq⟩ := (D.R_deep w hw).1.exists_marked D.K
      obtain ⟨_, _, _, -, -, k⟩ := k q hq hw
      rw [show (r.fam _ h).H q.w = _ from (if_pos (.inr hw)).trans (if_neg ne)]
      exact Classical.epsilon_spec ⟨_, k⟩
    refine ⟨fun x m v a => is _ a x m v ⟨1, one_mem _, one_smul ..⟩, fun q hq hw => ?_⟩
    obtain ⟨k, P, Q, a, b, e⟩ := k q hq hw
    obtain ⟨v, hv⟩ := Z.exists_ofSeq_mem_prime D.K q.w
    exact ⟨k, P, Q, a, b, Polynomial.ext fun i => sub_eq_zero.1 ((r.fam _ h).dense _ fun x m => by
      rw [map_sub, (is _ hw x m v hv i).unique (e x m v hv i), sub_self])⟩
  intro q hq hw
  have f0 := (Nat.div_ne_zero_iff_of_dvd (q.w.resDeg_dvd L.le_K)).2 ⟨(q.w.resDeg_pos _).ne', (q.w.resDeg_pos _).ne'⟩
  obtain ⟨k, hk⟩ := exists_frob_pow L.le_K hq
  obtain ⟨P, hP⟩ := exists_rootsPow f0 (r.laws.Hplus_spec q hw hq).1
  obtain ⟨Q, hQ⟩ := exists_rootsPow f0 (r.laws.Hminus_spec q hw hq).1
  refine ⟨k, P, Q, hP, hQ, fun x m u hu i => ?_⟩
  obtain ⟨m₀, bc⟩ := m.2 ne
  obtain ⟨s, sum⟩ := r.sum
  obtain ⟨v, t, f, γ, sum, lim⟩ := sum q hw hq x m₀
  have one (b j) (h : j ∈ cond b sᶜ s) : HasLim (fun m => γ m j (t m) ^ p ^ A.n) 1 := by
    simpa only [← map_pow x, r.δ_pow hw hq, map_one] using ((lim b).1 j h).pow (p ^ A.n)
  have up := sum.up (L := L.U) hq ⟨L.le_K, fun g a => L.conj_mem g (D.mem_Kc.2 (.inl a))⟩ (F _ h).le_E ((F _ _).field x m₀) ((F _ h).field x m.1) bc
    (by filter_upwards [r.up _ h x m₀ m.1, bc, sum.sum] with _ a b c using a b _ _ c.2.2.1)
    (fun w ⟨g, a, e⟩ => cl w (e ▸ D.R_primeSet.stable g (D.K_le_F a) _ hw))
    (fun j => (em (j ∈ s)).elim (one false j) fun n => one true j (Finset.mem_compl.2 n)) hk hu
  simp only [← coeff_map] at lim ⊢
  have := (sum.block (lim false).1 (lim false).2 (hP.map x) k).mul (sum.block (lim true).1 (lim true).2 (hQ.map x) k) i
  simp only [cond, Finset.prod_mul_prod_compl, map_one, one_pow, one_mul, comp_X] at this
  rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, map_pow x]
  exact this.congr (up.mono fun m e => by rw [e])

end Raw

end ArtinSoluble.L.Cut
