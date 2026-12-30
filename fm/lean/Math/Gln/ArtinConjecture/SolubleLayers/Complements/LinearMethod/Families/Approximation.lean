import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.LimitAndDivision
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}

open Polynomial in
theorem Approx.exists_aux {st : ℕ → Stage B ν S} {X : Forms B W L A} (ap : Approx W st X.S₀)
    (eu : ∀ v, Place.ofSeq p v ∉ X.S₀ → ∀ i, ∃ a, ∀ x ∈ X.pts, HasLim (fun m => ((X.π x m).H B.ι (v m)).coeff i) (x a))
    (cs : ∀ (n : ℕ → ℕ) (g : ℕ → L.toSubgroup), ∃ a, ∀ x ∈ X.pts, HasLim (fun m => (n m : ℂ_[p]) * ν (g m)) (x a)) :
    ∃ P : A[X], P.coeff 0 = 1 ∧ ∀ x ∈ X.pts, ∀ χ, HasLim (fun m => (st m).aux (X.π x m) χ) (P.eval₂ x (algebraMap ℂ_[p] _ (χ (edge B L S).γ))) := by
  choose a ha using fun t => eu _ (ap.q_out t)
  choose g hg using fun t m => (st m).ν_range _ ((st m).φ_mem t)
  choose b hb using fun t => cs (fun m => ((st m).q t).char ^ t.toNat) (g t)
  refine ⟨∏ t, (∑ i ∈ Finset.range W.N, C (a t (i + 1)) * (C (b t) * .X) ^ (i + 1) + 1), by simp [coeff_zero_eq_eval_zero, eval_finset_sum], fun x hx χ => ?_⟩
  obtain ⟨_, -, hπ⟩ := X.lim x hx
  simp only [eval₂_finset_prod, eval₂_add, eval₂_finset_sum, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, eval₂_one]
  refine .prod _ fun t _ => ?_
  have := (hb t x hx).mul (hasLim_const_iff.2 (((Units.continuous_val.comp (map_continuous χ)).tendsto _).comp (ap.φ_lim t)))
  refine ((HasLim.sum _ fun i _ => (ha t (i + 1) x hx).mul (this.pow (i + 1))).add .one).congr (hπ.basic.mono fun m h => ?_)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (h.natDegree_le _)), Finset.sum_range_succ', h.coeff_zero, Stage.tw, hg]
  simp only [Nat.cast_pow, Function.comp, mul_assoc, pow_zero, mul_one]

end ArtinSoluble.L.Fam
