import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.CurveTowers.W.X
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver l3_ev l1_ne)
open scoped Pointwise
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₉ {E : Type} [Field E] {W : ValuationSubring E} {a : E} : W.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ W :=
  ⟨fun h => or_iff_not_imp_left.2 fun a0 => inv_notMem_of_valuation_lt_one h a0, fun h => h.elim (fun e => by simp [e]) fun n => by_contra fun c => n (p1_inv c)⟩
theorem x3_p1 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {π : Γ} (h : π < 1) {e : ℤ} (o : 0 ≤ e) : π ^ e ≤ 1 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le o
  rw [zpow_natCast]
  exact pow_le_one₀ zero_le h.le
theorem x3_p2 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {π : Γ} (h : π < 1) {e : ℤ} (o : 0 < e) : π ^ e < 1 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le o.le
  rw [zpow_natCast]
  exact pow_lt_one₀ zero_le h (by rintro rfl; simp at o)
theorem x3_q {E : Type} [Field E] {W : ValuationSubring E} {ψ h s : E} {a b : ℤ} {M : ℕ} (s0 : W.valuation s ≠ 0) (u : W.valuation ψ ≤ W.valuation s ^ a) (v : W.valuation h = W.valuation s ^ (M • b)) :
    W.valuation (ψ ^ M / h) ≤ W.valuation s ^ ((M : ℤ) * (a - b)) := by
  have e : W.valuation s ^ ((M : ℤ) * (a - b)) = (W.valuation s ^ a) ^ M / W.valuation s ^ (M • b) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_sub₀ s0, nsmul_eq_mul]
    congr 1; ring
  rw [e, map_div₀, map_pow, v, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (pow_le_pow_left₀ zero_le u M) le_rfl
variable {p : ℕ} {X : S.CharPTower p} {V : Subgroup X.F} {W : ValuationSubring X.E} {a ψ : X.E} {c : X.k}
theorem x3_sl (γ : X.F) : (γ • W).valuation (γ • a) < 1 ↔ W.valuation a < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₉, valuation_lt_one_iff_eq_zero_or_inv_notMem₉, smul_eq_zero_iff_eq, ← smul_inv'', ValuationSubring.smul_mem_pointwise_smul_iff]
theorem ev_smul_smul_iff (γ : X.F) : X.HasValueAtPlace₈ (γ • W) (γ • a) c ↔ X.HasValueAtPlace₈ W a c := by
  unfold CharPTower.HasValueAtPlace₈
  rw [← x3_sl γ (a := a - algebraMap _ _ c), smul_sub, smul_algebraMap]
theorem x3_mem {γ : X.F} (h : X.IsFixedBySubgroup₆ V a) (m : γ ∈ V) : a ∈ γ • W ↔ a ∈ W := by
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, h _ (inv_mem m)]
theorem ev_algebraMap_self (W : ValuationSubring X.E) (c : X.k) : X.HasValueAtPlace₈ W (algebraMap _ _ c) c := by simp [CharPTower.HasValueAtPlace₈]
theorem distinct_orbits_vecCons {n : ℕ} {S : Fin n → ValuationSubring X.E} (h : PlacesInDistinctOrbits X V S) (o : PlaceCondition X V S W) : PlacesInDistinctOrbits X V (Matrix.vecCons W S) :=
  Fin.forall_fin_succ.2 ⟨⟨o.1, Fin.forall_fin_succ.2 ⟨fun _ _ _ => rfl, fun j γ m e => (o.2 j γ⁻¹ (inv_mem m) (inv_smul_eq_iff.2 e.symm)).elim⟩⟩,
    fun i => ⟨(h i).1, Fin.forall_fin_succ.2 ⟨fun γ m e => (o.2 i γ m e).elim, fun j γ m e => congrArg _ ((h i).2 j γ m e)⟩⟩⟩
theorem off_orbits_vecCons_iff {n : ℕ} {S : Fin n → ValuationSubring X.E} {U : ValuationSubring X.E} : PlaceCondition X V (Matrix.vecCons W S) U ↔ (∀ γ ∈ V, γ • W ≠ U) ∧ PlaceCondition X V S U :=
  ⟨fun h => ⟨h.2 0, h.1, fun i => h.2 i.succ⟩, fun h => ⟨h.2.1, Fin.cases h.1 h.2.2⟩⟩
theorem x3_z (pa : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s) (tor : ∀ n (S : Fin n → ValuationSubring X.E) (d : Fin n → ℤ), PlacesInDistinctOrbits X V S → ∑ i, d i = 0 → ∃ M ≠ (0 : ℕ), ∃ a, HasDivisor₂ X V S (M • d) a)
    {n : ℕ} {T : Fin n → ValuationSubring X.E} {d : Fin n → ℤ} (ds : PlacesInDistinctOrbits X V T) (f : X.IsFixedBySubgroup₆ V ψ) (b : ∀ i s, X.IsParameterAtPlace (T i) s → (T i).valuation ψ ≤ (T i).valuation s ^ d i)
    (o : ∀ W, PlaceCondition X V T W → ψ ∈ W) (pos : 0 < ∑ i, d i) : ψ = 0 := by
  obtain ⟨i0, -⟩ : ∃ i0, 0 < d i0 := by
    by_contra c
    exact absurd pos (not_lt.2 (Finset.sum_nonpos fun i _ => not_lt.1 (not_exists.1 c i)))
  obtain ⟨M, M0, h, hf, ho, hu⟩ := tor n T (fun i => d i - if i = i0 then ∑ i, d i else 0) ds (by simp [Finset.sum_sub_distrib])
  have fq : X.IsFixedBySubgroup₆ V (ψ ^ M / h) := fun γ m => by rw [smul_div₀', smul_pow', f γ m, hf γ m]
  have loc : ∀ i s, X.IsParameterAtPlace (T i) s → (T i).valuation (ψ ^ M / h) ≤ (T i).valuation s ^ ((M : ℤ) * if i = i0 then ∑ i, d i else 0) := fun i s g => by
    have := x3_q (l1_ne g) (b i s g) (ho i s g)
    rwa [sub_sub_cancel] at this
  obtain ⟨c, hc⟩ := p1_con (k := X.k) (a := ψ ^ M / h) fun W w => by
    by_cases q : PlaceCondition X V T W
    · rw [← W.valuation_le_one_iff, map_div₀, hu W q, div_one, map_pow]
      exact pow_le_one₀ zero_le ((W.valuation_le_one_iff _).2 (o W q))
    · obtain ⟨i, γ, m, rfl⟩ : ∃ i, ∃ γ ∈ V, γ • T i = W := by
        by_contra c
        exact q ⟨w, fun i γ m e => c ⟨i, γ, m, e⟩⟩
      obtain ⟨s, g⟩ := pa _ (ds i).1
      rw [x3_mem fq m, ← ValuationSubring.valuation_le_one_iff]
      refine (loc i s g).trans (x3_p1 g.2.2.1 ?_)
      split_ifs
      exacts [mul_nonneg (Int.natCast_nonneg _) pos.le, by simp]
  obtain ⟨s, g⟩ := pa _ (ds i0).1
  have l : (T i0).valuation (ψ ^ M / h) < 1 := (loc i0 s g).trans_lt (x3_p2 g.2.2.1 (by rw [if_pos rfl]; exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero M0) pos))
  have c0 : c = 0 := place_residue_unique (ds i0).1 (x := ψ ^ M / h) (by simp [hc]) (by simpa using l)
  have h0 : h ≠ 0 := fun e => by
    have := ho i0 s g
    rw [e, map_zero] at this
    exact zpow_ne_zero _ (l1_ne g) this.symm
  rw [c0, map_zero, div_eq_zero_iff] at hc
  exact pow_eq_zero_iff M0 |>.1 (hc.resolve_right h0)
end ProPGrothendieck.CurveTowers.W
