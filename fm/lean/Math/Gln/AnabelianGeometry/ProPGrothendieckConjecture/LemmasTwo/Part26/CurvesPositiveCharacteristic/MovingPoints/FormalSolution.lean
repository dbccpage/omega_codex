import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.MovingPoints.LinearPart

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res PowerSeries Finsupp AbsoluteGrothendieck.ClassGroupPTorsion.C
open Matrix hiding single
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
theorem fs_of : HS → ExpansionAtPlace → RiemannRochWithForms → ContractionStatement → NonspecialPointsExist → FormalSolutionExists := by
  intro hs hx rk nw ns p _ k _ _ _ Y d x dx g t K hg ht hK n n0 n2
  obtain ⟨-, -, fi, -, H⟩ := hs p k Y d x dx
  obtain ⟨h1, h2⟩ := H t ht
  replace rk := rk p k Y d x dx g t K hg ht hK
  obtain ⟨P, pi, hP⟩ := ns p k Y d x dx g t K hg ht hK fi.toFinset
  choose c hc using fun o => not_not.1 fun z => (hP o).1 (fi.mem_toFinset.2 z)
  choose θ hθ using fun o => (functionFieldAuxiliaryStatement_of hs hx p k Y d x dx _ _ (hc o)).1
  have du : ∀ o, d (x - algebraMap k _ (c o)) = 1 := fun o => by simp [dx]
  obtain ⟨N, N1, N2⟩ : ∃ N : Option (Fin g) → ℕ, N none = 1 ∧ ∀ i, N (some i) = n := ⟨fun o => o.elim 1 fun _ => n, rfl, fun _ => rfl⟩
  have N0 : ∀ o, (N o : k) ≠ 0 := fun o => by cases o <;> simp [N1, N2, n0]
  have e1 : ∀ (m : _ → ℤ) j, (∑ i, single (P i) (m i) : Dv k Y.F) (P j) = m j := fun m j => by simp [Finsupp.single_apply, pi.eq_iff, -Fintype.sum_option]
  have e0 : ∀ (m : _ → ℤ), ∀ V ∉ Set.range P, (∑ i, single (P i) (m i) : Dv k Y.F) V = 0 := fun m V c => by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun e => c ⟨i, e.symm⟩
  have dg : ∀ m : _ → ℤ, deg (∑ i, single (P i) (m i) : Dv k Y.F) = ∑ i, m i := fun m => (map_sum (AddMonoidHom.mk' deg deg_add) _ _).trans (Finset.sum_congr rfl fun i _ => deg_single _ _)
  have E : ∀ o V, (∑ i, single (P i) 1 - single (P o) 1 : Dv k Y.F) V = if V ∈ Set.range P ∧ P o ≠ V then 1 else 0 := fun o V => by
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    by_cases u : V ∈ Set.range P
    · obtain ⟨j, rfl⟩ := u
      rw [e1]; by_cases z : P o = P j <;> simp [z]
    · rw [e0 _ V u, if_neg fun e => u ⟨o, e⟩, if_neg fun e => u e.1, sub_zero]
  have ap : ∀ m : _ → ℤ, ∃ f, f ≠ 0 ∧ ∀ o, ord (P o) f = m o := fun m => (approx (Finset.univ.image P) 0 (∑ i, single (P i) (m i) : Dv k Y.F)).imp fun f u =>
    ⟨by simpa using (u (P none) (by simp)).1, fun o => by simpa only [e1, Pi.zero_apply, sub_zero] using (u (P o) (by simp)).2⟩
  let π (o) (b) : k⟦X⟧ := PowerSeries.mk fun j => (θ o b).coeff j
  have π1 : ∀ o, ∀ b ∈ (P o).1, θ o b = HahnSeries.ofPowerSeries ℤ k (π o b) := fun o b m => HahnSeries.ext (funext fun j => by
    rw [PowerSeries.coeff_coe]
    split_ifs with l
    exacts [((hθ o).2.2 b 0).1 (sd_0.1 m) j l, by rw [coeff_mk, Int.natAbs_of_nonneg (not_lt.1 l)]])
  obtain ⟨ε, ε1⟩ : ∃ ε : _ → Y.F →ₗ[k] k, ∀ o b, ε o b = (θ o b).coeff 0 := ⟨fun o => ⟨⟨fun b => (θ o b).coeff 0, by simp⟩, fun c a => coeff_laurentExpansion_smul₂ _ c a _⟩, fun _ _ => rfl⟩
  have π0 : ∀ o b, constantCoeff (π o b) = ε o b := fun o b => by simp [π, ε1]
  have π2 : ∀ o a r, coeff 1 (π o (coeff r (t a))) = (r + 1 : ℕ) * ε o (coeff (r + 1) (t a)) := fun o a r => by
    have := (functionFieldAuxiliaryStatement_of hs hx p k Y d x dx _ _ (hc o)).2 _ (hθ o) (coeff r (t a)) 0
    rw [du, div_one, h1, ← ε1, ← Nat.cast_succ, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at this
    simp [this, π, -Nat.cast_add]
  have z1 : ∀ o, ∀ b ∈ (P o).1, OrderAtPlaceBound (P o) 1 b ↔ ε o b = 0 := fun o b m => by
    rw [(hθ o).2.2, ε1]
    exact ⟨fun u => u 0 one_pos, fun u j l => (eq_or_ne j 0).elim (· ▸ u) fun _ => ((hθ o).2.2 b 0).1 (sd_0.1 m) j (by omega)⟩
  have ge : ∀ o, ∀ a ∈ (P o).1, ∀ m : ℕ, OrderAtPlaceBound (P o) m a ↔ ∀ r < m, ε o (coeff r (t a)) = 0 := fun o a u m => ((h2 _ _ (hc o) a u).2 m).trans (forall₂_congr fun r _ => by
    rw [HasValueAtPlace₉, map_zero, sub_zero, val_lt_one_iff]
    exact z1 o _ ((h2 _ _ (hc o) a u).1 r))
  obtain ⟨y, y0, y1⟩ := ap fun o => N o
  obtain ⟨D, hD⟩ : ∃ D : Dv k Y.F, D = ∑ i, single (P i) (N i : ℤ) - dv k y := ⟨_, rfl⟩
  have D1 : deg D = n * g + 1 := by rw [hD, deg_sub, deg_principal_divisor_eq_zero₃, dg]; simp [N1, N2, add_comm, mul_comm]
  have D2 : ∀ o, ∀ a ∈ LL D, a ∈ (P o).1 := fun o a u => sd_0.2 (by simpa only [hD, Finsupp.sub_apply, e1, principalDivisor_apply₂, y1, sub_self, neg_zero] using mem_riemannRochSpace_iff_forall_ord_ge.1 u (P o))
  have D3 : ∀ V ∉ Set.range P, -D V = ord V y := fun V u => by rw [hD, Finsupp.sub_apply, e0 _ V u, principalDivisor_apply₂, zero_sub, neg_neg]
  have y2 : y ∈ LL D := .inr fun V => by
    by_cases u : V ∈ Set.range P
    · obtain ⟨o, rfl⟩ := u
      rw [hD, Finsupp.sub_apply, e1, principalDivisor_apply₂, y1]; omega
    · exact (D3 V u).le
  have ng : 2 * g ≤ n * g := Nat.mul_le_mul_right g n2
  obtain ⟨m, hm⟩ : ∃ m, m + g = n * g + 1 := ⟨_, Nat.sub_add_cancel (by omega)⟩
  obtain ⟨v, v1, v2, rfl⟩ : ∃ v : Fin (m + 1) → Y.F, LinearIndependent k v ∧ (∀ a, v a ∈ LL D) ∧ v 0 = y := by
    have := riemannRoch_of_two_mul_genus_sub_one_le_deg hg (D := D) (by rw [D1, ← Nat.cast_mul]; omega)
    rw [D1, ← Nat.cast_mul] at this
    obtain ⟨v, a, b⟩ := exists_linearIndependent_fin_zero_eq (k := k) (x := (⟨y, (mem_riemannRochSpace D y).2 y2⟩ : RiemannRochSubmodule₅ D)) (fun z => y0 (congrArg Subtype.val z)) m (by rw [← riemannRochDim_eq_finrank]; omega)
    exact ⟨_, a.map' _ (RiemannRochSubmodule₅ D).ker_subtype, fun i => (mem_riemannRochSpace D _).1 (v i).2, congrArg Subtype.val b⟩
  have y3 := fun o => (ge o _ (D2 o _ y2) (N o)).1 (.inr (y1 o).ge)
  let e : Fin (m + 1) ⊕ Option (Fin g) ≃ (Σ o, Fin (N o)) ⊕ Bool := Fintype.equivOfCardEq (by simp [N1, N2, mul_comm g]; omega)
  let f (j : Σ o, Fin (N o)) (a) := π j.1 (coeff j.2 (t (v a)))
  have R : ∀ o, FsR Sigma.fst 0 o (fun j a => constantCoeff (f j a)) fun j => coeff 1 (f j 0) := fun o μ ν a b s => by
    replace s : ∀ o, ∀ r < N o, ε o (coeff r (t (∑ a, μ a • v a))) + ν o * ((r + 1 : ℕ) * ε o (coeff (r + 1) (t (v 0)))) = 0 := fun o r l => by
      simpa only [f, π0, π2, map_sum, map_smul, coeff_smul, smul_eq_mul] using s ⟨o, r, l⟩
    have u := (mem_riemannRochSpace D _).1 (sum_mem fun a (_ : a ∈ Finset.univ) => Submodule.smul_mem _ (μ a) ((mem_riemannRochSpace D _).2 (v2 a)))
    obtain ⟨z, w⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, (mem_riemannRochSpace _ _).2 (.inr fun V => by rw [E, ord_one]; omega)⟩ : RiemannRochSubmodule₅ _) fun z => one_ne_zero (congrArg Subtype.val z)).1 (hP o).2
      ⟨(∑ a, μ a • v a) * (v 0)⁻¹, (mem_riemannRochSpace _ _).2 (mem_riemannRochSpace_iff_forall_ord_ge.2 fun V => by
        refine sd_up (mul_eq_zero_or_add_le_ord_mul₂ (A := ord V (v 0) - _) (show OrderAtPlaceBound _ _ _ from ?_) (.inr (ord_inv V _).ge)) (le_of_eq ((add_neg_eq_iff_eq_add.2 (sub_eq_neg_add _ _)).symm))
        rw [E]
        by_cases q : V ∈ Set.range P
        · obtain ⟨j, rfl⟩ := q
          by_cases q : o = j
          · exact sd_up ((ge j _ (D2 j _ u) _).2 fun r l => by simpa [← q, b] using s j r l) (by rw [y1]; omega)
          · exact sd_up ((ge j _ (D2 j _ u) (N j - 1)).2 fun r l => by simpa [y3 j (r + 1) (by omega)] using s j r (by omega)) (by rw [y1, if_pos ⟨⟨j, rfl⟩, pi.ne q⟩]; omega)
        exact sd_up (mem_riemannRochSpace_iff_forall_ord_ge.1 u V) (by rw [D3 V q]; omega))⟩
    replace w := (eq_mul_inv_iff_mul_eq₀ y0).1 (show z • (1 : Y.F) = _ from congrArg Subtype.val w)
    obtain rfl : μ = 0 := by
      have := Fintype.linearIndependent_iff.1 v1 (μ - Pi.single 0 z) (by simp [sub_smul, ← w, Pi.single_apply])
      obtain rfl : z = 0 := by simpa [a] using this 0
      exact funext fun i => by simpa using this i
    refine ⟨rfl, funext fun j => ?_⟩
    have q : N j - 1 + 1 = N j := Nat.succ_pred_eq_of_ne_zero fun z : N j = 0 => N0 j (by rw [z, Nat.cast_zero])
    have := s j (N j - 1) (by omega)
    rw [q] at this
    simpa [N0, show ε j (coeff (N j) (t (v 0))) ≠ 0 from fun z => ((ge j _ (D2 j _ y2) (N j + 1)).2 (Nat.forall_lt_succ_right.2 ⟨y3 j, z⟩)).elim y0 fun l => by rw [y1] at l; omega] using this
  obtain ⟨φ, l, φ1, l1, l2, l3⟩ := fs_sol e _ _ none nw f (fun j => (π0 _ _).trans (y3 _ _ j.2.2)) R
  choose Ψ Ψ1 using fun o => fs_ex (φ1 o).1 (φ1 o).2
  obtain ⟨ψ, ψ1⟩ : ∃ ψ : _ → Y.F →ₐ[k] LaurentSeries k, ∀ o, ∀ b ∈ (P o).1, ψ o b = HahnSeries.ofPowerSeries ℤ k (φ o (π o b)) := ⟨fun o => ⟨(Ψ o).comp (θ o), fun a => by
    have : algebraMap k (LaurentSeries k) a = HahnSeries.ofPowerSeries ℤ k (algebraMap k _ a) := by rw [HahnSeries.algebraMap_apply']
    exact (congrArg (Ψ o) ((θ o).commutes a)).trans (by rw [this, Ψ1, (φ o).commutes])⟩, fun o b u => (congrArg (Ψ o) (π1 o b u)).trans (Ψ1 o _)⟩
  have co : ∀ o μ r, CoefficientAlongGraph t (ψ o) μ v r = ∑ a, μ a * HahnSeries.ofPowerSeries ℤ k (φ o (π o (coeff r (t (v a))))) := fun o μ r =>
    Finset.sum_congr rfl fun a _ => by rw [ψ1 o _ ((h2 _ _ (hc o) _ (D2 o _ (v2 a))).1 r)]
  have c0 : ∀ o, ∀ r < N o, CoefficientAlongGraph t (ψ o) (fun a => HahnSeries.ofPowerSeries ℤ k (l a)) v r = 0 := fun o r u => by
    simpa only [co, map_sum, map_mul, map_zero] using congrArg (HahnSeries.ofPowerSeries ℤ k) (l3 ⟨o, r, u⟩)
  refine ⟨ψ, fun o o' q => by_contra fun z => ?_, ?_, D, m, v, _, D1, v1, v2, by simp only [l1, map_one], c0 _ _ (by omega), fun i r u => c0 _ _ (by rwa [N2]), fun _ μ ν a b s => ?_⟩
  · obtain ⟨a, a0, a1⟩ := ap (Pi.single o 1)
    have m : ∀ j, a ∈ (P j).1 := fun j => (mem_iff_ord _ _).2 (by rw [a1, Pi.single_apply]; omega)
    have := congrArg constantCoeff (HahnSeries.ofPowerSeries_injective ((ψ1 o' a (m _)).symm.trans (q ▸ ψ1 o a (m _))))
    rw [fs_c0 (φ1 _).1, fs_c0 (φ1 _).1, π0, π0, (z1 o a (m _)).1 (.inr (by simp [a1])), ← z1 _ a (m _)] at this
    simpa [a1, Ne.symm z] using this.resolve_left a0
  · have u := rk 0
    have u' := rk (∑ i, single (P i) 1 - single (P none) 1)
    rw [riemannRochDim_zero, sub_zero, deg_zero] at u
    rw [(hP none).2, deg_sub, dg, deg_single, show ∑ _ : Option (Fin g), (1 : ℤ) = g + 1 by simp] at u'
    have := finiteDimensional_riemannRochSpace₂ K
    let w := Module.finBasisOfFinrankEq k (RiemannRochSubmodule₅ K) (show _ = g by rw [← riemannRochDim_eq_finrank]; omega)
    have K0 : ∀ o, K (P o) = 0 := fun o => by rw [(hK _ _ (hc o)).2, du, ord_one, neg_zero]
    have m : ∀ o (a : RiemannRochSubmodule₅ K), a.1 ∈ (P o).1 := fun o a => sd_0.2 (by simpa only [K0, neg_zero] using mem_riemannRochSpace_iff_forall_ord_ge.1 ((mem_riemannRochSpace K _).1 a.2) (P o))
    refine ⟨fun j => w j, fun j => (mem_riemannRochSpace K _).1 (w j).2, ?_⟩
    simp only [ψ1 _ _ (m _ _)]
    let B := of fun i j => φ (some i) (π (some i) (w j))
    refine ne_of_eq_of_ne (by congr) (fs_up B fun z => ?_)
    obtain ⟨s, s0, s1⟩ := (exists_mulVec_eq_zero_iff (M := B.map constantCoeff)).2 (by convert z)
    have a0 : (∑ j, s j • w j).1 ≠ 0 := fun z => s0 (funext (Fintype.linearIndependent_iff.1 w.linearIndependent s (Subtype.ext z)))
    refine absurd ((riemannRochDim_pos_iff (K - (∑ i, single (P i) 1 - single (P none) 1))).2 ⟨_, a0, fun V => ?_⟩) (by omega)
    rw [Finsupp.sub_apply, E]
    split_ifs with q
    · obtain ⟨⟨_ | i, rfl⟩, q⟩ := q
      · exact absurd rfl q
      rw [K0]
      exact ((z1 _ _ (m _ _)).2 (by simpa [B, mulVec, dotProduct, fs_c0 (φ1 _).1, π0, mul_comm] using congrFun s1 i)).resolve_left a0
    · rw [sub_zero]
      exact ((mem_riemannRochSpace K _).1 (Subtype.prop _)).resolve_left a0 V
  have := fs_up (linearPartMatrix e Sigma.fst 0 none (fun j a => φ j.1 (f j a)) fun j => (j.2 + 1 : ℕ) * ∑ a, l a * φ j.1 (π j.1 (coeff (j.2 + 1) (t (v a))))) (by
    rw [fs_mp]
    convert (det_linearPartMatrix_ne_zero_iff e _ _ _ _ _).2 (R none) using 4 with j j
    · simp only [fs_c0 (φ1 _).1]
    rw [π2, map_mul, map_natCast, map_sum, Finset.sum_eq_single 0 (fun a _ u => by rw [map_mul, l2 a u, zero_mul]) (by simp), l1, one_mul, fs_c0 (φ1 _).1, π0])
  rw [fs_mp] at this
  refine ((det_linearPartMatrix_ne_zero_iff e _ _ _ _ _).1 (by convert this) μ (·.elim 0 ν) a rfl ?_).imp_right fun z => funext fun i => congrFun z (some i)
  rintro ⟨_ | i, r, u⟩
  · obtain rfl : r = 0 := by omega
    simpa [co, f] using b
  simpa [co, mul_assoc] using s i r (N2 i ▸ u)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
