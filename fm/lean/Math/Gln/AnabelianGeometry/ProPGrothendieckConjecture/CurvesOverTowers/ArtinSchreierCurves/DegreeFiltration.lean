import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.CurveEquation
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Polynomial Module
open scoped Classical
section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] (w : V → ℕ) (M : ℕ → Submodule k V)
def IsDegreeFiltration : Prop := (∀ g n, g ∈ M n ↔ g = 0 ∨ w g < n) ∧ ∀ g ≠ 0, ∀ h ∈ M (w g + 1), ∃ c : k, h - c • g ∈ M (w g)
variable {w M} (f : IsDegreeFiltration w M) (I : Submodule k V)
include f
theorem IsDegreeFiltration.mo (n) : M n ≤ M (n + 1) := fun g m => (f.1 _ _).2 (((f.1 _ _).1 m).imp_right Nat.lt_succ_of_lt)
theorem IsDegreeFiltration.no {n} (h : ¬ ∃ g ∈ I, g ≠ 0 ∧ w g = n) : I ⊓ M (n + 1) = I ⊓ M n := le_antisymm (fun g m => ⟨m.1, (f.1 _ _).2 (or_iff_not_imp_left.2 fun o =>
  (Nat.le_of_lt_succ (((f.1 _ _).1 m.2).resolve_left o)).lt_of_ne fun e => h ⟨g, m.1, o, e⟩)⟩) (inf_le_inf_left _ (f.mo n))
theorem IsDegreeFiltration.st (n) : Module.Finite k ↥(I ⊓ M n) ∧ finrank k ↥(I ⊓ M (n + 1)) = finrank k ↥(I ⊓ M n) + if ∃ g ∈ I, g ≠ 0 ∧ w g = n then 1 else 0 := by
  have a : ∀ g ∈ I, g ≠ 0 → I ⊓ M (w g + 1) = I ⊓ M (w g) ⊔ .span k {g} := fun g m o => le_antisymm (fun h q => (f.2 g o h q.2).elim fun c e => Submodule.mem_sup.2 ⟨h - c • g, Submodule.mem_inf.2 ⟨sub_mem q.1 (I.smul_mem c m), e⟩, _, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, sub_add_cancel ..⟩)
    (sup_le (inf_le_inf_left _ (f.mo _)) ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨m, (f.1 _ _).2 (.inr (by simp))⟩))
  have b : Module.Finite k ↥(I ⊓ M n) := by
    induction n with
    | zero => rw [show I ⊓ M 0 = ⊥ from bot_unique fun g m => by simpa using (f.1 _ _).1 m.2]; infer_instance
    | succ n ih =>
      by_cases h : ∃ g ∈ I, g ≠ 0 ∧ w g = n
      · obtain ⟨g, m, o, rfl⟩ := h; rw [a g m o]; infer_instance
      · rwa [f.no I h]
  refine ⟨b, ?_⟩
  split_ifs with h
  · obtain ⟨g, m, o, rfl⟩ := h
    rw [a g m o, ← finrank_span_singleton (K := k) o, ← Submodule.finrank_sup_add_finrank_inf_eq, disjoint_iff.1 (Submodule.disjoint_span_singleton_of_notMem fun q => by simpa [o] using (f.1 _ _).1 q.2), finrank_bot, add_zero]
  · rw [f.no I h, add_zero]
theorem IsDegreeFiltration.ev [Module.Finite k (V ⧸ I)] : ∃ n₀, ∀ n ≥ n₀, finrank k ↥(I ⊓ M n) + finrank k (V ⧸ I) = finrank k ↥(⊤ ⊓ M n) := by
  have mo := monotone_nat_of_le_succ f.mo
  obtain ⟨n₀, h⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨fun n => (M n).map I.mkQ, fun a b l => Submodule.map_mono (mo l)⟩
  refine ⟨n₀, fun n l => ?_⟩
  have := (f.st ⊤ n).1
  rw [top_inf_eq] at this ⊢
  rw [← (I.mkQ.domRestrict (M n)).finrank_range_add_finrank_ker, add_comm, LinearMap.range_domRestrict, show (M n).map I.mkQ = ⊤ from top_unique (I.mkQ_surjective.forall.2 fun g _ =>
    ((h _ (le_add_right l)).symm.trans (h n l)).le ⟨g, (f.1 g (n + (w g + 1))).2 (.inr (by omega)), rfl⟩), finrank_top, LinearMap.ker_domRestrict, Submodule.ker_mkQ, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm]
omit f in
theorem add_le_add_of_step_le_of_eventually_eq {l : ℕ → ℕ} {a b n₀ : ℕ} (h : ∀ n, l (n + 1) ≤ l n + 1) (e : ∀ n ≥ n₀, l n + a = n + b) (n) : n + b ≤ l n + a ∧ ((∀ m ≥ n, l (m + 1) = l m + 1) → l n + a = n + b) := by
  have k : ∀ j, l (n + j) ≤ l n + j ∧ ((∀ m ≥ n, l (m + 1) = l m + 1) → l (n + j) = l n + j) := fun j => j.rec ⟨le_rfl, fun _ => rfl⟩ fun j q => ⟨(h _).trans (Nat.succ_le_succ q.1), fun o => (o _ le_self_add).trans (congrArg _ (q.2 o))⟩
  have := e (n + n₀) le_add_self
  exact ⟨by have := (k n₀).1; omega, fun o => by have := (k n₀).2 o; omega⟩
end
theorem exists_valuation_one_lt_of_transcendental {k R : Type} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {s : R} (h : Transcendental k s) : ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation R Γ), 1 < v s ∧ ∀ c ≠ 0, ∀ g, v ((c : k) • g) = v g := by
  have : algebraMap R (FractionRing R) s ∉ (integralClosure (Subring.closure (Set.range (algebraMap k (FractionRing R)))) (FractionRing R)).toSubring := fun q => by
    rw [← RingHom.coe_range, Subring.closure_eq] at q
    exact h ((isAlgebraic_algebraMap_iff (IsFractionRing.injective R (FractionRing R))).1
      (((RingEquiv.ofBijective (algebraMap k (FractionRing R)).rangeRestrict ⟨RingHom.injective _, RingHom.rangeRestrict_surjective _⟩).isIntegral_iff rfl _).2 q).isAlgebraic)
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at this
  obtain ⟨V, n⟩ := not_forall.1 this
  have l : ∀ c, V.1.valuation (algebraMap k _ c) ≤ 1 := fun c => (V.1.valuation_le_one_iff _).2 (V.2 ⟨c, rfl⟩)
  refine ⟨_, _, V.1.valuation.comap (algebraMap _ _), not_le.1 (mt (V.1.valuation_le_one_iff _).1 n), fun c o g => ?_⟩
  rw [Algebra.smul_def, map_mul, Valuation.comap_apply _ _ (algebraMap _ _ c), ← IsScalarTower.algebraMap_apply, eq_one_of_one_le_mul_left (l c) (l c⁻¹) (by rw [← map_mul, ← map_mul, mul_inv_cancel₀ o, map_one, map_one]), one_mul]
variable {p : ℕ} [hp : Fact p.Prime] {κ : ArtinSchreierExponent₂ p}
variable (κ) in
set_option maxHeartbeats 800000 in
theorem exists_isDegreeFiltration_range_closure : ∃ (w : Rb κ → ℕ) (M : ℕ → Submodule (PrimeFieldAlgClosure p) (Rb κ)), IsDegreeFiltration w M ∧ (∀ g ≠ 0, ∀ h ≠ 0, w (g * h) = w g + w h) ∧ ∀ n, (∃ g ≠ 0, w g = n) ↔ n ∈ AddSubmonoid.closure {p, κ.ν} := by
  let B := (AdjoinRoot.powerBasis' (artinSchreier_monic_natDegree (κ := κ)).1)
  obtain ⟨Γ, _, v, S1, c1⟩ := exists_valuation_one_lt_of_transcendental (k := PrimeFieldAlgClosure p) (s := (a1_S : Rb κ)) (have := Module.Free.of_basis B.basis; (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective (PrimeFieldAlgClosure p)[X] (Rb κ))).2 (transcendental_X (PrimeFieldAlgClosure p)))
  have p0 := hp.1.ne_zero
  have vY : v a1_Y ^ p = v a1_S ^ κ.ν := by
    have r := congrArg v (a1_r (κ := κ))
    have : 1 < v a1_Y := not_le.1 fun q => (one_lt_pow₀ S1 κ.ne).not_ge (by rw [← map_pow, r]; exact v.map_sub_le (by rw [map_pow]; exact pow_le_one' q _) q)
    rw [← map_pow v a1_S, r, v.map_sub_eq_of_lt_left (by rw [map_pow v]; exact lt_self_pow₀ this hp.1.one_lt), map_pow v]
  have vm : ∀ i j, v (a1_S ^ i * a1_Y ^ j) ^ p = v a1_S ^ (i * p + j * κ.ν) := fun i j => by rw [map_mul, map_pow v, map_pow v, mul_pow, pow_right_comm (v a1_Y), vY, pow_add, pow_mul, pow_mul']
  let b := (basisMonomials (PrimeFieldAlgClosure p)).smulTower B.basis
  have vb : ∀ x, v (b x) ^ p = v a1_S ^ (x.1 * p + x.2 * κ.ν) := fun x => by
    rw [← vm, Basis.smulTower_apply, B.basis_eq_pow, Algebra.smul_def, show basisMonomials (PrimeFieldAlgClosure p) x.1 = X ^ x.1 from (congrFun (coe_basisMonomials _) _).trans (monomial_one_right_eq_X_pow _), map_pow (algebraMap _ _)]; rfl
  have sm := pow_right_strictMono₀ S1
  have ij : ∀ x y : ℕ × Fin B.dim, x.1 * p + x.2 * κ.ν = y.1 * p + y.2 * κ.ν → x = y := fun x y e => by
    have : x.2.1 = y.2.1 := (Nat.ModEq.cancel_right_of_coprime ((hp.1.coprime_iff_not_dvd).2 κ.nd) (by simpa [Nat.ModEq] using congrArg (· % p) e)).eq_of_lt_of_lt (x.2.2.trans_eq artinSchreier_monic_natDegree.2) (y.2.2.trans_eq artinSchreier_monic_natDegree.2)
    rw [this] at e; exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.1.pos (add_right_cancel e)) (Fin.ext this)
  have b0 : ∀ x, v (b x) ≠ 0 := fun x o => pow_ne_zero _ (zero_lt_one.trans S1).ne' ((vb x).symm.trans (by rw [o, zero_pow p0]))
  have : Nonempty (Fin B.dim) := ⟨⟨0, hp.1.pos.trans_eq artinSchreier_monic_natDegree.2.symm⟩⟩
  choose! x c c0 lt using fun g (o : g ≠ 0) => show ∃ x, ∃ c ≠ (0 : PrimeFieldAlgClosure p), v (g - c • b x) < v (b x) by
    obtain ⟨x, m, mx⟩ := (b.repr g).support.exists_max_image (fun x => x.1 * p + x.2 * κ.ν) (Finsupp.support_nonempty_iff.2 (by simpa))
    refine ⟨x, _, Finsupp.mem_support_iff.1 m, ?_⟩
    nth_rw 1 [← b.linearCombination_repr g]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_erase_eq_sub m]
    exact v.map_sum_lt (b0 x) fun y q => lt_of_pow_lt_pow_left₀ p zero_le (by
      rw [c1 _ (Finsupp.mem_support_iff.1 (Finset.mem_of_mem_erase q)), vb, vb]; exact sm ((mx y (Finset.mem_of_mem_erase q)).lt_of_ne fun e => Finset.ne_of_mem_erase q (ij _ _ e)))
  have vg : ∀ g ≠ 0, v g = v (b (x g)) := fun g o => (v.map_eq_of_sub_lt ((lt g o).trans_eq (c1 _ (c0 g o) _).symm)).trans (c1 _ (c0 g o) _)
  obtain ⟨w, hw⟩ : ∃ w : Rb κ → ℕ, ∀ g, w g = (x g).1 * p + (x g).2 * κ.ν := ⟨_, fun _ => rfl⟩
  have vw : ∀ g ≠ 0, v g ^ p = v a1_S ^ w g := fun g o => by rw [vg g o, vb, hw]
  have z : ∀ n, v 0 ^ p < v a1_S ^ n := fun n => by rw [map_zero, zero_pow p0]; exact pow_pos (zero_lt_one.trans S1) n
  have me : ∀ g n, v g ^ p < v a1_S ^ n ↔ g = 0 ∨ w g < n := fun g n => (eq_or_ne g 0).elim (fun o => iff_of_true (o ▸ z n) (.inl o)) fun o => by rw [vw g o, sm.lt_iff_lt, or_iff_right o]
  have sc : ∀ (c : PrimeFieldAlgClosure p) g, v (c • g) ≤ v g := fun c g => (eq_or_ne c 0).elim (by simp [·]) fun o => (c1 c o g).le
  refine ⟨w, fun n => ⟨⟨⟨{g | v g ^ p < v a1_S ^ n}, fun {s t} q r => (v.map_add' s t).elim (fun l => (pow_le_pow_left' l p).trans_lt q) fun l => (pow_le_pow_left' l p).trans_lt r⟩, z n⟩, fun c g q => (pow_le_pow_left' (sc c g) p).trans_lt q⟩,
    ⟨me, fun g o h q => ?_⟩, fun g o h q => sm.injective (by simp only [← vw _ (mul_ne_zero o q), pow_add, ← vw g o, ← vw h q, map_mul v, mul_pow]), fun n => .trans ⟨by rintro ⟨g, -, rfl⟩; exact ⟨_, _, (hw g).symm⟩, ?_⟩ (AddSubmonoid.mem_closure_pair p κ.ν n).symm⟩
  · by_cases u : h = 0 ∨ w h < w g
    · exact ⟨0, (me _ _).2 (by simpa using u)⟩
    push Not at u
    have e := ij _ _ ((hw h).symm.trans ((le_antisymm (Nat.le_of_lt_succ (((me _ _).1 q).resolve_left u.1)) u.2).trans (hw g)))
    refine ⟨c h / c g, show v _ ^ p < _ from (hw g ▸ vb (x g)) ▸ pow_lt_pow_left₀ ?_ zero_le p0⟩
    rw [show h - (c h / c g) • g = h - c h • b (x h) - (c h / c g) • (g - c g • b (x g)) by rw [smul_sub, smul_smul, div_mul_cancel₀ _ (c0 g o), e]; abel]
    exact v.map_sub_lt (e ▸ lt h u.1) ((sc _ _).trans_lt (lt g o))
  rintro ⟨i, j, rfl⟩
  have o : (a1_S ^ i * a1_Y ^ j : Rb κ) ≠ 0 := fun o => (z _).ne (o ▸ vm i j)
  exact ⟨_, o, sm.injective ((vw _ o).symm.trans (vm i j))⟩
variable (κ) in
theorem exists_degreeFiltration_finrank_genus : ∃ (M : ℕ → Submodule (PrimeFieldAlgClosure p) (Rb κ)) (G u : ℕ), IsDegreeFiltration a1_d M ∧ u + 1 = (p - 1) * (κ.ν - 1) ∧ u < finrank (PrimeFieldAlgClosure p) ↥(⊤ ⊓ M u) + G ∧ ∀ (I : Ideal (Rb κ)) [Module.Finite (PrimeFieldAlgClosure p) (Rb κ ⧸ I)] c n, c = finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ I) →
    (∃ g ∈ I, g ≠ 0 ∧ a1_d g ≤ c + G) ∧ n ≤ finrank (PrimeFieldAlgClosure p) ↥(I.restrictScalars (PrimeFieldAlgClosure p) ⊓ M n) + (c + G) ∧ (c + G + u < n → (∃ g ∈ I, g ≠ 0 ∧ a1_d g = n) ∧ finrank (PrimeFieldAlgClosure p) ↥(I.restrictScalars (PrimeFieldAlgClosure p) ⊓ M n) + (c + G) = n) := by
  obtain ⟨w, M, f, mu, sg⟩ := exists_isDegreeFiltration_range_closure κ
  obtain ⟨u1, u2⟩ := frobeniusNumber_iff.1 (frobeniusNumber_pair ((hp.1.coprime_iff_not_dvd).2 κ.nd) hp.1.one_lt κ.two)
  generalize eu : p * κ.ν - p - κ.ν = u at u1 u2
  simp only [← sg] at u1 u2
  have le : ∀ I n, finrank (PrimeFieldAlgClosure p) ↥(I ⊓ M (n + 1)) ≤ finrank (PrimeFieldAlgClosure p) ↥(I ⊓ M n) + 1 := fun I n => by rw [(f.st I n).2]; split_ifs <;> omega
  have m0 : M 0 = ⊥ := bot_unique fun g m => by simpa using (f.1 _ _).1 m
  obtain ⟨G, hG⟩ : ∃ G, u + 1 = finrank (PrimeFieldAlgClosure p) ↥(⊤ ⊓ M (u + 1)) + G := Nat.exists_eq_add_of_le ((u + 1).rec (by rw [Nat.zero_eq, m0, inf_bot_eq, finrank_bot]) fun n q => (le _ n).trans (Nat.succ_le_succ q))
  have N : ∀ n ≥ u + 1, finrank (PrimeFieldAlgClosure p) ↥(⊤ ⊓ M n) + G = n := fun n l => by
    induction l with
    | refl => exact hG.symm
    | step l ih => rw [(f.st ⊤ _).2, if_pos ((u2 _ l).imp fun _ o => ⟨trivial, o⟩)]; omega
  have E : ∀ (I : Ideal (Rb κ)) [Module.Finite (PrimeFieldAlgClosure p) (Rb κ ⧸ I)], ∃ n₀, ∀ n ≥ n₀, finrank (PrimeFieldAlgClosure p) ↥(I.restrictScalars (PrimeFieldAlgClosure p) ⊓ M n) + (finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ I) + G) = n + 0 := fun I i =>
    (@IsDegreeFiltration.ev _ _ _ _ _ _ _ f (I.restrictScalars _) i).elim fun n₀ h => ⟨n₀ + (u + 1), fun n l => (add_assoc ..).symm.trans ((congrArg (· + G) (h n (by omega))).trans (N n (by omega)))⟩
  have wd : ∀ g ≠ 0, a1_d g = w g := fun g o => by
    have := a0_fin o (Ideal.mem_span_singleton_self g)
    obtain ⟨n, h⟩ := E (.span {g})
    have := h (n + (u + 1) + w g) (by omega)
    rw [a1_df o, show (Ideal.span {g}).restrictScalars (PrimeFieldAlgClosure p) ⊓ M (n + (u + 1) + w g) = (⊤ ⊓ M (n + (u + 1))).map (LinearMap.mulLeft _ g) from Submodule.ext fun y => by
      have k : ∀ h, g * h ∈ M (n + (u + 1) + w g) ↔ h ∈ M (n + (u + 1)) := fun h => (eq_or_ne h 0).elim (by simp [·]) fun q => by simp only [f.1, mu g o h q, mul_ne_zero o q, q, false_or]; omega
      exact ⟨fun q => (Ideal.mem_span_singleton.1 q.1).elim fun h e => ⟨h, ⟨trivial, (k h).1 (e ▸ q.2)⟩, e.symm⟩, by rintro ⟨h, q, rfl⟩; exact ⟨Ideal.mem_span_singleton.2 ⟨h, rfl⟩, (k h).2 q.2⟩⟩,
      ← (Submodule.equivMapOfInjective _ (mul_right_injective₀ o) _).finrank_eq] at this
    have := N (n + (u + 1)) le_add_self
    omega
  refine ⟨M, G, u, ⟨fun g n => (f.1 g n).trans (or_congr_right' fun o => by rw [wd g o]), fun g o => wd g o ▸ f.2 g o⟩, ?_, ?_, ?_⟩
  · obtain ⟨a, ea⟩ := Nat.exists_eq_add_of_le' hp.1.two_le
    obtain ⟨b, eb⟩ := Nat.exists_eq_add_of_le' κ.two
    have := mt (fun h : a = 0 ∧ b = 0 => show p ∣ κ.ν by rw [eb, h.2]; exact dvd_of_eq (by omega)) κ.nd
    rw [← eu, eb]; generalize p = r at ea; subst ea
    have : a * b + a + b ≠ 0 := by omega
    simp only [Nat.add_one_sub_one, add_mul, mul_add]; omega
  · rw [(f.st ⊤ u).2, if_neg fun o => u1 (o.imp fun _ => And.right)] at hG; omega
  rintro I _ _ n rfl
  obtain ⟨n₀, h⟩ := E I
  have L := add_le_add_of_step_le_of_eventually_eq (le _) h
  obtain ⟨g, m, o, l⟩ : ∃ g ∈ I, g ≠ 0 ∧ w g ≤ finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ I) + G := by
    obtain ⟨g, m, o⟩ := (Submodule.ne_bot_iff (I.restrictScalars (PrimeFieldAlgClosure p) ⊓ M (finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ I) + G + 1))).1 fun q => by have := (L (finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ I) + G + 1)).1; rw [q, finrank_bot] at this; omega
    exact ⟨g, m.1, o, Nat.le_of_lt_succ (((f.1 _ _).1 m.2).resolve_left o)⟩
  have ex : ∀ n, finrank (PrimeFieldAlgClosure p) (Rb κ ⧸ I) + G + u < n → ∃ g ∈ I, g ≠ 0 ∧ w g = n := fun n q => (u2 (n - w g) (by omega)).elim fun h r => ⟨_, I.mul_mem_right h m, mul_ne_zero o r.1, by rw [mu g o h r.1]; omega⟩
  exact ⟨⟨g, m, o, wd g o ▸ l⟩, (L n).1, fun q => ⟨(ex n q).imp fun g r => ⟨r.1, r.2.1, (wd g r.2.1).trans r.2.2⟩, (L n).2 fun j r => (f.st _ j).2.trans (congrArg _ (if_pos (ex j (by omega))))⟩⟩
theorem a1_red {g h : Rb κ} (g0 : g ≠ 0) (e : a1_d h = a1_d g) : ∃ c : PrimeFieldAlgClosure p, h - c • g ≠ 0 → a1_d (h - c • g) < a1_d g :=
  let ⟨_, _, _, f, _⟩ := exists_degreeFiltration_finrank_genus κ; (f.2 g g0 h ((f.1 _ _).2 (.inr (by omega)))).imp fun _ o => ((f.1 _ _).1 o).resolve_left
variable (κ) in
def gn : ℕ := (exists_degreeFiltration_finrank_genus κ).choose_spec.choose
theorem exists_divisorIdeal_eq_span_of_principal₂ {G : ArtinSchreierPoint₂ κ →₀ ℤ} (e : 0 ≤ G) (h : G ∈ ArtinSchreierPrincipalDivisors κ) : ∃ g ≠ 0, mE G = Ideal.span {g} := by
  have ne {E : ArtinSchreierPoint₂ κ →₀ ℤ} (e : 0 ≤ E) {g} (h : mE E = Ideal.span {g}) : g ≠ 0 := fun z => (exists_divisorIdeal_mul_eq_span_singleton E e).elim fun n ⟨_, g0, q⟩ => g0 (by simpa [h, z] using q.symm)
  obtain ⟨P, Q, a, b, P0, Q0, ha, hb, q⟩ : ∃ P Q a b, 0 ≤ P ∧ 0 ≤ Q ∧ mE P = Ideal.span {a} ∧ mE Q = Ideal.span {b} ∧ P = Q + G := by
    clear e
    induction h using AddSubgroup.closure_induction with
    | mem E h => obtain ⟨e, g, h⟩ := h; exact ⟨E, 0, g, 1, e, le_rfl, h, by simp [mE], by simp⟩
    | zero => exact ⟨0, 0, 1, 1, le_rfl, le_rfl, by simp [mE], by simp [mE], by simp⟩
    | add E F _ _ u v =>
      obtain ⟨_, Q, a, b, P0, Q0, ha, hb, rfl⟩ := u
      obtain ⟨_, Q', a', b', P1, Q1, ha', hb', rfl⟩ := v
      exact ⟨_, _, a * a', b * b', add_nonneg P0 P1, add_nonneg Q0 Q1, by rw [a1_add P0 P1, ha, ha', Ideal.span_singleton_mul_span_singleton], by rw [a1_add Q0 Q1, hb, hb', Ideal.span_singleton_mul_span_singleton], by abel⟩
    | neg E _ u => obtain ⟨_, Q, a, b, P0, Q0, ha, hb, rfl⟩ := u; exact ⟨_, _, b, a, Q0, P0, hb, ha, by abel⟩
  rw [q, a1_add Q0 e, hb] at ha
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.mul_le_left (ha.ge (Ideal.mem_span_singleton_self a)))
  have := (Ideal.span_singleton_mul_right_inj (ne Q0 hb)).1 (ha.trans (Ideal.span_singleton_mul_span_singleton b g).symm)
  exact ⟨g, ne e this, this⟩
theorem exists_effective_complement_class_eq_neg {E : ArtinSchreierPoint₂ κ →₀ ℤ} (e : 0 ≤ E) {g : Rb κ} (g0 : g ≠ 0) (h : g ∈ mE E) : ∃ F : ArtinSchreierPoint₂ κ →₀ ℤ, 0 ≤ F ∧ mE (E + F) = Ideal.span {g} ∧ (F : ArtinSchreierClassGroup κ) = -E := by
  obtain ⟨J, hJ⟩ := a1_div e ((Ideal.span_singleton_le_iff_mem _).2 h)
  obtain ⟨F, f, rfl⟩ := a1_fac J fun z => g0 (by simpa [z] using hJ)
  have := (a1_add e f).trans hJ.symm
  exact ⟨F, f, this, eq_neg_of_add_eq_zero_right ((QuotientAddGroup.eq_zero_iff (E + F)).2 (AddSubgroup.subset_closure ⟨add_nonneg e f, g, this⟩))⟩
theorem a1_min (c : ArtinSchreierClassGroup κ) : ∃ E : ArtinSchreierPoint₂ κ →₀ ℤ, 0 ≤ E ∧ E = c ∧ E.degree ≤ gn κ ∧ ∀ F : ArtinSchreierPoint₂ κ →₀ ℤ, 0 ≤ F → F = c → F.degree = E.degree → F = E := by
  have ne {E : ArtinSchreierPoint₂ κ →₀ ℤ} (e : 0 ≤ E) : ∃ g, g ∈ mE E ∧ g ≠ 0 := (exists_divisorIdeal_mul_eq_span_singleton E e).elim fun n ⟨g, g0, h⟩ => ⟨g, Ideal.mul_le_left (h.ge (Ideal.mem_span_singleton_self g)), g0⟩
  obtain ⟨D, d, rfl⟩ : ∃ D : ArtinSchreierPoint₂ κ →₀ ℤ, 0 ≤ D ∧ c = -D := by
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨g, h, g0⟩ := ne (posPart_nonneg c)
    obtain ⟨F, f, -, e⟩ := exists_effective_complement_class_eq_neg (posPart_nonneg c) g0 h
    exact ⟨F + c⁻, add_nonneg f (negPart_nonneg c), by rw [QuotientAddGroup.mk_add, e, neg_add, neg_neg, ← sub_eq_add_neg, ← QuotientAddGroup.mk_sub, posPart_sub_negPart]⟩
  obtain ⟨g, ⟨h, g0⟩, mn⟩ := (measure a1_d).wf.has_min {g | g ∈ mE D ∧ g ≠ 0} (ne d)
  obtain ⟨E, e, q, cl⟩ := exists_effective_complement_class_eq_neg d g0 h
  have dg {E : ArtinSchreierPoint₂ κ →₀ ℤ} {g} (e : 0 ≤ E) (g0 : g ≠ 0) (q : mE (D + E) = Ideal.span {g}) : (a1_d g : ℤ) = D.degree + E.degree := by rw [← a1_df g0, ← q, a1_deg _ (add_nonneg d e), map_add]
  have := a0_fin g0 h
  have k := dg e g0 q
  refine ⟨E, e, cl, ?_, fun F f cf df => ?_⟩
  · obtain ⟨w, w1, w0, l⟩ := ((exists_degreeFiltration_finrank_genus κ).choose_spec.choose_spec.choose_spec.2.2.2 (mE D) _ 0 rfl).1
    change _ ≤ _ + gn κ at l
    have : a1_d g ≤ a1_d w := not_lt.1 (mn w ⟨w1, w0⟩)
    have := a1_deg D d
    omega
  · obtain ⟨w, w0, r⟩ := exists_divisorIdeal_eq_span_of_principal₂ (add_nonneg d f) ((QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_add, cf, add_neg_cancel]))
    have := dg f w0 r
    obtain ⟨a, ha⟩ := a1_red (h := w) g0 (by omega)
    have w1 : w ∈ mE D := Ideal.mul_le_left ((r.symm.trans (a1_add d f)).le (Ideal.mem_span_singleton_self w))
    obtain rfl : w = a • g := sub_eq_zero.1 (by_contra fun n => mn _ ⟨sub_mem w1 (Submodule.smul_of_tower_mem _ a h), n⟩ (ha n))
    rw [Algebra.smul_def, Ideal.span_singleton_mul_left_unit ((Ne.isUnit (left_ne_zero_of_smul w0)).map _)] at r
    exact add_left_cancel (a1_inj (add_nonneg d f) (add_nonneg d e) (r.trans q.symm))
theorem a1_holds (n : ℕ) (n0 : n ≠ 0) (F) (mv : InducesArtinSchreierClassMap (κ := κ) (fun x => (x.1 ^ p ^ n, x.2 ^ p ^ n)) F) : {c | F c = c}.Finite := by
  have hp : p.Prime := Fact.out
  let φ := iterateFrobenius (PrimeFieldAlgClosure p) p n
  let f : ArtinSchreierPoint₂ κ → ArtinSchreierPoint₂ κ := fun x => ⟨(φ x.1.1, φ x.1.2), by simp only [← map_pow, ← map_sub, x.2]⟩
  have fi : f.Injective := fun x y e => Subtype.ext (Prod.ext (φ.injective (congrArg (·.1.1) e)) (φ.injective (congrArg (·.1.2) e)))
  have FE (E : ArtinSchreierPoint₂ κ →₀ ℤ) : F E = E.mapDomain f := DFunLike.congr_fun (Finsupp.addHom_ext' (f := F.toAddMonoidHom.comp (QuotientAddGroup.mk' _)) (g := (QuotientAddGroup.mk' _).comp (Finsupp.mapDomain.addMonoidHom f))
    fun x => AddMonoidHom.ext_int ((mv x (f x) rfl).trans (congrArg _ Finsupp.mapDomain_single.symm))) E
  have it (k : ℕ) x : (f^[k] x).1 = (x.1.1 ^ (p ^ n) ^ k, x.1.2 ^ (p ^ n) ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', pow_succ, pow_mul, pow_mul]; exact congrArg (Prod.map φ φ) ih
  have fz : {a : PrimeFieldAlgClosure p | a ^ (p ^ n) ^ (gn κ).factorial = a}.Finite := (finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero (PrimeFieldAlgClosure p) (one_lt_pow₀ (one_lt_pow₀ hp.one_lt n0) (Nat.factorial_ne_zero _)))).subset fun a h => by simpa [sub_eq_zero] using h
  have fS : {x | f^[(gn κ).factorial] x = x}.Finite := ((fz.prod fz).preimage Subtype.val_injective.injOn).subset fun x h => Prod.ext_iff.1 ((it _ x).symm.trans (congrArg Subtype.val h))
  refine ((Set.finite_Icc 0 (Finsupp.indicator fS.toFinset fun _ _ => (gn κ : ℤ))).image (↑)).subset fun c hc => ?_
  obtain ⟨E, e, rfl, b, u⟩ := a1_min c
  have iv := u _ (Finsupp.mapDomain_nonneg e) ((FE E).symm.trans hc) (Finsupp.degree_mapDomain f E)
  have le x (h : x ∈ E.support) : E x ≤ gn κ := (Finset.single_le_sum (fun i _ => e i) h).trans b
  have cd : E.support.card ≤ gn κ := by
    have := (Finset.card_nsmul_le_sum E.support E 1 fun x h => lt_of_le_of_ne (e x) (Finsupp.mem_support_iff.1 h).symm).trans b
    simp at this; omega
  refine ⟨E, ⟨e, fun x => ?_⟩, rfl⟩
  rw [Finsupp.indicator_apply]
  by_cases h : x ∈ E.support
  · have mp : Set.MapsTo f E.support E.support := fun y hy => Finsupp.mem_support_iff.2 (by rw [← iv, Finsupp.mapDomain_apply_of_injective fi]; exact Finsupp.mem_support_iff.1 hy)
    let π : Equiv.Perm (E.support : Set (ArtinSchreierPoint₂ κ)) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (mp.restrict_inj.2 fi.injOn))
    have : π ^ (gn κ).factorial = 1 := orderOf_dvd_iff_pow_eq_one.1 (orderOf_dvd_card.trans (by rw [Fintype.card_perm]; exact Nat.factorial_dvd_factorial (by simpa using cd)))
    rw [dif_pos (fS.mem_toFinset.2 ((mp.coe_iterate_restrict ⟨x, h⟩ _).symm.trans (congrArg Subtype.val ((congrFun (Equiv.Perm.coe_pow π _) _).symm.trans (DFunLike.congr_fun this _)))))]
    exact le x h
  · rw [Finsupp.notMem_support_iff.1 h]; split_ifs <;> positivity
end ProPGrothendieck.CurvesOverTowers.N
