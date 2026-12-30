import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open Finset Module
open scoped Pointwise
variable {p : ℕ} {X : CharPTower p} {V : OpenSubgroup X.F} {W : ValuationSubring X.E} {s a φ φ' : X.E} {c c' : X.F → X.k} {γ : X.F}
theorem p2_mem (h : X.IsFixedBySubgroup₆ V a) (m : γ ∈ V) : a ∈ γ • W ↔ a ∈ W := by
  conv_lhs => rw [← h γ m]
  exact ValuationSubring.smul_mem_pointwise_smul_iff
theorem p2_loc (h : X.IsParameterAtPlace W s) (ev : ∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c) : ∃ r : X.E →ₗ[X.k] X.k, p2L W s r := by
  obtain ⟨⟨t, o⟩, -, l, u⟩ := h
  have c : ∀ c, algebraMap X.k X.E c ∈ W := fun c => o _ (isAlgebraic_algebraMap c)
  have d : ∀ a, W.valuation a < 1 → a * s⁻¹ ∈ W := fun a m => (W.valuation_le_one_iff _).1 (by
    rw [← div_eq_mul_inv, map_div₀]; exact div_le_one_of_le₀ (u a m) zero_le)
  have n : ∀ a ∉ W, W.valuation a⁻¹ < 1 := fun a m => by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (W.valuation_le_one_iff _).1 m))
  have s0 : s ≠ 0 := by
    rintro rfl
    refine t (eq_top_iff.2 fun a _ => by_contra fun m => m ?_)
    have : a = 0 := by simpa using u _ (n a m)
    exact this ▸ zero_mem W
  have s1 : s⁻¹ ∉ W := (W.mem_nonunits_iff_or.1 (W.mem_nonunits_iff.2 l)).resolve_left s0
  obtain ⟨r, r0, r1, r2⟩ := p2_ex c s1
  exact ⟨r, c, s1, fun a m => by rw [mul_inv]; exact d _ (n a m), fun a m => (ev a m).imp fun c => d _, r0, r1, r2⟩
theorem p2_orb (m : γ ∈ V) (W' : ValuationSubring X.E) : (∃ δ ∈ V.toSubgroup, γ • W' = δ • W) ↔ ∃ δ ∈ V.toSubgroup, W' = δ • W :=
  ⟨fun ⟨δ, o, e⟩ => ⟨γ⁻¹ * δ, mul_mem (inv_mem m) o, by rw [mul_smul, ← e, inv_smul_smul]⟩, fun ⟨δ, o, e⟩ => ⟨γ * δ, mul_mem m o, by rw [mul_smul, e]⟩⟩
theorem p2_pow [Fact p.Prime] (h : X.HasPolarPartOnOrbit V W a φ c) : X.HasPolarPartOnOrbit V W (a ^ p) (φ ^ p) (c ^ p) := by
  have : CharP X.E p := charP_of_injective_algebraMap (algebraMap X.k _).injective p
  refine ⟨fun W' w => ⟨fun o => ?_, fun o => pow_mem ((h.1 W' w).2 o) p⟩, fun γ m => by rw [smul_pow', h.2 γ m, add_pow_char, Pi.pow_apply, map_pow]⟩
  rw [← sub_pow_char]; exact pow_mem ((h.1 W' w).1 o) p
variable (p1 : P1) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary)
include p1 hp ok
theorem pole_cocycle_unique (h : X.HasPolarPartOnOrbit V W a φ c) (h' : X.HasPolarPartOnOrbit V W a φ' c') (m : γ ∈ V) : c γ = c' γ := by
  obtain ⟨b, e⟩ := (p1 p X V hp ok).2.1 (φ - φ') fun W' w => by
    by_cases o : ∃ γ ∈ V.toSubgroup, W' = γ • W
    · simpa using sub_mem ((h.1 W' w).1 o) ((h'.1 W' w).1 o)
    · push Not at o
      exact sub_mem ((h.1 W' w).2 o) ((h'.1 W' w).2 o)
  have := smul_algebraMap (A := X.E) γ b
  rw [← e, smul_sub, h.2 γ m, h'.2 γ m] at this
  exact (algebraMap X.k X.E).injective (by linear_combination this)
variable (W) in
theorem exists_pole_cocycle_of_fixed (h : X.IsFixedBySubgroup₆ V a) : ∃ φ c, X.HasPolarPartOnOrbit V W a φ c := by
  classical
  obtain ⟨-, h2, h3⟩ := p1 p X V hp ok
  let A : ValuationSubring X.E → X.E := fun W' => if ∃ γ ∈ V.toSubgroup, W' = γ • W then a else 0
  have a1 : ∀ W', X.IsFixedBySubgroup₆ V (A W') := fun W' γ m => by
    simp only [A]; split_ifs
    exacts [h γ m, smul_zero _]
  have a2 : ∀ W', ∀ γ ∈ V, A (γ • W') = A W' := fun W' γ m => by simp only [A, p2_orb m]
  obtain ⟨φ, e⟩ := h3 A {W} fun W' => ⟨a1 W', a2 W', by
    by_cases o : ∃ γ ∈ V.toSubgroup, W' = γ • W
    · obtain ⟨γ, m, rfl⟩ := o
      exact .inr ⟨γ⁻¹, inv_mem m, by simp⟩
    · exact .inl (by simp only [A, if_neg o]; exact zero_mem _)⟩
  have : ∀ γ : X.F, ∃ c, γ ∈ V → γ • φ = φ + algebraMap X.k X.E c := fun γ => by
    by_cases m : γ ∈ V
    · obtain ⟨c, hc⟩ := h2 (γ • φ - φ) fun W' w => by
        have := e _ (place_smul_of_place₂ X w γ⁻¹)
        rw [a2 _ _ (inv_mem m), ValuationSubring.mem_inv_pointwise_smul_iff, smul_sub, a1 _ _ m] at this
        simpa using sub_mem this (e _ w)
      exact ⟨c, fun _ => by rw [← hc]; ring⟩
    · exact ⟨0, fun o => absurd o m⟩
  choose c hc using this
  refine ⟨φ, c, fun W' w => ⟨fun o => ?_, fun o => ?_⟩, hc⟩
  · simpa only [A, if_pos o] using e W' w
  · simpa only [A, if_neg (fun ⟨γ, m, z⟩ => o γ m z : ¬ ∃ γ ∈ V.toSubgroup, W' = γ • W), sub_zero] using e W' w
theorem p2_fam {Q : Type} [Nonempty Q] {W : Q → ValuationSubring X.E} {s : Q → X.E} {r : Q → X.E →ₗ[X.k] X.k} (pa : ∀ q, X.IsParameterAtPlace (W q) (s q)) (hL : ∀ q, p2L (W q) (s q) (r q))
    (cov : ∀ W', IsPlaceTrivialOnConstants X.k W' → ∃ q, ∃ γ ∈ V, W' = γ • W q) (uq : ∀ q q', ∀ γ ∈ V, W q' = γ • W q → q' = q) :
    (X.M V).Finite ∧ (∃ μ : V.toSubgroup → X.E, Set.range μ = X.M V ∧ ∀ g q n φ c, X.HasPolarPartOnOrbit V (W q) ((s q)⁻¹ ^ (n + 1)) φ c → c g.1 = r q ((s q)⁻¹ ^ (n + 1) * (μ g / X.d (s q)))) ∧
      ∀ q, (∃ m ∈ X.M V, (W q).valuation (m / X.d (s q)) = 1) ∧ ∀ m ∈ X.M V, ∀ m' ∈ X.M V, (∀ n, r q ((s q)⁻¹ ^ (n + 1) * ((m - m') / X.d (s q))) = 0) → m = m' := by
  classical
  have := Fact.mk hp
  let _ := ZMod.algebra X.k p
  obtain ⟨K, hK, _, td⟩ := p2_K X V ok
  obtain ⟨f1, f2⟩ := exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) (E := X.E) K td
  have sK : ∀ q, s q ∈ K := fun q => (hK _).2 fun γ _ => (pa q).2.1 γ trivial
  have f3 := fun q a (m : a ∈ K) => f2 (W q) ⟨_, sK q⟩ _ (hL q) ⟨a, m⟩
  have h2 := (p1 p X V hp ok).2.1
  have uq' := @pole_cocycle_unique p X V
  choose φ cc po using fun z : Q × ℕ => exists_pole_cocycle_of_fixed (W z.1) p1 hp ok ((hK _).1 (pow_mem (inv_mem (sK z.1)) (z.2 + 1)))
  have ok' := ok
  obtain ⟨-, -, op, fx, dx, dg, -, -, hn⟩ := ok'
  obtain ⟨n, n2, cd, ⟨m, mM, li⟩, -⟩ := hn V
  obtain ⟨γ, l, su, hl⟩ := p2_grp (k := X.k) cd
  have xK : X.x ∈ K := (hK _).2 fun γ _ => fx γ trivial
  have dK : ∀ a ∈ K, X.d a ∈ K := fun a o => (hK _).2 fun γ u => by rw [← dg, (hK _).1 o γ u]
  have d0 : ∀ q, X.d (s q) ≠ 0 := fun q z => by
    obtain ⟨b, e⟩ := (f3 q _ xK).2
    have := congrArg X.d e
    rw [p2L.der] at this
    exact one_ne_zero (dx.symm.trans (this.trans (mul_eq_zero_of_right _ z)))
  have hD : ∀ q, ∀ a ∈ K, a ∈ W q → X.d a / X.d (s q) ∈ W q := fun q a u v => (hL q).reg X.d v (f3 q a u).2
  have hb : ∀ q, ∀ a ∈ K, ∃ n, a * s q ^ n ∈ W q := fun q a u => (f3 q a u).1
  let Φ := Finsupp.linearCombination X.k φ
  let c : V.toSubgroup → Dual X.k (Q × ℕ →₀ X.k) := fun g => Finsupp.linearCombination X.k fun z => cc z g
  have c1 : ∀ (g : V.toSubgroup) a, g.1 • Φ a = Φ a + algebraMap _ _ (c g a) := fun g a => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b u v => simp only [map_add, smul_add, u, v]; ring
    | single z t => simp only [Φ, c, Finsupp.linearCombination_single]; rw [smul_comm, (po z).2 g g.2, smul_add, smul_eq_mul, map_mul, Algebra.smul_def t (algebraMap _ _ _)]
  have c2 : ∀ g a, c g a = ∑ i, l g i • c (γ i) a := fun g a => hl (c · a) (fun x y => (algebraMap X.k X.E).injective (by
      have := c1 (x * y) a
      rw [Subgroup.coe_mul, mul_smul, c1, smul_add, c1, smul_algebraMap] at this
      rw [map_add]; linear_combination -this))
    ((IsLocallyConstant.iff_exists_open _).2 fun x => ⟨_, (op (Φ a)).preimage (show Continuous fun y : V.toSubgroup => x.1⁻¹ * y.1 by fun_prop), by simp, fun y u => (algebraMap X.k X.E).injective (by
      have : (x.1⁻¹ * y.1) • Φ a = Φ a := u
      rw [mul_smul, inv_smul_eq_iff, c1, c1] at this
      exact add_left_cancel this)⟩) g
  have c3 : ∀ a, (∀ g, c g a = 0) → Φ a ∈ K := fun a z => (hK _).2 fun g u => by simpa [z] using c1 ⟨g, u⟩ a
  have n1 : ∀ z, φ z - (s z.1)⁻¹ ^ (z.2 + 1) ∈ W z.1 := fun z => ((po z).1 _ (pa _).1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
  have n0 : ∀ z, ∀ q ≠ z.1, φ z ∈ W q := fun z q o => ((po z).1 _ (pa _).1).2 fun γ u e => o (uq _ _ γ u e)
  have hR : ∀ q, ∃ N, ∀ j, ∃ ρ ∈ K, (ρ - (s q)⁻¹ ^ (j + 1)) * s q ^ N ∈ W q ∧ ∀ q' ≠ q, ρ ∈ W q' := fun q => by
    let v : ℕ → Fin n → X.k := fun j i => cc (q, j) (γ i)
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian X.k (Fin n → X.k))
      ⟨fun N => Submodule.span X.k (v '' (range N : Finset ℕ)), fun _ _ le => Submodule.span_mono (Set.image_mono (coe_subset.2 (range_subset_range.2 le)))⟩
    refine ⟨N, fun j => ?_⟩
    obtain ⟨t, ht⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' X.k).1 ((hN (N + j + 1) (by omega)).ge (Submodule.subset_span ⟨j, by simp, rfl⟩))
    refine ⟨φ (q, j) - ∑ i ∈ range N, t i • φ (q, i), ?_, ?_, fun q' o => sub_mem (n0 _ _ o) (sum_mem fun i _ => (hL _).sm _ (n0 _ _ o))⟩
    · simpa [Φ] using c3 (.single (q, j) 1 - ∑ i ∈ range N, .single (q, i) (t i)) fun g => by
        rw [c2]
        refine sum_eq_zero fun i _ => smul_eq_zero_of_right _ ?_
        simpa [c, v, sub_eq_zero] using (congrFun ht i).symm
    · rw [sub_right_comm, sub_mul, sum_mul]
      refine sub_mem (mul_mem (n1 (q, j)) (pow_mem (hL q).s1 _)) (sum_mem fun i u => ?_)
      rw [smul_mul_assoc]
      refine (hL q).sm _ ((hL q).up ?_ (mem_range.1 u))
      convert add_mem (mul_mem (n1 (q, i)) (pow_mem (hL q).s1 (i + 1))) (one_mem _) using 1
      rw [sub_mul, ← mul_pow, inv_mul_cancel₀ (hL q).ne, one_pow, sub_add_cancel]
  have fi : ∀ a ∈ K, {q | a ∉ W q}.Finite := fun a u => ((f1 ⟨a, u⟩).preimage (f := fun q => (W q).comap (algebraMap K X.E)) fun q _ q' _ e => by
      by_contra o
      obtain ⟨N, hN⟩ := hR q
      obtain ⟨ρ, r0, r1, r2⟩ := hN N
      have : ρ ∈ W q := (SetLike.ext_iff.1 e ⟨ρ, r0⟩).2 (r2 q' (Ne.symm o))
      apply (hL q).s0
      convert sub_mem (mul_mem this (pow_mem (hL q).s1 N)) r1 using 1
      rw [sub_mul, sub_sub_cancel, pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (hL q).ne, one_pow, mul_one]).subset fun q o => ⟨(hL q).c, o⟩
  have RS : ∀ u ∈ K, ∀ T : Finset Q, ∃ S, T ⊆ S ∧ ∑ q ∈ S, r q (u / X.d (s q)) = 0 := fun u o T => ⟨T ∪ ((fi u o).union (fi _ xK)).toFinset, subset_union_left, by
    simpa only [dx, mul_one] using p2_sum hL sK d0 hD hb (fun a u v => h2 a fun W' w => by
      obtain ⟨q, g, y, rfl⟩ := cov W' w
      exact (p2_mem ((hK a).1 u) y).2 (v q)) hR (T ∪ ((fi u o).union (fi _ xK)).toFinset) o xK fun q y => by simp at y; exact y.2⟩
  let ρ : X.E →ₗ[X.k] Dual X.k (Q × ℕ →₀ X.k) := (Finsupp.linearCombination X.k fun z : Q × ℕ =>
    r z.1 ∘ₗ LinearMap.mulLeft X.k ((s z.1)⁻¹ ^ (z.2 + 1)) ∘ₗ LinearMap.mulRight X.k (X.d (s z.1))⁻¹).flip
  have ρ1 : ∀ m z t, ρ m (.single z t) = t * r z.1 ((s z.1)⁻¹ ^ (z.2 + 1) * (m / X.d (s z.1))) := fun m z t => by simp [ρ, div_eq_mul_inv]
  let Ω : Submodule X.k X.E :=
    { carrier := {m | m ∈ K ∧ ∀ q, m / X.d (s q) ∈ W q}
      add_mem' := fun a b => ⟨add_mem a.1 b.1, fun q => by rw [add_div]; exact add_mem (a.2 q) (b.2 q)⟩
      zero_mem' := ⟨zero_mem _, fun q => by simp⟩
      smul_mem' := fun t _ a => ⟨K.smul_mem a.1, fun q => by rw [smul_div_assoc]; exact (hL q).sm t (a.2 q)⟩ }
  let M : AddSubmonoid X.E :=
    { carrier := X.M V
      add_mem' := by
        rintro _ _ ⟨⟨f, f1, rfl⟩, f2⟩ ⟨⟨g, g1, rfl⟩, g2⟩
        refine ⟨?_, fun W s h => by rw [add_div]; exact add_mem (f2 W s h) (g2 W s h)⟩
        by_cases f0 : f = 0
        · exact ⟨g, g1, by simp [f0]⟩
        by_cases g0 : g = 0
        · exact ⟨f, f1, by simp [g0]⟩
        exact ⟨f * g, fun γ u => by rw [smul_mul', f1 γ u, g1 γ u], by rw [X.d.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring⟩
      zero_mem' := ⟨⟨0, fun _ _ => smul_zero _, by simp⟩, fun _ _ _ => by simp⟩ }
  have le : ∀ m ∈ X.M V, m ∈ Ω := by
    rintro _ ⟨⟨f, f1, rfl⟩, f2⟩
    exact ⟨div_mem (dK f ((hK f).2 f1)) ((hK f).2 f1), fun q => f2 _ _ (pa q)⟩
  have inj : ∀ q φ, φ - (s q)⁻¹ ∈ W q → ∀ m ∈ Ω, (∀ n, r q (φ ^ (n + 1) * (m / X.d (s q))) = 0) → m = 0 := fun q φ y m u z => by
    obtain ⟨N, e⟩ := hb q _ (inv_mem (div_mem u.1 (dK _ (sK q))))
    exact (div_eq_zero_iff.1 ((hL q).inj y (u.2 q) e z)).resolve_right (d0 q)
  obtain ⟨fin, μ, μ1, μ2⟩ := p2_dual su c c2 ρ Ω M le
    (fun m u z => inj (Classical.arbitrary Q) (s _)⁻¹ (by rw [sub_self]; exact zero_mem _) m u fun n => by simpa [z, -inv_pow] using (ρ1 m (_, n) 1).symm)
    (fun m u a z => by
      obtain ⟨S, s1, s2⟩ := RS _ (mul_mem (c3 a z) u.1) (a.support.image Prod.fst)
      rw [← s2, ← a.sum_single, Finsupp.sum, map_sum, map_sum]
      simp only [sum_mul, sum_div, map_sum, ρ1, Φ, Finsupp.linearCombination_single, smul_mul_assoc, smul_div_assoc, map_smul, smul_eq_mul, mul_div_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun z y => ?_
      rw [sum_eq_single_of_mem z.1 (s1 (mem_image_of_mem _ y)) fun q _ o => by rw [(hL q).r0 _ (mul_mem (n0 z q o) (u.2 q)), mul_zero]]
      congr 1
      rw [eq_comm, ← sub_eq_zero, ← map_sub, ← sub_mul]
      exact (hL _).r0 _ (mul_mem (n1 z) (u.2 _)))
    (fun a => by
      induction a using Finsupp.induction_linear with
      | zero => exact ⟨0, by simp [hp.ne_zero]⟩
      | add a b u v =>
        obtain ⟨a', a1, a2⟩ := u
        obtain ⟨b', b1, b2⟩ := v
        exact ⟨a' + b', fun g => by simp only [map_add, add_pow_char, a1, b1], fun m y => by simp only [map_add, add_pow_char, a2 m y, b2 m y]⟩
      | single z t =>
        obtain ⟨J, hJ⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero z.2.succ_ne_zero hp.ne_zero)
        refine ⟨.single (z.1, J) (t ^ p), fun g => ?_, ?_⟩
        · have := p2_pow (po z)
          rw [← pow_mul, hJ] at this
          simp [c, mul_pow, pole_cocycle_unique p1 hp ok (po (z.1, J)) this g.2]
        · rintro _ ⟨⟨f, f1, rfl⟩, -⟩
          rw [ρ1, ρ1, mul_pow, (hL z.1).residue_logDeriv_eq_pow (sK _) (d0 _) (hD _) (hb _) ((hK f).2 f1) z.2 J hJ.symm]) mM li
  have μ3 : ∀ g z, cc z g.1 = r z.1 ((s z.1)⁻¹ ^ (z.2 + 1) * (μ g / X.d (s z.1))) := fun g z => by simpa [μ2, c, -inv_pow] using ρ1 (μ g) z 1
  refine ⟨fin, ⟨μ, μ1, fun g q n φ' c' h => (pole_cocycle_unique p1 hp ok h (po (q, n)) g.2).trans (μ3 g _)⟩, fun q => ⟨?_, fun m u m' u' z =>
    sub_eq_zero.1 (inj q _ (by simp) _ (sub_mem (le m u) (le m' u')) z)⟩⟩
  by_contra! o
  have k0 : φ (q, 0) ∈ K := (hK _).2 fun g u => by
    have y : μ ⟨g, u⟩ ∈ X.M V := μ1.le ⟨_, rfl⟩
    rw [(po _).2 g u, μ3 ⟨g, u⟩, (hL q).r0, map_zero, add_zero]
    rw [← (W q).valuation_le_one_iff, zero_add, pow_one, ← div_eq_inv_mul, map_div₀]
    exact div_le_one_of_le₀ ((pa q).2.2.2 _ (lt_of_le_of_ne (((W q).valuation_le_one_iff _).2 ((le _ y).2 q)) (o _ y))) zero_le
  have u := le _ (mM ⟨0, by omega⟩)
  refine li.ne_zero _ (inj q _ (by simpa using n1 (q, 0)) _ u fun j => ?_)
  obtain ⟨S, s1, s2⟩ := RS _ (mul_mem (pow_mem k0 (j + 1)) u.1) {q}
  simp only [mul_div_assoc] at s2
  rwa [sum_eq_single_of_mem q (s1 (mem_singleton_self q)) fun q' _ o => (hL q').r0 _ (mul_mem (pow_mem (n0 _ q' o) _) (u.2 q'))] at s2
omit hp ok in
theorem p2_of : P2 := by
  intro p X V hp ok
  classical
  obtain ⟨h1, h2, -⟩ := p1 p X V hp ok
  let R : Setoid {z : ValuationSubring X.E × X.E // X.IsParameterAtPlace z.1 z.2} := ⟨fun z z' => ∃ γ ∈ V, z.1.1 = γ • z'.1.1, fun _ => ⟨1, one_mem _, (one_smul _ _).symm⟩,
    fun ⟨γ, m, e⟩ => ⟨γ⁻¹, inv_mem m, by rw [e, inv_smul_smul]⟩, fun ⟨γ, m, e⟩ ⟨δ, m', e'⟩ => ⟨γ * δ, mul_mem m m', by rw [e, e', mul_smul]⟩⟩
  choose r hr using fun z : {z : ValuationSubring X.E × X.E // X.IsParameterAtPlace z.1 z.2} => p2_loc z.2 (h1 _ z.2.1).2.1
  have pl : ∀ a, X.d a ≠ 0 → ∃ z : {z : ValuationSubring X.E × X.E // X.IsParameterAtPlace z.1 z.2}, a ∉ z.1.1 := fun a n => by
    by_contra! o
    obtain ⟨c, rfl⟩ := h2 a fun W w => by
      obtain ⟨s, hs⟩ := (h1 W w).1
      exact o ⟨(W, s), hs⟩
    exact n (X.d.map_algebraMap c)
  have dx := ok.2.2.2.2.1
  have : Nontrivial (Quotient R) := by
    have x0 : X.x ≠ 0 := fun e => by simp [e] at dx
    obtain ⟨z, a⟩ := pl X.x (by simp [dx])
    obtain ⟨z', a'⟩ := pl X.x⁻¹ (by simp [X.d.leibniz_inv, dx, x0])
    refine ⟨⟦z⟧, ⟦z'⟧, fun e => ?_⟩
    obtain ⟨γ, m, e⟩ := Quotient.exact e
    rw [e, p2_mem (fun γ _ => ok.2.2.2.1 γ trivial) m] at a
    exact (z'.1.1.mem_or_inv_mem X.x).elim a a'
  have fam := fun (t : Quotient R → _) (ht : ∀ q, ⟦t q⟧ = q) => p2_fam (V := V) p1 hp ok (fun q => (t q).2) (fun q => hr (t q)) (fun W w => by
    obtain ⟨s, hs⟩ := (h1 W w).1
    exact ⟨⟦⟨(W, s), hs⟩⟧, Quotient.exact (ht ⟦⟨(W, s), hs⟩⟧).symm⟩) fun q q' γ m e => by rw [← ht q, ← ht q']; exact Quotient.sound ⟨γ, m, e⟩
  have fa := fun z => fam (Function.update Quotient.out ⟦z⟧ z) fun q => by
    by_cases e : q = ⟦z⟧
    · rw [e, Function.update_self]
    · rw [Function.update_of_ne e, Quotient.out_eq]
  obtain ⟨fin, ⟨μ, μ1, μ2⟩, μ3⟩ := fam _ Quotient.out_eq
  refine ⟨⟨fun γ => if m : γ ∈ V.toSubgroup then μ ⟨γ, m⟩ else 0, ?_, fun W s h γ m => ?_⟩, fin, fun W s h => ?_⟩
  · rw [← μ1, Set.image_eq_range]
    exact congrArg _ (funext fun g => dif_pos g.2)
  · simp only [dif_pos m]
    obtain ⟨-, ⟨ν, ν1, ν2⟩, -⟩ := fa ⟨(W, s), h⟩
    obtain ⟨q, hq⟩ := exists_ne (⟦⟨(W, s), h⟩⟧ : Quotient R)
    have y : μ ⟨γ, m⟩ ∈ X.M V := μ1.le ⟨_, rfl⟩
    have e : μ ⟨γ, m⟩ = ν ⟨γ, m⟩ := (μ3 q).2 _ y _ (ν1.le ⟨_, rfl⟩) fun n => by
      obtain ⟨φ, c, po⟩ := exists_pole_cocycle_of_fixed (V := V) (a := q.out.1.2⁻¹ ^ (n + 1)) q.out.1.1 p1 hp ok fun γ _ => by rw [smul_pow', smul_inv'', q.out.2.2.1 γ trivial]
      have := ν2 ⟨γ, m⟩ q n φ c
      rw [Function.update_of_ne hq] at this
      rw [sub_div, mul_sub, map_sub, ← this po, ← μ2 _ q n φ c po, sub_self]
    refine ⟨.mk fun n => r ⟨(W, s), h⟩ (s⁻¹ ^ (n + 1) * (μ ⟨γ, m⟩ / X.d s)), fun N => ?_, fun n φ c po => ?_⟩
    · rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
      simpa only [PowerSeries.coeff_mk, Algebra.smul_def] using (hr ⟨(W, s), h⟩).tay N (y.2 W s h)
    · have := ν2 ⟨γ, m⟩ ⟦⟨(W, s), h⟩⟧ n φ c
      rw [Function.update_self] at this
      rw [PowerSeries.coeff_mk, e]
      exact this po
  · have := ((fa ⟨(W, s), h⟩).2.2 ⟦⟨(W, s), h⟩⟧).1
    rwa [Function.update_self] at this
end ProPGrothendieck.CurveTowers.S
