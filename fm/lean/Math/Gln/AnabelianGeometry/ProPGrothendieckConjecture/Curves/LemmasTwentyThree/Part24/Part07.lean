import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open Finset Module ProPGrothendieck.CurveTowers.S
open scoped Pointwise
variable {p : ℕ} {X : CharPTower p} {V : OpenSubgroup X.F}
theorem ev_pow_prime [Fact p.Prime] {W : ValuationSubring X.E} {u : X.E} {a : X.k} (h : X.HasValueAtPlace₈ W u a) : X.HasValueAtPlace₈ W (u ^ p) (a ^ p) := by
  have : CharP X.E p := charP_of_injective_algebraMap (algebraMap X.k _).injective p
  unfold CharPTower.HasValueAtPlace₈ at h ⊢
  rw [map_pow, ← sub_pow_char, map_pow]
  exact pow_lt_one₀ zero_le h (Fact.out : p.Prime).ne_zero
variable (p1 : P1) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary)
include p1 hp ok
theorem x2_cst {W : ValuationSubring X.E} {a φ φ' : X.E} {c c' : X.F → X.k} (h : X.HasPolarPartOnOrbit V W a φ c) (h' : X.HasPolarPartOnOrbit V W a φ' c') : ∃ β, φ - φ' = algebraMap X.k X.E β :=
  (p1 p X V hp ok).2.1 (φ - φ') fun W' w => by
    by_cases o : ∃ γ ∈ V.toSubgroup, W' = γ • W
    · simpa using sub_mem ((h.1 W' w).1 o) ((h'.1 W' w).1 o)
    · push Not at o
      exact sub_mem ((h.1 W' w).2 o) ((h'.1 W' w).2 o)
theorem x2_main [Fact p.Prime] [Algebra (ZMod p) X.k] {Q J : Type} [Fintype J] {W : Q → ValuationSubring X.E} {s : Q → X.E} {r : Q → X.E →ₗ[X.k] X.k} (pa : ∀ q, X.IsParameterAtPlace (W q) (s q))
    (hL : ∀ q, p2L (W q) (s q) (r q)) (cov : ∀ W', IsPlaceTrivialOnConstants X.k W' → ∃ q, ∃ γ ∈ V, W' = γ • W q) (uq : ∀ q q', ∀ γ ∈ V, W q' = γ • W q → q' = q) (τ : J → Q) (b : Q) (τi : Function.Injective τ)
    (bτ : ∀ j, τ j ≠ b) (q₀ : Q) (h₀ : q₀ ≠ b ∧ ∀ j, q₀ ≠ τ j)
    (G : ∀ j, ∃ f, X.IsFixedBySubgroup₆ V f ∧ (∀ q, q ≠ τ j → q ≠ b → X.d f / f / X.d (s q) ∈ W q) ∧ X.d f / f / X.d (s (τ j)) ∉ W (τ j)) :
    ∃ M : AddSubmonoid X.E, (∀ m, m ∈ M ↔ (∃ f, X.IsFixedBySubgroup₆ V f ∧ m = X.d f / f) ∧ ∀ q, (q ≠ b ∧ ∀ j, q ≠ τ j) → m / X.d (s q) ∈ W q) ∧ (M : Set X.E).Finite ∧
      (∃ μ : V.toSubgroup × (J → ZMod p) → X.E, Set.range μ = M ∧ ∀ g q, (q ≠ b ∧ ∀ j, q ≠ τ j) → ∀ n φ c (a : J → X.k) (a₀ : X.k), X.HasPolarPartOnOrbit V (W q) ((s q)⁻¹ ^ (n + 1)) φ c → (∀ j, X.HasValueAtPlace₈ (W (τ j)) φ (a j)) →
        X.HasValueAtPlace₈ (W b) φ a₀ → c g.1.1 + ∑ j, algebraMap (ZMod p) X.k (g.2 j) * (a j - a₀) = r q ((s q)⁻¹ ^ (n + 1) * (μ g / X.d (s q)))) ∧
      ∀ q, (q ≠ b ∧ ∀ j, q ≠ τ j) → ∀ m ∈ M, ∀ m' ∈ M, (∀ n, r q ((s q)⁻¹ ^ (n + 1) * ((m - m') / X.d (s q))) = 0) → m = m' := by
  classical
  obtain ⟨K, k⟩ := exists_x2K_of_orbit_representatives p1 hp ok pa hL cov uq
  obtain ⟨h1, h2, -⟩ := p1 p X V hp ok
  have : CharP X.E p := charP_of_injective_algebraMap (algebraMap X.k _).injective p
  let Q' := {q : Q // q ≠ b ∧ ∀ j, q ≠ τ j}
  choose φ cc po using fun z : Q' × ℕ => exists_pole_cocycle_of_fixed (W z.1.1) p1 hp ok ((k.hK _).1 (pow_mem (inv_mem (k.sK z.1.1)) (z.2 + 1)))
  have ok' := ok
  obtain ⟨-, -, op, -, -, -, -, -, hn⟩ := ok'
  obtain ⟨n, -, cd, ⟨m, mM, li⟩, -⟩ := hn V
  obtain ⟨γ, l, su, hl⟩ := p2_grp (k := X.k) cd
  let Φ := Finsupp.linearCombination X.k φ
  let c : V.toSubgroup → Dual X.k (Q' × ℕ →₀ X.k) := fun g => Finsupp.linearCombination X.k fun z => cc z g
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
  have c3 : ∀ a, (∀ g, c g a = 0) → Φ a ∈ K := fun a z => (k.hK _).2 fun g u => by simpa [z] using c1 ⟨g, u⟩ a
  have c10 : ∀ a, c 1 a = 0 := fun a => (algebraMap X.k X.E).injective (by simpa using c1 1 a)
  have n1 : ∀ z, φ z - (s z.1.1)⁻¹ ^ (z.2 + 1) ∈ W z.1.1 := fun z => ((po z).1 _ (pa _).1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
  have n0 : ∀ z, ∀ q ≠ z.1.1, φ z ∈ W q := fun z q o => ((po z).1 _ (pa _).1).2 fun γ u e => o (uq _ _ γ u e)
  have nx : ∀ q, ¬ (q ≠ b ∧ ∀ j, q ≠ τ j) → ∀ z, φ z ∈ W q := fun q o z => n0 z q fun e => o (e ▸ z.1.2)
  have nΦ : ∀ q, ¬ (q ≠ b ∧ ∀ j, q ≠ τ j) → ∀ a, Φ a ∈ W q := fun q o a => by
    simp only [Φ, Finsupp.linearCombination_apply, Finsupp.sum]
    exact sum_mem fun z _ => (hL q).sm _ (nx q o z)
  have ob : ¬ (b ≠ b ∧ ∀ j, b ≠ τ j) := fun o => o.1 rfl
  have oτ : ∀ j, ¬ (τ j ≠ b ∧ ∀ i, τ j ≠ τ i) := fun j o => o.2 j rfl
  let ev : Q → X.E →ₗ[X.k] X.k := fun q => r q ∘ₗ LinearMap.mulLeft X.k (s q)⁻¹
  have dv : ∀ q u, (W q).valuation u < 1 → u * (s q)⁻¹ ∈ W q := fun q u m => ((W q).valuation_le_one_iff _).1 (by
    rw [← div_eq_mul_inv, map_div₀]; exact div_le_one_of_le₀ ((pa q).2.2.2 u m) zero_le)
  have evE : ∀ q u a, X.HasValueAtPlace₈ (W q) u a → ev q u = a := fun q u a e => x2_ev (hL q) (dv q _ e)
  have evx : ∀ q u, u ∈ W q → X.HasValueAtPlace₈ (W q) u (ev q u) := fun q u m => by
    obtain ⟨a, e⟩ := (h1 _ (pa q).1).2.1 u m
    rwa [evE q u a e]
  have evc : ∀ q β, ev q (algebraMap X.k X.E β) = β := fun q β => evE q _ β (by simp [CharPTower.HasValueAtPlace₈])
  let lam : J → Dual X.k (Q' × ℕ →₀ X.k) := fun j => (ev (τ j) - ev b) ∘ₗ Φ
  have lam1 : ∀ j z t, lam j (.single z t) = t * (ev (τ j) (φ z) - ev b (φ z)) := fun j z t => by
    simp only [lam, Φ, LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, smul_eq_mul, LinearMap.sub_apply]
  let c' : V.toSubgroup × (J → ZMod p) → Dual X.k (Q' × ℕ →₀ X.k) := fun g => c g.1 + ∑ j, algebraMap (ZMod p) X.k (g.2 j) • lam j
  have c'1 : ∀ g a, c' g a = c g.1 a + ∑ j, algebraMap (ZMod p) X.k (g.2 j) * lam j a := fun g a => by
    simp only [c', LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have A1 : ∀ g a, c' (g, 0) a = c g a := fun g a => by simp [c'1]
  have A2 : ∀ j a, c' (1, Pi.single j 1) a = lam j a := fun j a => by
    rw [c'1, c10, zero_add, sum_eq_single j (fun i _ ne => by simp [Pi.single_eq_of_ne ne]) (fun o => absurd (mem_univ j) o)]
    simp
  let ρ : X.E →ₗ[X.k] Dual X.k (Q' × ℕ →₀ X.k) := (Finsupp.linearCombination X.k fun z : Q' × ℕ =>
    r z.1.1 ∘ₗ LinearMap.mulLeft X.k ((s z.1.1)⁻¹ ^ (z.2 + 1)) ∘ₗ LinearMap.mulRight X.k (X.d (s z.1.1))⁻¹).flip
  have ρ1 : ∀ m z t, ρ m (.single z t) = t * r z.1.1 ((s z.1.1)⁻¹ ^ (z.2 + 1) * (m / X.d (s z.1.1))) := fun m z t => by simp [ρ, div_eq_mul_inv]
  have ρa : ∀ m a, ρ m a = ∑ z ∈ a.support, a z * r z.1.1 ((s z.1.1)⁻¹ ^ (z.2 + 1) * (m / X.d (s z.1.1))) := fun m a => by
    conv_lhs => rw [← a.sum_single]
    rw [Finsupp.sum, map_sum]
    exact sum_congr rfl fun z _ => ρ1 m z (a z)
  let Ω : Submodule X.k X.E :=
    { carrier := {m | m ∈ K ∧ (∀ q, (q ≠ b ∧ ∀ j, q ≠ τ j) → m / X.d (s q) ∈ W q) ∧ ∀ q, m / X.d (s q) * s q ∈ W q}
      add_mem' := fun a b => ⟨add_mem a.1 b.1, fun q o => by rw [add_div]; exact add_mem (a.2.1 q o) (b.2.1 q o), fun q => by rw [add_div, add_mul]; exact add_mem (a.2.2 q) (b.2.2 q)⟩
      zero_mem' := ⟨zero_mem _, fun q _ => by simp, fun q => by simp⟩
      smul_mem' := fun t _ a => ⟨K.smul_mem a.1, fun q o => by rw [smul_div_assoc]; exact (hL q).sm t (a.2.1 q o), fun q => by rw [smul_div_assoc, smul_mul_assoc]; exact (hL q).sm t (a.2.2 q)⟩ }
  let M : AddSubmonoid X.E :=
    { carrier := {m | (∃ f, X.IsFixedBySubgroup₆ V f ∧ m = X.d f / f) ∧ ∀ q, (q ≠ b ∧ ∀ j, q ≠ τ j) → m / X.d (s q) ∈ W q}
      add_mem' := by
        rintro _ _ ⟨⟨f, f1, rfl⟩, f2⟩ ⟨⟨g, g1, rfl⟩, g2⟩
        refine ⟨?_, fun q o => by rw [add_div]; exact add_mem (f2 q o) (g2 q o)⟩
        by_cases f0 : f = 0
        · exact ⟨g, g1, by simp [f0]⟩
        by_cases g0 : g = 0
        · exact ⟨f, f1, by simp [g0]⟩
        exact ⟨f * g, fun γ u => by rw [smul_mul', f1 γ u, g1 γ u], by rw [X.d.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring⟩
      zero_mem' := ⟨⟨0, fun _ _ => smul_zero _, by simp⟩, fun _ _ => by simp⟩ }
  have le : ∀ m ∈ M, m ∈ Ω := by
    rintro _ ⟨⟨f, f1, rfl⟩, f2⟩
    exact ⟨div_mem (k.dK f ((k.hK f).2 f1)) ((k.hK f).2 f1), f2, fun q => x2_log (hL q) (k.sK q) (k.d0 q) (k.hD q) (k.hb q) ((k.hK f).2 f1)⟩
  have inj : ∀ q, (q ≠ b ∧ ∀ j, q ≠ τ j) → ∀ φ, φ - (s q)⁻¹ ∈ W q → ∀ m ∈ Ω, (∀ n, r q (φ ^ (n + 1) * (m / X.d (s q))) = 0) → m = 0 := fun q o φ y m u z => by
    obtain ⟨N, e⟩ := k.hb q _ (inv_mem (div_mem u.1 (k.dK _ (k.sK q))))
    exact (div_eq_zero_iff.1 ((hL q).inj y (u.2.1 q o) e z)).resolve_right (k.d0 q)
  have ker : ∀ m ∈ Ω, ∀ a, (∀ g, c' g a = 0) → ρ m a = 0 := fun m u a z => by
    have z1 : ∀ g, c g a = 0 := fun g => (A1 g a).symm.trans (z _)
    have z2 : ∀ j, ev (τ j) (Φ a) = ev b (Φ a) := fun j => sub_eq_zero.1 ((A2 j a).symm.trans (z _))
    have vz : ∀ q, ¬ (q ≠ b ∧ ∀ j, q ≠ τ j) → (Φ a - algebraMap X.k X.E (ev b (Φ a))) * (s q)⁻¹ ∈ W q := fun q o => by
      have e : ev q (Φ a) = ev b (Φ a) := by
        by_cases e : q = b
        · rw [e]
        · obtain ⟨j, rfl⟩ : ∃ j, q = τ j := by_contra fun y => o ⟨e, fun j w => y ⟨j, w⟩⟩
          exact z2 j
      exact e ▸ dv q _ (evx q _ (nΦ q o a))
    have T : ∀ q, r q ((Φ a - algebraMap X.k X.E (ev b (Φ a))) * m / X.d (s q)) =
        ∑ z ∈ a.support, a z * (if q = z.1.1 then r q ((s q)⁻¹ ^ (z.2 + 1) * (m / X.d (s q))) else 0) := fun q => by
      by_cases o : q ≠ b ∧ ∀ j, q ≠ τ j
      · have e : (Φ a - algebraMap X.k X.E (ev b (Φ a))) * m / X.d (s q) = ∑ z ∈ a.support, a z • (φ z * (m / X.d (s q))) - ev b (Φ a) • (m / X.d (s q)) := by
          generalize ev b (Φ a) = ε
          rw [show Φ a = ∑ z ∈ a.support, a z • φ z by simp only [Φ, Finsupp.linearCombination_apply, Finsupp.sum], sub_mul, sub_div, sum_mul, sum_div]
          congr 1
          · exact sum_congr rfl fun z _ => by rw [smul_mul_assoc, smul_div_assoc, mul_div_assoc]
          · rw [Algebra.smul_def, mul_div_assoc]
        rw [e, map_sub, map_sum, map_smul, (hL q).r0 _ (u.2.1 q o), smul_zero, sub_zero]
        refine sum_congr rfl fun z _ => ?_
        rw [map_smul, smul_eq_mul]
        congr 1
        split_ifs with w
        · rw [← sub_eq_zero, ← map_sub, ← sub_mul]
          subst w
          exact (hL _).r0 _ (mul_mem (n1 z) (u.2.1 _ o))
        · exact (hL q).r0 _ (mul_mem (n0 z q w) (u.2.1 q o))
      · rw [(hL q).r0 _ (by
          rw [show (Φ a - algebraMap X.k X.E (ev b (Φ a))) * m / X.d (s q) = (Φ a - algebraMap X.k X.E (ev b (Φ a))) * (s q)⁻¹ * (m / X.d (s q) * s q) by
            have := (hL q).ne
            field_simp]
          exact mul_mem (vz q o) (u.2.2 q))]
        exact (sum_eq_zero fun z _ => by rw [if_neg (fun w : q = z.1.1 => o (w ▸ z.1.2)), mul_zero]).symm
    obtain ⟨S, s1, s2⟩ := k.RS ((Φ a - algebraMap X.k X.E (ev b (Φ a))) * m) (mul_mem (sub_mem (c3 a z1) (K.algebraMap_mem _)) u.1) (a.support.image fun z => z.1.1)
    rw [ρa, ← s2]
    simp only [T]
    rw [sum_comm]
    refine sum_congr rfl fun z y => ?_
    rw [← mul_sum, sum_ite_eq' S z.1.1 fun q => r q ((s q)⁻¹ ^ (z.2 + 1) * (m / X.d (s q))), if_pos (s1 (mem_image_of_mem _ y))]
  have fr0 : ∀ a, ∃ a', (∀ g, c g a' = c g a ^ p) ∧ (∀ j, lam j a' = lam j a ^ p) ∧ ∀ m ∈ M, ρ m a' = ρ m a ^ p := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp [hp.ne_zero]⟩
    | add a b u v =>
      obtain ⟨a', a1, a2, a3⟩ := u
      obtain ⟨b', b1, b2, b3⟩ := v
      exact ⟨a' + b', fun g => by simp only [map_add, add_pow_char, a1, b1], fun j => by simp only [map_add, add_pow_char, a2, b2], fun m y => by simp only [map_add, add_pow_char, a3 m y, b3 m y]⟩
    | single z t =>
      obtain ⟨I, hI⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero z.2.succ_ne_zero hp.ne_zero)
      have pw := p2_pow (po z)
      rw [← pow_mul, hI] at pw
      obtain ⟨β, hβ⟩ := x2_cst p1 hp ok (po (z.1, I)) pw
      have E : ∀ q, ¬ (q ≠ b ∧ ∀ j, q ≠ τ j) → ev q (φ (z.1, I)) = ev q (φ z) ^ p + β := fun q o => by
        rw [sub_eq_iff_eq_add'.1 hβ, map_add, evc, evE q _ _ (ev_pow_prime (evx q _ (nx q o z)))]
      refine ⟨.single (z.1, I) (t ^ p), fun g => ?_, fun j => ?_, ?_⟩
      · simp [c, mul_pow, pole_cocycle_unique p1 hp ok (po (z.1, I)) pw g.2]
      · rw [lam1, lam1, E _ (oτ j), E _ ob, mul_pow, sub_pow_char]
        ring
      · rintro _ ⟨⟨f, f1, rfl⟩, -⟩
        rw [ρ1, ρ1, mul_pow, (hL z.1.1).residue_logDeriv_eq_pow (k.sK _) (k.d0 _) (k.hD _) (k.hb _) ((k.hK f).2 f1) z.2 I hI.symm]
  have fr : ∀ a, ∃ a', (∀ g, c' g a' = c' g a ^ p) ∧ ∀ m ∈ M, ρ m a' = ρ m a ^ p := fun a => by
    obtain ⟨a', a1, a2, a3⟩ := fr0 a
    refine ⟨a', fun g => ?_, a3⟩
    rw [c'1, c'1, add_pow_char, sum_pow_char, a1]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [a2, mul_pow, ← map_pow (algebraMap (ZMod p) X.k), ZMod.pow_card]
  choose f f1 f2 f3 using G
  have res : ∀ j u, u / X.d (s (τ j)) ∈ W (τ j) → r (τ j) (u / X.d (s (τ j))) = 0 := fun j u w => (hL _).r0 _ w
  have li' : LinearIndependent X.k (Sum.elim m fun j => X.d (f j) / f j) := Fintype.linearIndependent_iff.2 fun g e => by
    rw [Fintype.sum_sum_type] at e
    simp only [Sum.elim_inl, Sum.elim_inr] at e
    have g0 : ∀ j, g (.inr j) = 0 := fun j => by
      have e' := congrArg (fun u => r (τ j) (u / X.d (s (τ j)))) e
      simp only [add_div, sum_div, smul_div_assoc, map_add, map_sum, map_smul, zero_div, map_zero, smul_eq_mul] at e'
      rw [sum_eq_zero (fun i _ => by rw [res j _ ((mM i).2 _ _ (pa _)), mul_zero]), zero_add,
        sum_eq_single j (fun i _ ne => by rw [res j _ (f2 i _ (fun w => ne (τi w).symm) (bτ j)), mul_zero]) (fun o => absurd (mem_univ j) o)] at e'
      refine (mul_eq_zero.1 e').resolve_right fun w => f3 j ?_
      have := (hL (τ j)).step (x2_log (hL _) (k.sK _) (k.d0 _) (k.hD _) (k.hb _) ((k.hK _).2 (f1 j)))
      rwa [w, zero_smul, sub_zero] at this
    simp only [g0, zero_smul, sum_const_zero, add_zero] at e
    rintro (i | j)
    exacts [Fintype.linearIndependent_iff.1 li _ e i, g0 j]
  obtain ⟨fin, μ, μ1, μ2⟩ := x2_dual (γ := Sum.elim (fun i => (γ i, (0 : J → ZMod p))) fun j => ((1 : V.toSubgroup), Pi.single j (1 : ZMod p))) (l := fun g => Sum.elim (l g.1) g.2)
    (fun t => by
      obtain ⟨g, hg⟩ := su (t ∘ Sum.inl)
      exact ⟨(g, t ∘ Sum.inr), funext fun i => by rcases i with i | j <;> simp [hg]⟩) c'
    (fun g a => by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, A1, A2]
      rw [c'1, c2 g.1 a]
      exact congrArg _ (sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm)) ρ Ω M le
    (fun m u z => inj q₀ h₀ (s q₀)⁻¹ (by rw [sub_self]; exact zero_mem _) m u fun n => by simpa [z, -inv_pow] using (ρ1 m (⟨q₀, h₀⟩, n) 1).symm)
    ker fr (m := Sum.elim m fun j => X.d (f j) / f j)
    (by
      rintro (i | j)
      exacts [⟨(mM i).1, fun q _ => (mM i).2 _ _ (pa q)⟩, ⟨⟨f j, f1 j, rfl⟩, fun q o => f2 j q (o.2 j) o.1⟩]) li'
  refine ⟨M, fun _ => Iff.rfl, fin, ⟨μ, μ1, fun g q o n φ' c'' a a₀ po' ea eb => ?_⟩, fun q o m u m' u' z =>
    sub_eq_zero.1 (inj q o _ (by simp) _ (sub_mem (le m u) (le m' u')) z)⟩
  have e := ρ1 (μ g) (⟨q, o⟩, n) 1
  rw [μ2, one_mul, c'1] at e
  rw [← e]
  obtain ⟨β, hβ⟩ := x2_cst p1 hp ok po' (po (⟨q, o⟩, n))
  have sh : ∀ q' a', X.HasValueAtPlace₈ (W q') φ' a' → ev q' (φ (⟨q, o⟩, n)) = a' - β := fun q' a' w => evE q' _ _ (by
    unfold CharPTower.HasValueAtPlace₈ at w ⊢
    rwa [RingHom.map_sub, show φ (⟨q, o⟩, n) - (algebraMap X.k X.E a' - algebraMap X.k X.E β) = φ' - algebraMap X.k X.E a' by rw [← hβ]; ring])
  congr 1
  · simp [c, pole_cocycle_unique p1 hp ok po' (po (⟨q, o⟩, n)) g.1.2]
  · refine sum_congr rfl fun j _ => ?_
    rw [lam1, one_mul, sh _ _ (ea j), sh _ _ eb]
    ring
end ProPGrothendieck.CurveTowers.W.X
