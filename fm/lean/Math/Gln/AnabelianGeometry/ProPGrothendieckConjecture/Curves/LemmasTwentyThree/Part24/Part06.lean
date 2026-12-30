import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open Finset Module ProPGrothendieck.CurveTowers.S
open scoped Pointwise
section
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem x2_dual {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] {G P ι : Type} [Fintype ι] [AddCommGroup P] [Module k P] {γ : ι → G} {l : G → ι → ZMod p} (su : Function.Surjective l) (c : G → Dual k P)
    (hc : ∀ g a, c g a = ∑ i, l g i • c (γ i) a) (ρ : E →ₗ[k] Dual k P) (Ω : Submodule k E) (M : AddSubmonoid E) (le : ∀ m ∈ M, m ∈ Ω) (inj : ∀ m ∈ Ω, ρ m = 0 → m = 0)
    (ker : ∀ m ∈ Ω, ∀ a, (∀ g, c g a = 0) → ρ m a = 0) (fr : ∀ a, ∃ a', (∀ g, c g a' = c g a ^ p) ∧ ∀ m ∈ M, ρ m a' = ρ m a ^ p)
    {m : ι → E} (mM : ∀ i, m i ∈ M) (li : LinearIndependent k m) : (M : Set E).Finite ∧ ∃ μ : G → E, Set.range μ = M ∧ ∀ g, ρ (μ g) = c g := by
  let e := Fintype.equivFin ι
  exact p2_dual (γ := γ ∘ e.symm) (l := fun g i => l g (e.symm i)) (fun t => let ⟨g, hg⟩ := su (t ∘ e); ⟨g, funext fun i => by simp [hg]⟩) c
    (fun g a => (hc g a).trans (e.symm.sum_comp fun i => l g i • c (γ i) a).symm) ρ Ω M le inj ker fr (m := m ∘ e.symm) (fun i => mM _) (li.comp _ e.symm.injective)
variable {W : ValuationSubring E} {s : E} {r : E →ₗ[k] k} (h : p2L W s r)
include h
theorem x2_ev {b : E} {c : k} (g : (b - algebraMap k E c) * s⁻¹ ∈ W) : r (s⁻¹ * b) = c := by
  rw [show s⁻¹ * b = (b - algebraMap k E c) * s⁻¹ + c • s⁻¹ by rw [Algebra.smul_def]; ring, map_add, map_smul, h.r0 _ g, h.r1, zero_add, smul_eq_mul, mul_one]
variable {d : Derivation k E E} {K : IntermediateField k E} (sK : s ∈ K) (d0 : d s ≠ 0) (hD : ∀ a ∈ K, a ∈ W → d a / d s ∈ W) (hb : ∀ a ∈ K, ∃ n, a * s ^ n ∈ W)
include sK d0 hD hb
theorem x2_log {f : E} (fK : f ∈ K) : d f / f / d s * s ∈ W := by
  have U : ∀ f ∈ K, f ∈ W → f⁻¹ ∈ W → d f / f / d s * s ∈ W := fun f a b c => by
    rw [show d f / f / d s * s = d f / d s * f⁻¹ * s by ring]
    exact mul_mem (mul_mem (hD f a b) c) h.s1
  have key : ∀ n : ℕ, ∀ f ∈ K, f ∈ W → f⁻¹ * s ^ n ∈ W → d f / f / d s * s ∈ W := by
    intro n
    induction n with
    | zero => exact fun f a b c => U f a b (by simpa using c)
    | succ n ih =>
      intro f a b c
      by_cases i : f⁻¹ ∈ W
      · exact U f a b i
      have f0 : f ≠ 0 := fun e => i (by simp [e, zero_mem])
      have g := ih (f * s⁻¹) (mul_mem a (inv_mem sK)) (by simpa [mul_comm] using h.u _ i) (by
        rw [mul_inv, inv_inv, mul_assoc, ← pow_succ']
        exact c)
      have e : d f / f / d s * s = d (f * s⁻¹) / (f * s⁻¹) / d s * s + 1 := by
        have s0 := h.ne
        rw [d.leibniz, d.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      rw [e]
      exact add_mem g (one_mem _)
  by_cases f0 : f = 0
  · simp [f0, zero_mem]
  rcases W.mem_or_inv_mem f with a | a
  · obtain ⟨n, e⟩ := hb _ (inv_mem fK)
    exact key n f fK a e
  · obtain ⟨n, e⟩ := hb _ fK
    have g := key n f⁻¹ (inv_mem fK) a (by rwa [inv_inv])
    have e : d f / f / d s * s = -(d f⁻¹ / f⁻¹ / d s * s) := by
      rw [d.leibniz_inv, smul_eq_mul]
      field_simp
    rw [e]
    exact neg_mem g
end
variable {p : ℕ} {X : CharPTower p} {V : OpenSubgroup X.F}
structure x2K {Q : Type} (X : CharPTower p) (V : OpenSubgroup X.F) (W : Q → ValuationSubring X.E) (s : Q → X.E) (r : Q → X.E →ₗ[X.k] X.k) (K : IntermediateField X.k X.E) : Prop where
  hK : ∀ a, a ∈ K ↔ X.IsFixedBySubgroup₆ V a
  sK : ∀ q, s q ∈ K
  dK : ∀ a ∈ K, X.d a ∈ K
  d0 : ∀ q, X.d (s q) ≠ 0
  hD : ∀ q, ∀ a ∈ K, a ∈ W q → X.d a / X.d (s q) ∈ W q
  hb : ∀ q, ∀ a ∈ K, ∃ n, a * s q ^ n ∈ W q
  RS : ∀ u ∈ K, ∀ T : Finset Q, ∃ S, T ⊆ S ∧ ∑ q ∈ S, r q (u / X.d (s q)) = 0
variable (p1 : P1) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary)
include p1 hp ok
theorem x2_reg {W : ValuationSubring X.E} {s a : X.E} (h : X.IsParameterAtPlace W s) (fa : X.IsFixedBySubgroup₆ V a) (m : a ∈ W) : X.d s ≠ 0 ∧ X.d a / X.d s ∈ W := by
  have := Fact.mk hp
  obtain ⟨K, hK, _, td⟩ := p2_K X V ok
  obtain ⟨-, f2⟩ := exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) (E := X.E) K td
  obtain ⟨r, hL⟩ := p2_loc h ((p1 p X V hp ok).1 W h.1).2.1
  have sK : s ∈ K := (hK _).2 fun γ _ => h.2.1 γ trivial
  have f3 := fun a (m : a ∈ K) => (f2 W ⟨s, sK⟩ r hL ⟨a, m⟩).2
  refine ⟨fun z => ?_, hL.reg X.d m (f3 a ((hK a).2 fa))⟩
  obtain ⟨b, e⟩ := f3 X.x ((hK _).2 fun γ _ => ok.2.2.2.1 γ trivial)
  have := congrArg X.d e
  rw [p2L.der] at this
  exact one_ne_zero (ok.2.2.2.2.1.symm.trans (this.trans (mul_eq_zero_of_right _ z)))
theorem exists_x2K_of_orbit_representatives {Q : Type} {W : Q → ValuationSubring X.E} {s : Q → X.E} {r : Q → X.E →ₗ[X.k] X.k} (pa : ∀ q, X.IsParameterAtPlace (W q) (s q)) (hL : ∀ q, p2L (W q) (s q) (r q))
    (cov : ∀ W', IsPlaceTrivialOnConstants X.k W' → ∃ q, ∃ γ ∈ V, W' = γ • W q) (uq : ∀ q q', ∀ γ ∈ V, W q' = γ • W q → q' = q) : ∃ K, x2K X V W s r K := by
  classical
  have := Fact.mk hp
  let _ := ZMod.algebra X.k p
  obtain ⟨K, hK, _, td⟩ := p2_K X V ok
  obtain ⟨f1, f2⟩ := exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) (E := X.E) K td
  have sK : ∀ q, s q ∈ K := fun q => (hK _).2 fun γ _ => (pa q).2.1 γ trivial
  have f3 := fun q a (m : a ∈ K) => f2 (W q) ⟨_, sK q⟩ _ (hL q) ⟨a, m⟩
  have h2 := (p1 p X V hp ok).2.1
  choose φ cc po using fun z : Q × ℕ => exists_pole_cocycle_of_fixed (W z.1) p1 hp ok ((hK _).1 (pow_mem (inv_mem (sK z.1)) (z.2 + 1)))
  have ok' := ok
  obtain ⟨-, -, op, fx, dx, dg, -, -, hn⟩ := ok'
  obtain ⟨n, -, cd, -, -⟩ := hn V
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
  exact ⟨K, hK, sK, dK, d0, hD, hb, RS⟩
end ProPGrothendieck.CurveTowers.W.X
