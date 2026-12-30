import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.W ProPGrothendieck.CurveTowers.W.X Finset Multiplicative
open scoped Pointwise
def FormsAtWeierstrassPoint : Prop := S.ForAllCurvesWithLayer fun p X _ => ∀ [NeZero p] W s, p ≠ 2 → X.IsParameterAtPlace W s → (∀ m m', X.IsFixedBySubgroup₆ ⊤ m → X.IsFixedBySubgroup₆ ⊤ m' → (∀ W, IsRegularFormAt X W m ∧ IsRegularFormAt X W m') → W.valuation (wr X m m' / X.d s ^ 3) < 1) →
  ∃ (χ : X.F →* Multiplicative (ZMod p)) (σ : X.F), ∃ m ∈ X.M χ.ker, IsLocallyConstant χ ∧ χ σ = ofAdd 1 ∧ ∀ η, η = ∑ q : ZMod p, σ ^ q.val • m → W.valuation (η / X.d s) = 1 ∧ (∃ η' ∈ X.M ⊤, W.valuation (X.d (η' / η) / (s * X.d s)) = 1) ∧
    ∀ ω ∈ X.M χ.ker, σ • ω - ω = 2 * η ∨ σ • ω - ω = -2 * η → W.valuation (X.d (ω / η) / X.d s) = 1
theorem map_inv_pow_mul_eq_powerSeries_coeff {k E : Type} [Field k] [Field E] [Algebra k E] {W : ValuationSubring E} {s g : E} {r : E →ₗ[k] k} (hL : p2L W s r) {f : PowerSeries k} (n : ℕ) (h : (g - Polynomial.aeval s (PowerSeries.trunc (n + 1) f)) / s ^ (n + 1) ∈ W) :
    r (s⁻¹ ^ (n + 1) * g) = PowerSeries.coeff n f := by
  have := hL.r0 _ h
  rw [div_eq_inv_mul, ← inv_pow, mul_sub, map_sub, sub_eq_zero, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, mul_sum, map_sum, sum_range_succ, sum_eq_zero fun i o => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 o)
    rw [mul_left_comm, ← Algebra.smul_def, map_smul, show s⁻¹ ^ (i + j + 1 + 1) * s ^ i = s⁻¹ ^ (j + 2) by rw [show i + j + 1 + 1 = j + 2 + i by ring, pow_add _ _ i, mul_assoc, ← mul_pow, inv_mul_cancel₀ hL.ne, one_pow, mul_one], hL.r2, smul_zero]] at this
  rw [this, zero_add, mul_left_comm, ← Algebra.smul_def, map_smul, pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hL.ne, one_pow, mul_one, hL.r1, smul_eq_mul, mul_one]
variable {p : ℕ} {X : CharPTower p} (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) {V : OpenSubgroup X.F} {W : ValuationSubring X.E} {s a ψ : X.E} {r : X.E →ₗ[X.k] X.k} {μ : X.F → X.E} {γ : X.F} {b : X.F → X.k}
theorem pa_smul₂ (ps : X.IsParameterAtPlace W s) (δ : X.F) : X.IsParameterAtPlace (δ • W) s := ⟨place_smul₂ ps.1 δ, ps.2.1, ps.2.1 δ trivial ▸ (x3_sl δ).2 ps.2.2.1, (MulAction.surjective δ).forall.2 fun a o => by
  obtain ⟨c, e⟩ := (W.valuation_le_iff _ _).1 (ps.2.2.2 a ((x3_sl δ).1 o))
  exact ((δ • W).valuation_le_iff _ _).2 ⟨⟨δ • c.1, ValuationSubring.smul_mem_pointwise_smul _ _ _ c.2⟩, by rw [← e, smul_mul', ps.2.1 δ trivial]⟩⟩
theorem smul_algebraMap_constant_eq (δ : X.F) (c : X.k) : δ • algebraMap X.k X.E c = algebraMap _ _ c := smul_algebraMap δ c
theorem smul_mem_place₃ (w : IsPlaceTrivialOnConstants X.k W) (c : X.k) (m : a ∈ W) : c • a ∈ W := Algebra.smul_def c a ▸ mul_mem (w.2 _ (isAlgebraic_algebraMap c)) m
include ok
theorem smul_differential_of_fixed (h : X.IsFixedBySubgroup₆ ⊤ s) (δ : X.F) : δ • X.d s = X.d s := by rw [← ok.2.2.2.2.2.1, h δ trivial]
theorem regular_smul_of_forall_regular (h : ∀ W, IsRegularFormAt X W a) (δ : X.F) (W) : IsRegularFormAt X W (δ • a) := fun s o => by
  have := ValuationSubring.smul_mem_pointwise_smul δ _ _ (h _ s (pa_smul₂ o δ⁻¹))
  rwa [smul_inv_smul, smul_div₀', smul_differential_of_fixed ok o.2.1] at this
theorem fixed_of_mem_levelField {V} (h : a ∈ X.M V) : X.IsFixedBySubgroup₆ V a := fun γ o => h.1.elim fun f e => by rw [e.2, smul_div₀', ← ok.2.2.2.2.2.1, e.1 γ o]
include hp
theorem smul_eq_self_of_mem_all_places (h : ∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) (γ : X.F) : γ • a = a := ((p1_holds p X ⊤ hp ok).2.1 a h).elim fun c e => e ▸ smul_algebraMap_constant_eq γ c
variable (ps : X.IsParameterAtPlace W s) (hL : p2L W s r) (du : X.FormsDualToClasses V μ) (fa : X.IsFixedBySubgroup₆ ⊤ a) {n : ℕ} (an : a * s ^ n ∈ W) (m : γ ∈ V)
include ps hL du fa an m
theorem cocycle_eq_sum_mul_of_smul_eq_add {J : Type} [Fintype J] (g : J → X.F) (hg : ∀ δ, ∃! j, δ * g j ∈ V) (w : J → X.k) (h1 : ∀ j δ, δ * g j ∈ V → ψ - w j • a ∈ δ • W) (h2 : ∀ W', IsPlaceTrivialOnConstants X.k W' → (∀ δ : X.F, W' ≠ δ • W) → ψ ∈ W') (h3 : γ • ψ = ψ + algebraMap _ _ (b γ)) :
    b γ = ∑ j, w j * r (a * (g j • μ γ / X.d s)) := by
  classical
  choose φ c h using fun (j : J) (i : ℕ) => exists_pole_cocycle_of_fixed ((g j)⁻¹ • W) p1_holds hp ok (x3_fs V (i + 1) ps)
  have e := smul_eq_self_of_mem_all_places hp ok (a := ψ - ∑ j, w j • ∑ i ∈ range n, r (a * s ^ i) • φ j i) (fun W' w' => by
    by_cases o : ∃ δ : X.F, W' = δ • W
    · obtain ⟨δ, rfl⟩ := o
      obtain ⟨j, j1, j2⟩ := hg δ
      have t := ValuationSubring.smul_mem_pointwise_smul δ _ _ (hL.pol n an)
      simp only [smul_sub, smul_sum, smul_comm δ, fa δ trivial, x3_fs ⊤ _ ps δ trivial] at t
      rw [← add_sum_erase _ _ (mem_univ j)]
      convert sub_mem (add_mem (h1 j δ j1) (smul_mem_place₃ w' (w j) (sub_mem t (sum_mem fun i (_ : i ∈ range n) => smul_mem_place₃ w' (r (a * s ^ i)) (((h j i).1 _ w').1 ⟨_, j1, by simp [smul_smul]⟩))))) (sum_mem fun j' (u : j' ∈ univ.erase j) => smul_mem_place₃ w' (w j') (sum_mem fun i (_ : i ∈ range n) =>
        smul_mem_place₃ w' (r (a * s ^ i)) (((h j' i).1 _ w').2 fun ε v e => ne_of_mem_erase u (j2 j' (by
          rw [show δ = ε * (g j')⁻¹ from inv_mul_eq_one.1 (ok.2.2.2.2.2.2.2.1 W _ ps.1 (by rw [mul_smul, mul_smul, ← e, inv_smul_smul]))]; simpa using v))))) using 1
      simp only [smul_sub, sum_sub_distrib]; abel
    exact sub_mem (h2 W' w' (not_exists.1 o)) (sum_mem fun j _ => smul_mem_place₃ w' _ (sum_mem fun i _ => smul_mem_place₃ w' _ (((h j i).1 _ w').2 fun ε _ e => o ⟨_, e.trans (smul_smul ..)⟩)))) γ
  simp only [smul_sub, smul_sum (r := γ), smul_comm γ, h3, fun j i => (h j i).2 γ m, smul_add, sum_add_distrib] at e
  refine (algebraMap X.k X.E).injective ((show _ = ∑ j, w j • ∑ i ∈ range n, r (a * s ^ i) • algebraMap X.k X.E (c j i γ) by linear_combination e).trans ?_)
  simp only [Algebra.smul_def, ← map_mul, ← map_sum]
  refine congrArg _ (sum_congr rfl fun j _ => congrArg _ ?_)
  obtain ⟨f, f1, f2⟩ := du.2 _ s (pa_smul₂ ps (g j)⁻¹) γ m
  replace f1 : ∀ N, (g j • μ γ / X.d s - Polynomial.aeval s (PowerSeries.trunc N f)) / s ^ N ∈ W := fun N => by
    have := ValuationSubring.mem_inv_pointwise_smul_iff.1 (f1 N)
    rwa [smul_div₀', smul_sub, smul_div₀', smul_differential_of_fixed ok ps.2.1, smul_pow', show g j • Polynomial.aeval s _ = Polynomial.aeval (g j • s) _ from (Polynomial.aeval_algHom_apply (MulSemiringAction.toAlgHom X.k X.E (g j)) s _).symm, ps.2.1 _ trivial] at this
  have := hL.r0 _ (mul_mem (hL.pol n an) (show g j • μ γ / X.d s ∈ W by simpa using f1 0))
  rw [sub_mul, map_sub, sub_eq_zero, sum_mul, map_sum] at this
  exact (this.trans (sum_congr rfl fun i _ => by rw [smul_mul_assoc, map_smul, map_inv_pow_mul_eq_powerSeries_coeff hL i (f1 _), f2 i _ _ (h j i), smul_eq_mul])).symm
omit hp ok ps hL du fa an m
set_option maxHeartbeats 800000 in
theorem formsAtWeierstrassPoint_holds : FormsAtWeierstrassPoint := by
  intro p X _ hp ok _ W s p2 ps we
  classical
  have := Fact.mk hp
  let _ := ZMod.algebra X.k p
  have P2 := fun V => p2_of p1_holds p X V hp ok
  obtain ⟨r, hL⟩ := p2_loc ps ((p1_holds p X ⊤ hp ok).1 W ps.1).2.1
  obtain ⟨⟨μ, du⟩, -, u0⟩ := P2 ⊤
  obtain ⟨η₀, m0, u0⟩ := u0 W s ps
  have s0 := hL.ne
  have d0 : X.d s ≠ 0 := fun e => by simp [e] at u0
  have t2 : (2 : X.k) ≠ 0 := fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((CharP.cast_eq_zero_iff X.k p 2).1 o))
  have hD : ∀ a ∈ W, X.d a / X.d s ∈ W := fun a aW => by
    obtain ⟨K, hK, _, td⟩ := p2_K X ⟨MulAction.stabilizer _ a, ok.2.2.1 a⟩ ok
    exact hL.reg X.d aW ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) K td).2 W ⟨s, (hK s).2 fun γ _ => ps.2.1 γ trivial⟩ r hL ⟨a, (hK a).2 fun _ => id⟩).2
  have dv := fun {g} o => valuation_sub_residue_and_deriv_sub_residue_lt_one hL (K := ⊤) (g := g) trivial d0 (fun a _ => hD a) trivial o
  have le := fun {a} => W.valuation_le_one_iff a
  have qW : ∀ {η m}, W.valuation (η / X.d s) = 1 → m / X.d s ∈ W → m / η ∈ W := fun u o => by rw [← div_div_div_cancel_right₀ d0, ← le, map_div₀, u, div_one]; exact le.2 o
  have z1 : ∀ {η m}, W.valuation (η / X.d s) = 1 → X.IsFixedBySubgroup₆ ⊤ η → X.IsFixedBySubgroup₆ ⊤ m → (∀ W, IsRegularFormAt X W η) → (∀ W, IsRegularFormAt X W m) → r (s⁻¹ ^ 2 * (m / η)) = 0 := fun {η m} u a b c d => by
    have e := we η m a b fun W => ⟨c W, d W⟩
    have η0 : η ≠ 0 := fun e => by simp [e] at u
    rw [show wr X η m / X.d s ^ 3 = (η / X.d s) ^ 2 * (X.d (m / η) / X.d s) by rw [wr, Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp, map_mul, map_pow, u, one_pow, one_mul] at e
    exact by_contra fun o => e.ne (x3_u1 ps.1 (dv (qW u (d W s ps))).2 o)
  have du1 : ∀ {a ψ : X.E} {c : X.F → X.k} {n : ℕ}, X.IsFixedBySubgroup₆ ⊤ a → a * s ^ n ∈ W → X.HasPolarPartOnOrbit ⊤ W a ψ c → ∀ γ, c γ = r (a * (μ γ / X.d s)) := fun fa an h γ => by
    simpa using cocycle_eq_sum_mul_of_smul_eq_add hp ok ps hL du fa an (γ := γ) trivial (fun _ : Unit => 1) (fun _ => ⟨(), trivial, fun _ _ => rfl⟩) 1 (fun _ δ _ => by simpa using (h.1 _ (place_smul₂ ps.1 δ)).1 ⟨δ, trivial, rfl⟩) (fun W' w o => (h.1 W' w).2 fun δ _ => o δ) (h.2 γ trivial)
  have mM : ∀ γ, μ γ ∈ X.M ⊤ := fun γ => du.1.le ⟨γ, trivial, rfl⟩
  have vs : 0 < W.valuation s := zero_lt_iff.2 ((map_ne_zero _).2 s0)
  have fn : ∀ (n : ℕ) {η}, W.valuation (η / X.d s) = 1 → X.IsFixedBySubgroup₆ ⊤ η → (∀ m ∈ X.M ⊤, r (s⁻¹ ^ (n + 1) * (m / η)) = 0) → ∃ x, X.IsFixedBySubgroup₆ ⊤ x ∧ x - s⁻¹ ^ (n + 1) * (X.d s / η) ∈ W ∧ W.valuation (x * s ^ (n + 1)) = 1 ∧ ∀ W', IsPlaceTrivialOnConstants X.k W' → (∀ δ : X.F, W' ≠ δ • W) → x ∈ W' := fun n η u f z => by
    have fa : X.IsFixedBySubgroup₆ ⊤ (s⁻¹ ^ (n + 1) * (X.d s / η)) := fun δ _ => by rw [smul_mul', smul_div₀', smul_differential_of_fixed ok ps.2.1, f δ trivial, x3_fs ⊤ _ ps δ trivial]
    obtain ⟨x, c, h⟩ := exists_pole_cocycle_of_fixed (V := ⊤) W p1_holds hp ok fa
    have v : W.valuation (s⁻¹ ^ (n + 1) * (X.d s / η) * s ^ (n + 1)) = 1 := by rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ s0, one_pow, one_mul, ← inv_div, map_inv₀, u, inv_one]
    have t := (h.1 W ps.1).1 ⟨1, trivial, (one_smul _ _).symm⟩
    refine ⟨x, fun γ _ => by rw [h.2 γ trivial, du1 fa (le.1 v.le) h, mul_assoc, mul_comm (_ / η), div_mul_div_cancel₀ d0, z _ (mM γ), map_zero, add_zero], t, (W.valuation.map_eq_of_sub_lt ?_).trans v, fun W' w o => (h.1 W' w).2 fun δ _ => o δ⟩
    rw [v, ← sub_mul, pow_succ s, ← mul_assoc]; exact valuation_mul_lt_one_of_mem₈ ps.2.2.1 (mul_mem t (pow_mem hL.s1 n))
  obtain ⟨x, x1, x2, x3, x4⟩ := fn 1 u0 (fixed_of_mem_levelField ok m0) fun m o => z1 u0 (fixed_of_mem_levelField ok m0) (fixed_of_mem_levelField ok o) m0.2 o.2
  have g3 : ∀ y, X.IsFixedBySubgroup₆ ⊤ y → W.valuation (y * s ^ 3) = 1 → (∀ W', IsPlaceTrivialOnConstants X.k W' → (∀ δ : X.F, W' ≠ δ • W) → y ∈ W') → False := fun y y1 y3 y4 => by
    obtain ⟨n, n2, -, ⟨m, mm, li⟩, -⟩ := ok.2.2.2.2.2.2.2.2 ⊤
    have : ∀ i, ∃ c : X.k, m i = c • η₀ := fun i => ⟨r (s⁻¹ ^ (0 + 1) * (m i / η₀)), by_contra fun o => by
      have η0 : η₀ ≠ 0 := fun e => by simp [e] at u0
      have l := (dv (qW u0 ((mm i).2 W s ps))).1
      generalize r _ = c at l o
      obtain ⟨j, e⟩ := exists_order_at_place p1_holds hp ok ps.1 (a := m i / η₀ - algebraMap _ _ c) fun e => o (by rw [Algebra.smul_def, ← sub_eq_zero.1 e, div_mul_cancel₀ _ η0])
      replace e := e s ps
      obtain ⟨α, β, q⟩ : ∃ α β : ℕ, j + 1 = (2 * α + 3 * β : ℕ) := by
        have := (zpow_lt_one_iff_right_of_lt_one₀ vs ps.2.2.1).1 (e ▸ l)
        exact ⟨((j + 1) / 2 - (j + 1) % 2).toNat, ((j + 1) % 2).toNat, by omega⟩
      have v : W.valuation (x ^ α * y ^ β * s ^ (2 * α + 3 * β)) = 1 := by rw [pow_add, pow_mul, pow_mul, mul_mul_mul_comm, ← mul_pow, ← mul_pow, map_mul, map_pow, map_pow, x3, y3]; simp
      have fa : X.IsFixedBySubgroup₆ ⊤ (x ^ α * y ^ β) := fun δ _ => by rw [smul_mul', smul_pow', smul_pow', x1 δ trivial, y1 δ trivial]
      have z : ∀ m ∈ X.M ⊤, r (x ^ α * y ^ β * (m / X.d s)) = 0 := fun m o => (du.1.ge o).elim fun γ e => e.2 ▸ (du1 (c := 0) (ψ := x ^ α * y ^ β) fa (le.1 v.le)
        ⟨fun W' w => ⟨fun _ => by simp, fun o => mul_mem (pow_mem (x4 W' w fun δ => o δ trivial) _) (pow_mem (y4 W' w fun δ => o δ trivial) _)⟩, fun δ _ => (fa δ trivial).trans (by simp)⟩ γ).symm
      have w : W.valuation (x ^ α * y ^ β * ((m i / η₀ - algebraMap _ _ c) * (η₀ / X.d s)) * s) = 1 := by
        rw [← v, map_mul, map_mul, map_mul _ _ (_ / _), u0, e, mul_one, mul_assoc, ← zpow_add_one₀ vs.ne', q, zpow_natCast, map_mul _ _ (s ^ _), map_pow _ s]
      have := hL.step (le.1 w.le)
      rw [show r _ = 0 by rw [sub_mul, div_mul_div_cancel₀ η0, mul_sub, mul_left_comm _ (algebraMap _ _ c), ← Algebra.smul_def, map_sub, map_smul, z _ (mm i), z _ m0]; simp, zero_smul, sub_zero] at this
      exact (valuation_mul_lt_one_of_mem₈ ps.2.2.1 this).ne w⟩
    obtain ⟨c, e⟩ := this ⟨0, by omega⟩
    obtain ⟨c', e'⟩ := this ⟨1, by omega⟩
    exact li.ne_zero _ (e.trans (by rw [neg_eq_zero.1 (LinearIndependent.pair_iff.1 (show LinearIndependent X.k ![m ⟨0, by omega⟩, m ⟨1, by omega⟩] by convert li.comp _ (Fin.castLE_injective n2) using 1; ext i; fin_cases i <;> rfl) c' (-c)
      (by rw [e, e', smul_smul, smul_smul, ← add_smul]; simp [mul_comm])).2, zero_smul]))
  have s1 : X.IsFixedBySubgroup₆ ⊤ s⁻¹ := by simpa using x3_fs ⊤ 1 ps
  obtain ⟨φ, c, hφ⟩ := exists_pole_cocycle_of_fixed (V := ⊤) W p1_holds hp ok s1
  have s2 : s⁻¹ * s ^ 1 ∈ W := by simp [s0]
  let L : ∀ {A : Type} [Add A], (X.F → A) → Prop := fun f => IsLocallyConstant f ∧ ∀ a b, f (a * b) = f a + f b
  have lc : ∀ a : X.E, IsLocallyConstant fun γ : X.F => γ • a := fun a => CurveTowers.e1_loc a ((ok.2.2.1 a).mem_nhds (one_smul _ a))
  have ai := (algebraMap X.k X.E).injective
  let Q := fun (f : X.F → X.k) (ψ : X.E) (b : X.F → X.k) => (∀ δ, ψ - f δ • x ∈ δ • W) ∧ (∀ W', IsPlaceTrivialOnConstants X.k W' → (∀ δ : X.F, W' ≠ δ • W) → ψ ∈ W') ∧ ∀ γ, γ • ψ = ψ - f γ • x + algebraMap _ _ (b γ)
  have QL : ∀ {f : X.F → X.k} {ψ : X.E} {b}, L f → (∀ γ, γ • ψ = ψ - f γ • x + algebraMap _ _ (b γ)) → L b := fun {f ψ b} l h => ⟨.desc _ _ (by convert (lc ψ).comp₂ l.1 fun u v => u - (ψ - v • x) with γ; simp [h]) ai, fun γ δ => ai (by
    have := h (γ * δ)
    rw [mul_smul, h δ, smul_add, smul_sub, smul_comm γ, x1 γ trivial, smul_algebraMap_constant_eq, h γ, l.2, add_smul] at this
    rw [map_add]; linear_combination -this)⟩
  have cL : L c := QL (f := 0) ⟨.const _, by simp⟩ fun γ => by simpa using hφ.2 γ trivial
  have iv : ∀ {A : Type} [AddGroup A] {f : X.F → A}, L f → f 1 = 0 ∧ ∀ γ, f γ⁻¹ = -f γ := fun l => have := left_eq_add.1 (mul_one (1 : X.F) ▸ l.2 1 1 :); ⟨this, fun γ => eq_neg_of_add_eq_zero_left (by rw [← l.2, inv_mul_cancel, this])⟩
  have fr : ∀ {δ ε : X.F}, δ • W = ε • W → δ = ε := fun e => inv_mul_eq_one.1 (ok.2.2.2.2.2.2.2.1 W _ ps.1 (by rw [mul_smul, ← e, inv_smul_smul]))
  have ex : ∀ χ : X.F → ZMod p, L χ → ∃ ψ b, Q (algebraMap _ _ ∘ χ) ψ b := fun χ l => by
    let a : ValuationSubring X.E → X.E := fun W' => if o : ∃ δ : X.F, W' = δ • W then algebraMap _ X.k (χ o.choose) • x else 0
    have a1 : ∀ δ, a (δ • W) = algebraMap _ X.k (χ δ) • x := fun δ => (dif_pos ⟨δ, rfl⟩).trans (by rw [← fr (Exists.choose_spec (p := fun ε : X.F => δ • W = ε • W) _)])
    have a2 : ∀ (γ : X.F) W', (¬ ∃ δ : X.F, W' = δ • W) → a (γ • W') = 0 := fun γ W' o => dif_neg fun ⟨δ, e⟩ => o ⟨γ⁻¹ * δ, by rw [mul_smul, ← e, inv_smul_smul]⟩
    obtain ⟨ψ, h⟩ := (p1_holds p X ⟨(MonoidHom.mk' (ofAdd ∘ χ) l.2).ker, l.1 {0}⟩ hp ok).2.2 a (univ.image fun q => Function.invFun χ q • W) fun W' => by
      by_cases o : ∃ δ : X.F, W' = δ • W
      · obtain ⟨δ, rfl⟩ := o
        exact ⟨fun γ _ => by rw [a1, smul_comm, x1 γ trivial], fun γ (u : χ γ = 0) => by rw [smul_smul, a1, a1, l.2, u, zero_add], .inr ⟨Function.invFun χ (χ δ) * δ⁻¹,
          show χ _ = 0 by rw [l.2, (iv l).2, Function.invFun_eq (f := χ) ⟨δ, rfl⟩, add_neg_cancel], mem_image.2 ⟨χ δ, mem_univ _, by simp [smul_smul]⟩⟩⟩
      rw [show a W' = 0 from dif_neg o]
      exact ⟨fun _ _ => smul_zero _, fun γ _ => a2 γ W' o, .inl (zero_mem _)⟩
    choose b hb using fun γ : X.F => (p1_holds p X ⊤ hp ok).2.1 (γ • ψ - (ψ - algebraMap _ X.k (χ γ) • x)) ((MulAction.surjective γ).forall.2 fun W' w => by
      have w' : IsPlaceTrivialOnConstants X.k W' := by simpa using place_smul₂ w γ⁻¹
      have t := sub_mem (ValuationSubring.smul_mem_pointwise_smul γ _ _ (h W' w')) (h _ w)
      by_cases o : ∃ δ : X.F, W' = δ • W
      · obtain ⟨δ, rfl⟩ := o
        convert t using 1
        rw [smul_smul, a1, a1, l.2, smul_sub, smul_comm γ, x1 γ trivial, map_add, add_smul]; ring
      rw [a2 γ W' o, show a W' = 0 from dif_neg o, sub_zero] at t
      exact sub_add _ ψ _ ▸ add_mem t (smul_mem_place₃ w _ (x4 _ w fun δ e => o ⟨γ⁻¹ * δ, by rw [mul_smul, ← e, inv_smul_smul]⟩)))
    exact ⟨ψ, b, fun δ => a1 δ ▸ h _ (place_smul₂ ps.1 δ), fun W' w o => by simpa [show a W' = 0 from dif_neg (not_exists.2 o)] using h W' w, fun γ => eq_add_of_sub_eq' (hb γ)⟩
  choose! ψ b hQ using ex
  have bL := fun χ l => QL (f := algebraMap _ _ ∘ χ) ⟨l.1.comp _, fun _ _ => by simp [l.2]⟩ (hQ χ l).2.2
  have Ql : ∀ {J : Type} [Fintype J] (e : J → X.k) (χ : J → X.F → ZMod p) f, (∀ j, L (χ j)) → (∀ γ, f γ = ∑ j, e j * algebraMap _ _ (χ j γ)) → Q f (∑ j, e j • ψ (χ j)) fun γ => ∑ j, e j * b (χ j) γ := fun e χ f l h =>
    ⟨fun δ => by simpa [h, sum_smul, mul_smul, smul_sub] using sum_mem fun j (_ : j ∈ univ) => smul_mem_place₃ (place_smul₂ ps.1 δ) (e j) ((hQ _ (l j)).1 δ), fun W' w o => sum_mem fun j _ => smul_mem_place₃ w _ ((hQ _ (l j)).2.1 W' w o),
      fun γ => by simp only [smul_sum, smul_comm γ, (hQ _ (l _)).2.2, h, sum_smul, mul_smul, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, map_sum, map_mul, ← Algebra.smul_def, Function.comp]⟩
  have on : ∀ {χ : X.F → ZMod p} {γ}, L χ → (∀ n : ℕ, χ (γ ^ n) = n * χ γ) ∧ (χ γ ≠ 0 → ∃ σ, χ σ = 1) := fun {χ γ} l => have t : ∀ n : ℕ, χ (γ ^ n) = n * χ γ := fun n => n.rec (by simp [(iv l).1]) fun n i => by rw [pow_succ, l.2, i, Nat.cast_succ, add_one_mul]
    ⟨t, fun o => ⟨γ ^ (χ γ)⁻¹.val, by rw [t, ZMod.natCast_zmod_val, inv_mul_cancel₀ o]⟩⟩
  obtain ⟨χ, ψ', b', γ, l, q, k0, k1, k2⟩ : ∃ χ ψ b γ, L χ ∧ Q (algebraMap (ZMod p) _ ∘ χ) ψ b ∧ χ γ = 0 ∧ c γ ≠ 0 ∧ b γ ≠ 0 := by
    by_contra! H
    obtain ⟨γ₀, -, rfl⟩ := du.1.ge m0
    have c0 : c γ₀ ≠ 0 := fun o => u0.not_lt (by simpa [← du1 s1 s2 hφ, o] using (dv (le.1 u0.le)).1)
    have qd : ∀ χ χ', L χ → L χ' → ∀ γ, algebraMap _ _ (χ' γ) * b χ γ = algebraMap _ _ (χ γ) * b χ' γ := fun χ χ' l l' γ => by
      have t : ∀ γ, c γ ≠ 0 → algebraMap _ _ (χ' γ) * b χ γ = algebraMap _ _ (χ γ) * b χ' γ := fun γ o => by
        simpa [add_neg_eq_zero] using H (fun δ => χ' γ * χ δ - χ γ * χ' δ) _ _ γ ⟨l.1.comp₂ l'.1 fun u v => χ' γ * u - χ γ * v, fun _ _ => by simp only [l.2, l'.2]; ring⟩
          (Ql ![algebraMap _ _ (χ' γ), -algebraMap _ _ (χ γ)] ![χ, χ'] _ (Fin.forall_fin_two.2 ⟨l, l'⟩) fun δ => by simp [sub_eq_add_neg]) (by ring) o
      refine (em _).elim (fun o : c γ = 0 => mul_left_cancel₀ t2 ?_) (t γ)
      have t1 := t (γ * γ₀) (by rwa [cL.2, o, zero_add])
      have t3 := t (γ * γ₀⁻¹) (by rwa [cL.2, o, zero_add, (iv cL).2, neg_ne_zero])
      simp only [l.2, l'.2, (bL _ l).2, (bL _ l').2, (iv l).2, (iv l').2, (iv (bL _ l)).2, (iv (bL _ l')).2, map_add, map_neg] at t1 t3
      linear_combination t1 + t3 - 2 * t γ₀ c0
    have cp : ∀ {f}, L f → ∀ u : X.k →ₗ[ZMod p] ZMod p, L (u ∘ f) := fun l u => ⟨l.1.comp _, fun _ _ => by simp [l.2]⟩
    obtain ⟨u, hu⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 c0)
    have l := cp cL u
    obtain ⟨σ, hσ⟩ := (on l).2 hu
    generalize u ∘ c = χ at l hσ
    have e1 : ∀ γ, b χ γ = algebraMap _ _ (χ γ) * b χ σ := fun γ => by
      have t : ∀ n : ℕ, b χ (σ ^ n) = n * b χ σ := fun n => n.rec (by simp [(iv (bL _ l)).1]) fun n i => by rw [pow_succ, (bL _ l).2, i, Nat.cast_succ, add_one_mul]
      have z : b χ (γ * (σ ^ (χ γ).val)⁻¹) = 0 := by_contra fun o => o ((Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun u => by
        simpa [o, l.2, (iv l).2, (on l).1, hσ] using qd χ _ l (cp (bL _ l) u) (γ * (σ ^ (χ γ).val)⁻¹))
      rwa [(bL _ l).2, (iv (bL _ l)).2, t, add_neg_eq_zero, ← map_natCast (algebraMap (ZMod p) X.k), ZMod.natCast_zmod_val] at z
    have e2 : ∀ χ', L χ' → ∀ γ, b χ' γ = algebraMap _ _ (χ' γ) * b χ σ := fun χ' l' γ => by
      have t : ∀ γ, χ γ ≠ 0 → b χ' γ = algebraMap _ _ (χ' γ) * b χ σ := fun γ o => mul_left_cancel₀ ((map_ne_zero (algebraMap (ZMod p) X.k)).2 o) (by rw [← qd χ χ' l l', e1 γ]; ring)
      refine (em _).elim (fun o : χ γ = 0 => ?_) (t γ)
      have := t (γ * σ) (by simp [l.2, o, hσ])
      rw [(bL _ l').2, t σ (by simp [hσ]), l'.2, map_add] at this
      linear_combination this
    have := FiniteDimensional.span_of_finite (ZMod p) cL.1.range_finite
    let B := Module.finBasis (ZMod p) (Submodule.span (ZMod p) (Set.range c))
    choose u hu using fun i => (B.coord i).exists_extend
    have ec : ∀ γ, c γ = ∑ j, (B j).1 * algebraMap _ _ (u j (c γ)) := fun γ => (congrArg Subtype.val (B.sum_repr ⟨_, Submodule.subset_span ⟨γ, rfl⟩⟩).symm).trans ((Submodule.coe_sum ..).trans (sum_congr rfl fun i _ =>
      (Algebra.smul_def _ _).trans ((mul_comm _ _).trans (congrArg (_ * algebraMap _ X.k ·) (LinearMap.congr_fun (hu i) ⟨_, Submodule.subset_span ⟨γ, rfl⟩⟩).symm))))
    obtain ⟨q1, q2, q3⟩ := Ql _ _ c (fun j => cp cL (u j)) ec
    simp only [e2 _ (cp cL _), ← mul_assoc, ← sum_mul, Function.comp, ← ec] at q3
    generalize ∑ j, (B j).1 • ψ (u j ∘ c) = y at q1 q2 q3
    refine g3 (y + φ * (x - algebraMap _ _ (b χ σ))) (fun δ _ => by rw [smul_add, smul_mul', smul_sub, smul_algebraMap_constant_eq, x1 δ trivial, q3, hφ.2 δ trivial, map_mul, Algebra.smul_def]; ring) ((W.valuation.map_eq_of_sub_lt ?_).trans x3)
      fun W' w o => add_mem (q2 W' w o) (mul_mem ((hφ.1 W' w).2 fun δ _ => o δ) (sub_mem (x4 W' w o) (w.2 _ (isAlgebraic_algebraMap _))))
    rw [x3, show _ - _ = (y * s ^ 2 + (φ - s⁻¹) * (x * s ^ (1 + 1) - algebraMap _ _ (b χ σ) * s ^ 2) - algebraMap _ _ (b χ σ) * s) * s by field_simp; ring]
    exact valuation_mul_lt_one_of_mem₈ ps.2.2.1 (sub_mem (add_mem (mul_mem (by simpa [(iv cL).1] using q1 1) (pow_mem hL.s1 2)) (mul_mem ((hφ.1 W ps.1).1 ⟨1, trivial, (one_smul _ _).symm⟩) (sub_mem (le.1 x3.le) (mul_mem (hL.c _) (pow_mem hL.s1 2))))) (mul_mem (hL.c _) hL.s1))
  obtain ⟨σ, hσ⟩ : ∃ σ, χ σ = 1 := by_contra fun o => k2 (ai (by
    have z : ∀ δ, χ δ = 0 := fun δ => by_contra fun n => o ((on l).2 n)
    simpa [z, smul_eq_self_of_mem_all_places hp ok (fun W' w => (em (∃ δ : X.F, W' = δ • W)).elim (fun ⟨δ, e⟩ => by simpa [z, e] using q.1 δ) fun o => q.2.1 W' w (not_exists.1 o)) γ] using q.2.2 γ))
  let V : OpenSubgroup X.F := ⟨(MonoidHom.mk' (ofAdd ∘ χ) l.2).ker, l.1 {0}⟩
  obtain ⟨ν, dν⟩ := (P2 V).1
  have mV : ν γ ∈ X.M V := dν.1.le ⟨γ, k0, rfl⟩
  have gV : ∀ δ (j : ZMod p), δ * σ ^ j.val ∈ V ↔ j = -χ δ := fun δ j => show χ _ = 0 ↔ _ by rw [l.2, (on l).1, hσ, ZMod.natCast_zmod_val, mul_one, add_comm, add_eq_zero_iff_eq_neg]
  have i1 := cocycle_eq_sum_mul_of_smul_eq_add hp ok ps hL dν s1 s2 k0 (fun j : ZMod p => σ ^ j.val) (by simp [gV]) 1 (fun _ δ _ => by simpa using (hφ.1 _ (place_smul₂ ps.1 δ)).1 ⟨δ, trivial, rfl⟩) (fun W' w o => (hφ.1 W' w).2 fun δ _ => o δ) (hφ.2 γ trivial)
  have i2 := cocycle_eq_sum_mul_of_smul_eq_add hp ok ps hL dν x1 (le.1 x3.le) k0 (fun j : ZMod p => σ ^ j.val) (by simp [gV]) (fun j => -algebraMap _ _ j) (fun j δ o => by simpa [(gV δ j).1 o] using q.1 δ) q.2.1 (b := b') (by simpa [k0] using q.2.2 γ)
  have ac : ∀ δ (j : ZMod p), δ • σ ^ j.val • ν γ = σ ^ (j + χ δ).val • ν γ := fun δ j => inv_smul_eq_iff.1 (by rw [smul_smul, smul_smul]; exact fixed_of_mem_levelField ok mV _ ((gV _ j).2 (by simp [l.2, (iv l).2, (on l).1, hσ])))
  have rs : ∀ (w : ZMod p → X.k) W, IsRegularFormAt X W (∑ j, w j • σ ^ j.val • ν γ) := fun w W s o => by rw [sum_div]; exact sum_mem fun j _ => smul_div_assoc (w j) _ (X.d s) ▸ smul_mem_place₃ o.1 _ (regular_smul_of_forall_regular ok mV.2 _ W s o)
  refine ⟨_, σ, _, mV, l.1.comp ofAdd, congrArg ofAdd hσ, fun η e => ?_⟩
  have η1 : X.IsFixedBySubgroup₆ ⊤ η := fun δ _ => by rw [e, smul_sum]; exact Fintype.sum_equiv (Equiv.addRight (χ δ)) _ _ (ac δ)
  have η2 : ∀ W, IsRegularFormAt X W η := by simpa [e] using rs 1
  have u : W.valuation (η / X.d s) = 1 := x3_u1 ps.1 (dv (η2 W s ps)).1 (by simpa [e, sum_div, mul_sum, i1] using k1)
  have η0 : η ≠ 0 := fun e => by simp [e] at u
  refine ⟨u, by_contra fun n => (fn 2 u η1 fun m o => by_contra fun z => n ⟨m, o, x3_u1 ps.1 (c := 2 * r (s⁻¹ ^ (2 + 1) * (m / η))) ?_ (mul_ne_zero t2 z)⟩).elim fun y o => g3 y o.1 o.2.2.1 o.2.2.2, fun ω o h => ?_⟩
  · have t := hL.tay 3 (qW u (o.2 W s ps))
    simp only [sum_range_succ, sum_range_zero, show r (s⁻¹ ^ (1 + 1) * _) = 0 from z1 u η1 (fixed_of_mem_levelField ok o) η2 o.2] at t
    generalize r (s⁻¹ ^ (0 + 1) * _) = A at t
    generalize r _ = C at t
    obtain ⟨y, t, e⟩ : ∃ y ∈ W, m / η = algebraMap _ _ A + C • s ^ 2 + s ^ 3 * y := ⟨_, t, by rw [mul_div_cancel₀ _ (pow_ne_zero 3 s0), Algebra.smul_def A]; simp⟩
    rw [CharPTower.HasValueAtPlace₈, e, show _ - _ = (3 * y + s * (X.d y / X.d s)) * s by
      simp only [map_add, map_mul, map_ofNat, Derivation.map_algebraMap, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Algebra.smul_def C]; field_simp; push_cast; ring]
    exact valuation_mul_lt_one_of_mem₈ ps.2.2.1 (add_mem (mul_mem (by exact_mod_cast natCast_mem W 3) t) (mul_mem hL.s1 (hD y t)))
  obtain ⟨κ, κ0, h⟩ : ∃ κ : X.k, κ ≠ 0 ∧ σ • ω - ω = κ • η := h.elim (fun h => ⟨2, t2, by rw [h, two_smul, two_mul]⟩) fun h => ⟨-2, neg_ne_zero.2 t2, by rw [h, neg_smul, two_smul]; ring⟩
  obtain ⟨ω₀, e₀⟩ : ∃ ω₀, ω₀ = ∑ j : ZMod p, -algebraMap _ X.k j • σ ^ j.val • ν γ := ⟨_, rfl⟩
  have a0 : ∀ δ, δ • ω₀ = ω₀ + algebraMap _ X.k (χ δ) • η := fun δ => by
    rw [e₀, e, smul_sum, smul_sum, ← sum_add_distrib]; exact Fintype.sum_equiv (Equiv.addRight (χ δ)) _ _ fun j => by simp [smul_comm δ, ac, ← add_smul]
  have f : X.IsFixedBySubgroup₆ ⊤ (ω - κ • ω₀) := fun δ _ => ((MulAction.stabilizer X.F (ω - κ • ω₀)).mul_mem_cancel_right (pow_mem (show σ • _ = _ by rw [smul_sub, smul_comm, a0, hσ, map_one, one_smul, smul_add, ← h]; ring) (-χ δ).val)).1
    (show _ • _ = _ by rw [smul_sub, smul_comm, a0, show χ _ = 0 from (gV δ _).2 rfl, fixed_of_mem_levelField ok o _ ((gV δ _).2 rfl)]; simp)
  have w0 := (e₀ ▸ rs _ : ∀ W, IsRegularFormAt X W ω₀)
  have z := z1 u0 (fixed_of_mem_levelField ok m0) f m0.2 fun W s t => by rw [sub_div, smul_div_assoc]; exact sub_mem (o.2 W s t) (smul_mem_place₃ t.1 _ (w0 W s t))
  have z' := hL.r0 _ (mul_mem x2 (w0 W s ps))
  rw [sub_mul, map_sub, mul_assoc, mul_comm (_ / η₀), div_mul_div_cancel₀ d0, show r (x * _) = b' γ by simp [i2, e₀, sum_div, mul_sum, smul_div_assoc, neg_div], sub_eq_zero] at z'
  rw [sub_div, smul_div_assoc, mul_sub, mul_smul_comm, map_sub, map_smul, ← z', sub_eq_zero] at z
  have η0' : η₀ ≠ 0 := fun e => by simp [e] at u0
  have v1 := x3_u1 ps.1 (dv (qW u0 (o.2 W s ps))).2 (z.trans_ne (mul_ne_zero κ0 k2))
  have v2 := (dv (qW u (m0.2 W s ps))).2
  rw [z1 u η1 (fixed_of_mem_levelField ok m0) η2 m0.2, map_zero, sub_zero] at v2
  have v3 : W.valuation (η₀ / η * (X.d (ω / η₀) / X.d s)) = 1 := by rw [map_mul, v1, ← div_div_div_cancel_right₀ d0, map_div₀, u, u0]; simp
  rw [show ω / η = ω / η₀ * (η₀ / η) from (div_mul_div_cancel₀ η0').symm, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc, W.valuation.map_add_eq_of_lt_right (v3 ▸ valuation_mul_lt_one_of_mem₈ v2 (qW u0 (o.2 W s ps))), v3]
end ProPGrothendieck.CurveTowers.V
