import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.UnipotentCommutators

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
attribute [local instance 2000] tR
theorem mem_of_forall_sum_pow_smul_mem {k V : Type} [Field k] [Infinite k] [AddCommGroup V] [Module k V] {W : Submodule k V} {D : ℕ} {w : ℕ → V} (h : ∀ s : k, ∑ j ∈ Finset.range D, s ^ j • w j ∈ W) {j} (l : j < D) : w j ∈ W :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun φ m => by
    have := congrArg (·.coeff j) (Polynomial.funext (p := ∑ j ∈ Finset.range D, .monomial j (φ (w j))) (q := 0) fun s => by simpa [Polynomial.eval_finsetSum, mul_comm] using (Submodule.mem_dualAnnihilator φ).1 m _ (h s))
    simpa [Polynomial.coeff_monomial, l] using this
theorem ev_cl {k I S : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] (φ : S → I →₀ k) (a : ℕ → I → k) (τ : S → k) (h : ∀ s, Tendsto (fun n => Finsupp.linearCombination k (a n) (φ s)) atTop (𝓝 (τ s))) :
    ∃ b : I → k, ∀ s, Finsupp.linearCombination k b (φ s) = τ s := by
  obtain ⟨b, e⟩ := (Finsupp.linearCombination k φ).range_dualMap_eq_dualAnnihilator_ker.ge ((Submodule.mem_dualAnnihilator (Finsupp.linearCombination k τ)).2 fun c o => tendsto_nhds_unique
    (tendsto_finsetSum c.support fun s _ => (h s).const_smul (c s)) (tendsto_const_nhds.congr fun n => by simpa [Finsupp.linearCombination_apply k (v := φ), Finsupp.sum] using (congrArg (Finsupp.linearCombination k (a n)) o).symm))
  exact ⟨fun i => b (.single i 1), fun s => by rw [show Finsupp.linearCombination k _ = b from Finsupp.lhom_ext' fun i => LinearMap.ext_ring (by simp)]; simpa using LinearMap.congr_fun e (.single s 1)⟩
def mb {k : Type} [Field k] (N : ℕ) (c : ℕ → ℕ → ℕ → k) : PolynomialPowerSeries k⟦X⟧ := mk fun j => ∑ n ∈ Finset.range (j * N + 1), .monomial n (mk fun i => c i n j)
theorem cf_mb_eq_ite {k : Type} [Field k] (N : ℕ) (c : ℕ → ℕ → ℕ → k) (i n j) : cf i n j (mb N c) = if n ≤ j * N then c i n j else 0 := by simp [cf, mb, Polynomial.coeff_monomial, apply_ite (coeff i)]
theorem exists_solution_of_tendsto_coeff {k I S : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] [Fintype I] {N : ℕ} (A : ℕ → I → PolynomialPowerSeries k⟦X⟧) (b : ∀ m e i n j, j * N < n → cf i n j (A m e) = 0) (w : S → I → PolynomialPowerSeries k⟦X⟧) (i n j : S → ℕ) (τ : S → k)
    (h : ∀ s, Tendsto (fun m => cf (i s) (n s) (j s) (∑ e, A m e * w s e)) atTop (𝓝 (τ s))) : ∃ B : I → PolynomialPowerSeries k⟦X⟧, (∀ e i n j, j * N < n → cf i n j (B e) = 0) ∧ ∀ s, τ s = cf (i s) (n s) (j s) (∑ e, B e * w s e) := by
  obtain ⟨φ, fp⟩ : ∃ φ : S → I × ℕ × ℕ × ℕ →₀ k, ∀ (A : I → PolynomialPowerSeries k⟦X⟧) s, cf (i s) (n s) (j s) (∑ e, A e * w s e) = Finsupp.linearCombination k (fun i => cf i.2.1 i.2.2.1 i.2.2.2 (A i.1)) (φ s) :=
    ⟨fun s => ∑ e, ∑ c ∈ Finset.HasAntidiagonal.antidiagonal (j s), ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (n s), ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (i s), .single (e, a.1, b.1, c.1) (cf a.2 b.2 c.2 (w s e)), fun A s => by
      simp only [map_sum, Finsupp.linearCombination_single, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_mul, smul_eq_mul, mul_comm (cf _ _ _ (w s _))]⟩
  simp only [fp] at h ⊢
  obtain ⟨c, hc⟩ := ev_cl (Sum.elim φ fun i : {i : I × ℕ × ℕ × ℕ // i.2.2.2 * N < i.2.2.1} => .single i 1) _ (Sum.elim τ 0) (Sum.forall.2 ⟨h, fun i => by simp [b _ _ _ _ _ i.2]⟩)
  exact ⟨fun e => mb N fun a n j => c (e, a, n, j), fun e i n j o => (cf_mb_eq_ite ..).trans (if_neg o.not_ge), fun s => (hc (.inl s)).symm.trans (congrArg (Finsupp.linearCombination k · _)
    (funext fun i => .symm ((cf_mb_eq_ite ..).trans (ite_eq_left_iff.2 fun o => by simpa using (hc (.inr ⟨i, not_le.1 o⟩)).symm))))⟩
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]} (t : U →* ℂ_[p])
omit [TopologicalSpace Q] in
theorem cf_Ex_eq (y i n j) : cf i n j (PlaneCharacter x a t y) = t y / j.factorial * (x y ^ i / i.factorial * (a y ^ j).coeff n) := by
  rw [cf, PlaneCharacter, coeff_mk, Polynomial.coeff_smul, Polynomial.coeff_C_mul, Polynomial.coeff_map, map_smul, coeff_mul_C, coeff_rescale]
  simp [div_eq_mul_inv]
variable (hx : IsZeroExtendedHom U x) (ha : ∀ n, IsZeroExtendedHom U fun y => (a y).coeff n)
include hx ha
theorem Ex_mul (y z : U) : PlaneCharacter x a t (y * z) = PlaneCharacter x a t y * PlaneCharacter x a t z := PowerSeries.ext fun j => by
  simp only [PlaneCharacter, coeff_mul, coeff_mk, Subgroup.coe_mul, hx.2.2 _ y.2 _ z.2, show a (y * z) = a y + a z from Polynomial.ext fun n => ((ha n).2.2 _ y.2 _ z.2).trans (Polynomial.coeff_add ..).symm, (Commute.all (a y) (a z)).add_pow',
    Polynomial.map_sum, Finset.mul_sum, Finset.smul_sum, ← exp_mul_exp_eq_exp_add, map_mul]
  refine Finset.sum_congr rfl fun c m => ?_
  rw [smul_mul_smul_comm, nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_natCast, mul_left_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 m, Nat.cast_add_choose, mul_mul_mul_comm]
  congr 1
  have : ((c.1 + c.2).factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
theorem Ex_one : PlaneCharacter x a t 1 = 1 := PowerSeries.ext fun j => by
  have : x 1 = 0 := by simpa using hx.2.2 1 U.one_mem 1 U.one_mem
  have : a 1 = 0 := Polynomial.ext fun n => by simpa using (ha n).2.2 1 U.one_mem 1 U.one_mem
  cases j <;> simp [PlaneCharacter, coeff_one, *]
variable {t} (ht : t ∈ FiniteOrderCharacters₂ p U) {N : ℕ} (hN : ∀ y, (a y).natDegree ≤ N)
include ht hN
theorem ev_ex [IsTopologicalGroup Q] {I : Type} [Fintype I] {z : I → U} {χ : U →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis z χ) : ∃ ev : MvPowerSeries I ℤ_[p] →+* PolynomialPowerSeries ℂ_[p]⟦X⟧, (∀ y, ev (χ y) = PlaneCharacter x a t y) ∧ Continuous ev ∧ ∀ f i n j, j * N < n → cf i n j (ev f) = 0 := by
  let W : Submodule ℂ_[p] (U → ℂ_[p]) := ⟨⟨⟨{f | ∃ Λ : MvPowerSeries I ℤ_[p] →+ ℂ_[p], Continuous Λ ∧ ∀ y, Λ (χ y) = f y}, fun ⟨A, a, b⟩ ⟨B, c, d⟩ => ⟨A + B, a.add c, fun y => congrArg₂ (· + ·) (b y) (d y)⟩⟩, 0, continuous_const, fun _ => rfl⟩,
    fun s _ ⟨A, a, b⟩ => ⟨s • A, a.const_smul s, fun y => congrArg (s • ·) (b y)⟩⟩
  have dg : ∀ y j, (a y ^ j).natDegree < j * N + 1 := fun y j => Nat.lt_succ_of_le (Polynomial.natDegree_pow_le_of_le j (hN y))
  choose! Λ c e using fun i n j (l : n ≤ j * N) => show (fun y => cf i n j (PlaneCharacter x a t y)) ∈ W from mem_of_forall_sum_pow_smul_mem (w := fun n y => cf i n j (PlaneCharacter x a t y)) (fun s => by
    have := mem_of_forall_sum_pow_smul_mem (W := W) (w := fun m y => t y / m.factorial * (x y ^ (i + j - m) / (i + j - m).factorial * (a y).eval s ^ m)) (fun r => by
      obtain ⟨ev, c, e⟩ := le_ev u (x := fun y => r * (a y).eval s + x y) (by
        simp only [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hN _))]
        exact ((continuous_finsetSum _ fun n _ => ((ha n).1.comp continuous_subtype_val).mul_const _).const_mul r).add (hx.1.comp continuous_subtype_val)) (fun y z => by
        rw [Subgroup.coe_mul, hx.2.2 _ y.2 _ z.2, show a (y * z) = a y + a z from Polynomial.ext fun n => ((ha n).2.2 _ y.2 _ z.2).trans (Polynomial.coeff_add ..).symm, Polynomial.eval_add]; ring) ht
      refine ⟨(coeff (i + j)).toAddMonoidHom.comp ev, (le_cc _).comp c, fun y => (congrArg (coeff (i + j)) (e y)).trans ?_⟩
      have : ((i + j).factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [coeff_smul_rescale_exp, add_pow, Finset.mul_sum, Finset.sum_div, Finset.sum_apply]
      exact Finset.sum_congr rfl fun m o => by rw [Nat.cast_choose _ (Finset.mem_range_succ_iff.1 o), Pi.smul_apply, smul_eq_mul, mul_pow]; field_simp) (Nat.lt_succ_of_le le_add_self)
    exact Set.mem_of_eq_of_mem (funext fun y => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cf_Ex_eq, ← Polynomial.eval_pow, Polynomial.eval_eq_sum_range' (dg y j), Finset.mul_sum, Nat.add_sub_cancel]; exact Finset.sum_congr rfl fun _ _ => by ring) this) (Nat.lt_succ_of_le l)
  let A : MvPowerSeries I ℤ_[p] →+ PolynomialPowerSeries ℂ_[p]⟦X⟧ := .mk' (fun f => mb N fun i n j => Λ i n j f) fun f g => polynomialPowerSeries_coeff_ext fun i n j => by simp only [polynomialPowerSeries_coeff_add, cf_mb_eq_ite, map_add]; split_ifs <;> simp
  have a1 : ∀ y, A (χ y) = PlaneCharacter x a t y := fun y => polynomialPowerSeries_coeff_ext fun i n j => (cf_mb_eq_ite ..).trans (by
    split_ifs with o
    exacts [e i n j o y, by rw [cf_Ex_eq, Polynomial.coeff_eq_zero_of_natDegree_lt ((dg y j).trans_le (not_le.1 o)), mul_zero, mul_zero]])
  have a2 : Continuous A := continuous_iff_continuous_cf.2 fun i n j => (show Continuous fun f => if n ≤ j * N then Λ i n j f else 0 by
    split_ifs with o
    exacts [c i n j o, continuous_const]).congr fun f => (cf_mb_eq_ite N (fun i n j => Λ i n j f) i n j).symm
  have ex : ∀ B B' : MvPowerSeries I ℤ_[p] →+ PolynomialPowerSeries ℂ_[p]⟦X⟧, Continuous B → Continuous B' → (∀ y, B (χ y) = B' (χ y)) → ∀ f, B f = B' f := fun B B' c c' o =>
    congrFun ((denseRange_linearCombination_character u).equalizer c c' (funext fun b => by simp only [Function.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, o]))
  exact ⟨⟨⟨⟨A, (congrArg A χ.map_one.symm).trans ((a1 1).trans (Ex_one t hx ha))⟩, fun f g => ex (A.comp (.mulRight g)) ((AddMonoidHom.mulRight (A g)).comp A) (a2.comp (continuous_mul_const g)) (a2.mul_const _) (fun y =>
    ex (A.comp (.mulLeft _)) ((AddMonoidHom.mulLeft _).comp A) (a2.comp (continuous_const_mul _)) (a2.const_mul _) (fun z => (congrArg A (map_mul χ y z).symm).trans ((a1 _).trans ((Ex_mul t hx ha y z).trans (congrArg₂ _ (a1 y) (a1 z)).symm))) g) f⟩,
    A.map_zero, A.map_add⟩, a1, a2, fun f i n j o => (cf_mb_eq_ite ..).trans (if_neg o.not_ge)⟩
omit hx ha hN in
theorem coeff_planeCocycle_polynomial [IsTopologicalGroup Q] (o : IsOpen (U : Set Q)) (cr : ∀ O : Subgroup Q, IsOpen (O : Set Q) → ∃ N ≤ O, IsOpenCharacteristicSubgroup N) {c} (m : c ∈ PlaneCocycles (PlaneCharacter x a t)) (i n j) : IsPolynomialAlongLayer (xt i n j c) := by
  obtain ⟨N, w, k⟩ := le_ker o cr ht
  have ⟨c1, c2⟩ := mem_planeCocycles_iff.1 m
  refine ⟨continuous_extension_by_zero o (continuous_iff_continuous_cf.1 c1 i n j), N, i + j + 2, w, fun l e m => ?_⟩
  obtain ⟨f, g, s, r, q⟩ : ∃ f g : PolynomialPowerSeries ℂ_[p]⟦X⟧, HasOrderAtLeast (l.length - 1) f ∧ HasOrderAtLeast l.length g ∧ IteratedDifference₂ l (xt i n j c) = xt i n j fun y => f + g * c y := by
    clear e
    induction l with
    | nil => exact ⟨0, 1, nofun, nofun, by simp [IteratedDifference₂]⟩
    | cons u l ih =>
      obtain ⟨f, g, -, s, e⟩ := ih fun y a => m y (by simp [a])
      obtain ⟨u1, u2⟩ := k u (m u (by simp))
      refine ⟨g * c ⟨u, u1⟩, g * (PlaneCharacter x a t ⟨u, u1⟩ - 1), (oI _ _).mul_mem_right _ s, s.mul fun i n j l => by
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        rw [polynomialPowerSeries_coeff_sub, cf_Ex_eq, u2]; simp [cf, Polynomial.coeff_one, apply_ite constantCoeff], funext fun y => ?_⟩
      simp only [IteratedDifference₂, e]
      by_cases v : y ∈ U
      · lift y to U using v
        rw [extendByZero_apply_coe₂, extendByZero_apply_coe₂, show u * y = ↑(⟨u, u1⟩ * y : U) from rfl, extendByZero_apply_coe₂, ← polynomialPowerSeries_coeff_sub, c2]
        congr 1; ring
      · rw [extendByZero_apply_of_not_mem₂ _ _ _ v, extendByZero_apply_of_not_mem₂ _ _ _ v, extendByZero_apply_of_not_mem₂ _ _ _ (mt (mul_mem_cancel_left u1).1 v), sub_zero]
  rw [q]
  exact lex_ext _ (fun y => (polynomialPowerSeries_coeff_add.trans ((congrArg₂ (· + ·) (s i n j (by omega)) ((oI _ _).mul_mem_right (c y) r i n j (by omega))).trans (add_zero _))).symm) fun _ _ => rfl
end
theorem ev_main (hl : LogarithmsOnPolynomialFunctions) : VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ (U : Subgroup Q) (x : Q → ℂ_[p]) (a : Q → Polynomial ℂ_[p]) N, IsZeroExtendedHom U x → (∀ n, IsZeroExtendedHom U fun y => (a y).coeff n) → (∀ y, (a y).natDegree ≤ N) → ∀ h (z : _ → U) (χ : _ →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter z χ → ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ E, E = PlaneCharacter x a t → (∃ ev : SurfacePowerSeriesRing p h →+* _, (∀ y, ev (χ y) = E y) ∧ (∀ i n j, Continuous (cf i n j ∘ ev)) ∧ ∀ c ∈ ContinuousTwistedCocycles χ, ev ∘ c ∈ PlaneCocycles E) ∧
  (∀ w, SurfaceGroupOuterActions.mu (E ∘ z - 1) w = 0 ↔ ∃ c ∈ PlaneCocycles E, c ∘ z = w) ∧ (∀ c ∈ PlaneCocycles E, (c ∘ z = 0 → c = 0) ∧ ∀ i n j, IsPolynomialAlongLayer (Function.extend Subtype.val (cf i n j ∘ c) 0)) ∧ ∀ k ∈ G, ∀ y : U, ∃ A : _ → PolynomialPowerSeries ℂ_[p]⟦X⟧, (∀ e i n, cf i (n + 1) 0 (A e) = 0) ∧
    (∀ c ∈ ContinuousTwistedCocycles t, lg k (Function.extend (↑) c 0) y = ∑ e, cf 0 0 0 (A e) * c (z e)) ∧ ∀ c ∈ PlaneCocycles E, ∀ i n j, lg k (Function.extend (↑) (cf i n j ∘ c) 0) y = cf i n j (∑ e, A e * c (z e)) := by
  rintro p _ Q _ _ _ _ _ _ g a' b' G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U x a N hx ha hN h z χ u t ht _ rfl
  have H := ad_k hl p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7
  obtain ⟨ev, e1, e2, e3⟩ := ev_ex hx ha ht hN (ub_of_uv h2 u)
  have ze : PlaneCocycles (PlaneCharacter x a t) = ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := congrArg (Submodule.span _) (Set.ext fun c => and_congr continuous_iff_continuous_cf.symm (forall_congr' fun y => e1 y ▸ .rfl))
  have pq := fun c => coeff_planeCocycle_polynomial (x := x) (a := a) (c := c) ht u.1 fun O o => (H.2 O o).1
  refine ⟨⟨ev, e1, continuous_iff_continuous_cf.1 e2, fun c m => ze ▸ le_map m e2⟩, fun w => ?_, fun c m => ⟨fun o => congrArg Subtype.val ((injective_iff_map_eq_zero _).1 (le_inj (ub_of_uv h2 u) _) ⟨c, ze.le m⟩ o), pq c m⟩, fun k m y => ?_⟩
  · rw [show SurfaceGroupOuterActions.mu (PlaneCharacter x a t ∘ z - 1) w = (ev ∘ leD p h) ⬝ᵥ w by simp [SurfaceGroupOuterActions.mu, leD, dotProduct, ← e1, u.2.2.2, sub_eq_neg_add, Finset.sum_add_distrib], fox_dotProduct_eq_zero_iff_exists_cocycle h1 h2 u e2, ze]
    exact ⟨fun ⟨c, o⟩ => ⟨c.1, c.2, o⟩, fun ⟨c, m, o⟩ => ⟨⟨c, m⟩, o⟩⟩
  choose F hF using fun y : U => show ∃ α, IsSurfaceFoxVector z χ y α from ((t_conj_range_of_uv foxVectorStatement_holds h1 h2 u).1 ⟨y, trivial⟩).imp fun α o R _ _ _ _ ev c d m => o.1 R ev c (fun y => d y.1) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp continuous_subtype_val, fun a b => (continuous_and_cocycle_of_mem_Zc₂ m).2 a.1 b.1⟩)
  let ε : PolynomialPowerSeries ℂ_[p]⟦X⟧ →+* ℂ_[p] := ⟨⟨⟨cf 0 0 0, by simp [cf]⟩, fun _ _ => by simp [polynomialPowerSeries_coeff_mul]⟩, polynomialPowerSeries_coeff_zero, fun _ _ => polynomialPowerSeries_coeff_add⟩
  have f0 : ∀ c ∈ ContinuousTwistedCocycles t, ∀ y, c y = ∑ e, cf 0 0 0 (ev (F y e)) * c (z e) := fun c m y => hF y _ (ε.comp ev) ((continuous_cf₂ 0 0 0).comp e2) c (by
    rwa [show (ε.comp ev).toMonoidHom.comp χ = t from MonoidHom.ext fun y => (congrArg (cf 0 0 0) (e1 y)).trans (by simp [cf_Ex_eq])])
  choose Y hY using fun n : ℕ => show ∃ y' : U, (k ^ p ^ n) y * y.1⁻¹ ∈ U → (k ^ p ^ n) y = y' from (em _).elim (fun o => ⟨⟨_, (mul_mem_cancel_right (inv_mem y.2)).1 o⟩, fun _ => rfl⟩) fun o => ⟨y, (o · |>.elim)⟩
  obtain ⟨B, b1, b2⟩ := exists_solution_of_tendsto_coeff (S := PlaneCocycles (PlaneCharacter x a t) × ℕ × ℕ × ℕ ⊕ ContinuousTwistedCocycles t) (N := N) (fun n e => ((p : ℂ_[p]) ^ n)⁻¹ • (ev (F (Y n) e) - ev (F y e))) (fun m e i n j o => by simp [e3 _ _ _ _ o]) (Sum.elim (fun s e => s.1.1 (z e)) fun c e => c.1 (z e) • 1)
    (Sum.elim (·.2.1) 0) (Sum.elim (·.2.2.1) 0) (Sum.elim (·.2.2.2) 0) (Sum.elim (fun s => lg k (xt s.2.1 s.2.2.1 s.2.2.2 s.1.1) y) fun c => lg k (Function.extend (↑) c.1 0) y) (Sum.forall.2 ⟨fun s => by
      simp only [Sum.elim_inl, smul_mul_assoc, sub_mul, ← Finset.smul_sum, Finset.sum_sub_distrib, ← hF _ _ ev e2 _ (ze.le s.1.2), polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_sub]
      exact (ad_tend H m (pq _ s.1.2 _ _ _) y).congr' ((ad_ev H m u.1 y).mono fun n o => by simp only [hY n o, extendByZero_apply_coe₂]), fun c => by
      simp only [Sum.elim_inr, Pi.zero_apply, polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_sub, polynomialPowerSeries_coeff_sum, mul_smul_comm (c.1 _), mul_one, mul_comm (c.1 _)]
      exact (ad_tend H m (indexOperator_aux_le_of_finiteOrder H u.1 ht (ad_ex u.1 c.2)) y).congr' ((ad_ev H m u.1 y).mono fun n o => by simp only [hY n o, ad_e1, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← f0 _ c.2])⟩)
  exact ⟨B, fun e i n => b1 e i _ 0 (by simp), fun c m => (b2 (.inr ⟨c, m⟩)).trans (by simp [mul_comm]), fun c m i n j => b2 (.inl (⟨c, m⟩, i, n, j))⟩
theorem ev_of (hl : LogarithmsOnPolynomialFunctions) : CocyclesFromFoxValues := fun p _ Q _ _ _ _ _ _ g a' b' G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 _ _ U _ _ _ _ x a _ n =>
  n.2.2.2.2.1.elim fun N o => ev_main hl p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7 U x a N n.1 (fun m => (n.2.2.2.2.2 m _ rfl).1) o
end ProPGrothendieck.SO.P
