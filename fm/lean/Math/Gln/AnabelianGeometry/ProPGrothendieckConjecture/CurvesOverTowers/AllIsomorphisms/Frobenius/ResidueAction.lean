import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AllIsomorphisms.Frobenius.FourthPowerOnPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Reduction.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.InertiaAction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.LocalForms.SmallSheets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.Unramified

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {v : SheetVertexData X} {N : ℕ} {χ : X.Au → ZMod N} {r : Qb p → PrimeFieldAlgClosure p} {g : X.Au} {m : ℕ}
theorem frobenius_rootOfUnity_eq_pow {σ : padicAbsGaloisGroup p} (fr : ∀ a : Qb p, ‖a‖ ≤ 1 → ‖σ a - a ^ p ^ m‖ < 1) {n : ℕ} (nd : ¬ p ∣ n) {a : Qb p} (u : a ^ n = 1) : σ a = a ^ p ^ m :=
  rootOfUnity_eq_of_norm_sub_lt_one₃ nd (by rw [← pow_mul, mul_comm, pow_mul, u, one_pow]) (by rw [← map_pow, u, map_one])
    fun _ => fr a ((pow_eq_one_iff_of_nonneg (n := n) (norm_nonneg a) fun z => nd (z ▸ dvd_zero p)).1 (by rw [← norm_pow, u, norm_one])).le
theorem frobenius_residue_eq_pow (rd : IsResidueReductionMap p r) {σ : padicAbsGaloisGroup p} (fr : ∀ a : Qb p, ‖a‖ ≤ 1 → ‖σ a - a ^ p ^ m‖ < 1) {a : Qb p} (n : ‖a‖ ≤ 1) : r (σ a) = r a ^ p ^ m :=
  ((s2_eq rd ((norm_padicAbsGaloisGroup_apply σ a).trans_le n) (pow_mem (show a ∈ unitBallSubring₃ p from n) _)).2 (fr a n)).trans (map_pow (unitBallReduction rd) ⟨a, n⟩ _)
structure ufG (A : CurveWithCusps X) (v : SheetVertexData X) (χ : X.Au → ZMod N) (g : X.Au) (m : ℕ) : Prop where
  nm : A.NormalisesGroupAndCusps g
  ch : cj (ZMod N) g χ = χ
  fr : ∀ a, ‖a‖ ≤ 1 → ‖X.res g a - a ^ p ^ m‖ < 1
  t : g v.t = v.t
  y : g v.y = v.y
  V : g • v.V = v.V
  ρ : X.res g v.ρ = v.ρ
variable {H : Subgroup X.Au}
theorem smul_mem_vertex_places_of_fixed (h : VertexSubgroupData A U v χ r H) (nm : A.NormalisesGroupAndCusps g) (ch : cj (ZMod N) g χ = χ) (t : g v.t = v.t) (V : g • v.V = v.V) (ρ : X.res g v.ρ = v.ρ) {W : X.ValuationRings} (w : W ∈ v.P) : g • W ∈ v.P := by
  have k := l2_sh h.sh g (J' := H) fun s => by
    rw [SetLike.mem_coe, SetLike.mem_coe, h.eH, h.eH, show χ (g⁻¹ * s * g) = χ s from congrFun ch s]; exact and_congr_left' (inv_mul_mul_mem_group_iff_of_normalizes nm s)
  have e := (smul_mem_sheet_places_iff h.sh g).2 w
  rw [t, V, ρ] at k e
  exact s0_sub h.hp h.vx.1 k h.sh e
theorem vertexSubgroupData_smul_mem_iff (h : VertexSubgroupData A U v χ r H) (G : ufG A v χ g m) {W : X.ValuationRings} : g • W ∈ v.P ↔ W ∈ v.P := by
  refine ⟨fun w => ?_, smul_mem_vertex_places_of_fixed h G.nm G.ch G.t G.V G.ρ⟩
  have := smul_mem_vertex_places_of_fixed (g := g⁻¹) h (normalizes_inv G.nm) (funext fun s => by
    have := congrFun G.ch (g * s * g⁻¹)
    rw [mu_ap] at this ⊢
    rw [inv_inv, ← this]; simp [mul_assoc]) (by nth_rw 1 [← G.t]; simp) (by nth_rw 1 [← G.V]; simp) (by nth_rw 1 [← G.ρ]; simp) w
  simpa using this
theorem primaryTorsionCharacter_conj_pow_four_class (h : VertexSubgroupData A U v χ r H) {j : ℕ} (G : ufG A v χ g (4 * j)) {q : ℕ} (hq : q.Prime) (qp : q ≠ p) {ξ : AddChar RatModInt₂ (Qb p)} {f : X.Au → RatModInt₂} (hf : IsPrimaryTorsionCharacter U q f) {c : DivisorClassGroup₂ p} (e : IsReducedClassOfCharacter U v r ξ f c) :
    IsReducedClassOfCharacter U v r ξ (p ^ (4 * j) • cj RatModInt₂ g f) (p ^ (2 * j) • c) := by
  obtain ⟨w, E, w0, e, d, rfl⟩ := e
  obtain ⟨m, W, l, x, rfl, a, c⟩ := d
  have nu s : g⁻¹ * s * g ∈ U.J ↔ s ∈ U.J := by rw [h.ke, h.ke, show χ (g⁻¹ * s * g) = χ s from congrFun G.ch s]; exact and_congr_left' (inv_mul_mul_mem_group_iff_of_normalizes G.nm s)
  have ni s (u : s ∈ U.J) : g * s * g⁻¹ ∈ U.J := (nu _).1 (by simpa [mul_assoc])
  choose y y1 y2 using fun t => frobenius_pow_four_point_class h.hp j (x t)
  have e1 t : X.ev (g • W t) v.t = X.res g (X.ev (W t) v.t) := by
    have := ev_smul_apply_eq_res_ev (a t).1.1.1 g (a t).1.1.2.1
    rwa [G.t] at this
  refine ⟨g w, ∑ i, Finsupp.single (y i) (l i), (_root_.map_ne_zero _).2 w0, fun s u => ?_, ⟨m, fun t => g • W t, l, y, rfl, fun t => ⟨(vertexSubgroupData_smul_mem_iff h G).2 (a t).1, ?_, ?_,
    fun t' s u z => (a t).2.2.2 t' _ ((nu s).2 u) (by simp [mul_smul, show s • g • W t = _ from z])⟩, fun Y y => ?_⟩, ?_⟩
  · obtain ⟨N, z⟩ := hf.2
    have := congrArg g (e _ ((nu s).2 u))
    rw [map_mul, ← c_res_eq_apply_c, frobenius_rootOfUnity_eq_pow G.fr (n := q ^ N) (fun d => qp ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 ((Fact.out : p.Prime).dvd_of_dvd_pow d)).symm) (by rw [← ξ.map_nsmul_eq_pow, show _ • f _ = 0 from congrFun z _, ξ.map_zero_eq_one])] at this
    simpa [cj, ξ.map_nsmul_eq_pow] using this
  · have e2 : X.ev v.V v.t = X.res g (X.ev v.V v.t) := by
      have := ev_smul_apply_eq_res_ev h.sh.2.1.1.1 g h.sh.2.1.1.2.1
      rwa [G.t, G.V] at this
    have e3 : X.ev (g • W t) v.y = X.res g (X.ev (W t) v.y) := by
      have := ev_smul_apply_eq_res_ev (a t).1.1.1 g (h.vx.2.2.2.1 _ (a t).1).2.1
      rwa [G.y] at this
    have eS : v.S (g • W t) = X.res g (v.S (W t)) := by rw [SheetVertexData.S, SheetVertexData.S, map_div₀, map_sub, ← e1, ← e2, G.ρ]
    rw [y1, (a t).2.1, eS, e3, frobenius_residue_eq_pow h.rd G.fr (h.yn (a t).1).1, frobenius_residue_eq_pow h.rd G.fr (h.yn (a t).1).2.1]
  · have := (valuation_smul_eq_one_iff (s := g)).2 (h.oe.1 (a t).2.2.1)
    rw [map_div₀ g, map_zpow₀, map_sub, G.t, ← c_res_eq_apply_c, ← e1] at this
    exact h.oe.2 this
  · obtain ⟨Y, rfl⟩ := MulAction.surjective g Y
    exact (c Y ((vertexSubgroupData_smul_mem_iff h G).1 y)).imp valuation_smul_eq_one_iff.2 fun ⟨t, s, u, z⟩ => ⟨t, _, ni s u, by simp [mul_smul, z]⟩
  · simp only [QuotientAddGroup.mk_sum, Finset.smul_sum]
    have sg (x : QuadraticArtinSchreierPoint p) (k : ℤ) : ((Finsupp.single x k : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p) = k • ((Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p) := by rw [← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finset.sum_congr rfl fun t _ => by rw [sg (x t), sg (y t), y2, smul_comm]
end ProPGrothendieck.CurvesOverTowers
