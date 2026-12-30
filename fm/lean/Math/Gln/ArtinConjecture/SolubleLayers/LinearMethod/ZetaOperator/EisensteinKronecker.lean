import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KroneckerSeries.HondaDisc
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.TraceDuality
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.DworkCongruence
noncomputable section
open Filter Topology PowerSeries NumberField IsDedekindDomain
open scoped Real ComplexConjugate
namespace ArtinSoluble.L.Op.EllipticFunctions
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {s : Bool} {Ω : ℂ_[p]}

theorem IsParam.exists_series (h : IsParam Q s Ω) {φ : k → ℤ} (hφ : IsDiv p φ) : ∃ U, IsDefinedOverWitt U ∧ SeriesBoundedBy U 1 ∧ constantCoeff U = 1 ∧
    ∀ j, ∃ g : ℕ → ℂ_[p]⟦X⟧, (∀ i, Bdd (g i)) ∧ ∀ a r, Q.val1 s Ω φ (ball 0 a) r j =
      jet 𝔈 s (Lam 𝔈 s ^ j * (der 𝔈 s U * U⁻¹) + ∑ i ∈ .range j, Lam 𝔈 s ^ i * g i) r a :=
  let ⟨U, a, b, c, _, d⟩ := Kron.exists_series h hφ; ⟨U, a, b, c, d⟩

theorem IsParam.exists_eis_one (h : IsParam Q s Ω) {φ : k → ℤ} (hφ : IsDiv p φ) : ∃ (μ : Pole p Unit → ℂ_[p]) (S : Type)
    (_ : Finite S) (d : ℕ → S) (U : S → ℂ_[p]⟦X⟧), (∀ i, IsDefinedOverWitt (U i)) ∧ (∀ i, SeriesBoundedBy (U i) 1) ∧ (∀ i, constantCoeff (U i) = 1) ∧
    (∀ Ψ, IsLocallyConstant Ψ → HasCompactSupport Ψ → ∀ r j, M.pair μ (univariateClassicalVector 𝔈 s (Q.ι ∘ Ψ) r j) = Q.val1 s Ω φ Ψ r j) ∧
    ∀ a, Tendsto (fun n : ℕ => coeff ⌊(a.e () : ℚ) * p ^ (2 * n) / p ^ rot s⌋₊ (X * CompatibilityTheory.PowerSeries.derivative ℂ_[p] (U (d n)) * (U (d n))⁻¹)) atTop (𝓝 (μ a)) := by
  let S := Set.range fun (n : ℕ) l => φ (p ^ n * l)
  have : Finite S := Kron.finite_dilates hφ.tame
  let d (n : ℕ) : S := ⟨_, n, rfl⟩
  choose U u1 u2 u3 u4 g hg val using fun ψ : S => Kron.exists_series h (φ := ψ.1) (by
    obtain ⟨_, n, rfl⟩ := ψ
    have := IsThetaAdmissible.comp hφ (.smulOfNeZero k k (p ^ n) (NeZero.ne _))
    rwa [Set.image_empty] at this)
  choose e he using Kron.exists_linear Q s Ω hφ
  have bd : ∀ {g : ℂ_[p]⟦X⟧}, Bdd g → ∀ᶠ B in atTop, SeriesBoundedBy g B := fun ⟨B, h⟩ => (eventually_ge_atTop B).mono fun _ le n => (h n).trans le
  obtain ⟨B, hB⟩ := (eventually_all.2 fun ψ => bd (u4 ψ)).exists
  obtain ⟨μ, m1, m2⟩ := exists_glue 𝔈 s e _ (fun n => hB (d n)) fun j => by
    obtain ⟨B, hB⟩ := (eventually_all.2 fun ψ => (Set.finite_Iic j).eventually_all.2 fun i _ => bd (hg ψ j i)).exists
    refine ⟨B, fun n => ⟨fun i => g (d n) j (min i j), fun i => hB _ _ (min_le_right i j), fun a r => ?_⟩⟩
    have eb : ∀ b : Q2 p, (ball n b : Q2 p → ℂ_[p]) = Q.ι ∘ ball n b := fun b => funext fun _ => by
      simp only [ball, Function.comp_apply, apply_ite Q.ι, Q.ι.map_one, Q.ι.map_zero]
    have es : ∑ i ∈ .range j, Lam 𝔈 s ^ i * g (d n) j (min i j) = ∑ i ∈ .range j, Lam 𝔈 s ^ i * g (d n) j i :=
      Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range_le hi)]
    have cc := Kron.ball_cc (p := p) n ((p : Q2 p) ^ n * a)
    rw [eb, he r j _ cc.1 cc.2, Kron.val1_scale n a r j, es, ← val (d n) j a r]
  refine ⟨μ, S, this, d, U, u1, u2, u3, fun Ψ a b r j => (m1 _ ⟨a.comp _, b.comp_left Q.ι.map_zero⟩ r j).trans (he r j Ψ a b),
    fun a => (m2 a).congr fun n => ?_⟩
  rw [← Kron.d_eq 𝔈 s (U _), ← coeff_C_mul, smul_eq_C_mul]; congr 1; ring

theorem IsParam.exists_eis (h : IsParam Q s Ω) :
    ∃ μ, Q.IsEis s Ω μ ∧ ∀ ς, IsFrob ς → ∀ φ a, μ φ (scalePole 1 a) = ς (μ φ a) := by
  suffices ∀ φ : k → ℤ, ∃ μ : Pole p Unit → ℂ_[p], (∀ a, μ a ∈ Witt p ∧ ∀ ς, IsFrob ς → μ (scalePole 1 a) = ς (μ a)) ∧ (IsDiv p φ →
      ∀ Ψ, IsLocallyConstant Ψ → HasCompactSupport Ψ → ∀ r j, M.pair μ (univariateClassicalVector 𝔈 s (Q.ι ∘ Ψ) r j) = Q.val1 s Ω φ Ψ r j) by
    choose μ a b using this
    exact ⟨μ, ⟨h.ne, fun φ x => (a φ x).1, b⟩, fun ς f φ x => (a φ x).2 ς f⟩
  intro φ
  by_cases hφ : IsDiv p φ
  swap
  · exact ⟨0, by simp, fun h => (hφ h).elim⟩
  obtain ⟨μ, S, _, d, U, u1, u2, u3, val, lim⟩ := h.exists_eis_one hφ
  refine ⟨μ, fun a => ?_, fun _ => val⟩
  have ev : ∀ N : ℕ, ∀ᶠ n : ℕ in atTop, p ^ N ∣ ⌊(a.e () : ℚ) * p ^ (2 * n) / p ^ rot s⌋₊ ∧
      ⌊((scalePole 1 a).e () : ℚ) * p ^ (2 * n) / p ^ rot s⌋₊ = p * ⌊(a.e () : ℚ) * p ^ (2 * n) / p ^ rot s⌋₊ := fun N => by
    obtain ⟨l, m, e⟩ := (a.e ()).2
    filter_upwards [eventually_ge_atTop (l + N + rot s)] with n hn
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show l + N + rot s ≤ 2 * n by omega)
    have : (a.e () : ℚ) * p ^ (2 * n) / p ^ rot s = (p ^ N * (m * p ^ t) : ℕ) := by
      rw [div_eq_iff (NeZero.ne _), ht]; push_cast; rw [← e]; ring
    rw [show ((scalePole 1 a).e () : ℚ) = (p : ℚ) ^ (1 : ℤ) * a.e () from rfl, zpow_one, mul_assoc, mul_div_assoc (p : ℚ), this, ← Nat.cast_mul,
      Nat.floor_natCast, Nat.floor_natCast]
    exact ⟨dvd_mul_right .., rfl⟩
  refine ⟨(Metric.mem_of_closed' (Subring.isClosed_topologicalClosure _)).2 fun ε e0 => ?_, fun ς f => eq_of_forall_dist_le fun ε e0 => ?_⟩
  · choose N hN using fun i => dwork (u1 i) (u2 i) (u3 i) (half_pos e0)
    obtain ⟨n, x, y⟩ := ((eventually_all.2 fun i => ev (N i)).and (Metric.tendsto_nhds.1 (lim a) _ (half_pos e0))).exists
    obtain ⟨w, hw, le⟩ := (hN _ _ (x (d n)).1).1
    exact ⟨w, hw, (dist_triangle_left ..).trans_lt ((add_lt_add_of_lt_of_le y ((dist_eq_norm ..).trans_le le)).trans_eq (add_halves ε))⟩
  · choose N hN using fun i => dwork (u1 i) (u2 i) (u3 i) e0
    exact le_of_tendsto ((lim _).dist (((AddMonoidHomClass.isometry_of_norm ς f.norm).continuous.tendsto _).comp (lim a)))
      ((eventually_all.2 fun i => ev (N i)).mono fun n x => by rw [(x (d n)).2, dist_eq_norm]; exact (hN _ _ (x (d n)).1).2 ς f)

end ArtinSoluble.L.Op.EllipticFunctions
