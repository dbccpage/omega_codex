import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec.FarTwistSite
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
  {G C : Type} [CommGroup G] [TopologicalSpace G] {E : Edge p G} [NormedField C]

theorem fin_e (z : Roots p C) (x : ℚ_[p]) : IsOfFinOrder (z.e (.ofAdd x) : C) :=
  (z.exists_pow_eq_one x).elim fun k h => isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.out.pos k, h⟩

variable (𝔈) in
theorem fin_ex (x : ℚ_[p]) : IsOfFinOrder (ex 𝔈 x) :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).toMonoidHom.isOfFinOrder (fin_e ⟨𝔈.e, 𝔈.ker⟩ x)

theorem ex_eq_one {x : ℚ_[p]} : ex 𝔈 x = 1 ↔ ‖x‖ ≤ 1 :=
  (map_eq_one_iff _ (algebraMap (PadicAlgCl p) ℂ_[p]).injective).trans (Units.val_eq_one.trans (𝔈.ker x))

theorem norm_embIn (σ : Emb p K) (a : K) : ‖embIn ℂ_[p] σ a‖ = ‖a‖ := norm_emb (cEmb σ) a

theorem isOfFinOrder_smoothPart {χ : Kˣ →ₜ* ℂ_[p]ˣ} (h : IsAlg χ) {u : Kˣ} (hu : ‖(u : K)‖ = 1) : IsOfFinOrder (sm χ u : ℂ_[p]) := by
  have l : Tendsto (fun n : ℕ => u ^ n.factorial) atTop (𝓝 1) := by
    rw [((AddMonoidHomClass.isometry_of_norm _ (norm_embIn K.val)).isEmbedding.comp Units.isEmbedding_val₀).tendsto_nhds_iff]
    simpa [comp_def] using tendsto_pow_factorial ((norm_embIn K.val _).trans hu)
  obtain ⟨n, e⟩ := (l.eventually (h.smooth.eventually_eq 1)).exists
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, n.factorial_pos, by simpa using congrArg Units.val e⟩

theorem norm_ofUnramifiedQuadraticIntegers (F : Model 𝔈 K) (u : (Z2 p)ˣ) : ‖ofUnramifiedQuadraticIntegers F u‖ = 1 := by
  have h (z : Z2 p) : ‖ofUnramifiedQuadraticIntegers F z‖ ≤ 1 := z.2.2
  refine (h _).antisymm (le_of_eq_of_le ?_ (mul_le_of_le_one_right (norm_nonneg _) (h ↑u⁻¹)))
  rw [← norm_mul, ← map_mul, u.mul_inv, map_one, norm_one]

theorem fin_gauss (F : Model 𝔈 K) {x : Pt K} (h : IsAlg x.χ) : IsOfFinOrder (gauss F x) :=
  (fin_ex 𝔈 _).mul (isOfFinOrder_smoothPart h (norm_ofUnramifiedQuadraticIntegers F _))

theorem exists_unit (𝔈 : Curve p) [NormedAlgebra ℂ_[p] C] (z : Roots p C) :
    ∃ η : ℤ_[p]ˣ, ∀ x : ℚ_[p], (z.e (.ofAdd x) : C) = algebraMap ℂ_[p] C (ex 𝔈 (((η : ℤ_[p]) : ℚ_[p]) * x)) := by
  have inj := (algebraMap ℂ_[p] C).injective
  have this (x : ℚ_[p]) : ∃ c, algebraMap ℂ_[p] C c = z.e (.ofAdd x) := by
    obtain ⟨n, hn, e⟩ := (fin_e z x).exists_pow_eq_one
    have : IsIntegral ℂ_[p] (z.e (.ofAdd x) : C) := .of_pow hn (e ▸ isIntegral_one)
    exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible this))
  choose c hc using this
  have ker (x) : c x = 1 ↔ ‖x‖ ≤ 1 := by rw [← map_eq_one_iff _ inj, hc, Units.val_eq_one, z.ker]
  obtain ⟨y, hy, -⟩ := existsUnique_psi (K := ℚ_[p]) 𝔈.toRoots ⟨c, by simp [ker], fun a b => inj (by simp [hc])⟩
    (mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun x h => (ker x).2 (by simpa using h))
  replace hy (x) : c x = ex 𝔈 (y * x) := by simpa [psi, ex, mul_comm] using hy x
  simp only [hy, ex_eq_one] at ker hc
  have y0 : y ≠ 0 := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm ℚ_[p]
    exact fun e => hx.not_ge ((ker x).1 (by simp [e]))
  have : ‖y‖ = 1 := le_antisymm (by simpa using ker 1) (by simpa [y0, inv_le_one₀] using ker y⁻¹)
  exact ⟨PadicInt.mkUnits this, fun x => (hc x).symm⟩

theorem near_all [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] {r : ℝ} (hr : r < 1) :
    Tendsto (fun x : ℕ × Roots p C × Chars G C => E.θ x.2.1 x.1 * x.2.2) (atTop ×ˢ 𝓟 {y | y.2 ∈ Chars.ball C E.D r}) (E.near C) := by
  refine tendsto_iInf.2 fun c => tendsto_principal.2 (eventually_prod_principal_iff.2 ?_)
  obtain ⟨s, s1, ⟨h1, h2⟩, h3⟩ := ((((continuous_pow c).tendsto' (1 : ℝ) 1 (one_pow c)).eventually
    ((le_mem_nhds (Pow.inv_p_lt p)).and (le_mem_nhds hr))).and (le_mem_nhds (max_lt hr one_pos))).exists_lt
  rw [max_le_iff] at h3
  obtain ⟨k, hk⟩ := (Pow.eventually_pow p C s1 (half_pos (Pow.inv_p_pos p))).exists
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  filter_upwards [NormedAddGroup.tendsto_nhds_zero.1 (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))) _
    (norm_pos_iff.2 (mul_ne_zero (pow_ne_zero k p0) (show (E.ℓ E.γ).toAdd ≠ 0 from E.ℓ_γ)))] with n hn ⟨z, δ⟩ hδ
  have : s ≤ ‖E.t (E.θ z n * δ)‖ := le_of_not_ge fun h => by
    have m : E.θ z n E.γ ∈ Pow.nearOne C h3.2 s1 := (mul_mem_cancel_right (Pow.mem_nearOne.2 ((hδ _ E.γ_mem).trans h3.1))).1 h
    obtain ⟨N, hN, e⟩ := ((fin_e z ((E.ℓ E.γ).toAdd / (p : ℚ_[p]) ^ n)).pow (n := p ^ k)).exists_pow_eq_one
    have := Pow.eq_one_of_pow p hN.ne' ((hk _ m).trans_lt (half_lt_self (Pow.inv_p_pos p))) e
    rw [E.θ_apply, z.pow_eq_one_iff, ← mul_div_assoc, norm_div, div_le_one (norm_pos_iff.2 (pow_ne_zero _ p0)), Nat.cast_pow] at this
    exact hn.not_ge this
  replace := pow_le_pow_left₀ h3.2 this c
  exact ⟨h1.trans this, fun d hd e => le_trans (by simpa [E.θ_apply, e] using hδ d hd) (h2.trans this)⟩

theorem exists_level [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] (S : Site K E) {r ε : ℝ} (hr : r < 1) (hε : 0 < ε) :
    ∃ j : ℕ, ∀ u : Kˣ, ‖(u : K) - 1‖ ≤ (p : ℝ)⁻¹ ^ (j + 1) →
      ‖(u : K)‖ = 1 ∧ ‖(u : K) - 1‖ ≤ ε ∧ ∀ δ ∈ Chars.ball C E.D r, ‖(δ (S.π u) : C) - 1‖ ≤ ε := by
  have h := (Chars.affinoid_ball (p := p) (G := E.D) (C := C) hr).equi ε hε
  rw [nhds_induced, eventually_comap] at h
  replace h := ((map_continuous S.π).tendsto' 1 _ (map_one _)).eventually h
  rw [Units.isEmbedding_val₀.nhds_eq_comap] at h
  obtain ⟨d, hd, h⟩ := (Metric.nhds_basis_ball.comap _).eventually_iff.1 h
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (lt_min hd (lt_min hε one_pos)) (Pow.inv_p_lt p)
  refine ⟨j, fun u hu => ?_⟩
  replace hu := (hu.trans (pow_le_pow_of_le_one (Pow.inv_p_pos p).le (Pow.inv_p_lt p).le j.le_succ)).trans_lt hj
  simp only [lt_min_iff] at hu
  have n : ‖(u : K)‖ = 1 := Pow.norm_of_sub_one (x := ((u : K) : PadicAlgCl p)) hu.2.2
  exact ⟨n, hu.2.1.le, fun δ hδ => @h u (mem_ball_iff_norm.2 hu.1) ⟨_, S.mem u n⟩ rfl (δ.comp E.incl) fun d _ => hδ d d.2⟩

theorem algHom_near {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (k : Emb p K → ℤ) {u : Kˣ} (h : ‖(u : K) - 1‖ ≤ ε) :
    algHom k u ∈ Pow.nearOne ℂ_[p] h0 h1 := by
  rw [show algHom k u = ∏ σ, Units.map (embIn ℂ_[p] σ).toMonoidHom u ^ k σ from Units.ext (by simp [algHom_apply])]
  exact prod_mem fun σ _ => zpow_mem (by simpa using (norm_embIn σ _).trans_le h) _

theorem far_of [NormedAlgebra ℂ_[p] C] (S : Site K E) (η₀ : ℤ_[p]ˣ)
    (hS : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (E.ℓ (S.π u)).toAdd = ((η₀ : ℤ_[p]) : ℚ_[p]) * logNorm (u : K))
    {P : Pt K × Chars G C → Prop} (h : ∀ᶠ y in S.far 𝔈 C, P y) :
    E.Far fun n δ => ∀ (z : Roots p C) (η : ℤ_[p]ˣ),
      (∀ x : ℚ_[p], (z.e (.ofAdd x) : C) = algebraMap ℂ_[p] C (ex 𝔈 (((η : ℤ_[p]) : ℚ_[p]) * x))) →
      ∀ χ, IsAlg χ → S.Lifts (E.θ z n * δ) χ → P (⟨n, η * η₀, χ⟩, E.θ z n * δ) := fun r hr => by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨A, hA, B, hB, H⟩ := eventually_prod_iff.1 (eventually_inf_principal.1 h)
  obtain ⟨ε, e0, e1⟩ := exists_between (Pow.inv_p_pos p)
  obtain ⟨j, hj⟩ := exists_level (C := C) S hr e0
  obtain ⟨n₀, hA⟩ := eventually_far.1 hA j
  filter_upwards [eventually_ge_atTop n₀, eventually_prod_principal_iff.1 ((near_all hr).eventually hB)] with n hn hB ev δ hδ z η hz χ hχ l
  have pro (u : Kˣ) (hu : ‖(u : K)‖ = 1) : ‖(χ u : ℂ_[p]) - 1‖ < 1 := by
    rw [← norm_algebraMap' C, map_sub, map_one, ← l u hu]; exact E.norm_lt_of_mem _ (S.mem u hu)
  refine H (hA ⟨n, η * η₀, χ⟩ hn ⟨ev, hχ, fun u hu => ?_, pro⟩) (hB (z, δ) hδ) l
  obtain ⟨u1, u2, u3⟩ := hj u hu
  have e : (E.θ z n (S.π u) : C) * δ (S.π u) = _ := l u u1
  rw [E.θ_apply, hz, hS u u1, ← mul_div_assoc, ← mul_assoc] at e
  simp only [Units.val_mul, PadicInt.coe_mul]
  generalize _ * logNorm (u : K) / (p : ℚ_[p]) ^ n = y at e ⊢
  have fy := fin_ex 𝔈 y
  obtain ⟨w, hw⟩ := fy.isUnit
  rw [← hw] at e fy ⊢
  have m : χ u / w ∈ Pow.nearOne ℂ_[p] e0.le (e1.trans (Pow.inv_p_lt p)) := by
    rw [Pow.mem_nearOne, ← norm_algebraMap' C]
    simpa [← e] using u3 δ hδ
  replace m := div_mem m (algHom_near _ _ (integerWeights χ) u2)
  rw [div_right_comm, show χ u / algHom (integerWeights χ) u = sm χ u from div_eq_mul_inv _ _, div_eq_mul_inv] at m
  obtain ⟨N, hN, e⟩ := ((isOfFinOrder_smoothPart hχ u1).mul (Units.isOfFinOrder_val.2 (Units.isOfFinOrder_val.1 fy).inv)).exists_pow_eq_one
  exact Units.mul_inv_eq_one.1 (Pow.eq_one_of_pow p hN.ne' (lt_of_le_of_lt m e1) e)

end ArtinSoluble.L.Vec.FarTwistSite
