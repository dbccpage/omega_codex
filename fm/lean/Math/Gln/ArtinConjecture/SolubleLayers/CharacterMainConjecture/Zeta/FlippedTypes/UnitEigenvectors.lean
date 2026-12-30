import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Measures
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.PrincipalUnits
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Proj
open Filter Topology Rec
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝒢 K κ : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] [NormedField K]
  [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Fintype κ] [DecidableEq κ] {G : Cover p K κ} (U : Unif p K)
  {I : κ → Emb p K} {v : G.X} {k : Emb p K → ℤ} {art : Kˣ →ₜ* 𝒢}

theorem on_val (χ : Rec.Char p 𝒢) (a : Kˣ) : χ.on art a = χ.toC (art a) := by simp [Rec.Char.on]
theorem char_toC_comp {X : Type} [CommGroup X] [TopologicalSpace X] (χ : Rec.Char p 𝒢) (f : X →ₜ* 𝒢) (x) :
    Rec.Char.toC (χ.comp f) x = χ.toC (f x) := rfl
theorem hasWeights_mul_of_weight_zero {χ θ : Rec.Char p 𝒢} (h : Rec.HasIntegerWeights (χ.on art) k) (t : Rec.HasIntegerWeights (θ.on art) 0) : Rec.HasIntegerWeights ((χ * θ).on art) k := by
  filter_upwards [h, t, eventually_ne_nhds one_ne_zero] with a h t n
  obtain ⟨a, rfl⟩ := n.isUnit
  rw [on_val, IwasawaFamilies.toC_mul, ← on_val, ← on_val, h, t]; simp [algChar]

section
variable {χ : K →*₀ ℂ_[p]}
def un (a : K) : LocalUnitsType K := if h : ‖a‖ = 1 then ⟨a, by simpa⟩ else 1
@[simp] theorem toUnit_coe_unit (u : LocalUnitsType K) : un (u : K) = u := dif_pos (norm_eq_of_mem_sphere u)
theorem norm_ne_one_or_exists_unit (a : K) : ‖a‖ ≠ 1 ∨ ∃ u : LocalUnitsType K, a = u := (em' _).imp_right fun h => ⟨⟨a, by simpa⟩, rfl⟩

def ext (χ : K →*₀ ℂ_[p]) (k : Emb p K → ℤ) (φ : LocalUnitsType K → ℂ_[p]) : K → ℂ_[p] := φ ∘ un * onUnits (smooth χ k)

theorem fractionHypotheses_ext (ok : G.FractionHypotheses I v (onUnits (smooth χ k)) k) {φ} (h : IsLocallyConstant φ) : G.FractionHypotheses I v (ext χ k φ) k := by
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have c : IsClopen {a : K | ‖a‖ = 1} := by simpa [Metric.sphere] using IsUltrametricDist.isClopen_sphere (0 : K) one_ne_zero
  have : Continuous fun a : K => if ‖a‖ = 1 then a else 1 := .if (by simp [c.frontier_eq]) continuous_id continuous_const
  exact ⟨ok.1, LF.isSchwartz_locallyConstant_mul (h.comp_continuous (continuous_induced_rng.2 (this.congr fun a => by
    by_cases h : ‖a‖ = 1 <;> simp [un, h]))) ok.2, ok.3, .inl (by simp [ext, onUnits])⟩

theorem act_act {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (α) : G.act a (G.act b α) = G.act (a * b) α := by rw [G.act_mul ha hb]; rfl

theorem act_ext (ok : G.FractionHypotheses I v (onUnits (smooth χ k)) k) {ξ : LocalUnitsType K →* ℂ_[p]} (h : IsLocallyConstant ξ) (j : ℤ) (u : LocalUnitsType K) :
    G.act u (G.act (U.π ^ j) (G.frac I v (ext χ k ξ) k)) = (ξ u / χ u) • G.act (U.π ^ j) (G.frac I v (ext χ k ξ) k) := by
  have e : (fun x => ext χ k ξ (u * x)) = (algChar k u * (ξ u / χ u)) • ext χ k ξ := funext fun x => by
    obtain n | ⟨x, rfl⟩ := norm_ne_one_or_exists_unit x
    · simp [ext, onUnits, n]
    · simp [ext, onUnits, show un (u * x : K) = u * x from toUnit_coe_unit (u * x), smooth, LF.algChar_mul]; ring
  have n := zpow_ne_zero j U.ne
  rw [act_act (coe_unit_ne_zero₂ u) n, mul_comm, ← act_act n (coe_unit_ne_zero₂ u), (fractionHypotheses_ext ok h).act_frac (coe_unit_ne_zero₂ u), e, (fractionHypotheses_ext ok h).frac_smul, smul_smul,
    inv_mul_cancel_left₀ (LF.algChar_ne k (coe_unit_ne_zero₂ u)), map_smul]

theorem frac_mem (ok : G.FractionHypotheses I v (onUnits (smooth χ k)) k) (V : Submodule ℂ_[p] (M p κ))
    (hV : ∀ ξ : Rec.Char p (LocalUnitsType K), IsOfFinOrder ξ → IsLocallyConstant ξ.toC → ∀ j : ℤ, G.act (U.π ^ j) (G.frac I v (ext χ k ξ.toC) k) ∈ V)
    {Ψ} (s : IsSchwartz Ψ) (z : Ψ 0 = 0) : G.frac I v Ψ k ∈ V := by
  have := FiniteDimensional.proper ℚ_[p] K
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have o : ∀ {Ψ : K → ℂ_[p]}, IsSchwartz Ψ → Ψ 0 = 0 → G.FractionHypotheses I v Ψ k := fun s z => ⟨ok.1, s, ok.3, .inl z⟩
  have f0 : G.frac I v 0 k = 0 := by simpa using ok.frac_smul 0
  let S (V : Submodule ℂ_[p] (M p κ)) : Submodule ℂ_[p] (K → ℂ_[p]) :=
    { carrier := {Ψ | IsSchwartz Ψ ∧ Ψ 0 = 0 ∧ G.frac I v Ψ k ∈ V}
      zero_mem' := ⟨LF.isSchwartz_zero, rfl, by rw [f0]; exact V.zero_mem⟩
      add_mem' := fun ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨LF.isSchwartz_add a d, by simp [b, e], by rw [(o a b).frac_add (o d e)]; exact V.add_mem c f⟩
      smul_mem' := fun r _ ⟨a, b, c⟩ => ⟨LF.isSchwartz_smul r a, by simp [b], by rw [(o a b).frac_smul]; exact V.smul_mem r c⟩ }
  have shell : ∀ j : ℤ, (fun x => if ‖x‖ = ‖U.π‖ ^ j then Ψ x else 0) ∈ S V := fun j => by
    let φ (u : LocalUnitsType K) := Ψ (U.π ^ j * u) / onUnits (smooth χ k) u
    have n := zpow_ne_zero (-j) U.ne
    obtain ⟨a, b, c : G.act _ _ ∈ V⟩ : ext χ k φ ∈ S (V.comap (G.act (U.π ^ (-j))).toLinearMap) :=
      mem_of_chars (φ := φ) ((S (V.comap (G.act (U.π ^ (-j))).toLinearMap)).comap
        (LinearMap.mulRight ℂ_[p] (onUnits (smooth χ k)) ∘ₗ LinearMap.funLeft ℂ_[p] ℂ_[p] un))
        (fun ξ f l => ⟨(fractionHypotheses_ext ok l).2, by simp [onUnits], hV ξ f l _⟩)
        ((s.1.comp_continuous (continuous_subtype_val.const_mul _)).div (ok.2.1.comp_continuous continuous_subtype_val))
    rw [(o a b).act_frac n, V.smul_mem_iff (inv_ne_zero (LF.algChar_ne k n))] at c
    rw [show (fun x => if ‖x‖ = ‖U.π‖ ^ j then Ψ x else 0) = fun x => ext χ k φ (U.π ^ (-j) * x) from funext fun x => by
      obtain ⟨x, rfl⟩ := mul_left_surjective₀ (zpow_ne_zero j U.ne) x
      rw [zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero j U.ne)]
      obtain n | ⟨x, rfl⟩ := norm_ne_one_or_exists_unit x
      · simp [ext, onUnits, n, (LF.rad_pos U j).ne']
      · have : smooth χ k x ≠ 0 := div_ne_zero (by simpa using coe_unit_ne_zero₂ x) (LF.algChar_ne k (coe_unit_ne_zero₂ x))
        simp [ext, onUnits, φ, this]]
    exact ⟨LF.isSchwartz_dilate a n, by simpa using b, c⟩
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover s.2 (fun j : ℤ => Metric.sphere (0 : K) (‖U.π‖ ^ j))
    (fun j => IsUltrametricDist.isOpen_sphere _ (LF.rad_pos U j).ne') fun x m => by
      simpa using U.exists_zpow (a := x) (by
        rintro rfl; exact notMem_tsupport_iff_eventuallyEq.2 ((s.1.eventually_eq 0).mono fun _ h => h.trans z) m)
  rw [show Ψ = ∑ j ∈ t, fun x => if ‖x‖ = ‖U.π‖ ^ j then Ψ x else 0 from funext fun x => by
    by_cases h : Ψ x = 0
    · simp [h]
    obtain ⟨j, m, e⟩ := Set.mem_iUnion₂.1 (ht (subset_tsupport _ h))
    simp [mem_sphere_zero_iff_norm.1 e, zpow_right_inj₀ (norm_pos_iff.2 U.ne) U.lt.ne, m]]
  exact ((S V).sum_mem fun j _ => shell j).2.2

include U in
theorem continuous_act (ok : G.FractionHypotheses I v (onUnits (smooth χ k)) k) (c : Continuous fun u : LocalUnitsType K => χ u)
    (d : Dense {α | ∃ Ψ, IsSchwartz Ψ ∧ Ψ 0 = 0 ∧ α = G.frac I v Ψ k}) (α) : Continuous fun u : LocalUnitsType K => G.act u α := by
  let V : Submodule ℂ_[p] (M p κ) := (continuousSubmodule (LocalUnitsType K) ℂ_[p] (M p κ)).comap (.pi fun u : LocalUnitsType K => (G.act u).toLinearMap)
  refine Continuous.uncurry_left (f := fun α (u : LocalUnitsType K) => G.act u α) α (continuous_prod_of_dense_continuous_lipschitzWith _ 1 d ?_
    fun u => (AddMonoidHomClass.isometry_of_norm _ (G.norm_act (coe_unit_ne_zero₂ u))).lipschitz)
  rintro _ ⟨Ψ, s, z, rfl⟩
  exact frac_mem U ok V (fun ξ _ l j => ((l.continuous.div c fun u => by simpa using coe_unit_ne_zero₂ u).smul continuous_const).congr
    fun u => (act_ext U ok l j u).symm) s z
end

variable (G I v art) in
def raw (χ : Rec.Char p 𝒢) (k : Emb p K → ℤ) (j : ℤ) : M p κ := G.act (U.π ^ j) (G.frac I v (onUnits (smooth (χ.on art) k)) k)

theorem exists_leg {Δ ρ} (h : IsRho p art (.mk0 U.π U.ne) Δ ρ) {ω η : Rec.Char p 𝒢} (hω : ∀ g, ω.toC g ∈ CompletedUnramifiedIntegers p K)
    (ok : G.FractionHypotheses I v (onUnits (smooth (η.on art) k)) k) (d : Dense {α | ∃ Ψ, IsSchwartz Ψ ∧ Ψ 0 = 0 ∧ α = G.frac I v Ψ k}) :
    ∃ (s : 𝒢 →ₜ* 𝒢) (P : 𝒢 → M p κ →L[ℂ_[p]] M p κ), (∀ g, s (s g) = s g) ∧ s (art (.mk0 U.π U.ne)) = 1 ∧
      (∀ g α, ‖P g α‖ ≤ ‖α‖) ∧ (∀ g, M.IsOver (CompletedUnramifiedIntegers p K) (P g)) ∧ (∀ α, Continuous (P · α)) ∧
      (∀ g α, P g (G.act U.π α) = G.act U.π (P g α)) ∧
      (∀ (χ : Rec.Char p 𝒢) k, G.FractionHypotheses I v (onUnits (smooth ((ω * χ).on art) k)) k →
        ∀ j g, P g (raw G U I v art (ω * χ) k j) = χ.toC (s g) • raw G U I v art (ω * χ) k j) ∧
      Dense (Submodule.span ℂ_[p] {α | ∃ (θ : Rec.Char p 𝒢) (j : ℤ), IsLocallyConstant θ.toC ∧ ∀ θ' : Rec.Char p 𝒢,
        (∀ g, θ'.toC (s g) = θ.toC (s g)) → ∃ c : ℂ_[p], ∀ g, P g α = P g (c • raw G U I v art (η * θ') k j)} : Set (M p κ)) := by
  have N0 : Nat.card Δ ≠ 0 := fun e => h.card (e ▸ dvd_zero p)
  have := Nat.finite_of_card_ne_zero N0
  have := Fintype.ofFinite Δ
  obtain ⟨s, hs⟩ : ∃ s : 𝒢 →ₜ* 𝒢, ∀ g, s g = art (toU (ρ g)) := ⟨art.comp (toU.comp ρ), fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : 𝒢 → M p κ →L[ℂ_[p]] M p κ, ∀ g α,
      P g α = (ω.toC (s g)⁻¹ / Nat.card Δ) • ∑ ζ : Δ, G.act ((ρ g)⁻¹ * ζ : LocalUnitsType K) α :=
    ⟨fun g => (ω.toC (s g)⁻¹ / Nat.card Δ) • ∑ ζ : Δ, G.act ((ρ g)⁻¹ * ζ : LocalUnitsType K), fun _ _ => by simp⟩
  have on : ∀ (χ : Rec.Char p 𝒢) (u : LocalUnitsType K), χ.on art u = χ.toC (art (toU u)) := fun χ u => on_val χ (toU u)
  have fix : ∀ u, s (art (toU u)) = art (toU u) := fun u => by
    obtain ⟨ζ, m, e⟩ := h.sec u
    rw [hs, e, map_div, map_div, h.ker _ m, div_one]
  have int : ∀ g, ω.toC g / Nat.card Δ ∈ CompletedUnramifiedIntegers p K := fun g => IsRingOfIntegersOfClosed.div _ (hω g) _ (natCast_mem _ _) (by
    rw [ω.norm_toC, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 h.card)])
  have eig : ∀ (χ : Rec.Char p 𝒢) (ξ : LocalUnitsType K →* ℂ_[p]) α, (∀ u : LocalUnitsType K, G.act u α = (ξ u / χ.on art u) • α) →
      ∀ g, P g α = ((∑ ζ : Δ, ξ ζ) / Nat.card Δ * (χ.toC (s g) / ω.toC (s g) / ξ (ρ g))) • α := fun χ ξ α e g => by
    simp only [hP, e, on]
    rw [← Finset.sum_smul, smul_smul, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    exact congrArg (· • α) (Finset.sum_congr rfl fun ζ _ => by simp [h.ker _ ζ.2, hs]; ring)
  refine ⟨s, P, fun g => by rw [hs g, fix], by rw [hs, h.unif, map_one, map_one], fun g α => ?_, fun g a b => ?_, fun α => ?_,
    fun g α => ?_, fun χ k ok j g => ?_, d.mono ?_⟩
  · rw [hP, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (int _).2).trans
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ => (G.norm_act (coe_unit_ne_zero₂ _) α).le)
  · rw [hP, ZeroAtInftyContinuousMap.smul_apply, Symb.sum_apply]
    exact (CompletedUnramifiedIntegers p K).mul_mem (int _) (sum_mem fun _ _ => G.isOver_act (coe_unit_ne_zero₂ _) a b)
  · have c := continuous_act U ok ((fn (η.comp (art.comp toU))).continuous.congr fun u => (on η u).symm) d α
    simp only [hP]
    exact (((fn ω).continuous.comp (map_continuous s).inv).div_const _).smul
      (continuous_finsetSum _ fun ζ _ => c.comp ((map_continuous ρ).inv.mul_const _))
  · simp only [hP, map_smul, map_sum, act_act (coe_unit_ne_zero₂ _) U.ne, act_act U.ne (coe_unit_ne_zero₂ _), mul_comm U.π]
  · have := act_ext U ok (ξ := 1) (.const 1) j
    rw [show ext _ k ⇑(1 : LocalUnitsType K →* ℂ_[p]) = onUnits (smooth ((ω * χ).on art) k) from one_mul _] at this
    exact (eig _ _ _ this g).trans (congrArg (· • raw G U I v art (ω * χ) k j) (by simp [char_toC_ne_zero]))
  rintro _ ⟨Ψ, sw, z, rfl⟩
  refine frac_mem U ok _ (fun ξ _ l j => ?_) sw z
  refine Submodule.subset_span ⟨ξ.comp ρ⁻¹, j, l.comp_continuous ρ⁻¹.continuous, fun θ e => ?_⟩
  by_cases t : ξ.toC.comp Δ.subtype = 1
  · refine ⟨1, fun g => ?_⟩
    suffices ext (η.on art) k ξ.toC = onUnits (smooth ((η * θ).on art) k) by rw [one_smul, this, raw]
    funext x
    obtain n | ⟨u, rfl⟩ := norm_ne_one_or_exists_unit x
    · simp [ext, onUnits, n]
    obtain ⟨ζ, m, q⟩ := h.sec u
    have : θ.toC (art (toU u)) = ξ.toC (ρ (art (toU u)))⁻¹ := fix u ▸ e _
    have t : ξ.toC ζ = 1 := DFunLike.congr_fun t ⟨ζ, m⟩
    simp [ext, onUnits, smooth, on, this, q, t, div_eq_mul_inv]; ring
  · refine ⟨0, fun g => ?_⟩
    rw [eig _ _ _ (act_ext U ok l j), show ∑ ζ : Δ, ξ.toC ζ = 0 from sum_hom_units_eq_zero _ t]; simp

end ArtinSoluble.C.Zeta.Flip.Proj
