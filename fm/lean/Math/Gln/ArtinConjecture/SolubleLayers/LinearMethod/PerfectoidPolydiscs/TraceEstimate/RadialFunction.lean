import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TraceEstimate.RationalGerms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.RatioFunction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets.RadialClass
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.TraceEstimate
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} {𝔅 : FarguesFontaineRing Λ} {N : ℕ} {U V V' : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))}
variable {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} {ϑ : Kˣ →ₜ* ℂ_[p]ˣ}
variable (w : Emb p K → ℤ) (σ : LegIndex F N → Emb p K) (u : LegIndex F N → Kˣ) (o : LegIndex F N ↪ ℕ)

variable (Λ) in
def radFn (t : ℝ) : CylinderFunction ℂ_[p] (Hol (LegDisc Λ (LegIndex F N))) := ∏ j, CylinderFunction.rename (SheetPushforward.legOver Λ u j) (eigen Λ (σ j) w (t ^ (o j + 1) / 2))

theorem radial_eq (χ t) : AlexanderSpanierDeRhamCochain.radial Λ (fun j => ε j.1) χ σ u o t = AlexanderSpanierDeRhamCochain.fn (radFn Λ (integerWeights χ) σ u o t) * AlexanderSpanierDeRhamCochain.beta Λ ε (sm χ) σ u o t := by
  rw [AlexanderSpanierDeRhamCochain.radial, map_mul, AlexanderSpanierDeRhamCochain.map_fn, map_prod]; rfl

variable (Λ N) in
def legDenominator : Hol (LegDisc Λ (LegIndex F N)) := ∏ τ, (Λ.c τ ^ N • ∏ j, legAt Λ j (lE Λ τ)) ^ (w τ).toNat

theorem denom_eq (𝒱 : Weight N) {Ω : Geo p} {φ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω} (h : .of φ ∈ 𝔅.X {1} V) :
    φ (prY Λ N (denom F 𝒱 fun τ => w τ - high 𝒱)) = φ (prP Λ N (legDenominator Λ N w)) := by
  have := 𝔅.det_lY_sub_smul_prod_legAt_eq_zero h
  simp only [Pt.of_apply, norm_eq_zero, map_sub, sub_eq_zero, Units.val_one, map_one, mul_one] at this
  simp only [denom, legDenominator, map_prod, map_pow, this, map_smul, sub_add_cancel]

theorem eventually_lt_legDenominator {β} (h : IsEigenclassSheet U V ε ϑ β) : ∀ᶠ r in 𝓝 0, ∀ x ∈ V, r < x (legDenominator Λ N w) := by
  obtain ⟨a, a0, l⟩ := h.compact.exists_forall_le' (Pt.continuous_val (legDenominator Λ N w)).continuousOn (a := 0) fun x hx =>
    (x.nonneg _).lt_of_ne' (by simp [legDenominator, Finset.prod_eq_zero_iff, Λ.c_ne, h.reg x hx])
  filter_upwards [eventually_lt_nhds a0] with r hr x hx using hr.trans_le (l x hx)

def IsRad (β : AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ (LegIndex F N)))) (G : CylinderFunction ℂ_[p] (Hol (LegDisc Λ (LegIndex F N)))) (c : ℂ_[p]) : Prop :=
  ∀ (Ω : Geo p) (φ : _ →ₐ[ℂ_[p]] Ω), .of φ ∈ spec (LegDisc Λ (LegIndex F N)) → β ∈ deRhamComplex.null (.of φ) ∨ Val φ G (c • (φ (legDenominator Λ N w))⁻¹)

theorem isRad (hε : ∀ k, IsLocallyConstant (ε k)) (hϑ : IsLocallyConstant ϑ) (hw : ∀ τ, 0 ≤ w τ) (a : ℂ_[p]) : ∀ᶠ t in 𝓝[>] 0,
    IsRad w (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) (a • radFn Λ w σ u o t) (a * ∏ τ, (Λ.c τ ^ N * ∏ j, cEmb τ (u j) / Λ.per (σ j) τ) ^ w τ) := by
  have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j τ, τ ≠ σ j → t ^ (o j + 1) < ‖Λ.l τ (Λ.t (σ j))‖ :=
    eventually_all.2 fun j => eventually_all.2 fun τ => eventually_imp_distrib_left.2 fun h =>
      (SheetPushforward.tendsto_radius _).eventually_lt_const (SheetPushforward.norm_l_pos h)
  filter_upwards [this, SheetPushforward.beta_null Λ hε hϑ σ u o, self_mem_nhdsWithin] with t lt n (t0 : 0 < t) Ω φ m
  refine (em' _).imp (fun b => n _ ⟨m, b⟩) fun b => ?_
  have big : ∀ j τ, t ^ (o j + 1) / 2 < ‖φ.comp (SheetPushforward.legOver Λ u j) (lE Λ τ)‖ := fun j τ => by
    refine (half_lt_self (by positivity)).trans_le ?_
    obtain rfl | h := eq_or_ne τ (σ j)
    exacts [Eq.ge (b.2 j).2.2, (lt j τ h).le.trans ((b.2 j).2.1 τ h).ge]
  have v : Val φ (radFn Λ w σ u o t) _ := .prod _ fun j => .rename (.prod _ fun τ => .pow _ (.smul _ (.inv (by positivity) (big j τ))))
  rw [mul_smul]
  refine .smul a ((congrArg _ ?_).mp v)
  rw [Finset.prod_comm, legDenominator, map_prod, ← Finset.prod_inv_distrib, ← Finset.prod_smul]
  refine Finset.prod_congr rfl fun τ _ => ?_
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hw τ)
  rw [hk, Int.toNat_natCast, zpow_natCast, map_pow, ← inv_pow, ← smul_pow, Finset.prod_pow, map_smul, smul_inv₀, mul_comm, mul_smul,
    smul_inv_smul₀ (pow_ne_zero _ (Λ.c_ne τ)), map_prod, ← Finset.prod_inv_distrib, ← Finset.prod_smul]
  refine congrArg (· ^ k) (Finset.prod_congr rfl fun j _ => ?_)
  rw [SheetPushforward.legOver_lE Λ u, map_smul, smul_inv₀, div_eq_inv_mul, mul_smul, smul_inv_smul₀ (by simp)]; rfl

end ArtinSoluble.L.BerkovichSpaces.TraceEstimate
