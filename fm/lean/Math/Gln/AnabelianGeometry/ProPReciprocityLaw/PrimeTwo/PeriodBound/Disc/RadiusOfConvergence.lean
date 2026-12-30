import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.GaloisTransitivity

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc

open Filter Topology Matrix MumfordTateTateForms.LG

variable {ι : ℂ ≃+* ℂ_[2]} {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {w : Fin n → ℂ}
  {r : ℝ} {x : Fin n → ℂ_[2]}

section

variable (hF : Φ.Fam l) (hw : w ∈ Φ.T)

variable (ι) in
def convergentOn (hr : 0 < r) : Subring (BaseFunction Φ) where
  carrier := {f | Converges ι Φ w r (MumfordTateTateForms.LG.ext Φ f)}
  zero_mem' := (Converges.const 0).congr hF hw fun τ hτ => (extendZero_apply_of_mem 0 τ hτ).symm
  one_mem' := (Converges.const 1).congr hF hw fun τ hτ => (extendZero_apply_of_mem 1 τ hτ).symm
  add_mem' h h' := (Converges.add hF hw hr h h').congr hF hw fun τ _ => (congrFun (extendZero_add _ _) τ).symm
  mul_mem' h h' := (Converges.mul hF hw hr h h').congr hF hw fun τ _ => (congrFun (extendZero_mul₂ _ _) τ).symm
  neg_mem' h := Converges.congr hF hw ((convergent ι hF hw hr).neg_mem h) fun τ _ =>
    (congrFun (extendZero_neg _) τ).symm

theorem mem_convergentOn {hr : 0 < r} {f : BaseFunction Φ} :
    f ∈ convergentOn ι hF hw hr ↔ Converges ι Φ w r (MumfordTateTateForms.LG.ext Φ f) := Iff.rfl

include hF hw in
theorem converges_restrict {F : Fn n} : Converges ι Φ w r (MumfordTateTateForms.LG.ext Φ fun τ => F τ) ↔ Converges ι Φ w r F :=
  ⟨fun h => h.congr hF hw (extendZero_apply_of_mem _), fun h => h.congr hF hw fun τ hτ => by rw [extendZero_apply_of_mem _ τ hτ]⟩

include hF hw in
theorem exists_sumHom (hx : ‖x - ι ∘ Φ.y w‖ < r) {R : Subring (BaseFunction Φ)}
    (h : ∀ f ∈ R, Converges ι Φ w r (MumfordTateTateForms.LG.ext Φ f)) :
    ∃ ψ : R →+* ℂ_[2], ∀ f, ψ f = Φ.val ι.toRingHom w x (MumfordTateTateForms.LG.ext Φ f.1) :=
  ⟨{ toFun f := Φ.val ι.toRingHom w x (MumfordTateTateForms.LG.ext Φ f.1)
     map_zero' := (val_cst hF _ hw x 0).trans (map_zero _)
     map_one' := (val_cst hF _ hw x 1).trans (map_one _)
     map_add' f f' := (congrArg _ (extendZero_add f.1 f'.1)).trans ((h _ f.2).val_add hF hw hx (h _ f'.2))
     map_mul' f f' := (congrArg _ (extendZero_mul₂ f.1 f'.1)).trans ((h _ f.2).val_mul hF hw hx (h _ f'.2)) },
    fun _ => rfl⟩

end

variable (ι Φ) in
structure IsRadius (w : Fin n → ℂ) (r : ℝ) : Prop where
  mem : w ∈ Φ.T
  pos : 0 < r
  base : ∀ f ∈ RegK Φ K₀, Converges ι Φ w r (MumfordTateTateForms.LG.ext Φ f)
  per : ∀ i j, Converges ι Φ w r (Φ.per · i j)
  jets : ∀ N, Odd N → ∀ m i α, Converges ι Φ w r (MumfordTateTateForms.LG.ext Φ (dz Φ N m i α))

theorem IsRadius.reg (D : IsRadius ι Φ w r) (h : MumfordTateTateForms.LG.Std Φ K₀ l) {G : Fn n} (hG : G ∈ Φ.Reg) :
    Converges ι Φ w r G :=
  (converges_restrict h.fam D.mem).1 (D.base _ (reg_mem h ⟨G, hG⟩))

theorem IsRadius.root (D : IsRadius ι Φ w r) (hF : Φ.Fam l) (N : ℕ) : Converges ι Φ w r (MumfordTateTateForms.LG.ext Φ (ze Φ N)) :=
  (converges_restrict hF D.mem).2 (.const _)

theorem IsRadius.cover (D : IsRadius ι Φ w r) (hF : Φ.Fam l) {N : ℕ} (hN : Odd N) :
    ∀ f ∈ LevelRing Φ K₀ N, Converges ι Φ w r (MumfordTateTateForms.LG.ext Φ f) :=
  cover_le (R := convergentOn ι hF D.mem D.pos) D.base (D.root hF N) fun m i => D.jets N hN m i 0

theorem norm_natCast (m : ℕ) : ‖(m : ℂ_[2])‖ = ‖(m : ℚ_[2])‖ := by
  rw [← map_natCast (algebraMap ℚ_[2] ℂ_[2]), norm_algebraMap']

theorem norm_two : ‖(2 : ℂ_[2])‖ = 2⁻¹ := by
  simpa using (norm_natCast 2).trans Padic.norm_p

theorem le_norm_factorial (m : ℕ) : 2⁻¹ ^ m ≤ ‖(m.factorial : ℂ_[2])‖ := by
  rw [norm_natCast, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 m.factorial_ne_zero),
    Padic.valuation_natCast, _root_.zpow_neg, zpow_natCast, ← inv_pow, Nat.cast_ofNat]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (padicValNat_factorial_le 2 m)

theorem converges_of_derivatives {F : Fn n} (an : AnalyticAt ℂ F w) {k c : ℕ} (h : ∀ β : Fin n →₀ ℕ,
    ‖ι (2 ^ (k + c * β.degree) * ((∏ i, (β i).factorial : ℕ) * (Φ.ser w F).coeff β))‖ ≤ 1) :
    Converges ι Φ w (2⁻¹ ^ (c + 1)) F := by
  refine ⟨an, 1 / 2⁻¹ ^ k, fun β => (le_div_iff₀ (by positivity)).2 (le_trans ?_ (h β))⟩
  have : 2⁻¹ ^ β.degree ≤ ‖((∏ i, (β i).factorial : ℕ) : ℂ_[2])‖ := by
    rw [Nat.cast_prod, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    gcongr
    exact le_norm_factorial _
  rw [map_mul, map_mul, map_pow, map_ofNat, map_natCast, norm_mul, norm_mul, norm_pow, norm_two]
  grw [← this]
  generalize (2⁻¹ : ℝ) = t
  exact le_of_eq (by ring)

theorem norm_le_one_of_isIntegral {A : Type} [CommRing A] (φ : A →+* ℂ_[2]) {f : A}
    (h : IsIntegral ((LevelRing.C.ball 2).comap φ) f) : ‖φ f‖ ≤ 1 :=
  let V := NormedField.valuation (K := ℂ_[2])
  (Valuation.integer.integers V).mem_of_integral (h.map_of_comp_eq
    (φ.restrict ((LevelRing.C.ball 2).comap φ) V.integer fun _ h => h) φ rfl)

theorem exists_isRadius (bounded : DerivativesAreBounded) (h : MumfordTateTateForms.LG.Std Φ K₀ l) (hw : w ∈ Φ.T) :
    ∃ r, IsRadius ι Φ w r := by
  have hF := h.fam
  let φ : BaseFunction Φ →+* ℂ_[2] := ι.toRingHom.comp (Pi.evalRingHom _ ⟨w, hw⟩)
  obtain ⟨c, B⟩ := bounded K₀ n g l Φ h ((LevelRing.C.ball 2).comap φ) fun f _ => by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖φ f‖ one_lt_two
    refine ⟨k, show ‖φ _‖ ≤ 1 from ?_⟩
    rw [map_mul, map_pow, map_ofNat, norm_mul, norm_pow, norm_two, inv_pow]
    exact inv_mul_le_one_of_le₀ hk.le (by positivity)
  have pos : (0 : ℝ) < 2⁻¹ ^ (c + 1) := by positivity
  refine ⟨_, hw, pos, fun f hf => ?_, fun i j => ?_, fun N hN m i α => ?_⟩
  · obtain ⟨k, hk⟩ := B.base f hf
    exact converges_of_derivatives (k := k) (regularSubring_le_analyticSubring hF hf w hw) hk
  · have frame (i j) : Converges ι Φ w (2⁻¹ ^ (c + 1)) fun y => (Φ.per y * (Φ.per w)⁻¹) i j :=
      converges_of_derivatives (k := 0)
        (Finset.analyticAt_fun_sum .univ fun k _ => (hF.an.2.1 i k w hw).mul analyticAt_const)
        fun β => by rw [zero_add]; exact B.frame β i j
    simpa only [nonsing_inv_mul_cancel_right _ _ (hF.per_unit hw)] using
      converges_matrix_mul (A := fun y => Φ.per y * (Φ.per w)⁻¹) (B := fun _ => Φ.per w) hF hw pos frame
        (fun _ _ => .const _) i j
  · refine converges_of_derivatives (k := c * (1 + α.degree)) (thetaJet_mem_analytic hF m i α w hw) fun β => ?_
    rw [← mul_add]
    refine norm_le_one_of_isIntegral φ (B.jets N hN (show ‖ι (N : ℂ)⁻¹‖ ≤ 1 from ?_) m i α β)
    rw [map_inv₀, map_natCast, norm_inv, LevelRing.C.nb hN.not_two_dvd_nat, inv_one]

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Disc
