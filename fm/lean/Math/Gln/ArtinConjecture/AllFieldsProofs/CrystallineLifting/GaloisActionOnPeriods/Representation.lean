import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GaloisActionOnPeriods.Defs
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GaloisActionOnPeriods.Cancellation
set_option autoImplicit false
open scoped Matrix Polynomial
noncomputable section
namespace ArtinAllFieldsProofs.PeriodGaloisAction
open ArtinSoluble.L

variable {p : ℕ} [Fact p.Prime]

abbrev integersToPeriodRing (E : PField p) : PadicHodge.OE E →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) := (PadicHodge.rB p _).comp (PadicHodge.aR p _)

def cyclotomicInv (E : PField p) (g : PadicHodge.Γ p) : PadicHodge.OE E :=
  algebraMap ℤ_[p] (PadicHodge.OE E) ((cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv)⁻¹ : ℤ_[p]ˣ)

def chB (E : PField p) (g : PadicHodge.Γ p) : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) :=
  PadicHodge.rB p (PadicHodge.OE E) (PadicHodge.iR p (PadicHodge.OE E) (algebraMap ℤ_[p] (PadicHodge.Ainf p)
    (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv : ℤ_[p])))

theorem galois_integerToPeriodRing (E : PField p) (g : PadicHodge.Γ p) (x : PadicHodge.OE E) : (PadicHodge.mσ (PadicHodge.OE E) g).B (integersToPeriodRing E x) = integersToPeriodRing E x := by
  simp only [integersToPeriodRing, RingHom.comp_apply, PadicHodge.Mor.morphism_map_toBmax, PadicHodge.Mor.morphism_map_coeff]; rfl

theorem galois_map_integerMatrix_toPeriodRing {n : ℕ} (E : PField p) (g : PadicHodge.Γ p) (r : Matrix (Fin n) (Fin n) (PadicHodge.OE E)) :
    (r.map (integersToPeriodRing E)).map (PadicHodge.mσ (PadicHodge.OE E) g).B = r.map (integersToPeriodRing E) := by
  ext i j; simp only [Matrix.map_apply]; exact galois_integerToPeriodRing E g (r i j)

theorem map_psmul {n : ℕ} (E : PField p) (k : ℕ) (r : Matrix (Fin n) (Fin n) (PadicHodge.OE E)) :
    (((p : PadicHodge.OE E) ^ k) • r).map (integersToPeriodRing E) = ((p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k) • r.map (integersToPeriodRing E) := by
  ext i j; simp [map_pow, map_natCast]

theorem cyclotomicPeriodCharacter_mul_cyclotomicInv (E : PField p) (hE : FiniteDimensional ℚ_[p] E) (g : PadicHodge.Γ p) : chB E g * integersToPeriodRing E (cyclotomicInv E g) = 1 := by
  have hC := (PadicHodge.nat.fin E hE).1
  have hc := PadicHodge.coord (PadicHodge.OE E) hC
  rw [chB, ← hc.alg, integersToPeriodRing, RingHom.comp_apply, ← map_mul, ← map_mul, cyclotomicInv, ← map_mul, Units.mul_inv,
    map_one, map_one, map_one]

theorem uq {n : ℕ} (E : PField p) (hE : FiniteDimensional ℚ_[p] E) (M S : Matrix (Fin n) (Fin n) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)))
    (hM : M.det ∈ nonZeroDivisors _) {k k' : ℕ} {r r' : Matrix (Fin n) (Fin n) (PadicHodge.OE E)}
    (h : (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k • S = M * r.map (integersToPeriodRing E)) (h' : (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k' • S = M * r'.map (integersToPeriodRing E)) :
    (p : PadicHodge.OE E) ^ k' • r = (p : PadicHodge.OE E) ^ k • r' := by
  have hC := (PadicHodge.nat.fin E hE).1
  have hinj : Function.Injective (integersToPeriodRing E) := (PadicHodge.max (PadicHodge.OE E) hC).inj.comp (PadicHodge.coord (PadicHodge.OE E) hC).inj
  apply Matrix.map_injective hinj
  apply left_cancel hM
  simp only []
  rw [map_psmul, map_psmul, Matrix.mul_smul, Matrix.mul_smul, ← h, ← h', smul_smul, smul_smul, mul_comm]

abbrev nu (E : PField p) : PadicHodge.OE E →+* PadicAlgCl p := (PadicHodge.OE E).val.toRingHom

theorem cyclotomicInv_one (E : PField p) : cyclotomicInv E (1 : PadicHodge.Γ p) = 1 := by
  have : (1 : PadicHodge.Γ p).toRingEquiv = 1 := rfl
  simp [cyclotomicInv, this]

theorem cyclotomicInv_mul (E : PField p) (g h : PadicHodge.Γ p) : cyclotomicInv E (g * h) = cyclotomicInv E g * cyclotomicInv E h := by
  have : cyclotomicCharacter (PadicAlgCl p) p (g * h).toRingEquiv =
      cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv * cyclotomicCharacter (PadicAlgCl p) p h.toRingEquiv := by
    rw [← map_mul]; rfl
  simp only [cyclotomicInv, this, mul_inv, Units.val_mul, map_mul]

theorem cyclotomicInv_cont (E : PField p) (hE : FiniteDimensional ℚ_[p] E) (c s : ℕ) :
    ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ ∀ g ∈ U, (p : PadicHodge.OE E) ^ s ∣ cyclotomicInv E g ^ c - 1 := by
  have hC := (PadicHodge.nat.fin E hE).1
  have hc := PadicHodge.coord (PadicHodge.OE E) hC
  have hMx := PadicHodge.max (PadicHodge.OE E) hC
  obtain ⟨c1, hc1⟩ := PadicHodge.coef_near hMx 1
  obtain ⟨U, hU, hU'⟩ := PadicHodge.exists_open_subgroup_sub_mem_scaledAmaxLattice hMx (PadicHodge.tB p (PadicHodge.OE E)) ((0 + s + c1 : ℕ) : ℤ)
  refine ⟨U, hU, fun g hg => ?_⟩
  have h1 := hU' g hg
  rw [PadicHodge.σ_t hc hMx] at h1
  have h2 : (p : PadicHodge.OE E) ^ (0 + s) ∣ ((PadicHodge.cyclotomicCharacterUnits₃ (PadicHodge.OE E) g : PadicHodge.OE E) - 1) := hc1 0 s _ (by
    convert h1 using 1; simp only [map_sub, map_one]; ring)
  rw [zero_add] at h2
  have e : cyclotomicInv E g * (PadicHodge.cyclotomicCharacterUnits₃ (PadicHodge.OE E) g : PadicHodge.OE E) = 1 := by
    simp only [cyclotomicInv, PadicHodge.cyclotomicCharacterUnits₃, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
    rw [← map_mul]
    simp
  refine (Dvd.dvd.trans ?_ (sub_one_dvd_pow_sub_one _ _))
  obtain ⟨y, hy⟩ := h2
  exact ⟨-(cyclotomicInv E g) * y, by linear_combination e - (cyclotomicInv E g) * hy⟩

theorem rep_of {n : ℕ} (E : PField p) (hE : FiniteDimensional ℚ_[p] E) (H : Subgroup (PadicHodge.Γ p))
    (hH : IsOpen (H : Set (PadicHodge.Γ p))) (c : ℕ) (M : Matrix (Fin n) (Fin n) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)))
    (hM : M.det ∈ nonZeroDivisors (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)))
    (hex : ∀ g ∈ H, ∃ (k : ℕ) (r : Matrix (Fin n) (Fin n) (PadicHodge.OE E)),
      (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k • M.map (PadicHodge.mσ (PadicHodge.OE E) g).B = M * r.map (integersToPeriodRing E))
    (hcont : ∀ s : ℕ, ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ ∀ g ∈ U, g ∈ H →
      ∀ (k : ℕ) (r : Matrix (Fin n) (Fin n) (PadicHodge.OE E)),
      (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k • M.map (PadicHodge.mσ (PadicHodge.OE E) g).B = M * r.map (integersToPeriodRing E) →
      ∀ i j, (p : PadicHodge.OE E) ^ (k + s) ∣ (r - (p : PadicHodge.OE E) ^ k • 1) i j) :
    ∃ ρ : PadicHodge.Γ p → GL (Fin n) (PadicAlgCl p), PadicHodge.IsRepL H ρ ∧
      (∀ g ∈ H, ∀ i j, (ρ g).val i j ∈ E) ∧ ActOn E H c ρ M := by
  classical
  choose kk rr hkr using hex
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let R : ∀ g, g ∈ H → Matrix (Fin n) (Fin n) (PadicAlgCl p) := fun g hg =>
    ((((p : PadicAlgCl p) ^ kk g hg)⁻¹ * nu E (cyclotomicInv E g) ^ c)) • (rr g hg).map (nu E)
  have key : ∀ g (hg : g ∈ H) (k : ℕ) (r : Matrix (Fin n) (Fin n) (PadicHodge.OE E)),
      (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ k • M.map (PadicHodge.mσ (PadicHodge.OE E) g).B = M * r.map (integersToPeriodRing E) →
      R g hg = (((p : PadicAlgCl p) ^ k)⁻¹ * nu E (cyclotomicInv E g) ^ c) • r.map (nu E) := by
    intro g hg k r hr
    have e := uq E hE M _ hM (hkr g hg) hr
    ext i j
    have e' := congrArg (fun m : Matrix (Fin n) (Fin n) (PadicHodge.OE E) => nu E (m i j)) e
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast] at e'
    simp only [R, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    field_simp
    linear_combination (nu E (cyclotomicInv E g) ^ c) * e'
  have congrR : ∀ g g' (hg : g ∈ H) (hg' : g' ∈ H), g = g' → R g hg = R g' hg' := by
    intro g g' hg hg' e; subst e; rfl
  have pmul : ∀ g h (hg : g ∈ H) (hh : h ∈ H),
      (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ (kk g hg + kk h hh) • M.map (PadicHodge.mσ (PadicHodge.OE E) (g * h)).B =
        M * (rr g hg * rr h hh).map (integersToPeriodRing E) := by
    intro g h hg hh
    have e1 : M.map (PadicHodge.mσ (PadicHodge.OE E) (g * h)).B = (M.map (PadicHodge.mσ (PadicHodge.OE E) h).B).map (PadicHodge.mσ (PadicHodge.OE E) g).B := by
      rw [Matrix.map_map]; congr 1; funext y; exact PadicHodge.σB_mul g h y
    have e2 := congrArg (fun X => X.map (PadicHodge.mσ (PadicHodge.OE E) g).B) (hkr h hh)
    simp only [PadicHodge.map_smul_one, Matrix.map_mul, map_pow, map_natCast, galois_map_integerMatrix_toPeriodRing] at e2
    rw [e1, pow_add, ← smul_smul, e2, ← Matrix.smul_mul, hkr g hg, Matrix.map_mul, Matrix.mul_assoc]
  have hmul : ∀ g h (hg : g ∈ H) (hh : h ∈ H), R (g * h) (H.mul_mem hg hh) = R g hg * R h hh := by
    intro g h hg hh
    rw [key _ _ _ _ (pmul g h hg hh), Matrix.map_mul, cyclotomicInv_mul, map_mul, mul_pow, pow_add, mul_inv]
    simp only [R, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hone : ∀ h1 : (1 : PadicHodge.Γ p) ∈ H, R 1 h1 = 1 := by
    intro h1
    have e : (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) ^ 0 • M.map (PadicHodge.mσ (PadicHodge.OE E) 1).B = M * (1 : Matrix (Fin n) (Fin n) (PadicHodge.OE E)).map (integersToPeriodRing E) := by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, pow_zero, one_smul]
      ext i j; exact PadicHodge.σB_one _
    rw [key _ _ _ _ e, cyclotomicInv_one, Matrix.map_one _ (map_zero _) (map_one _)]
    simp
  let ρ : PadicHodge.Γ p → GL (Fin n) (PadicAlgCl p) := fun g =>
    if hg : g ∈ H then ⟨R g hg, R g⁻¹ (H.inv_mem hg),
      by rw [← hmul, congrR _ 1 _ H.one_mem (mul_inv_cancel g), hone],
      by rw [← hmul, congrR _ 1 _ H.one_mem (inv_mul_cancel g), hone]⟩ else 1
  have hρ : ∀ g (hg : g ∈ H), (ρ g).val = R g hg := fun g hg => by simp only [ρ, dif_pos hg]
  have hom : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b := fun a ha b hb =>
    Units.ext (by rw [Units.val_mul, hρ _ (H.mul_mem ha hb), hρ _ ha, hρ _ hb, hmul])
  have hmemE : ∀ g (hg : g ∈ H) i j, R g hg i j ∈ E := by
    intro g hg i j
    simp only [R, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    refine mul_mem (mul_mem (inv_mem (pow_mem ?_ _)) (pow_mem (cyclotomicInv E g).2.1 _)) (rr g hg i j).2.1
    exact_mod_cast IntermediateField.natCast_mem E p
  have bound : ∀ s : ℕ, ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ ∀ g ∈ U, ∀ hg : g ∈ H, ∀ i j,
      ‖(R g hg - 1) i j‖ ≤ 2 * ‖(p : PadicAlgCl p)‖ ^ s := by
    intro s
    obtain ⟨U₁, h1o, h1⟩ := hcont s
    obtain ⟨U₂, h2o, h2⟩ := cyclotomicInv_cont E hE c s
    refine ⟨U₁ ⊓ U₂, h1o.inter h2o, fun g hgU hg i j => ?_⟩
    obtain ⟨y, hy⟩ := h1 g hgU.1 hg _ _ (hkr g hg) i j
    obtain ⟨z, hz⟩ := h2 g hgU.2
    have hone : nu E ((1 : Matrix (Fin n) (Fin n) (PadicHodge.OE E)) i j) = (1 : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j := by
      by_cases e : i = j <;> simp [Matrix.one_apply, e]
    have ey := congrArg (nu E) hy
    have ez := congrArg (nu E) hz
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, map_pow, map_natCast,
      hone, map_one] at ey ez
    have eq : (R g hg - 1) i j = (nu E z * (p : PadicAlgCl p) ^ s) * (1 : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j +
        nu E (cyclotomicInv E g) ^ c * (p : PadicAlgCl p) ^ s * nu E y := by
      simp only [R, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      have hk : ((p : PadicAlgCl p) ^ kk g hg)⁻¹ * (p : PadicAlgCl p) ^ kk g hg = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ hp0)
      rw [show nu E (rr g hg i j) = (p : PadicAlgCl p) ^ kk g hg * (1 : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j +
        (p : PadicAlgCl p) ^ (kk g hg + s) * nu E y by linear_combination ey]
      rw [pow_add]
      linear_combination ((1 : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j + (p : PadicAlgCl p) ^ s * nu E y) *
        nu E (cyclotomicInv E g) ^ c * hk + (1 : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j * ez
    have n1 : ∀ x : PadicHodge.OE E, ‖nu E x‖ ≤ 1 := fun x => x.2.2
    have n2 : ‖(1 : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j‖ ≤ 1 := by
      by_cases e : i = j <;> simp [Matrix.one_apply, e]
    have hps : 0 ≤ ‖(p : PadicAlgCl p)‖ ^ s := by positivity
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have a1 : ‖nu E z‖ * ‖(p : PadicAlgCl p)‖ ^ s * ‖(1 : Matrix (Fin n) (Fin n) (PadicAlgCl p)) i j‖ ≤
        ‖(p : PadicAlgCl p)‖ ^ s := by
      calc _ ≤ 1 * ‖(p : PadicAlgCl p)‖ ^ s * 1 := by gcongr; exact n1 z
        _ = _ := by ring
    have a2 : ‖nu E (cyclotomicInv E g)‖ ^ c * ‖(p : PadicAlgCl p)‖ ^ s * ‖nu E y‖ ≤ ‖(p : PadicAlgCl p)‖ ^ s := by
      calc _ ≤ 1 ^ c * ‖(p : PadicAlgCl p)‖ ^ s * 1 := by gcongr; exacts [n1 _, n1 y]
        _ = _ := by ring
    linarith
  refine ⟨ρ, ⟨hH, hom, ?_⟩, fun g hg i j => by rw [hρ g hg]; exact hmemE g hg i j, fun g hg => ?_⟩
  · intro g₀ hg₀
    rw [ContinuousWithinAt]
    change Filter.Tendsto (fun g => fun i j => (ρ g).val i j) _ (nhds (fun i j => (ρ g₀).val i j))
    rw [tendsto_pi_nhds]; intro i
    rw [tendsto_pi_nhds]; intro j
    rw [Metric.tendsto_nhds]; intro ε hε
    have hC0 : 0 < ∑ l, ‖(ρ g₀).val i l‖ + 1 := by positivity
    obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (div_pos hε (mul_pos two_pos hC0)) (LocalLiftingRing.norm_l (l := p))
    obtain ⟨U, hUo, hU⟩ := bound s
    have h1 : ∀ᶠ g in nhds g₀, g₀⁻¹ * g ∈ U := by
      have := (continuous_const_mul g₀⁻¹).continuousAt.preimage_mem_nhds (x := g₀)
        (hUo.mem_nhds (by rw [inv_mul_cancel]; exact U.one_mem))
      exact this
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin] with g hgU hgH
    have hh : g₀⁻¹ * g ∈ H := H.mul_mem (H.inv_mem hg₀) hgH
    have e : (ρ g).val = (ρ g₀).val * (ρ (g₀⁻¹ * g)).val := by
      rw [← Units.val_mul, ← hom g₀ hg₀ _ hh, mul_inv_cancel_left]
    rw [dist_eq_norm, e]
    have e2 : ((ρ g₀).val * (ρ (g₀⁻¹ * g)).val) i j - (ρ g₀).val i j =
        ∑ l, (ρ g₀).val i l * ((ρ (g₀⁻¹ * g)).val - 1) l j := by
      rw [← Matrix.mul_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    rw [e2]
    have hb := hU _ hgU hh
    calc ‖∑ l, (ρ g₀).val i l * ((ρ (g₀⁻¹ * g)).val - 1) l j‖
        ≤ ∑ l, ‖(ρ g₀).val i l‖ * (2 * ‖(p : PadicAlgCl p)‖ ^ s) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul, hρ _ hh]; exact mul_le_mul_of_nonneg_left (hb l j) (norm_nonneg _)
      _ ≤ (∑ l, ‖(ρ g₀).val i l‖ + 1) * (2 * ‖(p : PadicAlgCl p)‖ ^ s) := by
          rw [← Finset.sum_mul]; gcongr; linarith
      _ < ε := by
          rw [lt_div_iff₀ (mul_pos two_pos hC0)] at hs
          nlinarith
  · refine ⟨(cyclotomicInv E g) ^ c • rr g hg, kk g hg, ?_, ?_⟩
    · rw [hρ g hg]; ext i j
      simp only [R, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, nu]
      simp [mul_assoc]
    · have e3 : ((cyclotomicInv E g) ^ c • rr g hg).map ((PadicHodge.rB p (PadicHodge.OE E)).comp (PadicHodge.aR p (PadicHodge.OE E))) =
          (integersToPeriodRing E (cyclotomicInv E g)) ^ c • (rr g hg).map (integersToPeriodRing E) := by
        ext i j; simp [map_pow]
      rw [e3, Matrix.mul_smul, smul_smul, ← mul_pow]
      have e4 := cyclotomicPeriodCharacter_mul_cyclotomicInv E hE g
      rw [chB] at e4
      rw [e4, one_pow, one_smul, hkr g hg]

end ArtinAllFieldsProofs.PeriodGaloisAction
