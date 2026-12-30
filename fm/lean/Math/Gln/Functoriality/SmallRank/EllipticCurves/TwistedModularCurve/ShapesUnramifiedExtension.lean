import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.SupersingularDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.OrdinaryShape
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnramifiedApproximation
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (IsValuationRingOf IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.P
open H
namespace Y
variable {l : ℕ} [Fact l.Prime] {O : ValuationSubring Qb} {P : Ideal Zb} {H : Subgroup G} {b : G → ZMod l} {ζ : Qb}

theorem cls (hO : IsValuationRingOf O P) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (HI : Ine P ≤ H)
    (hU : ∀ z : Qb, (∀ g ∈ Ine P, g z = z) → O.valuation z < 1 → O.valuation z ≤ O.valuation (l : Qb))
    (hζ : ζ ^ l = 1) {N : Fld} (hN : FiniteDimensional ℚ N) (hb : ∀ g ∈ H, ∀ h ∈ H, b (g * h) = b g + eb l g * b h)
    (hk : ∀ g ∈ H ⊓ Gal N, b g = 0) {y : Qb} (vy : O.valuation y = 1)
    (hy : ∀ i ∈ Ine P, ∃ κ : ℕ, i y = ζ ^ κ * y ∧ b i = κ) :
    ∃ (n : ℕ) (w : Qb), ¬ l ∣ n ∧ (∀ h ∈ H, h w = zp ζ ((n : ZMod l) * b h) * w) ∧ O.valuation ((w ^ l - 1) / l) ≤ 1 := by
  have hp : l.Prime := Fact.out
  obtain ⟨y₁, y0, hy₁⟩ := h90 (c := fun g => zp ζ (b g)) (H := H) hN (fun h _ => zmodPow_ne_zero hζ _)
    (fun g hg h hh => by rw [hb g hg h hh, zmodPow_add hζ, galois_zmodPow_eq_modCyclotomic_mul g hζ])
    (fun g hg => by simp only [hk g hg, zmodPow_zero])
  have yn : y ≠ 0 := fun e => by simp [e] at vy
  have fx : ∀ g ∈ Ine P, g (y₁ / y) = y₁ / y := fun g hg => by
    obtain ⟨κ, e1, e2⟩ := hy g hg
    have hz : ζ ^ κ ≠ 0 := pow_ne_zero _ fun e => by
      rw [e, zero_pow hp.ne_zero] at hζ; exact zero_ne_one hζ
    rw [map_div₀, hy₁ g (HI hg), e1, e2, zmodPow_natCast hζ, mul_div_mul_left _ _ hz]
  obtain ⟨k, hk'⟩ := exists_valuation_eq_zpow_of_inertia_fixed hO hP hp hl hU (div_ne_zero y0 yn) fx
  rw [map_div₀, vy, div_one] at hk'
  have l0 : (l : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  have L1 := valuation_prime_lt_one_of_Ctr hO hl
  have L0 : O.valuation (l : Qb) ≠ 0 := (Valuation.ne_zero_iff _).2 l0
  set y₂ := y₁ / (l : Qb) ^ k with hy₂
  have hy2 : ∀ h ∈ H, h y₂ = zp ζ (b h) * y₂ := fun h hh => by
    rw [hy₂, map_div₀, hy₁ h hh, map_zpow₀, map_natCast, mul_div_assoc]
  have v2 : O.valuation (y₂ ^ l) = 1 := by
    rw [map_pow, hy₂, map_div₀, hk', map_zpow₀, div_self (zpow_ne_zero _ L0), one_pow]
  obtain ⟨n, n0, nl, hv⟩ := res_pow hp L1 v2
  refine ⟨n, y₂ ^ n, nl, fun h hh => ?_, ?_⟩
  · rw [map_pow, hy2 h hh, mul_pow, zp_natCast_mul_eq_pow hζ]
  · have e : (y₂ ^ n) ^ l = (y₂ ^ l) ^ n := pow_right_comm _ _ _
    have hf : ∀ g ∈ Ine P, g ((y₂ ^ l) ^ n - 1) = (y₂ ^ l) ^ n - 1 := fun g hg => by
      rw [map_sub, map_pow, map_pow, hy2 g (HI hg), mul_pow, zmodPow_pow_eq_one hζ, one_mul, map_one]
    rw [e, map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 L0)).2 (hU _ hf hv)

omit [Fact l.Prime] in
theorem conj_mem_inertia_of_mem_decomposition₄ {i δ : G} (hi : i ∈ Ine P) (hδ : δ ∈ Dec P) : δ⁻¹ * i * δ ∈ Ine P := fun x => by
  have a := Ideal.smul_mem_pointwise_smul δ⁻¹ _ P (hi (δ • x))
  rw [show δ⁻¹ • P = P from inv_mem hδ, smul_sub, inv_smul_smul, ← mul_smul, ← mul_smul] at a
  exact a

theorem stable (hl2 : l ≠ 2) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {D : Subgroup G} (DD : D ≤ Dec P) (ID : Ine P ≤ D)
    (R : G → GL (Fin 2) (ZMod l)) (Rv : ∀ a ∈ D, ∀ b ∈ D, (R (a * b)).val = (R a).val * (R b).val)
    (ebm : ∀ x ∈ D, ∀ y ∈ D, eb l (x * y) = eb l x * eb l y)
    (hI : ∀ g ∈ Ine P, ∃ κ : ℕ, (R g).val = !![eb l g, (κ : ZMod l); 0, 1]) : ∀ g ∈ D, (R g).val 1 0 = 0 := by
  intro δ hδ
  obtain ⟨u, hu⟩ := EllipticTateModule.BigImagePersistence.unitsToZMod_surjective (-1 : (ZMod l)ˣ)
  obtain ⟨i₀, hi₀, e₀⟩ := EllipticTateModule.ine.2.1 l P hP hl u
  have eb₀ : eb l i₀ = -1 := by simp [eb, e₀, hu]
  have hi := conj_mem_inertia_of_mem_decomposition₄ hi₀ (DD hδ)
  set i := δ⁻¹ * i₀ * δ with hi'
  have e : i₀ * δ = δ * i := by simp [hi', mul_assoc]
  have ee := congrArg (eb l) e
  rw [ebm _ (ID hi₀) _ hδ, ebm _ hδ _ (ID hi), mul_comm] at ee
  have e' : eb l i = -1 := by
    rw [← eb₀]; exact (mul_left_cancel₀ (Units.ne_zero _) ee).symm
  obtain ⟨κ₀, m₀⟩ := hI i₀ hi₀
  obtain ⟨κ, m⟩ := hI i hi
  have E := congrArg (fun g => (R g).val 1 0) e
  simp only [Rv _ (ID hi₀) _ hδ, Rv _ hδ _ (ID hi), m₀, m, e', Matrix.mul_apply, Fin.sum_univ_two] at E
  simp at E
  have h2 : (2 : ZMod l) ≠ 0 := fun h => hl2 (by
    have := (ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast h)
    exact ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this))
  have : (2 : ZMod l) * (R δ).val 1 0 = 0 := by linear_combination E
  exact (mul_eq_zero.1 this).resolve_left h2
end Y
open Y

theorem kill : Kill := kill'

theorem shP (k : Kill) : ShP := by
  intro l _ F l5 hF hUF
  have hp : l.Prime := Fact.out
  obtain ⟨N, fN, uN, kN⟩ := k l (l - 1) F hp (by omega) hF
  refine ⟨N, fN, uN, fun r P K hP hl hfz hdet hFK hKN hpeu => ?_⟩
  obtain ⟨X, ζ, y, hζ, yv, hI⟩ := hpeu
  obtain ⟨hr, N₁, hN₁, ht⟩ := hfz
  have IL : Ine P ≤ loc F P := fun i hi => ⟨Ine_le_Dec P hi, hUF P hP hl hi⟩
  set R : G → GL (Fin 2) (ZMod l) := fun g => X * r g * X⁻¹ with hR
  have Rm : ∀ a ∈ loc F P, ∀ b ∈ loc F P, R (a * b) = R a * R b := fun a ha b hb => by
    simp only [hR, hr a ha b hb]; group
  have Rv : ∀ a ∈ loc F P, ∀ b ∈ loc F P, (R (a * b)).val = (R a).val * (R b).val := fun a ha b hb => by
    rw [Rm a ha b hb, Units.val_mul]
  have R1 : ∀ g ∈ loc F P ⊓ Gal N₁, R g = 1 := fun g hg => by simp [hR, ht g hg]
  have Rdet : ∀ g ∈ loc F P, ((R g).val).det = eb l g := fun g hg => by
    rw [← hdet g hg]
    simp only [hR, Units.val_mul]
    exact Matrix.det_units_conj X (r g).val
  have ebm : ∀ x ∈ loc F P, ∀ y ∈ loc F P, eb l (x * y) = eb l x * eb l y := fun x hx y hy => by
    rw [← Rdet _ (mul_mem hx hy), ← Rdet x hx, ← Rdet y hy, Rv x hx y hy, Matrix.det_mul]
  have h10 := stable (D := loc F P) (by omega) hP hl (fun g hg => hg.1) IL R Rv ebm fun g hg => by
    obtain ⟨κ, -, e⟩ := hI g hg
    exact ⟨κ, e⟩
  have Rd : ∀ g ∈ loc F P, (R g).val 0 0 * (R g).val 1 1 = eb l g := fun g hg => by
    rw [← Rdet g hg, Matrix.det_fin_two, h10 g hg, mul_zero, sub_zero]
  have eb0 : ∀ g, eb l g ≠ 0 := fun g => Units.ne_zero _
  have l1 : (1 : G) ∈ loc F P := one_mem _
  have ReciprocityTheoremAssembly : R 1 = 1 := R1 1 (one_mem _)
  set m : G → ZMod l := fun g => (R g).val 1 1 with hm
  set a : G → ZMod l := fun g => (R g).val 0 0 with ha
  set b : G → ZMod l := fun g => (R g).val 0 1 with hb
  have mm : ∀ x ∈ loc F P, ∀ y ∈ loc F P, m (x * y) = m x * m y := fun x hx y hy => by
    simp only [hm, Rv x hx y hy]; exact e11 (h10 x hx)
  have bb : ∀ x ∈ loc F P, ∀ y ∈ loc F P, b (x * y) = a x * b y + b x * m y := fun x hx y hy => by
    simp only [hb, ha, hm, Rv x hx y hy]; exact e01 _ _
  have am : ∀ g ∈ loc F P, a g * m g = eb l g := Rd
  have m0 : ∀ g ∈ loc F P, m g ≠ 0 := fun g hg h => eb0 g (by rw [← am g hg, h, mul_zero])
  have m1 : m 1 = 1 := by simp [hm, ReciprocityTheoremAssembly]
  have mI : ∀ g ∈ Ine P, m g = 1 := fun g hg => by
    obtain ⟨κ, -, e⟩ := hI g hg
    simp only [hm]
    rw [e]; simp
  let χ : G → (ZMod l)ˣ := fun g => if h : m g = 0 then 1 else Units.mk0 (m g) h
  have χv : ∀ g ∈ loc F P, ((χ g : (ZMod l)ˣ) : ZMod l) = m g := fun g hg => by simp [χ, m0 g hg]
  have kM : ∀ g ∈ loc F P ⊓ Gal N, m g = 1 := fun g hg => by
    have := kN P hP hl (ZMod l)ˣ χ
      ⟨fun x hx y hy => Units.ext (by rw [Units.val_mul, χv _ (mul_mem hx hy), χv x hx, χv y hy, mm x hx y hy]), N₁, hN₁,
        fun g hg => Units.ext (by rw [χv g (Subgroup.mem_inf.1 hg).1]; simp [hm, R1 g hg])⟩
      (fun g hg => Units.ext (by
        rw [χv g (IL (Subgroup.mem_inf.1 hg).1), mI g (Subgroup.mem_inf.1 hg).1]; rfl))
      (fun g _ => ZMod.units_pow_card_sub_one_eq_one l _) g hg
    rw [← χv g (Subgroup.mem_inf.1 hg).1, this]; rfl
  let H : Subgroup G :=
    { carrier := {g | g ∈ loc F P ∧ m g = 1}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by rw [mm x hx.1 y hy.1, hx.2, hy.2, one_mul]⟩
      one_mem' := ⟨l1, m1⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by
        have := mm x⁻¹ (inv_mem hx.1) x hx.1
        rwa [inv_mul_cancel, m1, hx.2, mul_one, eq_comm] at this⟩ }
  have HI : Ine P ≤ H := fun i hi => ⟨IL hi, mI i hi⟩
  have aH : ∀ g ∈ H, a g = eb l g := fun g hg => by rw [← am g hg.1, hg.2, mul_one]
  have hbc : ∀ g ∈ H, ∀ h ∈ H, b (g * h) = b g + eb l g * b h := fun g hg h hh => by
    rw [bb g hg.1 h hh.1, hh.2, aH g hg, mul_one, add_comm]
  have hk : ∀ g ∈ H ⊓ Gal N₁, b g = 0 := fun g hg => by
    have : R g = 1 := R1 g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1.1, (Subgroup.mem_inf.1 hg).2⟩)
    simp [hb, this]
  have u := unr
  obtain ⟨O, hO⟩ := u.1 P hP
  obtain ⟨uU, -, uV⟩ := u.2.1 P O hP hO
  obtain ⟨n, w, nl, hy, hv⟩ := cls (b := b) hO hP hl HI (uV l hp hl) hζ.pow_eq_one hN₁ hbc hk (yv O hO) fun i hi => by
    obtain ⟨κ, e1, e2⟩ := hI i hi
    refine ⟨κ, e1, ?_⟩
    simp only [hb]
    rw [e2]; simp
  have n0 : (n : ZMod l) ≠ 0 := fun h => nl ((ZMod.natCast_eq_zero_iff _ _).1 h)
  let D : GL (Fin 2) (ZMod l) := ⟨!![(n : ZMod l), 0; 0, 1], !![(n : ZMod l)⁻¹, 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [n0], by ext i j; fin_cases i <;> fin_cases j <;> simp [n0]⟩
  have inH : ∀ g ∈ loc K P, g ∈ H := fun g hg => by
    have hg' : g ∈ loc F P := ⟨hg.1, mem_Gal.2 fun x hx => mem_Gal.1 hg.2 x (hFK hx)⟩
    exact ⟨hg', kM g (Subgroup.mem_inf.2 ⟨hg', hKN hg⟩)⟩
  refine ⟨D * X, ζ, w, hζ, fun g hg => ?_, fun O' hO' => ?_, fun g hg => ⟨((n : ZMod l) * b g).val, hy g (inH g hg), ?_⟩⟩
  · rw [map_pow, hy g (inH g hg), mul_pow, zmodPow_pow_eq_one hζ.pow_eq_one, one_mul]
  · rw [uU O' hO']; exact (ValuationSubring.valuation_le_one_iff O _).1 hv
  · have gH := inH g hg
    have e : D * X * r g * (D * X)⁻¹ = D * R g * D⁻¹ := by simp only [hR]; group
    have hv' : (R g).val = !![eb l g, b g; 0, 1] := by
      rw [Matrix.eta_fin_two (R g).val]
      have e1 := aH g gH
      have e2 := gH.2
      have e3 := h10 g gH.1
      simp only [ha, hm] at e1 e2
      rw [e1, e2, e3]
    rw [e, Units.val_mul, Units.val_mul, hv', ZMod.natCast_zmod_val]
    show !![(n : ZMod l), 0; 0, 1] * _ * !![(n : ZMod l)⁻¹, 0; 0, 1] = _
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
end TotallyRealModularity.P
