import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FunctionFieldStatements
import Gln.Functoriality.SmallRank.Statements.CMFields.EllipticCurveModularityClassical
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas
structure LegendreModel {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) (σ : K →+* Qb) (e : Fin 3 → Qb)
    (V : VariableChange Qb) (k : Fld) : Prop where
  fd : FiniteDimensional ℚ k
  img : ∀ x, σ x ∈ k
  roots : ∀ i, e i ∈ k
  dst : DistinctRoots e
  eq : V • W.map σ = lg e
  ovr : IsEllipticCurveOver k (lg e)
def TateModuleTraceDetCharacters : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic]
  (σ : K →+* Qb) (e : Fin 3 → Qb) (V : VariableChange Qb) (k : Fld), TwoChars W → LegendreModel W σ e V k →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ k ≤ N ∧ ∀ (l : ℕ) [Fact l.Prime], SplC l N → 5 < l →
    ∀ (e' : ℕ → Fin 2 → Pt (lg e)) (ρ : Rep 2 ℤ_[l]), Tate k (lg e) e' ρ →
    ∃ ν ν' : G → ℤ_[l]ˣ, IsContinuousPadicChar (Gal k) ν ∧ IsContinuousPadicChar (Gal k) ν' ∧
      (∀ g ∈ Gal k, (ρ g).val.trace = (ν g : ℤ_[l]) + ν' g ∧ (ρ g).val.det = (ν g : ℤ_[l]) * ν' g) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
        ((∀ g ∈ Ine P ⊓ Gal k, ν g = 1 ∧ ν' g = ez l g) ∨ (∀ g ∈ Ine P ⊓ Gal k, ν g = ez l g ∧ ν' g = 1)) ∧
        (∃ P' : Ideal Zb, P'.IsMaximal ∧ (l : Zb) ∈ P' ∧ ∀ g ∈ Ine P' ⊓ Gal k, ν g = ez l g) ∧
        ∃ P' : Ideal Zb, P'.IsMaximal ∧ (l : Zb) ∈ P' ∧ ∀ g ∈ Ine P' ⊓ Gal k, ν g = 1
def StableSaturatedLineExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup G) (ρ : Rep 2 ℤ_[l]) (ν ν' : G → ℤ_[l]ˣ), IsHom H ρ →
  IsHom H ν → IsHom H ν' → (∀ g ∈ H, (ρ g).val.trace = (ν g : ℤ_[l]) + ν' g ∧ (ρ g).val.det = (ν g : ℤ_[l]) * ν' g) →
  (∃ g ∈ H, ν g ≠ ν' g) → ∃ X : GL (Fin 2) ℤ_[l], ∃ χ ∈ ({ν, ν'} : Set (G → ℤ_[l]ˣ)), ∀ g ∈ H,
    (X * ρ g * X⁻¹).val 1 0 = 0 ∧ (X * ρ g * X⁻¹).val 0 0 = χ g
def StableLineFiniteLevels : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (e : Fin 3 → Qb) (e' : ℕ → Fin 2 → Pt (lg e)) (ρ : Rep 2 ℤ_[l])
  (X : GL (Fin 2) ℤ_[l]) (χ : G → ℤ_[l]ˣ), l ≠ 2 → IsEllipticCurveOver k (lg e) → Tate k (lg e) e' ρ →
  (∀ g ∈ Gal k, (X * ρ g * X⁻¹).val 1 0 = 0 ∧ (X * ρ g * X⁻¹).val 0 0 = χ g) →
  ∃ L : ℕ → Finset (Pt (lg e)), ∀ n, (L n).card = l ^ n ∧ Sub (L n) ∧ (∀ T ∈ L n, l ^ n • T = 0) ∧
    (∀ T, T ∈ L n ↔ ∃ S ∈ L (n + 1), T = l • S) ∧ (∀ g ∈ Gal k, ∀ T ∈ L n, act (lg e) g T ∈ L n) ∧
    ∀ g ∈ Gal k, χ g = 1 → ∀ T ∈ L n, act (lg e) g T = T
def GPlace : Prop := ∀ (k : Fld) (e : Fin 3 → Qb) (N : Fld), FiniteDimensional ℚ N → IsEllipticCurveOver k (lg e) → (∀ i, e i ∈ k) →
  DistinctRoots e → k ≤ N → ∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime), b < l ∧ SplC l N ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    Dec P ≤ Gal k ∧ normOfPlaceUnder k P = l ∧ ∀ O : ValuationSubring Qb, IsValuationRingOf O P → GoodOrdinaryReductionAt l O e
def GalLineOf : Prop := TateModuleTraceDetCharacters → StableSaturatedLineExists → StableLineFiniteLevels → GPlace → GalLine
end ModularityOverCMFields.CurveReductionLemmas
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.HeckeCharacterOnInertia
variable {l : ℕ} [Fact l.Prime]

def cz (x : ℤ_[l]) : Ql l := ((zO l x : Ol l) : Ql l)

theorem padicIntCoe_add (x y : ℤ_[l]) : cz (x + y) = cz x + cz y := by simp [cz]
theorem cz_map_sub (x y : ℤ_[l]) : cz (x - y) = cz x - cz y := by simp [cz]
theorem padicIntCoe_mul (x y : ℤ_[l]) : cz (x * y) = cz x * cz y := by simp [cz]
theorem padicIntCoe_one : cz (1 : ℤ_[l]) = 1 := by simp [cz]
theorem padicIntCoe_eq_algebraMap (x : ℤ_[l]) : cz x = algebraMap ℚ_[l] (Ql l) (x : ℚ_[l]) := rfl
theorem padicIntCoe_injective : Function.Injective (cz : ℤ_[l] → Ql l) := fun x y h => by
  rw [padicIntCoe_eq_algebraMap, padicIntCoe_eq_algebraMap] at h
  exact Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective h)
theorem padicIntCoe_zero : cz (0 : ℤ_[l]) = 0 := by simp [cz]

theorem of_quot {A B : ℤ_[l]} {t : Ol l} (hB : B ≠ 0) (h : (t : Ql l) * cz B = cz A) : ∃ z : ℤ_[l], cz z = t := by
  have e : (t : Ql l) = algebraMap ℚ_[l] (Ql l) ((A : ℚ_[l]) / B) := by
    have b0 : cz B ≠ 0 := fun c => hB (padicIntCoe_injective (c.trans padicIntCoe_zero.symm))
    rw [map_div₀, ← padicIntCoe_eq_algebraMap, ← padicIntCoe_eq_algebraMap, eq_div_iff b0, h]
  have n : ‖((A : ℚ_[l]) / B)‖ ≤ 1 := by
    have t1 : ‖(t : Ql l)‖₊ ≤ 1 := t.2
    rw [e, ← NNReal.coe_le_coe, coe_nnnorm, norm_algebraMap'] at t1
    simpa using t1
  exact ⟨⟨_, n⟩, e.symm⟩

theorem isHom_cyclotomicCharacter (H : Subgroup G) : IsHom H (ez l) := fun a _ b _ => by
  simp only [ez]
  exact map_mul (cyclotomicCharacter Qb l) _ _

theorem cz_mul_cz_inv_eq_one (x : ℤ_[l]ˣ) : cz (x : ℤ_[l]) * cz ((x⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) = 1 := by
  rw [← padicIntCoe_mul, Units.mul_inv, padicIntCoe_one]

theorem conj_inv {A : Type} [CommGroup A] {Gk : Subgroup G} {φ : G → A} (h : IsHom Gk φ) {g x : G} (hg : g ∈ Gk) (hx : x ∈ Gk) :
    φ (g⁻¹ * x * g) = φ x := by
  have i := Gk.inv_mem hg
  have e : φ 1 = 1 := by
    have := h 1 Gk.one_mem 1 Gk.one_mem
    simpa using this
  have e2 : φ g⁻¹ * φ g = 1 := by rw [← h _ i _ hg, inv_mul_cancel, e]
  rw [h _ (Gk.mul_mem i hx) _ hg, h _ i _ hx, mul_comm (φ g⁻¹), mul_assoc, e2, mul_one]

theorem desc {H : Subgroup G} {ρ : Rep 2 ℤ_[l]} {θ : G → (Ol l)ˣ} (hθ : IsHom H θ)
    (htr : ∀ h ∈ H, cz (ρ h).val.trace = ((θ h : Ol l) : Ql l) + cz (ez l h : ℤ_[l]) * (((θ h)⁻¹ : (Ol l)ˣ) : Ol l))
    {g₀ : G} (hg : g₀ ∈ H) (h0 : ((θ g₀ : Ol l) : Ql l) = cz (ez l g₀ : ℤ_[l])) (h1 : ez l g₀ ≠ 1) :
    ∃ t : G → ℤ_[l]ˣ, ∀ h ∈ H, cz (t h : ℤ_[l]) = ((θ h : Ol l) : Ql l) := by
  have key : ∀ h ∈ H, ∃ z : ℤ_[l], cz z = ((θ h : Ol l) : Ql l) := fun h hh => by
    have B0 : (ez l g₀ : ℤ_[l]) - 1 ≠ 0 := fun c => h1 (Units.ext (sub_eq_zero.1 c))
    refine of_quot (A := (ρ (h * g₀)).val.trace - (ρ h).val.trace) B0 ?_
    have e1 := htr _ (H.mul_mem hh hg)
    have e2 := htr h hh
    rw [cz_map_sub, cz_map_sub, e1, e2, hθ h hh g₀ hg, isHom_cyclotomicCharacter H h hh g₀ hg]
    have u0 : ((θ g₀ : Ol l) : Ql l) * (((θ g₀)⁻¹ : (Ol l)ˣ) : Ol l) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
    simp only [mul_inv, Units.val_mul, MulMemClass.coe_mul, Units.val_mul, padicIntCoe_mul, padicIntCoe_one]
    rw [h0] at u0 ⊢
    linear_combination (-cz (ez l h : ℤ_[l]) * (((θ h)⁻¹ : (Ol l)ˣ) : Ol l)) * u0
  choose! z hz using key
  have hz1 : ∀ h ∈ H, z h * z h⁻¹ = 1 := fun h hh => padicIntCoe_injective (by
    rw [padicIntCoe_mul, hz h hh, hz _ (H.inv_mem hh), padicIntCoe_one, ← MulMemClass.coe_mul, ← Units.val_mul, ← hθ h hh _ (H.inv_mem hh)]
    have : θ 1 = 1 := by
      have := hθ 1 H.one_mem 1 H.one_mem
      simpa using this
    rw [mul_inv_cancel, this]; rfl)
  refine ⟨fun h => if hh : h ∈ H then ⟨z h, z h⁻¹, hz1 h hh, by rw [mul_comm]; exact hz1 h hh⟩ else 1, fun h hh => ?_⟩
  simp only [dif_pos hh]
  exact hz h hh

section core
variable {H Gk : Subgroup G} {ρ : Rep 2 ℤ_[l]} (X : GL (Fin 2) ℤ_[l])

def cj (ρ : Rep 2 ℤ_[l]) (g : G) : GL (Fin 2) ℤ_[l] := X * ρ g * X⁻¹

theorem isHom_conj_rep (h : IsHom Gk ρ) : IsHom Gk (cj X ρ) := fun a ha b hb => by
  simp only [cj, h a ha b hb]; group

theorem conj_rep_one (h : IsHom Gk ρ) : cj X ρ 1 = 1 := by
  have := isHom_conj_rep X h 1 Gk.one_mem 1 Gk.one_mem
  simpa using this

theorem trace_conj_rep₂ (g : G) : (cj X ρ g).val.trace = (ρ g).val.trace := by
  simp only [cj, Units.val_mul]; exact Matrix.trace_units_conj X _

theorem det_conj_rep₂ (g : G) : (cj X ρ g).val.det = (ρ g).val.det := by
  simp only [cj, Units.val_mul]; exact Matrix.det_units_conj X _

theorem tr2 (M : Matrix (Fin 2) (Fin 2) ℤ_[l]) : M.trace = M 0 0 + M 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

theorem dvd_conj_rep_sub_one {n : ℤ_[l]} {g : G} (h : ∀ i j, n ∣ ((ρ g).val - 1) i j) (i j) : n ∣ ((cj X ρ g).val - 1) i j := by
  choose f hf using h
  have e : (cj X ρ g).val - 1 = n • (X.val * Matrix.of f * (X⁻¹).val) := by
    have e1 : (ρ g).val = 1 + n • Matrix.of f := by
      ext a b
      have := hf a b
      simp only [Matrix.sub_apply] at this
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [← this]; ring
    have e2 : X.val * (X⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    simp only [cj, Units.val_mul, e1]
    rw [mul_add, add_mul, mul_one, e2, Matrix.mul_smul, Matrix.smul_mul]
    abel
  rw [e]
  exact ⟨_, rfl⟩

theorem up_mul {A B : Matrix (Fin 2) (Fin 2) ℤ_[l]} (h : A 1 0 = 0) : (A * B) 1 1 = A 1 1 * B 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, h]
theorem mul_apply_zero_zero_of_upperTriangular {A B : Matrix (Fin 2) (Fin 2) ℤ_[l]} (h : B 1 0 = 0) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, h]

def d0 (Gk : Subgroup G) (M : G → GL (Fin 2) ℤ_[l]) (h1 : ∀ g ∈ Gk, (M g).val 1 0 = 0)
    (hm : IsHom Gk M) (e1 : M 1 = 1) (g : G) : ℤ_[l]ˣ :=
  if hg : g ∈ Gk then
    ⟨(M g).val 0 0, (M g⁻¹).val 0 0, by
      have := hm g hg _ (Gk.inv_mem hg)
      rw [mul_inv_cancel, e1] at this
      rw [← mul_apply_zero_zero_of_upperTriangular (h1 _ (Gk.inv_mem hg)), ← Units.val_mul, ← this]; rfl, by
      have := hm _ (Gk.inv_mem hg) g hg
      rw [inv_mul_cancel, e1] at this
      rw [← mul_apply_zero_zero_of_upperTriangular (h1 _ hg), ← Units.val_mul, ← this]; rfl⟩ else 1

def d1 (Gk : Subgroup G) (M : G → GL (Fin 2) ℤ_[l]) (h1 : ∀ g ∈ Gk, (M g).val 1 0 = 0)
    (hm : IsHom Gk M) (e1 : M 1 = 1) (g : G) : ℤ_[l]ˣ :=
  if hg : g ∈ Gk then
    ⟨(M g).val 1 1, (M g⁻¹).val 1 1, by
      have := hm g hg _ (Gk.inv_mem hg)
      rw [mul_inv_cancel, e1] at this
      rw [← up_mul (h1 _ hg), ← Units.val_mul, ← this]; rfl, by
      have := hm _ (Gk.inv_mem hg) g hg
      rw [inv_mul_cancel, e1] at this
      rw [← up_mul (h1 _ (Gk.inv_mem hg)), ← Units.val_mul, ← this]; rfl⟩ else 1

theorem d0_val {M : G → GL (Fin 2) ℤ_[l]} {h1 hm e1} {g : G} (hg : g ∈ Gk) :
    (d0 Gk M h1 hm e1 g : ℤ_[l]) = (M g).val 0 0 := by simp [d0, hg]
theorem d1_val {M : G → GL (Fin 2) ℤ_[l]} {h1 hm e1} {g : G} (hg : g ∈ Gk) :
    (d1 Gk M h1 hm e1 g : ℤ_[l]) = (M g).val 1 1 := by simp [d1, hg]

theorem d0_hom {M : G → GL (Fin 2) ℤ_[l]} {h1 hm e1} : IsHom Gk (d0 Gk M h1 hm e1) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, d0_val (Gk.mul_mem ha hb), d0_val ha, d0_val hb, hm a ha b hb, Units.val_mul, mul_apply_zero_zero_of_upperTriangular (h1 _ hb)])
theorem d1_hom {M : G → GL (Fin 2) ℤ_[l]} {h1 hm e1} : IsHom Gk (d1 Gk M h1 hm e1) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, d1_val (Gk.mul_mem ha hb), d1_val ha, d1_val hb, hm a ha b hb, Units.val_mul, up_mul (h1 _ ha)])

end core

theorem core (hL : ModularityOverCMFields.CurveReductionLemmas.StableSaturatedLineExists) {H Gk : Subgroup G} (hHk : H ≤ Gk) (hn : ∀ g ∈ Gk, ∀ h ∈ H, g⁻¹ * h * g ∈ H)
    {ρ : Rep 2 ℤ_[l]} (hρ : IsHom Gk ρ) (hdet : ∀ g ∈ Gk, (ρ g).val.det = ez l g)
    (hc : ∀ n : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gk ⊓ Gal N, ∀ i j, (l : ℤ_[l]) ^ n ∣ ((ρ g).val - 1) i j)
    {θ : G → (Ol l)ˣ} (hθ : IsHom Gk θ)
    (htr : ∀ h ∈ H, cz (ρ h).val.trace = ((θ h : Ol l) : Ql l) + cz (ez l h : ℤ_[l]) * (((θ h)⁻¹ : (Ol l)ˣ) : Ol l))
    {g₀ : G} (hg : g₀ ∈ H) (h0 : ((θ g₀ : Ol l) : Ql l) = cz (ez l g₀ : ℤ_[l])) (h1 : ez l g₀ ≠ 1) :
    ∃ ν ν' : G → ℤ_[l]ˣ, IsContinuousPadicChar Gk ν ∧ IsContinuousPadicChar Gk ν' ∧
      (∀ g ∈ Gk, (ρ g).val.trace = (ν g : ℤ_[l]) + ν' g ∧ (ρ g).val.det = (ν g : ℤ_[l]) * ν' g) ∧
      ((∀ h ∈ H, cz (ν h : ℤ_[l]) = ((θ h : Ol l) : Ql l)) ∨ ∀ h ∈ H, cz (ν' h : ℤ_[l]) = ((θ h : Ol l) : Ql l)) := by
  have hθH : IsHom H θ := fun a ha b hb => hθ a (hHk ha) b (hHk hb)
  obtain ⟨t, ht⟩ := desc hθH htr hg h0 h1
  have uinv : ∀ h ∈ H, cz (((t h)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) = (((θ h)⁻¹ : (Ol l)ˣ) : Ol l) := fun h hh => by
    have a := cz_mul_cz_inv_eq_one (t h)
    have b : ((θ h : Ol l) : Ql l) * (((θ h)⁻¹ : (Ol l)ˣ) : Ol l) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
    rw [ht h hh] at a
    have n0 : ((θ h : Ol l) : Ql l) ≠ 0 := left_ne_zero_of_mul_eq_one b
    exact mul_left_cancel₀ n0 (a.trans b.symm)
  let t' : G → ℤ_[l]ˣ := fun g => ez l g * (t g)⁻¹
  have tH : IsHom H t := fun a ha b hb => Units.ext (padicIntCoe_injective (by
    rw [ht _ (H.mul_mem ha hb), hθH a ha b hb, Units.val_mul, Units.val_mul, padicIntCoe_mul, ht a ha, ht b hb]
    simp))
  have t'H : IsHom H t' := fun a ha b hb => by
    simp only [t', tH a ha b hb, isHom_cyclotomicCharacter H a ha b hb, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  have trd : ∀ g ∈ H, (ρ g).val.trace = (t g : ℤ_[l]) + t' g ∧ (ρ g).val.det = (t g : ℤ_[l]) * t' g := fun g hg' => by
    refine ⟨padicIntCoe_injective ?_, ?_⟩
    · rw [htr g hg', padicIntCoe_add, ht g hg']
      simp only [t', Units.val_mul, padicIntCoe_mul, uinv g hg']
    · rw [hdet g (hHk hg')]
      simp only [t']
      rw [← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one]
  have ne : t g₀ ≠ t' g₀ := fun e => h1 (by
    have a : t g₀ = ez l g₀ := Units.ext (padicIntCoe_injective ((ht _ hg).trans h0))
    simp only [t', a, mul_inv_cancel] at e
    exact e)
  obtain ⟨X, χ, hχ, hX⟩ := hL l H ρ t t' (fun a ha b hb => hρ a (hHk ha) b (hHk hb)) tH t'H trd ⟨g₀, hg, ne⟩
  have tci : ∀ g ∈ Gk, ∀ h ∈ H, t (g⁻¹ * h * g) = t h := fun g hgk h hh => Units.ext (padicIntCoe_injective (by
    rw [ht _ (hn g hgk h hh), ht h hh, conj_inv hθ hgk (hHk hh)]))
  have ci : ∀ g ∈ Gk, ∀ h ∈ H, χ (g⁻¹ * h * g) = χ h := fun g hgk h hh => by
    rcases hχ with rfl | hχ
    · exact tci g hgk h hh
    · rw [Set.mem_singleton_iff] at hχ
      subst hχ
      simp only [t']
      rw [tci g hgk h hh, conj_inv (isHom_cyclotomicCharacter Gk) hgk (hHk hh)]
  let M := cj X ρ
  have hM : IsHom Gk M := isHom_conj_rep X hρ
  have e1 : M 1 = 1 := conj_rep_one X hρ
  have m00 : ∀ h ∈ H, (M h).val 0 0 = χ h := fun h hh => (hX h hh).2
  have m10 : ∀ h ∈ H, (M h).val 1 0 = 0 := fun h hh => (hX h hh).1
  have mtr : ∀ g, (M g).val 0 0 + (M g).val 1 1 = (ρ g).val.trace := fun g => by
    rw [← tr2, trace_conj_rep₂]
  have h10 : ∀ g ∈ Gk, (M g).val 1 0 = 0 := fun g hgk => by
    have hh₁ := hn g hgk g₀ hg
    have eq : M g₀ * M g = M g * M (g⁻¹ * g₀ * g) := by
      rw [← hM g₀ (hHk hg) g hgk, ← hM g hgk _ (hHk hh₁)]
      congr 1
      group
    have en := congrArg (fun A : GL (Fin 2) ℤ_[l] => A.val 1 0) eq
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at en
    rw [m10 _ hg, m10 _ hh₁, m00 _ hh₁, ci g hgk _ hg, zero_mul, zero_add, mul_zero, add_zero] at en
    have d : (M g₀).val 1 1 - χ g₀ ≠ 0 := fun c => by
      have e2 := mtr g₀
      rw [m00 _ hg, (trd g₀ hg).1, sub_eq_zero.1 c] at e2
      rcases hχ with rfl | hχ
      · exact ne (Units.ext (by linear_combination e2))
      · rw [Set.mem_singleton_iff] at hχ
        subst hχ
        exact ne (Units.ext (by linear_combination (-1 : ℤ_[l]) * e2))
    have : ((M g₀).val 1 1 - χ g₀) * (M g).val 1 0 = 0 := by rw [sub_mul, en]; ring
    exact (mul_eq_zero.1 this).resolve_left d
  refine ⟨d0 Gk M h10 hM e1, d1 Gk M h10 hM e1, ⟨d0_hom, fun n => ?_⟩, ⟨d1_hom, fun n => ?_⟩, fun g hgk => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨N, fN, hN⟩ := hc n
    refine ⟨N, fN, fun g hg' => ?_⟩
    rw [d0_val hg'.1]
    simpa using dvd_conj_rep_sub_one X (hN g hg') 0 0
  · obtain ⟨N, fN, hN⟩ := hc n
    refine ⟨N, fN, fun g hg' => ?_⟩
    rw [d1_val hg'.1]
    simpa using dvd_conj_rep_sub_one X (hN g hg') 1 1
  · rw [d0_val hgk, d1_val hgk, mtr]
  · rw [d0_val hgk, d1_val hgk, ← det_conj_rep₂ X, Matrix.det_fin_two]
    show (M g).val 0 0 * (M g).val 1 1 - (M g).val 0 1 * (M g).val 1 0 = _
    rw [h10 g hgk, mul_zero, sub_zero]
  · rcases hχ with rfl | hχ
    · left
      intro h hh
      rw [d0_val (hHk hh), m00 h hh, ht h hh]
    · rw [Set.mem_singleton_iff] at hχ
      subst hχ
      right
      intro h hh
      have e2 := mtr h
      rw [m00 h hh, (trd h hh).1] at e2
      rw [d1_val (hHk hh), show (M h).val 1 1 = (t h : ℤ_[l]) by linear_combination e2, ht h hh]

end ModularityOverCMFields.HeckeCharacterOnInertia
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical Matrix
noncomputable section
namespace ModularityOverCMFields.TateModuleLineLevels
variable {R : Type} [CommRing R] [IsDomain R]

theorem exY (a b c d α β : R) (ht : a + d = α + β) (hd : a * d - b * c = α * β) (hne : α ≠ β) :
    ∃ p q r s : R, p * s - q * r ≠ 0 ∧ a * p + b * r = α * p ∧ c * p + d * r = α * r ∧
      a * q + b * s = β * q ∧ c * q + d * s = β * s := by
  have hne' : α - β ≠ 0 := sub_ne_zero.2 hne
  by_cases hb : b = 0
  · subst hb
    by_cases hc : c = 0
    · subst hc
      have h : (a - α) * (a - β) = 0 := by linear_combination a * ht - hd
      rcases mul_eq_zero.1 h with h | h
      · have ha : a = α := sub_eq_zero.1 h
        subst ha
        have hd' : d = β := by linear_combination ht
        subst hd'
        exact ⟨1, 0, 0, 1, by simp, by ring, by ring, by ring, by ring⟩
      · have ha : a = β := sub_eq_zero.1 h
        subst ha
        have hd' : d = α := by linear_combination ht
        subst hd'
        exact ⟨0, 1, 1, 0, by simp, by ring, by ring, by ring, by ring⟩
    · refine ⟨α - d, β - d, c, c, ?_, ?_, by ring, ?_, by ring⟩
      · have : (α - d) * c - (β - d) * c = c * (α - β) := by ring
        rw [this]; exact mul_ne_zero hc hne'
      · linear_combination α * ht - hd
      · linear_combination β * ht - hd
  · refine ⟨b, b, α - a, β - a, ?_, by ring, ?_, by ring, ?_⟩
    · have : b * (β - a) - b * (α - a) = -(b * (α - β)) := by ring
      rw [this]; exact neg_ne_zero.2 (mul_ne_zero hb hne')
    · linear_combination α * ht - hd
    · linear_combination β * ht - hd

theorem back {Y B : Matrix (Fin 2) (Fin 2) R} (hD : Y.det ≠ 0) {x : Fin 2 → R} {c : R}
    (h : (Y.adjugate * B * Y) *ᵥ x = (Y.det * c) • x) : B *ᵥ (Y *ᵥ x) = c • (Y *ᵥ x) := by
  have h1 := congrArg (fun z => Y *ᵥ z) h
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
  have h2 : Y * (Y.adjugate * B * Y) = Y.det • (B * Y) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul]
  rw [h2, Matrix.smul_mulVec] at h1
  funext i
  have h3 := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at h3
  simp only [Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
  exact mul_left_cancel₀ hD (by rw [h3]; ring)

theorem ne_of_det {Y : Matrix (Fin 2) (Fin 2) R} (hD : Y.det ≠ 0) {x : Fin 2 → R} (hx : x ≠ 0) :
    Y *ᵥ x ≠ 0 := by
  intro h
  have h1 := congrArg (fun z => Y.adjugate *ᵥ z) h
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h1
  exact hx ((smul_eq_zero.1 h1).resolve_left hD)

theorem eigen (H : Subgroup G) (B : G → Matrix (Fin 2) (Fin 2) R) (n n' : G → R)
    (hB : ∀ a ∈ H, ∀ b ∈ H, B (a * b) = B a * B b) (hn : ∀ a ∈ H, ∀ b ∈ H, n (a * b) = n a * n b)
    (hn' : ∀ a ∈ H, ∀ b ∈ H, n' (a * b) = n' a * n' b)
    (htr : ∀ g ∈ H, (B g).trace = n g + n' g) (hdet : ∀ g ∈ H, (B g).det = n g * n' g)
    {g₀ : G} (hg₀ : g₀ ∈ H) (hne : n g₀ ≠ n' g₀) :
    ∃ v : Fin 2 → R, v ≠ 0 ∧ ((∀ g ∈ H, B g *ᵥ v = n g • v) ∨ (∀ g ∈ H, B g *ᵥ v = n' g • v)) := by
  have t0 := htr g₀ hg₀
  have d0 := hdet g₀ hg₀
  rw [Matrix.trace_fin_two] at t0
  rw [Matrix.det_fin_two] at d0
  obtain ⟨p, q, r, s, hD, e1, e2, e3, e4⟩ := exY _ _ _ _ _ _ t0 d0 hne
  set Y : Matrix (Fin 2) (Fin 2) R := !![p, q; r, s] with hYd
  have hdY : Y.det ≠ 0 := by rw [Matrix.det_fin_two_of]; exact hD
  have hAY : B g₀ * Y = Y * !![n g₀, 0; 0, n' g₀] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hYd, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination e1 | linear_combination e2 | linear_combination e3 | linear_combination e4
  set D := Y.det with hDd
  let C : G → Matrix (Fin 2) (Fin 2) R := fun g => Y.adjugate * B g * Y
  have hCm : ∀ a ∈ H, ∀ b ∈ H, C a * C b = D • C (a * b) := fun a ha b hb => by
    have : Y * Y.adjugate = D • 1 := Matrix.mul_adjugate Y
    simp only [C]
    rw [hB a ha b hb]
    calc Y.adjugate * B a * Y * (Y.adjugate * B b * Y)
        = Y.adjugate * B a * (Y * Y.adjugate) * B b * Y := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [this]; simp [Matrix.mul_assoc]
  have hC0 : C g₀ = D • !![n g₀, 0; 0, n' g₀] := by
    simp only [C]
    rw [Matrix.mul_assoc, hAY, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hCt : ∀ g ∈ H, (C g).trace = D * (n g + n' g) := fun g hg => by
    simp only [C]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, htr g hg, smul_eq_mul]
  have hps : ∀ g ∈ H, C g 0 0 = D * n g ∧ C g 1 1 = D * n' g := fun g hg => by
    have a1 := hCt g hg
    have a2 := hCt _ (H.mul_mem hg₀ hg)
    have a3 := congrArg Matrix.trace (hCm g₀ hg₀ g hg)
    rw [Matrix.trace_smul, a2, hC0, hn _ hg₀ _ hg, hn' _ hg₀ _ hg] at a3
    rw [Matrix.trace_fin_two] at a1
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at a3
    simp at a3
    have a4 : n g₀ * C g 0 0 + n' g₀ * C g 1 1 = D * (n g₀ * n g + n' g₀ * n' g) :=
      mul_left_cancel₀ hdY (by linear_combination a3)
    have a5 : (n g₀ - n' g₀) * (C g 0 0 - D * n g) = 0 := by linear_combination a4 - n' g₀ * a1
    have a6 : C g 0 0 = D * n g := sub_eq_zero.1 ((mul_eq_zero.1 a5).resolve_left (sub_ne_zero.2 hne))
    exact ⟨a6, by linear_combination a1 - a6⟩
  have hqr : ∀ g ∈ H, ∀ h ∈ H, C g 0 1 * C h 1 0 = 0 := fun g hg h hh => by
    have a1 := congrFun (congrFun (hCm g hg h hh) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at a1
    rw [(hps g hg).1, (hps h hh).1, (hps _ (H.mul_mem hg hh)).1, hn g hg h hh] at a1
    linear_combination a1
  by_cases hr : ∀ g ∈ H, C g 1 0 = 0
  · refine ⟨Y *ᵥ ![1, 0], ne_of_det hdY (by intro h; simpa using congrFun h 0), Or.inl fun g hg => ?_⟩
    refine back hdY ?_
    have e := (hps g hg).1
    have e' := hr g hg
    simp only [C] at e e'
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e, e', hDd]
  · obtain ⟨h, hh, hrh⟩ : ∃ h ∈ H, C h 1 0 ≠ 0 := by
      by_contra hc
      exact hr fun g hg => by_contra fun h' => hc ⟨g, hg, h'⟩
    refine ⟨Y *ᵥ ![0, 1], ne_of_det hdY (by intro h; simpa using congrFun h 1), Or.inr fun g hg => ?_⟩
    refine back hdY ?_
    have e := (hps g hg).2
    have e' := (mul_eq_zero.1 (hqr g hg h hh)).resolve_right hrh
    simp only [C] at e e'
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e, e', hDd]

theorem compl [IsBezout R] {v : Fin 2 → R} (hv : v ≠ 0) :
    ∃ X : GL (Fin 2) R, ∃ c : R, c ≠ 0 ∧ X.val *ᵥ v = c • ![1, 0] := by
  obtain ⟨s, t, hst⟩ := IsBezout.gcd_eq_sum (v 0) (v 1)
  obtain ⟨a, ha⟩ := IsBezout.gcd_dvd_left (v 0) (v 1)
  obtain ⟨b, hb⟩ := IsBezout.gcd_dvd_right (v 0) (v 1)
  set d := IsBezout.gcd (v 0) (v 1)
  have hd : d ≠ 0 := by
    rintro h
    apply hv
    funext i
    fin_cases i
    · simpa [h] using ha
    · simpa [h] using hb
  have h1 : s * a + t * b = 1 := mul_left_cancel₀ hd (by rw [ha, hb] at hst; linear_combination hst)
  refine ⟨⟨!![s, t; -b, a], !![a, -t; b, s], ?_, ?_⟩, d, hd, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination h1 | ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination h1 | ring
  · funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [ha, hb]; linear_combination d * h1
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [ha, hb]; ring

theorem conj (X r : GL (Fin 2) R) {v : Fin 2 → R} {c χ : R} (hc : c ≠ 0)
    (hX : X.val *ᵥ v = c • ![1, 0]) (h : r.val *ᵥ v = χ • v) :
    (X * r * X⁻¹).val 1 0 = 0 ∧ (X * r * X⁻¹).val 0 0 = χ := by
  have e : (X * r * X⁻¹) * X = X * r := inv_mul_cancel_right _ _
  have h1 : (X * r * X⁻¹).val *ᵥ (X.val *ᵥ v) = χ • (X.val *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, e, Units.val_mul, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_smul]
  rw [hX, Matrix.mulVec_smul] at h1
  generalize (X * r * X⁻¹).val = N at h1 ⊢
  have h2 := congrFun h1 0
  have h3 := congrFun h1 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2 h3
  exact ⟨h3.resolve_left hc, mul_left_cancel₀ hc (by linear_combination h2)⟩

end ModularityOverCMFields.TateModuleLineLevels
end
end
