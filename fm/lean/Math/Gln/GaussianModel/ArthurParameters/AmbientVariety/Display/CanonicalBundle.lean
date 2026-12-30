import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Gauge

noncomputable section

namespace ArthurParameters.Ambient.Legs

open RamanujanBound RamanujanBound.Witt Matrix

section
variable {F : Local} {R I : Type} [CommRing R] [Fintype I] [DecidableEq I] {ι κ : F.𝔽 →+* R} {T : Finset I} {A : GL I (Witt ι)}

def volume : GL I (Witt ι) →* Rˣ := GeneralLinearGroup.det.comp (GeneralLinearGroup.map res)

theorem coe_volume : (volume A).1 = (A.1.map res).det := rfl

theorem volume_eq (h : A.1 ∈ ParahoricSubring ι T ∨ A.1 ∈ ParahoricSubring ι Tᶜ) : (volume A).1 = (block (· ∈ T) A).det * (block (· ∉ T) A).det := by
  rw [coe_volume]
  obtain h | h := h
  · convert twoBlockTriangular_det' (A.1.map res) (· ∈ T) h <;> rfl
  · convert twoBlockTriangular_det (A.1.map res) (· ∈ T) fun i a j b => h i (by simpa) j (by simpa) <;> rfl

theorem det_conj {e : ℕ} (s : Step ι κ e) (h : A.1 ∈ ParahoricSubring ι T) : ((s.conj T A).map res).det = (volume A).1 ^ F.p ^ (e + 1) := by
  rw [coe_volume, ← frob_apply (ι := ι), RingHom.map_det, twoBlockTriangular_det _ (· ∈ T) fun i a j b => by simp [Step.conj_apply, a, b],
    twoBlockTriangular_det' (RingHom.mapMatrix _ _) (· ∈ T) fun i a j b => by simp [h i a j b]]
  congr 2 <;> ext i j <;> simp [toSquareBlockProp_def, Step.conj_apply, i.2, j.2]

end

variable {𝔖 : Legs} {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S'] (a : S →ₐ[𝔖.k] S') (h : 𝔖.Gauge S)

theorem volume_map {ι : 𝔖.F.𝔽 →+* S} {κ : 𝔖.F.𝔽 →+* S'} (g : S →+* S') (e : ∀ c, g (ι c) = κ c) (A : GL (Fin 𝔖.N) (Witt ι)) :
    volume (.map (Witt.map g e).toRingHom A) = (volume A).map g.toMonoidHom := Units.ext (g.map_det (A.1.map res)).symm

namespace Gauge

def hodge₀ : 𝔖.Gauge S →* Sˣ := (detMonoidHom.comp inner₀).toHomUnits
def hodge₁ : 𝔖.Gauge S →* Sˣ := (detMonoidHom.comp inner₁).toHomUnits

theorem coe_hodge₀ : (hodge₀ h).1 = (inner₀ h).det := rfl
theorem coe_hodge₁ : (hodge₁ h).1 = (inner₁ h).det := rfl

theorem det_outer₀ : (outer₀ h).det = ((hodge₀ h)⁻¹ * volume (lin₀ h)).1 := (Units.eq_inv_mul_iff_mul_eq _).2 (volume_eq (.inr h.1.1.2)).symm
theorem det_outer₁ : (outer₁ h).det = ((hodge₁ h)⁻¹ * volume (lin₁ h)).1 := (Units.eq_inv_mul_iff_mul_eq _).2 (volume_eq (.inl h.2.1.2)).symm

theorem volume_Φ₀ : volume (Φ₀ h) = volume (lin₀ h) ^ 𝔖.F.p ^ 2 := Units.ext (det_conj (A := lin₀ h) (𝔖.step₀ S) h.1.1.2)
theorem volume_Φ₁ : volume (Φ₁ h) = volume (lin₁ h) ^ 𝔖.F.p ^ (𝔖.F.f - 3 + 1) := Units.ext (det_conj (A := lin₁ h) (𝔖.step₁ S) h.2.1.2)

theorem char_eq : char h = (hodge₀ h / hodge₁ h) ^ 𝔖.N * (volume (lin₁ h) / volume (lin₀ h)) ^ 𝔖.T.card := by
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le (card_finset_fin_le 𝔖.T)
  have c : Fintype.card {i // i ∉ 𝔖.T} = n := by simp; omega
  have : (char h)⁻¹ = ((hodge₀ h)⁻¹ * volume (lin₀ h)) ^ 𝔖.T.card * hodge₀ h⁻¹ ^ n *
      (((hodge₁ h⁻¹)⁻¹ * volume (lin₁ h⁻¹)) ^ 𝔖.T.card * hodge₁ h ^ n) := Units.ext <| (det_fromBlocks_zero₂₁ ..).trans <| by
    rw [det_kronecker, det_kronecker, det_transpose, det_transpose, det_outer₀, det_outer₁, c, Fintype.card_coe]; rfl
  rw [inv_eq_iff_eq_inv.1 this, congrArg ((hodge₀ h / hodge₁ h) ^ ·) e]
  apply Additive.ofMul.injective
  simp only [map_inv, ofMul_mul, ofMul_pow, ofMul_inv, ofMul_div]; module

@[simp] theorem hodge₀_map : (hodge₀ (map a h)).1 = a (hodge₀ h) := (a.map_det (inner₀ h)).symm
@[simp] theorem hodge₁_map : (hodge₁ (map a h)).1 = a (hodge₁ h) := (a.map_det (inner₁ h)).symm

theorem tangent_map : tangent (map a h) = (tangent h).map a := by
  ext (i | i) (j | j)
  exacts [(map_mul a ..).symm, (map_zero a).symm, (map_zero a).symm, (map_mul a ..).symm]

theorem char_map : char (map a h) = (char h).map a.toMonoidHom :=
  inv_injective (Units.ext ((congrArg det (tangent_map a h)).trans (a.map_det (tangent h)).symm))

end Gauge

namespace Window

open Gauge

variable (x : 𝔖.Window S)

def unit : Sˣ := volume x.U ^ (𝔖.F.p ^ (𝔖.F.f - 3 + 1) - 1) / volume x.V ^ (𝔖.F.p ^ 2 - 1)

theorem unit_map : (x.map a).unit = x.unit.map a.toMonoidHom := by
  simp only [unit, map_U, map_V, map₀, map₁, volume_map, map_div, map_pow]

theorem unit_smul : (h • x).unit = (volume (lin₁ h) / volume (lin₀ h)) ^ (𝔖.F.q - 1) * x.unit := by
  obtain ⟨m, e⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 𝔖.F.p_ne_zero)
  obtain ⟨n, e'⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (𝔖.F.f - 3 + 1) 𝔖.F.p_ne_zero)
  have : 𝔖.F.q = m.succ * n.succ := by have := 𝔖.four_le; rw [← e, ← e', ← pow_add, 𝔖.F.q_eq]; congr 1; omega
  replace : 𝔖.F.q - 1 = m * n + m + n := by grind
  apply Additive.ofMul.injective
  simp only [unit, smul_U, smul_V, map_mul, map_inv, volume_Φ₀, volume_Φ₁, e, e', this, Nat.succ_eq_add_one, Nat.add_sub_cancel, ofMul_mul,
    ofMul_pow, ofMul_inv, ofMul_div]
  module

end Window

end ArthurParameters.Ambient.Legs
