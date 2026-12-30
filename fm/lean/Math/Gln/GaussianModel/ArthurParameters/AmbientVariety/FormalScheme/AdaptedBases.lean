import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.QuasiIsogenyAction
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.Defs

noncomputable section
namespace ArthurParameters.Ambient.Setup

open RamanujanBound Legs
open RamanujanBound.Witt Matrix
open scoped MatrixGroups
variable (𝔖 : Setup)

abbrev std : 𝔖.F.WLat 𝔖.k 𝔖.N := .std ..

abbrev drop : GL (Fin 𝔖.N) 𝔖.L := jump 𝔖.T

def toL : GL (Fin 𝔖.N) (𝔖.W₀ 𝔖.k) →* GL (Fin 𝔖.N) 𝔖.L := GeneralLinearGroup.map (𝔖.val (.id _ _)).toRingHom
def twist : GL (Fin 𝔖.N) (𝔖.W₁ 𝔖.k) →* GL (Fin 𝔖.N) (𝔖.W₀ 𝔖.k) := GeneralLinearGroup.map (𝔖.step₁ _).φ.toRingHom
abbrev σGL : GL (Fin 𝔖.N) 𝔖.L →* GL (Fin 𝔖.N) 𝔖.L := GeneralLinearGroup.map 𝔖.σL

variable {𝔖} {g g' : GL (Fin 𝔖.N) 𝔖.L}

theorem val_id (w : 𝔖.W₀ 𝔖.k) : 𝔖.val (.id _ _) w = algebraMap (𝔖.F.W 𝔖.k) _ ⟨w.coeff⟩ := rfl

theorem val_id_injective : Function.Injective (𝔖.val (.id _ _)) :=
  fun _ _ e => Witt.ext congr($(IsFractionRing.injective (𝔖.F.W 𝔖.k) 𝔖.L e).coeff)

theorem val_id_range {t : 𝔖.L} : t ∈ (algebraMap (𝔖.F.W 𝔖.k) 𝔖.L).range ↔ ∃ w, 𝔖.val (.id _ _) w = t :=
  ⟨fun ⟨w, e⟩ => ⟨⟨w.coeff⟩, e⟩, fun ⟨w, e⟩ => ⟨⟨w.coeff⟩, e⟩⟩

theorem coe_toL (A) : (𝔖.toL A).1 = A.1.map (𝔖.val (.id _ _)) := rfl
theorem coe_twist (A) : (𝔖.twist A).1 = A.1.map (𝔖.step₁ _).φ := rfl
theorem toL_injective : Function.Injective 𝔖.toL := fun _ _ e => Units.ext (Matrix.map_injective val_id_injective congr(($e).1))

theorem gl_bijective {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (b : Function.Bijective f) :
    Function.Bijective (GeneralLinearGroup.map (n := (Fin 𝔖.N)) f) :=
  (Units.mapEquiv ((RingEquiv.ofBijective f b).mapMatrix (m := (Fin 𝔖.N))).toMulEquiv).bijective

theorem twist_bijective : Function.Bijective 𝔖.twist :=
  have b := bijective_iterateFrobenius 𝔖.k 𝔖.F.p (𝔖.F.f - 3 + 1)
  gl_bijective ⟨Witt.map_injective (𝔖.step₁ 𝔖.k) b.1, Witt.map_surjective (𝔖.step₁ 𝔖.k) b.2⟩

theorem σ_toL (A) : 𝔖.σGL (𝔖.toL A) = 𝔖.toL (.map σ.toRingHom A) := by ext; exact (val_σ ..).symm

theorem exists_pole (M : Matrix (Fin 𝔖.N) (Fin 𝔖.N) 𝔖.L) : ∃ (n : ℕ) (G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _), G.map (𝔖.val (.id _ _)) = 𝔖.ϖL ^ n • M := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝔖.F.W 𝔖.k)) fun i : (Fin 𝔖.N) × (Fin 𝔖.N) => M i.1 i.2
  obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero b) irreducible_ϖ
  choose G k using fun i j => val_id_range.1 (mul_mem (RingHom.mem_range_self _ u.1) (h (i, j)))
  refine ⟨n, .of G, ?_⟩
  ext i j
  rw [show 𝔖.ϖL = algebraMap (𝔖.F.W 𝔖.k) _ (ϖ _) from rfl, ← map_pow, ← e]
  simp [k, Algebra.smul_def b.1]; ring

theorem coe_d : 𝔖.drop.1 = (wt _ 𝔖.T).map (𝔖.val (.id _ _)) := by
  simp [coe_jump, wt, apply_ite (algebraMap _ 𝔖.L), apply_ite (𝔖.val _)]; intros; rfl

theorem map_wt_compl : (wt _ 𝔖.Tᶜ).map (𝔖.val (.id _ _)) = 𝔖.ϖL • 𝔖.drop⁻¹.1 := by
  rw [← Units.mul_left_inj 𝔖.drop, smul_mul_assoc, Units.inv_mul, coe_d, ← Matrix.map_mul, wt_compl_mul]; simp [smul_one_eq_diagonal]

theorem smul_std_eq : g • 𝔖.std = g' • 𝔖.std ↔ ∃ A, g = g' * 𝔖.toL A := by
  simp only [← inv_smul_eq_iff, ← mul_smul, Lat.smul_std_eq, ← inv_mul_eq_iff_eq_mul]
  exact ⟨fun ⟨A, e⟩ => ⟨A.map (Witt.map (κ := 𝔖.ι₀ 𝔖.k) (.id _) fun _ => rfl).toRingHom, e.symm⟩,
    fun ⟨A, e⟩ => ⟨A.map (𝔖.point (.id _ _)).toRingHom, e.symm⟩⟩

@[simp] theorem toL_smul_std (A) : 𝔖.toL A • 𝔖.std = 𝔖.std := (smul_std_eq.2 ⟨A, (one_mul _).symm⟩).trans (one_smul ..)

theorem level_eq_zero : (g • 𝔖.std).level = 0 ↔ ∃ u : 𝔖.F.W 𝔖.k, IsUnit u ∧ g.1.det = algebraMap _ _ u := by
  obtain ⟨u, e⟩ := Lat.exists_det (𝔖.F.W 𝔖.k) g
  refine ⟨fun h => ⟨u, u.isUnit, by simpa [h] using congr(($e).1)⟩, ?_⟩
  rintro ⟨_, ⟨v, rfl⟩, k⟩
  rw [show g.det = v.map (algebraMap _ 𝔖.L).toMonoidHom from Units.ext k, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at e
  have a := Lat.zpow_mem_range.1 ⟨_, congr(($e).1)⟩
  rw [← _root_.inv_inj, ← _root_.zpow_neg] at e
  rw [← map_inv] at e
  have b := Lat.zpow_mem_range.1 ⟨_, congr(($e).1)⟩
  exact le_antisymm (neg_nonneg.1 a) (by rwa [neg_neg] at b)

theorem slope_eq_iff {U V} : 𝔖.ϖL • g.1.map 𝔖.σL = g.1 * (Legs.slope U.1 V.1).map (𝔖.val (.id _ _)) ↔
    𝔖.σGL g = g * 𝔖.toL V * 𝔖.drop⁻¹ * 𝔖.toL (𝔖.twist U) * 𝔖.drop := by
  simp only [slope, Matrix.map_mul, map_wt_compl, ← coe_d, mul_smul_comm, smul_mul_assoc, smul_right_inj ϖL_ne_zero, Units.ext_iff, ← mul_assoc]; rfl

section

open Legs.Gauge
variable (h : 𝔖.Gauge 𝔖.k)

theorem toL_Φ₁ : 𝔖.toL (Φ₁ h) = 𝔖.drop⁻¹ * 𝔖.toL (𝔖.twist (lin₁ h)) * 𝔖.drop := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]; ext1
  simp only [Units.val_mul, coe_d, coe_toL, ← Matrix.map_mul]; exact congr($((𝔖.step₁ _).wt_mul_Φ h.2.1).map _)

theorem toL_Φ₀ : 𝔖.σGL (𝔖.toL (lin₀ h)) = 𝔖.drop⁻¹ * 𝔖.toL (𝔖.twist (Φ₀ h)) * 𝔖.drop := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, σ_toL]; ext1
  have := congr($((𝔖.step₀ 𝔖.k).Φ_mul_wt h.1.1).map (𝔖.step₁ 𝔖.k).φ)
  simp only [Matrix.map_mul, map_wt, compl_compl, Matrix.map_map, Function.comp_def, φ_φ] at this
  simp only [Units.val_mul, coe_d, coe_toL, ← Matrix.map_mul]; exact congr($(this.symm).map _)

end

open Legs.Gauge

variable (𝔖) in
structure Fits (w : 𝔖.Window 𝔖.k) (x y : GL (Fin 𝔖.N) 𝔖.L) : Prop where
  eq : y = x * 𝔖.toL (𝔖.twist w.U)
  frob : 𝔖.σGL (x * 𝔖.drop * (𝔖.toL w.V)⁻¹) = y * 𝔖.drop

variable {w w' : 𝔖.Window 𝔖.k} {x y x' y' : GL (Fin 𝔖.N) 𝔖.L} {L L' : 𝔖.F.WLat 𝔖.k 𝔖.N}

theorem frob_std : (g • 𝔖.std).frob = 𝔖.σGL g • 𝔖.std := Lat.map_smul_std ..

theorem exists_fits (a : Adapted 𝔖.T L L' x) (b : Adapted 𝔖.T L.frob L' y) : ∃ w, 𝔖.Fits w x y := by
  obtain ⟨U, u⟩ := twist_bijective.2.exists.1 (smul_std_eq.1 (b.1.trans a.1.symm))
  obtain ⟨A, e⟩ := smul_std_eq.1 (b.2.trans (a.2 ▸ frob_std (g := x * 𝔖.drop)))
  obtain ⟨A, rfl⟩ := (gl_bijective (f := (σ (ι := 𝔖.ι₀ 𝔖.k)).toRingHom) σ_bijective).2 A
  exact ⟨⟨U, A⁻¹⟩, u, by rw [e, map_inv, inv_inv, map_mul, σ_toL]⟩

namespace Fits

variable (f : 𝔖.Fits w x y)
include f

theorem adapted (a : Adapted 𝔖.T L L' x) : Adapted 𝔖.T L.frob L' y :=
  ⟨by rw [f.eq, mul_smul, toL_smul_std, a.1], by rw [← f.frob, ← frob_std, ← map_inv, mul_smul, toL_smul_std, a.2]⟩

theorem ext (f' : 𝔖.Fits w' x y') (e : w.V = w'.V) : w = w' := by
  have := f.frob
  rw [e, f'.frob, f.eq, f'.eq] at this
  exact Window.ext (twist_bijective.1 (toL_injective (by simpa using this.symm))) e

theorem unique (f' : 𝔖.Fits w' x y) : w = w' := f.ext f' <| toL_injective <| inv_injective <| mul_left_cancel (a := x * 𝔖.drop) <|
  Units.ext (Matrix.map_injective 𝔖.σL.injective congr($(f.frob.trans f'.frob.symm).1))

theorem smul (h : 𝔖.Gauge 𝔖.k) : 𝔖.Fits (h • w) (x * 𝔖.toL (𝔖.twist (lin₁ h⁻¹))) (y * 𝔖.toL (𝔖.twist (Φ₀ h⁻¹))) :=
  ⟨by simp [f.eq, Window.smul_U, mul_assoc], by
    convert congr($(f.frob) * 𝔖.σGL (𝔖.toL (lin₀ h⁻¹))) using 1 <;> simp [Window.smul_V, toL_Φ₁, toL_Φ₀, mul_assoc]⟩

theorem mul (g : GL (Fin 𝔖.N) 𝔖.F.K) : 𝔖.Fits w (𝔖.F.extendGL 𝔖.k g * x) (𝔖.F.extendGL 𝔖.k g * y) := by
  have : 𝔖.σGL (𝔖.F.extendGL 𝔖.k g) = 𝔖.F.extendGL 𝔖.k g := by ext; exact Local.σK_ofK _
  exact ⟨by rw [f.eq, mul_assoc], by rw [mul_assoc _ y, ← f.frob]; simp only [map_mul, this, mul_assoc]⟩

theorem exists_gauge (f' : 𝔖.Fits w' x' y') (l : Adapted 𝔖.T L L' x) (l' : Adapted 𝔖.T L L' x') :
    ∃ h : 𝔖.Gauge 𝔖.k, w' = h • w ∧ x' = x * 𝔖.toL (𝔖.twist (lin₁ h⁻¹)) := by
  obtain ⟨A, a⟩ := smul_std_eq.1 (l.2.trans l'.2.symm)
  obtain ⟨B, rfl⟩ := twist_bijective.2.exists.1 (smul_std_eq.1 (l.1.trans l'.1.symm))
  rw [mul_assoc, mul_assoc, mul_right_inj] at a
  have key {A B} (e : 𝔖.toL A * 𝔖.drop = 𝔖.drop * 𝔖.toL B) {i j} (m : i ∈ 𝔖.T) (n : j ∉ 𝔖.T) : res (A i j) = 0 ∧ res (B j i) = 0 := by
    simp only [Units.ext_iff, Units.val_mul, coe_d, coe_toL, ← Matrix.map_mul] at e
    replace e := Matrix.map_injective val_id_injective e
    exact ⟨by simpa [wt, m, n] using congr(res ($e i j)), by simpa [wt, m, n] using congr(res ($e.symm j i))⟩
  obtain ⟨C, rfl⟩ : ∃ C, w'.V⁻¹ * C * w.V = A := ⟨w'.V * A * w.V⁻¹, by group⟩
  have e : 𝔖.toL (.map σ.toRingHom C) = (y' * 𝔖.drop)⁻¹ * (y * 𝔖.drop) := by
    rw [← f.frob, ← f'.frob, ← map_inv 𝔖.σGL, ← map_mul, ← σ_toL, mul_assoc x' (𝔖.toL _), a]; congr 1; simp [mul_assoc]
  have m : C.1 ∈ ParahoricSubring _ 𝔖.Tᶜ := fun i n j m => by
    simpa [𝔖.F.q_eq] using (key (A := 𝔖.twist (w'.U⁻¹ * B * w.U)) (B := .map σ.toRingHom C) (by rw [e]; simp [f.eq, f'.eq, mul_assoc])
      (i := j) (j := i) (by simpa using m) (by simpa using n)).2
  have m' : B.1 ∈ ParahoricSubring _ 𝔖.T := fun i m j n => by simpa [coe_twist] using (key a m n).1
  obtain ⟨h, rfl, rfl⟩ : ∃ h : 𝔖.Gauge 𝔖.k, lin₀ h = C ∧ lin₁ h = B :=
    ⟨(((ParahoricSubring.isUnit_iff (h := ⟨_, m⟩)).2 C.isUnit).unit, ((ParahoricSubring.isUnit_iff (h := ⟨_, m'⟩)).2 B.isUnit).unit), Units.ext rfl, Units.ext rfl⟩
  have c : x' * 𝔖.toL (𝔖.twist (lin₁ h)) * 𝔖.toL (𝔖.twist (lin₁ h⁻¹)) = x' := by simp
  exact ⟨h, f'.ext (c ▸ f.smul h) (toL_injective (by simp [Window.smul_V, toL_Φ₁, mul_assoc, a])), c.symm⟩

end Fits

end ArthurParameters.Ambient.Setup
