import Gln.GaussianModel.ArthurParameters.AmbientVariety.Defs
import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormValues.DisplayOfPair
import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormValues.CompleteRings

noncomputable section

namespace ArthurParameters.Ambient.Setup

open RamanujanBound Legs RamanujanBound.Witt Matrix Gauge
open scoped MatrixGroups DualNumber

variable {𝔖 : Setup} {R S : Type} [CommRing R] [Algebra 𝔖.F.𝔽 R] [Algebra 𝔖.k R] [IsScalarTower 𝔖.F.𝔽 𝔖.k R] [CommRing S] [Algebra 𝔖.k S]
  {J : Ideal R} {m l : ℕ} {Γ : Subgroup SL(𝔖.N, 𝔖.F.K)} (a : R →ₐ[𝔖.k] S) (x : Shtuka 𝔖.F m 𝔖.T J) (d : GL (Fin 𝔖.N) 𝔖.F.K)

def conv : 𝔖.F.W R →ₐ[𝔖.F.O] 𝔖.W₀ S := Witt.map a.toRingHom fun c => by rw [IsScalarTower.algebraMap_apply _ 𝔖.k]; exact a.commutes _

theorem conv_σ (M : 𝔖.Mat (𝔖.F.W R)) : (M.map σ).map (conv a) = (M.map (conv a)).map σ := by ext; exact map_pow a ..

def based : 𝔖.Based S := let f := GeneralLinearGroup.map (n := Fin 𝔖.N) (conv a).toRingHom; ⟨f x.A, f x.A', f x.B, f x.B'⟩

theorem left_based : (based a x).left = (incl 𝔖.T x.A x.A').map (conv a) := by simp only [incl, Matrix.map_mul, map_wt]; rfl
theorem right_based : (based a x).right = (incl 𝔖.T x.B x.B').map (conv a) := by simp only [incl, Matrix.map_mul, map_wt]; rfl
theorem window_based : (based (.id 𝔖.k R) x).window.map a = (based a x).window := ((based (.id 𝔖.k R) x).window_map a).symm

def basis : 𝔖.Mat (𝔖.Frac S) := x.γ.1.map (algebraMap _ _) * (x.G.map (conv a)).map rat

def quasi : 𝔖.Mat (𝔖.Frac S) := d.1.map (algebraMap _ _) * basis a x * (based a x).half.map rat

theorem map_quasi : (quasi (.id 𝔖.k R) x d).map (Frac.map a) = quasi a x d := by
  have (M : 𝔖.Mat 𝔖.F.K) : (M.map (algebraMap _ _)).map (Frac.map a) = M.map (algebraMap _ _) := by ext; simp
  simp only [quasi, basis, Matrix.map_mul, this, ← Based.map_rat, ← Based.half_map]; rfl

theorem volume_eq : x.volume = 𝔖.ϖK ^ x.index * x.γ.1.det := by simp [Shtuka.volume, Algebra.smul_def, ϖK]

theorem volume_ne_zero : x.volume ≠ 0 := by simp [volume_eq, x.γ.det_ne_zero]

variable {a} (nil : J.map a ^ l = ⊥)
include nil

theorem rat_conv {z w : 𝔖.F.W R} (h : z - w ∈ Witt.ideal _ J) : rat (conv a z) = rat (conv a w) :=
  rat_eq_of_mem nil (map_sub (conv a) z w ▸ mem_ideal.2 fun i => Ideal.mem_map_of_mem a (mem_ideal.1 h i))

theorem rat_tiny {A B : 𝔖.Mat (𝔖.F.W R)} (h : Tiny J (A - B)) : (A.map (conv a)).map rat = (B.map (conv a)).map rat :=
  Matrix.ext fun i j => rat_conv nil (h i j)

theorem rat_frob {G : 𝔖.Mat (𝔖.F.W R)} (h : Tiny J ((G * incl 𝔖.T x.A x.A').map σ - G * incl 𝔖.T x.B x.B')) :
    ((G.map (conv a) * (based a x).left).map σ).map rat = (G.map (conv a) * (based a x).right).map rat := by
  rw [left_based, right_based, ← Matrix.map_mul, ← Matrix.map_mul, ← conv_σ]; exact rat_tiny nil h

theorem near_based : (based a x).Near m x.index (x.G.map (conv a)) where
  frob := rat_frob x nil x.frob
  det := let ⟨u, i, e⟩ := x.det; ⟨_, i.map (conv a), by simpa [(conv a).map_det] using rat_conv nil e⟩
  near := let ⟨P, P', p, q, H, e⟩ := x.near
    ⟨P, P', p, q, H.map (conv a), by rw [left_based, ← Matrix.map_mul, ← Matrix.map_mul, rat_tiny nil e]; ext; simp⟩

theorem isQuasi (short : ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] [IsReduced S] (x : 𝔖.Window S), x.IsNear m → 𝔖.Short x)
    (h : ∃ c : 𝔖.F.Oˣ, d.1.det * x.volume * 𝔖.ϖK ^ 𝔖.T.card = algebraMap _ _ c.1) : IsQuasi (based a x).window (quasi a x d) := by
  obtain ⟨c, e⟩ := h
  simpa only [quasi, basis, Matrix.map_mul, mul_assoc] using
    (near_based x nil).isQuasi short (γ := d.1 * x.γ.1) (c := c) (by rw [← e, volume_eq, det_mul]; ring)

omit nil

variable {x} {y : Shtuka 𝔖.F m 𝔖.T J}

theorem exists_basis_eq (I : x.Iso Γ y) : ∃ γ ∈ Γ, ∀ ⦃S : Type⦄ [CommRing S] [Algebra 𝔖.k S] (a : R →ₐ[𝔖.k] S) (l : ℕ), J.map a ^ l = ⊥ →
    basis a y * (I.upper.1.map (conv a)).map rat = γ.1.map (algebraMap _ _) * basis a x := by
  obtain ⟨γ, m, n, C, e, t⟩ := I.agree
  refine ⟨γ, m, fun S _ _ a l nil => ?_⟩
  have := (near_based x nil).rigid (E := (C.map (algebraMap 𝔖.F.O (𝔖.F.W R)) * x.G - 𝔖.F.ϖ ^ n • (y.G * I.upper.1)).map (conv a))
    (fun i j => mem_ideal.2 fun r => let ⟨n, h⟩ := mem_ideal.1 (t i j) r
      IsNilpotent.of_pow (m := n) ⟨l, nil.le (Ideal.pow_mem_pow (map_pow a _ n ▸ Ideal.mem_map_of_mem a h) l)⟩) <| rat_frob x nil <| by
    convert (x.frob.mul_left (C.map (algebraMap _ _))).sub ((y.frob.mul_right (I.lower.1.map σ)).mul_left (𝔖.F.ϖ ^ n • 1)) using 1
    simp [sub_mul, mul_sub, mul_assoc, I.left, I.right, Matrix.map_sub, Matrix.map_smul, Matrix.map_mul, Function.comp_def]; abel
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), sub_eq_zero] at this
  replace e := congr(($e).map (IsScalarTower.toAlgHom 𝔖.F.O 𝔖.F.K (𝔖.Frac S)) * (x.G.map (conv a)).map rat)
  refine smul_right_injective _ (pow_ne_zero n (ϖK_ne_zero (𝔖 := 𝔖.toLegs))) ?_
  simp only [ϖK, ← map_pow, algebraMap_smul]
  rw [Matrix.map_smul _ _ (_root_.map_smul _ _)] at e
  simp [Matrix.map_mul, Matrix.map_smul, Function.comp_def, ← IsScalarTower.algebraMap_apply, mul_assoc] at this e
  simpa [this, basis, mul_assoc, Function.comp_def] using e

theorem exists_unit_smul [Nontrivial S] {v v' : 𝔖.F.K} (n : v ≠ 0) (n' : v' ≠ 0) {u u' : 𝔖.W₀ S} (i : IsUnit u) (i' : IsUnit u')
    (e : v • rat u = v' • rat u') : ∃ c : 𝔖.F.Oˣ, v = c • v' := by
  wlog h : IsLocalization.IsInteger 𝔖.F.O (v / v') generalizing v v' u u'
  · obtain ⟨c, e⟩ := this n' n i' i e.symm (inv_div v v' ▸ (ValuationRing.isInteger_or_isInteger _ _).resolve_left h)
    exact ⟨c⁻¹, by rw [e, inv_smul_smul]⟩
  obtain ⟨c, h⟩ := h
  obtain rfl : v = c • v' := by rw [Algebra.smul_def, h, div_mul_cancel₀ _ n']
  rw [smul_assoc, smul_comm, ← _root_.map_smul] at e
  obtain ⟨l, e⟩ := (rat_eq.1 (smul_right_injective _ n' e)).exists
  refine ⟨(IsLocalRing.residue_ne_zero_iff_isUnit c |>.1 fun z => ((i'.map res).pow (𝔖.F.p ^ l)).ne_zero ?_).unit, rfl⟩
  simpa [coeff_ϖ_pow_mul, ← res_apply, Algebra.smul_def, z] using congr(($e).coeff l).symm

theorem exists_volume (I : x.Iso Γ y) (ne : J ≠ ⊤) : ∃ c : 𝔖.F.Oˣ, x.volume = c • y.volume := by
  have : Nontrivial (R ⧸ J ^ 1) := Ideal.Quotient.nontrivial_iff.2 (by rwa [pow_one])
  have nil := Form.map_pow_eq (𝔖 := 𝔖) (J := J) 1
  generalize Ideal.Quotient.mkₐ 𝔖.k (J ^ 1) = a at nil
  obtain ⟨γ, -, e⟩ := exists_basis_eq I
  obtain ⟨u, i, p⟩ := (near_based x nil).det
  obtain ⟨v, j, q⟩ := (near_based y nil).det
  refine exists_unit_smul (volume_ne_zero x) (volume_ne_zero y) i (j.mul (isUnits_det_units (I.upper.map (conv a).toRingHom))) ?_
  have r (M : 𝔖.Mat (𝔖.W₀ (R ⧸ J ^ 1))) : (M.map rat).det = _ := (rat.map_det M).symm
  have s (M : 𝔖.Mat 𝔖.F.K) : (M.map _).det = _ := ((algebraMap _ (𝔖.Frac (R ⧸ J ^ 1))).map_det M).symm
  replace e := congr($(e a 1 nil).det)
  simp only [basis, det_mul, r, s, p, q, γ.2, map_mul, map_pow, rat_ϖ, map_one] at e
  simp only [volume_eq, Algebra.smul_def, map_mul, map_pow, show (I.upper.map (conv a).toRingHom).1 = I.upper.1.map (conv a) from rfl]
  linear_combination -e

theorem nonempty_iso {x y : Shtuka 𝔖.F m 𝔖.T (⊥ : Ideal 𝔖.k)} {γ} (mem : γ ∈ Γ) {h : 𝔖.Gauge 𝔖.k}
    (w : h • (based (.id 𝔖.k _) x).window = (based (.id 𝔖.k _) y).window)
    (e : (quasi (.id 𝔖.k _) y d * (lin₀ h).1.map rat).map (Frac.val (.id _ _)) = (quasi (.id 𝔖.k _) x (d * γ.toGL)).map (Frac.val (.id _ _))) :
    Nonempty (x.Iso Γ y) := by
  obtain ⟨lower, upper, l, r, k⟩ := Based.exists_iso w
  have inj : Function.Injective (conv (.id 𝔖.k 𝔖.k)) := fun _ _ => id
  have sur (A : GL (Fin 𝔖.N) (𝔖.W₀ 𝔖.k)) : ∃ B : GL (Fin 𝔖.N) (𝔖.F.W 𝔖.k), A.1 = B.1.map (conv (.id 𝔖.k _)) := ⟨A, rfl⟩
  obtain ⟨⟨lower, p⟩, upper, q⟩ := And.intro (sur lower) (sur upper)
  simp only [p, q, left_based, right_based, ← conv_σ, ← Matrix.map_mul] at l r k
  obtain ⟨c, int⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors 𝔖.F.O) fun i : _ × _ => (y.γ⁻¹.1 * (γ.1 * x.γ.1)) i.1 i.2
  obtain ⟨n, b, hb⟩ := (eventually_dvd (𝔖 := 𝔖.toLegs) c).exists
  obtain ⟨C, hC⟩ : ∃ C : 𝔖.Mat 𝔖.F.O, y.γ.1 * C.map (algebraMap _ _) = 𝔖.F.ϖ ^ n • (γ.1 * x.γ.1) := by
    choose C e using int
    refine ⟨.of fun i j => b * C (i, j), y.γ.eq_inv_mul_iff_mul_eq.1 ?_⟩
    rw [mul_smul_comm, hb, mul_comm c.1, mul_smul]; ext i j
    rw [map_apply, of_apply, map_mul, e, ← Algebra.smul_def]; rfl
  suffices C.map (algebraMap _ _) * x.G = 𝔖.F.ϖ ^ n • (y.G * upper.1) from
    ⟨lower, upper, Matrix.map_injective inj l, Matrix.map_injective inj r, γ, mem, n, C, hC, by simp [this, Tiny]⟩
  let ρ := (((Frac.val (.id 𝔖.k 𝔖.k)).comp rat).comp (conv (.id 𝔖.k 𝔖.k))).mapMatrix (m := Fin 𝔖.N)
  let τ := ((Frac.val (.id 𝔖.k 𝔖.k)).comp (IsScalarTower.toAlgHom 𝔖.F.O 𝔖.F.K _)).mapMatrix (m := Fin 𝔖.N)
  have u : IsUnit (((based (.id 𝔖.k _) x).half.map rat).map (Frac.val (.id _ _))) := by
    rw [Based.half, Matrix.map_mul, Matrix.map_mul]
    refine .mul (((Units.isUnit _).map rat.mapMatrix).map (Frac.val (.id 𝔖.k 𝔖.k)).mapMatrix) ?_
    simp [wt, Pi.isUnit_iff, apply_ite, ϖL_ne_zero]
  replace e : τ y.γ.1 * ρ y.G * ρ upper.1 = τ γ.1 * (τ x.γ.1 * ρ x.G) := u.mul_right_cancel <| (d.isUnit.map τ).mul_left_cancel <| by
    rw [quasi, mul_assoc, ← Matrix.map_mul, k] at e
    simp only [quasi, basis, Units.val_mul, Matrix.map_mul, mul_assoc] at e ⊢; exact e
  have inj : Function.Injective ρ := Matrix.map_injective fun _ _ e =>
    IsFractionRing.injective (𝔖.F.W 𝔖.k) 𝔖.L (((Frac.val_rat ..).symm.trans e).trans (Frac.val_rat ..))
  refine inj ((y.γ.isUnit.map τ).mul_left_cancel ?_)
  have : ρ (C.map (algebraMap _ _)) = τ (C.map (algebraMap _ _)) := by ext; simp only [ρ, τ, AlgHom.mapMatrix_apply, map_apply, AlgHom.commutes]
  rw [map_mul, this, ← mul_assoc, ← map_mul, hC]
  simp only [_root_.map_smul, map_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, ← e]

open TrivSqZeroExt in
theorem kernel_fixed (x : 𝔖.Based 𝔖.k[ε]) (h : (x.window.V * (x.window.map 𝔖.flat).V⁻¹).1 ∈ ParahoricSubring _ 𝔖.Tᶜ) (w)
    (z : x.right.map (fun z => (res z).fst) *ᵥ w = 0) : x.right.map (fun z => (res z).snd) *ᵥ w = 0 := by
  have : (x.map 𝔖.flat).A'.map σ.toRingHom = x.A'.map σ.toRingHom := Units.ext <| Matrix.ext fun i j => Witt.ext <| funext fun l => by
    change 𝔖.flat ((x.A' i j).coeff l) ^ 𝔖.F.p ^ 𝔖.F.f = (x.A' i j).coeff l ^ 𝔖.F.p ^ 𝔖.F.f
    ext <;> simp [flat, algebraMap_eq_inl, 𝔖.F.f_pos.ne']
  rw [← x.window_map] at h
  simp only [Based.window, map_inv, this, ← div_eq_mul_inv, div_div_div_cancel_right] at h
  generalize e : x.B' / (x.map 𝔖.flat).B' = M at h
  have k : (wt (𝔖.ι₀ _) 𝔖.T * M.1).map res = (wt (𝔖.ι₀ _) 𝔖.T * M.1 * wt (𝔖.ι₀ _) 𝔖.T).map res := Matrix.ext fun i j => by
    simp only [wt, map_apply, mul_diagonal, diagonal_mul]
    by_cases a : i ∈ 𝔖.T <;> by_cases b : j ∈ 𝔖.T <;> simp [a, b, h i]
  have : x.right.map res = (x.half * M.1 * (x.map 𝔖.flat).B⁻¹.1 * (x.map 𝔖.flat).right).map res := by
    simp only [Based.right, Based.half, div_eq_iff_eq_mul.1 e, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
    simpa only [Matrix.map_mul, mul_assoc] using congr(x.B.1.map res * $k * (x.map 𝔖.flat).B'.1.map res)
  replace z : (x.map 𝔖.flat).right.map res *ᵥ (inl ∘ w) = 0 := funext fun i => by
    simpa [x.right_map, mulVec, dotProduct, flat, algebraMap_eq_inl, inl_sum] using congr((inl ($z i) : 𝔖.k[ε]))
  replace := congr($this *ᵥ (inl ∘ w))
  rw [Matrix.map_mul, ← mulVec_mulVec, z, mulVec_zero] at this
  ext i; simpa [mulVec, dotProduct, snd_sum, mul_comm] using congr(($this i).snd)

end ArthurParameters.Ambient.Setup
