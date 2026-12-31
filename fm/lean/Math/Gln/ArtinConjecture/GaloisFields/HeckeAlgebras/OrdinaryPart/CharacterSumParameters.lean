import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.GeneralisedEigenvectors
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.PrincipalSeriesPairs
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open LocalCorrespondence (WD)
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem nrm_zero (w : x.W) : LocalCorrespondence.LF.nrm (0 : ℂ) w = 1 := by simp [LocalCorrespondence.LF.nrm]

theorem sum_mat {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) :
    ∃ J : Matrix (Fin n) (Fin n) ℂ, IsUnit J ∧ (∀ w, V.ρ w * J = J * Matrix.diagonal fun k => (U k).ρ w 0 0) ∧
      V.N * J = J * Matrix.diagonal fun k => (U k).N 0 0 := by
  obtain ⟨-, j, hj, h⟩ := h
  let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a k => j k a 0
  have key : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (D : Fin n → Matrix (Fin 1) (Fin 1) ℂ), (∀ k, M * j k = j k * D k) →
      M * J = J * Matrix.diagonal fun k => D k 0 0 := by
    intro M D e
    refine Matrix.ext fun a k => ?_
    have := congrFun (congrFun (e k) a) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one] at this
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    exact this
  refine ⟨J, ?_, fun w => key _ _ fun k => ?_, key _ _ fun k => (h k).1⟩
  · rw [← Matrix.mulVec_surjective_iff_isUnit]
    intro b
    have : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ LinearMap.range J.mulVecLin := by
      rw [← hj]
      refine iSup_le fun k => ?_
      rintro _ ⟨z, rfl⟩
      refine ⟨Pi.single k (z 0), funext fun a => ?_⟩
      show (J *ᵥ Pi.single k (z 0)) a = (j k *ᵥ z) a
      rw [Matrix.mulVec_single]
      simp [J, Matrix.mulVec, dotProduct, mul_comm]
    obtain ⟨z, hz⟩ := this (x := b) trivial
    exact ⟨z, hz⟩
  · rw [(h k).2 w, Pi.zero_apply, nrm_zero, one_smul]

theorem sum_eig {U U' : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (h' : WD.IsSum U' 0 V) (w : x.W) :
    (Finset.univ.val.map fun k => (U k).ρ w 0 0) = Finset.univ.val.map fun k => (U' k).ρ w 0 0 := by
  have e : ∀ {U : Fin n → WD x 1}, WD.IsSum U 0 V →
      (V.ρ w).charpoly.roots = Finset.univ.val.map fun k => (U k).ρ w 0 0 := by
    intro U h
    obtain ⟨J, hJ, h1, -⟩ := sum_mat h
    obtain ⟨u, rfl⟩ := hJ
    have : V.ρ w = u.val * Matrix.diagonal (fun k => (U k).ρ w 0 0) * u⁻¹.val := by
      rw [← h1 w, mul_assoc, Units.mul_inv, mul_one]
    rw [this, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun k _ => Polynomial.X_sub_C_ne_zero _)]
    simp [Multiset.bind_singleton]
  rw [← e h, ← e h']

theorem sum_N_zero {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (hU : ∀ k, (U k).N = 0) : V.N = 0 := by
  obtain ⟨J, hJ, -, h2⟩ := sum_mat h
  obtain ⟨u, rfl⟩ := hJ
  have : V.N * u.val = 0 := by rw [h2]; simp [hU]
  simpa using congrArg (· * u⁻¹.val) this

theorem sum_N_zero' {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (hV : V.N = 0) (k : Fin n) : (U k).N = 0 := by
  obtain ⟨J, hJ, -, h2⟩ := sum_mat h
  obtain ⟨u, rfl⟩ := hJ
  rw [hV, zero_mul] at h2
  have := congrArg (u⁻¹.val * ·) h2
  simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this
  refine Matrix.ext fun a b => ?_
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simpa using (congrFun (congrFun this k) k).symm

theorem isSum_of_isSum_semisimplification {U : Fin n → WD x 1} {V : WD x n} (hV : V.N = 0) (h : WD.IsSum U 0 (forgetMonodromy V)) : WD.IsSum U 0 V := by
  obtain ⟨a, j, hj, e⟩ := h
  exact ⟨a, j, hj, fun k => ⟨by rw [hV]; exact (e k).1, (e k).2⟩⟩

theorem sum_ss' {U : Fin n → WD x 1} {V : WD x n} (hV : V.N = 0) (h : WD.IsSum U 0 V) : WD.IsSum U 0 (forgetMonodromy V) := by
  obtain ⟨a, j, hj, e⟩ := h
  exact ⟨a, j, hj, fun k => ⟨by show (0 : LocalCorrespondence.Mat n) * j k = _; rw [← hV]; exact (e k).1, (e k).2⟩⟩

theorem sum_perm {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (σ : Equiv.Perm (Fin n)) :
    WD.IsSum (U ∘ σ) 0 V := by
  obtain ⟨a, j, hj, e⟩ := h
  refine ⟨a, fun k => j (σ k), ?_, fun k => e (σ k)⟩
  rw [← hj]
  exact σ.iSup_comp (g := fun k => LinearMap.range (j k).mulVecLin)

theorem v_one_norm {z : x.K} (h : Valued.v z = 1) : ‖z‖ = 1 := by
  have hz : z ≠ 0 := fun e => by simp [e] at h
  refine le_antisymm (Valued.toNormedField.norm_le_one_iff.2 h.le) ?_
  have := Valued.toNormedField.norm_le_one_iff.2 (show Valued.v z⁻¹ ≤ 1 by rw [map_inv₀, h, inv_one])
  rw [norm_inv] at this
  exact (inv_le_one₀ (norm_pos_iff.2 hz)).1 this

theorem deg_zero_v {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {w : x.W} (h : Valued.v ((a x w : x.K)) = 1) : LocalCorrespondence.LF.deg w = 0 := by
  have e := (ha x).2.1 w
  rw [v_one_norm h] at e
  have hq : (1 : ℝ) < x.q := by
    have : 2 ≤ x.q := by
      have h0 := Ideal.absNorm_ne_zero_iff x.v.asIdeal
      have h1 : x.q ≠ 1 := fun hh => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 hh)
      have h2 : x.q ≠ 0 := q_pos.ne'
      omega
    exact_mod_cast this
  exact zpow_right_injective₀ (by linarith) hq.ne' (by show (x.q : ℝ) ^ LocalCorrespondence.LF.deg w = (x.q : ℝ) ^ (0 : ℤ); rw [← e, zpow_zero])

theorem chOf_of_values_frobenius_and_units {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {Φ : x.W} (hΦ : (a x Φ : x.K) = ϖ)
    {U : WD x 1} {ch : x.K →*₀ ℂ} (h0 : ∀ w, LocalCorrespondence.LF.deg w = 0 → U.ρ w 0 0 = ch (a x w : x.K))
    (h1 : U.ρ Φ 0 0 = ch (ϖ : x.K)) : IsCharacterOfWeilDeligneRep a U ch := by
  intro w
  let f : x.W →* ℂ :=
    { toFun := fun w => U.ρ w 0 0
      map_one' := by simp
      map_mul' := fun u v => by rw [map_mul, Matrix.mul_apply, Fin.sum_univ_one] }
  let g : x.W →* ℂ :=
    { toFun := fun w => ch (a x w : x.K)
      map_one' := by simp
      map_mul' := fun u v => by simp }
  show f w = g w
  set k := ord ((a x w : x.K))
  have hd : LocalCorrespondence.LF.deg ((Φ ^ k)⁻¹ * w) = 0 := by
    apply deg_zero_v ha
    rw [map_mul, map_inv, map_zpow, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, hΦ, map_mul, map_inv₀,
      map_zpow₀, show Valued.v (ϖ : x.K) = WithZero.exp (-1) from hu, ← WithZero.exp_zsmul, ← WithZero.exp_neg]
    have hne : Valued.v ((a x w : x.K)) ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
    rw [← WithZero.exp_log hne, ← WithZero.exp_add, ← WithZero.exp_zero]
    congr 1
    simp [k, ord]
  have e := h0 _ hd
  change f _ = g _ at e
  have e1 : f Φ = g Φ := by show U.ρ Φ 0 0 = ch (a x Φ : x.K); rw [hΦ, h1]
  have e2 : f (Φ ^ k) = g (Φ ^ k) := by
    have := congrArg Units.val (show f.toHomUnits (Φ ^ k) = g.toHomUnits (Φ ^ k) by
      rw [map_zpow, map_zpow, show f.toHomUnits Φ = g.toHomUnits Φ from Units.ext e1])
    exact this
  calc f w = f (Φ ^ k) * f ((Φ ^ k)⁻¹ * w) := by rw [← map_mul, mul_inv_cancel_left]
    _ = g (Φ ^ k) * g ((Φ ^ k)⁻¹ * w) := by rw [e, e2]
    _ = g w := by rw [← map_mul, mul_inv_cancel_left]

theorem v_of_deg {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {w : x.W} (h : LocalCorrespondence.LF.deg w = 0) : Valued.v ((a x w : x.K)) = 1 := by
  have e := (ha x).2.1 w
  rw [h, zpow_zero] at e
  refine le_antisymm (Valued.toNormedField.norm_le_one_iff.1 e.le) ?_
  have := Valued.toNormedField.norm_le_one_iff.1 (show ‖((a x w : x.K))⁻¹‖ ≤ 1 by rw [norm_inv, e, inv_one])
  rw [map_inv₀] at this
  exact (inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (Units.ne_zero _)))).1 this

theorem unr_iff {U : WD x 1} : U.Unr ↔ U.N = 0 ∧ ∀ w, LocalCorrespondence.LF.deg w = 0 → U.ρ w 0 0 = 1 := by
  refine and_congr_right fun _ => ⟨fun h w hw => ?_, fun h => ?_⟩
  · have : (fun _ => (1 : ℂ)) ∈ U.inv := by rw [h]; trivial
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at this
    have := congrFun (this w hw) 0
    simpa [Matrix.mulVec, dotProduct, sub_eq_zero] using this
  · rw [eq_top_iff]
    intro z _
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker]
    intro w hw
    funext a
    rw [Subsingleton.elim a 0]
    simp [Matrix.mulVec, dotProduct, h w hw]
end ArtinGaloisProofs.f42
