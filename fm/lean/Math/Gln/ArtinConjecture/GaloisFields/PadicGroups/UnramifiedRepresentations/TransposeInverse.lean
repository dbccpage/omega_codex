import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.LocalFamily
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Symmetry
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedDualInvolution
open ArtinGaloisProofs.a12_satake SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph

section gen
variable {R : Type} [CommRing R] {n : ℕ}

def th (x : GL (Fin n) R) : GL (Fin n) R where
  val := ((x⁻¹ : GL (Fin n) R).val)ᵀ.submatrix Fin.revPerm Fin.revPerm
  inv := (x.val)ᵀ.submatrix Fin.revPerm Fin.revPerm
  val_inv := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
      Matrix.submatrix_one_equiv]
  inv_val := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one,
      Matrix.submatrix_one_equiv]

theorem th_val (x : GL (Fin n) R) (i j : Fin n) : (th x).val i j = (x⁻¹ : GL (Fin n) R).val (Fin.rev j) (Fin.rev i) := rfl
theorem th_inv_val (x : GL (Fin n) R) (i j : Fin n) : ((th x)⁻¹ : GL (Fin n) R).val i j = x.val (Fin.rev j) (Fin.rev i) := rfl

theorem th_mul (x y : GL (Fin n) R) : th (x * y) = th x * th y := by
  apply Units.ext
  show ((x * y)⁻¹ : GL (Fin n) R).valᵀ.submatrix Fin.revPerm Fin.revPerm =
    ((x⁻¹ : GL (Fin n) R).valᵀ.submatrix Fin.revPerm Fin.revPerm) * ((y⁻¹ : GL (Fin n) R).valᵀ.submatrix Fin.revPerm Fin.revPerm)
  rw [Matrix.submatrix_mul_equiv, _root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

theorem th_one : th (1 : GL (Fin n) R) = 1 := by
  apply Units.ext; ext i j
  rw [th_val]; simp [Matrix.one_apply, eq_comm]

def thH : GL (Fin n) R →* GL (Fin n) R where
  toFun := th
  map_one' := th_one
  map_mul' := th_mul

theorem th_inv (x : GL (Fin n) R) : th x⁻¹ = (th x)⁻¹ := map_inv (thH (R := R) (n := n)) x

theorem th_th (x : GL (Fin n) R) : th (th x) = x := by
  apply Units.ext; ext i j
  rw [th_val, ← th_inv, th_val]; simp

end gen

variable {k : Type} [Field k] [NumberField k] {n : ℕ} (w : RamanujanSelberg.Pl k)

theorem th_K {x : GL (Fin n) (w.adicCompletion k)} (hx : x ∈ IntegralGLSubgroup w (Fin n)) : th x ∈ IntegralGLSubgroup w (Fin n) := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => h2 _ _, fun i j => h1 _ _⟩


theorem iwasawa_transposeInverse_neg_rev {y : GL (Fin n) (w.adicCompletion k)} {a : Fin n → ℤ} (h : ArtinGalois.AutomorphicAnalyticInputs.InIwasawaCell w y a) :
    ArtinGalois.AutomorphicAnalyticInputs.InIwasawaCell w (th y) (fun i => -a (Fin.rev i)) := by
  obtain ⟨b, hb, hbk, hv⟩ := h
  have hbi : (b⁻¹ : GL (Fin n) (w.adicCompletion k)).val.BlockTriangular id := by
    have : Invertible b.val := Units.invertible b
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hb
  have hd : ∀ p, b.val p p * (b⁻¹ : GL (Fin n) (w.adicCompletion k)).val p p = 1 := by
    intro p
    have e := congrFun (congrFun (Units.mul_inv b) p) p
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    rw [← e, Finset.sum_eq_single p]
    · intro q _ hq
      rcases lt_or_gt_of_ne hq with hlt | hlt
      · rw [hb hlt, zero_mul]
      · rw [hbi hlt, mul_zero]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  refine ⟨th b, ?_, ?_, ?_⟩
  · intro i j hij
    rw [th_val]
    apply hbi
    simp only [id] at hij ⊢
    exact Fin.rev_lt_rev.2 hij
  · have e : (th b)⁻¹ * th y = th (b⁻¹ * y) := by rw [th_mul, th_inv]
    rw [e]
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hbk ⊢
    exact th_K w hbk
  · intro i
    rw [th_val]
    have e1 := congrArg Valued.v (hd (Fin.rev i))
    rw [map_mul, map_one, hv] at e1
    rw [eq_inv_of_mul_eq_one_right e1, ← WithZero.exp_neg, neg_neg]

theorem sphericalFunction_transposeInverse (t : Fin n → ℂ) (y : GL (Fin n) (w.adicCompletion k)) :
    iwasawaSphericalFunction (v := w) t (th y) = iwasawaSphericalFunction (v := w) (fun j => (t (Fin.rev j))⁻¹) y := by
  obtain ⟨a, ha⟩ := exists_iwasawa_exponent w y
  rw [sphericalFunction_eq_of_iwasawa w t (iwasawa_transposeInverse_neg_rev w ha), sphericalFunction_eq_of_iwasawa w _ ha]
  congr 1
  · congr 1
    unfold δnh
    refine Fintype.prod_equiv Fin.revPerm _ _ fun x => ?_
    simp only [Fin.revPerm_apply]
    congr 1
    have hx := x.isLt
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast; ring
  · refine Fintype.prod_equiv Fin.revPerm _ _ fun x => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    rw [_root_.inv_zpow, _root_.zpow_neg]

theorem reps_th {g : GL (Fin n) (w.adicCompletion k)} {J : Finset (GL (Fin n) (w.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup w (Fin n)) g J) : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup w (Fin n)) (th g) (J.image th) := by
  refine ⟨fun j hj => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨u, hu, v, hv, rfl⟩ := hJ.1 j0 hj0
    exact ⟨th u, th_K w hu, th v, th_K w hv, by rw [th_mul, th_mul]⟩
  · obtain ⟨j0, ⟨hj0, hk0⟩, huniq⟩ := hJ.2 (th u) (th_K w hu) (th v) (th_K w hv)
    refine ⟨th j0, ⟨Finset.mem_image_of_mem _ hj0, ?_⟩, ?_⟩
    · have e : (th j0)⁻¹ * (u * th g * v) = th (j0⁻¹ * (th u * g * th v)) := by
        rw [th_mul, th_mul, th_mul, th_inv, th_th, th_th]
      rw [e]; exact th_K w hk0
    · rintro j ⟨hj, hk⟩
      obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.1 hj
      have e : (th j1)⁻¹ * (u * th g * v) = th (j1⁻¹ * (th u * g * th v)) := by
        rw [th_mul, th_mul, th_mul, th_inv, th_th, th_th]
      rw [e] at hk
      have := th_K w hk
      rw [th_th] at this
      rw [huniq j1 ⟨hj1, this⟩]

section gen2
variable {R : Type} [CommRing R]

def trG (x : GL (Fin n) R) : GL (Fin n) R where
  val := x.valᵀ
  inv := (x⁻¹ : GL (Fin n) R).valᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

theorem transposeGL_mul₂ (x y : GL (Fin n) R) : trG (x * y) = trG y * trG x := by
  apply Units.ext; show (x.val * y.val)ᵀ = y.valᵀ * x.valᵀ; rw [Matrix.transpose_mul]

def AntidiagonalMatrix₆ : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => if j = Fin.rev i then 1 else 0

theorem antidiagonalMatrix_mul_apply₂ (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) : ((AntidiagonalMatrix₆ : Matrix (Fin n) (Fin n) R) * M) i j = M (Fin.rev i) j := by
  simp [AntidiagonalMatrix₆, Matrix.mul_apply]

theorem mul_antidiagonalMatrix_apply₄ (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) : (M * (AntidiagonalMatrix₆ : Matrix (Fin n) (Fin n) R)) i j = M i (Fin.rev j) := by
  simp only [AntidiagonalMatrix₆, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; apply hb; rw [h, Fin.rev_rev]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Pm_mul_self_eq_one : (AntidiagonalMatrix₆ : Matrix (Fin n) (Fin n) R) * AntidiagonalMatrix₆ = 1 := by
  ext i j; rw [antidiagonalMatrix_mul_apply₂]; simp [AntidiagonalMatrix₆, Matrix.one_apply, eq_comm]

def LongestWeylElement : GL (Fin n) R := ⟨AntidiagonalMatrix₆, AntidiagonalMatrix₆, Pm_mul_self_eq_one, Pm_mul_self_eq_one⟩

theorem th_eq (x : GL (Fin n) R) : th x = LongestWeylElement * trG x⁻¹ * LongestWeylElement := by
  apply Units.ext; ext i j
  show _ = ((AntidiagonalMatrix₆ : Matrix (Fin n) (Fin n) R) * (x⁻¹ : GL (Fin n) R).valᵀ * (AntidiagonalMatrix₆ : Matrix (Fin n) (Fin n) R)) i j
  rw [th_val, mul_antidiagonalMatrix_apply₄, antidiagonalMatrix_mul_apply₂]; rfl

end gen2

theorem Pg_mem_integralGL : (LongestWeylElement : GL (Fin n) (w.adicCompletion k)) ∈ IntegralGLSubgroup w (Fin n) := by
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩ <;>
  · show ‖(AntidiagonalMatrix₆ : Matrix (Fin n) (Fin n) (w.adicCompletion k)) i j‖ ≤ 1
    simp only [AntidiagonalMatrix₆, Matrix.of_apply]; split_ifs <;> simp

theorem transposeGL_mem_integralGL {x : GL (Fin n) (w.adicCompletion k)} (hx : x ∈ IntegralGLSubgroup w (Fin n)) : trG x ∈ IntegralGLSubgroup w (Fin n) := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => h1 _ _, fun i j => h2 _ _⟩

theorem transposeInverse_mem_doubleCoset_inv (g : GL (Fin n) (w.adicCompletion k)) :
    ∃ a ∈ IntegralGLSubgroup w (Fin n), ∃ b ∈ IntegralGLSubgroup w (Fin n), th g = a * g⁻¹ * b := by
  obtain ⟨k1, hk1, μ, k2, hk2, e⟩ := LocalHarmonicAnalysis.Sph.cartan_dom (v := w) g⁻¹
  have hd : trG (tμ n w μ) = tμ n w μ := by
    apply Units.ext; exact Matrix.diagonal_transpose _
  refine ⟨LongestWeylElement * trG k2 * k1⁻¹, mul_mem (mul_mem (Pg_mem_integralGL w) (transposeGL_mem_integralGL w hk2)) (inv_mem hk1),
    k2⁻¹ * trG k1 * LongestWeylElement, mul_mem (mul_mem (inv_mem hk2) (transposeGL_mem_integralGL w hk1)) (Pg_mem_integralGL w), ?_⟩
  rw [th_eq, e, transposeGL_mul₂, transposeGL_mul₂, hd]; group


theorem localHecke_one_eq_card_mul {F : GL (Fin n) (w.adicCompletion k) → ℂ}
    (hL : ∀ x ∈ IntegralGLSubgroup w (Fin n), ∀ g, F (x * g) = F g) (hR : ∀ x ∈ IntegralGLSubgroup w (Fin n), ∀ g, F (g * x) = F g)
    (g : GL (Fin n) (w.adicCompletion k)) {J : Finset (GL (Fin n) (w.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup w (Fin n)) g J) :
    ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc w g F 1 = (J.card : ℂ) * F g := by
  have hJ' : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO w n) g J := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc
  rw [RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (by group : g = 1 * g * 1) hJ', finsum_mem_coe_finset,
    Finset.sum_image (RamanujanSelberg.HeckeCosetSatake.inj_on hJ'), Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  refine sum_congr rfl fun h hh => ?_
  obtain ⟨kk, hkk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w n) h
  obtain ⟨u, hu, v, hv, e⟩ := hJ.1 h hh
  rw [one_mul, hkk, hR _ (by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact kk.2), e, hR _ hv, hL _ hu]; simp

theorem conj_inv {z : ℂ} (hz : ‖z‖ = 1) : ((starRingEnd ℂ) z)⁻¹ = z := by
  have h : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  rw [eq_inv_of_mul_eq_one_right h, inv_inv]

theorem sph_inv (e : Fin n → ℂ) (he : ∀ i, ‖e i‖ = 1) {F₁ F₂ : GL (Fin n) (w.adicCompletion k) → ℂ}
    (hL₁ : ∀ x ∈ IntegralGLSubgroup w (Fin n), ∀ g, F₁ (x * g) = F₁ g) (hR₁ : ∀ x ∈ IntegralGLSubgroup w (Fin n), ∀ g, F₁ (g * x) = F₁ g)
    (hL₂ : ∀ x ∈ IntegralGLSubgroup w (Fin n), ∀ g, F₂ (x * g) = F₂ g) (hR₂ : ∀ x ∈ IntegralGLSubgroup w (Fin n), ∀ g, F₂ (g * x) = F₂ g)
    (h₁ : ∀ g, ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc w g F₁ 1 = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w e g * F₁ 1)
    (h₂ : ∀ g, ArtinGalois.AutomorphicHeckeAnalysis.Sx.hkLoc w g F₂ 1 = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w (fun i => (starRingEnd ℂ) (e i)) g * F₂ 1)
    (h1 : F₁ 1 = 1) (h2 : F₂ 1 = 1) (g : GL (Fin n) (w.adicCompletion k)) : F₂ g⁻¹ = F₁ g := by
  obtain ⟨J, hJ⟩ := ex_reps (v := w) g
  obtain ⟨a, ha, b, hb, eab⟩ := transposeInverse_mem_doubleCoset_inv w g
  have hinj : Set.InjOn (th (R := w.adicCompletion k) (n := n)) J := fun x _ y _ h => by
    rw [← th_th x, h, th_th]
  have hJ' : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup w (Fin n)) g⁻¹ (J.image th) :=
    reps_congr (inv_mem ha) (inv_mem hb) (by rw [eab]; group) (reps_th w hJ)
  have c1 := localHecke_one_eq_card_mul w hL₁ hR₁ g hJ
  have c2 := localHecke_one_eq_card_mul w hL₂ hR₂ g⁻¹ hJ'
  rw [h₁, h1] at c1
  rw [h₂, h2, Finset.card_image_of_injOn hinj] at c2
  have hc : (J.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne hJ)
  have hl : ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w (fun i => (starRingEnd ℂ) (e i)) g⁻¹ = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w e g := by
    have e2 : (fun j => ((starRingEnd ℂ) (e (Fin.rev j)))⁻¹) = e ∘ Fin.revPerm := by
      funext j; rw [conj_inv (he _)]; rfl
    rw [heckeEigenvalue_eq_sum_sphericalFunction w _ _ hJ', Finset.sum_image hinj]
    simp_rw [sphericalFunction_transposeInverse, e2]
    rw [← heckeEigenvalue_eq_sum_sphericalFunction w _ _ hJ, lamG_comp_perm w (fun i => by
      intro h0; have := he i; rw [h0, norm_zero] at this; exact zero_ne_one this)]
  rw [hl] at c2
  exact mul_left_cancel₀ hc (c2.symm.trans c1)
