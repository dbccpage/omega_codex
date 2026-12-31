import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Symmetry
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalEigenvalueInverseRoots
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph Equiv ArtinGaloisProofs.a12_satake

section gen
variable {R : Type} [CommRing R] {n : ℕ}

def th : GL (Fin n) R →* GL (Fin n) R where
  toFun g := ⟨((g⁻¹ : GL (Fin n) R).val.submatrix Fin.revPerm Fin.revPerm)ᵀ,
    (g.val.submatrix Fin.revPerm Fin.revPerm)ᵀ, by
      rw [← transpose_mul, submatrix_mul_equiv, Units.mul_inv, submatrix_one_equiv, transpose_one], by
      rw [← transpose_mul, submatrix_mul_equiv, Units.inv_mul, submatrix_one_equiv, transpose_one]⟩
  map_one' := by ext i j; simp [one_apply, eq_comm]
  map_mul' g h := by
    ext i j
    show ((((g * h)⁻¹ : GL (Fin n) R).val.submatrix Fin.revPerm Fin.revPerm)ᵀ) i j =
      (((g⁻¹ : GL (Fin n) R).val.submatrix Fin.revPerm Fin.revPerm)ᵀ *
        ((h⁻¹ : GL (Fin n) R).val.submatrix Fin.revPerm Fin.revPerm)ᵀ) i j
    rw [← transpose_mul, submatrix_mul_equiv, _root_.mul_inv_rev, Units.val_mul]

theorem th_apply (g : GL (Fin n) R) (i j : Fin n) :
    (th g).val i j = (g⁻¹ : GL (Fin n) R).val (Fin.rev j) (Fin.rev i) := by
  simp [th]

theorem th_inv_apply (g : GL (Fin n) R) (i j : Fin n) :
    ((th g)⁻¹ : GL (Fin n) R).val i j = g.val (Fin.rev j) (Fin.rev i) := by
  rw [← map_inv, th_apply, inv_inv]

theorem th_th (g : GL (Fin n) R) : th (th g) = g := by
  ext i j
  rw [th_apply, th_inv_apply, Fin.rev_rev, Fin.rev_rev]

theorem th_inj : Function.Injective (th : GL (Fin n) R → GL (Fin n) R) := fun a b h => by
  rw [← th_th a, h, th_th]

theorem L1 (a : Fin n → Fin n) (M : Matrix (Fin n) (Fin n) R) :
    (1 : Matrix (Fin n) (Fin n) R).submatrix a id * M = M.submatrix a id := by
  ext i j; simp [mul_apply, one_apply]

theorem L2 (b : Fin n → Fin n) (M : Matrix (Fin n) (Fin n) R) :
    M * (1 : Matrix (Fin n) (Fin n) R).submatrix id b = M.submatrix id b := by
  ext i j; simp [mul_apply, one_apply]

theorem P_eq : (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id = (1 : Matrix (Fin n) (Fin n) R).submatrix id Fin.rev := by
  ext i j
  simp only [submatrix_apply, id, one_apply]
  have : Fin.rev i = j ↔ i = Fin.rev j := ⟨fun h => by rw [← h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
  simp only [this]

theorem PP : (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id * (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id = 1 := by
  rw [L1]; ext i j
  show (1 : Matrix (Fin n) (Fin n) R) (Fin.rev (Fin.rev i)) j = (1 : Matrix (Fin n) (Fin n) R) i j
  rw [Fin.rev_rev]

def pr : GL (Fin n) R := ⟨(1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id,
  (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id, PP, PP⟩

theorem longWeyl_conj_diagonal (t : Fin n → Rˣ) : pr * dg t * pr⁻¹ = dg (t ∘ Fin.rev) := by
  ext i j
  show ((1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id * (dg t).val *
    (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id) i j = (dg (t ∘ Fin.rev)).val i j
  rw [L1, P_eq, L2]
  simp only [dg, submatrix_apply, id, diagonal_apply, Fin.rev_inj, Function.comp_apply]

theorem transposeInverse_diagonal_inv (t : Fin n → Rˣ) : (th (dg t))⁻¹ = dg (t ∘ Fin.rev) := by
  ext i j
  rw [th_inv_apply]
  by_cases h : i = j
  · subst h; simp [dg]
  · have h' : Fin.rev j ≠ Fin.rev i := fun e => h (Fin.rev_inj.1 e).symm
    simp [dg, h, h']

end gen

variable {k : Type} [Field k] [NumberField k] {n : ℕ} (w : RamanujanSelberg.Pl k)

theorem th_mem {g : GL (Fin n) (w.adicCompletion k)} (h : g ∈ IntegralGLSubgroup w (Fin n)) : th g ∈ IntegralGLSubgroup w (Fin n) := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 h
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => by rw [th_apply]; exact h2 _ _, fun i j => by rw [th_inv_apply]; exact h1 _ _⟩

theorem th_mem_iff {g : GL (Fin n) (w.adicCompletion k)} : th g ∈ IntegralGLSubgroup w (Fin n) ↔ g ∈ IntegralGLSubgroup w (Fin n) :=
  ⟨fun h => th_th g ▸ th_mem w h, th_mem w⟩

theorem proj_mem₂ : (pr : GL (Fin n) (w.adicCompletion k)) ∈ IntegralGLSubgroup w (Fin n) := by
  have h : ∀ i j, ‖((1 : Matrix (Fin n) (Fin n) (w.adicCompletion k)).submatrix Fin.rev id) i j‖ ≤ 1 := fun i j => by
    simp only [submatrix_apply, id, one_apply]; split_ifs <;> simp
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨h, h⟩

theorem Iw_th_neg_rev {y : GL (Fin n) (w.adicCompletion k)} {a : Fin n → ℤ} (h : ArtinGalois.AutomorphicAnalyticInputs.InIwasawaCell w y a) :
    ArtinGalois.AutomorphicAnalyticInputs.InIwasawaCell w (th y) (fun i => -a (Fin.rev i)) := by
  obtain ⟨b, hb, hbk, hv⟩ := h
  have hbi : ∀ i j : Fin n, j < i → (b⁻¹ : GL (Fin n) (w.adicCompletion k)).val i j = 0 := fun i j hij => by
    have := b.invertible
    rw [Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hb (by exact hij)
  have key : ∀ r, (b⁻¹ : GL (Fin n) (w.adicCompletion k)).val r r * b.val r r = 1 := fun r => by
    have : ((b⁻¹ * b : GL (Fin n) (w.adicCompletion k)).val) r r = (1 : GL (Fin n) (w.adicCompletion k)).val r r := by
      rw [inv_mul_cancel]
    rw [Units.val_mul, mul_apply, Units.val_one, one_apply_eq, Finset.sum_eq_single r] at this
    · exact this
    · intro x _ hx
      rcases lt_or_gt_of_ne hx with h | h
      · rw [hbi r x h, zero_mul]
      · rw [hb (by exact h), mul_zero]
    · intro h; exact absurd (mem_univ r) h
  refine ⟨th b, fun i j hij => ?_, ?_, fun i => ?_⟩
  · rw [th_apply]; exact hbi _ _ (Fin.rev_lt_rev.2 hij)
  · rw [← map_inv, ← map_mul, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, th_mem_iff w, ← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hbk
  · rw [th_apply, neg_neg]
    have hk := congrArg Valued.v (key (Fin.rev i))
    rw [map_mul, map_one, hv] at hk
    rw [eq_inv_of_mul_eq_one_left hk, WithZero.exp_neg, inv_inv]

theorem sphericalVector_transposeInverse (t : Fin n → ℂ) (y : GL (Fin n) (w.adicCompletion k)) :
    iwasawaSphericalFunction (v := w) t (th y) = iwasawaSphericalFunction (v := w) (fun i => (t (Fin.rev i))⁻¹) y := by
  obtain ⟨a, ha⟩ := exists_iwasawa_exponent w y
  rw [sphericalFunction_eq_of_iwasawa w t (Iw_th_neg_rev w ha), sphericalFunction_eq_of_iwasawa w _ ha]
  congr 1
  · congr 1
    unfold δnh
    conv_lhs => rw [← Equiv.prod_comp Fin.revPerm]
    refine prod_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    congr 1
    have := i.2
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast; ring
  · conv_lhs => rw [← Equiv.prod_comp Fin.revPerm]
    refine prod_congr rfl fun i _ => ?_
    simp [_root_.zpow_neg]

theorem reps_th {g : GL (Fin n) (w.adicCompletion k)} {J : Finset (GL (Fin n) (w.adicCompletion k))}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup w (Fin n)) g J) : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup w (Fin n)) (th g) (J.image th) := by
  refine ⟨fun j hj => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨j0, hj0, rfl⟩ := mem_image.1 hj
    obtain ⟨u, hu, v, hv, rfl⟩ := hJ.1 j0 hj0
    exact ⟨th u, th_mem w hu, th v, th_mem w hv, by rw [map_mul, map_mul]⟩
  · have e : ∀ j : GL (Fin n) (w.adicCompletion k), (th j)⁻¹ * (u * th g * v) = th (j⁻¹ * (th u * g * th v)) :=
      fun j => by simp only [map_mul, map_inv, th_th]
    obtain ⟨j, ⟨hj, hjk⟩, huniq⟩ := hJ.2 (th u) (th_mem w hu) (th v) (th_mem w hv)
    refine ⟨th j, ⟨mem_image_of_mem _ hj, ?_⟩, ?_⟩
    · rw [e, th_mem_iff]; exact hjk
    · rintro j' ⟨hj', hk'⟩
      obtain ⟨j1, hj1, rfl⟩ := mem_image.1 hj'
      rw [e, th_mem_iff] at hk'
      rw [huniq j1 ⟨hj1, hk'⟩]

theorem sphericalEigenvalue_transposeInverse (t : Fin n → ℂ) (g : GL (Fin n) (w.adicCompletion k)) :
    ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t (th g) = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w (fun i => (t (Fin.rev i))⁻¹) g := by
  obtain ⟨J, hJ⟩ := ex_reps (v := w) g
  rw [heckeEigenvalue_eq_sum_sphericalFunction w t _ (reps_th w hJ), heckeEigenvalue_eq_sum_sphericalFunction w _ g hJ, sum_image fun a _ b _ e => th_inj e]
  exact sum_congr rfl fun h _ => sphericalVector_transposeInverse w t h

theorem sphericalEigenvalue_doubleCoset (t : Fin n → ℂ) (g : GL (Fin n) (w.adicCompletion k)) {a b : GL (Fin n) (w.adicCompletion k)}
    (ha : a ∈ IntegralGLSubgroup w (Fin n)) (hb : b ∈ IntegralGLSubgroup w (Fin n)) : ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t (a * g * b) = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t g := by
  obtain ⟨J, hJ⟩ := ex_reps (v := w) g
  rw [heckeEigenvalue_eq_sum_sphericalFunction w t _ (reps_congr ha hb rfl hJ), heckeEigenvalue_eq_sum_sphericalFunction w t g hJ]

theorem transposeInverse_mem_doubleCoset_inv₂ (g : GL (Fin n) (w.adicCompletion k)) :
    ∃ a ∈ IntegralGLSubgroup w (Fin n), ∃ b ∈ IntegralGLSubgroup w (Fin n), th g = a * g⁻¹ * b := by
  obtain ⟨k1, hk1, t, k2, hk2, e⟩ := cartan_GL (v := w) g⁻¹
  have hd : dg t = k1⁻¹ * g⁻¹ * k2⁻¹ := by rw [e]; group
  refine ⟨(th k2)⁻¹ * pr * k1⁻¹, mul_mem (mul_mem (inv_mem (th_mem w hk2)) (proj_mem₂ w)) (inv_mem hk1),
    k2⁻¹ * pr⁻¹ * (th k1)⁻¹, mul_mem (mul_mem (inv_mem hk2) (inv_mem (proj_mem₂ w))) (inv_mem (th_mem w hk1)), ?_⟩
  have h1 : th g = (th k2)⁻¹ * (th (dg t))⁻¹ * (th k1)⁻¹ := by
    calc th g = th ((g⁻¹)⁻¹) := by rw [inv_inv]
      _ = _ := by rw [e, map_inv, map_mul, map_mul]; group
  rw [h1, transposeInverse_diagonal_inv, ← longWeyl_conj_diagonal, hd]; group

theorem sphericalEigenvalue_inv_inv {t : Fin n → ℂ} (ht : NZt t) (g : GL (Fin n) (w.adicCompletion k)) :
    ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w (fun i => (t i)⁻¹) g⁻¹ = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ w t g := by
  obtain ⟨a, ha, b, hb, e⟩ := transposeInverse_mem_doubleCoset_inv₂ w g
  have e2 : g⁻¹ = a⁻¹ * th g * b⁻¹ := by rw [e]; group
  rw [e2, sphericalEigenvalue_doubleCoset w _ _ (inv_mem ha) (inv_mem hb), sphericalEigenvalue_transposeInverse]
  have : (fun i => ((fun i => (t i)⁻¹) (Fin.rev i))⁻¹) = t ∘ Fin.revPerm := by
    funext i; simp
  rw [this, lamG_comp_perm w ht]

end ArtinGaloisProofs.SphericalEigenvalueInverseRoots
