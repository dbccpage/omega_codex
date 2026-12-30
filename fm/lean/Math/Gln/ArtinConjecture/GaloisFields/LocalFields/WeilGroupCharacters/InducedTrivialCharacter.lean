import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.InducedTraces
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.InducedRepresentationSpan

def rho (x : LF) (n : ℕ) (u : ℂˣ) : x.W →* Mat n :=
  { toFun := fun w => Matrix.diagonal fun i : Fin n => (((u ^ (i : ℕ)) ^ deg w : ℂˣ) : ℂ)
    map_one' := by simp [deg]
    map_mul' := fun a b => by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      rw [← Units.val_mul, ← zpow_add]
      rfl }

theorem rho_eq_one {x : LF} {n : ℕ} {u : ℂˣ} (hu : u ^ n = 1) {w : x.W} (h : (n : ℤ) ∣ deg w) : rho x n u w = 1 := by
  obtain ⟨k, hk⟩ := h
  show Matrix.diagonal _ = _
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  rw [hk, zpow_mul, zpow_natCast, pow_right_comm, hu, one_pow, one_zpow, Units.val_one]

theorem rho_pow_n {x : LF} {n : ℕ} {u : ℂˣ} (hu : u ^ n = 1) (w : x.W) : rho x n u w ^ n = 1 := by
  rw [← map_pow]
  refine rho_eq_one hu ?_
  rw [ArtinGaloisProofs.SmallnessUnderOperations.deg_pow]
  exact dvd_mul_right _ _

theorem smooth_rho (x : LF) (n : ℕ) (u : ℂˣ) : IsOpen {w : x.W | rho x n u w = 1} := by
  have h : {w : x.W | rho x n u w = 1} = (fun w : x.W => w.1.2) ⁻¹'
      {d : Multiplicative ℤ | Matrix.diagonal (fun i : Fin n => (((u ^ (i : ℕ)) ^ d.toAdd : ℂˣ) : ℂ)) = 1} := rfl
  rw [h]
  exact (isOpen_discrete _).preimage (continuous_snd.comp continuous_subtype_val)

theorem isSemisimple_inducedRep {x : LF} {n : ℕ} (hn : 0 < n) {u : ℂˣ} (hu : u ^ n = 1) (w : x.W) :
    Module.End.IsSemisimple (rho x n u w).mulVecLin := by
  have hs : Squarefree (Polynomial.X ^ n - 1 : Polynomial ℂ) := by
    refine Polynomial.Separable.squarefree ?_
    exact Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hn.ne') one_ne_zero
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hs ?_
  have h1 : (Matrix.toLinAlgEquiv' (rho x n u w)) ^ n = 1 := by
    rw [← map_pow, rho_pow_n hu, map_one]
  have h2 : (rho x n u w).mulVecLin = Matrix.toLinAlgEquiv' (rho x n u w) := rfl
  rw [h2, map_sub, map_pow, Polynomial.aeval_X, map_one, h1, sub_self]

def U (x : LF) (n : ℕ) (hn : 0 < n) (u : ℂˣ) (hu : u ^ n = 1) : WD x n where
  ρ := rho x n u
  N := 0
  smooth := smooth_rho x n u
  nil := IsNilpotent.zero
  rel := by intro w; simp
  ss := isSemisimple_inducedRep hn hu

def col (n : ℕ) : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun _ _ => 1

theorem span_top {x : LF} {n : ℕ} {u : ℂˣ} (hu : IsPrimitiveRoot u n) {Φ : x.W} (hΦ : deg Φ = -1) :
    ⨆ w, LinearMap.range (rho x n u w * col n).mulVecLin = ⊤ := by
  let z : Fin n → ℂ := fun i => (((u⁻¹) ^ (i : ℕ) : ℂˣ) : ℂ)
  have hz : Function.Injective z := fun i k h =>
    Fin.ext (hu.inv.pow_inj i.isLt k.isLt (Units.ext h))
  have hd : IsUnit (Matrix.vandermonde z) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hz))
  rw [eq_top_iff]
  intro v _
  obtain ⟨b, rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit.2 hd) v
  have e : Matrix.vandermonde z *ᵥ b = ∑ k : Fin n, (rho x n u (Φ ^ (k : ℕ)) * col n).mulVecLin (fun _ => b k) := by
    funext i
    simp only [Finset.sum_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    show _ = (Matrix.diagonal (fun i : Fin n => (((u ^ (i : ℕ)) ^ deg (Φ ^ (k : ℕ)) : ℂˣ) : ℂ)) * col n) i 0 * b k
    rw [Matrix.diagonal_mul, ArtinGaloisProofs.SmallnessUnderOperations.deg_pow, hΦ, Matrix.vandermonde_apply]
    simp [z, col, zpow_neg, inv_pow]
  rw [e]
  exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem (Φ ^ (k : ℕ)) ⟨_, rfl⟩

end ArtinGaloisProofs.InducedRepresentationSpan

theorem ArtinGalois.EllipticWhittakerLocal.e3IndOne_holds : ArtinGalois.EllipticWhittakerLocal.E3IndOne := by
  unfold ArtinGalois.EllipticWhittakerLocal.E3IndOne ArtinGalois.EllipticWhittakerLocal.IndOneSt
  rintro - hSan x y j n θ ⟨hdeg, hn, hq⟩ hθ
  obtain ⟨Φ, hΦ⟩ := (hSan.1 x).2.2
  have h0 : n ≠ 0 := Nat.pos_iff_ne_zero.1 hn
  have hζ := Complex.isPrimitiveRoot_exp n h0
  let u : ℂˣ := (hζ.isUnit h0).unit
  have hu : IsPrimitiveRoot u n := by
    rw [← IsPrimitiveRoot.coe_units_iff]
    exact hζ
  have hN : θ.N = 0 := by
    obtain ⟨k, hk⟩ := θ.nil
    ext a b
    have h1 : θ.N = θ.N 0 0 • (1 : Mat 1) := by
      ext a b; fin_cases a; fin_cases b; simp
    rw [h1, smul_pow, one_pow] at hk
    have h2 : θ.N 0 0 ^ k = 0 := by simpa using congrFun (congrFun hk 0) 0
    fin_cases a; fin_cases b
    exact pow_eq_zero_iff'.1 h2 |>.1
  refine ⟨ArtinGaloisProofs.InducedRepresentationSpan.U x n hn u hu.pow_eq_one, by simp [hdeg], fun _ => ArtinGaloisProofs.InducedRepresentationSpan.col n, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [iSup_const]
    exact ArtinGaloisProofs.InducedRepresentationSpan.span_top hu hΦ
  · simp [ArtinGaloisProofs.InducedRepresentationSpan.U, hN]
  · intro w' w hi
    have hw : (n : ℤ) ∣ deg w := ⟨deg w', ArtinGaloisProofs.SmallnessUnderOperations.deg_im j hq hi⟩
    simp only [ArtinGaloisProofs.InducedRepresentationSpan.U]
    rw [ArtinGaloisProofs.InducedRepresentationSpan.rho_eq_one hu.pow_eq_one hw, hθ, Matrix.one_mul, Matrix.mul_one]
