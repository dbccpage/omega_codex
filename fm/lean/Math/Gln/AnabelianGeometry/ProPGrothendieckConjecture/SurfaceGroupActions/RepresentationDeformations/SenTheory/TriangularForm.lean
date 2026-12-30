import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.NilpotentFlag

noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open Matrix

section
variable {p : ℕ} [Fact p.Prime]

lemma exists_padicInt_coe_eq_of_norm_le_one (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ∃ z : ℤ_[p], PadicInt.Coe.ringHom z = x :=
  ⟨⟨x, h⟩, rfl⟩

lemma norm_coe_lt_one_iff_toZMod_eq_zero (z : ℤ_[p]) : ‖PadicInt.Coe.ringHom z‖ < 1 ↔ PadicInt.toZMod z = 0 := by
  have e : ‖PadicInt.Coe.ringHom z‖ = ‖z‖ := PadicInt.padic_norm_e_of_padicInt z
  rw [e, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    PadicInt.isUnit_iff]
  constructor
  · intro h h'; linarith
  · intro h; exact lt_of_le_of_ne (PadicInt.norm_le_one z) h

lemma isUnit_of_toZMod_ne_zero₂ (z : ℤ_[p]) (h : PadicInt.toZMod z ≠ 0) : IsUnit z := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  exact h

lemma norm_padicInt_coe_le_one₂ (z : ℤ_[p]) : ‖PadicInt.Coe.ringHom z‖ ≤ 1 := by
  have e : ‖PadicInt.Coe.ringHom z‖ = ‖z‖ := PadicInt.padic_norm_e_of_padicInt z
  rw [e]; exact PadicInt.norm_le_one z

end

theorem adaptedBasisExists_holds₂ : AdaptedBasisExists₃ := by
  intro p _ Γ ι _ _ ρ N hU
  obtain ⟨h1, h2⟩ := hU
  let cZ : Matrix ι ι ℤ_[p] →+* Matrix ι ι ℚ_[p] := (PadicInt.Coe.ringHom (p := p)).mapMatrix
  let mF : Matrix ι ι ℤ_[p] →+* Matrix ι ι (ZMod p) := (PadicInt.toZMod (p := p)).mapMatrix
  choose rZ hrZ' using fun s i j => exists_padicInt_coe_eq_of_norm_le_one (ρ s i j) (h1 s i j)
  let rZ : Γ → Matrix ι ι ℤ_[p] := fun s => Matrix.of (rZ s)
  have hrZ : ∀ s, cZ (rZ s) = ρ s := by
    intro s; ext i j
    simp only [cZ, rZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact hrZ' s i j
  let nb : Γ → Matrix ι ι (ZMod p) := fun s => mF (rZ s - 1)
  have hnb : ∀ l : List Γ, l.length = N → (l.map nb).prod = 0 := by
    intro l hl
    have key : (l.map nb).prod = mF (l.map fun s => rZ s - 1).prod := by
      rw [map_list_prod, List.map_map]; rfl
    have key2 : (l.map fun s => ρ s - 1).prod = cZ (l.map fun s => rZ s - 1).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      apply List.map_congr_left
      intro s _
      simp only [Function.comp_apply, map_sub, map_one, hrZ]
    ext i j
    rw [key, Matrix.zero_apply]
    have := h2 l hl i j
    rw [key2] at this
    exact (norm_coe_lt_one_iff_toZMod_eq_zero _).mp this
  obtain ⟨b, k, hk⟩ := exists_basis_strictly_triangular_of_prod_eq_zero nb N hnb
  let Pb : Matrix ι ι (ZMod p) := (Pi.basisFun (ZMod p) ι).toMatrix b
  let Qb : Matrix ι ι (ZMod p) := b.toMatrix (Pi.basisFun (ZMod p) ι)
  have hQP : Qb * Pb = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun (ZMod p) ι)
  have hPQ : Pb * Qb = 1 := mul_eq_one_comm.mp hQP
  have hent : ∀ s i j, (Qb * nb s * Pb) i j = b.repr (nb s *ᵥ b j) i := by
    intro s i j
    have hc : Pb *ᵥ Pi.single j 1 = b j := by
      ext r
      rw [Matrix.mulVec_single_one]
      simp [Pb, Module.Basis.toMatrix_apply]
    have hq : ∀ w, Qb *ᵥ w = ⇑(b.repr w) := by
      intro w
      have := Module.Basis.toMatrix_mulVec_repr (b := Pi.basisFun (ZMod p) ι) (b' := b) w
      rw [← this]
      congr 1
    calc (Qb * nb s * Pb) i j = ((Qb * nb s * Pb) *ᵥ Pi.single j 1) i := by
          rw [Matrix.mulVec_single_one]; rfl
      _ = b.repr (nb s *ᵥ b j) i := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc, hq]
  let lz : ZMod p → ℤ_[p] := fun x => ((x.val : ℕ) : ℤ_[p])
  have hlz : ∀ x, PadicInt.toZMod (lz x) = x := by
    intro x; simp [lz]
  let PZ : Matrix ι ι ℤ_[p] := Pb.map lz
  let QZ : Matrix ι ι ℤ_[p] := Qb.map lz
  have hPr : mF PZ = Pb := by ext i j; simp [mF, PZ, hlz]
  have hQr : mF QZ = Qb := by ext i j; simp [mF, QZ, hlz]
  have hdet : IsUnit PZ.det := by
    apply isUnit_of_mul_isUnit_right (x := QZ.det)
    rw [← Matrix.det_mul]
    apply isUnit_of_toZMod_ne_zero₂
    rw [RingHom.map_det]
    change (mF (QZ * PZ)).det ≠ 0
    rw [map_mul, hPr, hQr, hQP, Matrix.det_one]
    exact one_ne_zero
  let U : (Matrix ι ι ℤ_[p])ˣ := Matrix.nonsingInvUnit PZ hdet
  have hU1 : U.1 = PZ := rfl
  have hUi : U⁻¹.1 * PZ = 1 := by rw [← hU1]; exact U.inv_mul
  have hVr : mF U⁻¹.1 = Qb := by
    have e1 : mF U⁻¹.1 * Pb = 1 := by rw [← hPr, ← map_mul, hUi, map_one]
    calc mF U⁻¹.1 = mF U⁻¹.1 * (Pb * Qb) := by rw [hPQ, Matrix.mul_one]
      _ = (mF U⁻¹.1 * Pb) * Qb := by rw [Matrix.mul_assoc]
      _ = Qb := by rw [e1, Matrix.one_mul]
  let P : GL ι ℚ_[p] := Units.map cZ.toMonoidHom U
  have hP1 : P.1 = cZ PZ := rfl
  have hPi : P⁻¹.1 = cZ U⁻¹.1 := rfl
  refine ⟨P, k, fun i j => ⟨?_, ?_⟩, fun s i j hij => ?_⟩
  · rw [hP1]; exact norm_padicInt_coe_le_one₂ _
  · rw [hPi]; exact norm_padicInt_coe_le_one₂ _
  · have e2 : P⁻¹.1 * ρ s * P.1 - 1 = cZ (U⁻¹.1 * (rZ s - 1) * PZ) := by
      rw [hP1, hPi, ← hrZ s, ← map_mul, ← map_mul, ← map_one cZ, ← map_sub]
      congr 1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUi]
    rw [e2]
    change ‖PadicInt.Coe.ringHom ((U⁻¹.1 * (rZ s - 1) * PZ) i j)‖ < 1
    rw [norm_coe_lt_one_iff_toZMod_eq_zero]
    change mF (U⁻¹.1 * (rZ s - 1) * PZ) i j = 0
    rw [map_mul, map_mul, hVr, hPr]
    change (Qb * nb s * Pb) i j = 0
    rw [hent]
    exact hk s i j hij

end ProPGrothendieck.SurfaceGroupOuterActions.C
