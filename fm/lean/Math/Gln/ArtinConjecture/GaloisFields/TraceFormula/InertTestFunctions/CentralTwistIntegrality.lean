import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertObjects
import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.LocalNormContinuity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertCentralTwistIntegrality
open ArtinGalois.EllipticWhittakerLocal

theorem mem_integralGL_iff_norm_entries_le_one {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) {N : ℕ} (g : GL (Fin N) (w.adicCompletion k)) :
    g ∈ RamanujanSelberg.KO w N ↔ (∀ a b, ‖g.val a b‖ ≤ 1) ∧ ∀ a b, ‖(g⁻¹).val a b‖ ≤ 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun a b => (ArtinGaloisProofs.rks_nu.mem_int_iff w _).1 (u.val a b).2, fun a b => ?_⟩
    rw [← map_inv]
    exact (ArtinGaloisProofs.rks_nu.mem_int_iff w _).1 ((u⁻¹).val a b).2
  · rintro ⟨h1, h2⟩
    let f := (w.adicCompletionIntegers k).subtype
    let A : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) :=
      of fun a b => ⟨g.val a b, (ArtinGaloisProofs.rks_nu.mem_int_iff w _).2 (h1 a b)⟩
    let B : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) :=
      of fun a b => ⟨(g⁻¹).val a b, (ArtinGaloisProofs.rks_nu.mem_int_iff w _).2 (h2 a b)⟩
    have hA : A.map f = g.val := by ext; rfl
    have hB : B.map f = (g⁻¹).val := by ext; rfl
    have hinj : Function.Injective (fun M : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) => M.map f) :=
      Matrix.map_injective Subtype.val_injective
    have hAB : A * B = 1 := hinj (by
      simp only; rw [Matrix.map_mul, hA, hB, Units.mul_inv, Matrix.map_one _ f.map_zero f.map_one])
    have hBA : B * A = 1 := hinj (by
      simp only; rw [Matrix.map_mul, hA, hB, Units.inv_mul, Matrix.map_one _ f.map_zero f.map_one])
    exact ⟨⟨A, B, hAB, hBA⟩, Units.ext hA⟩

theorem inv_diag {K : Type} [Field K] {N : ℕ} (d : Fin N → K) (E : Matrix (Fin N) (Fin N) K) (h : diagonal d * E = 1) :
    E = diagonal fun a => (d a)⁻¹ := by
  have he : ∀ a b, d a * E a b = if a = b then 1 else 0 := fun a b => by
    have := congrFun (congrFun h a) b
    rwa [diagonal_mul, one_apply] at this
  have hd : ∀ a, d a ≠ 0 := fun a h0 => by have := he a a; rw [h0, zero_mul, if_pos rfl] at this; exact zero_ne_one this
  ext a b
  rw [diagonal_apply]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl]; have := he a a; rw [if_pos rfl] at this
    exact eq_inv_of_mul_eq_one_right this
  · rw [if_neg hab]; have := he a b; rw [if_neg hab] at this
    exact (mul_eq_zero.1 this).resolve_left (hd a)

theorem int_of_twist {K : Type} [NormedField K] {N : ℕ} (M Z : GL (Fin N) K) (zw : K) (hZ : Z.val = diagonal fun _ => zw)
    (hn : ∀ a b, ‖(M⁻¹).val a b‖ = ‖M.val a b‖) (h1 : ∀ a b, ‖(Z * M).val a b‖ ≤ 1)
    (h2 : ∀ a b, ‖((Z * M)⁻¹).val a b‖ ≤ 1) : ∀ a b, ‖M.val a b‖ ≤ 1 := by
  intro a b
  have hZi : (Z⁻¹).val = diagonal fun _ => zw⁻¹ := inv_diag _ _ (by rw [← hZ, Units.mul_inv])
  have hz : zw ≠ 0 := by
    intro h0
    have := congrFun (congrFun (Units.mul_inv Z) a) a
    rw [hZ, h0, diagonal_mul, one_apply, if_pos rfl, zero_mul] at this
    exact zero_ne_one this
  have e1 : (Z * M).val a b = zw * M.val a b := by rw [Units.val_mul, hZ, diagonal_mul]
  have e2 : ((Z * M)⁻¹).val a b = (M⁻¹).val a b * zw⁻¹ := by
    rw [_root_.mul_inv_rev, Units.val_mul, hZi, mul_diagonal]
  have i1 := h1 a b
  have i2 := h2 a b
  rw [e1, norm_mul] at i1
  rw [e2, norm_mul, norm_inv, hn] at i2
  have hzp : 0 < ‖zw‖ := norm_pos_iff.2 hz
  have hm := norm_nonneg (M.val a b)
  by_contra hc
  replace hc := not_le.1 hc
  have : ‖M.val a b‖ * ‖M.val a b‖ = (‖zw‖ * ‖M.val a b‖) * (‖M.val a b‖ * ‖zw‖⁻¹) := by
    field_simp
  nlinarith [mul_le_mul i1 i2 (by positivity) zero_le_one]

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem loc {N : ℕ} (tw yG : GL (Fin N) Q.x.K) (hd : tw.val.IsDiag) (hy : Q.InLocalSymmetricSpace yG.val) (a b : Fin N) :
    ‖(Q.act yG.val tw.val) a b‖ = ‖(tw⁻¹ * yG * tw).val a b‖ ∧
      ‖((tw⁻¹ * yG * tw)⁻¹).val a b‖ = ‖(tw⁻¹ * yG * tw).val a b‖ := by
  set d := diag tw.val
  have hD : tw.val = diagonal d := hd.diagonal_diag.symm
  have hE : (tw⁻¹).val = diagonal fun a => (d a)⁻¹ := inv_diag d _ (by rw [← hD]; exact Units.mul_inv tw)
  have hyi : (yG⁻¹).val = Q.entrywiseConjugate yG.val := by
    rw [Matrix.coe_units_inv]; exact Matrix.inv_eq_right_inv hy
  have hbar : Q.entrywiseConjugate tw.val = diagonal fun a => Q.σ (d a) := by
    rw [hD]; exact Matrix.diagonal_map (map_zero Q.σ)
  have hσ := ArtinGaloisProofs.InertUnramifiedVector.norm_σ Q
  have e0 : (tw⁻¹ * yG * tw).val a b = (d a)⁻¹ * yG.val a b * d b := by
    rw [Units.val_mul, Units.val_mul, hE, hD, mul_diagonal, diagonal_mul]
  refine ⟨?_, ?_⟩
  · rw [e0, QL.act, ← Matrix.coe_units_inv, hE, hbar, mul_diagonal, diagonal_mul, norm_mul, norm_mul, norm_mul,
      norm_mul, hσ]
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc, Units.val_mul, Units.val_mul, hE, hD, hyi, mul_diagonal,
      diagonal_mul, e0, QL.entrywiseConjugate, Matrix.map_apply, norm_mul, norm_mul, norm_mul, norm_mul, hσ]

end ArtinGaloisProofs.InertCentralTwistIntegrality
