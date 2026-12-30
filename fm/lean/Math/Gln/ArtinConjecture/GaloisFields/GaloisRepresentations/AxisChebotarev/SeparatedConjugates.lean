import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.PowersInLimitField
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AugmentationLimit
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)
open ArtinGalois.Fam

lemma sep {p : ℕ} [hp : Fact p.Prime] (V : ℕ) (hV : V ≠ 0) : ∃ m0 : ℕ, ∀ a : Fin p → ℤ_[p],
    ∃ y : Fin p → ℤ_[p], Function.Injective fun x => PadicInt.toZModPow m0 (a x - (V : ℤ_[p]) * y x) := by
  set v := V.factorization p
  set w := V / p ^ v
  have hVw : (V : ℤ_[p]) = (p : ℤ_[p]) ^ v * w := by exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self V p).symm
  have hwu : IsUnit (w : ℤ_[p]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (Nat.not_dvd_ordCompl hp.out hV)))
  have hpos : 0 < p ^ v := pow_pos hp.out.pos v
  have : NeZero (p ^ v) := ⟨hpos.ne'⟩
  refine ⟨v + 1, fun a => ?_⟩
  have hq : ∀ x, ∃ q : ℤ_[p], a x = ((PadicInt.toZModPow v (a x)).val : ℤ_[p]) + (p : ℤ_[p]) ^ v * q := by
    intro x
    have : a x - ((PadicInt.toZModPow v (a x)).val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) v) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at this
    obtain ⟨q, hq⟩ := this
    exact ⟨q, by linear_combination -hq⟩
  choose q hq using hq
  set u := hwu.unit
  have hu : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * w = 1 := by
    rw [show (w : ℤ_[p]) = (u : ℤ_[p]) from hwu.unit_spec.symm]; exact Units.inv_mul u
  refine ⟨fun x => ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (q x - (x.val : ℤ_[p])), ?_⟩
  have key : ∀ x, a x - V * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (q x - (x.val : ℤ_[p]))) =
      (((PadicInt.toZModPow v (a x)).val + p ^ v * x.val : ℕ) : ℤ_[p]) := by
    intro x
    rw [hVw]; push_cast
    linear_combination hq x - (p : ℤ_[p]) ^ v * (q x - (x.val : ℤ_[p])) * hu
  intro x x' h
  simp only at h
  rw [key x, key x', map_natCast, map_natCast] at h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have hb : ∀ z : Fin p, (PadicInt.toZModPow v (a z)).val + p ^ v * z.val < p ^ (v + 1) := by
    intro z
    have h1 := ZMod.val_lt (PadicInt.toZModPow (p := p) v (a z))
    have h2 : z.val + 1 ≤ p := z.isLt
    calc (PadicInt.toZModPow v (a z)).val + p ^ v * z.val < p ^ v + p ^ v * z.val := by omega
      _ = p ^ v * (z.val + 1) := by ring
      _ ≤ p ^ v * p := Nat.mul_le_mul_left _ h2
      _ = p ^ (v + 1) := by ring
  rw [Nat.mod_eq_of_lt (hb x), Nat.mod_eq_of_lt (hb x')] at h
  have hd : ∀ z : Fin p, ((PadicInt.toZModPow v (a z)).val + p ^ v * z.val) / p ^ v = z.val := by
    intro z
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add]
  apply Fin.ext
  rw [← hd x, ← hd x', h]

variable {B : Base} {D : Datum B} (A : F0 D)

lemma coordinate_mul_eq_add (x : Fin B.p) {g h : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) (hh : h ∈ Gal A.TildeCompositumField) :
    A.xj x (g * h) = A.xj x g + A.xj x h := by
  unfold F0.xj
  rw [show (A.t x)⁻¹ * (g * h) * A.t x = cj A x g * cj A x h by simp only [cj]; group]
  exact ArtinGaloisProofs.F8E_8b.a_mul A (ArtinGaloisProofs.F8E_8b.mem_gal_kF_sup_M_of_mem_gal_Kt A (conjugate_mem_gal A x hg)) (ArtinGaloisProofs.F8E_8b.mem_gal_kF_sup_M_of_mem_gal_Kt A (conjugate_mem_gal A x hh))

lemma coordinate_inv (x : Fin B.p) {g : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) : A.xj x g⁻¹ = -A.xj x g := by
  have h := coordinate_mul_eq_add A x (inv_mem hg) hg
  rw [inv_mul_cancel] at h
  have h1 : A.xj x 1 = 0 := by
    unfold F0.xj; rw [mul_one, inv_mul_cancel]; exact ArtinGaloisProofs.F8E_8b.a_one A
  rw [h1] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma xj_pow_eq_nsmul (x : Fin B.p) {g : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) (e : ℕ) : A.xj x (g ^ e) = e • A.xj x g := by
  induction e with
  | zero => simp only [pow_zero, zero_smul]; unfold F0.xj; rw [mul_one, inv_mul_cancel]; exact ArtinGaloisProofs.F8E_8b.a_one A
  | succ k ih => rw [pow_succ, coordinate_mul_eq_add A x (pow_mem hg k) hg, ih, succ_nsmul]

lemma choose_sep (hF : AxisWeightMapUnique) (N : Fld) (hN : FiniteDimensional ℚ N) (e : ℕ) (he : 0 < e) :
    ∃ (i0 : Fin A.dW) (m0 : ℕ), ∀ σ ∈ Gal A.TildeCompositumField, ∃ h ∈ Gal N ⊓ Gal A.TildeCompositumField,
      Function.Injective fun x => PadicInt.toZModPow m0 (A.xj x (σ * (h ^ e)⁻¹)⁻¹ i0) := by
  obtain ⟨j, hj, -⟩ := (hF B D A).1
  obtain ⟨hinj, hfi⟩ := (hF B D A).2 j hj
  obtain ⟨i0⟩ := ArtinGaloisProofs.F8E_8b.nonempty_fin_weightRank_of_injective A j hinj
  have : NumberField N := { to_charZero := inferInstance, to_finiteDimensional := hN }
  obtain ⟨Nn, hNn, norms_le_uniformBound⟩ := ArtinGaloisProofs.F8E_8b.image_big A j hj hfi N
  obtain ⟨m0, hm0⟩ := sep (p := B.p) (e * Nn) (Nat.mul_ne_zero he.ne' hNn)
  refine ⟨i0, m0, fun σ hσ => ?_⟩
  obtain ⟨y', hy'⟩ := hm0 fun x => -(A.xj x σ i0)
  obtain ⟨h, hh, hval⟩ := norms_le_uniformBound fun x => Pi.single i0 (-(y' x))
  refine ⟨h, ⟨hh.2, hh.1⟩, ?_⟩
  have hK : h ∈ Gal A.TildeCompositumField := hh.1
  convert hy' using 2 with x
  rw [mul_inv_rev, inv_inv, coordinate_mul_eq_add A x (pow_mem hK e) (inv_mem hσ), xj_pow_eq_nsmul A x hK e, hval x, coordinate_inv A x hσ]
  simp only [Pi.add_apply, Pi.neg_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Pi.single_eq_same]
  push_cast
  ring_nf

end ArtinGaloisProofs.AugmentationLimit
