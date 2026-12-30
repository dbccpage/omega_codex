import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.Statements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.Continuity

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.TraceRadius
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} (A : F0 D) (c : Coef B)

def rad (B : Base) (n : ℕ) : ℝ := ‖(B.p : Ql B.p)‖ ^ n

theorem p_ne : (B.p : Ql B.p) ≠ 0 := Nat.cast_ne_zero.2 B.fp.out.ne_zero

theorem rad_pos (n : ℕ) : 0 < rad B n := pow_pos (norm_pos_iff.2 p_ne) n

theorem p_lt : ‖(B.p : Ql B.p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap']
  exact Padic.norm_p_lt_one

def Small (n : ℕ) (h : AbsGaloisRat) : Prop :=
  h ∈ Gal (D.kF ⊔ A.M) ∧ ‖(A.ψ h).val 0 0 - 1‖ ≤ rad B n ∧ ‖A.a h‖ ≤ rad B n

theorem psi_one : A.ψ 1 = 1 := by
  have h := A.rep.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one (A.ψ 1)).symm)

theorem small_nhds (n : ℕ) : ∀ᶠ h in 𝓝 (1 : AbsGaloisRat), Small A n h := by
  have hH := (ArtinGaloisProofs.DescentLocalParameters.open_H A).mem_nhds (one_mem (Gal (D.kF ⊔ A.M)))
  have hm : Continuous fun X : Matrix (Fin 1) (Fin 1) (Ql B.p) => X 0 0 :=
    (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
  have h1 : ContinuousAt (fun g => ‖(A.ψ g).val 0 0 - 1‖) 1 :=
    (((hm.comp_continuousOn A.rep.2).continuousAt hH).sub continuousAt_const).norm
  have h2 : ContinuousAt (fun g => ‖A.a g‖) 1 := (A.isW.cont.continuousAt hH).norm
  have a1 : A.a 1 = 0 := congrArg Multiplicative.toAdd (ArtinGaloisProofs.DescentMatchAlmostAll.xi_one A)
  have e1 := h1.eventually (gt_mem_nhds (show ‖(A.ψ 1).val 0 0 - 1‖ < rad B n by
    rw [psi_one]; simpa using rad_pos n))
  have e2 := h2.eventually (gt_mem_nhds (show ‖A.a 1‖ < rad B n by
    rw [a1]; simpa using rad_pos n))
  filter_upwards [hH, e1, e2] with h a b c using ⟨a, b.le, c.le⟩

theorem exists_open_sub (n : ℕ) :
    ∃ V : Subgroup AbsGaloisRat, IsOpen (V : Set AbsGaloisRat) ∧ ∀ v ∈ V, ∀ x, Small A n ((A.t x)⁻¹ * v * A.t x) := by
  have h : {v : AbsGaloisRat | ∀ x, Small A n ((A.t x)⁻¹ * v * A.t x)} ∈ 𝓝 (1 : AbsGaloisRat) := by
    refine eventually_all.2 fun x => ?_
    have hc : Continuous fun v : AbsGaloisRat => (A.t x)⁻¹ * v * A.t x :=
      (continuous_const.mul continuous_id).mul continuous_const
    refine hc.continuousAt.eventually (p := Small A n) ?_
    simp only [mul_one, inv_mul_cancel]
    exact small_nhds A n
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 h
  have := hE
  exact ⟨E.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen E, fun v hv => hs hv⟩

def ent (g : AbsGaloisRat) : A.AxisIwasawaAlgebra c := if g ∈ Gal (D.kF ⊔ A.M) then
  algebraMap c.O (A.AxisIwasawaAlgebra c) (A.psiIntegral c g) * ArtinSoluble.Iwasawa.of c.O (A.xi g) else 0

theorem ent_mul (hv : A.ValIn c) {h : AbsGaloisRat} (hh : h ∈ Gal (D.kF ⊔ A.M)) (y : AbsGaloisRat) :
    ent A c (h * y) = algebraMap c.O (A.AxisIwasawaAlgebra c) (A.psiIntegral c h) * ArtinSoluble.Iwasawa.of c.O (A.xi h) * ent A c y := by
  unfold ent
  by_cases hy : y ∈ Gal (D.kF ⊔ A.M)
  · have e : A.psiIntegral c (h * y) = A.psiIntegral c h * A.psiIntegral c y := by
      refine Subtype.ext ?_
      rw [Subring.coe_mul]
      unfold F0.psiIntegral
      rw [dif_pos (hv _ (mul_mem hh hy)), dif_pos (hv h hh), dif_pos (hv y hy)]
      simp [A.rep.1 h hh y hy, Matrix.mul_apply]
    rw [if_pos hy, if_pos (mul_mem hh hy), e, ArtinGaloisProofs.DescentMatchAlmostAll.xi_mul A hh hy, map_mul, map_mul]
    ring
  · rw [if_neg hy, if_neg (fun h' => hy ((Subgroup.mul_mem_cancel_left _ hh).1 h')), mul_zero]

theorem dvd_of_small {z : c.O} {k : ℕ} (hz : ‖(z : Ql B.p)‖ ≤ rad B k) : ∃ r : c.O, z = (B.p : c.O) ^ k * r := by
  have hp : ((B.p : Ql B.p)) ^ k ≠ 0 := pow_ne_zero _ p_ne
  have hz' : (z : Ql B.p) ∈ Oof B c.Ep := z.2
  refine ⟨⟨(z : Ql B.p) / (B.p : Ql B.p) ^ k, ⟨?_, ?_⟩⟩, ?_⟩
  · exact c.Ep.div_mem hz'.1 (pow_mem (natCast_mem c.Ep B.p) k)
  · show Valued.v ((z : Ql B.p) / (B.p : Ql B.p) ^ k) ≤ 1
    rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, norm_div, norm_pow]
    exact (div_le_one (rad_pos (B := B) k)).2 hz
  · refine Subtype.ext ?_
    push_cast
    field_simp

theorem ball_sub (U : OpenSubgroup A.Wax) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Fin A.dW → ℤ_[B.p], ‖w‖ ≤ rad B n → Multiplicative.ofAdd w ∈ U := by
  have hU : IsOpen {w : Fin A.dW → ℤ_[B.p] | Multiplicative.ofAdd w ∈ U} := U.isOpen.preimage continuous_ofAdd
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 hU 0 U.one_mem
  have ht : Tendsto (rad B) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) p_lt
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn w hw
  exact hs (mem_ball_zero_iff.2 (hw.trans_lt hn))

theorem ent_near (hv : A.ValIn c) {U : OpenSubgroup A.Wax} {n k : ℕ} (hk : k ≤ n) {h : AbsGaloisRat} (hs : Small A n h)
    (hU : A.xi h ∈ U) (y : AbsGaloisRat) :
    ArtinSoluble.Iwasawa.proj U (ent A c (h * y) - ent A c y) ∈
      Ideal.span {((B.p : ArtinSoluble.Iwasawa.Level c.O U)) ^ k} := by
  obtain ⟨r, hr⟩ := dvd_of_small c (k := k) (z := A.psiIntegral c h - 1) (by
    simp only [AddSubgroupClass.coe_sub, OneMemClass.coe_one, F0.psiIntegral, dif_pos (hv h hs.1)]
    exact hs.2.1.trans (pow_le_pow_of_le_one (norm_nonneg _) p_lt.le hk))
  have h1 : ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.of c.O (A.xi h)) = 1 := by
    rw [ArtinSoluble.Iwasawa.proj_of, (QuotientGroup.eq_one_iff _).2 hU, MonoidAlgebra.one_def]
  rw [ent_mul A c hv hs.1, map_sub, map_mul, map_mul, h1, mul_one, AlgHom.commutes,
    ← sub_one_mul, ← map_one (algebraMap c.O (ArtinSoluble.Iwasawa.Level c.O U)), ← map_sub, hr, map_mul, map_pow,
    map_natCast, mul_assoc]
  exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)

end ArtinGaloisProofs.TraceRadius

open ArtinGaloisProofs.TraceRadius in
theorem ArtinGalois.Fam.F10_gal.trSeq_holds : ArtinGalois.Fam.F10_gal.TrSeq := by
  intro B D A c hv
  choose V hVo hV using exists_open_sub A
  refine ⟨V, hVo, fun g f τ _ hgf hlim U k => ?_⟩
  filter_upwards [hlim U k, Nat.hyperfilter_le_atTop (eventually_ge_atTop k),
    Nat.hyperfilter_le_atTop (ball_sub A U)] with n hn hk hU
  have hd : ArtinSoluble.Iwasawa.proj U ((A.InducedAxisMatrix c (f n)⁻¹).trace - (A.InducedAxisMatrix c (g n)⁻¹).trace) ∈
      Ideal.span {((B.p : ArtinSoluble.Iwasawa.Level c.O U)) ^ k} := by
    simp only [Matrix.trace, Matrix.diag, ← Finset.sum_sub_distrib, map_sum]
    refine Ideal.sum_mem _ fun x _ => ?_
    have e : (A.t x)⁻¹ * (f n)⁻¹ * A.t x =
        ((A.t x)⁻¹ * ((g n)⁻¹ * f n)⁻¹ * A.t x) * ((A.t x)⁻¹ * (g n)⁻¹ * A.t x) := by group
    have hs := hV n _ (inv_mem (hgf n)) x
    have := ent_near A c hv hk hs (hU _ hs.2.2) ((A.t x)⁻¹ * (g n)⁻¹ * A.t x)
    rw [← e] at this
    exact this
  have h2 := add_mem hn hd
  rw [← map_add] at h2
  convert h2 using 2
  ring
