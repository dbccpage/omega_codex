import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.CoordinateImage
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Pointwise Topology
noncomputable section
namespace ArtinGaloisProofs.F10_two
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine)
open ArtinGalois.Fam ArtinGalois.Data

variable {B : Base} {D : Datum B} (A : F0 D)

def Phi (g : AbsGaloisRat) : Fin B.p → Fin A.dW → ℤ_[B.p] := fun k => A.xj k g

theorem Phi_mul {g h : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) (hh : h ∈ Gal A.TildeCompositumField) : Phi A (g * h) = Phi A g + Phi A h :=
  funext fun k => coordinate_mul₃ A k hg hh

theorem Phi_one : Phi A 1 = 0 := by
  have h := Phi_mul A (one_mem (Gal A.TildeCompositumField)) (one_mem (Gal A.TildeCompositumField))
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem Phi_inv {g : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) : Phi A g⁻¹ = - Phi A g := by
  have h := Phi_mul A hg (inv_mem hg)
  rw [mul_inv_cancel, Phi_one A] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

def img (S : Subgroup AbsGaloisRat) (hS : S ≤ Gal A.TildeCompositumField) : AddSubgroup (Fin B.p → Fin A.dW → ℤ_[B.p]) where
  carrier := Phi A '' (S : Set AbsGaloisRat)
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, S.mul_mem hg hh, Phi_mul A (hS hg) (hS hh)⟩
  zero_mem' := ⟨1, S.one_mem, Phi_one A⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g⁻¹, S.inv_mem hg, Phi_inv A (hS hg)⟩

include A in
theorem mem_of_forall_localUnit_mem (S : Subgroup (WeightGroup D)) (h : ∀ (v : D.P) x, QuotientGroup.mk (atv v x) ∈ S) (w : WeightGroup D) : w ∈ S := by
  classical
  have hsub : D.P ⊆ (D.S0 : Set (RamanujanSelberg.Pl D.F)) := by
    intro v0 hv
    unfold Datum.P at hv
    rw [if_pos A.usesPlaceSet] at hv
    obtain ⟨wp, ⟨Pa, hPa, hPa1, hPa2⟩, -, ⟨Pb, hPb, hPb1, hPb2⟩⟩ := hv
    refine D.hS0 v0 ?_
    have h1 : LieOverSamePlace D.kF Pb Pa := hPb1.trans hPa1.symm
    have h2 : Lies Pa D.vv := ⟨hPa, (under_mono D.hkk h1).symm.trans hPb2⟩
    rw [← hPa2, Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact (over_p_of_lies_vv h2).2
  haveI : Finite D.P := (D.S0.finite_toSet.subset hsub).to_subtype
  letI : Fintype D.P := Fintype.ofFinite _
  refine QuotientGroup.induction_on w fun f => ?_
  rw [← Finset.univ_prod_mulSingle f]
  show (QuotientGroup.mk' _) _ ∈ S
  rw [map_prod]
  exact S.prod_mem fun v _ => h v (f v)

theorem cc_F {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : ∀ x ∈ D.F, c x = x := by
  intro x hx
  obtain ⟨e, he⟩ := hc
  refine e.injective ?_
  rw [he]
  exact RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal (InfinitePlace.mk (e.comp (algebraMap D.F Qb))))) ⟨x, hx⟩

theorem nat_dvd {N : ℕ} (hN : N ≠ 0) {z : ℤ_[B.p]} (h : ‖z‖ ≤ ‖(N : ℤ_[B.p])‖) : ∃ y : ℤ_[B.p], z = (N : ℤ_[B.p]) * y := by
  have hn : (N : ℤ_[B.p]) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h0 : ((N : ℤ_[B.p]) : ℚ_[B.p]) ≠ 0 := PadicInt.coe_ne_zero.2 hn
  refine ⟨⟨(z : ℚ_[B.p]) / ((N : ℤ_[B.p]) : ℚ_[B.p]), ?_⟩, ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.2 h0)]
    exact h
  · apply Subtype.ext
    show (z : ℚ_[B.p]) = _ * ((z : ℚ_[B.p]) / _)
    rw [mul_div_cancel₀ _ h0]

theorem exists_nsmul_mem_image (h10 : AxisWeightMapUnique) : ∃ N : ℕ, N ≠ 0 ∧ ∀ z, N • z ∈ img A (Gal A.TildeCompositumField) le_rfl := by
  classical
  obtain ⟨⟨j, hj, huniq⟩, hall⟩ := h10 B D A
  obtain ⟨-, hfi⟩ := hall j hj
  refine ⟨j.range.index, hfi.index_ne_zero, fun z => ?_⟩
  have hy : ∀ y : Fin A.dW → ℤ_[B.p], ∃ w, j w = Multiplicative.ofAdd (j.range.index • y) := fun y => by
    have := Subgroup.pow_index_mem j.range (Multiplicative.ofAdd y : A.Wax)
    rw [← ofAdd_nsmul] at this
    exact this
  by_cases hL : ∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r
  · have key : ∀ (k : Fin B.p) (w : WeightGroup D), Pi.single k (j w).toAdd ∈ img A (Gal A.TildeCompositumField) le_rfl := by
      intro k w
      refine mem_of_forall_localUnit_mem A
        (((img A (Gal A.TildeCompositumField) le_rfl).comap
          (AddMonoidHom.single (fun _ : Fin B.p => Fin A.dW → ℤ_[B.p]) k)).toSubgroup.comap j) ?_ w
      intro v x
      obtain ⟨g, hg, hgl⟩ := coord A hj hL v x k
      refine ⟨g, hg, funext fun l => ?_⟩
      rw [AddMonoidHom.single_apply, Pi.single_apply]
      exact hgl l
    rw [← Finset.univ_sum_single (j.range.index • z)]
    refine sum_mem fun k _ => ?_
    obtain ⟨w, hw⟩ := hy (z k)
    have := key k w
    rw [hw] at this
    exact this
  · have h1 : A.IsWeightToAxisArtinMap 1 := ⟨continuous_const, fun ar ε r h => absurd ⟨ar, ε, r, h⟩ hL⟩
    have e : j = 1 := (huniq 1 h1).symm
    have : j.range.index • z = 0 := funext fun k => by
      obtain ⟨w, hw⟩ := hy (z k)
      rw [show j w = 1 by rw [e]; rfl] at hw
      exact (congrArg Multiplicative.toAdd hw).symm
    rw [this]; exact zero_mem _

theorem Phi_cc {g : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) : A.c0 * g * A.c0⁻¹ ∈ Gal A.TildeCompositumField ∧ Phi A (A.c0 * g * A.c0⁻¹) = - Phi A g := by
  have hc := A.hc0
  have hcF : A.c0 ∈ Gal D.F := (IntermediateField.mem_fixingSubgroup_iff _ _).2 (cc_F hc)
  have hcM : A.c0 ∈ Gal A.Mt := (IntermediateField.mem_fixingSubgroup_iff _ _).2 (A.real _ hc)
  obtain ⟨hK, hM⟩ := (mem_gal_Kt_iff A).1 hg
  have hK' : A.c0 * g * A.c0⁻¹ ∈ Gal D.K := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
    have h1 := A.gal A.c0⁻¹ (inv_mem hcF) x hx
    show A.c0 (g (A.c0⁻¹ x)) = x
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hK _ h1]
    exact A.c0.apply_symm_apply x
  refine ⟨(mem_gal_Kt_iff A).2 ⟨hK', mul_mem (mul_mem hcM hM) (inv_mem hcM)⟩, funext fun k => ?_⟩
  set t := A.t k with ht
  have htK : t ∈ Gal D.K := t_mem A k
  have htF := mem_gal_F_of_mem_gal_K htK
  set u := A.c0⁻¹ * (t⁻¹ * A.c0 * t) with hu
  have huM : u ∈ Gal A.Mt := mul_mem (inv_mem hcM) (conj_mem_gal_Mt₂ A hcM htF)
  have huE : u ∈ Gal B.E := by
    rcases E_two hc (t⁻¹ * A.c0 * t) with h | h
    · refine absurd ?_ (complexConj_notMem_gal (B := B) hc)
      have htE := gal_anti D.hEK htK
      have := mul_mem (mul_mem htE h) (inv_mem htE)
      rwa [show t * (t⁻¹ * A.c0 * t) * t⁻¹ = A.c0 by group] at this
    · exact h
  have huG : u ∈ Gal (D.kF ⊔ A.M) := by
    obtain ⟨h1, h2, -⟩ := (A.hMt _).1 huM
    exact mem_sup.2 ⟨mem_sup.2 ⟨huE, h1⟩, (A.hM _).2 ⟨h1, h2⟩⟩
  have hh : t⁻¹ * g * t ∈ Gal (D.kF ⊔ A.M) := conj_G A hg htK
  show A.a (t⁻¹ * (A.c0 * g * A.c0⁻¹) * t) = -A.a (t⁻¹ * g * t)
  rw [show t⁻¹ * (A.c0 * g * A.c0⁻¹) * t = A.c0 * (u * (t⁻¹ * g * t) * u⁻¹) * A.c0⁻¹ by rw [hu]; group,
    A.isW.inv _ (mul_mem (mul_mem huG hh) (inv_mem huG)), A.isW.hom _ (mul_mem huG hh) _ (inv_mem huG),
    A.isW.hom _ huG _ hh]
  have h1 := A.isW.hom _ (one_mem (Gal (D.kF ⊔ A.M))) _ (one_mem _)
  have h2 := A.isW.hom _ huG _ (inv_mem huG)
  rw [mul_one] at h1
  rw [mul_inv_cancel, left_eq_add.1 h1] at h2
  rw [add_right_comm, ← h2, zero_add]

theorem exists_nsmul_mem_image_sup (h10 : AxisWeightMapUnique) {Ω : Fld} (hΩ : A.IsDisjointTotallyRealField Ω) : ∃ N : ℕ, N ≠ 0 ∧
    ∀ z, N • z ∈ img A (Gal (A.TildeCompositumField ⊔ Ω)) (fun _ h => (mem_sup.1 h).1) := by
  obtain ⟨N, hN, hz⟩ := exists_nsmul_mem_image A h10
  refine ⟨2 * N, by omega, fun z => ?_⟩
  obtain ⟨g, hg, hgz⟩ := hz (-z)
  obtain ⟨hm, hcc⟩ := Phi_cc A hg
  refine ⟨A.c0 * g * A.c0⁻¹ * g⁻¹, mem_sup.2 ⟨mul_mem hm (inv_mem hg), ?_⟩, ?_⟩
  · refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have hgF : g⁻¹ ∈ Gal D.F := inv_mem (mem_gal_F_of_mem_gal_K ((mem_gal_Kt_iff A).1 hg).1)
    have h1 := hΩ.2.2.2.1 g⁻¹ hgF x hx
    have hfix := hΩ.2.2.1 A.c0 A.hc0
    show A.c0 (g (A.c0⁻¹ (g⁻¹ x))) = x
    have h2 : A.c0⁻¹ (g⁻¹ x) = g⁻¹ x := by
      conv_lhs => rw [← hfix _ h1]
      exact A.c0.symm_apply_apply _
    rw [h2, show g (g⁻¹ x) = x from g.apply_symm_apply x]
    exact hfix x hx
  · rw [Phi_mul A hm (inv_mem hg), hcc, Phi_inv A hg, hgz, two_mul, add_nsmul, smul_neg, neg_neg]

theorem open_img (h10 : AxisWeightMapUnique) {Ω : Fld} (hΩ : A.IsDisjointTotallyRealField Ω) : IsOpen (Phi A '' (Gal (A.TildeCompositumField ⊔ Ω) : Set AbsGaloisRat)) := by
  obtain ⟨N, hN, hz⟩ := exists_nsmul_mem_image_sup A h10 hΩ
  show IsOpen (SetLike.coe (img A (Gal (A.TildeCompositumField ⊔ Ω)) (fun _ h => (mem_sup.1 h).1)))
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_
  have hpos : 0 < ‖(N : ℤ_[B.p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hN)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hpos) fun z hz' => ?_
  rw [Metric.mem_ball, dist_zero_right] at hz'
  choose y hy using fun k i => nat_dvd hN (((norm_le_pi_norm (z k) i).trans (norm_le_pi_norm z k)).trans hz'.le)
  have : z = N • y := by
    funext k i
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul]
    exact hy k i
  rw [this]
  exact hz y

theorem inf_order (hO : CoefficientRingProperties) (h10 : AxisWeightMapUnique) {Ω : Fld} (hΩ : A.IsDisjointTotallyRealField Ω) (c : Coef B) (n : Fin B.p → ℤ) (hn : n ≠ 0)
    (Q : Ideal (A.AxisIwasawaAlgebra c)) (hQ : Q.IsPrime) (hp : (B.p : A.AxisIwasawaAlgebra c) ∈ Q) (hm : ¬ Q.IsMaximal) (m : ℕ) (hm0 : 0 < m) :
    ∃ g ∈ Gal (A.TildeCompositumField ⊔ Ω),
      (ArtinSoluble.Iwasawa.of c.O (Multiplicative.ofAdd (∑ k, n k • A.xj k g) : A.Wax)) ^ m - 1 ∉ Q := by
  classical
  by_contra hc
  push Not at hc
  haveI := hQ
  obtain ⟨N, hN, hz⟩ := exists_nsmul_mem_image_sup A h10 hΩ
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hn
  simp only [Pi.zero_apply] at hk₀
  set M := (n k₀).natAbs * N * m with hM
  have hM0 : M ≠ 0 := by
    rw [hM]; exact Nat.mul_ne_zero (Nat.mul_ne_zero (Int.natAbs_ne_zero.2 hk₀) hN) hm0.ne'
  have hpow : ∀ y : Fin A.dW → ℤ_[B.p], ArtinSoluble.Iwasawa.of c.O (Multiplicative.ofAdd (M • y) : A.Wax) - 1 ∈ Q := by
    intro y
    obtain ⟨g, hg, hgz⟩ := hz (Pi.single k₀ ((n k₀).sign • y))
    have := hc g hg
    rw [← map_pow, ← ofAdd_nsmul] at this
    have e : m • ∑ k, n k • A.xj k g = M • y := by
      have hv : ∀ k, A.xj k g = N • (Pi.single (M := fun _ : Fin B.p => Fin A.dW → ℤ_[B.p]) k₀ ((n k₀).sign • y) k) :=
        fun k => congrFun hgz k
      rw [Finset.sum_congr rfl fun k _ => congrArg (n k • ·) (hv k),
        Finset.sum_eq_single k₀ (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ k₀) h), Pi.single_eq_same,
        hM, ← natCast_zsmul, ← natCast_zsmul _ (_ * _), ← natCast_zsmul _ N, smul_smul, smul_smul, smul_smul]
      congr 1
      push_cast
      rw [← Int.sign_mul_self_eq_abs]
      ring
    rwa [e] at this
  obtain ⟨a, u, hu, hMu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM0 B.p B.fp.out.ne_one
  have huu : IsUnit (u : ℤ_[B.p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hu ?_)
    exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd (u : ℤ)).1 (by exact_mod_cast h)
  haveI : Nontrivial (A.AxisIwasawaAlgebra c ⧸ Q) := Ideal.Quotient.nontrivial_iff.2 hQ.ne_top
  haveI : Fact B.p.Prime := B.fp
  haveI : CharP (A.AxisIwasawaAlgebra c ⧸ Q) B.p := by
    refine (CharP.charP_iff_prime_eq_zero B.fp.out).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]; exact hp
  have hall : ∀ w : A.Wax, ArtinSoluble.Iwasawa.of c.O w - 1 ∈ Q := by
    intro w
    set y : Fin A.dW → ℤ_[B.p] := fun i => (huu.unit⁻¹ : ℤ_[B.p]ˣ) * w.toAdd i with hy
    have hw : w ^ B.p ^ a = (Multiplicative.ofAdd (M • y) : A.Wax) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, hMu, mul_smul]
      congr 1
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, hy, ← mul_assoc, huu.mul_val_inv, one_mul]
    have := hpow y
    rw [← hw, map_pow, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one] at this
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    refine pow_eq_zero_iff (pow_ne_zero a B.fp.out.ne_zero) |>.1 ?_
    rw [sub_pow_char_pow, one_pow]
    exact this
  obtain ⟨hdom, hdvr, hcomp, -, hunit, -⟩ := (hO B c).1
  haveI := hdom
  haveI := hdvr
  haveI := hcomp
  have hp0 : (B.p : c.O) ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    simp [B.fp.out.ne_zero] at this
  have hpm : (B.p : c.O) ∈ IsLocalRing.maximalIdeal c.O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
    intro h
    have e : ((B.p : c.O) : DworkFamily.St.Ql B.p) = algebraMap ℚ_[B.p] _ (B.p : ℚ_[B.p]) := by simp
    rw [e, norm_algebraMap', Padic.norm_p] at h
    have : (1 : ℝ) < B.p := by exact_mod_cast B.fp.out.one_lt
    rw [inv_eq_one] at h
    linarith
  haveI : ArtinSoluble.PComplete B.p c.O := ArtinSoluble.PComplete.of_mem _ hpm
  have hker : RingHom.ker (ArtinSoluble.Iwasawa.aug c.O A.Wax) ≤ Q := by
    rw [ArtinSoluble.Iwasawa.ker_aug]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨w, -, rfl⟩
    exact hall w
  have hsur : Function.Surjective (ArtinSoluble.Iwasawa.aug c.O A.Wax) := fun o => ⟨algebraMap c.O _ o, AlgHom.commutes _ o⟩
  haveI hprime : (Q.map (ArtinSoluble.Iwasawa.aug c.O A.Wax)).IsPrime := Ideal.map_isPrime_of_surjective hsur hker
  have hne : Q.map (ArtinSoluble.Iwasawa.aug c.O A.Wax) ≠ ⊥ := fun h => hp0 (by
    have := Ideal.mem_map_of_mem (ArtinSoluble.Iwasawa.aug c.O A.Wax) hp
    rw [h, Ideal.mem_bot, map_natCast] at this
    exact this)
  haveI := hprime.isMaximal hne
  refine hm ?_
  have h2 : (Q.map (ArtinSoluble.Iwasawa.aug c.O A.Wax)).comap (ArtinSoluble.Iwasawa.aug c.O A.Wax) = Q := by
    rw [Ideal.comap_map_of_surjective _ hsur]
    exact sup_eq_left.2 hker
  rw [← h2]
  exact Ideal.comap_isMaximal_of_surjective _ hsur

end ArtinGaloisProofs.F10_two
