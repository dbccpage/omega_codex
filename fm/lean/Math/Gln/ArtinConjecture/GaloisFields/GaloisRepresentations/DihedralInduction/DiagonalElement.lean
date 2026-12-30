import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.WeightGroupNontrivial
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.OutsideRadical

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8E_8b
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
variable {B : Base} {D : Datum B} (A : F0 D)

lemma omega_one : A.ω 1 = 1 := by
  have := A.ωmul 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  rcases A.ωpm 1 with e | e
  · exact e
  · rw [e] at this; norm_num at this

lemma t_F (x : Fin B.p) : A.t x ∈ Gal D.F := CharactersWithLocalConditions.Gal_anti D.hFK (A.cos.1 x)

lemma mem_iff {u : AbsGaloisRat} (hu : u ∈ Gal D.kF) (hω : A.ω u = 1) (x y : Fin B.p) :
    (A.t x)⁻¹ * u * A.t y ∈ Gal (D.kF ⊔ A.M) ↔ A.cc (A.t x) = A.cc u + A.cc (A.t y) := by
  have hu' := kF_F hu
  have hi := inv_mem (t_F A x)
  have hz : A.cc (A.t x)⁻¹ + (A.ω (A.t x)⁻¹ : ZMod B.p) * A.cc (A.t x) = 0 := by
    rw [← A.cocyc _ hi _ (t_F A x), inv_mul_cancel, cc_one]
  have he : A.cc ((A.t x)⁻¹ * u * A.t y) =
      (A.ω (A.t x)⁻¹ : ZMod B.p) * (A.cc u + A.cc (A.t y) - A.cc (A.t x)) := by
    rw [mul_assoc, A.cocyc _ hi _ (mul_mem hu' (t_F A y)), A.cocyc _ hu' _ (t_F A y), hω, Int.cast_one]
    linear_combination hz
  rw [mem_galoisGroup_dihedralCompositum_iff, he]
  refine ⟨fun h => ?_, fun h => ⟨mul_mem (mul_mem (inv_mem (K_kF (A.cos.1 x))) hu) (K_kF (A.cos.1 y)), ?_⟩⟩
  · have hne : (A.ω (A.t x)⁻¹ : ZMod B.p) ≠ 0 := by rcases A.ωpm (A.t x)⁻¹ with e | e <;> simp [e]
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h.2).resolve_left hne)).symm
  · rw [h, sub_self, mul_zero]

lemma cc_bij : Function.Bijective fun x => A.cc (A.t x) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, by simp⟩
  have hm := (mem_iff A (one_mem _) (omega_one A) x y).2 (by rw [cc_one, zero_add]; exact h)
  rw [mul_one] at hm
  refine A.cos.2.1 x y (gal_sup.2 ⟨mul_mem (inv_mem (A.cos.1 x)) (A.cos.1 y), ?_⟩)
  exact (gal_sup.1 hm).2

lemma a_inv {g : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) : A.a g⁻¹ = -A.a g := by
  have h := a_mul A (inv_mem hg) hg
  rw [inv_mul_cancel, a_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma cosetClass_omega_commutator_trivial {s h : AbsGaloisRat} (hs : s ∈ Gal D.F) (hh : h ∈ Gal A.TildeCompositumField) :
    A.cc (s * h * s⁻¹ * h⁻¹) = 0 ∧ A.ω (s * h * s⁻¹ * h⁻¹) = 1 := by
  obtain ⟨h1, h2, h3⟩ := (mem_galoisGroup_iff_cosetClass_omega A).1 hh
  obtain ⟨i1, i2, i3⟩ := (mem_galoisGroup_iff_cosetClass_omega A).1 (inv_mem hh)
  have f1 := CharactersWithLocalConditions.Gal_anti D.hFK h1
  have f2 := CharactersWithLocalConditions.Gal_anti D.hFK i1
  constructor
  · rw [A.cocyc _ (mul_mem (mul_mem hs f1) (inv_mem hs)) _ f2, i2, mul_zero, add_zero, mul_assoc,
      A.cocyc _ hs _ (mul_mem f1 (inv_mem hs)), A.cocyc _ f1 _ (inv_mem hs), h2, h3, Int.cast_one, one_mul, zero_add,
      ← A.cocyc _ hs _ (inv_mem hs), mul_inv_cancel, cc_one]
  · rw [A.ωmul _ (mul_mem (mul_mem hs f1) (inv_mem hs)) _ f2, i3, mul_one, mul_assoc,
      A.ωmul _ hs _ (mul_mem f1 (inv_mem hs)), A.ωmul _ f1 _ (inv_mem hs), h3, one_mul,
      ← A.ωmul _ hs _ (inv_mem hs), mul_inv_cancel, omega_one]

lemma isOpen_galoisGroup_dihedralCompositum : IsOpen (Gal (D.kF ⊔ A.M) : Set AbsGaloisRat) := by
  haveI : FiniteDimensional ℚ D.kF := IntermediateField.finiteDimensional_sup B.E D.F
  haveI : FiniteDimensional ℚ A.Mt := A.finiteDimensional_Mt
  haveI : FiniteDimensional ℚ ↥(D.kF ⊔ A.Mt) := IntermediateField.finiteDimensional_sup _ _
  refine Subgroup.isOpen_mono (fun g hg => ?_) (CharactersWithLocalConditions.isOpen_Gal (D.kF ⊔ A.Mt))
  exact gal_sup.2 ⟨(gal_sup.1 hg).1, (A.hM g).2 ⟨((A.hMt g).1 (gal_sup.1 hg).2).1, ((A.hMt g).1 (gal_sup.1 hg).2).2.1⟩⟩

lemma coe_integralCharacter_eq_entry {c : Coef B} (hc : A.ValIn c) {g : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) :
    ((A.psiIntegral c g : c.O) : Ql B.p) = (A.ψ g).val 0 0 := by
  rw [F0.psiIntegral, dif_pos (hc g hg)]

lemma ringHom_eisensteinInvariant {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (H : R[X]) :
    φ (Eof n H) = Eof n (H.map φ) := by
  unfold Eof
  induction Classical.epsilon (IsEisensteinPolynomial n) using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, eq_intCast, eq_intCast, map_intCast]
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha, coeff_map]

lemma rev_map {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    M.charpolyRev.map φ = (M.map φ).charpolyRev := by
  show (mapRingHom φ) (det _) = det _
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  by_cases h : i = j <;> simp [h]

lemma eisensteinInvariant_charpolyRev_diagonal (hq : ExistsEisensteinPolynomial) {n : ℕ} {R : Type} [CommRing R] (α : Fin n → R) :
    Eof n (Matrix.diagonal α).charpolyRev = ProperSubsetEulerProduct α := by
  have h : (Matrix.diagonal α).charpolyRev = ∏ j, (1 - C (α j) * X) := by
    unfold Matrix.charpolyRev
    rw [Matrix.diagonal_map (map_zero C), ← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub,
      Matrix.det_diagonal]
    refine Finset.prod_congr rfl fun j _ => ?_
    show 1 - X * C (α j) = _
    rw [mul_comm]
  rw [h]
  exact Classical.epsilon_spec (hq n) R α

lemma ent_limit {c : Coef B} (hc : A.ValIn c) {f : ℕ → AbsGaloisRat} {g : AbsGaloisRat} (hf : Tendsto f atTop (𝓝 g))
    (U : OpenSubgroup A.Wax) (k : ℕ) (x y : Fin B.p) :
    ∀ᶠ m in atTop, Ideal.Quotient.mk (Ideal.span {((B.p : ArtinSoluble.Iwasawa.Level c.O U)) ^ k})
        (ArtinSoluble.Iwasawa.proj U (A.InducedAxisMatrix c (f m) x y)) =
      Ideal.Quotient.mk _ (ArtinSoluble.Iwasawa.proj U (A.InducedAxisMatrix c g x y)) := by
  have hcont : Tendsto (fun m => (A.t x)⁻¹ * f m * A.t y) atTop (𝓝 ((A.t x)⁻¹ * g * A.t y)) :=
    (hf.const_mul _).mul_const _
  by_cases hg : (A.t x)⁻¹ * g * A.t y ∈ Gal (D.kF ⊔ A.M)
  · have hmem := hcont.eventually_mem ((isOpen_galoisGroup_dihedralCompositum A).mem_nhds hg)
    have hw : Tendsto (fun m => (A.t x)⁻¹ * f m * A.t y) atTop
        (𝓝[(Gal (D.kF ⊔ A.M) : Set AbsGaloisRat)] ((A.t x)⁻¹ * g * A.t y)) := tendsto_nhdsWithin_iff.2 ⟨hcont, hmem⟩
    have ha := (A.isW.cont _ hg).tendsto.comp hw
    have hψ := (((continuous_id.matrix_elem (0 : Fin 1) (0 : Fin 1)).tendsto _).comp
      ((A.rep.2 _ hg).tendsto.comp hw))
    have e1 : ∀ᶠ m in atTop, (A.xi ((A.t x)⁻¹ * f m * A.t y) : A.Wax ⧸ U.toSubgroup) = A.xi ((A.t x)⁻¹ * g * A.t y) := by
      have hmap : Tendsto (fun m => A.xi ((A.t x)⁻¹ * f m * A.t y)) atTop (𝓝 (A.xi ((A.t x)⁻¹ * g * A.t y))) :=
        (continuous_ofAdd.tendsto _).comp ha
      have hopen : IsOpen {w : A.Wax | (A.xi ((A.t x)⁻¹ * g * A.t y))⁻¹ * w ∈ U} := U.isOpen.preimage (continuous_const.mul continuous_id)
      filter_upwards [hmap.eventually_mem (hopen.mem_nhds (by simp [one_mem]))] with m hm
      exact (QuotientGroup.eq.2 hm).symm
    have hpk : 0 < ‖(B.p : Ql B.p)‖ ^ k := pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 B.fp.out.ne_zero)) k
    filter_upwards [hmem, e1, hψ.eventually_mem (Metric.closedBall_mem_nhds _ hpk)] with m hm hx hψm
    simp only [F0.InducedAxisMatrix, if_pos hg, if_pos (show (A.t x)⁻¹ * f m * A.t y ∈ Gal (D.kF ⊔ A.M) from hm)]
    simp only [map_mul, ArtinSoluble.Iwasawa.proj_of, hx]
    congr 1
    rw [Ideal.Quotient.eq, AlgHom.commutes, AlgHom.commutes, ← map_sub]
    have hd : A.psiIntegral c ((A.t x)⁻¹ * f m * A.t y) - A.psiIntegral c ((A.t x)⁻¹ * g * A.t y) ∈ Ideal.span {(B.p : c.O)} ^ k := by
      rw [ArtinGaloisProofs.GroupRingAugmentation₂.O_dvd]
      push_cast
      rw [coe_integralCharacter_eq_entry A hc hm, coe_integralCharacter_eq_entry A hc hg, ← dist_eq_norm]
      exact hψm
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hd
    rw [Ideal.mem_span_singleton]
    have hd2 := map_dvd (algebraMap c.O (ArtinSoluble.Iwasawa.Level c.O U)) hd
    rw [map_pow, map_natCast] at hd2
    exact hd2
  · filter_upwards [hcont.eventually_mem
      ((Subgroup.isClosed_of_isOpen _ (isOpen_galoisGroup_dihedralCompositum A)).isOpen_compl.mem_nhds hg)] with m hm
    simp only [F0.InducedAxisMatrix, if_neg hg, if_neg (show (A.t x)⁻¹ * f m * A.t y ∉ Gal (D.kF ⊔ A.M) from hm)]

lemma limit {c : Coef B} (hc : A.ValIn c) {f : ℕ → AbsGaloisRat} {g : AbsGaloisRat} (hf : Tendsto f atTop (𝓝 g)) :
    IsIwasawaUltralimit B.p (fun m => Eof B.p (A.InducedAxisMatrix c (f m)).charpolyRev) (Eof B.p (A.InducedAxisMatrix c g).charpolyRev) := by
  intro U k
  refine Eventually.filter_mono (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) ?_
  filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => ent_limit A hc hf U k x y] with m hm
  rw [map_sub, ← Ideal.Quotient.eq]
  let φ : A.AxisIwasawaAlgebra c →+* ArtinSoluble.Iwasawa.Level c.O U ⧸ Ideal.span {((B.p : ArtinSoluble.Iwasawa.Level c.O U)) ^ k} :=
    (Ideal.Quotient.mk _).comp (ArtinSoluble.Iwasawa.proj U).toRingHom
  show φ _ = φ _
  rw [ringHom_eisensteinInvariant, ringHom_eisensteinInvariant, rev_map, rev_map]
  congr 2
  ext x y
  exact hm x y

lemma exists_diagonal_element_notMem_radical (hq : ExistsEisensteinPolynomial) {c : Coef B} (hc : A.ValIn c) (hO : CoefficientRingProperties) (hF : AxisWeightMapUnique)
    (K1 : Fld) [NumberField K1] (hR : A.Rot K1) :
    ∃ σ ∈ Gal K1, ∃ h ∈ Gal K1,
      Eof B.p (A.InducedAxisMatrix c (σ * h * σ⁻¹ * h⁻¹)).charpolyRev ∉ (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical := by
  obtain ⟨j, hj, -⟩ := (hF B D A).1
  obtain ⟨hinj, hfi⟩ := (hF B D A).2 j hj
  obtain ⟨i0⟩ := nonempty_fin_weightRank_of_injective A j hinj
  obtain ⟨N, hN, norms_le_uniformBound⟩ := image_big A j hj hfi K1
  obtain ⟨hK1, σ, hσ, hσc, hσω⟩ := hR
  let e := Equiv.ofBijective _ (cc_bij A)
  let rot : Equiv.Perm (Fin B.p) := e.trans ((Equiv.subRight (1 : ZMod B.p)).trans e.symm)
  have hrot : ∀ x, A.cc (A.t (rot x)) = A.cc (A.t x) - 1 := fun x => e.apply_symm_apply _
  let idx : Fin B.p → ℕ := fun x => (A.cc (A.t x)).val
  have hidx : Function.Injective idx := fun x y h => (cc_bij A).1 (ZMod.val_injective _ h)
  have hcyc : ∀ J : Finset (Fin B.p), J.Nonempty → J.image rot = J → J = Finset.univ := by
    intro J ⟨x0, hx0⟩ hJ
    have hall : ∀ n : ℕ, ∃ x ∈ J, A.cc (A.t x) = A.cc (A.t x0) - (n : ZMod B.p) := by
      intro n
      induction n with
      | zero => exact ⟨x0, hx0, by simp⟩
      | succ n ih =>
        obtain ⟨x, hx, e⟩ := ih
        exact ⟨rot x, hJ ▸ Finset.mem_image_of_mem _ hx, by rw [hrot, e]; push_cast; ring⟩
    refine Finset.eq_univ_of_forall fun y => ?_
    obtain ⟨x, hx, e⟩ := hall (A.cc (A.t x0) - A.cc (A.t y)).val
    rw [ZMod.natCast_zmod_val, sub_sub_cancel] at e
    exact (cc_bij A).1 e ▸ hx
  obtain ⟨h, ⟨hhK, hh1⟩, hh⟩ := norms_le_uniformBound fun x => ((2 : ℕ) ^ idx x) • Pi.single i0 1
  refine ⟨σ, hσ, h, hh1, ?_⟩
  set g := σ * h * σ⁻¹ * h⁻¹ with hgdef
  have hσk : σ ∈ Gal D.kF := CharactersWithLocalConditions.Gal_anti hK1 hσ
  have hhk : h ∈ Gal D.kF := CharactersWithLocalConditions.Gal_anti hK1 hh1
  have hgk : g ∈ Gal D.kF := mul_mem (mul_mem (mul_mem hσk hhk) (inv_mem hσk)) (inv_mem hhk)
  obtain ⟨hgc, hgω⟩ := cosetClass_omega_commutator_trivial A (kF_F hσk) hhK
  have hmem : ∀ x y, (A.t x)⁻¹ * g * A.t y ∈ Gal (D.kF ⊔ A.M) ↔ x = y := fun x y => by
    rw [mem_iff A hgk hgω, hgc, zero_add]
    exact ⟨fun e => (cc_bij A).1 e, fun e => by rw [e]⟩
  let S : Fin B.p → ℤ := fun x => (N : ℤ) * ((2 : ℤ) ^ idx (rot x) - 2 ^ idx x)
  have hval : ∀ x, A.a ((A.t x)⁻¹ * g * A.t x) = Pi.single i0 ((S x : ℤ) : ℤ_[B.p]) := by
    intro x
    set q := (A.t x)⁻¹ * σ * A.t (rot x) with hqdef
    have hq' : q ∈ Gal (D.kF ⊔ A.M) := (mem_iff A hσk hσω x (rot x)).2 (by rw [hσc, hrot]; ring)
    have h1 := mem_gal_kF_sup_M_of_mem_gal_Kt A (t_conj A (rot x) hhK)
    have h2 := mem_gal_kF_sup_M_of_mem_gal_Kt A (t_conj A x hhK)
    have he : (A.t x)⁻¹ * g * A.t x =
        q * ((A.t (rot x))⁻¹ * h * A.t (rot x)) * q⁻¹ * ((A.t x)⁻¹ * h * A.t x)⁻¹ := by
      rw [hqdef, hgdef]; group
    rw [he, a_mul A (mul_mem (mul_mem hq' h1) (inv_mem hq')) (inv_mem h2), a_mul A (mul_mem hq' h1) (inv_mem hq'),
      a_mul A hq' h1, a_inv A hq', a_inv A h2]
    have e1 : A.a ((A.t (rot x))⁻¹ * h * A.t (rot x)) = _ := hh (rot x)
    have e2 : A.a ((A.t x)⁻¹ * h * A.t x) = _ := hh x
    rw [e1, e2]
    funext i
    by_cases hi : i = i0
    · subst hi; simp [S]; ring
    · simp [hi]
  let r : Fin B.p → c.O := fun x => A.psiIntegral c ((A.t x)⁻¹ * g * A.t x)
  have hdiag : A.InducedAxisMatrix c g = Matrix.diagonal fun x =>
      algebraMap c.O (A.AxisIwasawaAlgebra c) (r x) * ArtinSoluble.Iwasawa.of c.O (Multiplicative.ofAdd (Pi.single i0 ((S x : ℤ) : ℤ_[B.p]))) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.diagonal_apply_eq]
      simp only [F0.InducedAxisMatrix, if_pos ((hmem x x).2 rfl), F0.xi, hval, r]
    · rw [Matrix.diagonal_apply_ne _ hxy]
      simp only [F0.InducedAxisMatrix, if_neg (fun e => hxy ((hmem x y).1 e))]
  rw [hdiag, eisensteinInvariant_charpolyRev_diagonal hq]
  obtain ⟨⟨_, _, -, -, hunit, -⟩, -⟩ := hO B c
  have hmax : ∀ o : c.O, ‖(o : Ql B.p)‖ < 1 → o ∈ IsLocalRing.maximalIdeal c.O := fun o ho => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
    exact ho.ne
  set m := IsLocalRing.maximalIdeal c.O
  have hr : ∀ x, Ideal.Quotient.mk m (r x) = 1 := fun x => by
    refine ((Ideal.Quotient.eq (y := 1)).2 (hmax _ ?_)).trans (map_one _)
    push_cast
    rw [coe_integralCharacter_eq_entry A hc ((hmem x x).2 rfl)]
    exact A.prop _ ((hmem x x).2 rfl)
  have hp : (B.p : c.O) ∈ m := hmax _ (by push_cast; exact ArtinGaloisProofs.GroupRingAugmentation₂.norm_p_lt)
  have key := not_radical (p := B.p) (d := A.dW) m (IsLocalRing.maximalIdeal.isMaximal c.O).ne_top hp i0
    (Finset.univ.filter fun J : Finset (Fin B.p) => J ≠ ∅ ∧ J ≠ Finset.univ)
    (fun J => ∑ x ∈ J, S x) (fun J hJ => by
      rw [Finset.mem_filter] at hJ
      simp only [S, ← Finset.mul_sum]
      exact mul_ne_zero (Int.natCast_ne_zero.2 hN) (geom_ne rot idx hidx hcyc J hJ.2.1 hJ.2.2))
    (fun J => ∏ x ∈ J, r x) (fun J => by
      rw [← Ideal.Quotient.eq, map_prod, map_one]
      exact Finset.prod_eq_one fun x _ => hr x)
  convert key using 2
  unfold ProperSubsetEulerProduct
  refine Finset.prod_congr (by congr) fun J _ => ?_
  rw [Finset.prod_mul_distrib, map_prod, ← map_prod (ArtinSoluble.Iwasawa.of c.O (G := A.Wax)), ← ofAdd_sum]
  congr 4
  funext i
  by_cases hi : i = i0
  · subst hi; simp [Finset.sum_apply]
  · simp [Finset.sum_apply, hi]

end ArtinGaloisProofs.F8E_8b

theorem ArtinGalois.Fam.n_L8b_holds : ArtinGalois.Fam.EisensteinLocusFifthImplication := by
  unfold ArtinGalois.Fam.EisensteinLocusFifthImplication
  intro _ hO _ hq hnull hF _ B D A c hc K1 _ hR
  obtain ⟨σ, hσ, h, hh, he⟩ := ArtinGaloisProofs.F8E_8b.exists_diagonal_element_notMem_radical A hq hc hO hF K1 hR
  obtain ⟨w, P, f, hw, hf, hlim⟩ := (hnull B.p K1).2 σ hσ h hh
  exact ⟨w, P, f, _, hw, hf, he, ArtinGaloisProofs.F8E_8b.limit A hc hlim⟩
