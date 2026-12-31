import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Eigenbasis
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TriangularMinors
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.SemistableToCrystalline
section

open scoped Classical TensorProduct
open Polynomial

namespace PadicHodge.Z
open W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem deg_iff (g : Γ p) : Deg g 0 0 ↔ ∀ z, IsFrobeniusPeriodic z → σF g z = z := by
  have k : Deg g 0 0 ↔ ∀ y : Fl p, nF (σF g y - y) < 1 := by
    refine ⟨fun h y => ?_, fun h x hx => ?_⟩
    · obtain ⟨b, hb⟩ := exists_padicAlgClosure_norm_sub_lt (y.untilt : ℂ_[p]) one_pos
      have h2 : ‖b‖ ≤ 1 := by
        have := (IsUltrametricDist.norm_add_le_max _ (-((y.untilt : ℂ_[p]) - b))).trans
          (max_le (tiltNorm_le_one₃ y) (by rw [norm_neg]; exact hb.le))
        rwa [show (y.untilt : ℂ_[p]) + -((y.untilt : ℂ_[p]) - b) = b by ring, PadicComplex.norm_extends] at this
      have h3 := h b h2
      rw [pow_zero, pow_one, pow_one, ← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub,
        ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, ← σC_coe] at h3
      have U := fun {a b : ℂ_[p]} (c : ‖a‖ < 1) (d : ‖b‖ < 1) =>
        (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)
      have := U (U ((norm_σC g _).trans_lt hb) h3) ((norm_neg _).trans_lt hb)
      rw [tiltNorm_sub_lt_one_iff_untilt, untilt_σF]
      change ‖σC g (y.untilt : ℂ_[p]) - _‖ < 1
      rwa [show ∀ a : ℂ_[p], σC g (a - b) + (σC g b - b) + -(a - b) = σC g a - a from
        fun a => by rw [map_sub]; ring] at this
    · obtain ⟨y, hy⟩ := untilt_surj (p := p) ⟨x, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩
      have := (tiltNorm_sub_lt_one_iff_untilt _ _).1 (h y)
      rw [untilt_σF, hy] at this
      change ‖σC g x - x‖ < 1 at this
      rw [σC_coe, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_sub, ← PadicComplex.coe_eq,
        PadicComplex.norm_extends] at this
      simpa using this
  rw [k]
  refine ⟨fun h z hz => IsFrobeniusPeriodic.eq (hz.σ g) hz (h z), fun h y => ?_⟩
  refine (tiltNorm_sub_le_max_sub_sub _ (pi0 p y) _).trans_lt (max_lt ?_ (by rw [tiltNorm_sub_comm]; exact (pi0_spec y).1))
  rw [← h _ (pi0_spec y).2, ← map_sub, tiltNorm_galois₃]; exact (pi0_spec y).1
variable (p) in
def InertiaSubgroup₂ : Subgroup (Γ p) where
  carrier := {g | Deg g 0 0}
  one_mem' := (deg_iff _).2 fun z _ => σF_one z
  mul_mem' := fun a b => (deg_iff _).2 fun z h => by rw [σF_mul, (deg_iff _).1 b z h, (deg_iff _).1 a z h]
  inv_mem' := fun {g} a => (deg_iff _).2 fun z h => σF_injective g (by
    rw [← σF_mul, mul_inv_cancel, σF_one, (deg_iff _).1 a z h])
instance : (InertiaSubgroup₂ p).Normal := ⟨fun a h g => (deg_iff _).2 fun z hz => by
  rw [σF_mul, σF_mul, (deg_iff _).1 h _ (hz.σ _), ← σF_mul, mul_inv_cancel, σF_one]⟩

theorem ex_zeta {Z : Subgroup (Γ p)} (ho : IsOpen (Z : Set (Γ p))) (hI : InertiaSubgroup₂ p ≤ Z) :
    ∃ (Q : ℕ) (ζ : Fl p), 0 < Q ∧ IsFrobeniusPeriodic ζ ∧ IsPrimitiveRoot ζ Q ∧ ∀ g, σF g ζ = ζ → g ∈ Z := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨t, ht⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun z : {z : Fl p // IsFrobeniusPeriodic z} => {g | σF g z.1 = z.1}) (fun z => by
      obtain ⟨n, h1, h2⟩ := z.2
      obtain ⟨U, hU, h⟩ := (fl1.pi0_fix _ n h1 h2).2
      let V : Subgroup (Γ p) := ⟨⟨⟨{g | σF g z.1 = z.1}, fun {a b} (x : _ = _) (y : _ = _) => by
        change _ = _; rw [σF_mul, y, x]⟩, σF_one _⟩, fun {g} (x : _ = _) => σF_injective g (by
          rw [← σF_mul, mul_inv_cancel, σF_one, x])⟩
      exact V.isClosed_of_isOpen (Subgroup.isOpen_mono (H₁ := U) h hU))
    (Set.disjoint_iff_inter_eq_empty.2 <| Set.eq_empty_of_forall_notMem fun g hg => hg.1 (hI ((deg_iff g).2 fun z hz =>
      Set.mem_iInter.1 hg.2 ⟨z, hz⟩)))
  obtain ⟨n, h1, h2⟩ : ∃ n, 0 < n ∧ ∀ z ∈ t, z.1 ^ p ^ n = z.1 := by
    choose n h1 h2 using fun z : {z : Fl p // IsFrobeniusPeriodic z} => z.2
    refine ⟨∏ z ∈ t, n z, Finset.prod_pos fun z _ => h1 z, fun z hz => ?_⟩
    rw [← Finset.mul_prod_erase _ _ hz]; exact pow_fix (h2 z) _
  obtain ⟨Q, hQ⟩ : ∃ Q, p ^ n = Q + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (pow_pos hp.pos _)).symm⟩
  have h0 : 0 < Q := by have := Nat.one_lt_pow h1.ne' hp.one_lt; omega
  have : NeZero (Q : Fl p) := ⟨fun e => by
    have := congrArg (Nat.cast (R := Fl p)) hQ
    simp [e, h1.ne'] at this⟩
  obtain ⟨ζ, hζ⟩ := fl1.root (cyclotomic Q (Fl p)) (cyclotomic.monic _ _)
    (by rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 h0)
  rw [isRoot_cyclotomic_iff] at hζ
  refine ⟨Q, ζ, h0, ⟨n, h1, by rw [hQ, pow_succ, hζ.pow_eq_one, one_mul]⟩, hζ, fun g hg => by_contra fun h => ?_⟩
  refine Set.notMem_empty g (ht.inter_eq ▸ ⟨h, Set.mem_iInter₂.2 fun z hz => ?_⟩)
  change _ = _
  by_cases e : z.1 = 0
  · rw [e, map_zero]
  have : NeZero Q := ⟨h0.ne'⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := z.1) (mul_right_cancel₀ e (by
    rw [← pow_succ, ← hQ, h2 z hz, one_mul]))
  rw [← hi, map_pow, hg]

theorem idem_B (Z : Subgroup (Γ p)) [Z.Normal] [Fintype (Γ p ⧸ Z)] (ho : IsOpen (Z : Set (Γ p)))
    (hI : InertiaSubgroup₂ p ≤ Z) : ∃ e : Γ p ⧸ Z → Qp p ⊗[ℤ_[p]] Bcris p, CompleteOrthogonalIdempotents e ∧
      ∀ g q, algClosureTensorMap (σB g) (e q) = e (g * q) := by
  obtain ⟨Q, ζ, h0, hb, hζ, hZ⟩ := ex_zeta ho hI
  have : NeZero Q := ⟨h0.ne'⟩
  choose a _ ha using fun g : Γ p => hζ.eq_pow_of_pow_eq_one (ξ := σF g ζ) (by
    rw [← map_pow, hζ.pow_eq_one, map_one])
  obtain ⟨ω, hω⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (ζ.untilt : ℂ_[p])) (IsIntegral.of_pow h0 (by
    rw [← SubmonoidClass.coe_pow, ← map_pow, hζ.pow_eq_one, map_one]; exact isIntegral_one))
  have ωp : ∀ i, ((ω ^ i : Qp p) : ℂ_[p]) = (ζ ^ i).untilt := fun i => by
    rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, hω, map_pow]; rfl
  have fb : ∀ i, IsFrobeniusPeriodic (ζ ^ i) := fun i => by
    obtain ⟨n, h1, h2⟩ := hb; exact ⟨n, h1, by rw [← pow_mul, mul_comm, pow_mul, h2]⟩
  have inj : ∀ i j, ω ^ i = ω ^ j ↔ ζ ^ i = ζ ^ j := fun i j =>
    ⟨fun h => IsFrobeniusPeriodic.eq (fb i) (fb j) ((tiltNorm_sub_lt_one_iff_untilt _ _).2 (by rw [← ωp, ← ωp, h]; simp)),
      fun h => coe_inj (by rw [ωp, ωp, h])⟩
  have pω : IsPrimitiveRoot ω Q := ⟨by simpa [hζ.pow_eq_one] using (inj Q 0).2,
    fun l hl => hζ.dvd_of_pow_eq_one l (by simpa [hl] using (inj l 0).1)⟩
  have gω : ∀ g : Γ p, g ω = ω ^ a g := fun g => coe_inj (by rw [ωp, ha, untilt_σF, ← σC_coe, hω]; rfl)
  have ga : ∀ (g : Γ p) η, IsPrimitiveRoot η Q → g η = η ^ a g := fun g η h => by
    obtain ⟨i, -, rfl⟩ := pω.eq_pow_of_pow_eq_one h.pow_eq_one
    rw [map_pow, gω, ← pow_mul, ← pow_mul, mul_comm]
  have st : ∀ (g : Γ p) η, IsPrimitiveRoot η Q → g η = η → g ∈ Z := fun g η h e => hZ g (by
    obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one pω.pow_eq_one
    rw [← ha, ← pow_one ζ, ← pow_mul, ← inj, one_mul, ← gω, pow_one, ← hi, map_pow, e])
  choose s hs using fun η : Qp p => show ∃ s : Γ p, s (Quotient.mk (MulAction.orbitRel (Γ p) _) η).out = η from
    (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (Γ p) _) η)).symm :)
  have hκ : ∀ (g : Γ p) η, IsPrimitiveRoot η Q → ((s (g η))⁻¹ : Γ p ⧸ Z) = (g : Γ p ⧸ Z)⁻¹ * (s η : Γ p ⧸ Z)⁻¹ :=
    fun g η h => by
      have e : Quotient.mk (MulAction.orbitRel (Γ p) _) (g η) = Quotient.mk _ η := Quotient.sound ⟨g, rfl⟩
      have h1 := hs (g η)
      have h2 := hs η
      rw [e] at h1
      generalize (Quotient.mk (MulAction.orbitRel (Γ p) _) η).out = y at h1 h2
      have py : IsPrimitiveRoot y Q := (h2 ▸ h :).of_map_of_injective (s η).injective
      rw [← mul_inv_rev, inv_inj, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      refine st _ y py ?_
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, h1]
      generalize s η = r at h2 ⊢
      rw [← h2, AlgEquiv.mul_apply, ga r y py, map_pow, ga r _ (py.map_of_injective g.injective)]
  let j : Ainf p →+* Qp p ⊗[ℤ_[p]] Bcris p :=
    (Algebra.TensorProduct.includeRight.comp (cB.comp aC)).toRingHom
  have z : ∀ f f' : (Qp p)[X], (∀ η, IsPrimitiveRoot η Q → f.eval η = f'.eval η) →
      aeval (j (tm ζ)) f = aeval (j (tm ζ)) f' := fun f f' h => by
    obtain ⟨c, hc⟩ : cyclotomic Q (Qp p) ∣ f - f' := by
      rw [cyclotomic_eq_prod_X_sub_primitiveRoots pω]
      exact Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _)
        fun η hη => dvd_iff_isRoot.2 (by simp [h η ((mem_primitiveRoots h0).1 hη)])
    have := congrArg j ((hζ.map_of_injective (f := WittVector.teichmuller p) fun a b e => by
      simpa [coeffZero_teichmuller] using congrArg c0 e).isRoot_cyclotomic h0)
    rw [← eval_map_apply, map_cyclotomic, map_zero] at this
    rw [← sub_eq_zero, ← map_sub, hc, map_mul, aeval_def, eval₂_eq_eval_map, map_cyclotomic, this, zero_mul]
  choose P hP using fun q : Γ p ⧸ Z => show ∃ P : (Qp p)[X], ∀ η, IsPrimitiveRoot η Q →
      P.eval η = if (s η : Γ p ⧸ Z)⁻¹ = q then 1 else 0 from
    ⟨Lagrange.interpolate (primitiveRoots Q _) id fun η => if (s η : Γ p ⧸ Z)⁻¹ = q then 1 else 0, fun η h =>
      Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn ((mem_primitiveRoots h0).2 h)⟩
  refine ⟨fun q => aeval (j (tm ζ)) (P q), ⟨⟨fun q => ?_, fun q q' h => ?_⟩, ?_⟩, fun g q => ?_⟩
  · exact (map_mul _ _ _).symm.trans (z _ _ fun η h => by simp [hP _ η h])
  · refine (map_mul _ _ _).symm.trans ((z _ 0 fun η h' => ?_).trans (map_zero _))
    simp only [eval_mul, hP _ η h', eval_zero]
    split_ifs with a b
    · exact absurd (a.symm.trans b) h
    all_goals simp
  · exact (map_sum _ _ _).symm.trans ((z _ 1 fun η h => by simp [eval_finsetSum, hP _ η h]).trans (map_one _))
  · have : algClosureTensorMap (σB g) (j (tm ζ)) = aeval (j (tm ζ)) (X ^ a g : (Qp p)[X]) := by
      rw [map_pow, aeval_X, ← map_pow, ← tiltTeichmuller_pow, ha, ← galois_teichmuller_ainf]
      simp [j, algClosureTensorMap, σB, extendBcris_acrisToBcris, eA_aC_eq_aC_map]
    rw [← aeval_algHom_apply, this, ← aeval_comp]
    refine z _ _ fun η h => ?_
    rw [eval_comp, eval_pow, eval_X, ← ga g η h, hP _ _ h, hP _ _ (h.map_of_injective g.injective), hκ g η h]
    simp only [inv_mul_eq_iff_eq_mul]

theorem unr_desc {n : ℕ} {H U : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (hU : IsOpen (U : Set (Γ p)))
    (hI : ∀ g ∈ H, Deg g 0 0 → g ∈ U) (hσ : ∀ (g h : Γ p) (x : Qp p ⊗[ℤ_[p]] Bcris p), algClosureTensorMap (σB (g * h)) x = algClosureTensorMap (σB g) (algClosureTensorMap (σB h) x))
    (h : Adm σB U ρ) : Adm σB H ρ := by
  have ho : IsOpen (((H ⊓ U).normalCore : Subgroup (Γ p)) : Set (Γ p)) := by
    have := (H ⊓ U).quotient_finite_of_isOpen (hρ.1.inter hU)
    have := (H ⊓ U).finiteIndex_of_finite_quotient
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ (hρ.1.inter hU)))
  have ho' := Subgroup.isOpen_mono (le_sup_left (a := (H ⊓ U).normalCore) (b := InertiaSubgroup₂ p)) ho
  have := Subgroup.quotient_finite_of_isOpen _ ho'
  have := Fintype.ofFinite (Γ p ⧸ ((H ⊓ U).normalCore ⊔ InertiaSubgroup₂ p))
  obtain ⟨e, e1, e2⟩ := idem_B _ ho' le_sup_right
  refine IsAdmissibleOver.desc (σ := fun g => algClosureTensorMap (σB g)) hσ _ e e1 e2 hρ (h.imp fun W hW g hg => hW g ?_)
  obtain ⟨v, hv, i, hi, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg.2
  have hv := Subgroup.normalCore_le _ hv
  exact mul_mem hv.2 (hI i ((H.mul_mem_cancel_left hv.1).1 hg.1) hi)
end
end PadicHodge.Z
end
section

open scoped TensorProduct Classical Matrix
open Polynomial PadicHodge.G

namespace PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem C_ext {T : Type} [CommRing T] (h0 : ∀ x : T, p * x = 0 → x = 0)
    (h1 : ∀ x : T, (∀ n, (p : T) ^ n ∣ x) → x = 0) (f g : Acris p →+* T)
    (ha : ∀ a, f (aC a) = g (aC a)) (z) : f z = g z := by
  have e2 : ∀ y, f (cc p y) = g (cc p y) := fun y => by
    obtain ⟨n, j, e⟩ := ainfP_exists_p_pow_mul_eq_algebraMap y.1
    have := ha j
    rw [show aC j = cc p (p ^ n * y) from congrArg (cc p) (Subtype.ext e.symm : ac p j = p ^ n * y)] at this
    simp only [map_mul, map_pow, map_natCast] at this
    exact sub_eq_zero.1 (Reg.eq_zero_of_pow_mul_eq_zero₃ (a := (p : T)) (b := 1) ⟨h0, by simp⟩ n _ (by linear_combination this))
  refine sub_eq_zero.1 (h1 _ fun n => ?_)
  obtain ⟨y, hy⟩ := isCpl_cc_span_p.dense z n
  obtain ⟨c, hc⟩ := mem_span_singleton_pow_iff_pow_dvd.1 hy
  exact ⟨f c - g c, by simp [sub_eq_iff_eq_add'.1 hc, e2]; ring⟩
theorem extendBcris_comp_eq_of_comm {f g f' g' : Ainf p →ₐ[ℤ_[p]] Ainf p} (a : Good f) (b : Good g) (a' : Good f') (b' : Good g')
    (h : ∀ x, f (g x) = f' (g' x)) (x) : extB a (extB b x) = extB a' (extB b' x) :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (muMon p) (j := ((extB a).comp (extB b)).toRingHom)
    (k := ((extB a').comp (extB b')).toRingHom) (RingHom.ext fun z => by
      change extB a (extB b (cB z)) = extB a' (extB b' (cB z))
      simp only [extendBcris_acrisToBcris]
      exact congrArg cB (C_ext acris_eq_zero_of_p_mul_eq_zero₂ (fun _ => C_haus) ((eA a).comp (eA b)).toRingHom
        ((eA a').comp (eA b')).toRingHom (fun y => by simp [eA_aC_eq_aC_map, h]) z))) x
theorem galois_bcris_mul (g h : Γ p) (x) : σB (g * h) x = σB g (σB h x) :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (muMon p) (j := (σB (g * h)).toRingHom)
    (k := ((σB g).comp (σB h)).toRingHom) (RingHom.ext fun z => by
      change extB (good_σ (g * h)) (cB z) = extB (good_σ g) (extB (good_σ h) (cB z))
      simp only [extendBcris_acrisToBcris]
      exact congrArg cB (C_ext acris_eq_zero_of_p_mul_eq_zero₂ (fun _ => C_haus) (eA (good_σ (g * h))).toRingHom
        ((eA (good_σ g)).comp (eA (good_σ h))).toRingHom (fun y => by simp [eA_aC_eq_aC_map, σA_mul]) z))) x
theorem galois_frobenius_comm_bcris (g : Γ p) (x) : σB g (φB x) = φB (σB g x) := extendBcris_comp_eq_of_comm _ _ _ _ (σA_φA g) x
theorem galois_bst_C (g : Γ p) (x) : σS g (C x) = C (σB g x) := eval₂_C _ _
theorem galois_bst_X (g : Γ p) : σS g X = X + C (cB (logT (kummerCocycle₃ g))) := eval₂_X _ _
theorem φS_C (x : Bcris p) : φS (C x) = C (φB x) := eval₂_C _ _
theorem φS_X : φS (X : Bst p) = (p : Bst p) * X := eval₂_X _ _
theorem kummerCocycle_mul_eq_mul_galois (g h : Γ p) : kummerCocycle₃ (g * h) = kummerCocycle₃ g * σF g (kummerCocycle₃ h) := mul_right_cancel₀ pFlat_ne_zero₇ (by
  rw [← (galois_pb_eq_kum_mul_and_untilt_kum _).1, σF_mul, (galois_pb_eq_kum_mul_and_untilt_kum h).1, map_mul, (galois_pb_eq_kum_mul_and_untilt_kum g).1]; ring)
theorem galois_bst_mul (g h : Γ p) (x) : σS (g * h) x = σS g (σS h x) :=
  RingHom.congr_fun (Polynomial.ringHom_ext (f := (σS (g * h)).toRingHom)
    (g := ((σS g).comp (σS h)).toRingHom) (fun a => by simp [galois_bst_C, galois_bcris_mul]) (by
      have := galois_logTeichmuller g (galois_pb_eq_kum_mul_and_untilt_kum h).2
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, galois_bst_X, map_add, galois_bst_C, kummerCocycle_mul_eq_mul_galois]
      rw [logTeichmuller_mul (galois_pb_eq_kum_mul_and_untilt_kum g).2 (by rw [untilt_σF, (galois_pb_eq_kum_mul_and_untilt_kum h).2, map_one]), σB, extendBcris_acrisToBcris, ← this,
        map_add, map_add, add_assoc]; rfl)) x
theorem galois_frobenius_comm_bst (g : Γ p) (x) : σS g (φS x) = φS (σS g x) :=
  RingHom.congr_fun (Polynomial.ringHom_ext (f := ((σS g).comp φS).toRingHom)
    (g := (φS.comp (σS g)).toRingHom) (fun a => by simp [galois_bst_C, φS_C, galois_frobenius_comm_bcris]) (by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, galois_bst_X, map_add, φS_C, φS_X,
        map_mul, map_natCast]
      rw [φB, extendBcris_acrisToBcris, show eA good_φ _ = _ from frobenius_logTeichmuller (galois_pb_eq_kum_mul_and_untilt_kum g).2]
      simp [mul_add])) x
theorem bstMonodromy_galois (g : Γ p) (x) : BstMonodromy (σS g x) = σS g (BstMonodromy x) := by
  have : derivative (σS g x) = σS g (derivative x) := by
    induction x using Polynomial.induction_on with
    | C a => simp [galois_bst_C]
    | add a b h h' => simp [h, h']
    | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, derivative_mul, derivative_mul, h]; simp [galois_bst_X]
  simp [BstMonodromy, this]
variable (p) in
abbrev dD : BdRPlus p →+* BdR p := algebraMap _ _
theorem sD_d (g : Γ p) (x) : σD g (dD p x) = dD p (σDp g x) := by
  simp only [σD, AlgHom.coe_mk]
  exact IsLocalization.map_eq _ _
theorem sD_mul (g h : Γ p) (x) : σD (g * h) x = σD g (σD h x) :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (deRhamSubmonoid p) (j := (σD (g * h)).toRingHom)
    (k := ((σD g).comp (σD h)).toRingHom) (RingHom.ext fun z => by simp [sD_d, σDp_mul])) x
theorem dD_injective : Function.Injective (dD p) :=
  have := D_loc (p := p)
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors xB_ne_zero)
theorem isUnit_dD_xB : IsUnit (dD p (xiBdRPlus p)) :=
  have := D_loc (p := p)
  IsLocalization.Away.algebraMap_isUnit _
variable (p) in
def tD : BdRPlus p := (ex_t (p := p) max drs).choose
theorem tBdRPlus_associated_xi : Associated (tD p) (xiBdRPlus p) := (ex_t (p := p) max drs).choose_spec.1
theorem galois_tBdRPlus (g) : σDp g (tD p) = fD p (epsL g) * tD p := by
  rw [coe_algClosureToBdRPlus]; exact (ex_t (p := p) max drs).choose_spec.2.1 g
variable (p) in
def tU : (BdR p)ˣ := ((tBdRPlus_associated_xi.map (dD p)).isUnit_iff.2 isUnit_dD_xB).unit
theorem tUnit_bdR_val : (tU p).val = dD p (tD p) := rfl
variable (p) in
def fZ : Qp p →ₐ[ℤ_[p]] BdR p := ⟨(dD p).comp (fD p), fun a => congrArg (dD p) (algClosureToBdRPlus_padicInt a)⟩
theorem fZ_σ (g : Γ p) (a) : σD g (fZ p a) = fZ p (g a) := (sD_d g _).trans (congrArg _ (galois_algClosureToBdRPlus g a))
theorem D_rep (x : BdR p) : ∃ (k : ℕ) (y : BdRPlus p), dD p y = (tU p).val ^ k * x := by
  have := D_loc (p := p)
  obtain ⟨⟨y, _, k, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (xiBdRPlus p)) x
  obtain ⟨u, hu⟩ := tBdRPlus_associated_xi (p := p).symm
  exact ⟨k, y * u ^ k, by simp only [tUnit_bdR_val, ← hu, map_mul, map_pow, ← h]; ring⟩
theorem D_inv {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (x : BdR p) (h : ∀ g ∈ H, σD g x = x) :
    ∃ a, x = fZ p a := by
  have key : ∀ x : BdR p, (∀ g ∈ H, σD g x = x) → x ≠ 0 → ∃ u : (BdRPlus p)ˣ, x = dD p u := fun x h h0 => by
    obtain ⟨k, y, hy⟩ := D_rep x
    obtain ⟨m, v, rfl⟩ := D_fac (x := y) (fun e => h0 (by
      rw [e, map_zero] at hy; exact ((tU p).isUnit.pow k).mul_right_eq_zero.1 hy.symm))
    obtain ⟨w, hw⟩ := tBdRPlus_associated_xi (p := p)
    obtain ⟨u, hu⟩ : ∃ u : (BdRPlus p)ˣ, (tU p).val ^ m * dD p u = (tU p).val ^ k * x :=
      ⟨w ^ m * v, by rw [← hy, ← hw]; simp [tUnit_bdR_val, mul_pow, mul_assoc]⟩
    by_cases e : m = k
    · exact ⟨u, (((tU p).isUnit.pow k).mul_left_cancel (e ▸ hu)).symm⟩
    refine absurd ((tate H ho (thD p u)).2 (k - m) (by omega) fun g hg => ?_) ((G.D_unit _).1 u.isUnit)
    have h1 := congrArg (σD g) hu
    simp only [map_mul, map_pow, tUnit_bdR_val, sD_d, galois_tBdRPlus, h g hg, mul_pow, mul_assoc] at h1 hu
    rw [← hu, mul_left_comm, mul_left_comm (_ ^ k)] at h1
    have h2 := ((tU p).isUnit.pow m).mul_left_cancel h1
    simp only [← map_pow, ← map_mul] at h2
    have h3 := congrArg (thD p) (dD_injective h2)
    simp only [map_mul, map_pow, thetaBdR_algClosureToBdRPlus, thetaBdR_galois] at h3
    rw [coe_epsL_zpow_eq_eC_zpow, zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g), zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g)), mul_comm]
    exact h3
  by_cases h0 : x = 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨u, rfl⟩ := key x h h0
  obtain ⟨a, h1, h2⟩ := (tate H ho (thD p u)).1 fun g hg => by
    rw [← thetaBdR_galois, dD_injective ((sD_d g _).symm.trans (h g hg))]
  refine ⟨a, by_contra fun h3 => ?_⟩
  obtain ⟨v, hv⟩ := key _ (fun g hg => by rw [map_sub, h g hg, fZ_σ, h1 g hg]) (sub_ne_zero.2 h3)
  refine (G.D_unit _).1 v.isUnit ?_
  rw [show v.val = u - fD p a from dD_injective ((map_sub (dD p) u.val (fD p a)).trans hv).symm, map_sub, thetaBdR_algClosureToBdRPlus, h2, sub_self]

section
variable {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B']
theorem tmap_tmap_eq_of_comm_sq {a b c d : B →ₐ[ℤ_[p]] B} (h : ∀ x, a (b x) = c (d x)) (x : Qp p ⊗[ℤ_[p]] B) :
    algClosureTensorMap a (algClosureTensorMap b x) = algClosureTensorMap c (algClosureTensorMap d x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [algClosureTensorMap, h]
  | add a b h h' => simp only [map_add, h, h']
theorem algClosureTensorMap_mul {σ : Γ p → B →ₐ[ℤ_[p]] B} (h : ∀ g h x, σ (g * h) x = σ g (σ h x)) (g k) (x : Qp p ⊗[ℤ_[p]] B) :
    algClosureTensorMap (σ (g * k)) x = algClosureTensorMap (σ g) (algClosureTensorMap (σ k) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [algClosureTensorMap, h]
  | add a b h h' => simp only [map_add, h, h']
theorem cmap_tmap_eq_tmap_cmap {a : B →ₐ[ℤ_[p]] B} {a' : B' →ₐ[ℤ_[p]] B'} {f : B →ₐ[ℤ_[p]] B'} (h : ∀ x, f (a x) = a' (f x))
    (x) : coeffTensorMap (Qp p) f (algClosureTensorMap a x) = algClosureTensorMap a' (coeffTensorMap (Qp p) f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [algClosureTensorMap, coeffTensorMap, h]
  | add a b h h' => simp only [map_add, h, h']
theorem coeffTensorMap_injective {f : B →ₐ[ℤ_[p]] B'} (h : Function.Injective f) : Function.Injective (coeffTensorMap (Qp p) f) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := Qp p) f.toLinearMap h
def gZ (δ : Γ p) : Qp p →ₐ[ℤ_[p]] Qp p := ⟨δ, galois_apply_algebraMap_padicInt δ⟩
variable (f : Qp p →ₐ[ℤ_[p]] B)
def nz (δ : Γ p) : Qp p ⊗[ℤ_[p]] B →+* B :=
  (Algebra.TensorProduct.productMap (f.comp (gZ δ)) (AlgHom.id _ _)).toRingHom
theorem nz_tmul (δ : Γ p) (a b) : nz f δ (a ⊗ₜ b) = f (δ a) * b := rfl
theorem nz_alg (δ : Γ p) (a) : nz f δ (algebraMap _ _ a) = f (δ a) := mul_one _
theorem nz_tmap_eq_nz_inv_mul {σ : B →ₐ[ℤ_[p]] B} {g : Γ p} (h : ∀ a, σ (f a) = f (g a)) (δ : Γ p) (x) :
    nz f δ (algClosureTensorMap σ x) = σ (nz f (g⁻¹ * δ) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [algClosureTensorMap, nz_tmul, h]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem nz_spec : (∀ x y, (∀ δ, nz f δ x = nz f δ y) → x = y) ∧
    (∀ x, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ u ∈ U, ∀ δ, nz f (δ * u) x = nz f δ x) ∧
    ∀ (F : Γ p → B) (U : Subgroup (Γ p)), IsOpen (U : Set (Γ p)) → (∀ u ∈ U, ∀ δ, F (δ * u) = F δ) →
      ∃ x, ∀ δ, nz f δ x = F δ := by
  let _ : Algebra ℚ_[p] B := (f.toRingHom.comp (algebraMap ℚ_[p] (Qp p))).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] B := .of_algebraMap_eq fun a => (f.commutes a).symm
  let f' : Qp p →ₐ[ℚ_[p]] B := ⟨f, fun _ => rfl⟩
  let e := IsLocalization.algebraTensorEquiv (nonZeroDivisors ℤ_[p]) ℚ_[p] (Qp p) B
  have h : ∀ δ x, nz f δ (e x) = ev f' δ x := fun δ x => by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨fun x y => ?_, fun x => ?_, fun F U a b => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simp only [h]; exact fun h => congrArg e (ev_inj f' h)
  · obtain ⟨x, rfl⟩ := e.surjective x
    simp only [h]; exact ev_smooth f' x
  · obtain ⟨x, hx⟩ := ev_surj f' F U a b
    exact ⟨e x, by simpa only [h] using hx⟩
end

theorem inv_int {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (x : Qp p ⊗[ℤ_[p]] BdR p)
    (h : ∀ g ∈ H, algClosureTensorMap (σD g) x = x) : IsIntegral (Qp p) x := by
  obtain ⟨U, hU, h1⟩ := (nz_spec (fZ p)).2.1 x
  choose c hc using fun δ => D_inv (H := H ⊓ U.comap (MulAut.conj δ⁻¹).toMonoidHom)
    (ho.inter (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)))
    (nz (fZ p) δ x) fun g hg => by
      conv_rhs => rw [← h g hg.1, nz_tmap_eq_nz_inv_mul _ (fZ_σ g),
        show g⁻¹ * δ = δ * (δ⁻¹ * g * δ⁻¹⁻¹)⁻¹ by group, h1 _ (inv_mem (show δ⁻¹ * g * δ⁻¹⁻¹ ∈ U from hg.2))]
  have fi : Function.Injective (fZ p) := dD_injective.comp (fD p).injective
  have : Finite (Γ p ⧸ U) := U.quotient_finite_of_isOpen hU
  have := Fintype.ofFinite (Γ p ⧸ U)
  refine ⟨(∏ q : Γ p ⧸ U, minpoly ℚ_[p] (c q.out)).map (algebraMap _ _), (monic_prod_of_monic _ _
    fun _ _ => minpoly.monic (Algebra.IsIntegral.isIntegral _)).map _, (nz_spec (fZ p)).1 _ _ fun δ => ?_⟩
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U δ
  have h2 : c (δ : Γ p ⧸ U).out = c δ := fi (by rw [← hc, ← hc, hu, h1 _ u.2])
  rw [eval₂_map, hom_eval₂, hc, show (nz (fZ p) δ).comp _ = (fZ p).toRingHom.comp (algebraMap ℚ_[p] _) from
    RingHom.ext fun a => (nz_alg (fZ p) δ _).trans (congrArg (fZ p) (δ.commutes a)), map_zero]
  refine (hom_eval₂ _ _ (fZ p).toRingHom _).symm.trans ?_
  rw [eval₂_finsetProd, Finset.prod_eq_zero (Finset.mem_univ (δ : Γ p ⧸ U)), map_zero]
  rw [h2]; exact minpoly.aeval _ _
theorem idem_D (Z : Subgroup (Γ p)) [Z.Normal] [Fintype (Γ p ⧸ Z)] (ho : IsOpen (Z : Set (Γ p))) :
    ∃ e : Γ p ⧸ Z → Qp p ⊗[ℤ_[p]] BdR p, CompleteOrthogonalIdempotents e ∧
      ∀ g q, algClosureTensorMap (σD g) (e q) = e (g * q) := by
  choose e he using fun q : Γ p ⧸ Z => (nz_spec (fZ p)).2.2 (fun δ => if (δ : Γ p ⧸ Z) = q then 1 else 0)
    Z ho fun u hu δ => by rw [QuotientGroup.mk_mul_of_mem δ hu]
  have inj := (nz_spec (fZ p)).1
  refine ⟨e, ⟨⟨fun q => inj _ _ fun δ => by rw [map_mul, he]; split_ifs <;> simp, fun q q' h => inj _ _ fun δ => ?_⟩,
    inj _ _ fun δ => by simp [he]⟩, fun g q => inj _ _ fun δ => ?_⟩
  · rw [map_mul, he, he, map_zero]
    split_ifs with a b
    · exact absurd (a.symm.trans b) h
    all_goals simp
  · rw [nz_tmap_eq_nz_inv_mul _ (fZ_σ g), he, he]
    simp [inv_mul_eq_iff_eq_mul, apply_ite (σD g)]

theorem ex_κ : ∃ κ : BmaxInvertT p (OE (⊥ : PadicCoeffField p)) →ₐ[ℤ_[p]] BdR p, Function.Injective κ ∧
    ∀ g x, κ (σT _ g x) = σD g (κ x) := by
  let τ : Sg (⊥ : PadicCoeffField p) := (⊥ : PadicCoeffField p).val
  have u : ∀ σ : Sg (⊥ : PadicCoeffField p), σ = τ := fun σ => AlgHom.ext fun a => by
    obtain ⟨b, rfl⟩ := (IntermediateField.botEquiv ℚ_[p] (Qp p)).symm.surjective a
    exact (σ.commutes b).trans (τ.commutes b).symm
  have hA := integers_isCoefficientRing (⊥ : PadicCoeffField p)
  obtain ⟨k, h1, h2, h3, h4⟩ : ∃ k : BmaxPlusWithCoefficients p (OE (⊥ : PadicCoeffField p)) →+* BdR p, Function.Injective k ∧
      k (tB p _) = tU p ∧ (∀ g x, k ((mσ _ g).B x) = σD g (k x)) ∧ ∀ a, k (zB p _ a) = algebraMap _ _ a := by
    refine ⟨(dD p).comp ((piD τ).comp (io hA)), dD_injective.comp (Function.Injective.comp
      (fun a b h => deRhamProj_ext fun σ => by rw [u σ]; exact h) (bmaxToDeRham_injective hA)), ?_, fun g x => ?_, fun a => ?_⟩
    · rw [RingHom.comp_apply, RingHom.comp_apply, coe_bmaxToDeRham_eq_iota, ← (ex_t (p := p) max drs).choose_spec.2.2 _ hA, deRhamProj_inclusion]
      rfl
    · simp only [RingHom.comp_apply]
      rw [sD_d, ← deRhamProj_galois, u (AlgHom.comp _ _), coe_bmaxToDeRham_eq_iota, (drs _ hA).iota_σ]
    · simp only [zB, RingHom.comp_apply]
      rw [io_rB_eq_rD, ← jD_aD_eq_rD_iR, deRhamProj_inclusion]; rfl
  obtain ⟨κ, hκ⟩ : ∃ κ : BmaxInvertT p (OE (⊥ : PadicCoeffField p)) →+* BdR p, ∀ x, κ (bT p _ x) = k x :=
    ⟨IsLocalization.Away.lift (tB p _) (g := k) (h2 ▸ (tU p).isUnit), IsLocalization.Away.lift_eq _ _⟩
  refine ⟨⟨κ, fun a => (hκ _).trans (h4 a)⟩, (injective_iff_map_eq_zero κ).2 fun x hx => ?_,
    fun g => RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (tB p (OE (⊥ : PadicCoeffField p))))
      (j := κ.comp (σT _ g).toRingHom) (k := (σD g).toRingHom.comp κ) (RingHom.ext fun z => ?_))⟩
  · obtain ⟨d, y, hy⟩ := clear fun _ : Unit => x
    have := congrArg κ (hy ())
    rw [hκ, map_mul, hx, mul_zero, map_eq_zero_iff _ h1] at this
    exact (tT_unit.pow d).mul_right_eq_zero.1 (by rw [← hy (), this, map_zero])
  · change κ (σT _ g (bT p _ z)) = σD g (κ (bT p _ z))
    rw [σT_b, hκ, hκ, h3]
theorem ex_back : ∃ F : Qp p ⊗[ℤ_[p]] BmaxInvertT p (OE (⊥ : PadicCoeffField p)) →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bcris p,
    (∀ g x, F (algClosureTensorMap (σT _ g) x) = algClosureTensorMap (σB g) (F x)) ∧ ∃ u : (Qp p ⊗[ℤ_[p]] Bcris p)ˣ,
      ∀ g, algClosureTensorMap (σB g) u.val = algebraMap (Qp p) _ (epsL g) * u := by
  obtain ⟨G, a1, ⟨u, hu⟩, a3⟩ := ex_Psi (⊥ : PadicCoeffField p)
  have az : ∀ a, G (zB p _ a) = algebraMap (Qp p) _ (algebraMap _ _ a) := fun a => by
    simp only [zB, RingHom.comp_apply]; rw [← aR_alg, a1]; rfl
  obtain ⟨κ, hκ⟩ : ∃ κ : BmaxInvertT p (OE (⊥ : PadicCoeffField p)) →+* _, ∀ x, κ (bT p _ x) = G x :=
    ⟨IsLocalization.Away.lift (tB p _) (g := G) (hu ▸ u.isUnit), IsLocalization.Away.lift_eq _ _⟩
  have h : ∀ g x, κ (σT _ g x) = algClosureTensorMap (σB g) (κ x) := fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (tB p (OE (⊥ : PadicCoeffField p))))
      (j := κ.comp (σT _ g).toRingHom) (k := (algClosureTensorMap (σB g)).toRingHom.comp κ) (RingHom.ext fun z => by
        change κ (σT _ g (bT p _ z)) = algClosureTensorMap (σB g) (κ (bT p _ z))
        rw [σT_b, hκ, hκ, a3]))
  obtain ⟨F, hF⟩ : ∃ F : Qp p ⊗[ℤ_[p]] BmaxInvertT p (OE (⊥ : PadicCoeffField p)) →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, F (a ⊗ₜ b) = algebraMap _ _ a * κ b :=
    ⟨Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨κ, fun a => (hκ _).trans (az a)⟩
      fun _ _ => .all _ _, fun _ _ => rfl⟩
  refine ⟨F, fun g x => ?_, u, fun g => by rw [hu, ← a3, σ_t, map_mul, az]; rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [hF, map_mul, AlgHom.commutes, ← h, ← hF]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]
end
end PadicHodge.W
end
section

open scoped TensorProduct Classical Matrix
open Matrix PadicHodge.G

namespace PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' : ℕ} {H H' : Subgroup (Γ p)} {ρ τ : LRep p n} {ρ' : LRep p n'}

theorem fix_mat (X : Matrix (Fin n) (Fin n) (Qp p)) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ i j, g (X i j) = X i j :=
  (open_fin (ι := Fin n × Fin n) (P := fun z g => g (X z.1 z.2) = X z.1 z.2) fun _ => open_stab _).imp
    fun _ h => ⟨h.1, fun g hg i j => h.2 g hg (i, j)⟩
theorem fix_fld (h : IsRepL H ρ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ u ∈ H, (ρ u).val.map g = (ρ u).val := by
  obtain ⟨X, hX1⟩ := (trans p).lat n H ρ h
  obtain ⟨E, ρ', -, e1, e2⟩ := (trans p).fld n H _ ⟨h.1, fun a ha b hb => by simp [h.2.1 a ha b hb, mul_assoc],
    (continuousOn_const.mul h.2.2).mul continuousOn_const⟩ hX1 ⊥ inferInstance
  obtain ⟨V, v1, v2⟩ := fix_mat X.val
  refine ⟨E.fixingSubgroup ⊓ V, E.fixingSubgroup_isOpen.inter v1, fun g hg u hu => ?_⟩
  have a : X.val.map g = X.val := by ext i j; exact v2 g hg.2 i j
  have b : (X * ρ u * X⁻¹).val.map g = (X * ρ u * X⁻¹).val := by
    rw [← e2 u hu]; ext i j
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg.1 _ ((ρ' u).val i j).2.1
  have c := congrArg (fun Z : Matrix _ _ _ => Z.map g) (show (X * ρ u * X⁻¹).val * X.val = X.val * (ρ u).val by simp)
  simp only [Matrix.map_mul, a, b] at c
  exact X.isUnit.mul_left_cancel (c.symm.trans (by simp))
def cI (δ : Γ p) : Qp p →+* ℂ_[p] := (cA (p := p)).toRingHom.comp (δ⁻¹ : Γ p).toRingEquiv.toRingHom
theorem galois_complexEmbedding_mul (s δ : Γ p) (a) : σC s (cI (δ * s) a) = cI δ a := by
  refine (σC_coe s _).trans ?_
  change (((s * (δ * s)⁻¹ : Γ p) a : Qp p) : ℂ_[p]) = _
  rw [show s * (δ * s)⁻¹ = δ⁻¹ by group]; rfl
def HasWeightEigenbasis₂ (ρ : LRep p n) (δ : Γ p) (a : Fin n → ℤ) : Prop :=
  ∃ (U : Subgroup (Γ p)) (A : GL (Fin n) ℂ_[p]), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U,
    (ρ g).val.map (cI δ) * A.val.map (σC g) * diagonal (fun l => eC g ^ a l) = A.val
theorem HasWeightEigenbasis₂.has {δ a} (h : HasWeightEigenbasis₂ ρ δ a) (hρ : IsRepL H ρ) : HasHT H ρ δ (Finset.univ.val.map a) := by
  obtain ⟨U, A, ho, h⟩ := h
  obtain ⟨V, v1, v2⟩ := fix_fld hρ
  refine hasHT_of_invariant_columns δ hρ.1 hρ.2.1 v1 v2 (H' := H ⊓ U) (hρ.1.inter ho) inf_le_left A.val A.isUnit a
    fun g hg l => funext fun k => ?_
  have := congrFun (congrFun (h g hg.2) k) l
  rw [mul_diagonal, mul_comm] at this
  exact this
theorem exists_hodgeTateBasis_of_card_eq {δ M} (ho : IsOpen (H : Set (Γ p))) (h : HasHT H ρ δ M) (hM : M.card = n) :
    ∃ a, Finset.univ.val.map a = M ∧ HasWeightEigenbasis₂ ρ δ a := by
  obtain ⟨a, x, h1, h2, li⟩ := WeilDeligneTheory.S.ht_core tate ho h hM
  obtain ⟨H', o', le, ey⟩ := WeilDeligneTheory.S.nu_eig ho a x h2
  obtain ⟨A, hA⟩ : IsUnit (Matrix.of fun l j => WeilDeligneTheory.S.nu δ⁻¹ (x j l)) := linearIndependent_cols_iff_isUnit.1 li
  refine ⟨a, h1, H', A, o', fun g hg => ?_⟩
  ext l j
  rw [Matrix.mul_diagonal, hA, mul_comm, ← coe_epsL_zpow_eq_eC_zpow]
  exact congrFun (ey g hg j) l
theorem hasHodgeTateWeights_unique {δ M M'} (h : HasHT H ρ δ M) (h' : HasHT H ρ δ M') : M = M' :=
  Multiset.ext.2 fun i => (h i).trans (h' i).symm
theorem isHodgeTateLocal_iff_exists_hodgeTateBasis : IsHodgeTateLocal H ρ ↔ IsRepL H ρ ∧ ∀ δ, ∃ a, HasWeightEigenbasis₂ ρ δ a :=
  and_congr_right fun hρ => forall_congr' fun _ =>
    ⟨fun ⟨_, h1, h2⟩ => (exists_hodgeTateBasis_of_card_eq hρ.1 h2 h1).imp fun _ h => h.2, fun ⟨_, h⟩ => ⟨_, by simp, h.has hρ⟩⟩
theorem exists_hodgeTateBasis_of_isHodgeTateLocal {δ M} (h : IsHodgeTateLocal H ρ) (h' : HasHT H ρ δ M) : ∃ a, Finset.univ.val.map a = M ∧ HasWeightEigenbasis₂ ρ δ a := by
  obtain ⟨M', h1, h2⟩ := h.2 δ
  exact exists_hodgeTateBasis_of_card_eq h.1.1 h' (hasHodgeTateWeights_unique h' h2 ▸ h1)
theorem eC_inv_mul_mul (s g : Γ p) : eC (s⁻¹ * g * s) = eC g := by
  rw [eC_map_mul, mul_comm, ← eC_map_mul]; congr 1; group
theorem HasWeightEigenbasis₂.res {X : GL (Fin n) (Qp p)} {s δ : Γ p} {a} (ho : IsOpen (H' : Set (Γ p)))
    (e : ∀ g ∈ H', τ g = X * ρ (s⁻¹ * g * s) * X⁻¹) (h : HasWeightEigenbasis₂ ρ (δ * s) a) : HasWeightEigenbasis₂ τ δ a := by
  obtain ⟨U, A, hU, h⟩ := h
  obtain ⟨V, v1, v2⟩ := fix_mat (X.val.map (δ⁻¹ : Γ p))
  refine ⟨H' ⊓ V ⊓ U.comap (MulAut.conj s⁻¹).toMonoidHom,
    GeneralLinearGroup.map (cI δ) X * GeneralLinearGroup.map (σC s) A, (ho.inter v1).inter
      (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)), fun g hg => ?_⟩
  have h1 := congrArg (·.map (σC s)) (h (s⁻¹ * g * s) (by simpa using hg.2))
  have h2 : (X.val.map (cI δ)).map (σC g) = X.val.map (cI δ) := by
    ext i j; exact (σC_coe g _).trans (congrArg _ (v2 g hg.1.2 i j))
  simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, galois_complexEmbedding_mul, diagonal_map (map_zero _),
    map_zpow₀, galois_cyclotomicCharacter_padicComplex, eC_inv_mul_mul, ← σC_mul, mul_assoc s, mul_inv_cancel_left] at h1
  change _ * (X.val.map (cI δ) * A.val.map (σC s)).map _ * _ = X.val.map (cI δ) * A.val.map (σC s)
  rw [e g hg.1.1, Matrix.map_mul, h2]
  conv_rhs => rw [← h1]
  simp only [Units.val_mul, Matrix.map_mul, Matrix.map_map, Function.comp_def, ← σC_mul, mul_assoc]
  rw [← mul_assoc (X⁻¹.val.map _), ← Matrix.map_mul]; simp
theorem HasWeightEigenbasis₂.tens {τ : LRep p (n * n')} {δ a a'} (ho : IsOpen (H : Set (Γ p)))
    (e : ∀ g ∈ H, (τ g).val = kr (ρ g).val (ρ' g).val) (h : HasWeightEigenbasis₂ ρ δ a) (h' : HasWeightEigenbasis₂ ρ' δ a') :
    HasWeightEigenbasis₂ τ δ fun k => a (finProdFinEquiv.symm k).1 + a' (finProdFinEquiv.symm k).2 := by
  obtain ⟨U, A, hU, h⟩ := h
  obtain ⟨U', A', hU', h'⟩ := h'
  refine ⟨H ⊓ U ⊓ U', krG A A', (ho.inter hU).inter hU', fun g hg => ?_⟩
  simp only [zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g)]
  rw [e g hg.1.1, krG, finKronecker_map, finKronecker_map, ← finKronecker_diagonal (fun l => eC g ^ a l) fun l => eC g ^ a' l, finKronecker_mul₃, finKronecker_mul₃,
    h g hg.1.2, h' g hg.2]
theorem multiset_map_finProdFinEquiv_add_eq_bind (a : Fin n → ℤ) (a' : Fin n' → ℤ) : Finset.univ.val.map
    (fun k => a (finProdFinEquiv.symm k).1 + a' (finProdFinEquiv.symm k).2) =
    (Finset.univ.val.map a).bind fun x => (Finset.univ.val.map a').map (x + ·) := by
  rw [show (fun k => a (finProdFinEquiv.symm k).1 + a' (finProdFinEquiv.symm k).2) =
    (fun z : Fin n × Fin n' => a z.1 + a' z.2) ∘ finProdFinEquiv.symm from rfl, ← Multiset.map_map,
    Multiset.map_univ_val_equiv, ← Finset.univ_product_univ, Finset.product_val]
  simp [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.bind_map, Function.comp_def]
theorem HasWeightEigenbasis₂.dual {δ a} (ho : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, (τ g).val = (ρ g)⁻¹.valᵀ)
    (h : HasWeightEigenbasis₂ ρ δ a) : HasWeightEigenbasis₂ τ δ fun l => - a l := by
  obtain ⟨U, A, hU, h⟩ := h
  refine ⟨H ⊓ U, inverseTransposeGL A, ho.inter hU, fun g hg => ?_⟩
  rw [e g hg.1, transpose_map]
  exact dual_eq (σC g) (map_inv_mul (cI δ) (ρ g)) A.mul_inv
    (by simp [zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g)]) (h g hg.2)
theorem HasWeightEigenbasis₂.one (δ) : HasWeightEigenbasis₂ (1 : LRep p n) δ fun _ => 0 := ⟨⊤, 1, isOpen_univ, fun g _ => by simp⟩
theorem HasWeightEigenbasis₂.diag {χ : Fin n → Γ p → (Qp p)ˣ} {δ} {a : Fin n → ℤ}
    (h : ∀ l, HasWeightEigenbasis₂ (dgL fun _ : Fin 1 => χ l) δ fun _ => a l) : HasWeightEigenbasis₂ (dgL χ) δ a := by
  choose U A hU h using h
  have h0 : ∀ l, (A l).val 0 0 ≠ 0 := fun l => by simpa using (A l).det_ne_zero
  refine ⟨⨅ l, U l, ⟨diagonal fun l => (A l).val 0 0, diagonal fun l => ((A l).val 0 0)⁻¹, by simp [h0],
    by simp [h0]⟩, by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hU, fun g hg => ?_⟩
  simp only [dgL, diagonal_map (map_zero _), diagonal_mul_diagonal]; congr 1; funext l
  simpa [dgL, Matrix.mul_apply] using congrFun (congrFun (h l g (Subgroup.mem_iInf.1 hg l)) 0) 0

theorem deRham_exists_diagonal_tU_pow_form (hρ : IsRepL H ρ) (W : GL (Fin n) (Qp p ⊗[ℤ_[p]] BdR p))
    (hW : ∀ g ∈ H, act σD ρ g W.val = W.val) (δ : Γ p) :
    ∃ (γ : GL (Fin n) (Qp p)) (M : GL (Fin n) (BdRPlus p)) (a : Fin n → ℤ),
      W.val.map (nz (fZ p) δ⁻¹) * γ.val.map (fZ p) = M.val.map (dD p) * diagonal (fun l => (tU p ^ a l).val) ∧
      HasWeightEigenbasis₂ ρ δ a := by
  obtain ⟨U, hU, h1⟩ := open_fin (ι := Fin n × Fin n) (P := fun z u => ∀ δ,
    nz (fZ p) (δ * u) (W.val z.1 z.2) = nz (fZ p) δ (W.val z.1 z.2)) fun z => (nz_spec (fZ p)).2.1 _
  let V := H ⊓ U.comap (MulAut.conj δ).toMonoidHom
  have hV : IsOpen (V : Set (Γ p)) :=
    hρ.1.inter (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  obtain ⟨W0, hW0⟩ : ∃ W0 : GL (Fin n) (BdR p), W0.val = W.val.map (nz (fZ p) δ⁻¹) :=
    ⟨GeneralLinearGroup.map _ W, rfl⟩
  let r : Qp p →+* BdRPlus p := (fD p).comp (δ⁻¹ : Γ p).toRingEquiv.toRingHom
  have h2 : ∀ g ∈ V, ((ρ g).val.map r).map (dD p) * W0.val.map (σD g) = W0.val := fun g hg => by
    have := congrArg (·.map (nz (fZ p) δ⁻¹)) (hW g hg.1)
    simp only [act, Matrix.map_mul, Matrix.map_map, Function.comp_def, nz_alg, nz_tmap_eq_nz_inv_mul _ (fZ_σ g)] at this
    rw [hW0]
    refine Eq.trans ?_ this
    congr 1
    ext i j
    refine congrArg (σD g) ?_
    rw [show g⁻¹ * δ⁻¹ = δ⁻¹ * (δ * g * δ⁻¹)⁻¹ by group]
    exact (h1 _ (inv_mem hg.2) (i, j) _).symm
  rw [← hW0]
  have cl : ∀ X : Matrix (Fin n) (Fin n) (BdR p), ∃ (d : ℕ) (P : Matrix (Fin n) (Fin n) (BdRPlus p)),
      P.map (dD p) = (tU p).val ^ d • X := fun X => by
    choose k y hy using fun z : Fin n × Fin n => D_rep (X z.1 z.2)
    refine ⟨∑ z, k z, of fun i j => tD p ^ (∑ z, k z - k (i, j)) * y (i, j), ?_⟩
    ext i j
    simp only [map_apply, map_mul, map_pow, hy, ← tUnit_bdR_val, of_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add]
    rw [Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))]
  obtain ⟨d, P, hP⟩ := cl W0.val
  obtain ⟨e, Q, hQ⟩ := cl W0⁻¹.val
  obtain ⟨u, hu⟩ := tBdRPlus_associated_xi (p := p)
  have inj := Matrix.map_injective (m := Fin n) (n := Fin n) (dD_injective (p := p))
  have tσ : ∀ g (i : ℤ), σD g (tU p ^ i).val = dD p (fD p (epsL g ^ i).val) * (tU p ^ i).val := fun g i => by
    have : Units.map (σD g).toMonoidHom (tU p) = Units.map (fZ p).toMonoidHom (epsL g) * tU p :=
      Units.ext ((sD_d g _).trans (by rw [galois_tBdRPlus, map_mul]; rfl))
    have := congrArg (fun x => (x ^ i).val) this
    simp only [mul_zpow, ← map_zpow] at this
    exact this
  obtain ⟨G, M, lam, ⟨G, rfl⟩, h3, h4, ⟨M, rfl⟩⟩ := core_aux _ tBdRPlus_associated_xi galois_tBdRPlus n (d + e) V P
    (u.val ^ (d + e) • Q) hV (inj (by
      simp only [Matrix.mul_smul, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, hP, hQ,
        Matrix.smul_mul, smul_smul, Units.mul_inv, ← hu, tUnit_bdR_val, map_mul, map_pow]
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; congr 1; ring)) fun g hg =>
    ⟨Units.map (algebraMap _ (Matrix _ _ _)).toMonoidHom (Units.map (fD p).toMonoidHom (epsL g ^ (d : ℤ)))⁻¹ *
      GeneralLinearGroup.map r (ρ g), by
      rw [Units.val_mul, mul_assoc, map_inv, Units.inv_mul_eq_iff_eq_mul]
      refine Eq.trans (inj ?_) (Algebra.smul_def _ _)
      have : (P.map (σDp g)).map (dD p) = (P.map (dD p)).map (σD g) := by ext; exact (sD_d _ _).symm
      have t1 := tσ g d
      simp only [zpow_natCast, Units.val_pow_eq_pow_val] at t1
      simp only [Matrix.map_mul, this, hP, Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul, t1, smul_smul]
      exact congr(_ • $(h2 g hg))⟩
  have h5 : W0.val * G⁻¹.val.map (fZ p) =
      M⁻¹.val.map (dD p) * diagonal (fun l => (tU p ^ ((lam l : ℤ) - d)).val) := by
    have a := congrArg (·.map (dD p)) (show P * G⁻¹.val.map (fD p) = M⁻¹.val * diagonal (fun l => tD p ^ lam l) by
      rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, h4, mul_assoc, map_inv_mul, mul_one])
    simp only [Matrix.map_mul, hP, Matrix.smul_mul, diagonal_map (map_zero _), map_pow, ← tUnit_bdR_val] at a
    refine ((tU p).isUnit.pow d).smul_left_cancel.1 (a.trans ?_)
    rw [← Matrix.mul_smul, ← diagonal_smul]
    congr 2; funext l
    simp only [Pi.smul_apply, smul_eq_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← _root_.zpow_add, add_sub_cancel]
  refine ⟨G⁻¹, M⁻¹, _, h5, V, GeneralLinearGroup.map (thD p) M⁻¹, hV, fun g hg => ?_⟩
  have h6 : (G⁻¹.val.map (fZ p)).map (σD g) = G⁻¹.val.map (fZ p) := by
    have h1 := map_inv_mul (g : Qp p →+* Qp p) G
    simp only [RingHom.coe_coe, h3 g hg] at h1
    conv_rhs => rw [Units.inv_eq_of_mul_eq_one_right h1]
    ext; exact fZ_σ _ _
  have h7 := congrArg (fun X => ((ρ g).val.map r).map (dD p) * X.map (σD g)) h5
  simp only [Matrix.map_mul, h6, ← mul_assoc, h2 g hg, diagonal_map (map_zero _), tσ] at h7
  rw [h5] at h7
  have h8 : (ρ g).val.map r * M⁻¹.val.map (σDp g) *
      diagonal (fun l => fD p (epsL g ^ ((lam l : ℤ) - d)).val) = M⁻¹.val := inj (by
    ext i j
    have := congrFun (congrFun h7 i) j
    rw [mul_diagonal, mul_diagonal, ← mul_assoc, Units.mul_left_inj] at this
    have e : (M⁻¹.val.map (σDp g)).map (dD p) = (M⁻¹.val.map (dD p)).map (σD g) := by
      ext; exact (sD_d _ _).symm
    simp only [Matrix.map_mul, diagonal_map (map_zero _), mul_diagonal, e]
    exact this.symm)
  have := congrArg (·.map (thD p)) h8
  simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, diagonal_map (map_zero _), thetaBdR_algClosureToBdRPlus,
    thetaBdR_galois, coe_epsL_zpow_eq_eC_zpow, r, RingHom.comp_apply] at this
  exact this
end
end PadicHodge.W
end
section

open scoped TensorProduct Classical Matrix Kronecker
open Matrix PadicHodge.G

namespace PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' : ℕ} {H H' : Subgroup (Γ p)} {ρ τ : LRep p n}

section
variable {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B']
  {σ : Γ p → B →ₐ[ℤ_[p]] B} {σ' : Γ p → B' →ₐ[ℤ_[p]] B'}
theorem ad (h : Adm σ H ρ) : IsAdmissibleOver (fun g => algClosureTensorMap (σ g)) H ρ := h
theorem IsAdmissibleOver.adm (h : IsAdmissibleOver (fun g => algClosureTensorMap (σ g)) H ρ) : Adm σ H ρ := h
theorem adm_map (f : B →ₐ[ℤ_[p]] B') (hf : ∀ g x, f (σ g x) = σ' g (f x)) (h : Adm σ H ρ) : Adm σ' H ρ :=
  ((ad h).map (coeffTensorMap _ f) fun g => cmap_tmap_eq_tmap_cmap (hf g)).adm
theorem unit_map (f : B →ₐ[ℤ_[p]] B') (hf : ∀ g x, f (σ g x) = σ' g (f x))
    (h : ∃ u : (Qp p ⊗[ℤ_[p]] B)ˣ, ∀ g, algClosureTensorMap (σ g) u.val = algebraMap (Qp p) _ (epsL g) * u) :
    ∃ u : (Qp p ⊗[ℤ_[p]] B')ˣ, ∀ g, algClosureTensorMap (σ' g) u.val = algebraMap (Qp p) _ (epsL g) * u := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (coeffTensorMap (Qp p) f).toMonoidHom u, fun g => ?_⟩
  change algClosureTensorMap _ (coeffTensorMap (Qp p) f u) = _ * coeffTensorMap (Qp p) f u
  rw [← cmap_tmap_eq_tmap_cmap (hf g), hu, map_mul, AlgHom.commutes]
end
theorem exists_equivariant_bcris_to_bdR : ∃ f : Bcris p →ₐ[ℤ_[p]] BdR p, ∀ g x, f (σB g x) = σD g (f x) := by
  obtain ⟨κ, -, h⟩ := ex_κ (p := p)
  exact ⟨κ.comp (βT _), fun g x => by rw [AlgHom.comp_apply, βT_σ, h]; rfl⟩
theorem deRham_of_crystalline (h : Crys H ρ) : DeR H ρ :=
  let ⟨f, hf⟩ := exists_equivariant_bcris_to_bdR (p := p); ⟨h.1, adm_map f hf h.2⟩
theorem isHodgeTateLocal_of_deRham (h : DeR H ρ) : IsHodgeTateLocal H ρ := isHodgeTateLocal_iff_exists_hodgeTateBasis.2 ⟨h.1, fun δ =>
  let ⟨W, hW⟩ := h.2
  let ⟨_, _, a, _, h⟩ := deRham_exists_diagonal_tU_pow_form h.1 W hW δ; ⟨a, h⟩⟩
theorem deg_conj {g : Γ p} (s : Γ p) {a b} (h : Deg g a b) : Deg (s⁻¹ * g * s) a b := fun x hx => by
  have := h (s x) (by rwa [norm_gal])
  rw [← norm_gal s⁻¹] at this
  simpa using this
theorem baseChange_NS_tmap_comm (g : Γ p) (x) : BstMonodromy.baseChange (Qp p) (algClosureTensorMap (σS g) x) = algClosureTensorMap (σS g) (BstMonodromy.baseChange (Qp p) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [algClosureTensorMap, bstMonodromy_galois]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem wd_abs {T : Type} [CommRing T] [Algebra (Qp p) T] {σ : Γ p → T →ₐ[Qp p] T} (φ : T →ₐ[Qp p] T)
    (D : T →ₗ[Qp p] T) (hσ : ∀ g h x, σ (g * h) x = σ g (σ h x)) (hφ : ∀ g x, σ g (φ x) = φ (σ g x))
    (hD : ∀ g x, D (σ g x) = σ g (D x)) {X : GL (Fin n) (Qp p)} {s : Γ p} (W : GL (Fin n) T) :
    ∃ W' : GL (Fin n) T, (∀ N : Matrix (Fin n) (Fin n) (Qp p), W.val.map D = W.val * N.map (algebraMap _ _) →
      W'.val.map D = W'.val * N.map (algebraMap _ _)) ∧ ∀ g, τ g = X * ρ (s⁻¹ * g * s) * X⁻¹ →
      (acT σ ρ (s⁻¹ * g * s) W.val = W.val → acT σ τ g W'.val = W'.val) ∧
      ∀ a b (r : Matrix (Fin n) (Fin n) (Qp p)), (acT σ ρ (s⁻¹ * g * s) W.val).map φ^[b] =
        W.val.map φ^[a] * r.map (algebraMap _ _) → (acT σ τ g W'.val).map φ^[b] =
        W'.val.map φ^[a] * r.map (algebraMap _ _) := by
  obtain ⟨W', e⟩ : ∃ W' : GL (Fin n) T, W'.val = X.val.map (algebraMap _ _) * W.val.map (σ s) :=
    ⟨GeneralLinearGroup.map (algebraMap _ _) X * GeneralLinearGroup.map (σ s).toRingHom W, rfl⟩
  have it : ∀ (k : ℕ) (Y : Matrix (Fin n) (Fin n) T), (X.val.map (algebraMap _ _) * Y.map (σ s)).map φ^[k] =
      X.val.map (algebraMap _ _) * (Y.map φ^[k]).map (σ s) := fun k Y => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ', ← Matrix.map_map, ih, Matrix.map_mul, ← Matrix.map_map]
      simp only [Matrix.map_map, Function.comp_def, AlgHom.commutes, hφ]
  refine ⟨W', fun N a2 => ?_, fun g hg => ⟨fun h => by rw [e, semilinearAction_conj hσ hg, h], fun a b r h => ?_⟩⟩
  · have := congrArg (·.map (σ s)) a2
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, ← hD] at this
    rw [e, mul_assoc, ← this]
    ext i j
    simp only [map_apply, mul_apply, map_sum, ← Algebra.smul_def, map_smul]
  · rw [e, semilinearAction_conj hσ hg, it, it, h, Matrix.map_mul, mul_assoc]
    simp only [Matrix.map_map, Function.comp_def, AlgHom.commutes]
theorem wd_res {X : GL (Fin n) (Qp p)} {s : Γ p} (ho : IsOpen (H' : Set (Γ p)))
    (h1 : ∀ g ∈ H', s⁻¹ * g * s ∈ H) (e : ∀ g ∈ H', τ g = X * ρ (s⁻¹ * g * s) * X⁻¹) {r N}
    (h : IsWeilDeligneRepOf H ρ r N) : IsWeilDeligneRepOf H' τ (fun g => r (s⁻¹ * g * s)) N := by
  obtain ⟨hρ, U, W, hU, -, a1, a2, a3⟩ := h
  obtain ⟨W', b1, b2⟩ := wd_abs (ρ := ρ) (τ := τ) (σ := fun g => algClosureTensorMap (σS g)) (algClosureTensorMap φS) (BstMonodromy.baseChange (Qp p))
    (algClosureTensorMap_mul galois_bst_mul) (fun g => tmap_tmap_eq_of_comm_sq (galois_frobenius_comm_bst g)) baseChange_NS_tmap_comm (X := X) (s := s) W
  exact ⟨rep_res ho h1 e hρ, H' ⊓ U.comap (MulAut.conj s⁻¹).toMonoidHom, W',
    ho.inter (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)), inf_le_left,
    fun g hg => (b2 g (e g hg.1)).1 (a1 _ (by simpa using hg.2)), b1 N a2,
    fun g hg a b hd => (b2 g (e g hg)).2 a b _ (a3 _ (h1 g hg) a b (deg_conj s hd))⟩
theorem cris_T : Adm σB H ρ ↔ Adm (σT (OE (⊥ : PadicCoeffField p))) H ρ :=
  ⟨adm_map (βT _) βT_σ, fun h => let ⟨F, hF, _⟩ := ex_back (p := p); ((ad h).map F hF).adm⟩
theorem inv_int_T (ho : IsOpen (H : Set (Γ p))) (x : Qp p ⊗[ℤ_[p]] BmaxInvertT p (OE (⊥ : PadicCoeffField p)))
    (h : ∀ g ∈ H, algClosureTensorMap (σT _ g) x = x) : IsIntegral (Qp p) x := by
  obtain ⟨κ, h1, h2⟩ := ex_κ (p := p)
  exact (isIntegral_algHom_iff (coeffTensorMap _ κ) (coeffTensorMap_injective h1)).1
    (inv_int ho _ fun g hg => by rw [← cmap_tmap_eq_tmap_cmap (h2 g), h g hg])

def Unr (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n), IsRepL H ρ → (∀ g ∈ H, Deg g 0 0 → ρ g = 1) →
    Crys H ρ ∧ ∀ γ, HasHT H ρ γ (Multiset.replicate n 0)

theorem local_admissibility_laws_of_unramified (hu : Unr p) : T.HodgeTateDeRhamProperties p where
  cris_dR _ _ _ := deRham_of_crystalline
  hodgeTateOfDeRham _ _ _ := isHodgeTateLocal_of_deRham
  res n H H' ρ ρ' X s ho h1 e := ⟨fun h => ⟨rep_res ho h1 e h.1, ((ad h.2).res (algClosureTensorMap_mul galois_bcris_mul) h1 e).adm⟩,
    fun h => ⟨rep_res ho h1 e h.1, ((ad h.2).res (algClosureTensorMap_mul galois_bst_mul) h1 e).adm⟩,
    fun h => ⟨rep_res ho h1 e h.1, ((ad h.2).res (algClosureTensorMap_mul sD_mul) h1 e).adm⟩, fun h => by
      have r := rep_res ho h1 e h.1
      refine ⟨isHodgeTateLocal_iff_exists_hodgeTateBasis.2 ⟨r, fun δ => ((isHodgeTateLocal_iff_exists_hodgeTateBasis.1 h).2 (δ * s)).imp fun _ k => k.res ho e⟩, fun γ M => ?_⟩
      obtain ⟨a, ha⟩ := (isHodgeTateLocal_iff_exists_hodgeTateBasis.1 h).2 (γ * s)
      exact ⟨fun k => hasHodgeTateWeights_unique (ha.has h.1) k ▸ (ha.res ho e).has r,
        fun k => hasHodgeTateWeights_unique ((ha.res ho e).has r) k ▸ ha.has h.1⟩, fun _ _ => wd_res ho h1 e⟩
  desc n H H' ρ le hρ := ⟨fun h => by
      have := H'.quotient_finite_of_isOpen h.1.1
      have : H'.FiniteIndex := H'.finiteIndex_of_finite_quotient
      have ho : IsOpen (H'.normalCore : Set (Γ p)) :=
        H'.normalCore.isOpen_of_isClosed_of_finiteIndex (H'.normalCore_isClosed (H'.isClosed_of_isOpen h.1.1))
      have := Fintype.ofFinite (Γ p ⧸ H'.normalCore)
      obtain ⟨e, e1, e2⟩ := idem_D H'.normalCore ho
      obtain ⟨W, hW⟩ := h.2
      exact ⟨hρ, (IsAdmissibleOver.desc (algClosureTensorMap_mul sD_mul) _ e e1 e2 hρ ⟨W, fun g hg => hW g (H'.normalCore_le hg.2)⟩).adm⟩,
    fun h => isHodgeTateLocal_iff_exists_hodgeTateBasis.2 ⟨hρ, (isHodgeTateLocal_iff_exists_hodgeTateBasis.1 h).2⟩⟩
  dep n H ρ γ g hg := by
    funext i; ext x
    exact and_congr_right fun _ => forall₂_congr fun a ha => by rw [AlgEquiv.mul_apply, ha g hg]
  tens n n' H ρ ρ' τ e := ⟨fun h h' => ⟨rep_tens e h.1 h'.1, ((ad h.2).tens e (ad h'.2)).adm⟩,
    fun h h' => ⟨rep_tens e h.1 h'.1, ((ad h.2).tens e (ad h'.2)).adm⟩, fun h h' => by
      have r := rep_tens e h.1 h'.1
      refine ⟨isHodgeTateLocal_iff_exists_hodgeTateBasis.2 ⟨r, fun δ => ?_⟩, fun γ M M' k k' => ?_⟩
      · obtain ⟨a, ha⟩ := (isHodgeTateLocal_iff_exists_hodgeTateBasis.1 h).2 δ
        obtain ⟨a', ha'⟩ := (isHodgeTateLocal_iff_exists_hodgeTateBasis.1 h').2 δ
        exact ⟨_, ha.tens r.1 e ha'⟩
      · obtain ⟨a, rfl, ha⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal h k
        obtain ⟨a', rfl, ha'⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal h' k'
        exact multiset_map_finProdFinEquiv_add_eq_bind a a' ▸ (ha.tens r.1 e ha').has r⟩
  dual n H ρ τ e := ⟨fun h => ⟨rep_dual e h.1, ((ad h.2).dual e).adm⟩,
    fun h => ⟨rep_dual e h.1, ((ad h.2).dual e).adm⟩, fun h => by
      have r := rep_dual e h.1
      refine ⟨isHodgeTateLocal_iff_exists_hodgeTateBasis.2 ⟨r, fun δ => ?_⟩, fun γ M k => ?_⟩
      · obtain ⟨a, ha⟩ := (isHodgeTateLocal_iff_exists_hodgeTateBasis.1 h).2 δ
        exact ⟨_, ha.dual r.1 e⟩
      · obtain ⟨a, rfl, ha⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal h k
        rw [Multiset.map_map]
        exact (ha.dual r.1 e).has r⟩
  twist n H ρ τ c e := by
    obtain ⟨-, -, hB⟩ := ex_back (p := p)
    obtain ⟨f, hf⟩ := exists_equivariant_bcris_to_bdR (p := p)
    obtain ⟨u2, h2⟩ := unit_map (σ' := σS) (IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p))
      (fun g x => (galois_bst_C g x).symm) hB
    obtain ⟨u3, h3⟩ := unit_map f hf hB
    obtain ⟨u1, h1⟩ := hB
    refine ⟨fun h => ⟨rep_twist e h.1, ((ad h.2).twist e u1 h1).adm⟩,
      fun h => ⟨rep_twist e h.1, ((ad h.2).twist e u2 h2).adm⟩,
      fun h => ⟨rep_twist e h.1, ((ad h.2).twist e u3 h3).adm⟩, fun γ i => ?_⟩
    ext x
    refine and_congr_left fun _ => forall₂_congr fun g hg => ?_
    rw [e g hg, Matrix.map_smul' _ _ _ (map_mul _), algebraMap_smul, smul_mulVec, smul_smul,
      ← Units.val_mul, ← _root_.zpow_add]
  triv n H ho := ⟨⟨rep_one ho, IsAdmissibleOver.one.adm⟩, fun γ => by simpa using (HasWeightEigenbasis₂.one γ).has (rep_one ho)⟩
  diag n H χ ho := ⟨⟨fun h l => ⟨(rep_diag ho).1 h.1 l,
      cris_T.2 ((ad (cris_T.1 h.2)).diag' (inv_int_T ho) l).adm⟩,
      fun h => ⟨(rep_diag ho).2 fun l => (h l).1, (IsAdmissibleOver.diag fun l => ad (h l).2).adm⟩⟩,
    ⟨fun h l => ⟨(rep_diag ho).1 h.1 l, ((ad h.2).diag' (inv_int ho) l).adm⟩,
      fun h => ⟨(rep_diag ho).2 fun l => (h l).1, (IsAdmissibleOver.diag fun l => ad (h l).2).adm⟩⟩,
    fun γ a h => (HasWeightEigenbasis₂.diag fun l => by
      obtain ⟨b, hb, k⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal (h l).1 (h l).2
      rwa [show b = fun _ => a l from funext fun i => by
        rw [Subsingleton.elim i 0]; simpa using hb] at k).has ((rep_diag ho).2 fun l => (h l).1.1)⟩
  unr := hu
end
end PadicHodge.W
end
section

open scoped Classical TensorProduct
open Polynomial

namespace PadicHodge.Z
open G W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B']
structure PadicAlgebraStructure (p : ℕ) [Fact p.Prime] (B : Type) [CommRing B] [Algebra ℤ_[p] B] where
  q : ℚ_[p] →+* B
  h : ∀ a : ℤ_[p], q a = algebraMap _ _ a
def co (q : PadicAlgebraStructure p B) (l : Qp p →ₗ[ℚ_[p]] ℚ_[p]) : Qp p ⊗[ℤ_[p]] B →+ B :=
  TensorProduct.liftAddHom (AddMonoidHom.mul.comp (q.q.toAddMonoidHom.comp l.toAddMonoidHom)) fun r m n => by
    change q.q (l (r • m)) * n = q.q (l m) * (r • n)
    rw [← algebraMap_smul ℚ_[p] r m, map_smul, smul_eq_mul, map_mul, Algebra.smul_def, ← q.h]
    exact (congrArg (· * n) (mul_comm _ _)).trans (mul_assoc _ _ _)
theorem co_tmul (q : PadicAlgebraStructure p B) (l a b) : co q l (a ⊗ₜ b) = q.q (l a) * b := rfl
theorem co_cmap_eq_map_co (q : PadicAlgebraStructure p B) (q' : PadicAlgebraStructure p B') (f : B →ₐ[ℤ_[p]] B') (l x) :
    co q' l (coeffTensorMap _ f x) = f (co q l x) := by
  have : f.toRingHom.comp q.q = q'.q := padic_ringHom_ext_padicInt fun a => by simp [q.h, q'.h]
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [coeffTensorMap, co_tmul, ← this]
  | add a b h h' => simp only [map_add, h, h']
theorem co_tmap_eq_map_co (q : PadicAlgebraStructure p B) (f : B →ₐ[ℤ_[p]] B) (l x) : co q l (algClosureTensorMap f x) = f (co q l x) := co_cmap_eq_map_co q q f l x
theorem co_mul (q : PadicAlgebraStructure p B) (l x) (c : B) : co q l (x * (1 ⊗ₜ c)) = co q l x * c := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [co_tmul, mul_assoc]
  | add a b h h' => simp only [map_add, add_mul, h, h']
theorem q_tmul (q : PadicAlgebraStructure p B) (r : ℚ_[p]) (a : Qp p) (b : B) : (r • a) ⊗ₜ[ℤ_[p]] b = a ⊗ₜ (q.q r * b) := by
  let _ := q.q.toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] B := .of_algebraMap_eq fun a => (q.h a).symm
  have := IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors ℤ_[p]) ℚ_[p] (Qp p) B
  exact TensorProduct.smul_tmul r a b
theorem co_rep (q : PadicAlgebraStructure p B) (x : Qp p ⊗[ℤ_[p]] B) : ∃ (ι : Type) (s : Finset ι) (b : ι → Qp p)
    (l : ι → Qp p →ₗ[ℚ_[p]] ℚ_[p]), x = ∑ i ∈ s, b i ⊗ₜ co q (l i) x := by
  let b := Module.Basis.ofVectorSpace ℚ_[p] (Qp p)
  suffices ∃ s, ∀ s' ⊇ s, x = ∑ i ∈ s', b i ⊗ₜ co q (b.coord i) x from
    let ⟨s, h⟩ := this; ⟨_, s, b, b.coord, h s subset_rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul a c =>
    refine ⟨(b.repr a).support, fun s hs => ?_⟩
    simp only [co_tmul, ← q_tmul, ← TensorProduct.sum_tmul]
    congr 1
    conv_lhs => rw [← b.linearCombination_repr a, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs _ (by simp)]
    rfl
  | add x y h h' =>
    obtain ⟨s, h⟩ := h
    obtain ⟨s', h'⟩ := h'
    refine ⟨s ∪ s', fun t ht => ?_⟩
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    rw [← h t (Finset.subset_union_left.trans ht), ← h' t (Finset.subset_union_right.trans ht)]
theorem co_ext (q : PadicAlgebraStructure p B) {x y : Qp p ⊗[ℤ_[p]] B} (h : ∀ l, co q l x = co q l y) : x = y := by
  obtain ⟨ι, s, b, l, e⟩ := co_rep q (x - y)
  rw [← sub_eq_zero, e]
  simp [h]
end

def q1 : PadicAlgebraStructure p (B1 p) := ⟨(bT p _).comp padicToBmaxPlus, fun a => congrArg (bT p _) (qB_coe_eq_zB a)⟩
def q2 : PadicAlgebraStructure p (BdR p) := ⟨(dD p).comp (qD p), fun a => congrArg (dD p) (qD_eq_aD_algebraMap a)⟩
def κT : B1 p →ₐ[ℤ_[p]] BdR p where
  toRingHom := IsLocalization.Away.lift (tB p _) (g := (dD p).comp ιp)
    ((associated_tBdRPlus_xi.map (dD p)).isUnit_iff.2 isUnit_dD_xB)
  commutes' a := (IsLocalization.Away.lift_eq _ _ _).trans (congrArg (dD p) (ιp_i _))
theorem κT_b (y) : κT (bT p _ y) = dD p (ιp y) := by
  simp only [κT, AlgHom.coe_mk]
  exact IsLocalization.Away.lift_eq _ _ _
theorem κT_σ (g : Γ p) (x) : κT (σT _ g x) = σD g (κT x) :=
  T_ext (f := κT.toRingHom.comp (σT _ g).toRingHom) (g := (σD g).toRingHom.comp κT.toRingHom)
    (fun y => by simp [σT_b, κT_b, sD_d, ιp_σ]) x
theorem tBdRPlus_eq_tBdRPlus : W.tD p = tD p := jD_padicInt_bijective.1 (by
  rw [tD, jD_iota_eq_io, coe_bmaxToDeRham_eq_iota]; exact (ex_t (p := p) max drs).choose_spec.2.2 _ coef_padicInt₂)
theorem κT_t : κT (bT p _ (tB p _)) = (tU p).val := by rw [κT_b, tUnit_bdR_val, tBdRPlus_eq_tBdRPlus, tD]
theorem fil_iff (y : B1 p) : Fil y ↔ κT y ∈ (dD p).range := by
  obtain ⟨d, b, h⟩ := T_rep y
  have e := congrArg κT h
  rw [map_mul, map_pow, κT_t, κT_b, tUnit_bdR_val, tBdRPlus_eq_tBdRPlus] at e
  refine ⟨fun h1 => ?_, fun ⟨c, hc⟩ => ⟨d, b, h, c, dD_injective (by rw [e, map_mul, map_pow, hc])⟩⟩
  obtain ⟨c, hc⟩ := h1.rep h
  rw [hc, map_mul, map_pow, ← tBdRPlus_eq_tBdRPlus] at e
  exact ⟨c, ((tU p).isUnit.pow d).mul_left_cancel e⟩

variable (p) in
abbrev TT : Type := Qp p ⊗[ℤ_[p]] B1 p
def evT (δ : Γ p) : TT p →+* BdR p := (nz (fZ p) δ).comp (coeffTensorMap _ κT).toRingHom
variable (p) in
def F0 : Subring (TT p) := ⨅ δ, (dD p).range.comap (evT δ)
theorem mem_F0 {x : TT p} : x ∈ F0 p ↔ ∀ δ, evT δ x ∈ (dD p).range := by simp [F0, Subring.mem_iInf]
instance : Nontrivial (BdR p) := dD_injective.nontrivial
instance : Nontrivial (TT p) := (evT 1).domain_nontrivial
theorem F0_iff {x : TT p} : x ∈ F0 p ↔ ∀ l, Fil (co q1 l x) := by
  rw [mem_F0]
  refine ⟨fun h l => ?_, fun h δ => ?_⟩
  · let _ : Algebra ℤ_[p] (BdRPlus p) := ((aD p).comp (algebraMap _ _)).toAlgebra
    let f : Qp p →ₐ[ℤ_[p]] BdRPlus p := ⟨fD p, algClosureToBdRPlus_padicInt⟩
    let d : BdRPlus p →ₐ[ℤ_[p]] BdR p := ⟨dD p, fun _ => rfl⟩
    choose F hF using h
    obtain ⟨U, hU, h1⟩ := (nz_spec (fZ p)).2.1 (coeffTensorMap _ κT x)
    obtain ⟨y, hy⟩ := (nz_spec f).2.2 F U hU fun u hu δ => dD_injective (by rw [hF, hF]; exact h1 u hu δ)
    have e : ∀ δ y, nz (fZ p) δ (coeffTensorMap _ d y) = dD p (nz f δ y) := fun δ y => by
      induction y using TensorProduct.inductionOn with
      | tmul a b => exact (map_mul (dD p) _ _).symm
      | add a b h h' => simp only [map_add, h, h']
    rw [fil_iff, ← co_cmap_eq_map_co q1 q2, ← (nz_spec (fZ p)).1 (coeffTensorMap _ d y) (coeffTensorMap _ κT x) fun δ => by rw [e, hy, hF]; rfl,
      co_cmap_eq_map_co ⟨qD p, qD_eq_aD_algebraMap⟩ q2]
    exact ⟨_, rfl⟩
  · obtain ⟨ι, s, b, l, e⟩ := co_rep q1 x
    rw [e, map_sum]
    exact sum_mem fun i _ => mul_mem (⟨_, rfl⟩ : fZ p (δ (b i)) ∈ (dD p).range) ((fil_iff _).1 (h _))
theorem F0_alg (a : Qp p) : algebraMap _ _ a ∈ F0 p := mem_F0.2 fun δ =>
  ⟨fD p (δ a), ((congrArg (nz (fZ p) δ) (AlgHom.commutes (coeffTensorMap _ κT) a)).trans (nz_alg _ _ _)).symm⟩
theorem F0_fs (x : TT p) (h : x ∈ F0 p) (e : algClosureTensorMap φT x = x) : ∃ a, x = algebraMap (Qp p) _ a := by
  obtain ⟨ι, s, b, l, e1⟩ := co_rep q1 x
  choose a ha using fun l => fs_T (y := co q1 l x) (by rw [← co_tmap_eq_map_co, e]) (F0_iff.1 h l)
  refine ⟨∑ i ∈ s, a (l i) • b i, e1.trans ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ha]; exact ((q_tmul q1 _ _ 1).trans (by rw [mul_one]; rfl)).symm
variable {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p)))
include hU
theorem F0_inv {x : TT p} (h : ∀ g ∈ U, algClosureTensorMap (σT _ g) x = x) : x ∈ F0 p :=
  F0_iff.2 fun l => Fil.of_inv hU fun g hg => ⟨0, by rw [← co_tmap_eq_map_co, h g hg]; simp⟩
theorem inertia_fixes_tensor_of_subgroup_fixes {x : TT p} (h : ∀ g ∈ U, algClosureTensorMap (σT _ g) x = x) {g : Γ p} (hg : Deg g 0 0) : algClosureTensorMap (σT _ g) x = x :=
  co_ext q1 fun l => by rw [co_tmap_eq_map_co]; exact inertia_fixes_of_open_subgroup_fixes hU (fun g hg => by rw [← co_tmap_eq_map_co, h g hg]) hg
omit hU

def cT (g : Γ p) : TT p := 1 ⊗ₜ bT p _ (cK g)
def evX {T T' : Type} [CommRing T] [Algebra (Qp p) T] [CommRing T'] [Algebra (Qp p) T'] (f : T →ₐ[Qp p] T')
    (y : T') : T[X] →ₐ[Qp p] T' := eval₂AlgHom f y fun _ => Commute.all _ _
section
variable {T T' : Type} [CommRing T] [Algebra (Qp p) T] [CommRing T'] [Algebra (Qp p) T'] (f : T →ₐ[Qp p] T')
  (y : T')
@[simp] theorem evalAlgHom_C (a) : evX f y (C a) = f a := eval₂_C _ _
@[simp] theorem evalAlgHom_X : evX f y X = y := eval₂_X _ _
theorem X_ext {f g : T[X] →ₐ[Qp p] T'} (h : ∀ a, f (C a) = g (C a)) (h' : f X = g X) (x) : f x = g x :=
  RingHom.congr_fun (Polynomial.ringHom_ext (f := f.toRingHom) (g := g.toRingHom) h h') x
theorem derivative_evalAlgHom_affine (f : T →ₐ[Qp p] T) (a b : T) (x : T[X]) : derivative (evX (CAlgHom.comp f) (C a * X + C b) x) =
    C a * evX (CAlgHom.comp f) (C a * X + C b) (derivative x) := by
  induction x using Polynomial.induction_on with
  | C a => simp
  | add a b h h' => simp only [map_add, h, h', mul_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, derivative_mul, derivative_mul, h]
    simp; ring
end
def σX (g : Γ p) : (TT p)[X] →ₐ[Qp p] (TT p)[X] := evX (CAlgHom.comp (algClosureTensorMap (σT _ g))) (C 1 * X + C (cT g))
def φX : (TT p)[X] →ₐ[Qp p] (TT p)[X] := evX (CAlgHom.comp (algClosureTensorMap φT)) (C (p : TT p) * X + C 0)
theorem σX_C (g : Γ p) (a) : σX g (C a) = C (algClosureTensorMap (σT _ g) a) := evalAlgHom_C _ _ _
theorem φX_C (a : TT p) : φX (C a) = C (algClosureTensorMap φT a) := evalAlgHom_C _ _ _
theorem σX_X (g : Γ p) : σX g X = X + C (cT g) := by simp [σX]
theorem φX_X : φX (X : (TT p)[X]) = (p : (TT p)[X]) * X := by simp [φX]
theorem σX_der (g : Γ p) (x) : derivative (σX g x) = σX g (derivative x) := by
  rw [σX, derivative_evalAlgHom_affine]; simp
theorem φX_der (x : (TT p)[X]) : derivative (φX x) = p * φX (derivative x) := by
  rw [φX, derivative_evalAlgHom_affine]; simp
theorem σX_mul (g h : Γ p) (x) : σX (g * h) x = σX g (σX h x) :=
  X_ext (g := (σX g).comp (σX h)) (fun a => by simp [σX_C, algClosureTensorMap_mul σT_mul]) (by
    simp [σX_X, σX_C, cT, logKummerCocycle_bmax_mul, algClosureTensorMap, σT_b, TensorProduct.tmul_add, add_assoc]) x
theorem σX_φ (g : Γ p) (x) : σX g (φX x) = φX (σX g x) :=
  X_ext (f := (σX g).comp φX) (g := φX.comp (σX g)) (fun a => by simp [σX_C, φX_C, tmap_tmap_eq_of_comm_sq (σT_φ g)]) (by
    have : algClosureTensorMap φT (cT g) = p * cT g := by
      simp [cT, algClosureTensorMap, φT_b, frobenius_cK_eq_p_mul, ← nsmul_eq_mul, TensorProduct.tmul_smul]
    simp [σX_X, φX_X, φX_C, this, mul_add]) x
def ΨX : Qp p ⊗[ℤ_[p]] Bst p →ₐ[Qp p] (TT p)[X] :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (mapAlgHom (Algebra.TensorProduct.includeRight.comp (βT ℤ_[p]))) fun _ _ => .all _ _
theorem ΨX_tmul (a : Qp p) (b : Bst p) : ΨX (a ⊗ₜ b) = algebraMap _ _ a *
    b.map (Algebra.TensorProduct.includeRight.comp (βT ℤ_[p])).toRingHom := rfl
theorem ΨX_one (b : Bst p) : ΨX (1 ⊗ₜ b) =
    b.map (Algebra.TensorProduct.includeRight.comp (βT ℤ_[p])).toRingHom := by rw [ΨX_tmul, map_one, one_mul]
theorem ΨX_sq (f : Bst p →ₐ[ℤ_[p]] Bst p) (f' : (TT p)[X] →ₐ[Qp p] (TT p)[X])
    (h : ∀ a, ΨX (1 ⊗ₜ f (C a)) = f' (C (1 ⊗ₜ βT _ a))) (h' : ΨX (1 ⊗ₜ f X) = f' X) (x) :
    ΨX (algClosureTensorMap f x) = f' (ΨX x) := by
  induction x using TensorProduct.inductionOn with
  | add a b h h' => simp only [map_add, h, h']
  | tmul a b =>
    have := RingHom.congr_fun (Polynomial.ringHom_ext
      (f := ΨX.toRingHom.comp (Algebra.TensorProduct.includeRight.comp f).toRingHom)
      (g := f'.toRingHom.comp (ΨX.toRingHom.comp (Algebra.TensorProduct.includeRight
        (R := ℤ_[p]) (A := Qp p)).toRingHom)) (fun a => (h a).trans (by simp [ΨX_one]))
        (h'.trans (by simp [ΨX_one]))) b
    have e : ∀ b : Bst p, a ⊗ₜ[ℤ_[p]] b = algebraMap (Qp p) _ a * 1 ⊗ₜ b := fun b => by simp
    change ΨX (a ⊗ₜ f b) = _
    rw [e, e, map_mul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
    exact congrArg _ this
theorem ΨX_σ (g : Γ p) (x) : ΨX (algClosureTensorMap (σS g) x) = σX g (ΨX x) :=
  ΨX_sq _ _ (fun a => by simp [ΨX_one, galois_bst_C, σX_C, algClosureTensorMap, βT_σ]) (by simp [ΨX_one, galois_bst_X, σX_X, cT, cK, βT_c]) x
theorem ΨX_φ (x : Qp p ⊗[ℤ_[p]] Bst p) : ΨX (algClosureTensorMap φS x) = φX (ΨX x) :=
  ΨX_sq _ _ (fun a => by simp [ΨX_one, φS_C, φX_C, algClosureTensorMap, βT_φ]) (by simp [ΨX_one, φS_X, φX_X]) x
theorem ΨX_N (x : Qp p ⊗[ℤ_[p]] Bst p) : ΨX (BstMonodromy.baseChange _ x) = -derivative (ΨX x) := by
  induction x using TensorProduct.inductionOn with
  | add a b h h' => simp only [map_add, h, h', neg_add]
  | tmul a b => simp [BstMonodromy, ΨX_tmul, TensorProduct.tmul_neg, Polynomial.algebraMap_apply]
theorem X_inv (hU : IsOpen (U : Set (Γ p))) {f : (TT p)[X]} (h : ∀ g ∈ U, σX g f = f) : f = C (f.coeff 0) := by
  have e : ∀ g, σX g f = taylor (cT g) (f.map (algClosureTensorMap (σT _ g)).toRingHom) := fun g =>
    RingHom.congr_fun (Polynomial.ringHom_ext (f := (σX g).toRingHom)
      (g := (taylorAlgHom (cT g)).toRingHom.comp (mapRingHom (algClosureTensorMap (σT _ g)).toRingHom))
      (fun a => by simp [σX_C]) (by simp [σX_X])) f
  refine eq_C_of_natDegree_eq_zero (by_contra fun h0 => ?_)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have k : ∀ g ∈ U, ∀ i, d ≤ i → f.coeff i = algClosureTensorMap (σT _ g) (f.coeff i) +
      (i + 1) * algClosureTensorMap (σT _ g) (f.coeff (i + 1)) * cT g := fun g hg i hi => by
    conv_lhs => rw [← h g hg, e, taylor_coeff, eval_eq_sum_range' (n := 2) (by
      have := natDegree_hasseDeriv_le (f.map (algClosureTensorMap (σT ℤ_[p] g)).toRingHom) i
      have := natDegree_map_le (p := f) (f := (algClosureTensorMap (σT ℤ_[p] g)).toRingHom)
      omega)]
    simp [Finset.sum_range_succ, hasseDeriv_coeff, add_comm]
  have h1 : ∀ g ∈ U, algClosureTensorMap (σT _ g) (f.coeff (d + 1)) = f.coeff (d + 1) := fun g hg => by
    simpa [coeff_eq_zero_of_natDegree_lt (p := f) (n := d + 1 + 1) (by omega)] using (k g hg _ d.le_succ).symm
  have h2 : ((d + 1 : ℕ) : TT p) * f.coeff (d + 1) = 0 := co_ext q1 fun l => by
    rw [map_zero]
    refine eq_zero_of_invariant_of_add_mul_cK_eq_via_kummer hU (b' := co q1 l (f.coeff d)) (fun g hg => by rw [← co_tmap_eq_map_co, map_mul, map_natCast, h1 g hg])
      fun g hg => ?_
    rw [← co_tmap_eq_map_co, ← co_mul, ← map_add, congrArg (co q1 l) (k g hg d le_rfl), h1 g hg]
    push_cast; rfl
  rw [(show IsUnit ((d + 1 : ℕ) : TT p) from map_natCast (algebraMap (Qp p) (TT p)) _ ▸ (IsUnit.mk0 ((d + 1 : ℕ) : Qp p)
    (by exact_mod_cast d.succ_ne_zero)).map (algebraMap _ (TT p))).mul_right_eq_zero, ← d.succ_eq_add_one,
    ← hd, coeff_natDegree, leadingCoeff_eq_zero] at h2
  exact h0 (by rw [h2, natDegree_zero])
end
end PadicHodge.Z
end
section

open scoped Classical TensorProduct Matrix
open Polynomial Matrix

namespace PadicHodge.Z
open G W TriangularMinors
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_triangular_basis_frobenius_eigenvector {L T : Type} [Field L] [CommRing T] [Algebra L T] [Nontrivial T] (φ : T →ₐ[L] T) (F : Subring T)
    (hF : ∀ a, algebraMap L T a ∈ F) (t : Tˣ) (q : T) (ht : φ t = q * t)
    (hfs : ∀ x ∈ F, φ x = x → ∃ a, x = algebraMap L T a) (W : GL (Fin (n + 1)) T)
    (Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) T) (c : T) (h1 : Up Φ) (h2 : ∀ i, Φ i i = q ^ i.val * c)
    (h3 : W.val.map φ = W.val * Φ) (h4 : LeadingColumnMinorsBound F t W.val) (u : Tˣ) (u1 : u.val ∈ F) (u2 : u⁻¹.val ∈ F)
    (u3 : φ u = c ^ (n + 1) * u) : ∃ (X : GL (Fin (n + 1)) L) (w : Tˣ), w.val ∈ F ∧ w⁻¹.val ∈ F ∧
      φ w = c * w ∧ ∀ i j, j ≤ i → (X.val.map (algebraMap L T) * W.val) i j =
        if i = j then t.val ^ j.val * w else 0 := by
  have a1 : ∀ i, W.val i 0 ∈ F := fun i => by
    obtain ⟨x, x1, x2⟩ := h4 1 (by omega) fun _ => i
    rw [det_unique] at x2
    exact (show W.val i 0 = x by simpa using x2) ▸ x1
  have a2 : ∀ i, φ (W.val i 0) = c * W.val i 0 := fun i => by
    refine (congrFun (congrFun h3 i) 0).trans ?_
    rw [mul_apply, Finset.sum_eq_single 0 (fun j _ hj => by rw [h1 (Fin.pos_iff_ne_zero.2 hj), mul_zero])
      (by simp), h2]
    simp [mul_comm]
  have a3 : c ^ (n + 1) * φ u⁻¹.val = u⁻¹.val := u.isUnit.mul_left_cancel (by
    rw [← mul_assoc, mul_comm u.val, ← u3, ← map_mul]; simp)
  choose a ha using fun i => hfs (W.val i 0 ^ (n + 1) * u⁻¹.val) (mul_mem (pow_mem (a1 i) _) u2) (by
    rw [map_mul, map_pow, a2, mul_pow, mul_comm (c ^ _), mul_assoc, a3])
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    have := isNilpotent_sum (s := Finset.univ) (f := fun i => W⁻¹.val 0 i * W.val i 0) fun i _ =>
      (Commute.all _ _).isNilpotent_mul_left ⟨n + 1, u⁻¹.isUnit.mul_left_eq_zero.1 (by rw [ha, h, map_zero])⟩
    rw [← mul_apply, Units.inv_mul, one_apply_eq] at this
    exact not_isNilpotent_one this
  have e : W.val i 0 * (W.val i 0 ^ n * u⁻¹.val * algebraMap L T (a i)⁻¹) = 1 := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', ha, ← map_mul, mul_inv_cancel₀ hi, map_one]
  let w := Units.mkOfMulEqOne _ _ e
  have w1 : w⁻¹.val ∈ F := mul_mem (mul_mem (pow_mem (a1 i) _) u2) (hF _)
  have w2 : φ w = c * w := a2 i
  obtain ⟨c', rfl⟩ : IsUnit c := isUnit_of_mul_isUnit_left (w2 ▸ w.isUnit.map φ)
  have w3 : φ w⁻¹.val = c'⁻¹.val * w⁻¹.val := (c' * w).isUnit.mul_left_cancel (by
    rw [← Units.val_mul c'⁻¹, ← mul_inv, Units.mul_inv, Units.val_mul, ← w2, ← map_mul]; simp)
  obtain ⟨W', hW⟩ := gl_of (P := w⁻¹.val • W.val) (Q := W⁻¹.val) w⁻¹.isUnit (by simp)
  obtain ⟨X, hX⟩ := flag φ F hF t q ht hfs W' (c'⁻¹.val • Φ) (fun i j h => by simp [h1 h])
    (fun i => by simp [h2, mul_left_comm]) (by
      rw [hW, Matrix.map_smul' _ _ _ (map_mul φ), h3, w3]; simp [smul_smul, mul_comm])
    (by
      rw [hW, smul_eq_diagonal_mul]
      exact h4.left fun i j => ite_mem.2 ⟨fun _ => w1, fun _ => zero_mem _⟩) (n + 1) le_rfl
  refine ⟨X, w, a1 i, w1, w2, fun i j h => w⁻¹.isUnit.mul_left_cancel ?_⟩
  have := hX i j j.2 h
  rw [hW, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at this
  rw [this]
  split_ifs <;> simp [mul_left_comm]

theorem φm_co (m : ℕ) (l) (x : TT p) : co q1 l ((algClosureTensorMap φT)^[m] x) = φT^[m] (co q1 l x) :=
  Function.Semiconj.iterate_right (f := co q1 l) (co_tmap_eq_map_co q1 φT l) m x
theorem unr_w (w : (TT p)ˣ) (h1 : ∀ m, (algClosureTensorMap φT)^[m] w.val ∈ F0 p) (h2 : ∀ m, (algClosureTensorMap φT)^[m] w⁻¹.val ∈ F0 p)
    {g : Γ p} (hg : Deg g 0 0) {a : Qp p} (h : algebraMap _ _ a * algClosureTensorMap (σT _ g) w.val = w.val) : a = 1 := by
  let _ : Algebra ℤ_[p] (B0 p) := (zB p _).toAlgebra
  let b : B0 p →ₐ[ℤ_[p]] B1 p := ⟨bT p _, fun _ => rfl⟩
  let s : B0 p →ₐ[ℤ_[p]] B0 p := ⟨(mσ _ g).B, σ_z g⟩
  let π : B0 p →ₐ[ℤ_[p]] B0 p := ⟨πB, fun a => by
    change πB (zB p _ a) = zB p _ a
    rw [← qB_coe_eq_zB]; exact mor_q _ _⟩
  have key : ∀ x : TT p, (∀ m, (algClosureTensorMap φT)^[m] x ∈ F0 p) → ∃ j, ∀ k, ∃ y, (algClosureTensorMap φT)^[k + j] x = coeffTensorMap _ b y :=
    fun x hx => by
    obtain ⟨ι, s, c, l, e⟩ := co_rep q1 x
    choose j y hy using fun l => to_plus (y := co q1 l x) fun m => by rw [← φm_co]; exact F0_iff.1 (hx m) l
    refine ⟨s.sup fun i => j (l i), fun k => ⟨∑ i ∈ s, c i ⊗ₜ
      (mφ p _).B^[k + (s.sup fun i => j (l i)) - j (l i)] (y (l i)), ?_⟩⟩
    rw [e, ← AlgHom.coe_pow, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.le_sup (f := fun i => j (l i)) hi
    rw [AlgHom.coe_pow, ← Function.Semiconj.iterate_right (f := (c i ⊗ₜ[ℤ_[p]] ·)) (ga := φT) fun _ => rfl]
    change _ = c i ⊗ₜ bT p _ _
    rw [← φm_b, ← hy, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  obtain ⟨j, e1⟩ := key _ h1
  obtain ⟨j', e2⟩ := key _ h2
  obtain ⟨y, e1⟩ := e1 j'
  obtain ⟨y', e2⟩ := e2 j
  rw [add_comm] at e2
  rw [← AlgHom.coe_pow] at e1 e2
  have inj := coeffTensorMap_injective (f := b) (bT_injective coef_padicInt₂)
  have e3 : y * y' = 1 := inj (by rw [map_mul, ← e1, ← e2, ← map_mul]; simp)
  have e4 : algebraMap _ _ a * algClosureTensorMap s y = y := inj (by
    rw [map_mul, AlgHom.commutes, cmap_tmap_eq_tmap_cmap (a' := σT _ g) fun x => (σT_b g x).symm, ← e1, AlgHom.coe_pow,
      Function.Semiconj.iterate_right (f := algClosureTensorMap (σT ℤ_[p] g)) (tmap_tmap_eq_of_comm_sq (σT_φ g)), ← AlgHom.coe_pow,
      ← (algClosureTensorMap φT ^ _).commutes a, ← map_mul, h])
  have e5 := congrArg (fun z => coeffTensorMap _ b (algClosureTensorMap π (z * y'))) e4
  have e6 : algClosureTensorMap π (algClosureTensorMap s y) = algClosureTensorMap π y :=
    (tmap_tmap_eq_of_comm_sq (c := π) (d := AlgHom.id _ _) (fun x => (πB_σ g x).trans (inertia_fixes_bmax_projection hg x)) y).trans (by simp [algClosureTensorMap])
  simp only [map_mul, AlgHom.commutes, e6, mul_assoc] at e5
  simp only [← map_mul, e3, map_one, mul_one] at e5
  exact (algebraMap (Qp p) (TT p)).injective (by rw [e5, map_one])
theorem φm_F0 {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {w c : TT p} (h1 : w ∈ F0 p)
    (h2 : algClosureTensorMap φT w = c * w) (h3 : ∀ g ∈ U, algClosureTensorMap (σT _ g) c = c) (m : ℕ) : (algClosureTensorMap φT)^[m] w ∈ F0 p := by
  suffices ∃ d, (∀ g ∈ U, algClosureTensorMap (σT _ g) d = d) ∧ (algClosureTensorMap φT)^[m] w = d * w from
    let ⟨d, a, b⟩ := this; b ▸ mul_mem (F0_inv hU a) h1
  induction m with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨d, a, b⟩ := ih
    exact ⟨algClosureTensorMap φT d * c, fun g hg => by rw [map_mul, h3 g hg, tmap_tmap_eq_of_comm_sq (σT_φ g), a g hg],
      by rw [Function.iterate_succ_apply', b, map_mul, h2, mul_assoc]⟩

variable {H U : Subgroup (Γ p)} {ρ : LRep p n}
theorem der_mul {T : Type} [CommRing T] (V : Matrix (Fin n) (Fin n) T[X]) (c : Matrix (Fin n) (Fin n) T) :
    (V * c.map C).map (fun f => -derivative f) = V.map (fun f => -derivative f) * c.map C := by
  ext1 i j; simp [mul_apply]
theorem mul_der {T : Type} [CommRing T] (V : Matrix (Fin n) (Fin n) T[X]) (c : Matrix (Fin n) (Fin n) T) :
    (c.map C * V).map (fun f => -derivative f) = c.map C * V.map (fun f => -derivative f) := by
  ext1 i j; simp [mul_apply]
theorem map_algebraMap_polynomial_eq_map_C (M : Matrix (Fin n) (Fin n) (Qp p)) :
    M.map (algebraMap _ (TT p)[X]) = (M.map (algebraMap _ (TT p))).map C := rfl
theorem ac_mul (g : Γ p) (V : Matrix (Fin n) (Fin n) (TT p)[X]) (c : Matrix (Fin n) (Fin n) (TT p)) :
    acT σX ρ g (V * c.map C) = acT σX ρ g V * (c.map (algClosureTensorMap (σT _ g))).map C := by
  simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, σX_C, mul_assoc]
theorem ac_alg (g : Γ p) (V : Matrix (Fin n) (Fin n) (TT p)[X]) (c : Matrix (Fin n) (Fin n) (Qp p)) :
    acT σX ρ g (V * c.map (algebraMap _ _)) = acT σX ρ g V * c.map (algebraMap _ _) := by
  simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, mul_assoc]
theorem ac_der (g : Γ p) (V : Matrix (Fin n) (Fin n) (TT p)[X]) :
    (acT σX ρ g V).map (fun f => -derivative f) = acT σX ρ g (V.map fun f => -derivative f) := by
  rw [acT, acT, map_algebraMap_polynomial_eq_map_C, mul_der]
  simp only [Matrix.map_map, Function.comp_def, σX_der, map_neg]
theorem quot (hU : IsOpen (U : Set (Γ p))) (V : GL (Fin n) (TT p)[X]) (V' : Matrix (Fin n) (Fin n) (TT p)[X])
    (h : ∀ g ∈ U, acT σX ρ g V.val = V.val) (h' : ∀ g ∈ U, acT σX ρ g V' = V') :
    ∃ c : Matrix (Fin n) (Fin n) (TT p), V' = V.val * c.map C ∧ ∀ g ∈ U, c.map (algClosureTensorMap (σT _ g)) = c := by
  have e : ∀ g ∈ U, (V⁻¹.val * V').map (σX g) = V⁻¹.val * V' := fun g hg => by
    conv_rhs => rw [← h' g hg, ← V.mul_inv_cancel_left V', acT, Matrix.map_mul (f := σX g), ← mul_assoc _ _ (map _ _),
      show _ * V.val.map _ = _ from h g hg, V.inv_mul_cancel_left]
  have e2 : V⁻¹.val * V' = ((V⁻¹.val * V').map (coeff · 0)).map C := Matrix.ext fun i j =>
    X_inv hU fun g hg => congrFun (congrFun (e g hg) i) j
  refine ⟨_, by rw [← e2, V.mul_inv_cancel_left], fun g hg => map_injective C_injective ?_⟩
  change _ = Matrix.map _ C
  rw [← e2]
  conv_rhs => rw [← e g hg, e2]
  simp only [Matrix.map_map, Function.comp_def, σX_C]
theorem ac_Ψ (g : Γ p) (W : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) :
    acT σX ρ g (W.map ΨX) = (act σS ρ g W).map ΨX := by
  simp only [acT, act, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, ΨX_σ]
theorem wd_data {r N} (h : IsWeilDeligneRepOf H ρ r N) : ∃ (H' : Subgroup (Γ p)) (V : GL (Fin n) (TT p)[X]),
    IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ (∀ g ∈ H', acT σX ρ g V.val = V.val) ∧
    V.val.map (fun f => -derivative f) = V.val * N.map (algebraMap _ _) ∧
    ∀ g ∈ H, Deg g 0 0 → acT σX ρ g V.val = V.val * (r g).map (algebraMap _ _) := by
  obtain ⟨-, H', W, h1, h2, h3, h4, h5⟩ := h
  refine ⟨H', GeneralLinearGroup.map ΨX.toRingHom W, h1, h2, fun g hg => ?_, ?_, fun g hg hd => ?_⟩
  · exact (ac_Ψ g _).trans (congrArg (·.map ΨX) (h3 g hg))
  · have := congrArg (·.map ΨX) h4
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, ΨX_N] at this
    exact this
  · have := congrArg (·.map ΨX) (h5 g hg 0 0 hd)
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, Function.iterate_zero,
      id] at this
    exact (ac_Ψ g _).trans this
theorem alg_inj : Function.Injective fun M : Matrix (Fin n) (Fin n) (Qp p) => M.map (algebraMap _ (TT p)[X]) :=
  map_injective (algebraMap (Qp p) (TT p)[X]).injective
theorem isWD_eq_one_of_sSt_of_deg_zero {r N} (h : IsWeilDeligneRepOf H ρ r N) (hs : SSt H ρ) {g} (hg : g ∈ H) (hd : Deg g 0 0) : r g = 1 := by
  obtain ⟨H', V, h1, h2, h3, -, h5⟩ := wd_data h
  obtain ⟨V', h6⟩ := IsAdmissibleOver.map (σ := fun g => algClosureTensorMap (σS g)) ΨX ΨX_σ hs.2
  obtain ⟨c, c1, c2⟩ := quot h1 V' V.val (fun g hg => h6 g (h2 hg)) h3
  have e := h5 g hg hd
  conv_lhs at e => rw [c1, ac_mul, h6 g hg, show c.map (algClosureTensorMap (σT ℤ_[p] g)) = c from Matrix.ext fun i j =>
    inertia_fixes_tensor_of_subgroup_fixes h1 (fun u hu => congrFun (congrFun (c2 u hu) i) j) hd, ← c1, ← mul_one V.val]
  exact alg_inj ((V.isUnit.mul_left_cancel e).symm.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
theorem cris_N {r N} (h : IsWeilDeligneRepOf H ρ r N) (hc : Crys U ρ) : N = 0 := by
  obtain ⟨H', V, h1, h2, h3, h4, -⟩ := wd_data h
  obtain ⟨W, h6⟩ := IsAdmissibleOver.map (σ := fun g => algClosureTensorMap (σB g)) (σ' := fun g => algClosureTensorMap (σT _ g)) (coeffTensorMap _ (βT ℤ_[p]))
    (fun g => cmap_tmap_eq_tmap_cmap (βT_σ g)) hc.2
  obtain ⟨c, c1, -⟩ := quot (U := H' ⊓ U) (h1.inter hc.1.1) (GeneralLinearGroup.map C W) V.val (fun g hg => by
    have := congrArg (·.map C) (h6 g hg.2)
    simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, ← σX_C] at this
    exact this) fun g hg => h3 g hg.1
  conv_lhs at h4 => rw [c1, der_mul, show Matrix.map _ _ = 0 from Matrix.ext fun i j => by simp, zero_mul]
  exact alg_inj (by simpa using V.isUnit.mul_right_eq_zero.1 h4.symm)
end
end PadicHodge.Z
end
section

open scoped Classical TensorProduct Matrix
open Polynomial Matrix

namespace PadicHodge.Z
open G W TriangularMinors
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H U : Subgroup (Γ p)}

variable (p) in
def tT : (TT p)ˣ := (tT_unit.map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))).unit
theorem tT_val : (tT p).val = 1 ⊗ₜ bT p _ (tB p _) := rfl
theorem tT_φ : algClosureTensorMap φT (tT p).val = p * (tT p).val := by
  simp [tT_val, algClosureTensorMap, φT_b, t_phi, ← nsmul_eq_mul, TensorProduct.tmul_smul]
theorem tT_σ (g : Γ p) : algClosureTensorMap (σT _ g) (tT p).val = algebraMap (Qp p) _ (epsL g) * (tT p).val := by
  rw [cyclotomicCharacter_val_eq_algebraMap, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, tT_val, ← TensorProduct.tmul_smul,
    Algebra.smul_def]
  exact congrArg (1 ⊗ₜ ·) ((σT_b g _).trans (by rw [σ_t, map_mul]; rfl))
theorem evalTensor_t_eq_tUnit (δ : Γ p) : evT δ (tT p).val = (tU p).val := by simp [evT, tT_val, coeffTensorMap, nz_tmul, κT_t]

theorem minors {ρ : LRep p n} (hρ : IsRepL H ρ) (hU : IsOpen (U : Set (Γ p))) (le : U ≤ H)
    (hT : ∀ γ, HasHT H ρ γ (Finset.univ.val.map fun i : Fin n => (i.val : ℤ))) (V : GL (Fin n) (TT p)[X])
    (h : ∀ g ∈ U, acT σX ρ g V.val = V.val) (W : GL (Fin n) (TT p)) (E : Matrix (Fin n) (Fin n) (TT p)[X])
    (e : V.val = W.val.map C * E) (e1 : Up E) (e2 : ∀ i, E i i = 1) :
    LeadingColumnMinorsBound (F0 p) (tT p) W.val ∧ ∃ u : (TT p)ˣ, u.val ∈ F0 p ∧ u⁻¹.val ∈ F0 p ∧
      W.val.det = (tT p).val ^ n.choose 2 * u := by
  obtain ⟨l, -, hl⟩ := ex_ell (p := p)
  let Λ := evX (coeffTensorMap (Qp p) κT) (1 ⊗ₜ dD p l)
  have hΛ : ∀ g x, Λ (σX g x) = algClosureTensorMap (σD g) (Λ x) := fun g =>
    X_ext (f := Λ.comp (σX g)) (g := (algClosureTensorMap (σD g)).comp Λ) (fun a => by simp [Λ, σX_C, cmap_tmap_eq_tmap_cmap (κT_σ g)])
      (by simp [Λ, σX_X, cT, algClosureTensorMap, coeffTensorMap, sD_d, hl, κT_b, TensorProduct.tmul_add])
  have key : ∀ δ, LeadingColumnMinorsBound (dD p).range (tU p) (W.val.map (evT δ)) ∧
      ∃ v : (BdRPlus p)ˣ, evT δ W.val.det = (tU p).val ^ n.choose 2 * dD p v := fun δ => by
    obtain ⟨γ, M, a, h1, h2⟩ := deRham_exists_diagonal_tU_pow_form (H := U) ⟨hU, fun a ha b hb => hρ.2.1 a (le ha) b (le hb), hρ.2.2.mono le⟩
      (GeneralLinearGroup.map Λ.toRingHom V) (fun g hg => by
        have := congrArg (·.map Λ) (h g hg)
        simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, hΛ, AlgHom.commutes] at this
        exact this) δ⁻¹
    have h3 := hasHodgeTateWeights_unique (h2.has hρ) (hT _)
    choose s hs using fun i => show ∃ j : Fin n, (j.val : ℤ) = a i by
      simpa using (h3 ▸ Multiset.mem_map_of_mem a (Finset.mem_univ_val i) :)
    have h4 : Function.Injective a := fun i j => Multiset.inj_on_of_nodup_map (h3 ▸ Finset.univ.nodup.map
      fun i j e => Fin.ext (by exact_mod_cast e)) i (Finset.mem_univ_val _) j (Finset.mem_univ_val _)
    have h5 : ∑ i, (s i).val = n.choose 2 := by
      have : ∑ i, a i = ∑ i : Fin n, (i.val : ℤ) := congrArg Multiset.sum h3
      rw [← sum_val]
      exact_mod_cast (Finset.sum_congr rfl fun i _ => hs i).trans this
    have h6 : W.val.map (evT δ) * E.map ((nz (fZ p) δ).comp Λ.toRingHom) = M.val.map (dD p) *
        (diagonal (fun i => (tU p).val ^ (s i).val) * γ⁻¹.val.map ((dD p).comp (fD p))) := by
      simp only [← hs, zpow_natCast, Units.val_pow_eq_pow_val, inv_inv] at h1
      rw [← mul_assoc, ← h1, mul_assoc, show γ.val.map (fZ p) = γ.val.map ((dD p).comp (fD p)) from rfl,
        ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
      change _ = V.val.map ((nz (fZ p) δ).comp Λ.toRingHom)
      rw [e, Matrix.map_mul, Matrix.map_map]
      congr 2
      ext; simp [Λ, evT]
    have u1 : Up (E.map ((nz (fZ p) δ).comp Λ.toRingHom)) := fun i j h => by simp [e1 h]
    have u2 : ∀ i, (E.map ((nz (fZ p) δ).comp Λ.toRingHom)) i i = 1 := fun i => by simp [e2]
    refine ⟨fun k hk r => ?_, M.det * Units.map (fD p).toMonoidHom γ⁻¹.det, ?_⟩
    · rw [← minor_right u1 u2, h6]
      exact LeadingColumnMinorsBound.shape (F := (dD p).range) ⟨_, rfl⟩ (fun i j => ⟨_, rfl⟩) (fun i j => ⟨_, rfl⟩)
        (fun i j e => h4 (by rw [← hs, ← hs]; exact congrArg _ e)) k hk r
    · have := congrArg det h6
      rw [det_mul, det_of_isUpperTriangular u1, Finset.prod_congr rfl fun i _ => u2 i, det_mul, det_mul,
        det_diagonal, Finset.prod_pow_eq_pow_sum, h5, Finset.prod_const_one, mul_one] at this
      rw [RingHom.map_det, RingHom.mapMatrix_apply, this, mul_left_comm, Units.val_mul, map_mul]
      congr 2
      · exact (RingHom.map_det _ _).symm
      · exact (RingHom.map_det ((dD p).comp (fD p)) _).symm
  have dv : ∀ δ k (x : TT p) y, evT δ x = (tU p).val ^ k * y → evT δ ((tT p ^ k)⁻¹.val * x) = y := fun δ k x y h =>
    ((tU p).isUnit.pow k).mul_left_cancel (by
      rw [← h, ← evalTensor_t_eq_tUnit δ, ← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left])
  refine ⟨fun k hk r => ⟨(tT p ^ k.choose 2)⁻¹.val * _, mem_F0.2 fun δ => ?_, by
    rw [← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]⟩, (tT p ^ n.choose 2)⁻¹ * W.det,
    mem_F0.2 fun δ => ?_, mem_F0.2 fun δ => ?_, by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel_left]; rfl⟩
  · obtain ⟨x, x1, x2⟩ := (key δ).1 k hk r
    rw [dv δ _ _ x (by rw [RingHom.map_det]; exact x2)]
    exact x1
  · obtain ⟨v, hv⟩ := (key δ).2
    exact ⟨v, (dv δ _ _ _ hv).symm⟩
  · obtain ⟨v, hv⟩ := (key δ).2
    refine ⟨v⁻¹.val, (v.isUnit.map (dD p)).mul_left_cancel ?_⟩
    rw [← map_mul, Units.mul_inv, map_one, ← dv δ _ _ _ hv, ← map_mul]
    exact ((congrArg _ (Units.mul_inv ((tT p ^ n.choose 2)⁻¹ * W.det))).trans (map_one _)).symm

theorem J_rel (V : GL (Fin n) (TT p)[X]) (h : V.val.map (fun f => -derivative f) = V.val * NilpotentJordanBlock _ n)
    (c : Matrix (Fin n) (Fin n) (TT p)) (a : TT p)
    (e : (V.val * c.map C).map (fun f => -derivative f) = C a • (V.val * c.map C * NilpotentJordanBlock _ n)) :
    NilpotentJordanBlock _ n * c = a • (c * NilpotentJordanBlock _ n) := map_injective C_injective (by
  rw [der_mul, h, mul_assoc, mul_assoc, ← Matrix.mul_smul, V.isUnit.mul_right_inj, ← map_Jn_eq_Jn C] at e
  simp only [Matrix.map_mul, map_smul_one, e])

theorem ord_core {ρ : LRep p (n + 1)} (hρ : IsRepL H ρ) (hU : IsOpen (U : Set (Γ p))) (le : U ≤ H)
    (hT : ∀ γ, HasHT H ρ γ (Finset.univ.val.map fun i : Fin (n + 1) => (i.val : ℤ)))
    (V : GL (Fin (n + 1)) (TT p)[X]) (h1 : ∀ g ∈ U, acT σX ρ g V.val = V.val)
    (h2 : ∀ g ∈ H, Deg g 0 0 → acT σX ρ g V.val = V.val)
    (h3 : V.val.map (fun f => -derivative f) = V.val * NilpotentJordanBlock _ _) :
    ∃ (χ : Γ p → (Qp p)ˣ) (X : GL (Fin (n + 1)) (Qp p)), (∀ g ∈ H, Deg g 0 0 → χ g = 1) ∧ ∀ g ∈ H,
      (X * ρ g * X⁻¹).val.BlockTriangular id ∧
      ∀ i : Fin (n + 1), (X * ρ g * X⁻¹).val i i = χ g * ((epsL g : Qp p) ^ i.val)⁻¹ := by
  obtain ⟨Φ, p1, p2⟩ := quot hU V (V.val.map φX) h1 fun g hg => by
    conv_rhs => rw [← h1 g hg]
    simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, σX_φ, AlgHom.commutes]
  obtain ⟨p3, p4⟩ := up_and_diag_eq_pow_of_Jn_mul_eq_smul (J_rel V h3 Φ p (by
    rw [← p1, ← map_Jn_eq_Jn (φX (p := p)).toRingHom, map_natCast]
    refine Eq.trans ?_ (congrArg _ (Matrix.map_mul (f := φX)))
    rw [← h3]
    ext1 i j
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, φX_der, map_neg]
    ring))
  let W := GeneralLinearGroup.map constantCoeff V
  have w0 : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (TT p), (M.map C).map constantCoeff = M := fun M => by
    ext i j; simp
  have w1 : W.val.map (algClosureTensorMap φT) = W.val * Φ := by
    have := congrArg (·.map constantCoeff) p1
    simp only [Matrix.map_mul, w0] at this
    refine Eq.trans (Matrix.ext fun i j => ?_) this
    exact RingHom.congr_fun (Polynomial.ringHom_ext (f := (algClosureTensorMap φT).toRingHom.comp constantCoeff)
      (g := constantCoeff.comp φX.toRingHom) (fun a => by simp [φX_C]) (by simp [φX_X])) _
  have e0 : (W⁻¹.val.map C * V.val).map constantCoeff = 1 := by rw [Matrix.map_mul, w0]; exact W.inv_mul
  obtain ⟨e1, e2⟩ := upper_and_diag_const_of_derivative_eq_mul_jordan (Qp p) (V := W⁻¹.val.map C * V.val) (by rw [mul_der, h3, mul_assoc])
    (e0 ▸ blockTriangular_one)
  obtain ⟨m1, u, m2, m3, m4⟩ := minors hρ hU le hT V h1 W _ (by
    rw [← mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), one_mul]) e1
    fun i => (e2 i).trans ((congrArg C ((congrFun (congrFun e0 i) i).trans (one_apply_eq i))).trans (map_one _))
  have hp : IsUnit (p : TT p) := p_unit_T
  obtain ⟨X, w, x1, x2, x3, x4⟩ := exists_triangular_basis_frobenius_eigenvector (algClosureTensorMap φT) (F0 p) F0_alg (tT p) p tT_φ F0_fs W Φ (Φ 0 0) p3
    (fun i => p4 i 0 rfl) w1 m1 u m2 m3 (((hp.mul (tT p).isUnit).pow ((n + 1).choose 2)).mul_left_cancel (by
      have := congrArg det w1
      rw [det_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, m4, map_mul, map_pow, tT_φ,
        det_of_isUpperTriangular p3, Finset.prod_congr rfl fun i _ => p4 i 0 rfl, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, sum_val] at this
      rw [this]; simp [mul_pow]; ring))
  have c1 : ∀ g ∈ U, algClosureTensorMap (σT _ g) (Φ 0 0) = Φ 0 0 := fun g hg => congrFun (congrFun (p2 g hg) 0) 0
  obtain ⟨c, hc⟩ : IsUnit (Φ 0 0) := isUnit_of_mul_isUnit_left (x3 ▸ w.isUnit.map (algClosureTensorMap φT))
  have f1 := φm_F0 hU x1 x3 c1
  have f2 := φm_F0 hU (c := c⁻¹.val) x2 ((c * w).isUnit.mul_left_cancel (by
      rw [← Units.val_mul c⁻¹, ← mul_inv, Units.mul_inv, Units.val_mul, hc, ← x3, ← map_mul]; simp))
    fun g hg => c.isUnit.mul_left_cancel (by rw [Units.mul_inv, hc, ← c1 g hg, ← hc, ← map_mul]; simp)
  let V2 := GeneralLinearGroup.map (algebraMap _ (TT p)[X]) X * V
  have v0 : V2.val = (X.val.map (algebraMap _ (TT p))).map C * V.val := rfl
  have v1 : V2.val.map constantCoeff = X.val.map (algebraMap _ (TT p)) * W.val := by
    rw [v0, Matrix.map_mul, w0]; rfl
  obtain ⟨v2, v3⟩ := upper_and_diag_const_of_derivative_eq_mul_jordan (Qp p) (V := V2.val) (by rw [v0, mul_der, h3, mul_assoc])
    (v1 ▸ fun i j h => (x4 i j (le_of_lt h)).trans (if_neg (ne_of_gt h)))
  have v4 : ∀ i, V2.val i i = C ((tT p).val ^ i.val * w) := fun i =>
    (v3 i).trans (congrArg C ((congrFun (congrFun v1 i) i).trans ((x4 i i le_rfl).trans (if_pos rfl))))
  have main : ∀ g ∈ H, Up (X * ρ g * X⁻¹).val ∧ ∃ d : Matrix _ _ (TT p), acT σX ρ g V.val = V.val * d.map C ∧
      ∀ i, algebraMap _ _ ((X * ρ g * X⁻¹).val i i * epsL g ^ i.val) * algClosureTensorMap (σT _ g) w.val = w * d 0 0 :=
    fun g hg => by
    obtain ⟨d, d1, -⟩ := quot (U := U ⊓ U.comap (MulAut.conj g⁻¹).toMonoidHom) (hU.inter (hU.preimage
      ((continuous_const.mul continuous_id).mul continuous_const))) V (acT σX ρ g V.val)
      (fun u hu => h1 u hu.1) fun u hu => by
        have hu' : g⁻¹ * u * g⁻¹⁻¹ ∈ U := hu.2
        rw [← semilinearAction_mul σX_mul (hρ.2.1 _ (le hu.1) _ hg), show u * g = g * (g⁻¹ * u * g⁻¹⁻¹) by group,
          semilinearAction_mul σX_mul (hρ.2.1 _ hg _ (le hu')), h1 _ hu']
    obtain ⟨d2, d3⟩ := up_and_diag_eq_pow_of_Jn_mul_eq_smul (J_rel V h3 d 1 (by
      rw [← d1, ac_der, h3, ← map_Jn_eq_Jn (algebraMap (Qp p) _), ac_alg]; simp))
    let S := GeneralLinearGroup.map (σX g).toRingHom V2
    have s1 : Up S.val := fun i j h => (congrArg (σX g) (v2 h)).trans (map_zero _)
    have s2 : (X * ρ g * X⁻¹).val.map (algebraMap _ _) * S.val = V2.val * d.map C := by
      rw [v0, mul_assoc _ V.val, ← d1, ← map_algebraMap_polynomial_eq_map_C]
      change _ * (X.val.map (algebraMap _ _) * V.val).map (σX g) = _
      simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes]
      simp only [← mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel_right]
    have d4 : Up (d.map C) := fun i j h => (congrArg C (d2 h)).trans (map_zero _)
    have s3 : Up ((X * ρ g * X⁻¹).val.map (algebraMap _ (TT p)[X])) := by
      rw [← S.mul_inv_cancel_right (Matrix.map _ _), s2]; exact (v2.mul d4).mul s1.inv
    refine ⟨s3.of_map (algebraMap (Qp p) _).injective, d, d1, fun i => ?_⟩
    have := congrFun (congrFun s2 i) i
    rw [s3.diag s1, v2.diag d4, show S.val i i = σX g (V2.val i i) from rfl, v4, σX_C, map_apply, map_apply,
      Polynomial.algebraMap_apply, ← map_mul, ← map_mul, C_inj, d3 i 0 rfl, map_mul, map_pow, tT_σ] at this
    refine ((tT p).isUnit.pow i.val).mul_left_cancel ?_
    rw [map_mul, map_pow]
    linear_combination this
  refine ⟨fun g => if h : IsUnit ((X * ρ g * X⁻¹).val 0 0) then h.unit else 1, X, fun g hg hd => ?_,
    fun g hg => ⟨(main g hg).1, fun i => ?_⟩⟩
  · obtain ⟨a1, d, d1, d2⟩ := main g hg
    rw [h2 g hg hd] at d1
    have : d = 1 := map_injective C_injective ((V.isUnit.mul_left_cancel
      (d1.symm.trans (mul_one _).symm)).trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
    exact (dif_pos (a1.unit 0)).trans (Units.ext (unr_w w f1 f2 hd (by simpa [this] using d2 0)))
  · obtain ⟨a1, d, -, d2⟩ := main g hg
    have := (algebraMap (Qp p) (TT p)).injective ((w.isUnit.map _).mul_right_cancel ((d2 i).trans (d2 0).symm))
    simp only [dif_pos (a1.unit 0), IsUnit.unit_spec]
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (epsL g).ne_zero), this]; simp

theorem N_zero {ρ : LRep p n} {r} (h : IsWeilDeligneRepOf H ρ r 0) : ∃ (H' : Subgroup (Γ p))
    (W : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bcris p)), IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧
    (∀ g ∈ H', act σB ρ g W.val = W.val) ∧ ∀ g ∈ H, Deg g 0 0 → r g = 1 → act σB ρ g W.val = W.val := by
  obtain ⟨-, H', W, h1, h2, h3, h4, h5⟩ := h
  let W₀ := GeneralLinearGroup.map (LarsenPink.ev0 (p := p) (R := ℤ_[p]) (B := Bcris p)).toRingHom W
  have e : W.val = W₀.val.map LarsenPink.cst := Matrix.ext fun a b => (LarsenPink.const_of_der (by
    simpa [BstMonodromy] using congrFun (congrFun h4 a) b)).symm
  refine ⟨H', W₀, h1, h2, fun g hg => LarsenPink.act_cst _ g _ (e ▸ h3 g hg), fun g hg hd hr => LarsenPink.act_cst _ g _ ?_⟩
  rw [← e]
  simpa [hr, Matrix.map_one _ (map_zero _) (map_one _)] using h5 g hg 0 0 hd

theorem _root_.PadicHodge.weilDeligne_laws : T.WeilDeligneProperties p where
  cris n H ρ r N h := by
    have res : ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → IsRepL H' ρ := fun H' le o =>
      ⟨o, fun a ha b hb => h.1.2.1 a (le ha) b (le hb), h.1.2.2.mono le⟩
    refine ⟨⟨fun ⟨_, _, hc⟩ => cris_N h hc, ?_⟩, fun hs g => isWD_eq_one_of_sSt_of_deg_zero h hs, ?_⟩
    · rintro rfl
      obtain ⟨H', W, h1, h2, h3, -⟩ := N_zero h
      exact ⟨H', h2, res _ h2 h1, W, h3⟩
    · rintro rfl K le o hr
      obtain ⟨H', W, h1, h2, h3, h4⟩ := N_zero h
      have mul : ∀ a ∈ K, ∀ b ∈ K, act σB ρ (a * b) W.val = act σB ρ a (act σB ρ b W.val) := fun a ha b hb =>
        LarsenPink.act_mul LarsenPink.σB_mul (h.1.2.1 a (le ha) b (le hb)) _
      let F : Subgroup (Γ p) :=
        { carrier := {g | g ∈ K ∧ act σB ρ g W.val = W.val}
          one_mem' := ⟨one_mem _, h3 _ (one_mem _)⟩
          mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by rw [mul _ a.1 _ b.1, b.2, a.2]⟩
          inv_mem' := fun {g} a => ⟨inv_mem a.1, by
            conv_lhs => rw [← a.2, ← mul _ (inv_mem a.1) _ a.1, inv_mul_cancel, h3 _ (one_mem _)]⟩ }
      exact ⟨res _ le o, unr_desc (U := F) (res _ le o) (Subgroup.isOpen_mono (H₁ := K ⊓ H')
        (fun g hg => ⟨hg.1, h3 g hg.2⟩) (o.inter h1)) (fun g hg hd => ⟨hg, h4 g (le hg) hd (hr g hg hd)⟩)
        (algClosureTensorMap_mul galois_bcris_mul) ⟨W, fun g hg => hg.2⟩⟩
  ord n H ρ r N hs _ h hN hT := by
    cases n with
    | zero => exact absurd (Subsingleton.elim _ _) hN
    | succ n =>
    obtain ⟨H', V, h1, h2, h3, h4, h5⟩ := wd_data h
    have it : ∀ k, V.val.map (fun f => (-1) ^ k * derivative^[k] f) = V.val * (N ^ k).map (algebraMap _ _) :=
      fun k => by
      induction k with
      | zero => simp [Matrix.map_one _ (map_zero _) (map_one _)]
      | succ k ih =>
        rw [pow_succ' N, Matrix.map_mul, ← mul_assoc, ← h4, map_algebraMap_polynomial_eq_map_C, ← der_mul, ← map_algebraMap_polynomial_eq_map_C, ← ih]
        ext1 i j
        simp [Function.iterate_succ_apply', pow_succ, derivative_pow]
        ring
    obtain ⟨k, hk⟩ := (Set.finite_range fun x : Fin (n + 1) × Fin (n + 1) => (V.val x.1 x.2).natDegree).bddAbove
    obtain ⟨Y, hY⟩ := jordan N ⟨k + 1, alg_inj (by
      simpa using V.isUnit.mul_right_eq_zero.1 ((it (k + 1)).symm.trans (Matrix.ext fun i j => by
        rw [map_apply, iterate_derivative_eq_zero (Nat.lt_succ_of_le (hk ⟨(i, j), rfl⟩)), mul_zero]; rfl)))⟩ hN
    have e : (V * GeneralLinearGroup.map (algebraMap _ (TT p)[X]) Y).val = V.val * Y.val.map (algebraMap _ _) := rfl
    exact ord_core h.1 h1 h2 hT (V * GeneralLinearGroup.map (algebraMap _ _) Y)
      (fun g hg => by rw [e, ac_alg, h3 g hg])
      (fun g hg hd => by rw [e, ac_alg, h5 g hg hd, isWD_eq_one_of_sSt_of_deg_zero h hs hg hd, Matrix.map_one _ (map_zero _) (map_one _),
        mul_one])
      (by rw [e, map_algebraMap_polynomial_eq_map_C, der_mul, ← map_algebraMap_polynomial_eq_map_C, h4, mul_assoc, ← Matrix.map_mul, hY, Matrix.map_mul, map_Jn_eq_Jn, mul_assoc])
end
end PadicHodge.Z
end
