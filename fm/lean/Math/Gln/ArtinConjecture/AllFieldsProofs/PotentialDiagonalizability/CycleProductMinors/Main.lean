import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.ValueAtZeroDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CycleProductMinors.CompoundMatrices
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CycleProductMinors.CycleReduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3000000
noncomputable section
namespace ThetaMeasures.Left
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem minors_of (C : ArtinAllFields.EF.Const p) (w : ℕ) (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E)
    (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin C.N) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (V : LRep p C.N)
    (hroot : C.B.j C.B.root ∈ B.𝒦) (hcrys : ArtinAllFields.EF.EveryFieldAutomorphy.IsCrys B.𝒦 (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w) V) (k : ℕ)
    (δ : Dat (liftLam (lamOfK C.N st)) (inc (le_refl E)))
    (hD : IsDatOf ((X.mat st h).map (toR (inc (le_refl E)))) δ) (ρV : Γ p → GL (Fin C.N) (OE E))
    (hρV : ∀ g ∈ B.𝒦.fixingSubgroup,
      toL ρV g = (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g)
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P)
    (f : ℕ) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f) (ψ : SpecialFibreComponents E) (e : IntegersTensorAinf E) (he : IsIdempotentElem e) (he1 : PadicHodge.red ψ e = 1) (he0 : ∀ ψ', ψ' ≠ ψ → PadicHodge.red ψ' e = 0) (At : Matrix (Fin C.N) (Fin C.N) (OE E))
    (hAt : e • ThetaMeasures.Left.cyc ((X.mat st h).map (tensorAinfValueAtZero E)) (tensorAinfFrobenius E) f = e • At.map (algebraMap (OE E) (IntegersTensorAinf E)))
    (hWk0 : ∀ a ∈ WittResidueFieldSet B.𝒦, ∃ b : OE E, e * PadicHodge.O.iT E a = e * algebraMap (OE E) (IntegersTensorAinf E) b)
    (hNorm0 : ∀ i, 0 < i → i < C.N → ∀ c0 : OE E,
      e * (∏ m ∈ Finset.range f, (tensorAinfFrobenius E)^[m] (tensorAinfValueAtZero E (∏ j, X.ξ (st j).1 ^ ArtinAllFieldsProofs.CycleProductMinors.ml C.N i (st j).2))) =
          e * algebraMap (OE E) (IntegersTensorAinf E) c0 →
        ‖(c0 : Qp p)‖ ^ 2 = (p : ℝ) ^ ((f : ℤ) * ((w : ℤ) + 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin C.N => l.val < i),
          (C.h l - (k : ℤ))))) :
    ∀ i, 0 < i → i < C.N → ∃ (c : Qp p) (Bt : Matrix {s : Finset (Fin C.N) // s.card = i}
          {s : Finset (Fin C.N) // s.card = i} (OE E)),
        ‖c‖ ^ 2 = (p : ℝ) ^ ((f : ℤ) * ((w : ℤ) + 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin C.N => l.val < i),
          (C.h l - (k : ℤ)))) ∧
        (minorsM i At).map ((↑) : OE E → Qp p) = c • Bt.map ((↑) : OE E → Qp p) ∧
        ∀ Bm : SpecialFibreComponents E → Matrix {s : Finset (Fin C.N) // s.card = i} {s : Finset (Fin C.N) // s.card = i} (Fl p),
          (∀ ψ', minorsM i (((X.sf C.N st).mat (X.red st h) ψ').map X.S.subtype) =
            (∏ τ, (PadicHodge.red ψ' (X.ξ τ)) ^ sLeast i (lamOfK C.N st τ)) • Bm ψ') →
          Bt.map ψ = ((cycProd Bm ψ) ^ (f / Function.minimalPeriod frobeniusInvComponent ψ)).map (pi0 p) := by
  intro i hi0 hi
  let T : Subring (IntegersTensorAinf E) :=
    { carrier := {r | ∃ a : OE E, e * r = e * algebraMap (OE E) (IntegersTensorAinf E) a}
      zero_mem' := ⟨0, by rw [map_zero]⟩
      one_mem' := ⟨1, by rw [map_one]⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [mul_add, ha, hb, map_add, mul_add]⟩
      neg_mem' := fun ⟨a, ha⟩ => ⟨-a, by rw [mul_neg, ha, map_neg, mul_neg]⟩
      mul_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by
        rw [← mul_assoc, ha, mul_comm e _, mul_assoc, hb, map_mul]; ring⟩ }
  have hWk : ∀ a ∈ WittResidueFieldSet B.𝒦, PadicHodge.O.iT E a ∈ T := hWk0
  let R0 : Subring (IntegersTensorAinf E) := ⨅ k : ℕ, T.comap (((tensorAinfFrobenius E) ^ k).comp (tensorAinfValueAtZero E).toRingHom)
  have hpow : ∀ (k : ℕ) (x : IntegersTensorAinf E), ((tensorAinfFrobenius E) ^ k) x = (tensorAinfFrobenius E)^[k] x := fun k x => congrFun (RingHom.coe_pow _ k) x
  have hR0 : ∀ r ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u, r ∈ R0 := by
    have hpia : ∀ a ∈ WittResidueFieldSet B.𝒦, piA p a = a := fun a ha => WittVector.ext fun j => PadicHodge.O.residueProj_eq_self (ha j).1
    have hphi : ∀ k, ∀ a ∈ WittResidueFieldSet B.𝒦, (φA (p := p))^[k] a ∈ WittResidueFieldSet B.𝒦 := by
      intro k
      induction k with
      | zero => exact fun a ha => ha
      | succ k ih =>
        intro a ha
        rw [Function.iterate_succ_apply]
        refine ih _ fun j => ?_
        obtain ⟨⟨d, hd, hd'⟩, hg⟩ := ha j
        have e : ((φA (p := p)) a).coeff j = a.coeff j ^ p := rfl
        rw [e]
        exact ⟨⟨d, hd, by rw [← pow_mul, mul_comm, pow_mul, hd']⟩, fun g hgg => by rw [map_pow, hg g hgg]⟩
    have hiT : ∀ (k : ℕ) b, (tensorAinfFrobenius E)^[k] (PadicHodge.O.iT E b) = PadicHodge.O.iT E ((φA (p := p))^[k] b) := by
      intro k
      induction k with
      | zero => exact fun b => rfl
      | succ k ih =>
        intro b
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
        exact congrArg _ (PadicHodge.O.cmap_iT_eq_iT_map (φA (p := p)) b)
    intro r hr
    refine Submodule.span_induction ?_ R0.zero_mem (fun x y _ _ hx hy => R0.add_mem hx hy) ?_ hr
    · rintro _ ⟨x, ⟨a, ha, hN⟩, rfl⟩
      have hx : piA p x = a 0 := by
        obtain ⟨d, hd⟩ := hN 1
        have := congrArg (piA p) hd
        rw [map_sub, map_mul, pow_one, PadicHodge.O.ainfProj_teichmuller, PadicHodge.O.pi0_small.2 X.u1, PadicHodge.O.teichmuller_ainf_zero, zero_mul, sub_eq_zero] at this
        simpa [hpia _ (ha 0)] using this
      refine Subring.mem_iInf.2 fun k => ?_
      show ((tensorAinfFrobenius E) ^ k) (tensorAinfValueAtZero E (PadicHodge.O.iT E x)) ∈ T
      rw [hpow, show tensorAinfValueAtZero E (PadicHodge.O.iT E x) = PadicHodge.O.iT E (piA p x) from PadicHodge.O.cmap_iT_eq_iT_map (piA p) x, hx, hiT]
      exact hWk _ (hphi k _ (ha 0))
    · intro a x _ hx
      rw [Algebra.smul_def]
      refine R0.mul_mem (Subring.mem_iInf.2 fun k => ?_) hx
      show ((tensorAinfFrobenius E) ^ k) (tensorAinfValueAtZero E (algebraMap (OE E) (IntegersTensorAinf E) a)) ∈ T
      rw [hpow, show tensorAinfValueAtZero E (algebraMap (OE E) (IntegersTensorAinf E) a) = algebraMap (OE E) (IntegersTensorAinf E) a from PadicHodge.O.cmap_algebraMap_TO (piA p) a,
        Function.iterate_fixed (show tensorAinfFrobenius E (algebraMap (OE E) (IntegersTensorAinf E) a) = algebraMap (OE E) (IntegersTensorAinf E) a from PadicHodge.O.cmap_algebraMap_TO (φA (p := p)) a) k]
      exact ⟨a, rfl⟩
  obtain ⟨Q0, hQ0⟩ := ArtinAllFieldsProofs.CycleProductMinors.exists_compound_list_prod_eq_smul (i := i)
    (fun j => (⟨X.ξ (st j).1, hR0 _ (X.ξS _)⟩ : R0)) (fun j => (st j).2)
    (fun j => Matrix.of fun a b => (⟨(h j.succ).val a b, hR0 _ (hP.1 j.succ a b).1⟩ : R0))
  let Q := Q0.map R0.subtype
  have hQ : ArtinAllFieldsProofs.CycleProductMinors.mi i (List.ofFn fun j =>
        (Matrix.diagonal fun l : Fin C.N => if l.val < (st j).2 then X.ξ (st j).1 else 1) * (h j.succ).val).prod =
      (∏ j, X.ξ (st j).1 ^ ArtinAllFieldsProofs.CycleProductMinors.ml C.N i (st j).2) • Q := by
    have h1 := congrArg (fun M => M.map R0.subtype) hQ0
    simp only [← ArtinAllFieldsProofs.CycleProductMinors.compound_map₂] at h1
    rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_ofFn, Matrix.map_smul' _ _ _ (map_mul _), map_prod] at h1
    refine Eq.trans (congrArg (fun l => ArtinAllFieldsProofs.CycleProductMinors.mi i (List.prod l)) (congrArg List.ofFn (funext fun j => ?_))) (h1.trans ?_)
    · ext l t
      simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul,
        Matrix.diagonal_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      split_ifs <;> rfl
    · rfl
  set Ξ : IntegersTensorAinf E := ∏ j, X.ξ (st j).1 ^ ArtinAllFieldsProofs.CycleProductMinors.ml C.N i (st j).2 with hΞ
  set BT := ArtinAllFieldsProofs.CycleProductMinors.mi i (h 0).val * Q with hBT
  have hM : ArtinAllFieldsProofs.CycleProductMinors.mi i (X.mat st h) = Ξ • BT := by
    show ArtinAllFieldsProofs.CycleProductMinors.mi i ((h 0).val * _) = _
    rw [ArtinAllFieldsProofs.CycleProductMinors.compoundMatrix_mul, hBT, ← Matrix.mul_smul]
    exact congrArg _ hQ
  set A := BT.map (tensorAinfValueAtZero E) with hA
  have hcy : ArtinAllFieldsProofs.CycleProductMinors.mi i (ThetaMeasures.Left.cyc ((X.mat st h).map (tensorAinfValueAtZero E)) (tensorAinfFrobenius E) f) =
      (∏ k ∈ Finset.range f, (tensorAinfFrobenius E)^[k] (tensorAinfValueAtZero E Ξ)) • ArtinAllFieldsProofs.CycleProductMinors.cy A (tensorAinfFrobenius E) f := by
    rw [show (X.mat st h).map (tensorAinfValueAtZero E) = (X.mat st h).map (tensorAinfValueAtZero E).toRingHom from rfl, ArtinAllFieldsProofs.CycleProductMinors.compound_cyc_eq_cy_compound, ArtinAllFieldsProofs.CycleProductMinors.compound_map₂ (tensorAinfValueAtZero E).toRingHom, hM,
      Matrix.map_smul' _ _ _ (map_mul (tensorAinfValueAtZero E).toRingHom)]
    exact ArtinAllFieldsProofs.CycleProductMinors.cycleProduct_smul A _ _ f
  have hInt : ∃ (c0 : OE E) (Bt : Matrix {s : Finset (Fin C.N) // s.card = i} {s : Finset (Fin C.N) // s.card = i} (OE E)),
      e * (∏ k ∈ Finset.range f, (tensorAinfFrobenius E)^[k] (tensorAinfValueAtZero E Ξ)) = e * algebraMap (OE E) (IntegersTensorAinf E) c0 ∧
      e • ArtinAllFieldsProofs.CycleProductMinors.cy A (tensorAinfFrobenius E) f = e • Bt.map (algebraMap (OE E) (IntegersTensorAinf E)) := by
    have hv : ∀ r ∈ R0, ∀ k, (tensorAinfFrobenius E)^[k] (tensorAinfValueAtZero E r) ∈ T := fun r hr k => by
      have := Subring.mem_iInf.1 hr k
      rw [← hpow]; exact this
    have hΞ0 : Ξ ∈ R0 := Subring.prod_mem _ fun j _ => Subring.pow_mem _ (hR0 _ (X.ξS _)) _
    have hB0 : ∀ s t, BT s t ∈ R0 := fun s t => by
      rw [hBT, Matrix.mul_apply]
      refine Subring.sum_mem _ fun l _ => Subring.mul_mem _ ?_ (Q0 l t).2
      have : ArtinAllFieldsProofs.CycleProductMinors.mi i (h 0).val s l = R0.subtype (ArtinAllFieldsProofs.CycleProductMinors.mi i
          (Matrix.of fun a b => (⟨(h 0).val a b, hR0 _ (hP.1 0 a b).1⟩ : R0)) s l) :=
        congrFun (congrFun (ArtinAllFieldsProofs.CycleProductMinors.compound_map₂ R0.subtype (Matrix.of fun a b => (⟨(h 0).val a b, hR0 _ (hP.1 0 a b).1⟩ : R0))) s) l
      rw [this]
      exact (ArtinAllFieldsProofs.CycleProductMinors.mi i (Matrix.of fun a b => (⟨(h 0).val a b, hR0 _ (hP.1 0 a b).1⟩ : R0)) s l).2
    have hcyT : ∀ m k s t, (tensorAinfFrobenius E)^[k] (ArtinAllFieldsProofs.CycleProductMinors.cy A (tensorAinfFrobenius E) m s t) ∈ T := by
      intro m
      induction m with
      | zero =>
        intro k s t
        rw [← hpow]
        rcases eq_or_ne s t with rfl | hst
        · rw [ArtinAllFieldsProofs.CycleProductMinors.cy, Matrix.one_apply_eq, map_one]; exact T.one_mem
        · rw [ArtinAllFieldsProofs.CycleProductMinors.cy, Matrix.one_apply_ne hst, map_zero]; exact T.zero_mem
      | succ m ih =>
        intro k s t
        rw [← hpow, ArtinAllFieldsProofs.CycleProductMinors.cy, Matrix.mul_apply, map_sum]
        refine T.sum_mem fun l _ => ?_
        rw [map_mul]
        refine T.mul_mem ?_ ?_
        · rw [hpow, hA, Matrix.map_apply]; exact hv _ (hB0 s l) k
        · rw [hpow, Matrix.map_apply, ← Function.iterate_succ_apply]; exact ih (k + 1) l t
    obtain ⟨c0, hc0⟩ := T.prod_mem (t := Finset.range f) (f := fun k => (tensorAinfFrobenius E)^[k] (tensorAinfValueAtZero E Ξ)) fun k _ => hv _ hΞ0 k
    have := fun s t => (hcyT f 0 s t : ∃ a : OE E, e * _ = e * algebraMap (OE E) (IntegersTensorAinf E) a)
    choose Bt hBt using this
    exact ⟨c0, Bt, hc0, Matrix.ext hBt⟩
  have hInj : ∀ a b : OE E, e * algebraMap (OE E) (IntegersTensorAinf E) a = e * algebraMap (OE E) (IntegersTensorAinf E) b → a = b :=
    ArtinAllFieldsProofs.CycleProductMinors.e_inj e ψ he1
  obtain ⟨c0, Bt, hc0, hBt⟩ := hInt
  have hNorm := hNorm0 i hi0 hi c0 hc0
  let q : IntegersTensorAinf E →+* IntegersTensorAinf E ⧸ Ideal.span {1 - e} := Ideal.Quotient.mk _
  have hqe : q e = 1 := by
    rw [← map_one q]
    exact ((Ideal.Quotient.eq).2 (Ideal.mem_span_singleton.2 dvd_rfl)).symm
  have hq : ∀ a b : IntegersTensorAinf E, q a = q b → e * a = e * b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 ((Ideal.Quotient.eq).1 hab)
    have : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    rw [← sub_eq_zero, ← mul_sub, hd, ← mul_assoc, this, zero_mul]
  have hAtq : (ThetaMeasures.Left.cyc ((X.mat st h).map (tensorAinfValueAtZero E)) (tensorAinfFrobenius E) f).map q = (At.map (algebraMap (OE E) (IntegersTensorAinf E))).map q := by
    ext a b
    have := congrArg q (congrFun (congrFun hAt a) b)
    simpa [hqe] using this
  have hminor : ∀ s t, minorsM i At s t = c0 * Bt s t := by
    intro s t
    apply hInj
    apply hq
    have h1 := congrArg (fun M => ArtinAllFieldsProofs.CycleProductMinors.mi i M s t) hAtq
    simp only [ArtinAllFieldsProofs.CycleProductMinors.compound_map₂, hcy, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul] at h1
    have h2 := congrArg q (congrFun (congrFun hBt s) t)
    have h3 := congrArg q hc0
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, hqe, one_mul] at h2 h3
    rw [map_mul (algebraMap (OE E) (IntegersTensorAinf E)), map_mul q, ← h3, ← h2, h1]
    rfl
  refine ⟨(c0 : Qp p), Bt, hNorm, ?_, fun Bm hBm => ?_⟩
  · ext s t
    simp [hminor s t]
  have hred0 : ∀ (ψ' : SpecialFibreComponents E) τ, PadicHodge.red ψ' (X.ξ τ) ≠ 0 := by
    intro ψ' τ
    by_cases hj : ψ' = X.j τ
    · subst hj
      exact fun hz => X.u0 (associated_zero_iff_eq_zero _ |>.1 (hz ▸ X.act τ).symm)
    · exact (X.inact τ ψ' hj).ne_zero
  have hBmEq : ∀ ψ', BT.map (PadicHodge.red ψ') = Bm ψ' := by
    intro ψ'
    have hex : ∀ j, (X.red st h ψ' j).val.map X.S.subtype = (h j).val.map (PadicHodge.red ψ') := by
      intro j
      refine Classical.epsilon_spec (p := fun g : GL (Fin C.N) X.S => g.val.map X.S.subtype = (h j).val.map (PadicHodge.red ψ')) ?_
      let G := Matrix.GeneralLinearGroup.map (PadicHodge.red ψ').toRingHom (h j)
      refine ⟨⟨Matrix.of fun a b => ⟨G.val a b, X.redS ψ' _ (hP.1 j a b).1⟩, Matrix.of fun a b => ⟨G⁻¹.val a b, ?_⟩, ?_, ?_⟩, rfl⟩
      · exact X.redS ψ' _ (hP.1 j a b).2
      · apply Matrix.map_injective (f := X.S.subtype) Subtype.val_injective
        beta_reduce
        rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
        exact G.mul_inv
      · apply Matrix.map_injective (f := X.S.subtype) Subtype.val_injective
        beta_reduce
        rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
        exact G.inv_mul
    have hm : ((X.sf C.N st).mat (X.red st h) ψ').map X.S.subtype = (X.mat st h).map (PadicHodge.red ψ').toRingHom := by
      simp only [PadicHodge.SpecialFibreDatum.mat, DistinguishedElementData.mat, tup, ← RingHom.mapMatrix_apply, map_mul, map_list_prod, List.map_ofFn]
      refine congrArg₂ (· * ·) (hex _) (congrArg List.prod (congrArg List.ofFn (funext fun j => ?_)))
      simp only [Function.comp_apply, map_mul]
      refine congrArg₂ (· * ·) ?_ (hex _)
      simp only [RingHom.mapMatrix_apply]
      unfold Dm
      rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
      congr 1
      funext l
      show X.S.subtype (if l.val < (st j).2 then _ else 1) = (PadicHodge.red ψ').toRingHom (if l.val < (st j).2 then _ else 1)
      split_ifs <;> first | rfl | (rw [map_one, map_one])
    have hexp : (∏ τ, PadicHodge.red ψ' (X.ξ τ) ^ sLeast i (lamOfK C.N st τ)) = PadicHodge.red ψ' Ξ := by
      simp only [hΞ, map_prod, map_pow, ArtinAllFieldsProofs.CycleProductMinors.sLeast_lam hi.le, ← Finset.prod_pow_eq_pow_sum]
      rw [← Finset.prod_fiberwise Finset.univ (fun j => (st j).1)]
      refine Finset.prod_congr rfl fun τ _ => Finset.prod_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.1 hj).2]
    have h1 := hBm ψ'
    rw [hm, hexp] at h1
    have h2 : minorsM i ((X.mat st h).map (PadicHodge.red ψ').toRingHom) = PadicHodge.red ψ' Ξ • BT.map (PadicHodge.red ψ') :=
      (ArtinAllFieldsProofs.CycleProductMinors.compound_map₂ (PadicHodge.red ψ').toRingHom _).trans (by rw [hM, Matrix.map_smul' _ _ _ (map_mul _)]; rfl)
    have hne : PadicHodge.red ψ' Ξ ≠ 0 := by
      simp only [hΞ, map_prod, map_pow]
      exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hred0 ψ' _)
    ext s t
    exact mul_left_cancel₀ hne (congrFun (congrFun (h2.symm.trans h1) s) t)
  have h1 : Bt.map ψ = (ArtinAllFieldsProofs.CycleProductMinors.cy A (tensorAinfFrobenius E) f).map (PadicHodge.red ψ) := by
    ext s t
    have := congrArg (PadicHodge.red ψ) (congrFun (congrFun hBt s) t)
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, he1, one_mul] at this
    simp only [Matrix.map_apply]
    rw [this, PadicHodge.O.red_aT]
  rw [h1, ArtinAllFieldsProofs.CycleProductMinors.red_cycleProduct]
  have hA' : ∀ ψ', A.map (PadicHodge.red ψ') = (Bm ψ').map (pi0 p) := by
    intro ψ'
    rw [← hBmEq ψ', hA, Matrix.map_map, Matrix.map_map]
    exact congrArg BT.map (funext (ArtinAllFieldsProofs.CycleProductMinors.red_tensorAinfValueAtZero ψ'))
  simp only [hA']
  refine ArtinAllFieldsProofs.CycleProductMinors.cycle_pow X Bm (fun ψ' s t => ?_) ψ (ArtinAllFieldsProofs.CycleProductMinors.period_dvd B ϖ hE hf ψ)
  obtain ⟨QS, hQS⟩ := ArtinAllFieldsProofs.CycleProductMinors.exists_compound_list_prod_eq_smul (i := i) (fun j => (X.sf C.N st).d ψ' j) (fun j => (st j).2)
    (fun j => (X.red st h ψ' j.succ).val)
  have hSf : ArtinAllFieldsProofs.CycleProductMinors.mi i ((X.sf C.N st).mat (X.red st h) ψ') =
      (∏ j, (X.sf C.N st).d ψ' j ^ ArtinAllFieldsProofs.CycleProductMinors.ml C.N i (st j).2) •
        (ArtinAllFieldsProofs.CycleProductMinors.mi i (X.red st h ψ' 0).val * QS) := by
    show ArtinAllFieldsProofs.CycleProductMinors.mi i ((X.red st h ψ' 0).val * _) = _
    rw [ArtinAllFieldsProofs.CycleProductMinors.compoundMatrix_mul, ← Matrix.mul_smul]
    exact congrArg _ hQS
  have hexp : (∏ τ, PadicHodge.red ψ' (X.ξ τ) ^ sLeast i (lamOfK C.N st τ)) =
      X.S.subtype (∏ j, (X.sf C.N st).d ψ' j ^ ArtinAllFieldsProofs.CycleProductMinors.ml C.N i (st j).2) := by
    simp only [map_prod, map_pow, ArtinAllFieldsProofs.CycleProductMinors.sLeast_lam hi.le, ← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_fiberwise Finset.univ (fun j => (st j).1)]
    refine Finset.prod_congr rfl fun τ _ => Finset.prod_congr rfl fun j hj => ?_
    rw [← (Finset.mem_filter.1 hj).2]
    rfl
  have hne : (∏ τ, PadicHodge.red ψ' (X.ξ τ) ^ sLeast i (lamOfK C.N st τ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (hred0 ψ' τ)
  have h2 : minorsM i (((X.sf C.N st).mat (X.red st h) ψ').map X.S.subtype) =
      (∏ τ, PadicHodge.red ψ' (X.ξ τ) ^ sLeast i (lamOfK C.N st τ)) •
        (ArtinAllFieldsProofs.CycleProductMinors.mi i (X.red st h ψ' 0).val * QS).map X.S.subtype :=
    (ArtinAllFieldsProofs.CycleProductMinors.compound_map₂ X.S.subtype _).trans (by rw [hSf, Matrix.map_smul' _ _ _ (map_mul _), hexp])
  have h3 := mul_left_cancel₀ hne (congrFun (congrFun (h2.symm.trans (hBm ψ')) s) t)
  exact h3 ▸ ((ArtinAllFieldsProofs.CycleProductMinors.mi i (X.red st h ψ' 0).val * QS) s t).2
end ThetaMeasures.Left
