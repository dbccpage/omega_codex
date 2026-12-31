import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.DiscVertices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueFieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints

noncomputable section
namespace ProPGrothendieck.DiscVertices
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveFamilyReduction
open scoped Pointwise
section
open Polynomial IsLocalRing
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
theorem residue_eq_zero_iff_valuation_lt_one₅ (z : V) : residue V z = 0 ↔ V.valuation z < 1 := by rw [residue_eq_zero_iff, V.valuation_lt_one_iff]
theorem isAlgClosed_residueField_valuationSubring₂ [IsAlgClosed Ω] : IsAlgClosed (ResidueField V) := IsAlgClosed.of_exists_root _ fun q m i => by
  obtain ⟨P, e, d, mo⟩ := lifts_and_degree_eq_and_monic (f := residue V) (map_surjective _ residue_surjective q) m
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective Ω (R := V) Subtype.val_injective P (d ▸ (degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := Ω)).1 ⟨P, mo, hx⟩
  rw [aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective V Ω)] at hx
  exact ⟨residue V y, by rw [← e, eval_map, eval₂_at_apply]; exact (congrArg _ hx).trans (map_zero _)⟩
theorem isAlgebraic_residueField_of_residue_mem (L : Subfield Ω) [Algebra.IsAlgebraic L Ω] (S : Subfield (ResidueField V)) (h : ∀ x : V, x.1 ∈ L → residue V x ∈ S) : Algebra.IsAlgebraic S (ResidueField V) := ⟨fun y => by
  obtain ⟨y, rfl⟩ := residue_surjective y
  obtain ⟨p, p0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := L) y.1
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => V.valuation (p.coeff i).1) (support_nonempty.2 p0)
  have j0 : (p.coeff j).1 ≠ 0 := fun e => mem_support_iff.1 hj (Subtype.ext e)
  have hA : ∀ i, (p.coeff i).1 / (p.coeff j).1 ∈ V := fun i => by
    rw [← V.valuation_le_one_iff, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le'
    by_cases hi : i ∈ p.support
    · exact hm i hi
    · rw [notMem_support_iff.1 hi]; simp
  let a : ℕ → S := fun i => ⟨_, h ⟨_, hA i⟩ (div_mem (p.coeff i).2 (p.coeff j).2)⟩
  have ha : ∀ i, algebraMap S (ResidueField V) (a i) = residue V ⟨_, hA i⟩ := fun _ => rfl
  refine ⟨∑ i ∈ p.support, monomial i (a i), fun e => ?_, ?_⟩
  · have := congrArg (coeff · j) e
    simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', if_pos hj, coeff_zero] at this
    simpa [div_self j0] using (residue_eq_zero_iff_valuation_lt_one₅ V _).1 (congrArg Subtype.val this)
  · simp only [map_sum, aeval_monomial, ha, ← map_pow, ← map_mul]
    rw [← map_sum, show ∑ i ∈ p.support, (⟨_, hA i⟩ : V) * y ^ i = 0 from Subtype.ext (by
      rw [aeval_def, eval₂_eq_sum, sum_def] at hp
      push_cast
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_eq_zero_iff.2 (.inl hp)), map_zero]⟩
theorem exists_ringHom_residueField_comp_eq {A k : Type} [Field A] [Field k] {R : ValuationSubring A} {r : A → k} (h : NodalCurveReduction.IsResidueMap₂ R r) (ε : A →+* Ω) (m : ∀ z, ε z ∈ V ↔ z ∈ R) :
    ∃ ψ : k →+* ResidueField V, ∀ z (a : z ∈ R), ψ (r z) = residue V ⟨ε z, (m z).2 a⟩ := by
  classical
  obtain ⟨ψ, e⟩ := exists_residueField_hom_of_mem_iff (r := fun y => if h : y ∈ V then residue V ⟨y, h⟩ else 0) h ⟨fun y h z h' => by rw [dif_pos h, dif_pos h', dif_pos (add_mem h h'), ← map_add]; rfl,
    fun y h z h' => by rw [dif_pos h, dif_pos h', dif_pos (mul_mem h h'), ← map_mul]; rfl, fun y h => by rw [dif_pos h, residue_eq_zero_iff_valuation_lt_one₅], fun c => by
      obtain ⟨y, rfl⟩ := residue_surjective c
      exact ⟨y, y.2, dif_pos y.2⟩⟩ m
  exact ⟨ψ, fun z a => (e z a).trans (dif_pos _)⟩
theorem galoisKernel_Kp_of_Ine {g : Ω ≃+* Ω} (h : Ine g V) : PreservesValuationSubring₃ g V := fun x => ⟨fun a => by_contra fun n => by
  have l : V.valuation x⁻¹ < 1 := valuation_lt_one_iff_zero_or_inv_not_mem.2 (.inr (by rwa [inv_inv]))
  have := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 l.le)) l
  rw [sub_add_cancel, valuation_lt_one_iff_zero_or_inv_not_mem, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at this
  exact this.elim (fun e => n (e ▸ zero_mem _)) (· a), fun a => by simpa using add_mem ((V.valuation_le_one_iff _).1 (h x a).le) a⟩
theorem isGalois_subfield_of_isAlgClosed (L : Subfield Ω) [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] : IsGalois L Ω := isGalois_of_isAlgClosed_charZero L Ω
end
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois IsLocalRing in
theorem galoisKernel_GW_of_ST_DR_DV_CV_G3 (st : ST) (dr : FixedResidueDescends) (dv : InertiaFixedValueDescends) (cv : FixedFieldIsCurve) (g3 : G3) : GoodReductionAtPlaces := by
  intro p _ Y Z W F Ω _ _ _ _ _ _ M π θ i ps pe G V hV
  obtain ⟨T, Φ, ε, ta, e1, e2, e3⟩ := g3 p Y Z W F Ω M π θ i ps pe G
  obtain ⟨hC, -, is, -, ie⟩ := G
  obtain ⟨R, rV, ⟨U, r, rs, rc, f0, ra, rq⟩, kp, vl⟩ := st p Y Z W T Φ ta V hV
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := ta
  have v := ((W.plc V).1.1 hV).1
  have lo := (weightCriterion_lo_holds p Y Z W V hV).1
  have : CharZero F := (algebraMap F W.X.Ω).charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_charZero F W.X.Ω
  have := isGalois_of_isAlgClosed_of_charZero M
  obtain ⟨R', hR⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension ε R
  have m : ∀ z, ε z ∈ R' ↔ z ∈ R := fun z => SetLike.ext_iff.1 hR z
  have mθ : ∀ a, (θ : W.X.Ω →+* Ω) a ∈ R' ↔ a ∈ V := fun a => (iff_of_eq (congrArg (· ∈ R') (e1 a).symm)).trans ((m _).trans (rV a))
  have mM : ∀ z ∈ M, ∃ w, ε w = z ∧ ∀ e, Φ e w = w := fun z a => by
    obtain ⟨w, rfl⟩ := (e3 z).2 fun s _ => s.commutes ⟨z, a⟩
    refine ⟨w, rfl, fun e => ε.injective ?_⟩
    obtain ⟨s, rfl⟩ := is e
    exact (e2 s w).trans (s.commutes ⟨_, a⟩)
  have : Algebra.IsAlgebraic ε.fieldRange Ω := ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := M) x).ringHom_of_comp_eq
    ((algebraMap M Ω).codRestrict ε.fieldRange fun z => (mM z z.2).imp fun _ h => h.1) (RingHom.id Ω) (RingHom.injective _) rfl⟩
  have de : ∀ e, e ∈ W.De V ↔ PreservesValuationSubring₃ (π e) V := fun e => smul_valuationSubring_eq_iff₂.trans (by simp only [PreservesValuationSubring₃, pe])
  have dn : ∀ s : Ω ≃ₐ[M] Ω, PreservesValuationSubring₃ s R' → i s ∈ W.De V := fun s k => (de _).2 fun y => by rw [← mθ, ← mθ, RingHom.coe_coe, ie, k]
  have ev : ∀ e ∈ W.De V, ∀ a ∈ V, W.X.ev V (W.π e a) = Z.pr e (W.X.ev V a) := fun e a b n => by
    have := ev_smul_apply_eq_res_ev v (W.π e) n
    rwa [show W.π e • V = V from a, ← MonoidHom.comp_apply, ← h6] at this
  have pc : ∀ e c, W.X.c (Z.pr e c) = W.π e (W.X.c c) := fun e c => by rw [h6]; exact c_res_eq_apply_c _ c
  have nV : ∀ n : ℕ, n ≠ 0 → V.valuation n = 1 := fun n h => by rw [← map_natCast W.X.c]; exact valuation_c_eq_one v (Nat.cast_ne_zero.2 h)
  obtain ⟨ψ, hψ⟩ := exists_ringHom_residueField_comp_eq R' rs ε m
  have := isAlgClosed_residueField_valuationSubring₂ R'
  choose τ t1 t2 using fun e : W.De V => rq _ _ _ (Z.pr e) (h2 e) (kp e e.2) (ev e e.2)
  let Ψ : W.De V →* RingAut U.KK := MonoidHom.mk' τ fun a b => RingEquiv.ext fun y => by
    obtain ⟨z, n, rfl⟩ := rs.sur y
    rw [RingAut.mul_apply, t2 _ _ n, t2 _ _ n, t2 _ _ ((kp b b.2 z).2 n), Subgroup.coe_mul, map_mul, RingAut.mul_apply]
  have tq : ∀ e : W.De V, Z.pr e = 1 → ∃ q, U.af q = τ e := fun e a => by
    obtain ⟨q, hq⟩ := lo.2.2.2 e e.2 a
    refine ⟨q, RingEquiv.ext fun z => ((U.af q).symm_apply_eq.1 (SurfaceActionLimitTower.C.equivariant_algHom_apply_eq_self SurfaceActionLimitTower.C.allEquivariantEmbeddingUnique_holds₂ ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩ ⟨RingHom.id _⟩ f0
      { ((τ e).trans (U.af q).symm).toRingHom with commutes' := fun c => (U.af q).symm_apply_eq.2 (by rw [U.lin.1]; exact ((t1 e).1 c).trans (by rw [a]; rfl)) }
      (fun d z => (U.af q).symm_apply_eq.2 ?_) z)).symm⟩
    show τ e _ = U.af q (U.af d ((U.af q)⁻¹ (τ e z)))
    rw [(t1 e).2.1, hq, MulAut.conj_apply, map_mul, map_mul, map_inv]; rfl
  let k : Subfield (Qb p) :=
    { carrier := {c | ∃ f : F, algebraMap F _ f ∈ V ∧ W.X.ev V (algebraMap F _ f) = c}
      mul_mem' := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => ⟨a * a', by rw [map_mul]; exact ⟨mul_mem b b', by rw [place_ev_mul v b b', c, c']⟩⟩
      add_mem' := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => ⟨a + a', by rw [map_add]; exact ⟨add_mem b b', by rw [place_ev_add v b b', c, c']⟩⟩
      one_mem' := ⟨1, by rw [map_one]; exact ⟨one_mem _, placeValue_one v⟩⟩
      zero_mem' := ⟨0, by rw [map_zero]; exact ⟨zero_mem _, place_ev_zero v⟩⟩
      neg_mem' := fun ⟨a, b, c⟩ => ⟨-a, by rw [map_neg]; exact ⟨neg_mem b, by rw [place_ev_neg v b, c]⟩⟩
      inv_mem' := fun x ⟨a, b, c⟩ => (eq_or_ne x 0).elim (fun e => ⟨a, b, by rw [c, e, inv_zero]⟩) fun n => ⟨a⁻¹, by rw [map_inv₀, ← c]; exact inv_mem_and_ev_inv v b (c ▸ n)⟩ }
  have : CompactSpace (W.De V) := isCompact_iff_compactSpace.1 lo.1.isCompact
  let af : W.De V →* RingAut (Qb p) := (MulSemiringAction.toRingAut _ _).comp (Z.pr.comp (W.De V).subtype)
  have aO : ∀ c, IsOpen {e | af e c = c} := fun c => by
    convert (W.con (W.X.c c)).preimage continuous_subtype_val using 1
    exact Set.ext fun e => W.X.c.injective.eq_iff.symm.trans (iff_of_eq (congrArg (· = _) (pc e c)))
  have aF : ∀ c, (∀ e, af e c = c) → c ∈ Set.range (algebraMap k (Qb p)) := fun c h => by
    obtain ⟨f, hf⟩ := dr F _ V nV _ (c_mem_valuationSubring v c) fun g a => by
      obtain ⟨e, rfl⟩ := ps g
      rw [pe, ← pc, show Z.pr e c = c from h ⟨e, (de e).2 a⟩]; simp
    exact ⟨⟨c, f, (mem_and_ev_eq_iff_valuation_sub_c_lt_one v).2 (by rwa [Valuation.map_sub_swap])⟩, rfl⟩
  have aM : ∀ e (c : k), af e (algebraMap k _ c) = algebraMap k _ c := fun e ⟨_, f, a, b⟩ => by
    subst b
    exact (ev e e.2 _ a).symm.trans (by rw [← pe, AlgEquiv.commutes]; rfl)
  have := isGalois_of_isOpen_stabiliser aO aF
  let _ : Algebra k (ResidueField R') := ((ψ.comp (algebraMap (Qb p) U.KK)).comp k.subtype).toAlgebra
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField k (ResidueField R'), ∀ y, y ∈ L ↔ ∃ z, ψ z = y ∧ ∀ e, Ψ e z = z :=
    ⟨{ carrier := {y | ∃ z, ψ z = y ∧ ∀ e, Ψ e z = z}
       mul_mem' := fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x * y, by rw [map_mul, hx, hy], fun e => by rw [map_mul, hx', hy']⟩
       add_mem' := fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x + y, by rw [map_add, hx, hy], fun e => by rw [map_add, hx', hy']⟩
       algebraMap_mem' := fun c => ⟨_, rfl, fun e => ((t1 e).1 _).trans (congrArg _ (aM e c))⟩
       inv_mem' := fun _ ⟨x, hx, hx'⟩ => ⟨x⁻¹, by rw [map_inv₀, hx], fun e => by rw [map_inv₀, hx']⟩ }, fun _ => Iff.rfl⟩
  obtain ⟨cL, h, c1, c2, c3, c4⟩ := cv p Y _ U f0 ⟨RingHom.id _⟩ k (W.De V) _ (actionToAlgEquiv aM) Ψ ψ L (fun δ => (exists_group_element_eq_algEquiv aO aF aM δ).imp fun _ => AlgEquiv.ext) (fun e => (t1 e).1)
    (fun y => by
      obtain ⟨z, n, rfl⟩ := rs.sur y
      exact Subgroup.isOpen_mono (H₁ := ((MulAction.stabilizer _ z).comap Φ).comap (W.De V).subtype) (H₂ := (MulAction.stabilizer _ (r z)).comap Ψ)
        (fun e a => (t2 e z n).trans (congrArg r a)) ((h4 z).preimage continuous_subtype_val))
    (fun _ => ⟨by
      rintro ⟨q, rfl⟩
      refine ⟨⟨Z.j q, lo.2.1 ⟨q, rfl⟩⟩, AlgEquiv.ext fun c => DFunLike.congr_fun (Z.inn 1 q).2 c, RingEquiv.ext fun y => ?_⟩
      obtain ⟨z, n, rfl⟩ := rs.sur y
      exact (t2 _ z n).trans (by rw [h3, ra q z n]), by
      rintro ⟨e, a, rfl⟩
      exact tq e (AlgEquiv.ext fun c => DFunLike.congr_fun a c)⟩)
    (isAlgebraic_residueField_of_residue_mem R' ε.fieldRange _ fun x ⟨z, e⟩ => ⟨_, (hψ z ((m z).1 (e ▸ x.2))).trans (congrArg _ (Subtype.ext e))⟩) (fun _ => rfl) hL
  have kF : ∀ f : F, ∀ a : algebraMap F W.X.Ω f ∈ V, ∀ z : R', z.1 = algebraMap F Ω f → residue R' z = algebraMap k _ ⟨_, f, a, rfl⟩ := fun f a z e =>
    ((congrArg ψ (rc _ a).symm).trans ((hψ _ ((rV _).2 a)).trans (congrArg _ (Subtype.ext ((e1 _).trans ((θ.commutes f).trans e.symm)))))).symm
  refine ⟨R', k, ResidueField R', _, _, _, inferInstance, residue R', L, h, mθ, residue_eq_zero_iff_valuation_lt_one₅ R', residue_surjective, fun y => ⟨?_, ?_⟩, fun y => (hL y).trans ⟨?_, ?_⟩, fun z a => ?_, cL, c1, c2, c3,
    fun s a b u c => ?_, fun e a => ?_⟩
  · rintro ⟨⟨_, f, a, rfl⟩, rfl⟩
    exact ⟨⟨_, (mθ _).2 a⟩, ⟨f, (θ.commutes f).symm⟩, kF f a _ (θ.commutes f)⟩
  · rintro ⟨z, ⟨f, e⟩, rfl⟩
    exact ⟨_, (kF f ((mθ _).1 (by rw [RingHom.coe_coe, θ.commutes, e]; exact z.2)) z e.symm).symm⟩
  · rintro ⟨z, rfl, a⟩
    obtain ⟨w, n, rfl⟩ := rs.sur z
    obtain ⟨f, hf⟩ := dr M Ω R' (fun n h => by rw [← map_natCast (θ : W.X.Ω →+* Ω), valuation_map_eq_one_iff mθ]; exact nV n h) _ ((m w).2 n) fun g b => by
      rw [← e2, ← map_sub, valuation_map_lt_one_iff_of_mem_iff₂ m, ← residue_eq_iff_valuation_sub_lt_one₃ rs ((kp _ (dn g b) w).2 n) n]
      exact (t2 ⟨_, dn g b⟩ w n).symm.trans (a _)
    have fm : f.1 ∈ R' := by simpa using sub_mem ((m w).2 n) ((R'.valuation_le_one_iff _).1 hf.le)
    refine ⟨⟨f, fm⟩, f.2, ?_⟩
    rw [hψ w n, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff_valuation_lt_one₅]
    exact hf
  · rintro ⟨⟨z, n⟩, a, rfl⟩
    obtain ⟨w, rfl, b⟩ := mM z a
    exact ⟨_, hψ w ((m w).1 n), fun e => (t2 e w ((m w).1 n)).trans (congrArg r (b e))⟩
  · obtain ⟨w, rfl, b⟩ := mM z a
    by_cases w0 : w = 0
    · exact ⟨0, by simp [w0]⟩
    have wf : ∀ q, T.af q w = w := fun q => h3 q ▸ b _
    obtain ⟨c, hc⟩ := vl w ((tower_mem_fixedField_top_iff T w).2 wf) w0
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have n := (R.valuation_le_one_iff _).1 hc.le
    obtain ⟨f, hf⟩ := dv F _ V nV (fun x y l n => by
      by_contra H
      by_cases x0 : x = 0
      · exact H ⟨1, by simpa [x0, pos_iff_ne_zero] using n⟩
      · exact n (eq_zero_of_forall_valuation_le_pow v x0 l fun j => not_lt.1 fun l => H ⟨j, l⟩)) c c0 fun g a => by
      obtain ⟨e, rfl⟩ := ps g
      have d := (de e).2 (galoisKernel_Kp_of_Ine V (g := (π e).toRingEquiv) a)
      obtain ⟨q, hq⟩ := tq ⟨e, d⟩ (AlgEquiv.ext fun x => sub_eq_zero.1 ((valuation_c_lt_one_iff v).1 (by rw [map_sub, pc, ← pe]; exact a _ (c_mem_valuationSubring v x))))
      have := t2 ⟨e, d⟩ _ n
      rw [← hq, ← ra q _ n, map_mul, T.lin.1, wf, eq_comm, residue_eq_iff_valuation_sub_lt_one₃ rs ((kp e d _).2 n) n, map_mul, (h2 e).1, b, ← pe,
        show algebraMap _ T.KK (π e c) * w - algebraMap _ _ c * w = algebraMap _ _ (π e c / c - 1) * (algebraMap _ _ c * w) by
          rw [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub, sub_mul, div_mul_cancel₀ _ c0, one_mul], map_mul, hc, mul_one] at this
      exact (valuation_map_lt_one_iff_of_mem_iff₂ rV _).1 this
    have f0 : V.valuation (algebraMap F W.X.Ω f) ≠ 0 := by rw [← hf]; simpa using c0
    have a1 := (valuation_map_eq_one_iff mθ (c / algebraMap F _ f)).2 (by rw [map_div₀, hf, div_self f0])
    have a2 := (valuation_map_eq_one_iff m _).2 hc
    rw [map_div₀, RingHom.coe_coe, θ.commutes, map_div₀] at a1
    rw [map_mul, e1, map_mul, eq_of_div_eq_one a1] at a2
    exact ⟨f⁻¹, by rw [map_inv₀, map_inv₀]; exact eq_inv_of_mul_eq_one_right a2⟩
  · obtain ⟨q, hq⟩ : i s ∈ Z.j.range := h5.le (AlgEquiv.ext fun x => θ.injective ((congrArg θ (pe _ x).symm).trans ((ie s x).trans
      ((mem_Ge_iff_fixes_algebraic M s).1 a _ ((Algebra.IsAlgebraic.isAlgebraic x).algHom θ)))))
    refine (congrArg Z.j (U.inj (RingEquiv.ext fun y => ψ.injective ?_))).trans hq
    obtain ⟨z, n, rfl⟩ := rs.sur y
    have n' : T.af q z ∈ R := h3 q ▸ (kp _ (lo.2.1 ⟨q, rfl⟩) z).2 n
    rw [c4, ← ra q z n, hψ _ n, hψ _ n']
    exact (c _ _ (by show ε _ = s (ε z); rw [← e2, ← hq, h3])).symm
  · obtain ⟨s, rfl⟩ := is e
    have := isGalois_subfield_of_isAlgClosed ε.fieldRange
    obtain ⟨t, ht⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := ε.fieldRange) R' (R'.comap (s : Ω →+* Ω)) (SetLike.ext fun y => by
      obtain ⟨_, z, rfl⟩ := y
      show ε z ∈ R' ↔ s (ε z) ∈ R'
      rw [← e2, m, m, kp _ ((de _).2 a)])
    let t' : Ω ≃ₐ[M] Ω := { t.toRingEquiv with commutes' := fun z => t.commutes ⟨z, (mM z z.2).imp fun _ h => h.1⟩ }
    have : Φ (i t') = 1 := RingEquiv.ext fun z => ε.injective ((e2 t' z).trans (t.commutes ⟨_, z, rfl⟩))
    obtain ⟨q, hq⟩ : i t' ∈ Z.j.range := h5.le (AlgEquiv.ext fun x => (algebraMap _ T.KK).injective (by rw [← (h2 _).1, this]; rfl))
    rw [← hq, h3, ← map_one T.af] at this
    exact ⟨s * t', by rw [map_mul, ← hq, T.inj this, map_one, mul_one], ht⟩
end ProPGrothendieck.DiscVertices
