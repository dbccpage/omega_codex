import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.OneParameterConjugacy.Filtration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Finset Module Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped TensorProduct Pointwise
theorem eq_zero_of_forall_zmod_dual_eq_zero {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module (ZMod p) M] (v : M) (h : ∀ f : Dual (ZMod p) M, f v = 0) : v = 0 := (Module.forall_dual_apply_eq_zero_iff (ZMod p) v).1 h
theorem tangentIntegration_holds : TangentIntegration₂ := by
  intro p hp Q _ _ _ _ _ _ g x p2 _ _ A _ _ c ι X ⟨⟨fin, op, pr⟩, un, _, e, he⟩ k l ck hf hl ul ⟨C, tc⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = Submodule.span ℤ_[p] (Set.range (ι · - 1)) := ⟨_, rfl⟩
  rw [← hJ]
  have iJ : ∀ y, ι y - 1 ∈ J := fun y => hJ ▸ Submodule.subset_span ⟨y, rfl⟩
  have jj : J * J ≤ J := hJ ▸ span_sub_one_mul_self_le ι
  by_cases c2 : c < 2
  · have : ∀ y, ι y = 1 := fun y => by
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      · exact (subsingleton_of_zero_eq_one (by simpa using (pr [] rfl).symm)).elim _ _
      · simpa [sub_eq_zero] using pr [y] rfl
    exact ⟨1, 0, 1, by simp, by simp [this]⟩
  obtain ⟨κ, hκ⟩ := un A (ι.comp k.toMonoidHom) ⟨fin, fun n => (op n).preimage ck, fun s o => by simpa [Function.comp_def] using pr (s.map k) (by simpa using o)⟩
  replace hκ : ∀ y, κ (ι y) = ι (k y) := congrFun hκ
  have la : ∀ s t, l (s * t) = l s + l t := fun s t => hl.2.2 s trivial t trivial
  have lz : ∀ n, Continuous fun y => PadicInt.toZModPow n (l y) := fun n => (SurfaceGroupOuterActions.A.continuous_toZModPow_reduction n).comp hl.1
  obtain ⟨ε, hε⟩ := un (DualNumber ℤ_[p]) ⟨⟨fun y => 1 + .inr (l y), TrivSqZeroExt.ext (by simp) (by simpa using la 1 1)⟩, fun s t => TrivSqZeroExt.ext (by simp) (by simp [la, add_comm])⟩
    ⟨inferInstanceAs (Module.Finite _ (ℤ_[p] × ℤ_[p])), fun n => by
      convert (isOpen_discrete {0}).preimage (lz n) using 1
      refine Set.ext fun y => .trans ?_ ((Ideal.mem_span_singleton.symm.trans (by rw [← PadicInt.ker_toZModPow]; rfl)) : (p : ℤ_[p]) ^ n ∣ l y ↔ _)
      exact ⟨fun ⟨z, o⟩ => ⟨z.snd, by simpa using congrArg TrivSqZeroExt.snd o⟩, fun ⟨z, o⟩ => ⟨.inr z, TrivSqZeroExt.ext (by simp) (by simpa [mul_comm] using o)⟩⟩, fun s o => by
      obtain _ | ⟨a, _ | ⟨b, s⟩⟩ := s
      · simp at o; omega
      · simp at o; omega
      · rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc]
        exact mul_eq_zero_of_left (TrivSqZeroExt.ext (by simp) (by simp)) _⟩
  replace hε : ∀ y, ε (ι y) = 1 + .inr (l y) := congrFun hε
  have e0 : ∀ y ∈ J, (ε y).fst = 0 := hJ.le.trans (Submodule.span_le (p := LinearMap.ker ((TrivSqZeroExt.fstHom ℤ_[p] ℤ_[p] ℤ_[p]).comp ε).toLinearMap).2 (by rintro _ ⟨y, rfl⟩; simp [hε]))
  have tp : 1 ⊔ J = ⊤ := top_unique (e.span_eq.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨⟨w, o⟩, rfl⟩
    rw [he]
    dsimp only
    clear o
    induction w with
    | nil => exact Submodule.mem_sup_left (Submodule.one_le.1 le_rfl)
    | cons s w ih => exact Submodule.mem_sup_right ((show J * (1 ⊔ J) ≤ J by rw [Submodule.mul_sup, mul_one]; exact sup_le le_rfl jj) (Submodule.mul_mem_mul (iJ _) ih)))))
  have kp : ∀ y, ∃ a ∈ J, ι (k y) - ι y - p • a ∈ J * J := fun y => by
    let W := J * J ⊔ LinearMap.range (p • LinearMap.id : End ℤ_[p] A)
    have w0 : ∀ a, p • W.mkQ a = 0 := fun a => by rw [← map_nsmul]; exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right ⟨a, rfl⟩)
    let _ : Module (ZMod p) (A ⧸ W) := AddCommGroup.zmodModule fun a => (W.mkQ_surjective a).elim fun b o => o ▸ w0 b
    have ad : ∀ s t, W.mkQ (ι (s * t) - 1) = W.mkQ (ι s - 1) + W.mkQ (ι t - 1) := fun s t => by
      rw [← map_add]
      refine (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left ?_)
      convert Submodule.mul_mem_mul (iJ s) (iJ t) using 1
      rw [map_mul]; noncomm_ring
    have : W.mkQ (ι (k y) - 1) - W.mkQ (ι y - 1) = 0 := eq_zero_of_forall_zmod_dual_eq_zero (p := p) _ fun f => by
      rw [map_sub, sub_eq_zero]
      refine congrFun (hf (fun y => f (W.mkQ (ι y - 1))) ⟨IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun y => ⟨_, (op 1).preimage (continuous_const_mul y⁻¹), ⟨0, by simp⟩, fun w ⟨z, o⟩ => ?_⟩), fun _ o => absurd trivial o, fun s _ t _ => (congrArg f (ad s t)).trans (map_add f _ _)⟩) y
      rw [← mul_inv_cancel_left y w, ad, o, pow_one, map_nsmul, w0, add_zero]
    rw [← map_sub, sub_sub_sub_cancel_right] at this
    obtain ⟨q, m, _, ⟨a, rfl⟩, o⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 this)
    obtain ⟨_, ⟨s, rfl⟩, a, n, rfl⟩ := Submodule.mem_sup.1 (tp.ge (Submodule.mem_top (x := a)))
    obtain rfl : s = 0 := by simpa [hε, e0 q (jj m), e0 a n, hp.out.ne_zero] using congrArg (fun z => (ε z).fst) o
    exact ⟨a, n, by rw [← o]; simpa using m⟩
  have wc : ∀ f : A →ₗ[ℤ_[p]] ℚ_[p], Continuous fun y => f (ι y) := fun f => continuous_iff_continuousAt.2 fun y => Metric.tendsto_nhds.2 fun δ d => by
    obtain ⟨M, hM⟩ := exists_norm_le_of_fg fin.fg_top f
    obtain ⟨n, o⟩ := ((tendsto_norm_p_pow_mul_zero (p := p) M).eventually_lt_const d).exists
    refine Filter.mem_of_superset (((op n).preimage (continuous_const_mul y⁻¹)).mem_nhds ⟨0, by simp⟩) fun w ⟨z, q⟩ => lt_of_le_of_lt ?_ o
    rw [dist_eq_norm, ← map_sub, ← mul_inv_cancel_left y w, map_mul, ← mul_sub_one, q, mul_smul_comm, map_nsmul, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left (hM _ trivial) (by positivity)
  obtain ⟨u, hu⟩ := ul
  have e2 : ∀ y ∈ J * J, (ε y).snd = 0 := fun y m => Submodule.mul_induction_on m (fun a s b t => by simp [e0 a s, e0 b t]) fun a b s t => by simp [s, t]
  obtain ⟨a, -, ha⟩ := kp (X (ofAdd 1))
  replace ha : l (k (X (ofAdd 1))) = (1 + p * ((ε a).snd * u⁻¹.1)) * u := by
    have := e2 _ ha
    simp only [map_sub, map_nsmul, hε, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr, zero_add, ← hu] at this
    rw [nsmul_eq_mul] at this
    rw [add_mul, mul_assoc, Units.inv_mul_cancel_right]
    linear_combination this
  obtain ⟨b, hb⟩ : IsUnit (1 + p * ((ε a).snd * u⁻¹.1) : ℤ_[p]) := by
    simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left (b := -((ε a).snd * u⁻¹.1)) (PadicInt.p_nonunit (p := p)))
  have := Module.Free.of_basis e
  let φ : A →ₐ[ℤ_[p]] ℚ_[p] ⊗[ℤ_[p]] A := Algebra.TensorProduct.includeRight
  have φi : Function.Injective φ := Algebra.TensorProduct.includeRight_injective Subtype.val_injective
  let κ' := Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) κ
  have κφ : ∀ y, κ' (φ y) = φ (κ y) := fun _ => rfl
  let ι' := (φ : A →* ℚ_[p] ⊗[ℤ_[p]] A).comp ι
  have sJ : J.map φ.toLinearMap = .span _ (Set.range (ι' · - 1)) := by
    rw [hJ, Submodule.map_span, ← Set.range_comp]; congr 2; funext y; exact (map_sub φ _ _).trans (by rw [map_one]; rfl)
  obtain ⟨N, hN⟩ : ∃ N, N = Submodule.span ℚ_[p] (Set.range (ι' · - 1)) := ⟨_, rfl⟩
  have φN : ∀ y ∈ J, φ y ∈ N := fun y m => hN ▸ Submodule.span_subset_span _ _ _ (sJ.le ⟨y, m, rfl⟩)
  let ℓ : Dual ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] A) := (Algebra.linearMap ℤ_[p] ℚ_[p] ∘ₗ TrivSqZeroExt.sndHom ℤ_[p] ℤ_[p] ∘ₗ ε.toLinearMap).liftBaseChange ℚ_[p]
  have ℓφ : ∀ y, ℓ (φ y) = (ε y).snd := fun y => (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)
  choose η v z tc using tc
  obtain ⟨w, w1, w2⟩ := exists_intertwiner_sub_one_mem (hp.out.odd_of_ne_two p2) ι' sJ hN ((IsNoetherian.noetherian J).map _) (c := c) (top_unique fun y _ => by
      induction y with
      | zero => exact zero_mem _
      | add a b s t => exact add_mem (s trivial) (t trivial)
      | tmul s a =>
        obtain ⟨_, ⟨r, rfl⟩, a, n, rfl⟩ := Submodule.mem_sup.1 (tp.ge (Submodule.mem_top (x := a)))
        rw [show ∀ a : A, s ⊗ₜ a = s • φ a from fun a => by simp [φ, TensorProduct.smul_tmul'], map_add]
        exact Submodule.smul_mem _ _ (Submodule.add_mem_sup ⟨algebraMap _ _ r, (algebraMap_smul ℚ_[p] r _).trans (by rw [LinearMap.toSpanSingleton_apply, map_smul, map_one])⟩ (φN a n))) (by
      rw [hN, Submodule.span_pow, Submodule.span_eq_bot]
      intro y m
      obtain ⟨f, rfl⟩ := Set.mem_pow.1 m
      choose q hq using fun i => (f i).2
      have := congrArg φ (pr (List.ofFn q) (by simp))
      rw [map_list_prod, List.map_map, List.map_ofFn, map_zero] at this
      rw [← this]; congr 2; funext i; exact (hq i).symm.trans ((map_sub φ _ _).trans (by rw [map_one]; rfl)).symm)
    X.toMonoidHom (fun f => (wc (f.restrictScalars ℤ_[p] ∘ₗ φ.toLinearMap)).comp (X.continuous.comp continuous_ofAdd)) κ' (k := k) (fun y => (κφ _).trans (congrArg φ (hκ y)))
    (fun y => (kp y).elim fun a o => ⟨φ a, ⟨a, o.1, rfl⟩, by rw [← Submodule.map_mul]; exact ⟨_, o.2, by simp [ι']⟩⟩) (ℓ := ℓ) (by rw [← map_one φ, ℓφ]; simp) (by
      rw [hN, Submodule.span_mul_span]
      refine Submodule.span_le (p := LinearMap.ker ℓ).2 ?_
      rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
      refine .trans ?_ ((ℓφ _).trans (congrArg ((↑) : _ → ℚ_[p]) (e2 _ (Submodule.mul_mem_mul (iJ s) (iJ t)))))
      rw [map_mul φ, map_sub φ, map_sub φ, map_one φ]; rfl)
    ((ℓφ _).trans_ne (by simp [hε, ← hu])) hb (((congrArg ℓ (κφ _)).trans (ℓφ _)).trans (by rw [show ℓ (ι' (X.toMonoidHom (ofAdd 1))) = _ from ℓφ _, hκ, hε, hε, hb]; simpa [← hu] using congrArg ((↑) : _ → ℚ_[p]) ha))
    (C := C) (η := fun n => (η n).toAdd) (v := fun n => φ (v n)) (z := fun n => φ (z n)) ⟨Submodule.map φ.toLinearMap ⊤, fin.fg_top.map _, fun n => ⟨_, trivial, rfl⟩⟩ fun n => by
      have : ∀ (m : ℕ) y, (κ' ^ m) (ι' y) = φ (ι ((k ^ m) y)) := fun m y => by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', AlgHom.mul_apply, ih, κφ, hκ, pow_succ']; rfl
      refine (this _ _).trans ((congrArg φ (tc n)).trans ?_)
      simp only [map_add, map_nsmul, map_sub, map_mul]; rfl
  obtain ⟨⟨t, t0⟩, j, jm, ht⟩ : ∃ t : nonZeroDivisors ℤ_[p], t • (w - 1) ∈ J.map φ.toLinearMap := sJ ▸ multiple_mem_span_of_mem_localization_span _ ℚ_[p] _ _ (hN ▸ w1)
  replace t0 := nonZeroDivisors.ne_zero t0
  have : φ (p ^ t.valuation + (PadicInt.unitCoeff t0)⁻¹.1 • j) = ((p : ℤ_[p]) ^ t.valuation) • w := by
    rw [map_add, map_smul, show φ j = t • (w - 1) from ht, smul_smul, show (PadicInt.unitCoeff t0)⁻¹.1 * t = p ^ t.valuation from (Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec t0), smul_sub, Algebra.smul_def _ (1 : _ ⊗ A), mul_one, map_pow, map_pow, map_natCast, map_natCast, add_sub_cancel]
  refine ⟨b, t.valuation, p ^ t.valuation + (PadicInt.unitCoeff t0)⁻¹.1 • j, by rw [add_sub_cancel_left]; exact J.smul_mem _ jm, φi ?_⟩
  rw [map_mul, map_mul, this, smul_mul_assoc, mul_smul_comm, ← hκ, ← κφ]
  exact congrArg _ w2
theorem tangentIntegration : TangentIntegration₂ := tangentIntegration_holds
end ProPGrothendieck.VirtuallySolubleAction
