import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.D
open Module Filter AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.VirtuallySolubleAction Multiplicative Finset
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Matrix
variable {p : ℕ} [hp : Fact p.Prime] {h k : ℕ} {ev : Pt p h} {e : Pt p h → ℂ_[p]}
theorem MonodromyAuxiliaryTrace.tr {B} {v u : Pt p h} (a : IsTorsionPointOnFlat ev B v) (b : IsTorsionPointOnFlat ev B u) : IsTorsionPointOnFlat v B u := ⟨b.1, fun c m => (b.2 c m).trans (a.2 c m).symm⟩
theorem induction_on_flats (R : Set (Pt p h) → Prop) (r0 : R ∅) (ru : ∀ A B C, R A → R B → C ⊆ A ∪ B → R C) (H : ∀ B ev, IsPSaturated B → Tq ev → ∃ S : Finset _, (∀ a ∈ S, a ∉ B) ∧ R {v | IsTorsionPointOnFlat ev B v ∧ ∀ a ∈ S, v (th p a) ≠ 1}) : R {v | Tq v} := by
  have fu {I : Type} (s : Finset I) (A : I → Set (Pt p h)) : (∀ i ∈ s, R (A i)) → R (⋃ i ∈ s, A i) := s.induction_on (by simpa) fun i s _ o q => ru _ _ _ (q i (mem_insert_self ..)) (o fun j m => q j (mem_insert_of_mem m)) (by simp)
  have k B : ∀ ev, Tq ev → R {v | IsTorsionPointOnFlat ev B v} := by
    induction' B using IsNoetherian.induction with B ih
    intro ev t
    have W a (n : a ∉ B) c : R {v | IsTorsionPointOnFlat ev B v ∧ v (th p a) = c} := {v | IsTorsionPointOnFlat ev B v ∧ v (th p a) = c}.eq_empty_or_nonempty.elim (· ▸ r0) fun ⟨u, f, q⟩ => ru _ _ _ (ih _ (Submodule.lt_sup_iff_notMem.2 n) u f.1) r0 fun v m => .inl ⟨m.1.1, fun b o => by
      obtain ⟨b, r, y, s, rfl⟩ := Submodule.mem_sup.1 o
      rw [groupElement_add, map_mul, map_mul, (MonodromyAuxiliaryTrace.tr f m.1).2 b r, (fb_span_singleton_of_ev_th_eq f.1.choose_spec.1 m.1.1 (m.2.trans q.symm)).2 y s]⟩
    by_cases s : IsPSaturated B
    · obtain ⟨S, a, b⟩ := H B ev s t
      exact ru _ _ _ b (fu S _ fun i m => W i (a i m) 1) fun v m => or_iff_not_imp_right.2 fun o => ⟨m, fun a n q => o (Set.mem_biUnion n ⟨m, q⟩)⟩
    obtain ⟨a, m, n⟩ := by simpa only [CharacterVariety.IsPSaturated, not_forall] using s
    exact ru _ _ _ (fu (Polynomial.nthRootsFinset p (ev (th p a) ^ p)) _ fun i _ => W a n i) r0 fun v o => .inl (Set.mem_biUnion ((Polynomial.mem_nthRootsFinset hp.1.pos _).2 (by simpa [Nat.cast_smul_eq_nsmul, groupElement_nsmul, -nsmul_eq_mul] using o.2 _ m)) ⟨o, rfl⟩)
  exact ru _ _ _ (k ⊥ _ ⟨0, level_zero_iff_constantCoeff.2 rfl⟩) r0 fun v t => .inl ⟨t, by simp +contextual [groupElement_zero]⟩
theorem flatsOfSet_holds : FlatsOfSet := fun p _ h Z => by
  obtain ⟨S, a, b⟩ := induction_on_flats (fun A => ∃ S : Finset (FlatType₂ p h), (∀ w ∈ S, IsDenseInFlat Z w) ∧ ∀ v ∈ A, v ∈ Z → ∃ w ∈ S, IsTorsionPointOnFlat w.2 w.1 v) ⟨∅, by simp⟩ (fun A B C ⟨S, a, b⟩ ⟨T, c, d⟩ l => ⟨S ∪ T, forall_mem_union.2 ⟨a, c⟩, fun v m z => (l m).elim
    (fun o => (b v o z).imp fun _ => .imp_left (mem_union_left _)) fun o => (d v o z).imp fun _ => .imp_left (mem_union_right _)⟩) fun B ev s t => (em (IsDenseInFlat Z (B, ev))).elim (fun o => ⟨∅, by simp, {(B, ev)}, by simpa, by simp +contextual⟩) fun o => by
      obtain ⟨S, a, b⟩ := by simpa only [IsDenseInFlat, s, t, true_and, not_forall] using o
      exact ⟨S, a, ∅, by simp, fun v m z => (b ⟨v, z, m⟩).elim⟩
  have c w (d : IsDenseInFlat Z w) : ∃ u ∈ S, u.1 ≤ w.1 ∧ IsTorsionPointOnFlat u.2 u.1 w.2 := by
    choose! y y1 y2 using fun (u : FlatType₂ p h) (o : ¬ u.1 ≤ w.1) => SetLike.not_le_iff_exists.1 o
    choose! n l using fun u m => (a u m).2.1
    obtain ⟨v, z, f, o⟩ := d.2.2 ((S.filter (¬ ·.1 ≤ w.1)).image fun u => (p : ℤ_[p]) ^ n u • y u) (forall_mem_image.2 fun u m => mt (mem_of_smul_mem_of_saturated d.1 (padicInt_prime_pow_ne_zero₃ _)) (y2 u (mem_filter.1 m).2))
    obtain ⟨u, m, r⟩ := b v f.1 z
    have le : u.1 ≤ w.1 := by_contra fun q => o _ (mem_image_of_mem _ (mem_filter.2 ⟨m, q⟩)) (by rw [ev_th_prime_pow_smul, r.2 _ (y1 u q), (l u m).2])
    exact ⟨u, m, le, d.2.1, fun x k => (f.2 x (le k)).symm.trans (r.2 x k)⟩
  have tr {u w : FlatType₂ p h} {v} (l : u.1 ≤ w.1) (f : IsTorsionPointOnFlat u.2 u.1 w.2) (g : IsTorsionPointOnFlat w.2 w.1 v) : IsTorsionPointOnFlat u.2 u.1 v := ⟨g.1, fun x k => (g.2 x (l k)).trans (f.2 x k)⟩
  have d w (o : IsDenseInFlat Z w) : ∃ u ∈ S.filter fun w => ∀ u, IsDenseInFlat Z u → u.1 ≤ w.1 → IsTorsionPointOnFlat u.2 u.1 w.2 → u.1 = w.1, u.1 ≤ w.1 ∧ IsTorsionPointOnFlat u.2 u.1 w.2 := by
    obtain ⟨u, m, i⟩ := (S.finite_toSet.sep fun u => u.1 ≤ w.1 ∧ IsTorsionPointOnFlat u.2 u.1 w.2).exists_minimalFor (·.1) _ (c w o)
    exact ⟨u, mem_filter.2 ⟨m.1, fun x k l f => (c x k).elim fun y q => l.antisymm ((i ⟨q.1, q.2.1.trans (l.trans m.2.1), tr q.2.1 q.2.2 (tr l f m.2.2)⟩ (q.2.1.trans l)).trans q.2.1)⟩, m.2⟩
  exact ⟨_, fun v z t => (b v t z).elim fun w q => (d w (a w q.1)).imp fun u r => ⟨r.1, tr r.2.1 r.2.2 q.2⟩, d, fun w m => (mem_filter.1 m).imp_left (a w)⟩
theorem saturated_bot₂ : IsPSaturated (⊥ : Submodule ℤ_[p] (Fin h → ℤ_[p])) := fun a m => by simpa [hp.1.ne_zero] using m
theorem exists_flat_nonvanishing {D : CharacterVariety.DerivationFamily p h} (d : CharacterVariety.IsInvariantDerivation D) {B} (s : IsPSaturated B) (t : Tq ev) {v f} (b : IsTorsionPointOnFlat ev B v) (n : v f ≠ 0) : (∃ l : List _, (∀ x ∈ l, B ≤ LinearMap.ker x) ∧ ev (l.foldr (D ·) f) ≠ 0) ∧ ∃ S : Finset _, (∀ a ∈ S, a ∉ B) ∧ ∀ v, IsTorsionPointOnFlat ev B v → (∀ a ∈ S, v (th p a) ≠ 1) → v f ≠ 0 := by
  have := ((jet_statement_holds p h).2 D B ev d s t).2 (.single f 1)
  simp only [jt_single_one] at this
  exact ⟨by_contra fun o => n (this.1.1 (by simpa using o) v b), this.2 ⟨v, b, n⟩⟩
theorem boundedOrderPrimitiveZeros_holds : BoundedOrderPrimitiveZeros := fun p _ h Y δ D d => by
  have z {f : padicIntMvPowerSeries p h} := (iwasawaAlgebraBasics_holds p h).2.2.1 f
  have fb (u v : Pt p h) (t : Tq v) : IsTorsionPointOnFlat u ⊥ v := ⟨t, by simp +contextual [groupElement_zero]⟩
  refine ⟨fun o => induction_on_flats (fun A => ∃ d, ∀ v ∈ A, ¬ HasOrderAlong δ D ⊥ v d) (by simp) (fun A B C ⟨i, a⟩ ⟨j, b⟩ l => ⟨i + j, fun v m q => (l m).elim (a v · fun l y r s => q l y r (by omega)) (b v · fun l y r s => q l y r (by omega))⟩) fun B ev s t => ?_, fun w o => ?_⟩
  · obtain ⟨y, n⟩ := Function.ne_iff.1 o
    obtain ⟨v, a, b⟩ := by simpa only [not_forall] using mt z n
    obtain ⟨l, -, c⟩ := (exists_flat_nonvanishing d saturated_bot₂ t (fb _ v a) b).1
    exact (exists_flat_nonvanishing d s t ⟨t, fun _ _ => rfl⟩ c).2.imp fun S => .imp_right fun q => ⟨_, fun v m r => q v m.1 m.2 (r l y (by simp) l.length.lt_succ_self)⟩
  have a v (f : IsTorsionPointOnFlat w.2 w.1 v) : v ∘ δ = 0 := funext fun y => by_contra fun n => (exists_flat_nonvanishing d o.1 o.2.1 f n).2.elim fun S q => (o.2.2 S q.1).elim fun u r => q.2 u r.2.1 r.2.2 (congrFun r.1 y)
  refine ⟨a, fun v => by_contra fun n => ?_⟩
  obtain ⟨b, q⟩ := finrank_le_one_iff.1 (show finrank ℤ_[p] w.1 ≤ 1 by omega)
  have e : ℤ_[p] ∙ b.1 = w.1 := ((Submodule.span_singleton_le_iff_mem ..).2 b.2).antisymm fun x m => Submodule.mem_span_singleton.2 ((q ⟨x, m⟩).imp fun _ => congrArg Subtype.val)
  by_cases r : b.1 = 0
  · exact not_isUnit_zero (v 0 fun y => zero_dvd_iff.2 (z fun u t => congrFun (a u (by rw [← e, r, Submodule.span_zero_singleton]; exact fb _ u t)) y))
  exact (wp_of iwasawaAlgebraBasics_holds p h w.2 b o.2.1 (by rw [e]; exact o.1) r).elim fun P s => s.1 (v P fun y => s.2 _ fun u f => congrFun (a u (e ▸ f)) y)
variable {G : Type} [Group G] [TopologicalSpace G] {W : GermWeightData p G} {g : G →* (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin h → ℤ_[p]} {σ : G →* RingAut (padicIntMvPowerSeries p h)}
theorem GermWeightData.mul {v w f f'} (a : f ∈ W.C v) (b : f' ∈ W.C w) : (fun e => f e * f' e) ∈ W.C (v + w) := (W.ok.2.1 v w f a).1 f' b
theorem GermWeightData.cg {v f f'} (a : f ∈ W.C v) (b : f =ᶠ[nhds 1] f') : f' ∈ W.C v := (W.ok.2.1 v 0 f a).2 f' b
theorem GermWeightData.sum {I : Type} [Fintype I] {v} {f : I → G → ℂ_[p]} (a : ∀ i, f i ∈ W.C v) : (fun e => ∑ i, f i e) ∈ W.C v := Finset.sum_fn univ f ▸ sum_mem fun i _ => a i
theorem GermWeightData.sm {v f} (c : ℂ_[p]) (a : f ∈ W.C v) : (fun e => c * f e) ∈ W.C v := (W.C v).smul_mem c a
theorem GermWeightData.uq {v w} (θ : G →* ℂ_[p]) (a : ⇑θ ∈ W.C v) (b : ⇑θ ∈ W.C w) : v = w := let ⟨_, _, _, n, _, q⟩ := W.ok.2.2; Int.cast_injective (mul_right_cancel₀ n ((q v θ a).symm.trans (q w θ b)))
theorem tensor_sum_mem_weight_sum {S : Type} [Fintype S] (m : ℕ) : ∀ (A : Fin m → G → Matrix S S ℂ_[p]) (w : Fin m → ℤ) (f : (Fin m → S) → ℂ_[p]) (V : Fin m → Submodule ℂ_[p] (S → ℂ_[p])),
    (∀ j, (∀ v ∈ V j, ∀ s, (fun e => (A j e *ᵥ v) s) ∈ W.C (w j)) ∧ ∀ y, (fun s => f (Function.update y j s)) ∈ V j) → ∀ y : Fin m → S, (fun e => ∑ z : Fin m → S, (∏ j, A j e (y j) (z j)) * f z) ∈ W.C (∑ j, w j) := by
  induction' m with m i <;> intro A w f V H y
  · simpa using GermWeightData.sm _ W.ok.1
  obtain ⟨π, q⟩ := (V 0).subtype.exists_leftInverse_of_injective (V 0).ker_subtype
  have r z s : f (Fin.cons s z) = ∑ t, f (Fin.cons t z) * (π fun j => if t = j then 1 else 0).1 s := by
    have := congrArg (·.1 s) ((LinearMap.congr_fun q ⟨_, (H 0).2 (Fin.cons s z)⟩).symm.trans (π.pi_apply_eq_sum_univ _))
    simpa using this
  rw [Fin.sum_univ_succ]
  convert GermWeightData.sum fun t => GermWeightData.mul ((H 0).1 _ (π fun j => if t = j then 1 else 0).2 (y 0)) (i (A ·.succ) (w ·.succ) (f <| Fin.cons t ·) (V ·.succ) (fun j => ⟨(H _).1, fun z => by simpa only [Fin.cons_update] using (H _).2 _⟩) (y ·.succ)) using 2 with e
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.mulVec, dotProduct, sum_mul_sum, Fin.prod_univ_succ]
  refine (sum_congr rfl fun s _ => (sum_congr rfl fun z _ => ?_).trans sum_comm).trans sum_comm
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  exact (congrArg _ (r z s)).trans ((mul_sum ..).trans (sum_congr rfl fun t _ => by ring))
theorem weightSpace_holds : GermWeightsAdditive := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => tensor_sum_mem_weight_sum
variable (a : IsWeightOneDiscAction W g σ)
include a
theorem IsWeightOneDiscAction.lv {n} (l : IsPointOfLevel ev n) (e) : IsPointOfLevel (h := h) (ev.comp (σ e)) n := ⟨l.1.comp ((a 0).2.2 e).1, fun b => (congrArg (ev · ^ _) ((a b).2.2 e).2).trans (l.2 _)⟩
theorem IsWeightOneDiscAction.nr (t : Tq ev) : ∀ᶠ e in nhds 1, ev.comp (σ e) = ev := t.elim fun n l => (eventually_all.2 fun i => eventually_all.2 fun j => ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ n).comp_continuous ((continuous_apply j).comp (a (Pi.single i 1)).1)).eventually_eq 1).mono fun e q =>
  IR.continuous_eval_mvPowerSeries_ext (a.lv l e).1 l.1 fun i => by
    have := (congrArg ev ((a _).2.2 e).2).trans (ev_th_eq_of_pow_dvd_sub (b := Pi.single i 1) l fun j => Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow n).le (RingHom.sub_mem_ker_iff _ |>.2 (by simpa using q i j))))
    rw [groupElement_single_eq_one_add_X] at this; simpa using this
omit a in
theorem fs_holds : StableSetFlatsStable := fun p _ h G _ _ _ W g σ _ a _ Z w z d mx => by
  have t e w (d : IsDenseInFlat Z w) : IsDenseInFlat Z (w.1.comap (g e).toLinearMap, w.2.comp (σ e)) := ⟨fun b m => d.1 _ (by simpa using m), d.2.1.imp fun n l => a.lv l e, fun S s => (d.2.2 (S.image (g e)) (forall_mem_image.2 s)).elim fun v q =>
    ⟨_, z e v q.1, ⟨q.2.1.1.imp fun n l => a.lv l e, fun b m => by simpa [((a b).2.2 e).2] using q.2.1.2 _ m⟩, fun b m => by simpa [((a b).2.2 e).2] using q.2.2 _ (mem_image_of_mem _ m)⟩⟩
  obtain ⟨S, -, c, r⟩ := flatsOfSet_holds p h Z
  let H : Subgroup G := ⟨⟨⟨{e | ∀ b, g e b ∈ w.1 ↔ b ∈ w.1}, fun u v b => by rw [map_mul]; exact (u _).trans (v b)⟩, by simp⟩, fun u b => (u _).symm.trans (by simp)⟩
  choose u u1 u2 u3 using fun e => c _ (t e w d)
  have q e b : b ∈ w.1 ↔ g e⁻¹ b ∈ (u e).1 := (SetLike.ext_iff.1 (mx _ (t e⁻¹ _ (r _ (u1 e)).1) (fun b m => by simpa using u2 e m) ⟨d.2.1, fun b m => by simpa [((a _).2.2 _).2, -map_inv, ← LinearEquiv.mul_apply, ← map_mul] using (u3 e).2 _ m⟩) b).symm
  have : Finite (G ⧸ H) := .of_injective (fun x => (⟨_, u1 x.out⁻¹⟩ : S)) fun x y o => by
    rw [← x.out_eq, ← y.out_eq]; exact QuotientGroup.eq.2 fun b => by rw [q x.out⁻¹, q y.out⁻¹ b, show u _ = u _ from congrArg Subtype.val o]; simp
  have := H.finiteIndex_of_finite_quotient
  have cl : IsClosed (w.1 : Set (Fin h → ℤ_[p])) := (w.1.isCompact_of_fg (IsNoetherian.noetherian _)).isClosed
  have o := H.isOpen_of_isClosed_of_finiteIndex (by
    rw [show (H : Set G) = ⋂ b ∈ w.1, (g · b) ⁻¹' w.1 ∩ (g ·⁻¹ b) ⁻¹' w.1 from Set.ext fun e => .symm (Set.mem_iInter₂.trans ⟨fun k b => ⟨fun m => by simpa using (k _ m).2, fun m => (k b m).1⟩, fun k b m => ⟨(k b).2 m, (H.inv_mem k b).2 m⟩⟩)]
    exact isClosed_biInter fun b _ => (cl.preimage (a b).1).inter (cl.preimage ((a b).1.comp continuous_inv)))
  let K : Subgroup G := ⟨⟨⟨{e | ∀ f, w.2 (σ e f) = w.2 f}, fun u v b => by rw [map_mul]; exact (u _).trans (v b)⟩, by simp⟩, fun u b => (u _).symm.trans (by simp)⟩
  exact ⟨⟨H ⊓ K, o.inter (K.isOpen_of_mem_nhds ((a.nr d.2.1).mono fun _ => DFunLike.congr_fun))⟩, fun e m => ⟨RingHom.ext m.2, fun b => (m.1 b).2⟩⟩
end ProPGrothendieck.MonodromyTensorLemmas.D
