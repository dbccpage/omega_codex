import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Slices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Transfer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Sections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.UniversalCharacter

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Matrix Submodule Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {U V I : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]
theorem continuous_of_forall_continuous_vl_comp {X : Type} [TopologicalSpace X] {s : X → Br p V} (h : ∀ Ψ, Continuous (vl Ψ ∘ s)) : Continuous s := continuous_induced_rng.2 (continuous_pi h)
theorem zc_eq_zs_of_monoidHom (θ : U →* Br p V) : ContinuousTwistedCocycles θ = CocycleSectionsAlongFamily θ := Submodule.ext fun s => ⟨fun m => subset_span fun Ψ => mem_Zc_iff_continuous_cocycle.2 ⟨(continuous_boundedFunctionRing_value Ψ).comp (mem_Zc_iff_continuous_cocycle.1 m).1, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩,
  fun m => mem_Zc_iff_continuous_cocycle.2 ⟨continuous_of_forall_continuous_vl_comp fun Ψ => (mem_Zc_iff_continuous_cocycle.1 (vl_comp_mem_cocycles Ψ m)).1, fun u v => boundedFunctionRing_ext fun Ψ => by simpa using (mem_Zc_iff_continuous_cocycle.1 (vl_comp_mem_cocycles Ψ m)).2 u v⟩⟩
theorem mem_zr_of_forall_vl_comp_mem {S : Type} [Fintype S] {ρ : U → Matrix S S (Br p V)} {b : U → S → Br p V} (h : ∀ Ψ, (vl Ψ ∘ b ·) ∈ MatrixCocycles₃ (pv (vl Ψ) ρ)) : b ∈ MatrixCocycles₃ ρ :=
  mem_matrixCocycles_iff.2 ⟨continuous_pi fun T => continuous_of_forall_continuous_vl_comp fun Ψ => (continuous_apply T).comp (mem_matrixCocycles_iff.1 (h Ψ)).1, fun x y => funext fun T => boundedFunctionRing_ext fun Ψ => by
    simpa [RingHom.map_mulVec] using congrFun ((mem_matrixCocycles_iff.1 (h Ψ)).2 x y) T⟩
omit [TopologicalSpace U] in
theorem prod_map_mulSingle_eq_map_ite (Ψ : (I → U) →* ℂ_[p]) (T : Finset I) (y : U) : ∏ i ∈ T, Ψ (Pi.mulSingle i y) = Ψ fun i => if i ∈ T then y else 1 := by
  induction T using Finset.induction_on with
  | empty => exact Ψ.map_one.symm.trans (congrArg Ψ (funext fun _ => by simp))
  | insert a T n ih =>
    rw [Finset.prod_insert n, ih, ← map_mul]
    congr 1
    ext i
    by_cases e : i = a <;> simp [e, n]
variable [Fintype I]
theorem zv_iff_comp_val_mem_zr_of_eq_one {χ : I → Pt p U} {g : I → U → ℂ_[p]} {ω : Pt p U} (h : ∀ x, ω x = 1) {b} : IsTensorCocycle χ g ω b ↔ (b · ∘ Subtype.val) ∈ MatrixCocycles₃ (mt (χ ·) g Finset.univ) := by
  have k x a (T : (Finset.univ : Finset (Finset I))) : (mt (χ ·) g Finset.univ x *ᵥ a ∘ Subtype.val) T = tv χ g ω x a T := by
    simp only [tv, mt, mulVec, dotProduct, of_apply, h, one_mul, Function.comp]
    rw [Finset.sum_coe_sort Finset.univ fun J => (if J ⊆ T.1 then (∏ i ∈ J, χ i x) * ∏ i ∈ T.1 \ J, g i x else 0) * a J, ← Finset.sum_subset (Finset.subset_univ T.1.powerset) fun J _ n => by rw [if_neg fun o => n (Finset.mem_powerset.2 o), zero_mul]]
    exact Finset.sum_congr rfl fun J m => by rw [if_pos (Finset.mem_powerset.1 m)]
  rw [mem_matrixCocycles_iff]
  exact and_congr ⟨fun c => continuous_pi fun T => (continuous_apply T.1).comp c, fun c => continuous_pi fun T => by exact (continuous_apply (⟨T, Finset.mem_univ T⟩ : (Finset.univ : Finset (Finset I)))).comp c⟩
    (forall₂_congr fun x y => ⟨fun e => funext fun T => by simp [k, e], fun e => funext fun T => by simpa [k] using congrFun e ⟨T, Finset.mem_univ T⟩⟩)
theorem vk_mt_Icc_of_sum_mulVec_eq_zero_iff {J : Type} [Fintype J] {x : J → U} {θ : I → U →* Br p V} {g g' : I → U → Br p V} {i : I} {S : Finset I} (e : ∀ j, g' j = if j ∈ S.erase i then g j else 0)
    (α : U → J → Matrix (Finset I) (Finset I) (Br p V)) (δ : J → Matrix (Finset I) (Finset I) (Br p V)) (H : ∀ Ψ Z, Z = IsTensorCocycle (fun i => (vl Ψ).toMonoidHom.comp (θ i)) (fun i => vl Ψ ∘ g' i) ((vl Ψ).toMonoidHom.comp 1) →
    (∀ b, Z b → ∀ y, b y = ∑ j, ((α y j).map (vl Ψ)).mulVec (b (x j))) ∧ ∀ w : _ → Finset I → ℂ_[p], ∑ j, ((δ j).map (vl Ψ)).mulVec (w j) = 0 ↔ ∃ b, Z b ∧ b ∘ x = w) : HasCocycleRelationMatrix vl (mt (θ ·) g (Finset.Icc {i} S)) x := by
  rw [mt_congr₂ (χ' := (θ ·)) (g' := g') fun T t => ⟨fun _ _ => rfl, fun J m j n => by
    rw [e, if_pos (Finset.mem_erase.2 ⟨fun z : j = i => (Finset.mem_sdiff.1 n).2 (z ▸ Finset.singleton_subset_iff.1 (Finset.mem_Icc.1 m).1), (Finset.mem_Icc.1 t).2 (Finset.mem_sdiff.1 n).1⟩)]⟩]
  generalize hD : Finset.Icc {i} S = D
  have mD T : T ∈ D ↔ i ∈ T ∧ T ⊆ S := by simp [← hD]
  have z Ψ j (n : j ∉ S.erase i) : vl Ψ ∘ g' j = 0 := by rw [e, if_neg n]; ext; simp
  have pe Ψ D : pv (vl Ψ) (mt (θ ·) g' D) = mt (fun i => (vl Ψ).toMonoidHom.comp (θ i)) (fun i => vl Ψ ∘ g' i) D := funext fun y => mt_map_ringHom (vl Ψ) y
  replace H := fun Ψ => H Ψ _ (funext fun b => propext (zv_iff_comp_val_mem_zr_of_eq_one fun _ => map_one (vl Ψ)).symm)
  have q {C : Type} [CommRing C] (m : J → Matrix (Finset I) (Finset I) C) (w : J × D → C) : (of fun K (q : J × D) => m q.1 K q.2) *ᵥ w = ∑ j, m j *ᵥ fun T => if h : T ∈ D then w (j, ⟨T, h⟩) else 0 := funext fun K => by
    simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ D) fun T _ n => by rw [dif_neg n, mul_zero], ← Finset.sum_coe_sort D]
    simp
  refine ⟨_, of fun K q => δ q.1 K q.2, fun w hw => ?_, fun Ψ b m => ?_⟩
  · choose b b1 b2 using fun Ψ => ((H Ψ).2 fun j T => if h : T ∈ D then vl Ψ (w (j, ⟨T, h⟩)) else 0).1 ((q (fun j => (δ j).map (vl Ψ)) (vl Ψ ∘ w)).symm.trans (funext fun K =>
      (RingHom.map_mulVec (vl Ψ) (of fun K (q : J × D) => δ q.1 K q.2) w K).symm.trans ((congrArg (vl Ψ) (congrFun hw K)).trans (map_zero _))))
    have k Ψ y (T : D) : vl Ψ (((of fun K (q : J × D) => α y q.1 K q.2) *ᵥ w) T) = b Ψ y T := by
      rw [(H Ψ).1 _ (b1 Ψ) y, RingHom.map_mulVec]
      exact congrFun ((q (fun j => (α y j).map (vl Ψ)) (vl Ψ ∘ w)).trans (Finset.sum_congr rfl fun j _ => congrArg _ (congrFun (b2 Ψ) j).symm)) T
    refine ⟨fun y T => ((of fun K (q : J × D) => α y q.1 K q.2) *ᵥ w) T, mem_zr_of_forall_vl_comp_mem fun Ψ => ?_, funext fun q => boundedFunctionRing_ext fun Ψ => (k Ψ _ _).trans ((congrFun (congrFun (b2 Ψ) q.1) q.2).trans (dif_pos q.2.2))⟩
    rw [pe]
    convert linearMap_comp_mem_matrixCocycles (tr Finset.univ D) (truncation_mulVec_comm fun T t J _ s => (em (J ∈ D)).imp (by simp [·]) fun n => ⟨i, Finset.mem_sdiff.2 ⟨((mD T).1 t).1, fun o => n ((mD J).2 ⟨o, s.trans ((mD T).1 t).2⟩)⟩, z Ψ i (by simp)⟩) (b1 Ψ) using 1
    ext y T
    simp [tr_a, k]
  · rw [pe] at m
    refine (q (fun j => (δ j).map (vl Ψ)) _).trans (((H Ψ).2 _).2 ⟨fun y T => if h : T ∈ D then b y ⟨T, h⟩ else 0, ?_, rfl⟩)
    convert linearMap_comp_mem_matrixCocycles (tr D Finset.univ) (truncation_mulVec_comm fun T _ J t s => (em (T ∈ D)).imp (by simp [·]) fun n => (Finset.not_subset.1 fun o => n ((mD T).2 ⟨s ((mD J).1 t).1, o⟩)).imp fun j o =>
      ⟨Finset.mem_sdiff.2 ⟨o.1, fun r => o.2 (((mD J).1 t).2 r)⟩, z Ψ j (by simp [o.2])⟩) m using 1
    ext y T
    rw [Function.comp, Function.comp, tr_a]
    by_cases o : T.1 ∈ D
    · rw [dif_pos o]; exact dif_pos o
    · rw [dif_neg o]; exact dif_neg o
set_option maxHeartbeats 800000 in
theorem aux_of_tensorExtensionFoxMatrices : SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ DeepGroupProperties ∧ BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist → TensorExtensionFoxMatrices → OpenLayersHaveFamiliesOnPowers := by
  rintro ⟨kz, -⟩ vk p _ Q _ _ _ _ _ _ g a b G p2 hQ h3 h4 h5 U o
  obtain ⟨f1, f2, f3⟩ := kf_holds p Q g a b G p2 hQ h3 h4 h5 U U o o
  refine ⟨f1, f2, fun I _ => ⟨f3 I, ?_⟩⟩
  obtain ⟨h, x, ω, u⟩ := universalStatement_holds p Q g a b G p2 hQ h3 h4 h5 U o
  have := f1.1
  obtain ⟨_, ⟨_, _⟩, -⟩ := boundedRingNoetherianFactorial_holds p U f1
  obtain ⟨_, ⟨_, _⟩, gp, -, -, mp⟩ := boundedRingNoetherianFactorial_holds p _ (f3 I)
  have c1 : (1 : Pt p U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  have cs (i : I) : Continuous (MonoidHom.mulSingle (fun _ : I => U) i) := continuous_mulSingle (A := fun _ : I => U) i
  have cj (T : Finset I) : Continuous fun (y : U) i => if i ∈ T then y else 1 := continuous_pi fun i => .if_const _ continuous_id continuous_const
  have ft (T : Finset I) Ψ y : vl Ψ ((∏ i ∈ T, th p U i) y) = Ψ.1 (fun i => if i ∈ T then y else 1) * (1 : Pt p U) y := by
    rw [MonoidHom.finsetProd_apply, map_prod, ← prod_map_mulSingle_eq_map_ite]; exact (mul_one _).symm
  have fi (i : I) : ∃ (j : U → I → U) (ζ : Pt p U), Continuous j ∧ ζ ∈ FiniteOrderCharacters₂ p U ∧ ∀ Ψ y, vl Ψ (th p U i y) = Ψ.1 (j y) * ζ y := ⟨_, 1, cs i, c1, fun _ _ => (mul_one _).symm⟩
  replace kz := kz p Q g a b G p2 hQ h3 h4 h5 U h x ω _ u (f3 I)
  have rq T (n : T ≠ ∅) : IsRegularInEveryOrder (⇑(∏ i ∈ T, th p U (i : I)) ∘ x - 1) := (Finset.nonempty_iff_ne_empty.2 n).elim fun i m =>
    characterFamilyRegularity_of boundedRingNoetherianFactorial_holds p Q g a b G p2 hQ h3 h4 h5 U h x ω _ u (f3 I) _ _ (Pi.evalMonoidHom _ i) 1 c1 (cj T) (continuous_apply i) (fun y => if_pos m) (ft T)
  refine ⟨h, x, fun i Ψ n => ?_, fun T n z m Ψ e => ?_, fun Y s i W hW => ?_, fun g z => ⟨fun D n c => ?_, fun i S => ?_⟩⟩
  · rw [zc_eq_zs_of_monoidHom]; exact (((kz _ (fi i)).2.2 Ψ _ rfl).2.1 n).1.le
  · obtain ⟨z1, z2, -⟩ := kz _ ⟨_, 1, cj T, c1, ft T⟩
    rw [zc_eq_zs_of_monoidHom] at m
    obtain ⟨M, -, hM⟩ := (koszulExactAtEnds_holds _ _ _ (rq T n)).1 (Sum.elim (z ∘ x ∘ .inr) (-z ∘ x ∘ .inl)) (by simpa [mu, sub_eq_add_neg, Finset.sum_add_distrib] using (z1 _).2 ⟨z, m, rfl⟩)
    have e' y : vl Ψ ((∏ i ∈ T, th p U i) y) = 1 := by
      rw [MonoidHom.finsetProd_apply, map_prod]; exact (MonoidHom.finsetProd_apply _ _ _).symm.trans (DFunLike.congr_fun e y)
    have k j : vl Ψ (Sum.elim (z ∘ x ∘ .inr) (-z ∘ x ∘ .inl) j) = 0 := by
      rw [hM, mulVec, dotProduct, map_sum]
      exact Finset.sum_eq_zero fun l _ => by rw [map_mul, Pi.sub_apply, map_sub, Function.comp, e']; simp
    have k' j : vl Ψ (z (x j)) = 0 := by
      cases j with
      | inl j => simpa using k (.inr j)
      | inr j => exact k (.inl j)
    exact funext fun y => ((z2 y).choose_spec.2 Ψ _ (vl_comp_mem_cocycles Ψ m)).trans (by simp [k'])
  · have v (Ψ : ContinuousCharacterPoint p U) : Y Ψ.1 = vs (vl Ψ) (sc Y) := (congrFun s _).symm.trans (sat_eq_vs_sc (fun _ _ => s ▸ le_sup_left) Ψ)
    let P (Ψ : ContinuousCharacterPoint p (I → U)) : ContinuousCharacterPoint p U := ⟨co Ψ.1 i, Ψ.2.comp (cs i)⟩
    have tr := mp U (MonoidHom.mulSingle (fun _ : I => U) i) (co · i) 1 c1 (cs i) fun _ _ => (mul_one _).symm
    choose ι hι using fun f : Br p U => show ∃ f' : Br p (I → U), ∀ Ψ, vl Ψ f' = vl (P Ψ) f from let ⟨φ, m, k⟩ := exists_boundedFunction_eq_value f; ⟨bq (tr φ m), fun Ψ => k (P Ψ)⟩
    have le : W ≤ CocycleSectionsAlongFamily (th p U i) := hW ▸ span_mono fun s m Ψ => ((v (P Ψ)).trans_le (valueSpan_le fun s m => mem_zs_uc_iff.1 (mem_sc_iff.1 m).1 _)) (m Ψ)
    have : Module.Finite _ W := finite_of_comp_eq_zero_imp x fun s m e => funext fun y => boundedFunctionRing_ext fun Ψ => (((kz _ (fi i)).2.1 y).choose_spec.2 Ψ _ (vl_comp_mem_cocycles Ψ (le m))).trans (by simp [show ∀ i, s (x i) = 0 from congrFun e])
    have e Ψ : vs (vl Ψ) W = Y (co Ψ.1 i) := by
      refine le_antisymm (by rw [hW, FamilySectionsAlong, valueSpan_span]; exact span_le.2 (Set.forall_mem_image.2 fun s m => m Ψ)) ((v (P Ψ)).trans_le (valueSpan_le fun s m => ?_))
      have k Ψ : vl Ψ ∘ ι ∘ s = vl (P Ψ) ∘ s := funext fun y => hι _ _
      rw [← k, hW]
      exact comp_mem_valueSpan _ (subset_span fun Ψ => (k Ψ).symm ▸ (v (P Ψ)).ge (comp_mem_valueSpan _ m))
    refine ⟨this, fun Ψ => ⟨e Ψ, fun t => ?_⟩⟩
    obtain ⟨d, n, k⟩ := finrank_valueSpan_eq_off_hypersurface (C := ℂ_[p]) (f := 0) (by rw [Ideal.span_singleton_zero]; exact Ideal.isPrime_bot) W (.inl rfl)
    obtain ⟨ψ, -, c, r, s⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain (holdsOffThinSet_pullback tr (fun _ c => c.comp (cs i)) (fun ψ c => ⟨ψ.comp (Pi.evalMonoidHom _ i), c.comp (continuous_apply i), MonoidHom.ext fun y => by simp⟩) t) (th_vl_ne_zero (a := d) (fun z => n (z ▸ dvd_rfl))))
    rw [← k _ (s c), e, r]
  · exact ⟨Rp_mt_of_cocycles (fun i => continuous_of_forall_continuous_vl_comp fun Ψ => Ψ.2.comp (cs i)) z c, mt_triangular n, mt_diagonal, fun T => rq T.1 fun e => n (e ▸ T.2), by have := u.2.1.1; simp; omega, (ub_of_uv hQ u).2.2.2.2.2, gp, continuous_boundedFunctionRing_value, fun _ _ => boundedFunctionRing_ext⟩
  · obtain ⟨α, δ, H⟩ := vk p Q _ a b G p2 hQ h3 h4 h5 U h x ω _ u (f3 I) I (th p U) 1 (fun j => if j ∈ S.erase i then g j else 0) (fun j => ⟨fi j, by
      rw [← zc_eq_zs_of_monoidHom]; split_ifs; exacts [z j, zero_mem _]⟩) ⟨1, 1, continuous_const, c1, fun Ψ y => by simp⟩
    exact vk_mt_Icc_of_sum_mulVec_eq_zero_iff (fun _ => rfl) α δ H
end ProPGrothendieck.VirtuallySolubleAction
