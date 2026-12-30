import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacterFamily

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule TensorProduct Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {U R X : Type} [Group U] [TopologicalSpace U] [CommRing R] {h : ℕ} {ev : X → R →+* ℂ_[p]} {x : Fin h ⊕ Fin h → U} {Ψ₀ : X}
set_option maxHeartbeats 800000 in
theorem le_at_point_of_generic [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R] (h2 : 2 ≤ h) {ω₁ ω₂ ω₃ : X → ContinuousCharacterPoint p U} {θ₁ θ₂ θ₃ : U →* R} (F₁ : isCharacterFamily ev x ω₁ θ₁) (F₂ : isCharacterFamily ev x ω₂ θ₂) (F₃ : isCharacterFamily ev x ω₃ θ₃) (i₀ : Function.Injective (ev Ψ₀))
    (m : ∀ Ψ, (ω₁ Ψ).1 * (ω₂ Ψ).1 = (ω₃ Ψ).1) (zc : ∀ (Φ : ContinuousCharacterPoint p U) w, mu (Φ.1 ∘ x - 1) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles Φ.1, c ∘ x = w) (q : IsRegularInEveryOrder (θ₁ ∘ x - 1))
    (k1 : ∀ y, ∃ α, (∀ Ψ, ∀ b ∈ ContinuousTwistedCocycles (ω₃ Ψ).1, b y = ev Ψ ∘ α ⬝ᵥ b ∘ x) ∧ ∀ s t b, isCocycleFamily ev ω₁ s → isCocycleFamily ev ω₂ t → IsCupProductPrimitive₂ (ω₁ Ψ₀).1 (ω₂ Ψ₀).1 (ev Ψ₀ ∘ s) (ev Ψ₀ ∘ t) b → ∃ r, b y = ev Ψ₀ ∘ α ⬝ᵥ b ∘ x + ev Ψ₀ r)
    (k2 : ∀ s t b, isCocycleFamily ev ω₁ s → isCocycleFamily ev ω₂ t → IsCupProductPrimitive₂ (ω₁ Ψ₀).1 (ω₂ Ψ₀).1 (ev Ψ₀ ∘ s) (ev Ψ₀ ∘ t) b → ∃ r, mu ((ω₃ Ψ₀).1 ∘ x - 1) (b ∘ x) = ev Ψ₀ r)
    {I I' : Fa p U} (sI : sat I = I) (sI' : sat I' = I') {N : Set (U → U)} (sZ : ∀ Φ : ContinuousCharacterPoint p U, IsStableCocycleSubmodule N Φ.1 (ContinuousTwistedCocycles Φ.1) ∧ IsStableCocycleSubmodule N Φ.1 (TwistedCoboundaries Φ.1) ∧ IsStableCocycleSubmodule N Φ.1 (I Φ.1) ∧ IsStableCocycleSubmodule N Φ.1 (I' Φ.1))
    (sq : HasInvariantPrimitives N (ω₁ Ψ₀).1 (ω₂ Ψ₀).1 (ContinuousTwistedCocycles (ω₁ Ψ₀).1) (TwistedCoboundaries (ω₂ Ψ₀).1) (I (ω₂ Ψ₀).1) (I' (ω₃ Ψ₀).1)) {P : X} (p1 : (ω₁ P).1 = 1) (p3 : ω₃ P = ω₂ P) (pi : Function.Injective (vl (ω₂ P)))
    (uq : ∀ f, Prime f → ev P f = 0 → ∃ Ψ, (∀ r, ev Ψ r = 0 ↔ f ∣ r) ∧ (Function.Injective (vl (ω₂ Ψ)) → ∀ A, IsStableCocycleSubmodule N (ω₁ Ψ).1 A → HasUniqueSplitting N (ω₁ Ψ).1 (ω₂ Ψ).1 A (TwistedCoboundaries (ω₂ Ψ).1) (I (ω₂ Ψ).1) (I' (ω₃ Ψ).1))) : I (ω₂ P).1 ≤ I' (ω₂ P).1 := by
  obtain ⟨S, hS⟩ := sq
  rw [m] at hS
  have b : ∀ {ω θ}, isCharacterFamily ev x ω θ → ∀ Ψ, ev Ψ ∘ (⇑θ - 1) = ⇑(ω Ψ).1 - 1 := fun F Ψ => funext fun y => by simp [F.1]
  let a₀ : cocycleFamiliesOver ev ω₁ Ψ₀ ⊤ := ⟨⇑θ₁ - 1, fun Ψ => b F₁ Ψ ▸ coboundaries_le_cocycles_val _ (sub_one_mem_coboundaries _), trivial⟩
  let w₀ : cocycleFamiliesOver ev ω₂ Ψ₀ (I (ω₂ Ψ₀).1) := ⟨⇑θ₂ - 1, fun Ψ => b F₂ Ψ ▸ coboundaries_le_cocycles_val _ (sub_one_mem_coboundaries _), b F₂ Ψ₀ ▸ (sZ _).2.2.1.1 (sub_one_mem_coboundaries _)⟩
  have em : ∀ Ψ w, ev Ψ ∘ symplecticRotation₂ (θ₃ ∘ x - 1) ⬝ᵥ w = mu ((ω₃ Ψ).1 ∘ x - 1) w := fun Ψ w => (rotation_dotProduct_eq_mu _ _ _).trans (congrArg (mu · w) (congrArg (· ∘ x) (b F₃ Ψ)))
  let l₀ : annihilatingForms ev x Ψ₀ (I' (ω₃ Ψ₀).1) := ⟨_, fun c o => (em _ _).trans ((zc _ _).2 ⟨c, (sZ _).2.2.2.2.1 o, rfl⟩)⟩
  have n1 : (ω₁ Ψ₀).1 ≠ 1 := fun o => by
    have := q ∅ (.inl ⟨0, by omega⟩) (by simp) 1 (by simpa [sub_eq_zero] using i₀ (by rw [F₁.1, o, map_one]; rfl))
    simp at this
  choose α α1 α2 using k1
  have lk : ∀ (k : U → U) (l : _ → R) Ψ w, ev Ψ ∘ (l ᵥ* of fun i => α (k (x i))) ⬝ᵥ w = ev Ψ ∘ l ⬝ᵥ fun i => ev Ψ ∘ α (k (x i)) ⬝ᵥ w := fun k l Ψ w => by
    rw [show ev Ψ ∘ (l ᵥ* of fun i => α (k (x i))) = _ from funext (RingHom.map_vecMul _ _ _), ← dotProduct_mulVec]; rfl
  have := Module.Finite.of_injective _ (funLeft_comp_subtype_injective (T := ⊤) F₁ i₀)
  have := Module.Finite.of_injective _ (funLeft_comp_subtype_injective (T := I (ω₂ Ψ₀).1) F₂ i₀)
  obtain ⟨t, t1, t2⟩ := exists_semilinear_tensor_functional (ev Ψ₀) (cocycleFamiliesOver ev ω₁ Ψ₀ ⊤) (cocycleFamiliesOver ev ω₂ Ψ₀ (I (ω₂ Ψ₀).1)) (annihilatingForms ev x Ψ₀ (I' (ω₃ Ψ₀).1)) S x
  have f1 : ∀ w l, t (a₀ ⊗ₜ w ⊗ₜ l) = ev Ψ₀ (-(l.1 ⬝ᵥ w.1 ∘ x)) := fun w l => by
    rw [t2, map_neg, ← comp_dotProduct_comp_eq_map, eq_neg_iff_add_eq_zero, ← dotProduct_add]
    exact (l.2 _ ((sZ _).2.2.2.1 ((hS _ (a₀.2.1 Ψ₀) _ w.2.2).2.1 (b F₁ Ψ₀) n1)) :)
  obtain ⟨d, g, d0, hg⟩ := exists_linearMap_eq_mul_of_no_pole (e := ev P) i₀ t t1 fun f pf z g hg => by
    obtain ⟨Ψ, hk, u⟩ := uq f pf z
    have gi : ∀ {ω θ}, isCharacterFamily ev x ω θ → ω P = ω₂ P → Function.Injective (vl (ω Ψ)) := fun F o => (injective_iff_map_eq_zero _).2 fun r v => by
      obtain ⟨r', a⟩ := F.2.1 r
      obtain ⟨c, rfl⟩ := (hk _).1 ((a Ψ).trans v)
      exact (map_eq_zero_iff _ pi).1 (by rw [← o, ← a, map_mul, z, zero_mul])
    have an := fun c => mem_iff_forall_annihilatingForms F₃ i₀ sI' (gi F₃ p3) (c := c)
    obtain ⟨B, hB⟩ := exists_bilinear_dotProduct_eq_tmul hk _ _ _ (cocycleFamiliesOver_saturated F₁ i₀ pf.ne_zero) (cocycleFamiliesOver_saturated F₂ i₀ pf.ne_zero) (annihilatingForms_saturated i₀ pf.ne_zero) g
    replace hB : ∀ s t l, ev Ψ ∘ l.1 ⬝ᵥ B ((ev Ψ ∘ s.1) ∘ x) ((ev Ψ ∘ t.1) ∘ x) = ev Ψ (g (s ⊗ₜ t ⊗ₜ l)) := hB
    replace hg : ∀ m r, t m = ev Ψ₀ r → ev Ψ (g m) = 0 := fun m r o => (hk _).2 (hg m r o)
    obtain ⟨L, hL⟩ := exists_leftInverse_on_submodule (LinearMap.funLeft _ _ x) (ContinuousTwistedCocycles (ω₃ Ψ).1) (F₁.2.2.2 _)
    obtain ⟨π, hπ⟩ := (I' (ω₃ Ψ).1).subtype.exists_leftInverse_of_injective (ker_subtype _)
    let S₁ := (B.compl₁₂ (LinearMap.funLeft _ _ x) (LinearMap.funLeft _ _ x)).compr₂ L
    have s1 : ∀ (s : cocycleFamiliesOver ev ω₁ Ψ₀ ⊤) (w : cocycleFamiliesOver ev ω₂ Ψ₀ (I (ω₂ Ψ₀).1)), S₁ (ev Ψ ∘ s.1) (ev Ψ ∘ w.1) ∈ ContinuousTwistedCocycles (ω₃ Ψ).1 ∧ ∀ l, ev Ψ ∘ l.1 ⬝ᵥ S₁ (ev Ψ ∘ s.1) (ev Ψ ∘ w.1) ∘ x = ev Ψ (g (s ⊗ₜ w ⊗ₜ l)) := fun s w => by
      obtain ⟨r, o⟩ := k2 _ _ _ s.2.1 w.2.1 (hS _ (s.2.1 Ψ₀) _ w.2.2).1
      obtain ⟨c, c1, c2⟩ := (zc _ _).1 ((em _ _).symm.trans ((hB s w l₀).trans (hg _ r ((t2 _ _ _).trans ((em _ _).trans o)))))
      rw [show S₁ (ev Ψ ∘ s.1) (ev Ψ ∘ w.1) = c from (congrArg L c2.symm).trans (hL c c1), c2]
      exact ⟨c1, hB s w⟩
    have sD := (sZ (ω₃ Ψ)).2.2.2
    have eI := eq_span_range_cocycleFamiliesOver F₂ i₀ sI (gi F₂ rfl)
    have z1 : ∀ v ∈ TwistedCoboundaries (ω₁ Ψ).1, ∀ c ∈ I (ω₂ Ψ).1, S₁ v c ∈ I' (ω₃ Ψ).1 := fun v a c o => bilinear_mem_of_mem_span_range S₁ (s := fun _ : Unit => ev Ψ ∘ a₀.1) (fun _ w => (an _ (s1 _ w).1).2 fun l n => ((s1 _ w).2 ⟨l, n⟩).trans (hg _ _ (f1 _ _))) v
      (by rwa [Set.range_const, show ev Ψ ∘ a₀.1 = _ from b F₁ Ψ]) c (eI.le o)
    have z2 : ∀ v ∈ span ℂ_[p] (Set.range fun s : cocycleFamiliesOver ev ω₁ Ψ₀ ⊤ => ev Ψ ∘ s.1), ∀ c ∈ TwistedCoboundaries (ω₂ Ψ).1, S₁ v c ∈ I' (ω₃ Ψ).1 := fun v a c o => bilinear_mem_of_mem_span_range S₁ (t := fun _ : Unit => ev Ψ ∘ w₀.1) (fun s _ => (an _ (s1 s _).1).2 fun l n =>
      ((s1 s _).2 ⟨l, n⟩).trans (hg _ (l ⬝ᵥ (s.1 * ⇑θ₂) ∘ x) (by
        rw [t2, ← comp_dotProduct_comp_eq_map, ← sub_eq_zero, ← dotProduct_sub, show ev Ψ₀ ∘ (s.1 * ⇑θ₂) = ev Ψ₀ ∘ s.1 * ⇑(ω₂ Ψ₀).1 from funext fun y => by simp [F₂.1]]
        exact (n _ ((sZ _).2.2.2.1 ((hS _ (s.2.1 Ψ₀) _ w₀.2.2).2.2.1 (b F₂ Ψ₀))) :)))) v a c (by rwa [Set.range_const, show ev Ψ ∘ w₀.1 = _ from b F₂ Ψ])
    have z3 : ∀ k ∈ N, ∀ v ∈ span ℂ_[p] (Set.range fun s : cocycleFamiliesOver ev ω₁ Ψ₀ ⊤ => ev Ψ ∘ s.1), ∀ c ∈ I (ω₂ Ψ).1, S₁ (v ∘ k) (c ∘ k) - S₁ v c ∘ k ∈ I' (ω₃ Ψ).1 := fun k n v a c o =>
      bilinear_mem_of_mem_span_range (S₁.compl₁₂ (LinearMap.funLeft _ _ k) (LinearMap.funLeft _ _ k) - S₁.compr₂ (LinearMap.funLeft _ _ k)) (fun s w => by
        let s' : cocycleFamiliesOver ev ω₁ Ψ₀ ⊤ := ⟨s.1 ∘ k, fun Ψ => (sZ _).1.2.2 k n _ (s.2.1 Ψ), trivial⟩
        let w' : cocycleFamiliesOver ev ω₂ Ψ₀ (I (ω₂ Ψ₀).1) := ⟨w.1 ∘ k, fun Ψ => (sZ _).1.2.2 k n _ (w.2.1 Ψ), (sZ _).2.2.1.2.2 k n _ w.2.2⟩
        refine (an (S₁ (ev Ψ ∘ s'.1) (ev Ψ ∘ w'.1) - S₁ (ev Ψ ∘ s.1) (ev Ψ ∘ w.1) ∘ k) (sub_mem (s1 _ _).1 ((sZ _).1.2.2 k n _ (s1 _ _).1))).2 fun l o => ?_
        let l' : annihilatingForms ev x Ψ₀ (I' (ω₃ Ψ₀).1) := ⟨l ᵥ* of fun i => α (k (x i)), fun c a => (lk k l Ψ₀ _).trans (by
          rw [← o _ ((sZ _).2.2.2.2.2 k n c a)]; exact congrArg _ (funext fun i => (α1 _ _ c ((sZ _).2.2.2.2.1 a)).symm))⟩
        have y := hS _ (s.2.1 Ψ₀) _ w.2.2
        choose r hr using fun i => α2 (k (x i)) _ _ _ s.2.1 w.2.1 y.1
        have := hg (s' ⊗ₜ w' ⊗ₜ ⟨l, o⟩ - s ⊗ₜ w ⊗ₜ l') (l ⬝ᵥ r) (by
          rw [map_sub, t2, t2, lk, RingHom.map_dotProduct, ← sub_eq_zero, sub_sub, ← dotProduct_add, ← dotProduct_sub, ← o _ (y.2.2.2 k n).1]
          exact congrArg _ (funext fun i => congrArg (_ - ·) (hr i).symm))
        rw [map_sub, map_sub, ← (s1 _ _).2, ← (s1 _ _).2, lk, ← dotProduct_sub] at this
        exact (congrArg _ (funext fun i => congrArg (_ - ·) (α1 _ _ _ (s1 _ _).1))).trans this) v a c (eI.le o)
    have sA : IsStableCocycleSubmodule N (ω₁ Ψ).1 (span ℂ_[p] (Set.range fun s : cocycleFamiliesOver ev ω₁ Ψ₀ ⊤ => ev Ψ ∘ s.1)) := ⟨span_mono (by rintro _ rfl; exact ⟨a₀, b F₁ Ψ⟩), span_le.2 (by rintro _ ⟨s, rfl⟩; exact s.2.1 Ψ), fun k n _ a =>
      (span_le (p := comap (LinearMap.funLeft _ _ k) (span ℂ_[p] (Set.range fun s : cocycleFamiliesOver ev ω₁ Ψ₀ ⊤ => ev Ψ ∘ s.1)))).2 (by rintro _ ⟨s, rfl⟩; exact subset_span ⟨⟨s.1 ∘ k, fun Ψ => (sZ _).1.2.2 k n _ (s.2.1 Ψ), trivial⟩, rfl⟩) a⟩
    have π0 : ∀ c ∈ I' (ω₃ Ψ).1, c - π c = 0 := fun c a => sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hπ ⟨c, a⟩)).symm
    have := u (gi F₂ rfl) _ sA (S₁.compr₂ (.id - (I' (ω₃ Ψ).1).subtype ∘ₗ π)) _ (fun _ => rfl) fun v a c o => by
      rw [m]
      refine ⟨sub_mem (bilinear_mem_of_mem_span_range S₁ (fun s w => (s1 s w).1) v a c (eI.le o)) (sD.2.1 (π _).2), fun n => π0 _ (n.elim (z1 v · c o) (z2 v a c)), fun k n => ⟨?_, ?_⟩⟩
      · exact Set.mem_of_eq_of_mem (sub_sub_sub_comm _ _ _ _) (sub_mem (z3 k n v a c o) (sub_mem (π _).2 (sD.2.2 k n _ (π _).2)))
      split_ifs with y
      · exact Set.mem_of_eq_of_mem (sub_eq_zero.2 ((π0 _ (z2 _ (sA.2.2 k n v a) _ ((sZ _).2.1.2.2 k n c y))).trans (congrArg (· ∘ k) (π0 _ (z2 v a c y))).symm)) (zero_mem _)
      trivial
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add _ _ a b => rw [map_add]; exact dvd_add a b
    | tmul y l =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add _ _ a b => rw [add_tmul, map_add]; exact dvd_add a b
      | tmul s w => exact (hk _).1 (((s1 s w).2 l).symm.trans ((an _ (s1 s w).1).1 ((sub_mem_iff_left _ (π _).2).1 (this _ (subset_span ⟨s, rfl⟩) _ (eI.ge (subset_span ⟨w, rfl⟩))).1) _ l.2))
  refine (eq_span_range_cocycleFamiliesOver F₂ i₀ sI pi).le.trans (span_le.2 ?_)
  rintro _ ⟨w, rfl⟩
  refine p3 ▸ (mem_iff_forall_annihilatingForms F₃ i₀ sI' (p3 ▸ pi) (p3 ▸ w.2.1 P)).2 fun l o => ?_
  have := koszul_form_map_eq_zero_of_boundary (e := ev P) h2 q (fun i => by simp [F₁.1, p1]) _ (funLeft_comp_subtype_injective (T := ⊤) F₁ i₀) (fun w a => ((F₁.2.2.1 w).1 a).elim fun s y => ⟨⟨s, y.1, trivial⟩, y.2⟩) (g ∘ₗ (mk R _ _).flip ⟨l, o⟩ ∘ₗ (mk R _ _).flip w) (a := a₀) rfl
  rw [show (g ∘ₗ (mk R _ _).flip ⟨l, o⟩ ∘ₗ (mk R _ _).flip w) a₀ = _ from hg _ _ (f1 w ⟨l, o⟩), map_mul, map_neg] at this
  exact (comp_dotProduct_comp_eq_map _ _ _).trans (neg_eq_zero.1 ((mul_eq_zero.1 this).resolve_left d0))
end ProPGrothendieck.VirtuallySolubleAction
