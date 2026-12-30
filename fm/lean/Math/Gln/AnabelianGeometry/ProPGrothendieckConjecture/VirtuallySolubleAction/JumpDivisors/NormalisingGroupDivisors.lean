import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open LinearMap (funLeft)
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {k j : V →* V} {ψ ψ' χ χ' : Pt p V} {M M' : Fa p V} {S S' : Set (Pt p V)} {N : Set (V → V)} {A A' C C' : Submodule ℂ_[p] (V → ℂ_[p])}
def hoI (k j : V →* V) : Prop := (Continuous k ∧ ∀ y, k (j y) = y) ∧ Continuous j ∧ ∀ y, j (k y) = y
def hoT (k : V →* V) (M M' : Fa p V) : Prop := ∀ ψ ψ' : Pt p V, (∀ y, ψ' y = ψ (k y)) → ∀ c ∈ M ψ, c ∘ k ∈ M' ψ'
theorem comp_endomorphism_mem_boundedFunctions (c : Continuous k) {φ} (h : φ ∈ BoundedCharacterFunctions p V) : (fun ψ : Pt p V => φ (ψ.comp k)) ∈ BoundedCharacterFunctions p V := by
  refine (span_le (p := (BoundedCharacterFunctions p V).comap (funLeft _ _ fun ψ : Pt p V => ψ.comp k))).2 ?_ h
  rintro φ ⟨a, h⟩
  refine subset_span ⟨fun n => (a n).mapDomain k, fun ψ d => (h (ψ.comp k) (d.comp c)).congr fun n => ?_⟩
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]; rfl
omit [TopologicalSpace V] in
theorem coboundaries_stable_under_comp : hoT (p := p) k TwistedCoboundaries TwistedCoboundaries := fun ψ ψ' e => (span_le (p := (TwistedCoboundaries ψ').comap (funLeft _ _ k))).2 (by
  rintro _ rfl; exact subset_span (funext fun y => by simp [e, LinearMap.funLeft_apply]))
theorem cocycles_stable_under_comp (c : Continuous k) : hoT (p := p) k ContinuousTwistedCocycles ContinuousTwistedCocycles := fun ψ ψ' e _ m => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp c, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, e]⟩
variable (I : hoI k j)
include I
theorem ho_cc : (ψ.comp k).comp j = ψ := MonoidHom.ext fun y => congrArg ψ (I.1.2 y)
theorem comp_comp_inverse_eq_self {X : Type} (c : V → X) : (c ∘ k) ∘ j = c := funext fun y => congrArg c (I.1.2 y)
theorem holdsOffThinSubset_comp_inverse {R} (h : HoldsOffThinSubset S R) (a : ∀ ψ ∈ S, ψ.comp k ∈ S') (b : ∀ ψ ∈ S', ψ.comp j ∈ S) : HoldsOffThinSubset S' fun χ => R (χ.comp j) := by
  obtain ⟨φ, m, ⟨ψ, s, c, n⟩, h⟩ := h
  exact ⟨_, comp_endomorphism_mem_boundedFunctions I.2.1 m, ⟨_, a ψ s, c.comp I.1.1, by rwa [ho_cc I]⟩, fun χ s c n => h _ (b χ s) (c.comp I.2.1) n⟩
theorem ho_im : χ ∈ (·.comp k) '' S ↔ χ.comp j ∈ S := ⟨by rintro ⟨ψ, m, rfl⟩; rwa [ho_cc I], fun m => ⟨_, m, ho_cc I.symm⟩⟩
theorem divisor_image_comp (h : IsPrimeDivisorOfDisc S) : IsPrimeDivisorOfDisc ((·.comp k) '' S) := by
  obtain ⟨⟨φ, m, e⟩, n, t, h⟩ := h
  refine ⟨⟨_, comp_endomorphism_mem_boundedFunctions I.2.1 m, Set.ext fun χ => ?_⟩, n.image _, ?_, fun a ma b mb z => ?_⟩
  · rw [ho_im I, e]
    exact and_congr_left' ⟨fun c => comp_comp_inverse_eq_self I.symm χ ▸ c.comp I.1.1, fun c => c.comp I.2.1⟩
  · simp only [ho_im I]
    exact holdsOffThinSubset_comp_inverse I t (fun _ _ => trivial) fun _ _ => trivial
  · simp only [Set.forall_mem_image] at z ⊢
    exact h _ (comp_endomorphism_mem_boundedFunctions I.1.1 ma) _ (comp_endomorphism_mem_boundedFunctions I.1.1 mb) z
theorem genericPoint_image_comp (h : IsGenericPointOf S ψ) : IsGenericPointOf ((·.comp k) '' S) (ψ.comp k) :=
  ⟨⟨_, h.1, rfl⟩, h.2.1.comp I.1.1, fun _ t => h.2.2 _ (holdsOffThinSubset_comp_inverse I.symm t (fun _ => (ho_im I).1) fun _ m => ⟨_, m, rfl⟩)⟩
theorem ho_sat [IsDomain (Br p V)] (h : HoldsOffThinSet fun χ => ∀ c ∈ M (χ.comp j), c ∘ k ∈ M' χ) : hoT k (sat M) (sat M') := fun ψ ψ' e =>
  show sat M ψ ≤ (sat M' ψ').comap (funLeft _ _ k) from sup_le (fun c m => mem_sup_left (coboundaries_stable_under_comp ψ ψ' e c m)) (span_le.2 (by
    rintro _ ⟨s, a, b, t, rfl⟩
    refine mem_sup_right (subset_span ⟨fun χ => s (χ.comp j) ∘ k, fun y => comp_endomorphism_mem_boundedFunctions I.2.1 (a (k y)), fun χ c => cocycles_stable_under_comp I.1.1 _ _ (fun y => by simp [I.2.2]) _ (b _ (c.comp I.2.1)),
      holdsOffThinSubset_mono (Th_and_of_isDomain h (holdsOffThinSubset_comp_inverse I t (fun _ _ => trivial) fun _ _ => trivial)) fun χ _ _ o => o.1 _ o.2, ?_⟩)
    beta_reduce
    rw [show ψ'.comp j = ψ from MonoidHom.ext fun y => by simp [e, I.1.2]]; rfl))
theorem isCupProductPrimitive_comp₂ (e : ∀ y, ψ' y = ψ (k y)) (e' : ∀ y, χ' y = χ (k y)) {v c b} (h : IsCupProductPrimitive₂ ψ χ (v ∘ j) (c ∘ j) b) : IsCupProductPrimitive₂ ψ' χ' v c (b ∘ k) :=
  ⟨h.1.comp I.1.1, fun x y => by simp [h.2, e, e', I.2.2]⟩
theorem comp_mem_pointwise_annihilator (e : ∀ y, ψ' y = ψ (k y)) (h : ∀ v ∈ A', v ∘ j ∈ A) : ∀ c ∈ pq ψ A, c ∘ k ∈ pq ψ' A' := (span_le (p := (pq ψ' A').comap (funLeft _ _ k))).2 (by
  rintro c ⟨z, a⟩
  refine subset_span ⟨cocycles_stable_under_comp I.1.1 _ _ e c z, fun v m χ o => ?_⟩
  obtain ⟨b, r⟩ := a _ (h v m) (χ.comp j) (MonoidHom.ext fun y => by simpa [e, I.1.2] using DFunLike.congr_fun o (j y))
  exact ⟨_, isCupProductPrimitive_comp₂ I (ψ := χ.comp j) (fun y => by simp [I.2.2]) e (c := c ∘ k) (by rwa [comp_comp_inverse_eq_self I])⟩)
theorem annihilatorFamily_stable_under_comp [IsDomain (Br p V)] (h : hoT j M M) : hoT k (pp M) (pp M) := ho_sat I (Th_of_forall_continuous fun ψ _ c m => by
  simp only [mem_iInf] at m ⊢
  exact fun χ o => comp_mem_pointwise_annihilator I (fun y => by simp [I.2.2]) (h χ (χ.comp j) fun _ => rfl) c (m _ (MonoidHom.ext fun y => DFunLike.congr_fun o (j y))))
theorem transport_stableFamily_of_normalises (n : ∀ f ∈ N, j ∘ f ∘ k ∈ N) : hoT (p := p) k (fun ψ => yk N ψ (ContinuousTwistedCocycles ψ)) fun ψ => yk N ψ (ContinuousTwistedCocycles ψ) := fun ψ ψ' e =>
  show yk N ψ (ContinuousTwistedCocycles ψ) ≤ (yk N ψ' (ContinuousTwistedCocycles ψ')).comap (funLeft _ _ k) from sup_le (fun c m => mem_sup_left (coboundaries_stable_under_comp ψ ψ' e c m)) (span_le.2 (by
    rintro _ ⟨f, a, c, b, rfl⟩
    exact mem_sup_right (subset_span ⟨_, n f a, _, cocycles_stable_under_comp I.1.1 _ _ e c b, funext fun y => by simp [I.1.2, LinearMap.funLeft_apply]⟩)))
theorem ho_st (n : ∀ f ∈ N, k ∘ f ∘ j ∈ N) (e : ∀ y, ψ' y = ψ (k y)) (h : IsStableCocycleSubmodule N ψ A) : IsStableCocycleSubmodule N ψ' (A.comap (funLeft _ _ j)) := by
  refine ⟨fun c m => h.1 (coboundaries_stable_under_comp _ _ (fun y => by simp [e, I.1.2]) c m), fun c m => comp_comp_inverse_eq_self I.symm c ▸ cocycles_stable_under_comp I.1.1 _ _ e _ (h.2.1 m), fun f a c m => ?_⟩
  have := h.2.2 _ (n f a) _ m
  rwa [show funLeft ℂ_[p] ℂ_[p] j c ∘ k ∘ f ∘ j = (c ∘ f) ∘ j from funext fun y => by simp [I.2.2, LinearMap.funLeft_apply]] at this
theorem ho_sq (n : ∀ f ∈ N, k ∘ f ∘ j ∈ N) (e : ∀ y, ψ' y = ψ (k y)) (e' : ∀ y, χ' y = χ (k y)) (a : ∀ v ∈ A', v ∘ j ∈ A) (b : ∀ v ∈ C', v ∘ j ∈ C) (h : HasInvariantPrimitives N ψ χ A C C ⊤) : HasInvariantPrimitives N ψ' χ' A' C' C' ⊤ := by
  obtain ⟨T, h⟩ := h
  refine ⟨(T.compl₁₂ (funLeft _ _ j) (funLeft _ _ j)).compr₂ (funLeft _ _ k), fun v m c m' => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h _ (a v m) _ (b c m')
  have z := coboundaries_stable_under_comp (k := k) (ψ * χ) (ψ' * χ') fun y => by simp [e, e']
  refine ⟨isCupProductPrimitive_comp₂ I e e' h1, fun x y => ?_, fun x => ?_, fun f x => ⟨trivial, ?_⟩⟩
  · convert z _ (h2 (funext fun y => by simp [x, e, I.1.2]) fun o => y (MonoidHom.ext fun y => by simp [e, o])) using 1
    exact funext fun y => congrArg (T (v ∘ j) (c ∘ j) (k y) + c ·) (I.2.2 y).symm
  · convert z _ (h3 (funext fun y => by simp [x, e', I.1.2])) using 1
    exact funext fun y => show T (v ∘ j) (c ∘ j) (k y) - v y * χ' y = T (v ∘ j) (c ∘ j) (k y) - v (j (k y)) * χ (k y) by rw [I.2.2, e']
  · have := (h4 _ (n f x)).2
    have w (v : V → ℂ_[p]) : (v ∘ j) ∘ k ∘ f ∘ j = (v ∘ f) ∘ j := funext fun y => by simp [I.2.2]
    rw [if_pos (b c m'), w, w] at this
    rw [if_pos m', SetLike.mem_coe]
    convert z _ this using 1
    exact funext fun y => show T ((v ∘ f) ∘ j) ((c ∘ f) ∘ j) (k y) - T (v ∘ j) (c ∘ j) (k (f y)) = T ((v ∘ f) ∘ j) ((c ∘ f) ∘ j) (k y) - T (v ∘ j) (c ∘ j) (k (f (j (k y)))) by rw [I.2.2]
theorem ho_rk (a : hoT k M M) (b : hoT j M M) (e : ∀ y, ψ' y = ψ (k y)) : finrank ℂ_[p] (M ψ') = finrank ℂ_[p] (M ψ) := by
  let E : (V → ℂ_[p]) ≃ₗ[ℂ_[p]] V → ℂ_[p] := LinearEquiv.ofLinearMap (funLeft ℂ_[p] ℂ_[p] k) (funLeft ℂ_[p] ℂ_[p] j) (LinearMap.ext (comp_comp_inverse_eq_self I.symm)) (LinearMap.ext (comp_comp_inverse_eq_self I))
  rw [← E.finrank_map_eq (M ψ)]
  exact congrArg (fun W : Submodule ℂ_[p] (V → ℂ_[p]) => finrank ℂ_[p] W) (le_antisymm (fun c m => ⟨_, b _ _ (fun y => by simp [e, I.1.2]) c m, comp_comp_inverse_eq_self I.symm c⟩) (map_le_iff_le_comap.2 (a _ _ e)))
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G : Subgroup (MulAut Q)} {U : Subgroup Q} {k j : U →* U} {Y : Fa p U} (I : hoI k j)
include I
theorem largestSplitPart_stable_under_comp (n : HoldsForDeepGroups p G U fun N => ∀ f ∈ N, k ∘ f ∘ j ∈ N) (b : hoT j Y Y) : hoT k (LargestSplitPart G Y) (LargestSplitPart G Y) := by
  intro ψ ψ' e
  refine show LargestSplitPart G Y ψ ≤ (LargestSplitPart G Y ψ').comap (funLeft _ _ k) from sSup_le fun A h c m => ?_
  suffices A.comap (funLeft _ _ j) ≤ LargestSplitPart G Y ψ' from this (show (c ∘ k) ∘ j ∈ A by rwa [comp_comp_inverse_eq_self I])
  have J : hoI (k.prodMap k) (j.prodMap j) := ⟨⟨I.1.1.prodMap I.1.1, fun y => Prod.ext (I.1.2 _) (I.1.2 _)⟩, I.2.1.prodMap I.2.1, fun y => Prod.ext (I.2.2 _) (I.2.2 _)⟩
  refine le_sSup ?_
  rw [Set.mem_ofPred_eq] at h ⊢
  refine ev_mono₃ (ev_and₂ n h) fun N h => ⟨ho_st I h.1 e h.2.1, holdsOffThinSubset_mono (holdsOffThinSubset_comp_inverse J h.2.2 ?_ ?_) ?_⟩
  · rintro Ψ rfl
    exact MonoidHom.ext fun y => by simp [e]
  · rintro Ψ rfl
    exact MonoidHom.ext fun y => by simpa [I.1.2] using e (j y)
  · rintro Ψ - - o _ rfl
    exact ho_sq I h.1 e (fun y => by simp [I.2.2]) (fun _ m => m) (b _ _ fun y => by simp) (o _ rfl)
variable [IsDomain (Br p U)]
theorem ho_y (n : HoldsForDeepGroups p G U fun N => ∀ f ∈ N, j ∘ f ∘ k ∈ N) (s : sat Y = Y) (h : HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ => yk N ψ (ContinuousTwistedCocycles ψ) = Y ψ) : hoT k Y Y := by
  obtain ⟨O, d, c, h⟩ := ev_and₂ n h
  obtain ⟨n, h⟩ := h O le_rfl d le_rfl c
  rw [← s]
  refine ho_sat I (holdsOffThinSubset_mono (Th_and_of_isDomain h (holdsOffThinSubset_comp_inverse I h (fun _ _ => trivial) fun _ _ => trivial)) fun χ _ _ o => ?_)
  rw [← o.1, ← o.2]
  exact transport_stableFamily_of_normalises I n _ _ fun y => by simp [I.2.2]
theorem image_comp_mem_jumpDivisors (n : HoldsForDeepGroups p G U fun N => ∀ f ∈ N, k ∘ f ∘ j ∈ N) (n' : HoldsForDeepGroups p G U fun N => ∀ f ∈ N, j ∘ f ∘ k ∈ N) (s : sat Y = Y) (h : HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ => yk N ψ (ContinuousTwistedCocycles ψ) = Y ψ) {S} (m : S ∈ JumpDivisors G Y) :
    (·.comp k) '' S ∈ JumpDivisors G Y := by
  obtain ⟨d, ψ, ω, g, o, m⟩ := m
  have a := ho_y I n' s h
  have b := ho_y I.symm n s h
  have ra := largestSplitPart_stable_under_comp I n b
  have rb := largestSplitPart_stable_under_comp I.symm n' a
  have e (ψ : Pt p U) (y) : ψ y = ψ.comp k (j y) := by simp [I.1.2]
  refine ⟨divisor_image_comp I d, _, ω.comp k, genericPoint_image_comp I g, MonoidHom.ext fun y => DFunLike.congr_fun o (k y), fun ⟨x, t⟩ => m ⟨le_antisymm (fun c z => ?_) fun c z => ?_, ?_⟩⟩
  · exact comp_comp_inverse_eq_self I c ▸ coboundaries_stable_under_comp _ _ (e ψ) _ (x.le ⟨ra _ _ (fun _ => rfl) c z.1, comp_mem_pointwise_annihilator I (fun _ => rfl) (rb _ _ (e ω)) c z.2⟩)
  · have := x.ge (coboundaries_stable_under_comp _ _ (fun _ => rfl) c z)
    exact comp_comp_inverse_eq_self I c ▸ ⟨rb _ _ (e ψ) _ this.1, comp_mem_pointwise_annihilator I.symm (e ψ) (ra _ _ fun _ => rfl) _ this.2⟩
  · rwa [ho_rk I ra rb (ψ := ψ) (ψ' := ψ.comp k) fun _ => rfl, ho_rk I ra rb (ψ := ω) (ψ' := ω.comp k) fun _ => rfl] at t
omit I [IsDomain (Br p U)]
theorem ho_ev {P : Subgroup (MulAut Q)} (c : ∀ k ∈ P, Continuous k) (l : G ≤ P) (r : P ≤ Subgroup.normalizer (G : Set _)) {g} (m : g ∈ P) (a : ∀ y, (k y : Q) = g y) (b : ∀ y, (j y : Q) = g⁻¹ y) :
    HoldsForDeepGroups p G U fun N => ∀ f ∈ N, k ∘ f ∘ j ∈ N := by
  refine ⟨⊤, 0, ⟨isOpen_univ, fun _ _ _ _ => trivial⟩, fun O _ d _ cr f ⟨κ, x, e⟩ => ⟨g * κ * g⁻¹, (Subgroup.mem_normalizer_iff.1 (le_normalizer_dr (G := P) (fun g m k n => ?_) d m) κ).1 x, fun y => by simp [a, b, e]⟩⟩
  have s : ∀ g ∈ P, ∀ y, g y ∈ O ↔ y ∈ O := fun g m y => ⟨fun a => by simpa using cr.2 _ (c _ (inv_mem m)) _ a, cr.2 _ (c g m) y⟩
  have t := (Subgroup.mem_normalizer_iff.1 (r m) k).1 (mem_nn_iff.1 n).1
  exact mem_nn_iff.2 ⟨t, s _ (l t), fun l h => funext fun y => by simpa using congrFun ((mem_nn_iff.1 n).2.2 _ (ho_comp_mulAut h (c g m) (s g m))) (g⁻¹ y)⟩
theorem ho_nat [IsTopologicalGroup Q] [CompactSpace Q] [IsDomain (Br p U)] {P : Subgroup (MulAut Q)} (cp : ∀ k ∈ P, Continuous k) (gp : G ≤ P) (np : P ≤ Subgroup.normalizer (G : Set _)) (o : IsOpen (U : Set Q))
    (s : sat Y = Y) (h : HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ => yk N ψ (ContinuousTwistedCocycles ψ) = Y ψ) (x : ⇑k ∈ rs P U) {S} (m : S ∈ JumpDivisors G Y) : (·.comp k) '' S ∈ JumpDivisors G Y := by
  obtain ⟨γ, r, e⟩ := x
  have := U.quotient_finite_of_isOpen o
  have := U.finiteIndex_of_finite_quotient
  have : (U.map (γ : Q →* Q)).FiniteIndex := ⟨by rw [Subgroup.index_map_equiv]; exact this.1⟩
  have q : U.map (γ : Q →* Q) = U := (LE.le.eq_or_lt (by rintro _ ⟨y, z, rfl⟩; exact (e ⟨y, z⟩).subst (motive := (· ∈ U)) (k ⟨y, z⟩).2)).resolve_right fun z => (Subgroup.index_strictAnti z).ne' (Subgroup.index_map_equiv _ _)
  let j : U →* U := (((γ⁻¹ : MulAut Q) : Q →* Q).comp U.subtype).codRestrict U fun y => by
    obtain ⟨z, w, t⟩ := q.ge y.2
    simpa [← t] using w
  have f (y) : (j y : Q) = γ⁻¹ y := rfl
  exact image_comp_mem_jumpDivisors (j := j) ⟨⟨continuous_induced_rng.2 (((cp γ r).comp continuous_subtype_val).congr fun y => (e y).symm), fun y => Subtype.ext (by simp [e, f])⟩,
    ((cp _ (inv_mem r)).comp continuous_subtype_val).subtype_mk _, fun y => Subtype.ext (by simp [e, f])⟩ (ho_ev cp gp np r e f) (ho_ev cp gp np (inv_mem r) f e) s h m
end
end ProPGrothendieck.VirtuallySolubleAction
