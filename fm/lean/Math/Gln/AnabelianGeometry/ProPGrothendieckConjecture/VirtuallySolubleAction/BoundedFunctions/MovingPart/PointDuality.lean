import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Trace.Subquotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Restriction.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.IdealReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.AbelianStep
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.ImagesSpannedBySections

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Function
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical commutatorElement
theorem exists_bilin_eq_mul_of_zero_imp_zero {C E : Type} [Field C] [AddCommGroup E] [Module C E] (β β' : E →ₗ[C] E →ₗ[C] C) {A B : Submodule C E} (h : ∀ v ∈ A, ∀ c ∈ B, β v c = 0 → β' v c = 0) : ∃ t, ∀ v ∈ A, ∀ c ∈ B, β' v c = t * β v c := by
  by_cases n : ∀ v ∈ A, ∀ c ∈ B, β v c = 0
  · exact ⟨0, fun v a c b => by rw [h v a c b (n v a c b), zero_mul]⟩
  push Not at n
  obtain ⟨w, a, d, b', n⟩ := n
  obtain ⟨d, b, n⟩ : ∃ d ∈ B, β w d = 1 := ⟨_, smul_mem _ (β w d)⁻¹ b', by simp [n]⟩
  refine ⟨β' w d, fun v m c o => ?_⟩
  have e1 := h w a _ (sub_mem o (smul_mem _ (β w c) b)) (by simp [n])
  have e2 := h _ (sub_mem m (smul_mem _ (β v d) a)) d b (by simp [n])
  have e3 := h _ (sub_mem m (smul_mem _ (β v c + (1 - β w c) * β v d) a)) _ (add_mem o (smul_mem _ (1 - β w c) b)) (by simp [n])
  simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at e1 e2 e3
  linear_combination e3 - (1 - β w c) * e2 + (β v c + (1 - β w c) * β v d) * e1
variable {p : ℕ} [Fact p.Prime]
section
variable {V : Type} [Group V] [TopologicalSpace V] {N : Set (V → V)} {ψ χ : Pt p V} {X Y P S S' T T' : Submodule ℂ_[p] (V → ℂ_[p])}
theorem stable_inf (a : IsStableCocycleSubmodule N ψ X) (b : IsStableCocycleSubmodule N ψ Y) : IsStableCocycleSubmodule N ψ (X ⊓ Y) := ⟨le_inf a.1 b.1, inf_le_left.trans a.2.1, fun k m c o => ⟨a.2.2 k m c o.1, b.2.2 k m c o.2⟩⟩
theorem isSimpleStep_inf_and_annihilator_eq (h : IsSimpleStep₃ N ψ T' T) (y : IsStableCocycleSubmodule N ψ Y) (n : ¬ T ⊓ Y ≤ T') : IsSimpleStep₃ N ψ (T' ⊓ Y) (T ⊓ Y) ∧ an N (T' ⊓ Y) (T ⊓ Y) = an N T' T := by
  have k : ∀ W, IsStableCocycleSubmodule N ψ W → W ≤ T → ¬ W ≤ T' → T' ⊔ W = T := fun W s l o => h.2.2.2 _ (stable_sup₂ h.1 s) (left_lt_sup.2 o) (sup_le h.2.2.1.le l)
  have i := stable_inf h.2.1 y
  refine ⟨⟨stable_inf h.1 y, i, (inf_le_inf_right _ h.2.2.1.le).lt_of_ne fun e => n (e.ge.trans inf_le_left), fun W s l o => ?_⟩, Set.ext fun b => and_congr_right fun m => ⟨fun o c u => ?_, fun o c u => ⟨o c u.1, c0_ac b c ▸ c0_as y m u.2⟩⟩⟩
  · rw [← k W s (o.trans inf_le_left) fun e => l.not_ge (le_inf e (o.trans inf_le_right)), sup_comm, sup_inf_assoc_of_le _ (o.trans inf_le_right), sup_eq_left.2 l.le]
  · obtain ⟨x, x1, z, z1, rfl⟩ := mem_sup.1 ((k _ i inf_le_left n).ge u)
    rw [← c0_ac, map_add]
    exact add_mem (c0_as h.1 m x1) (c0_ac b z ▸ (o z z1).1)
theorem isSimpleStep_sup_and_annihilator_eq (h : IsSimpleStep₃ N ψ S' S) (y : IsStableCocycleSubmodule N ψ P) (n : P ⊓ S ≤ S') : IsSimpleStep₃ N ψ (S' ⊔ P) (S ⊔ P) ∧ an N S' S = an N (S' ⊔ P) (S ⊔ P) := by
  have e : (S' ⊔ P) ⊓ S = S' := by rw [sup_inf_assoc_of_le _ h.2.2.1.le, sup_eq_left.2 n]
  have e' : (S ⊔ P) ⊓ S = S := inf_eq_right.2 le_sup_left
  have k : IsSimpleStep₃ N ψ (S' ⊔ P) (S ⊔ P) := ⟨stable_sup₂ h.1 y, stable_sup₂ h.2.1 y, (sup_le_sup_right h.2.2.1.le _).lt_of_ne fun o => h.2.2.1.ne (by rw [← e, o, e']), fun W s l o => by
    have w : P ⊔ S ⊓ W = W := by rw [← sup_inf_assoc_of_le _ (le_sup_right.trans l.le), sup_comm, inf_eq_right.2 o]
    rcases (le_inf h.2.2.1.le (le_sup_left.trans l.le)).eq_or_lt with q | q
    · exact (l.ne (by rw [← w, ← q, sup_comm])).elim
    · rw [← w, h.2.2.2 _ (stable_inf h.2.1 s) q inf_le_left, sup_comm]⟩
  have := (isSimpleStep_inf_and_annihilator_eq k h.2.1 (by rw [e']; exact fun o => h.2.2.1.not_ge (e ▸ le_inf o le_rfl))).2
  rw [e, e'] at this
  exact ⟨k, this⟩
theorem killsDirection_of_annihilator_eq (e : an N S' S = an N T' T) {l} (h : Kw N ψ S' S l) : Kw N ψ T' T l := by
  rwa [Kw, ← e]
theorem orthogonal_antitone (h : X ≤ Y) : pq ψ Y ≤ pq ψ X := span_mono fun _ m => ⟨m.1, fun v o => m.2 v (h o)⟩
theorem isCupProductPrimitive_comp_of_invariant {k : MulAut V} (c : Continuous k) (a : ∀ y, ψ (k y) = ψ y) (b : ∀ y, χ (k y) = χ y) {v w f} (h : IsCupProductPrimitive₂ ψ χ v w f) : IsCupProductPrimitive₂ ψ χ (v ∘ k) (w ∘ k) (f ∘ k) := ⟨h.1.comp c, fun x y => by simp [h.2, a, b]⟩
theorem isDerivationAlong_invCharacter_neg {l D} (m : l ∈ ContinuousTwistedCocycles (1 : Pt p V)) (h : IsDerivationAlong₅ ψ l D) : IsDerivationAlong₅ (invCharacter ψ) l (-D) := ⟨fun a b => by simp [h.1, add_comm], fun a u v x y => neg_eq_iff_eq_neg.2 (h.2 (fun n => (a n).mapDomain Inv.inv) u (-v)
  (x.congr fun n => by rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]; rfl) (y.neg.congr fun n => by
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]; simp [Finsupp.sum, invCharacter_apply, twistedCocycle_inv (mem_Zc_iff_continuous_cocycle.1 m).2]))⟩
variable [IsTopologicalGroup V]
theorem stable_orthogonal₂ (H : hbN p N) (c : Continuous ψ) (e : χ * ψ = 1) (s : IsStableCocycleSubmodule N ψ S) : IsStableCocycleSubmodule N χ (pq χ S) := by
  have c' := continuous_of_mul_eq_one e c
  rw [mul_comm] at e
  refine ⟨bc_le_pq e c' s.2.1, fun _ m => ((mem_pq_iff e).1 m).1, fun k m d o => (mem_pq_iff e).2 ⟨(stable_cocycles_of_characterPreserving H c').2.2 k m _ ((mem_pq_iff e).1 o).1, fun v u => ?_⟩⟩
  obtain ⟨Γ, rfl, h⟩ := H
  obtain ⟨k, m, rfl⟩ := m
  obtain ⟨b, q⟩ := ((mem_pq_iff e).1 o).2 _ (s.2.2 _ ⟨_, inv_mem m, rfl⟩ v u)
  exact ⟨_, by simpa [comp_assoc] using isCupProductPrimitive_comp_of_invariant (h k m).1 ((h k m).2.1 ψ c) ((h k m).2.1 χ c') q⟩
variable (ψ) in
def hasDualityAt : Prop := FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) ∧ pq ψ (ContinuousTwistedCocycles (invCharacter ψ)) = TwistedCoboundaries ψ ∧ ∃ β : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ s ∈ ContinuousTwistedCocycles (invCharacter ψ), ∀ c ∈ ContinuousTwistedCocycles ψ, (∃ b, IsCupProductPrimitive₂ (invCharacter ψ) ψ s c b) ↔ β s c = 0
omit [IsTopologicalGroup V] in
theorem orthogonal_orthogonal_of_hasDualityAt (d : hasDualityAt ψ) (s : IsStableCocycleSubmodule N ψ S) : pq ψ (pq (invCharacter ψ) S) = S := let ⟨_, a, _, b⟩ := d; pq_pq_eq_self b a s.1 s.2.1
theorem isSimpleStep_orthogonal (H : hbN p N) (c : Continuous ψ) (d : hasDualityAt ψ) (d' : hasDualityAt (invCharacter ψ)) (h : IsSimpleStep₃ N ψ S' S) : IsSimpleStep₃ N (invCharacter ψ) (pq (invCharacter ψ) S) (pq (invCharacter ψ) S') := by
  refine ⟨stable_orthogonal₂ H c (invCharacter_mul_self ψ) h.2.1, stable_orthogonal₂ H c (invCharacter_mul_self ψ) h.1, (orthogonal_antitone h.2.2.1.le).lt_of_ne fun e => h.2.2.1.ne (by rw [← orthogonal_orthogonal_of_hasDualityAt d h.1, ← e, orthogonal_orthogonal_of_hasDualityAt d h.2.1]), fun W s l o => ?_⟩
  have w := orthogonal_orthogonal_of_hasDualityAt d' s
  rw [invCharacter_invCharacter] at w
  rcases (orthogonal_orthogonal_of_hasDualityAt d h.1 ▸ orthogonal_antitone o : S' ≤ pq ψ W).eq_or_lt with q | q
  · rw [q, w]
  · exact (l.ne (by rw [← h.2.2.2 _ (stable_orthogonal₂ H (continuous_invCharacter c) (mul_comm ψ _ ▸ invCharacter_mul_self ψ) s) q (orthogonal_orthogonal_of_hasDualityAt d h.2.1 ▸ orthogonal_antitone l.le), w])).elim
section
variable {β : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (pr : ∀ s ∈ ContinuousTwistedCocycles (invCharacter ψ), ∀ c ∈ ContinuousTwistedCocycles ψ, (∃ b, IsCupProductPrimitive₂ (invCharacter ψ) ψ s c b) ↔ β s c = 0)
include pr
omit [IsTopologicalGroup V] in
theorem mem_orthogonal_invCharacter_iff (l : S ≤ ContinuousTwistedCocycles ψ) (s) : s ∈ pq (invCharacter ψ) S ↔ s ∈ ContinuousTwistedCocycles (invCharacter ψ) ∧ ∀ t ∈ S, β s t = 0 := (mem_pq_iff (mul_comm ψ _ ▸ invCharacter_mul_self ψ)).trans (and_congr_right fun k => forall₂_congr fun t m =>
  .trans ⟨fun ⟨_, r⟩ => ⟨_, pr_swap₃ (l m) k r⟩, fun ⟨_, r⟩ => ⟨_, pr_swap₃ k (l m) r⟩⟩ (pr s k t (l m)))
theorem stepTrace_orthogonal_eq_inv (H : hbN p N) (c : Continuous ψ) (d : hasDualityAt ψ) (a : IsStableCocycleSubmodule N ψ S') (b : IsStableCocycleSubmodule N ψ S) {k : MulAut V} (m : ⇑k ∈ N) (m' : ⇑k⁻¹ ∈ N)
    (i : ∀ s ∈ ContinuousTwistedCocycles (invCharacter ψ), ∀ c ∈ ContinuousTwistedCocycles ψ, β (s ∘ k) (c ∘ k) = β s c) : ts (pq (invCharacter ψ) S) (pq (invCharacter ψ) S') k = ts S' S ⇑k⁻¹ := by
  have := d.1
  have := finiteDimensional_of_le b.2.1
  let W := S'.submoduleOf S
  let A : End ℂ_[p] (S ⧸ W) := W.mapQ W ((LinearMap.funLeft _ _ ⇑k⁻¹).restrict (b.2.2 _ m')) fun c o => a.2.2 _ m' _ o
  let B := W.liftQ (β.domRestrict₁₂ (pq (invCharacter ψ) S') S).flip fun c o => LinearMap.ext fun t => ((mem_orthogonal_invCharacter_iff pr a.2.1 _).1 t.2).2 _ o
  have z := fun t : pq (invCharacter ψ) S' => ((mem_orthogonal_invCharacter_iff pr a.2.1 _).1 t.2).1
  rw [subquotient_trace_eq_trace_of_model (b.2.2 _ m') W.mkQ_surjective (fun _ => Quotient.mk_eq_zero _) (a := A) fun _ => rfl, ← LinearMap.trace_transpose']
  refine subquotient_trace_eq_trace_of_model ((stable_orthogonal₂ H c (invCharacter_mul_self ψ) a).2.2 _ m) (g := B.flip) (LinearMap.flip_surjective_iff₁.2 ((injective_iff_map_eq_zero _).2 fun q => Quotient.induction_on _ q fun x o => (Quotient.mk_eq_zero _).2 ?_))
    (fun t => ⟨fun o => (mem_orthogonal_invCharacter_iff pr b.2.1 _).2 ⟨z t, fun x u => LinearMap.congr_fun o (Submodule.Quotient.mk ⟨x, u⟩)⟩, fun o => LinearMap.ext fun q => Quotient.induction_on _ q fun x => ((mem_orthogonal_invCharacter_iff pr b.2.1 _).1 o).2 _ x.2⟩)
    fun t => LinearMap.ext fun q => Quotient.induction_on _ q fun x => ?_
  · exact (orthogonal_orthogonal_of_hasDualityAt d a).le ((mem_pq_iff_bilinear_eq_zero pr (fun s u => z ⟨s, u⟩) _).2 ⟨b.2.1 x.2, fun s u => LinearMap.congr_fun o ⟨s, u⟩⟩)
  · show β t (x.1 ∘ ⇑k⁻¹) = β (t.1 ∘ k) x
    simpa [comp_assoc] using (i _ (z t) _ (b.2.1 (b.2.2 _ m' _ x.2))).symm
end
end
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {K : Subgroup (MulAut Q)} {U W : Subgroup Q} {ψ : Pt p U}
theorem pairing_comp_commutator_eq (a : h3A p K U) (H : hbN p (rs K U)) (c : Continuous ψ) {β : (U → ℂ_[p]) →ₗ[ℂ_[p]] (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (pr : ∀ s ∈ ContinuousTwistedCocycles (invCharacter ψ), ∀ c ∈ ContinuousTwistedCocycles ψ, (∃ b, IsCupProductPrimitive₂ (invCharacter ψ) ψ s c b) ↔ β s c = 0) :
    ∀ k ∈ rs ⁅K, K⁆ U, ∀ s ∈ ContinuousTwistedCocycles (invCharacter ψ), ∀ c ∈ ContinuousTwistedCocycles ψ, β (s ∘ k) (c ∘ k) = β s c := by
  obtain ⟨r, e, a⟩ := a
  have z1 := fun k => (stable_cocycles_of_characterPreserving H (continuous_invCharacter c)).2.2 _ (e.ge ⟨k, rfl⟩)
  have z2 := fun k => (stable_cocycles_of_characterPreserving H c).2.2 _ (e.ge ⟨k, rfl⟩)
  choose t ht using fun k : K => exists_bilin_eq_mul_of_zero_imp_zero β (β.compl₁₂ (LinearMap.funLeft _ _ (r k)) (LinearMap.funLeft _ _ (r k))) fun s u d w o =>
    (pr _ (z1 k s u) _ (z2 k d w)).1 (((pr s u d w).2 o).elim fun _ q => ⟨_, isCupProductPrimitive_comp_of_invariant (a k).1 ((a k).2.2 _ (continuous_invCharacter c)) ((a k).2.2 _ c) q⟩)
  have m : ∀ k k', ∀ s ∈ ContinuousTwistedCocycles (invCharacter ψ), ∀ d ∈ ContinuousTwistedCocycles ψ, β (s ∘ r (k * k')) (d ∘ r (k * k')) = t k' * β (s ∘ r k) (d ∘ r k) := fun k k' s u d w => by
    rw [map_mul]; exact ht k' _ (z1 k s u) _ (z2 k d w)
  let D : Subgroup K := ⟨⟨⟨{k | ∀ s ∈ ContinuousTwistedCocycles (invCharacter ψ), ∀ d ∈ ContinuousTwistedCocycles ψ, β (s ∘ r k) (d ∘ r k) = β s d}, fun {x y} u v s i d j => by rw [map_mul]; exact (v _ (z1 x s i) _ (z2 x d j)).trans (u s i d j)⟩, by simp⟩,
    fun {x} u s i d j => by simpa [comp_assoc] using (u _ (z1 x⁻¹ s i) _ (z2 x⁻¹ d j)).symm⟩
  rintro f ⟨k, n, o⟩
  obtain ⟨k, n, rfl⟩ := (Subgroup.commutator_le (H₃ := D.map K.subtype)).2 (fun x u y v => ⟨⁅(⟨x, u⟩ : K), (⟨y, v⟩ : K)⁆, fun s i d j => by
    have q : ∀ k, β s d = t k⁻¹ * (t k * β s d) := fun k => by simpa using (m k k⁻¹ s i d j).trans (congrArg _ (ht k s i d j))
    rw [commutatorElement_def, m _ _ s i d j, m _ _ s i d j, m _ _ s i d j, show β (s ∘ r _) (d ∘ r _) = _ from ht _ s i d j]
    linear_combination -q ⟨y, v⟩ - t (⟨y, v⟩ : K)⁻¹ * t ⟨y, v⟩ * q ⟨x, u⟩, rfl⟩) n
  rwa [show f = r k from funext fun y => Subtype.ext ((o y).trans ((a k).2.1 y).symm)]
theorem stepClass_of_dual_stepClass {N : Set (U → U)} (e : N = rs ⁅K, K⁆ U) (a : h3A p K U) (H : hbN p (rs K U)) (H' : hbN p N) (c : Continuous ψ) (d : hasDualityAt ψ) (d' : hasDualityAt (invCharacter ψ))
    (kw : ∀ ω, ω = ψ ∨ ω = invCharacter ψ → ∀ S' S, IsSimpleStep₃ N ω S' S → ∀ l ∈ ContinuousTwistedCocycles (1 : Pt p U), ∀ D, IsDerivationAlong₅ ω l D → (Kw N ω S' S l ↔ ∀ k ∈ N, D (ts S' S k) = 0)) (dx : ∀ l ∈ ContinuousTwistedCocycles (1 : Pt p U), ∃ D, IsDerivationAlong₅ ψ l D) (le : U ≤ W)
    {Y Y' C S' S} (y : IsStableCocycleSubmodule N (invCharacter ψ) Y') (z : ContinuousTwistedCocycles (invCharacter ψ) ≤ pq (invCharacter ψ) Y ⊔ Y') (l : C ≤ Y') (s : IsSimpleStep₃ N ψ S' S) (s1 : S ≤ Y) (s2 : S ≤ pq ψ C)
    (h : ∀ T', ∀ T ≤ Y', C ≤ T' → IsSimpleStep₃ N (invCharacter ψ) T' T → R2' W N (invCharacter ψ) T' T) : R2' W N ψ S' S := by
  have t := isSimpleStep_orthogonal H' c d d' s
  have q := orthogonal_antitone (ψ := invCharacter ψ) s1
  obtain ⟨u, w⟩ := isSimpleStep_inf_and_annihilator_eq t y fun o => t.2.2.1.not_ge ((le_inf (t.2.1.2.1.trans z) le_rfl).trans (by
    rw [sup_inf_assoc_of_le _ (q.trans t.2.2.1.le), inf_comm]; exact sup_le q o))
  obtain ⟨f, g, hf, hg, k⟩ := h _ _ inf_le_right (le_inf (le_orthogonal_symm (invCharacter_mul_self ψ) (l.trans y.2.1) s2) l) u
  refine ⟨f, g, hf, hg, fun x x' o => k x x' (killsDirection_of_annihilator_eq w.symm ?_)⟩
  have m : (x • f + x' • g) ∘ ((↑) : U → Q) ∈ ContinuousTwistedCocycles (1 : Pt p U) := mem_Zc_iff_continuous_cocycle.2 ⟨((hf.1.const_smul _).add (hg.1.const_smul _)).comp continuous_subtype_val, fun i j => by
    simp [hf.2.2 _ (le i.2) _ (le j.2), hg.2.2 _ (le i.2) _ (le j.2)]; ring⟩
  obtain ⟨D, hD⟩ := dx _ m
  replace o := (kw ψ (.inl rfl) _ _ s _ m D hD).1 o
  refine (kw _ (.inr rfl) _ _ t _ m _ (isDerivationAlong_invCharacter_neg m hD)).2 fun k n => ?_
  obtain ⟨β, pr⟩ := d.2.2
  obtain ⟨Γ, b, -⟩ := id H'
  obtain ⟨k, n', rfl⟩ := b.le n
  have n'' : ⇑k⁻¹ ∈ N := b.ge ⟨_, inv_mem n', rfl⟩
  rw [stepTrace_orthogonal_eq_inv pr H' c d s.1 s.2.1 n n'' (pairing_comp_commutator_eq a H c pr _ (e ▸ n)), AddMonoidHom.neg_apply, o _ n'', neg_zero]
omit [IsTopologicalGroup Q] in
theorem stepClass_of_annihilator_eq {N : Set (U → U)} {S' S T' T} (e : an N S' S = an N T' T) (h : R2' W N ψ S' S) : R2' W N ψ T' T :=
  let ⟨f, g, a, b, k⟩ := h; ⟨f, g, a, b, fun x y o => k x y (killsDirection_of_annihilator_eq e.symm o)⟩
omit [IsTopologicalGroup Q] in
theorem isPointPreservingMonoid_of_characterPreserving {N : Set (U → U)} (H : hbN p N) : isPointPreservingMonoid p N := by
  obtain ⟨Γ, rfl, h⟩ := H
  refine ⟨⟨1, one_mem _, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨a, m, rfl⟩ _ ⟨b, n, rfl⟩
    exact ⟨_, mul_mem m n, rfl⟩
  · rintro _ ⟨a, m, rfl⟩
    exact ⟨a.toMonoidHom, rfl, (h a m).1, (h a m).2.1⟩
omit [IsTopologicalGroup Q] in
theorem h4j_a2 [IsDomain (Br p U)] {G : Subgroup (MulAut Q)} {M C : Fa p U} (fd : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)) (gp : IsGenericPointOf Set.univ ψ) (t : HoldsOffThinSet fun ψ : Pt p U => sat TwistedCoboundaries ψ = TwistedCoboundaries ψ) (ks : C ψ ≤ sat TwistedCoboundaries ψ → C ≤ sat TwistedCoboundaries) (r : IsRationalStableFamily G C)
    (h : HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ => (∀ S', IsSimpleStep₃ N ψ S' (C ψ) → (R2' W N ψ S' (C ψ) ↔ False)) ∧ ∀ S', ∀ S ≤ M ψ, C ψ ≤ S' → IsSimpleStep₃ N ψ S' S → (R2' W N ψ S' S ↔ ¬ False))
    (k : HoldsForDeepGroups p G U fun N => hbN p N ∧ ∀ S', IsSimpleStep₃ N ψ S' (C ψ) → R2' W N ψ S' (C ψ)) : A2 G W M := by
  obtain ⟨O, d, c, w⟩ := ev_and₂ (ev_and₂ r.2 h) k
  obtain ⟨⟨a, b⟩, H, e⟩ := w O le_rfl d le_rfl c
  have l : C ≤ sat TwistedCoboundaries := ks (le_sup_of_le_left (by_contra fun n => by
    obtain ⟨T, -, s⟩ := c0_co (st_bc_of_hbN H gp.2.1) (a ψ gp.2.1) ((a ψ gp.2.1).1.lt_of_not_ge n)
    exact ((gp.2.2 _ b).1 T s).1 (e T s)))
  exact ev_mono₃ h fun N u => holdsOffThinSubset_mono (Th_and_of_isDomain u t) fun χ _ _ o S' S m s => (o.1.2 S' S m ((l χ).trans (o.2.le.trans s.1.1)) s).2 id
theorem sat_idem_and_exists_generic_point_env : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ U : Subgroup Q, IsOpen (U : Set Q) → (∀ ψ : Pt p U, Continuous ψ → hasDualityAt ψ) ∧ (∀ M : Fa p U, (∀ ψ : Pt p U, Continuous ψ → TwistedCoboundaries ψ ≤ M ψ) → sat (sat M) = sat M) ∧
    ∃ ψ : Pt p U, IsGenericPointOf Set.univ ψ ∧ ∀ l ∈ ContinuousTwistedCocycles (1 : Pt p U), ∃ D, IsDerivationAlong₅ ψ l D := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  have fv := fv_holds₂ (ub_of_uv h2 u)
  refine ⟨fun ψ c => ⟨((h3_fd fv).choose_spec ψ).1, ?_⟩, fun M m => (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds p Q g a b G h1 h2 h3 h4 h5 U (uc p U) M o (fun _ _ => rfl) m).1,
    (exists_general_point_univ fv).imp fun ψ k => ⟨k, fun l m => (genericPointDerivations_holds p U fv _ ψ l m l m k).1 rfl⟩⟩
  obtain ⟨κ, -, k⟩ := primitivesFromValuesAndPairing_holds p Q g a b G h1 h2 h3 h4 h5 U h x χ U u fv (inverseCharacterHom (uc p U)) (uc p U) ⟨Inv.inv, 1, continuous_inv, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩ ⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩
  replace k := k ⟨ψ, c⟩ (invCharacter ψ) ψ rfl rfl
  refine ⟨(k.2 (invCharacter_mul_self ψ)).1, matrixBilinForm (fun i j => vl ⟨ψ, c⟩ (κ i j)) x, fun v m d n => ?_⟩
  have := k.1 v m d n
  simp only [show ∀ w, SurfaceGroupOuterActions.mu ((invCharacter ψ * ψ) ∘ x - 1) w = 0 from fun w => by simp [SurfaceGroupOuterActions.mu, show ∀ y, invCharacter ψ y * ψ y = 1 from DFunLike.congr_fun (invCharacter_mul_self ψ)]] at this
  exact ⟨fun ⟨b, q⟩ => ((this _).1 ⟨b, q, rfl⟩).symm, fun q => ((this 0).2 q.symm).imp fun _ => And.left⟩
theorem eventually_eq_restricted_commutator : ForAllGroupsAndSublayers fun p _ _ _ _ _ G _ U => HoldsForDeepGroups p G U fun N => hbN p N ∧ ∃ K, N = rs ⁅K, K⁆ U ∧ ⁅K, K⁆ ≤ HomologyTrivialStabilizer p G U ∧ h3A p K U ∧ hbN p (rs K U) := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le o
  obtain ⟨u, w⟩ := eventually_commutator_of_eventually p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le o
  obtain ⟨O, l, c⟩ := exists_cr_le_of_sf h2 h3 o
  refine ev_mono₃ (w U le o (fun _ => True) ⟨O, 0, c, fun _ _ _ _ _ => trivial⟩) fun N ⟨K, k, e, _⟩ => ?_
  replace k := k.trans inf_le_left
  have k' := (Subgroup.commutator_le_self K).trans k
  exact ⟨e ▸ u _ k', K, e, k', ((deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le o).2 O l c).2.2 K k, u K k⟩
theorem radical_of_persistent_family (pe : RisingFamiliesPersist) : ForAllGroupsAndCharacteristicLayers fun p _ Q _ _ _ G W => ∀ (M : ∀ U : Subgroup Q, Fa p U) m, IsPersistentOfRank G W M m → ∃ W' ≤ W, IsOpenCharacteristicSubgroup W' ∧ ∃ (X : ∀ U : Subgroup Q, Fa p U) (n : ℕ), IsPersistentOfRank G W' X n ∧ ∀ U ≤ W', IsOpen (U : Set Q) →
    X U ≤ M U ⊓ pp (M U) ∧ X U ≤ pp (X U) ∧ IsRationalStableFamily G (pp (M U)) ∧ (n = 0 → HoldsOffThinSet fun ψ => ψ ≠ 1 ∧ M U ψ ⊓ pp (M U) ψ = TwistedCoboundaries ψ ∧ ContinuousTwistedCocycles ψ ≤ pp (M U) ψ ⊔ M U ψ) := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₂ h8 c2 M m pm
  replace pe := fun U => pe p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8
  have gd := eventually_eq_restricted_commutator p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₂ h8 c2
  obtain ⟨r, en⟩ := sat_inf_sup_and_double_dual_env p Q g a b G₀ h1 h2 h3 h4 h5
  have ss := fun U o => (sat_idem_and_exists_generic_point_env p Q g a b G₀ h1 h2 h3 h4 h5 U o).2.1
  have L := exists_layerProperties_of_isOpen primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) p Q g a b G₀ h1 h2 h3 h4 h5
  generalize κ.range = G at *
  obtain ⟨m', pm'⟩ := ((pe U₂ c2 M).2 m pm).1
  obtain ⟨U₃, u3, c3, w, pw⟩ := (pe U₂ c2 _).1 (isRisingFamily_saturation (F := fun U => M U ⊔ pp (M U)) (fun U l o k u ψ c => (sup_le (fun d v => mem_sup_left (pm.1.1 U l o k u ψ c d v)) fun d v => mem_sup_right (pm'.1.1 U l o k u ψ c d v) :
      _ ≤ transportFamily k (M U ⊔ pp (M U)) ψ)) fun U l o => by
    obtain ⟨_, -, -, -, -, tr, ks⟩ := en U o
    obtain ⟨r1, s1⟩ := pm.1.2 U l o
    obtain ⟨r2, s2⟩ := pm'.1.2 U l o
    refine ⟨‹_›, tr, ⟨ss U o _ fun ψ c => le_sup_of_le_left (coboundaries_le_and_le_cocycles_of_sat_eq r1.1 c).1, ev_mono₃ (ev_and₂ (gd U l o) (ev_and₂ r1.2 r2.2)) fun N k => stable_sat_of_holdsOffThinSet (isPointPreservingMonoid_of_characterPreserving k.1.1) (Th_of_forall_continuous fun ψ c => stable_sup₂ (k.2.1 ψ c) (k.2.2 ψ c))⟩,
      holdsOffThinSubset_mono (ks _ _ r1.1 r2.1).2.1 fun _ _ _ k => k.2.1, fun O c => holdsOffThinSubset_mono (Th_and_of_isDomain (s1 O c) (s2 O c)) fun ψ _ _ k _ => iSup₂_le fun ζ z => ?_⟩
    rw [Pi.sup_apply, Submodule.map_sup]
    exact sup_le (((le_iSup₂_of_le ζ z le_rfl).trans k.1).trans (((pm.1.2 O (c.2.1.trans l) c.1).1.1.ge.trans (i1_sat fun _ _ _ => mem_sup_left)) _))
      (((le_iSup₂_of_le ζ z le_rfl).trans k.2).trans (((pm'.1.2 O (c.2.1.trans l) c.1).1.1.ge.trans (i1_sat fun _ _ _ => mem_sup_right)) _)))
  obtain ⟨x, px⟩ := ((pe U₃ c3 _).2 w pw).1
  refine ⟨U₃, u3, c3, _, x, px, fun U l o => ?_⟩
  obtain ⟨_, fd, -, t, -, -, ks⟩ := en U o
  obtain ⟨d, L⟩ := L U o
  have r1 := (pm.1.2 U (l.trans u3) o).1
  have r2 := (pm'.1.2 U (l.trans u3) o).1
  have a1 : M U ≤ sat (M U ⊔ pp (M U)) := r1.1.ge.trans (i1_sat fun _ _ _ => mem_sup_left)
  have a2 := (annihilatorFamily_anti (r2.1.ge.trans (i1_sat (M' := M U ⊔ pp (M U)) fun _ _ _ => mem_sup_right))).trans (L.st _ r1.1).1.le
  refine ⟨le_inf a2 (annihilatorFamily_anti a1), (a2.trans a1).trans (L.st _ (pw.1.2 U l o).1.1).1.ge, r2, ?_⟩
  rintro rfl
  have r3 := ss U o (M U ⊓ pp (M U)) fun ψ c => le_inf (coboundaries_le_and_le_cocycles_of_sat_eq r1.1 c).1 (coboundaries_le_and_le_cocycles_of_sat_eq r2.1 c).1
  have le : sat (M U ⊓ pp (M U)) ≤ pp (sat (M U ⊔ pp (M U))) := (L.st _ r3).1.ge.trans (annihilatorFamily_anti ((i1_sat fun χ _ _ o => sup_le
    ((L.st _ r1.1).1.ge.trans (annihilatorFamily_anti ((i1_sat (M := M U ⊓ pp (M U)) fun _ _ _ c => c.2).trans r2.1.le))) (annihilatorFamily_anti ((i1_sat (M := M U ⊓ pp (M U)) fun _ _ _ c => c.1).trans r1.1.le)) χ o).trans (L.st _ r3).2.1.le))
  obtain ⟨s, sd, t1, t2, -⟩ := (L.st _ r1.1).2.2.2
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain (Th_and_of_isDomain t (ks _ _ r1.1 r2.1).2.1) (px.2 U l o)) (Th_and_of_isDomain t1 t2)) fun ψ _ c ⟨k, k1, k2⟩ => ?_
  have f1 : finrank ℂ_[p] (TwistedCoboundaries ψ) = 1 := finrank_span_singleton fun z => k.1.1.1 (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun z y))
  have e : M U ψ ⊓ pp (M U) ψ = TwistedCoboundaries ψ := by
    refine k.1.2.1.symm.trans (le_antisymm ((le ψ).trans_eq ?_) le_sup_left)
    have := Module.finite_of_finrank_eq_succ k.2
    exact (eq_of_le_of_finrank_eq le_sup_left (f1.trans (by simpa using k.2.symm))).symm
  have := fd ψ
  have := finite_of_finrank_eq_succ k1
  have := finite_of_finrank_eq_succ k2
  have f2 := finrank_sup_add_finrank_inf_eq (pp (M U) ψ) (M U ψ)
  rw [inf_comm, e, f1, k1, k2] at f2
  exact ⟨k.1.1.1, e, (eq_of_le_of_finrank_eq (sup_le (coboundaries_le_and_le_cocycles_of_sat_eq r2.1 c).2 (coboundaries_le_and_le_cocycles_of_sat_eq r1.1 c).2) (by rw [L.dz ψ c k.1.1.1]; beta_reduce; omega)).ge⟩
theorem h4p_of (kc : ConstituentPartsRise) : RisingFamiliesPersist → C0 → T0 → H4 → NoIsotropicMovingPart → H4' := by
  intro pe c0 t0 h4' hb p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 Y m py ym tt
  obtain ⟨U₁, u1, c1, t0⟩ := t0 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  have rad := fun U => radical_of_persistent_family pe p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8
  replace pe := pe p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₁ h8 c1
  replace c0 := c0 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₁ h8 c1
  replace kc := kc p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₁ h8 c1 fun U l o => (t0 U l o).2
  replace h4' := fun U => h4' p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8
  replace hb := fun U => hb p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h8
  have gd := eventually_eq_restricted_commutator p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₁ h8 c1
  have kw := stepsDeterminedByTraces_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₁ h8 c1
  obtain ⟨r, en⟩ := sat_inf_sup_and_double_dual_env p Q g a b G₀ h1 h2 h3 h4 h5
  have ev := sat_idem_and_exists_generic_point_env p Q g a b G₀ h1 h2 h3 h4 h5
  have L := exists_layerProperties_of_isOpen primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) p Q g a b G₀ h1 h2 h3 h4 h5
  clear t0
  generalize κ.range = G at *
  have ry := fun U (l : U ≤ U₁) o => (py.1.2 U (l.trans u1) o).1
  choose! C hc using fun U l o => (c0 U l o (Y U) False (ry U l o)).2
  obtain ⟨U₂, u2, c2, n, pc⟩ := (pe C).1 (kc Y C False (isRisingFamily_of_le u1 py.1) hc)
  have dn : ∀ W ≤ U₀, IsOpenCharacteristicSubgroup W → IsCommutatorFamily G W Y ∧ ∀ U ≤ W, IsOpen (U : Set Q) → HoldsForSimpleQuotients G W (Y U) := fun W l c => ⟨fun U k => ym U (k.trans l), fun U k o => h3_tt k l c.1 (tt U (k.trans l) o)⟩
  obtain ⟨U₃, u3, c3, X₀, n₀, p0, x0⟩ := rad U₂ c2 Y _ (isPersistentOfRank_mul_relIndex py (u2.trans u1))
  have v3 := u3.trans u2
  have z0 := h4' U₃ c3 Y _ (isPersistentOfRank_mul_relIndex py (v3.trans u1)) (dn _ (v3.trans u1) c3).1 (dn _ (v3.trans u1) c3).2 X₀ n₀ p0 fun U l o => (x0 U l o).1
  obtain ⟨U₄, u4, c4, X, n₁, p1, x1⟩ := rad U₃ c3 C _ (isPersistentOfRank_mul_relIndex pc u3)
  have v4 := u4.trans v3
  have a2 := fun (U : Subgroup Q) o ψ (k : IsGenericPointOf Set.univ ψ) M C (r : IsRationalStableFamily G C) => @h4j_a2 p _ Q _ _ U U₁ ψ (en U o).1 G M C ((en U o).2.1 ψ) k (holdsOffThinSubset_mono (en U o).2.2.2.1 fun _ _ _ k => k.2.2)
    (((en U o).2.2.2.2.2.2 _ _ r.1 ((ev U o).2.1 _ fun _ _ => le_rfl)).1 ψ k) r
  have z1 := hb U₄ c4 Y _ (isPersistentOfRank_mul_relIndex py (v4.trans u1)) (dn _ (v4.trans u1) c4).1 (dn _ (v4.trans u1) c4).2 X n₁ p1 fun U l o => ⟨by
    obtain ⟨dd, -, ψ, gp, dx⟩ := ev U o
    obtain ⟨d, L⟩ := L U o
    have l1 := l.trans v4
    obtain ⟨C', r', l', k'⟩ := (c0 U l1 o (X U) False (p1.1.2 U l o).1).2
    obtain ⟨rc, lc, ec⟩ := hc U l1 o
    have c := gp.2.1
    have y1 := gp.2.2 _ ((x0 U (l.trans u4) o).2.2.2 z0)
    have y2 := gp.2.2 _ (th_inverseChar L.bf ((x0 U (l.trans u4) o).2.2.2 z0))
    have y3 := gp.2.2 _ (th_inverseChar L.bf (L.st _ (ry U l1 o).1).2.2.1) ψ (mul_comm ψ _ ▸ invCharacter_mul_self ψ)
    have y4 := gp.2.2 _ (L.st _ rc.1).2.2.1 _ (invCharacter_mul_self ψ)
    have x2 := (l'.trans (x1 U l o).1) ψ
    refine ev_mono₃ (h6_a2 (a2 U o ψ gp _ C' r' k' (ev_mono₃ (ev_and₂ (gd U l1 o) (ev_and₂ (ry U l1 o).2 ec)) fun N ⟨⟨H, K, e, k, a, H'⟩, s, t⟩ => ⟨H, fun S' q => ?_⟩)) v4 l c4.1)
      fun _ t => holdsOffThinSubset_mono t fun _ _ _ t S' => t S' _ le_rfl
    refine stepClass_of_dual_stepClass e a H' H c (dd ψ c) (dd _ (continuous_invCharacter c)) ?_ dx l1 (s _ (continuous_invCharacter c)) (y3 ▸ y2.2.2) (lc _) q ((x2.trans inf_le_left).trans (lc ψ)) (y4 ▸ x2.trans inf_le_right)
      fun T' T u w j => ((gp.2.2 _ (th_inverseChar L.bf t)).2 T' T u w j).2 id
    subst e
    rintro ω (rfl | rfl) S' S j
    · exact (kw U l1 o _ k _ S' S c y1.1 j).2
    · exact (kw U l1 o _ k _ S' S (continuous_invCharacter c) y2.1 j).2, (x1 U l o).2.1⟩
  refine ⟨U₄, v4.trans u1, c4, fun U l o => ⟨?_, holdsOffThinSubset_mono ((x0 U (l.trans u4) o).2.2.2 z0) fun _ _ _ k => k.2.1⟩⟩
  obtain ⟨-, -, ψ, gp, -⟩ := ev U o
  have l1 := l.trans v4
  obtain ⟨rc, lc, ec⟩ := hc U l1 o
  have c := gp.2.1
  obtain ⟨-, -, rp, w⟩ := x1 U l o
  obtain ⟨-, w1, w2⟩ := gp.2.2 _ (w z1)
  refine h6_a2 (a2 U o ψ gp _ _ rc ec (ev_mono₃ (ev_and₂ (ev_and₂ (gd U l1 o) (tt U (l1.trans u1) o)) (ev_and₂ (ry U l1 o).2 rp.2)) fun N ⟨⟨⟨H, _⟩, t⟩, s, s'⟩ => ⟨H, fun S' q => ?_⟩)) v4 l c4.1
  obtain ⟨j, e⟩ := isSimpleStep_sup_and_annihilator_eq q (stable_inf (s' ψ c) (s ψ c)) ((inf_le_inf_right _ inf_le_left).trans ((inf_comm _ _).trans w1 ▸ q.1.1))
  have y : C U ψ ⊔ pp (C U) ψ ⊓ Y U ψ = Y U ψ := by rw [← sup_inf_assoc_of_le _ (lc ψ), sup_comm, inf_eq_right.2 ((s ψ c).2.1.trans w2)]
  rw [y] at j e
  exact stepClass_of_annihilator_eq e.symm (h3_r2 l1 u1 c1.1 (gp.2.2 _ t _ j))
end ProPGrothendieck.VirtuallySolubleAction
