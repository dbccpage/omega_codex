import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.ImagesSpannedBySections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Sections

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule LinearMap
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
theorem h6_lat {α Q : Type} [PartialOrder α] [Group Q] {T : Q → α → α} (t1 : ∀ x, T 1 x = x) (tm : ∀ q r x, T (q * r) x = T q (T r x)) (mo : ∀ q, Monotone (T q)) {P : α → Prop} (tp : ∀ q x, P x → P (T q x)) {b z : α}
    (tb : ∀ q, T q b = b) (hz : ∀ x, P x → b ≤ x ∧ x ≤ z) (j : ∀ x y, P x → P y → ∃ s, P s ∧ (∀ w, P w → (s ≤ w ↔ x ≤ w ∧ y ≤ w)) ∧ ∀ m, Minimal (fun x => P x ∧ x ≠ b) m → ¬ m ≤ y → m ≤ s → m ≤ x)
    (f : {m | Minimal (fun x => P x ∧ x ≠ b) m}.Finite) {I : α} (i : Minimal (fun x => P x ∧ x ≠ b) I) (n : I ≠ z) {U : Subgroup Q} (fr : ∀ H : Subgroup Q, (∀ q, q ∈ H ↔ T q I = I) → U ⊔ H = ⊤ → H = ⊤) :
    ∃ S, P S ∧ S ≠ b ∧ S ≠ z ∧ ∀ q ∈ U, S ≤ T q S := by
  have iv : ∀ q x, T q (T q⁻¹ x) = x := fun q x => by rw [← tm, mul_inv_cancel, t1]
  have iv' : ∀ q x, T q⁻¹ (T q x) = x := fun q x => by rw [← tm, inv_mul_cancel, t1]
  have ta : ∀ q, Minimal (fun x => P x ∧ x ≠ b) (T q I) := fun q => ⟨⟨tp q _ i.1.1, fun e => i.1.2 (by rw [← iv' q I, e, tb])⟩, fun y m l =>
    iv q y ▸ mo q (i.2 ⟨tp _ _ m.1, fun e => m.2 (by rw [← iv q y, e, tb])⟩ (iv' q I ▸ mo q⁻¹ l))⟩
  have : ∀ F : Set α, F.Finite → (∀ m ∈ F, Minimal (fun x => P x ∧ x ≠ b) m) → ∃ S, P S ∧ (∀ w, P w → (S ≤ w ↔ I ≤ w ∧ ∀ m ∈ F, m ≤ w)) ∧ ∀ m, Minimal (fun x => P x ∧ x ≠ b) m → m ≤ S → m = I ∨ m ∈ F := fun F g h => by
    induction F, g using Set.Finite.induction_on with
    | empty => exact ⟨I, i.1.1, by simp, fun m a l => .inl (l.antisymm (i.2 a.1 l))⟩
    | @insert x F _ _ ih =>
      obtain ⟨S, s, u, v⟩ := ih fun m a => h m (.inr a)
      have a := h x (.inl rfl)
      obtain ⟨S', s', u', v'⟩ := j x S a.1.1 s
      refine ⟨S', s', fun w o => by rw [u' w o, u w o, Set.forall_mem_insert, and_left_comm], fun m c l => ?_⟩
      exact (em (m ≤ S)).elim (fun k => (v m c k).imp_right .inr) fun k => have q := v' m c k l; .inr (.inl (q.antisymm (a.2 c.1 q)))
  obtain ⟨S, s, u, v⟩ := this ((T · I) '' U) (f.subset (by rintro _ ⟨q, -, rfl⟩; exact ta q)) (by rintro _ ⟨q, -, rfl⟩; exact ta q)
  have w := (u S s).1 le_rfl
  refine ⟨S, s, fun e => i.1.2 ((e ▸ w.1).antisymm (hz I i.1.1).1), fun e => n ((hz I i.1.1).2.antisymm (e ▸ (u I i.1.1).2 ⟨le_rfl, ?_⟩)), fun q m => (u _ (tp q S s)).2 ⟨iv q I ▸ mo q (w.2 _ ⟨_, inv_mem m, rfl⟩), ?_⟩⟩
  · let H : Subgroup Q := ⟨⟨⟨{q | T q I = I}, fun {q r} (a : T q I = I) (c : T r I = I) => show T _ I = I by rw [tm, c, a]⟩, t1 I⟩, fun {q} (a : T q I = I) => (congrArg _ a.symm).trans (iv' q I)⟩
    rintro _ ⟨q, -, rfl⟩
    refine Eq.le ((fr H (fun _ => .rfl) (eq_top_iff.2 fun r _ => ?_)).ge (Subgroup.mem_top q))
    obtain o | ⟨r', m, o⟩ := v _ (ta r) (e ▸ (hz _ (ta r).1.1).2)
    · exact Subgroup.mem_sup_right o
    · simpa using Subgroup.mul_mem_sup m (show r'⁻¹ * r ∈ H from (tm ..).trans ((congrArg _ o.symm).trans (iv' r' I)))
  · rintro _ ⟨r, a, rfl⟩
    exact (iv q _).ge.trans (mo q (w.2 _ ⟨_, mul_mem (inv_mem m) a, tm ..⟩))
section
variable {p : ℕ} [Fact p.Prime] {V W : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] {M M' : Fa p V} {N : Set (V → V)} {ψ χ : Pt p V} {C D : Submodule ℂ_[p] (V → ℂ_[p])}
theorem comp_hom_mem_boundedFunctions {k : W →* V} (c : Continuous k) {φ} (h : φ ∈ BoundedCharacterFunctions p W) : (fun ψ : Pt p V => φ (ψ.comp k)) ∈ BoundedCharacterFunctions p V := by
  induction h using span_induction with
  | mem φ h =>
    obtain ⟨a, t⟩ := h
    refine subset_span ⟨fun n => (a n).mapDomain k, fun ψ d => (t (ψ.comp k) (d.comp c)).congr fun n => ?_⟩
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    rfl
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul a _ _ b => exact smul_mem _ a b
theorem comp_hom_mem_cocycles₃ {k : W →* V} (d : Continuous k) {c} (h : c ∈ ContinuousTwistedCocycles ψ) : c ∘ k ∈ ContinuousTwistedCocycles (ψ.comp k) := mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 h).1.comp d, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 h).2]⟩
omit [TopologicalSpace V] [TopologicalSpace W] in
theorem comp_hom_mem_coboundaries₂ (k : W →* V) {c} (h : c ∈ TwistedCoboundaries ψ) : c ∘ k ∈ TwistedCoboundaries (ψ.comp k) := (span_le (p := (TwistedCoboundaries (ψ.comp k)).comap (funLeft _ _ k))).2 (by rintro _ rfl; exact subset_span rfl) h
def transportFamily (k : V →* V) (M : Fa p V) : Fa p V := fun ψ => (M (ψ.comp k)).comap (funLeft _ _ k)
def h6I (k k' : V →* V) : Prop := Continuous k ∧ Continuous k' ∧ (∀ y, k (k' y) = y) ∧ ∀ y, k' (k y) = y
variable {k k' : V →* V} (i : h6I k k')
include i
theorem transport_symm₃ : h6I k' k := ⟨i.2.1, i.1, i.2.2.2, i.2.2.1⟩
theorem h6_c (ψ : Pt p V) : (ψ.comp k).comp k' = ψ := MonoidHom.ext fun y => congrArg ψ (i.2.2.1 y)
theorem h6_f (c : V → ℂ_[p]) : (c ∘ k) ∘ k' = c := funext fun y => congrArg c (i.2.2.1 y)
theorem h6_th {R : Pt p V → Prop} (h : HoldsOffThinSet R) : HoldsOffThinSet fun ψ : Pt p V => R (ψ.comp k) :=
  let ⟨_, f, ⟨ψ, _, c, n⟩, w⟩ := h
  ⟨_, comp_hom_mem_boundedFunctions i.1 f, ⟨ψ.comp k', trivial, c.comp i.2.1, by rwa [h6_c (transport_symm₃ i)]⟩, fun χ _ d o => w _ trivial (d.comp i.1) o⟩
theorem h6_sat (h : ∀ ψ : Pt p V, Continuous ψ → ∀ c ∈ M ψ, c ∘ k ∈ M' (ψ.comp k)) : sat M ≤ transportFamily k (sat M') := fun ψ => by
  refine sup_le (fun c m => mem_sup_left (comp_hom_mem_coboundaries₂ k m)) (span_le.2 ?_)
  rintro _ ⟨s, a, b, t, rfl⟩
  refine mem_sup_right (subset_span ⟨fun χ => s (χ.comp k') ∘ k, fun y => comp_hom_mem_boundedFunctions i.2.1 (a (k y)), fun χ c => ?_, holdsOffThinSubset_mono (h6_th (transport_symm₃ i) t) fun χ _ c m => ?_, by simp only [h6_c i]; rfl⟩)
  · simpa only [h6_c (transport_symm₃ i)] using comp_hom_mem_cocycles₃ i.1 (b (χ.comp k') (c.comp i.2.1))
  · simpa only [h6_c (transport_symm₃ i)] using h (χ.comp k') (c.comp i.2.1) _ m
theorem h6_ge (h : M ≤ transportFamily k' M') : transportFamily k M ≤ M' := fun ψ c m => by
  have : (c ∘ k) ∘ k' ∈ M' ((ψ.comp k).comp k') := h _ m
  rwa [h6_c i, h6_f i] at this
theorem saturation_transportFamily_of_saturated (h : sat M = M) : sat (transportFamily k M) = transportFamily k M := ((h6_sat i fun _ _ _ m => m).trans_eq (congrArg _ h)).antisymm (h6_ge i (h.ge.trans (h6_sat (transport_symm₃ i) fun ψ _ c m => by
  show (c ∘ k') ∘ k ∈ M ((ψ.comp k').comp k)
  rwa [h6_c (transport_symm₃ i), h6_f (transport_symm₃ i)])))
theorem transportFamily_saturation_coboundaries : transportFamily k (sat TwistedCoboundaries) = (sat TwistedCoboundaries : Fa p V) := (h6_ge i (h6_sat (transport_symm₃ i) fun _ _ _ => comp_hom_mem_coboundaries₂ k')).antisymm (h6_sat i fun _ _ _ => comp_hom_mem_coboundaries₂ k)
theorem h6_b2 {c} (h : c ∈ TwistedCoboundaries (ψ.comp k)) : c ∘ k' ∈ TwistedCoboundaries ψ := by simpa only [h6_c i] using comp_hom_mem_coboundaries₂ k' h
variable (n : ∀ g ∈ N, k' ∘ g ∘ k ∈ N)
include n
theorem h6_st (h : IsStableCocycleSubmodule N (ψ.comp k) C) : IsStableCocycleSubmodule N ψ (C.comap (funLeft _ _ k)) := ⟨fun c m => h.1 (comp_hom_mem_coboundaries₂ k m), fun c m => by simpa only [h6_c i, h6_f i] using comp_hom_mem_cocycles₃ i.2.1 (h.2.1 (show c ∘ k ∈ C from m)),
  fun g a c m => show (c ∘ g) ∘ k ∈ C from (funext fun y => congrArg c (i.2.2.1 _) : (c ∘ k) ∘ k' ∘ g ∘ k = (c ∘ g) ∘ k) ▸ h.2.2 _ (n g a) (c ∘ k) m⟩
theorem h6_sq (h : HasInvariantPrimitives N (ψ.comp k) (χ.comp k) (ContinuousTwistedCocycles (ψ.comp k)) (TwistedCoboundaries (χ.comp k)) C D) : HasInvariantPrimitives N ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) (C.comap (funLeft _ _ k)) (D.comap (funLeft _ _ k)) := by
  obtain ⟨S, h⟩ := h
  refine ⟨(S.compl₁₂ (funLeft _ _ k) (funLeft _ _ k)).compr₂ (funLeft _ _ k'), fun v a c b => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h (v ∘ k) (comp_hom_mem_cocycles₃ i.1 a) (c ∘ k) b
  refine ⟨⟨h1.1.comp i.2.1, fun x y => ?_⟩, fun e o => ?_, fun e => ?_, fun g m => ?_⟩
  · have := h1.2 (k' x) (k' y)
    simp only [← map_mul k', MonoidHom.comp_apply, Function.comp_apply, i.2.2.1] at this
    exact this
  · convert h6_b2 (ψ := ψ * χ) i (h2 (e ▸ rfl) fun z => o (by rw [← h6_c i ψ, z]; rfl)) using 1
    exact funext fun y => by simp [i.2.2.1]; rfl
  · convert h6_b2 (ψ := ψ * χ) i (h3 (e ▸ rfl)) using 1
    exact funext fun y => by simp [i.2.2.1]; rfl
  · have e (c : V → ℂ_[p]) : (c ∘ k) ∘ k' ∘ g ∘ k = (c ∘ g) ∘ k := funext fun y => congrArg c (i.2.2.1 _)
    have := h4 _ (n g m)
    rw [e, e] at this
    have e2 : (S ((v ∘ g) ∘ k) ((c ∘ g) ∘ k) - S (v ∘ k) (c ∘ k) ∘ k' ∘ g ∘ k) ∘ k' = S ((v ∘ g) ∘ k) ((c ∘ g) ∘ k) ∘ k' - (S (v ∘ k) (c ∘ k) ∘ k') ∘ g := funext fun y => by simp [i.2.2.1]
    show S ((v ∘ g) ∘ k) ((c ∘ g) ∘ k) ∘ k' - (S (v ∘ k) (c ∘ k) ∘ k') ∘ g ∈ _
    rw [← e2]
    generalize S ((v ∘ g) ∘ k) ((c ∘ g) ∘ k) - S (v ∘ k) (c ∘ k) ∘ k' ∘ g ∘ k = w at this
    refine ⟨show (w ∘ k') ∘ k ∈ D by rw [h6_f (transport_symm₃ i)]; exact this.1, ?_⟩
    split_ifs with o
    · rw [if_pos (comp_hom_mem_coboundaries₂ k o)] at this
      exact h6_b2 (ψ := ψ * χ) i this.2
    · trivial
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G : Subgroup (MulAut Q)} {O U : Subgroup Q}
theorem h6_id {k k' : O →* O} (i : h6I k k') {g : MulAut Q} (m : g ∈ G) (e : ∀ y, (k y : Q) = g y) (nm : ∀ O', IsOpenCharacteristicSubgroup O' → ∀ d, G ≤ Subgroup.normalizer (dr (HomologyTrivialStabilizer p G O') d : Set _)) {I : Fa p O} (h : IsIdealFamily G I) : IsIdealFamily G (transportFamily k I) := by
  have n : HoldsForDeepGroups p G O fun N => ∀ g ∈ N, k' ∘ g ∘ k ∈ N := ⟨⊤, 0, ⟨isOpen_univ, fun _ _ _ _ => trivial⟩, fun O' _ d _ c _ ⟨u, a, b⟩ =>
    ⟨_, (Subgroup.mem_set_normalizer_iff.1 (nm O' c d (inv_mem m)) u).1 a, fun y => g.injective (by rw [Function.comp_apply, ← e, i.2.2.1, Function.comp_apply, b, e]; simp)⟩⟩
  have i2 : h6I (k.prodMap k) (k'.prodMap k') := ⟨i.1.prodMap i.1, i.2.1.prodMap i.2.1, fun y => Prod.ext (i.2.2.1 _) (i.2.2.1 _), fun y => Prod.ext (i.2.2.2 _) (i.2.2.2 _)⟩
  refine ⟨⟨saturation_transportFamily_of_saturated i h.1.1, ev_mono₃ (ev_and₂ n h.1.2) fun N a ψ c => h6_st i a.1 (a.2 _ (c.comp i.1))⟩, ev_mono₃ (ev_and₂ n h.2) fun N a => holdsOffThinSubset_mono (h6_th i2 a.2) fun Ψ _ _ s ψ χ u v => h6_sq i a.1 (s _ _ ?_ ?_)⟩
  · ext; simp [u]
  · ext; simp [v]
variable [IsTopologicalGroup Q] [CompactSpace Q]
theorem h6_inv (o : IsOpen (O : Set Q)) {k : O →* O} (h : ⇑k ∈ rs (U.map MulAut.conj) O) : ∃ k', h6I k k' := by
  obtain ⟨_, ⟨q, -, rfl⟩, e⟩ := h
  have := O.quotient_finite_of_isOpen o
  obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite q
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  have w : ∀ i : ℕ, ∀ y ∈ O, q ^ i * y * (q ^ i)⁻¹ ∈ O := fun i y a => by
    induction i with
    | zero => simpa
    | succ i s => convert (k ⟨_, s⟩).2 using 1; rw [e, MulAut.conj_apply]; group
  refine ⟨((MulAut.conj q⁻¹).toMonoidHom.comp O.subtype).codRestrict O fun y => ?_, continuous_induced_rng.2 ?_, Continuous.subtype_mk (show Continuous fun y : O => q⁻¹ * y * q⁻¹⁻¹ by fun_prop) _,
    fun y => Subtype.ext (by simp [e, mul_assoc]), fun y => Subtype.ext (by simp [e, mul_assoc])⟩
  · convert w n _ (mul_mem (mul_mem (inv_mem m) y.2) m) using 1
    show q⁻¹ * y * q⁻¹⁻¹ = _
    group
  · exact (show Continuous fun y : O => q * y * q⁻¹ by fun_prop).congr fun y => (e y).symm
end ProPGrothendieck.VirtuallySolubleAction
