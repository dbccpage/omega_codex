import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Trace.Subquotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Restriction.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.PureChains
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule LinearMap
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem exists_ne_zero_span_le_of_generic_le {R C J : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field C] (A B : Submodule R (J → R)) [Module.Finite R ↥(A ⊔ B)] {e : R →+* C} (g : Function.Injective e) (h : vs e A ≤ vs e B) :
    ∃ d ≠ 0, ∀ e : R →+* C, e d ≠ 0 → vs e A ≤ vs e B := by
  have : Module.Finite R B := finite_of_le_of_isNoetherianRing (T := A ⊔ B) le_sup_right
  have P : (Ideal.span {(0 : R)}).IsPrime := by simpa using Ideal.isPrime_bot
  obtain ⟨d, n, k⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P B (.inl rfl)
  obtain ⟨d', n', k'⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P (A ⊔ B) (.inl rfl)
  rw [zero_dvd_iff] at n n'
  have r := k' _ ((map_ne_zero_iff _ g).2 n')
  rw [valueSpan_sup, sup_eq_right.2 h, k _ ((map_ne_zero_iff _ g).2 n)] at r
  refine ⟨d * d', mul_ne_zero n n', fun f o => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at o
  exact (vs_mono₂ _ le_sup_left).trans (eq_of_le_of_finrank_eq (vs_mono₂ _ le_sup_right) ((k _ o.1).trans (r.trans (k' _ o.2).symm))).ge
theorem subquotient_trace_eq_of_iso {V W : Type} {S' S : Submodule ℂ_[p] (V → ℂ_[p])} {T' T : Submodule ℂ_[p] (W → ℂ_[p])} (f : (V → ℂ_[p]) →ₗ[ℂ_[p]] W → ℂ_[p]) {k : V → V} {k' : W → W} (e : ∀ c, f (c ∘ k) = f c ∘ k')
    (s : ∀ c ∈ S, c ∘ k ∈ S) (t' : ∀ c ∈ T', c ∘ k' ∈ T') (t : ∀ c ∈ T, c ∘ k' ∈ T) (a : S.map f ≤ T) (b : T ≤ S.map f ⊔ T') (i : ∀ c ∈ S, f c ∈ T' ↔ c ∈ S') : ts S' S k = ts T' T k' := by
  let A : End ℂ_[p] (T.map T'.mkQ) := (T'.mapQ T' (funLeft _ _ k') t').restrict (by rintro _ ⟨c, m, rfl⟩; exact ⟨_, t c m, rfl⟩)
  rw [subquotient_trace_eq_trace_of_model t (submoduleMap_surjective _ _) (fun c => Subtype.ext_iff.trans (Quotient.mk_eq_zero _)) (a := A) fun _ => rfl]
  refine subquotient_trace_eq_trace_of_model s (g := (T'.mkQ ∘ₗ f ∘ₗ S.subtype).codRestrict (T.map T'.mkQ) fun c => mem_map_of_mem (a (mem_map_of_mem c.2))) ?_ (fun c => Subtype.ext_iff.trans ((Quotient.mk_eq_zero _).trans (i c c.2))) fun c => Subtype.ext (congrArg T'.mkQ (e c).symm)
  rintro ⟨_, c, m, rfl⟩
  obtain ⟨_, ⟨d, u, rfl⟩, w, v, rfl⟩ := mem_sup.1 (b m)
  exact ⟨⟨d, u⟩, Subtype.ext ((Submodule.Quotient.eq _).2 (by simpa using v))⟩
section
variable {V W : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] {ψ : Pt p V} {ω : Pt p W} {N : Set (V → V)} {N' : Set (W → W)}
omit [TopologicalSpace V] [TopologicalSpace W] in
theorem Dw_comp_of_eq {l D} (h : IsDerivationAlong₅ ψ l D) (j : W → V) (e : ∀ y, ω y = ψ (j y)) : IsDerivationAlong₅ ω (l ∘ j) D := ⟨h.1, fun a u v x y => h.2 (fun n => (a n).mapDomain j) u v
  (x.congr fun n => by rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]; simp only [e]) (y.congr fun n => by rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]; simp only [e]; rfl)⟩
theorem Kw_iff_Kw_comp_of_traces_eq {S' S T' T} (h : ∀ l ∈ ContinuousTwistedCocycles (1 : Pt p V), ∀ D, IsDerivationAlong₅ ψ l D → (Kw N ψ S' S l ↔ ∀ k ∈ N, D (ts S' S k) = 0)) (h' : ∀ l ∈ ContinuousTwistedCocycles (1 : Pt p W), ∀ D, IsDerivationAlong₅ ω l D → (Kw N' ω T' T l ↔ ∀ k ∈ N', D (ts T' T k) = 0))
    (j : W → V) (e : ∀ y, ω y = ψ (j y)) (r : ts S' S '' N = ts T' T '' N') {l} (m : l ∈ ContinuousTwistedCocycles (1 : Pt p V)) (m' : l ∘ j ∈ ContinuousTwistedCocycles (1 : Pt p W)) (d : ∃ D, IsDerivationAlong₅ ψ l D) : Kw N ψ S' S l ↔ Kw N' ω T' T (l ∘ j) := by
  obtain ⟨D, d⟩ := d
  rw [h l m D d, h' _ m' D (Dw_comp_of_eq d j e), ← Set.forall_mem_image (p := (D · = 0)), r, Set.forall_mem_image]
variable [IsDomain (Br p V)]
theorem mem_annihilator_of_holdsOffThinSet (H : hbN p N) {M' M : Fa p V} (s' : sat M' = M') (s : sat M = M) {b : Pt p V → (V → V) →₀ ℂ_[p]} (b1 : ∀ k, (b · k) ∈ BoundedCharacterFunctions p V) (b2 : (⋃ ψ, ((b ψ).support : Set (V → V))).Finite)
    (t : HoldsOffThinSet fun ψ => b ψ ∈ an N (M' ψ) (M ψ)) (c : Continuous ψ) : b ψ ∈ an N (M' ψ) (M ψ) := by
  have sp (χ : Pt p V) (c : Continuous χ) : ↑(b χ).support ⊆ N := fun k m => by
    obtain ⟨_, -, -, u, v⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain t (R' := fun χ => b χ k ≠ 0) ⟨_, b1 k, ⟨χ, trivial, c, Finsupp.mem_support_iff.1 m⟩, fun _ _ _ => id⟩)
    exact u.1 (Finsupp.mem_support_iff.2 v)
  refine ⟨sp ψ c, ?_⟩
  simp only [← c0_ac]
  rw [← s, ← s']
  refine (sup_le (fun d m => mem_sup_left (c0_as (st_bc_of_hbN H c) (sp ψ c) m)) (span_le.2 ?_) : _ ≤ (sat M' ψ).comap (combinationAction (b ψ)))
  rintro _ ⟨σ, u, v, w, rfl⟩
  refine mem_sup_right (subset_span ⟨fun χ => combinationAction (b χ) (σ χ), fun y => ?_, fun χ c => c0_as (stable_cocycles_of_characterPreserving H c) (sp χ c) (v χ c), holdsOffThinSubset_mono (Th_and_of_isDomain t w) fun χ _ _ o => Set.mem_of_eq_of_mem (c0_ac (b χ) _) (o.1.2 _ o.2), rfl⟩)
  convert sum_mem fun k (_ : k ∈ b2.toFinset) => mul_mem_boundedFunctions (b1 k) (u (k y)) using 1
  refine funext fun χ => ?_
  beta_reduce
  rw [c0_ac, Finsupp.sum_of_support_subset _ (s := b2.toFinset) (fun k m => b2.mem_toFinset.2 (Set.mem_iUnion.2 ⟨χ, m⟩)) _ (by simp)]
  simp
end
variable {Q : Type} [Group Q] [TopologicalSpace Q] {U O U₁ : Subgroup Q} {K : Subgroup (MulAut Q)}
theorem smul_add_smul_restrict_mem_cocycles_one (h : U ≤ U₁) {l m : Q → ℂ_[p]} (a : IsZeroExtendedHom U₁ l) (b : IsZeroExtendedHom U₁ m) (s t : ℂ_[p]) : (s • l + t • m) ∘ (↑) ∈ ContinuousTwistedCocycles (1 : Pt p U) :=
  mem_Zc_iff_continuous_cocycle.2 ⟨((a.1.const_smul s).add (b.1.const_smul t)).comp continuous_subtype_val, fun u v => by simp [a.2.2 _ (h u.2) _ (h v.2), b.2.2 _ (h u.2) _ (h v.2)]; ring⟩
theorem exists_restriction_comp_inclusion_eq (a : h3A p K U) (b : h3A p K O) (h : O ≤ U) : (∀ k ∈ rs K U, ∃ k' ∈ rs K O, k ∘ Subgroup.inclusion h = Subgroup.inclusion h ∘ k') ∧ ∀ k' ∈ rs K O, ∃ k ∈ rs K U, k ∘ Subgroup.inclusion h = Subgroup.inclusion h ∘ k' := by
  obtain ⟨r, e, a⟩ := a
  obtain ⟨r', e', b⟩ := b
  exact ⟨fun k ⟨g, m, o⟩ => ⟨_, e'.ge ⟨⟨g, m⟩, rfl⟩, funext fun y => Subtype.ext ((o _).trans ((b ⟨g, m⟩).2.1 y).symm)⟩, fun k ⟨g, m, o⟩ => ⟨_, e.ge ⟨⟨g, m⟩, rfl⟩, funext fun y => Subtype.ext (((a ⟨g, m⟩).2.1 _).trans (o y).symm)⟩⟩
theorem exists_common_step_of_restriction (a : h3A p K U) (b : h3A p K O) (h : O ≤ U) (c : Continuous (Subgroup.inclusion h)) {ψ : Pt p U} [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] {X C} (x : IsStableCocycleSubmodule (rs K U) ψ X) 
    (y : IsStableCocycleSubmodule (rs K O) (ψ.comp (Subgroup.inclusion h)) C) (n : ¬ X.map (funLeft _ _ (Subgroup.inclusion h)) ≤ C) : ∃ T T', IsSimpleStep₃ (rs K U) ψ T X ∧ C ≤ T' ∧
      IsSimpleStep₃ (rs K O) (ψ.comp (Subgroup.inclusion h)) T' (X.map (funLeft _ _ (Subgroup.inclusion h)) ⊔ C) ∧ ts T X '' rs K U = ts T' (X.map (funLeft _ _ (Subgroup.inclusion h)) ⊔ C) '' rs K O := by
  obtain ⟨p1, p2⟩ := exists_restriction_comp_inclusion_eq a b h
  set f := funLeft ℂ_[p] ℂ_[p] (Subgroup.inclusion h)
  have fk {k k'} (e : k ∘ Subgroup.inclusion h = Subgroup.inclusion h ∘ k') d : f (d ∘ k) = f d ∘ k' := congrArg (d ∘ ·) e
  have dn {Y} (y : IsStableCocycleSubmodule (rs K O) (ψ.comp (Subgroup.inclusion h)) Y) : IsStableCocycleSubmodule (rs K U) ψ (X ⊓ Y.comap f) := ⟨le_inf x.1 fun d m => y.1 (comp_hom_mem_coboundaries₂ _ m), inf_le_left.trans x.2.1, fun k m d o =>
    let ⟨k', u, e⟩ := p1 k m; ⟨x.2.2 k m d o.1, show f _ ∈ Y from fk e d ▸ y.2.2 k' u _ o.2⟩⟩
  have up {Y} (w : IsStableCocycleSubmodule (rs K U) ψ Y) : IsStableCocycleSubmodule (rs K O) (ψ.comp (Subgroup.inclusion h)) (Y.map f ⊔ C) := ⟨le_sup_of_le_right y.1, sup_le (map_le_iff_le_comap.2 fun d m => comp_hom_mem_cocycles₃ c (w.2.1 m)) y.2.1, fun k' u =>
    let ⟨k, m, e⟩ := p2 k' u
    (sup_le (map_le_iff_le_comap.2 fun d o => mem_sup_left ⟨_, w.2.2 k m d o, fk e d⟩) fun d o => mem_sup_right (y.2.2 k' u d o) : _ ≤ (Y.map f ⊔ C).comap (funLeft _ _ k'))⟩
  obtain ⟨T, l, t⟩ := c0_co (dn y) x (inf_lt_left.2 (mt map_le_iff_le_comap.2 n))
  have i d (m : d ∈ X) : f d ∈ T.map f ⊔ C ↔ d ∈ T := ⟨fun o => by
    obtain ⟨_, ⟨u, v, rfl⟩, w, q, r⟩ := mem_sup.1 o
    simpa using add_mem v (l (show d - u ∈ X ⊓ C.comap f from ⟨sub_mem m (t.2.2.1.le v), show f _ ∈ C by rw [map_sub, ← r, add_sub_cancel_left]; exact q⟩)), fun o => mem_sup_left ⟨d, o, rfl⟩⟩
  have tf {k k'} (m : k ∈ rs K U) (u : k' ∈ rs K O) (e : k ∘ Subgroup.inclusion h = Subgroup.inclusion h ∘ k') :=
    subquotient_trace_eq_of_iso f (fk e) (x.2.2 k m) ((up t.1).2.2 k' u) ((up x).2.2 k' u) le_sup_left (sup_le_sup_left le_sup_right _) i
  refine ⟨T, _, t, le_sup_right, ⟨up t.1, up x, (sup_le_sup_right (map_mono t.2.2.1.le) _).lt_of_ne fun o => t.2.2.1.not_ge fun d m => (i d m).1 (o.ge (mem_sup_left ⟨d, m, rfl⟩)), fun Y w u v => v.antisymm ?_⟩,
    Set.Subset.antisymm (by rintro _ ⟨k, m, rfl⟩; exact let ⟨k', u, e⟩ := p1 k m; ⟨k', u, (tf m u e).symm⟩) (by rintro _ ⟨k', u, rfl⟩; exact let ⟨k, m, e⟩ := p2 k' u; ⟨k, m, tf m u e⟩)⟩
  refine sup_le (map_le_iff_le_comap.2 ((t.2.2.2 _ (dn w) ((le_inf t.2.2.1.le (map_le_iff_le_comap.1 (le_sup_left.trans u.le))).lt_of_ne fun o => u.not_ge fun d m => ?_) inf_le_left).ge.trans inf_le_right)) (le_sup_right.trans u.le)
  obtain ⟨_, ⟨e, q, rfl⟩, r, s, rfl⟩ := mem_sup.1 (v m)
  exact add_mem (mem_sup_left ⟨e, o.ge ⟨q, (add_mem_cancel_right (u.le (mem_sup_right s))).1 m⟩, rfl⟩) (mem_sup_right s)
theorem map_funLeft_inclusion_le_key (a : h3A p K U) (b : h3A p K O) (h : O ≤ U) (le : U ≤ U₁) {ψ : Pt p U} [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] {ω} (e : ω = ψ.comp (Subgroup.inclusion h)) {X C M} (x : IsStableCocycleSubmodule (rs K U) ψ X) (y : IsStableCocycleSubmodule (rs K O) ω C)
    (k1 : ∀ S' S, IsSimpleStep₃ (rs K U) ψ S' S → ∀ l ∈ ContinuousTwistedCocycles (1 : Pt p U), ∀ D, IsDerivationAlong₅ ψ l D → (Kw (rs K U) ψ S' S l ↔ ∀ k ∈ rs K U, D (ts S' S k) = 0))
    (k2 : ∀ S' S, IsSimpleStep₃ (rs K O) ω S' S → ∀ l ∈ ContinuousTwistedCocycles (1 : Pt p O), ∀ D, IsDerivationAlong₅ ω l D → (Kw (rs K O) ω S' S l ↔ ∀ k ∈ rs K O, D (ts S' S k) = 0)) (dx : ∀ l ∈ ContinuousTwistedCocycles (1 : Pt p U), ∃ D, IsDerivationAlong₅ ψ l D) {t : Prop}
    (w : ∀ T, IsSimpleStep₃ (rs K U) ψ T X → (R2' U₁ (rs K U) ψ T X ↔ t)) (lm : X.map (funLeft _ _ (Subgroup.inclusion h)) ⊔ C ≤ M) {β} (mb : β ∈ an (rs K O) C M)
    (z : ∀ S' S, IsSimpleStep₃ (rs K O) ω S' S → (R2' U₁ (rs K O) ω S' S ↔ ¬ ¬ t) → β ∉ an (rs K O) S' S) : X.map (funLeft _ _ (Subgroup.inclusion h)) ≤ C := by_contra fun n => by
  subst e
  obtain ⟨T, T', t1, t2, t3, t4⟩ := exists_common_step_of_restriction a b h (continuous_inclusion h) x y n
  refine z _ _ t3 (Iff.trans ?_ ((w T t1).trans not_not.symm)) ⟨mb.1, fun d m => t2 (mb.2 d (lm m))⟩
  refine exists₂_congr fun l m => and_congr_right fun u => and_congr_right fun u' => forall₂_congr fun r s => imp_congr_left (Iff.symm ?_)
  exact Kw_iff_Kw_comp_of_traces_eq (k1 _ _ t1) (k2 _ _ t3) (Subgroup.inclusion h) (fun _ => rfl) t4 (smul_add_smul_restrict_mem_cocycles_one le u u' r s) (smul_add_smul_restrict_mem_cocycles_one (h.trans le) u u' r s) (dx _ (smul_add_smul_restrict_mem_cocycles_one le u u' r s))
variable [IsTopologicalGroup Q] [CompactSpace Q] {G : Subgroup (MulAut Q)}
theorem comp_mem_family_of_mem_rs_conj (h8 : MulAut.conj.range ≤ G) (cr : IsOpenCharacteristicSubgroup U₁) (o : IsOpen (O : Set Q)) (fv : HasFreeFiniteRankHomology p O) (ek : HoldsForDeepAutomorphismGroups p G fun K => h3A p K O ∧ K ≤ HomologyTrivialStabilizer p G O ∧ G ≤ Subgroup.normalizer (K : Set (MulAut Q))) {M C : Fa p O} {t : Prop}
    (na : ∀ k : O →* O, ⇑k ∈ rs (U₁.map MulAut.conj) O → ∀ ψ : Pt p O, Continuous ψ → ∀ c ∈ M ψ, c ∘ k ∈ M (ψ.comp k)) (rc : IsRationalStableFamily G C) (lc : C ≤ M) (hc : HoldsForDeepGroups p G O fun N => HoldsOffThinSet fun ψ =>
    (∀ S', IsSimpleStep₃ N ψ S' (C ψ) → (R2' U₁ N ψ S' (C ψ) ↔ t)) ∧ ∀ S', ∀ S ≤ M ψ, C ψ ≤ S' → IsSimpleStep₃ N ψ S' S → (R2' U₁ N ψ S' S ↔ ¬ t)) (k : O →* O) (m : ⇑k ∈ rs (U₁.map MulAut.conj) O) (ψ : Pt p O) : ∀ c ∈ C ψ, c ∘ k ∈ C (ψ.comp k) := by
  have := h3_dom fv
  have fd := fun ψ => ((h3_fd fv).choose_spec ψ).1
  obtain ⟨k', i⟩ := h6_inv o m
  obtain ⟨_, ⟨q, mq, rfl⟩, e⟩ := id m
  have e' : ∀ y, (k' y : Q) = MulAut.conj q⁻¹ y := fun y => (MulAut.conj q).injective (by rw [← e, i.2.2.1]; simp [mul_assoc])
  have cq : ∀ q : Q, Continuous (MulAut.conj q) := fun q => show Continuous fun v => q * v * q⁻¹ by fun_prop
  have wq : ∀ q y : Q, MulAut.conj q y ∈ U₁ ↔ y ∈ U₁ := fun q y => ⟨fun a => by simpa [mul_assoc] using cr.2 _ (cq q⁻¹) _ a, cr.2 _ (cq q) y⟩
  obtain ⟨K, ⟨-, -, nm⟩, v, w⟩ := HoldsForDeepAutomorphismGroups.ex (HoldsForDeepAutomorphismGroups.and ek (ev_iff_ek_rs.1 (ev_and₂ rc.2 hc)))
  have nn : ∀ {k k' : O →* O} {q : Q}, (∀ y, (k y : Q) = MulAut.conj q y) → (∀ y, (k' y : Q) = MulAut.conj q⁻¹ y) → ∀ g ∈ rs K O, k' ∘ g ∘ k ∈ rs K O := fun {k k' q} e e' _ ⟨u, a, b⟩ =>
    ⟨_, (Subgroup.mem_set_normalizer_iff.1 (nm (h8 ⟨q⁻¹, rfl⟩)) u).1 a, fun y => by simp [e, e', b]⟩
  have n := nn e e'
  have n' := nn (q := q⁻¹) e' (by simpa only [inv_inv] using e)
  have j := transport_symm₃ i
  refine (rc.1.ge.trans ((sat_mono_of_holdsOffThinSet_le (holdsOffThinSubset_mono (Th_and_of_isDomain w (h6_th i w)) fun ψ _ c z => le_of_tops_annihilator_ne (v ψ c) (h6_st i n (v _ (c.comp i.1))) fun S' a b d => ?_)).trans_eq (saturation_transportFamily_of_saturated i rc.1))) ψ
  have cn := cn_comap_funLeft j n' n (ψ := ψ.comp k) (by rw [h6_c i]; exact b)
  have l : C ψ ⊔ transportFamily k C ψ ≤ transportFamily k M ψ := sup_le (fun x o => na k m ψ c x (lc ψ o)) (Submodule.comap_mono (lc _))
  have y := z.2.2 _ _ ((Submodule.comap_mono l).trans_eq (comap_funLeft_comap_funLeft j _)) ((comap_funLeft_comap_funLeft j _).ge.trans (Submodule.comap_mono le_sup_right)) cn
  have y1 : R2' U₁ (rs K O) ψ (S' ⊔ transportFamily k C ψ) (C ψ ⊔ transportFamily k C ψ) ↔ R2' U₁ (rs K O) ψ S' (C ψ) := by simp only [R2', Kw, transportFamily, d]
  refine not_iff_self (y.symm.trans (Iff.trans ⟨fun r => ?_, fun r => stepClass_comp_of_comap i n n' (cq q) (wq q) e (by rwa [comap_funLeft_comap_funLeft i, comap_funLeft_comap_funLeft i])⟩ (y1.trans (z.1.1 S' a))))
  have := stepClass_comp_of_comap j n' n (cq q⁻¹) (wq q⁻¹) e' r
  rwa [h6_c i] at this
omit [CompactSpace Q] in
theorem commonFactor_holdsOffThinSet (h : O ≤ U) (fv : HasFreeFiniteRankHomology p U) (s1 : saturationProperties p U) (s2 : saturationProperties p O) {I : Type} [Fintype I] {x : I → O} {χ} (u : IsUniversalCharacterBasis (p := p) x χ) {X : Fa p U} {Y : Fa p O} (rc : sat X = X) (rc' : sat Y = Y) {ψ} (gp : IsGenericPointOf Set.univ ψ)
    (key : (X ψ).map (funLeft _ _ (Subgroup.inclusion h)) ≤ Y (ψ.comp (Subgroup.inclusion h))) : HoldsOffThinSet fun ψ => (X ψ).map (funLeft _ _ (Subgroup.inclusion h)) ≤ Y (ψ.comp (Subgroup.inclusion h)) := by
  have := h3_dom fv
  have := (boundedRingNoetherianFactorial_holds p U fv).1
  have cj : Continuous (Subgroup.inclusion h) := continuous_inclusion h
  obtain ⟨W, w1, w2⟩ := (s1 X fun _ => rc ▸ le_sup_left).2.1
  obtain ⟨W', w1', w2'⟩ := (s2 Y fun _ => rc' ▸ le_sup_left).2.1
  rw [rc] at w2
  rw [rc'] at w2'
  choose φ f1 f2 using exists_boundedFunction_eq_value (p := p) (V := O)
  let B := span (Br p U) ((fun s y => bq (comp_hom_mem_boundedFunctions cj (f1 (s y)))) '' (W' : Set (O → Br p O)))
  have e1 (Ψ : ContinuousCharacterPoint p U) : vs (vl Ψ) (W.map (funLeft _ _ (Subgroup.inclusion h))) = (X Ψ.1).map (funLeft _ _ (Subgroup.inclusion h)) := by
    rw [w2, vs, vs, Submodule.map_span, map_coe, Set.image_image, Set.image_image]; rfl
  have e2 (Ψ : ContinuousCharacterPoint p U) : vs (vl Ψ) B = Y (Ψ.1.comp (Subgroup.inclusion h)) := by
    rw [valueSpan_span, w2' ⟨_, Ψ.2.comp cj⟩, Set.image_image]
    exact congrArg _ (Set.image_congr fun s _ => funext fun y => f2 (s y) ⟨_, Ψ.2.comp cj⟩)
  have : Module.Finite (Br p U) ↥(W.map (funLeft _ _ (Subgroup.inclusion h)) ⊔ B) := finite_of_comp_eq_zero_imp x fun s m z => funext fun y => boundedFunctionRing_ext fun Ψ => congrFun (cocycle_eq_zero_of_comp_eq_zero u (vl Ψ ∘ s) (ψ := Ψ.1.comp (Subgroup.inclusion h)) (by
    have := comp_mem_valueSpan (vl Ψ) m
    rw [valueSpan_sup, e1, e2] at this
    exact sup_le (by rintro _ ⟨d, m, rfl⟩; exact comp_hom_mem_cocycles₃ cj (h3_sz Ψ.2 ((congrFun rc _).ge m))) ((congrFun rc' _).ge.trans (h3_sz (Ψ.2.comp cj))) this) (by rw [Function.comp_assoc, z]; ext; simp)) y |>.trans (map_zero _).symm
  obtain ⟨d, n, k⟩ := exists_ne_zero_span_le_of_generic_le _ B (Gp_univ_iff_value_injective (Ψ := ⟨ψ, gp.2.1⟩).1 gp) (by rwa [e1, e2])
  exact Th_iff_exists_ne_zero_function.2 ⟨d, n, fun Ψ o => by simpa only [e1, e2] using k _ o⟩
theorem constituentPartsRise_holds : ConstituentPartsRise := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₁ h8 cr t0 M C t ri hC
  have hc := (h3_c primitivesFromValuesAndPairing_holds (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₁ h8 cr).2.2
  have hb := fun U l o => (eventually_commutator_of_eventually p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₁ h8 cr U l o).1
  have kw := stepsDeterminedByTraces_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₁ h8 cr
  have uv := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5
  generalize κ.range = G at *
  refine ⟨fun O le o k m ψ _ => comp_mem_family_of_mem_rs_conj h8 cr o (hc O o).1 (hc O o).2.2.2.2.2.2 (ri.1 O le o) (hC O le o).1 (hC O le o).2.1 (hC O le o).2.2 k m ψ, fun U le o => ⟨(hC U le o).1, fun O h => ?_⟩⟩
  have lO := h.2.1.trans le
  obtain ⟨fv, -, s1, -, n1, -, ek⟩ := hc U o
  obtain ⟨fv', -, s2, -, -, -, ek'⟩ := hc O h.1
  obtain ⟨rc, lc, hc⟩ := hC U le o
  obtain ⟨rc', lc', hc'⟩ := hC O lO h.1
  have := h3_dom fv
  have := h3_dom fv'
  have cj : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  have oo : IsOpen (O.subgroupOf U : Set U) := h.1.preimage continuous_subtype_val
  have kz (ζ : Pt p U) (z : ζ.comp (Subgroup.inclusion h.2.1) = 1) : O.subgroupOf U ≤ ζ.ker := fun y m => MonoidHom.mem_ker.2 (DFunLike.congr_fun z ⟨y, m⟩)
  suffices HoldsOffThinSet fun ψ => (C U ψ).map (funLeft _ _ (Subgroup.inclusion h.2.1)) ≤ C O (ψ.comp (Subgroup.inclusion h.2.1)) from
    holdsOffThinSubset_mono (h3_tr fv oo this) fun ψ _ _ r => iSup₂_le fun ζ z => by simpa only [MonoidHom.mul_comp, z, mul_one] using r ζ (kz ζ z)
  obtain ⟨ψ, gp⟩ := exists_general_point_univ fv
  have c := gp.2.1
  obtain ⟨_, x, _, u⟩ := uv O h.1
  refine commonFactor_holdsOffThinSet h.2.1 fv s1 s2 (ub_of_uv h2 u) rc.1 rc'.1 gp ?_
  have rm := (ri.2 O lO h.1).1
  obtain ⟨K, ⟨⟨a1, a2, -⟩, a3, a4, -⟩, ⟨v, w⟩, v', v'', β, b1, b2, b3, b4⟩ := HoldsForDeepAutomorphismGroups.ex (HoldsForDeepAutomorphismGroups.and (HoldsForDeepAutomorphismGroups.and ek ek') (HoldsForDeepAutomorphismGroups.and (ev_iff_ek_rs.1 (ev_and₂ rc.2 hc)) (ev_iff_ek_rs.1 (ev_and₂ rc'.2 (ev_and₂ rm.2
    (t0 U le o O h _ _ (¬ t) rc' rm lc' (ev_mono₃ hc' fun _ r => holdsOffThinSubset_mono r fun _ _ _ => And.right)))))))
  have := ((h3_fd fv).choose_spec ψ).1
  have c' := c.comp cj
  have ne : ψ.comp (Subgroup.inclusion h.2.1) ≠ 1 := fun z => gp.2.2 _ (h3_tr fv oo n1) (h3i ψ) (fun y m => kz ψ z (inv_mem m)) ((mul_comm _ _).trans (h3_i ψ))
  refine map_funLeft_inclusion_le_key a1 a3 h.2.1 le rfl (v ψ c) (v' _ c') (fun _ _ r => (kw U le o K a2 ψ _ _ c (gp.2.2 _ n1) r).2) (fun _ _ r => (kw O lO h.1 K a4 _ _ _ c' ne r).2)
    (fun l m => (genericPointDerivations_holds p U fv _ ψ l m 0 (zero_mem _) gp).1 rfl) (gp.2.2 _ w).1 (sup_le ((map_mono (lc ψ)).trans (le_trans ?_ (gp.2.2 _ ((ri.2 U le o).2 O h)))) (lc' _))
    (mem_annihilator_of_holdsOffThinSet (hb O lO h.1 K a4) rc'.1 rm.1 b1 b2 b3 c') (gp.2.2 _ b4 _ rfl)
  exact le_iSup₂_of_le 1 rfl (by rw [mul_one])
end ProPGrothendieck.VirtuallySolubleAction
