import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.DerivedSeriesSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical MvPowerSeries.WithPiTopology
section
variable {C V Γ : Type} [Field C]
theorem mem_span_image_of_coefficients_mem_span {J W : Type} {Z : Submodule C (V → C)} {w : W → V → C} {x : J → V} {k : Γ → V → V} {ρ : Γ → End C Z} (hρ : ∀ g c, (ρ g c).1 = c.1 ∘ k g) (a : ∀ c ∈ Z, (∀ j, c (x j) = 0) → c = 0)
    (e : Z = span C (Set.range w)) {M : Set Γ} {g} (h : (fun z : W × J => w z.1 (k g (x z.2))) ∈ span C ((fun g (z : W × J) => w z.1 (k g (x z.2))) '' M)) : ρ g ∈ span C (ρ '' M) := by
  have b : ∀ s, w s ∈ Z := fun s => e.ge (subset_span ⟨s, rfl⟩)
  let L : End C Z →ₗ[C] W × J → C := LinearMap.pi fun z => LinearMap.proj (x z.2) ∘ₗ Z.subtype ∘ₗ LinearMap.applyₗ ⟨_, b z.1⟩
  have i : Function.Injective L := (injective_iff_map_eq_zero L).2 fun φ o => LinearMap.ext fun c => by
    have : Z ≤ (LinearMap.ker φ).map Z.subtype := e.le.trans (span_le.2 (by
      rintro _ ⟨s, rfl⟩
      exact ⟨⟨_, b s⟩, Subtype.ext (a _ (φ _).2 fun j => congrFun o (s, j)), rfl⟩))
    obtain ⟨c', u, w⟩ := this c.2
    rwa [← show c' = c from Subtype.ext w]
  have q : ∀ g, L (ρ g) = fun z : W × J => w z.1 (k g (x z.2)) := fun g => funext fun z => congrFun (hρ g _) _
  rw [← apply_mem_span_image_iff_mem_span i, Set.image_image]
  simpa only [q] using h
theorem exists_finsupp_comp_sub_sum_eq_zero [Group Γ] {I : Type} [Finite I] {Z : I → Submodule C (V → C)} {k : Γ → V → V} {ρ : ∀ i, Γ →* End C (Z i)} (hρ : ∀ i g c, (ρ i g c).1 = c.1 ∘ k g⁻¹) {n : ℕ} (n0 : 0 < n) (f : ∀ i, finrank C (Z i) = n)
    (M : Subgroup Γ) [M.Normal] (D : ℕ → Subgroup Γ) (c : ∀ k, D (k + 1) ≤ ⁅D k, D k⁆) (l : M ≤ D 0) (s : ∀ i, ∀ g ∈ D 0, ρ i g ∈ span C (ρ i '' M)) {g} (m : g ∈ D (n * n + 1)) :
    ∃ b : (V → V) →₀ C, ↑b.support ⊆ k '' M ∧ ∀ i, ∀ c ∈ Z i, c ∘ k g - (b.sum fun k a => a • c ∘ k) = 0 := by
  have : ∀ i, FiniteDimensional C (Z i) := fun i => .of_finrank_pos (n0.trans_eq (f i).symm)
  have h := mem_span_image_of_mem_chain_succ (A := fun i => End C (Z i)) (n := n * n) (fun i => by rw [finrank_linearMap, f]) (MonoidHom.pi ρ) M D c l s (inv_mem m)
  let v : (V → V) → ∀ i, Z i → V → C := fun k i c => c.1 ∘ k
  let L : (∀ i, End C (Z i)) →ₗ[C] ∀ i, Z i → V → C := LinearMap.pi fun i => LinearMap.pi fun c => (Z i).subtype ∘ₗ LinearMap.applyₗ c ∘ₗ LinearMap.proj i
  have q : ∀ g, L (MonoidHom.pi ρ g) = v (k g⁻¹) := fun g => funext fun i => funext (hρ i g)
  have u : v (k g⁻¹⁻¹) ∈ span C (v '' (k '' M)) := span_mono (by
    rintro _ ⟨_, ⟨k, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, inv_mem m, rfl⟩, (q k).symm⟩) (q _ ▸ apply_mem_span_image_of_mem_span L h)
  obtain ⟨b, m, e⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 u
  refine ⟨b, m, fun i c o => ?_⟩
  have := congrFun (congrFun e i) ⟨c, o⟩
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, inv_inv, v] at this
  rw [Finsupp.sum, this, sub_self]
theorem exists_monotone_rank_specialisation_mem_span {A J : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] (t : Γ → J → A) [Module.Finite A (span A (Set.range t))] : ∃ rk : Set Γ → ℕ, Monotone rk ∧ ∀ K M, M ⊆ K → rk K ≤ rk M →
    ∃ d ≠ 0, ∀ e : A →+* C, e d ≠ 0 → ∀ g ∈ K, e ∘ t g ∈ span C ((fun g => e ∘ t g) '' M) := by
  have f : ∀ K : Set Γ, Module.Finite A (span A (t '' K)) := fun K => .of_injective _ (inclusion_injective (span_mono (Set.image_subset_range t K)))
  have P : (Ideal.span {(0 : A)}).IsPrime := by simpa using Ideal.isPrime_bot
  refine ⟨fun K => finrank A (span A (t '' K)), fun M K l => finrank_mono (span_mono (Set.image_mono l)), fun K M l o => ?_⟩
  obtain ⟨d, d0, h⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P (span A (t '' K)) (.inl rfl)
  obtain ⟨d', d1, h'⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P (span A (t '' M)) (.inl rfl)
  refine ⟨d * d', mul_ne_zero (mt zero_dvd_iff.2 d0) (mt zero_dvd_iff.2 d1), fun e n g m => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have q : vs e (span _ (t '' M)) = vs e (span _ (t '' K)) := eq_of_le_of_finrank_le (span_mono (Set.image_mono (span_mono (Set.image_mono l)))) (by rw [h _ n.1, h' _ n.2]; exact o)
  have := q.ge (comp_mem_valueSpan e (subset_span ⟨g, m, rfl⟩))
  rwa [valueSpan_span, Set.image_image] at this
theorem finite_span_range_of_combination {A J W : Type} [CommRing A] [IsNoetherianRing A] [Fintype J] (t : Γ → W × J → A) (u : W → J → A) (h : ∀ g j, ∃ α : J → A, ∀ s, t g (s, j) = ∑ i, α i * u s i) : Module.Finite A (span A (Set.range t)) := by
  choose α h using h
  let T : (J × J → A) →ₗ[A] W × J → A := LinearMap.pi fun z => ∑ i, u z.1 i • LinearMap.proj (z.2, i)
  exact .of_injective _ (inclusion_injective (p' := LinearMap.range T) (span_le.2 (by
    rintro _ ⟨k, rfl⟩
    exact ⟨fun j => α k j.1 j.2, funext fun z => .trans (by simp [T, mul_comm]) (h k z.2 z.1).symm⟩)))
end
variable {p : ℕ} [Fact p.Prime]
theorem exists_le_cr_of_proP {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {g : ℕ} {a b : Fin g → Q} (hP : ProP p Q) (h : IsProPSurfaceGroup p a b) (O : OpenSubgroup Q) :
    ∃ N ≤ O.toSubgroup, IsOpenCharacteristicSubgroup N := by
  have := Subgroup.finiteIndex_of_finite_quotient (H := O.toSubgroup)
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ O.isClosed)
  have := QuotientGroup.discreteTopology o
  let H := {t : Q →* Q ⧸ O.toSubgroup.normalCore // IsLocallyConstant t}
  have : Finite H := Finite.of_injective (fun t : H => t.1 ∘ Sum.elim a b) fun t t' e => Subtype.ext (MonoidHom.ext
    (SurfaceGroupOuterActions.M.mk_dense hP h (t.1.eqLocus t'.1) (isClosed_eq t.2.continuous t'.2.continuous) (congrFun e)))
  exact ⟨⨅ t : H, t.1.ker, fun u m => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff u).1
    (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩)),
    by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => q.2 {1}, fun κ c u m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ.toMonoidHom, t.2.comp_continuous c⟩⟩
theorem dr_le_dr_of_le {Q : Type} [Group Q] {K K' : Subgroup (MulAut Q)} (h : K ≤ K') {d d' : ℕ} (l : d' ≤ d) : dr K d ≤ dr K' d' := by
  rintro _ ⟨k, m, rfl⟩
  exact ⟨_, derivedSeries_antitone K' l (map_derivedSeries_le_derivedSeries (Subgroup.inclusion h) d ⟨k, m, rfl⟩), rfl⟩
section
variable {V Γ : Type} [Group V] [TopologicalSpace V] [Group Γ] (r : Γ →* MulAut V) (hr : ∀ k, Continuous (r k) ∧ ∀ ψ : Pt p V, Continuous ψ → ∀ y, ψ (r k y) = ψ y)
def unR (Ψ : ContinuousCharacterPoint p V) : Γ →* End ℂ_[p] (ContinuousTwistedCocycles Ψ.1) where
  toFun k := (LinearMap.funLeft _ _ (r k⁻¹)).restrict fun _ m => comp_mem_continuousTwistedCocycles₂ (hr _).1 (map_mul _) ((hr _).2 _ Ψ.2) m
  map_one' := LinearMap.ext fun c => Subtype.ext (funext fun y => congrArg c.1 (by simp))
  map_mul' k k' := LinearMap.ext fun c => Subtype.ext (funext fun y => congrArg c.1 (by simp))
theorem exists_rank_th_unR_mem_span [IsDomain (Br p V)] [IsNoetherianRing (Br p V)] {J : Type} [Fintype J] {x : J → V} (W : Set (V → Br p V)) (a : ∀ y, ∃ α : J → Br p V, ∀ Ψ : ContinuousCharacterPoint p V, ∀ c ∈ ContinuousTwistedCocycles Ψ.1, c y = ∑ i, vl Ψ (α i) * c (x i))
    (b : ∀ Ψ : ContinuousCharacterPoint p V, ∀ s ∈ W, vl Ψ ∘ s ∈ ContinuousTwistedCocycles Ψ.1) : ∃ rk : Subgroup Γ → ℕ, Monotone rk ∧ ∀ K M, M ≤ K → rk K ≤ rk M →
      HoldsOffThinSet fun ψ => ∀ c, ContinuousTwistedCocycles ψ = span _ ((vl ⟨ψ, c⟩ ∘ ·) '' W) → ∀ g ∈ K, unR r hr ⟨ψ, c⟩ g ∈ span ℂ_[p] (unR r hr ⟨ψ, c⟩ '' M) := by
  choose α a using a
  have := finite_span_range_of_combination (fun (k : Γ) (z : W × J) => z.1.1 (r k⁻¹ (x z.2))) (fun s i => s.1 (x i)) fun g j => ⟨α (r g⁻¹ (x j)), fun s => boundedFunctionRing_ext fun Ψ => (a _ Ψ _ (b Ψ _ s.2)).trans (by simp only [map_sum, map_mul, Function.comp_apply])⟩
  obtain ⟨rk, mo, h⟩ := exists_monotone_rank_specialisation_mem_span (C := ℂ_[p]) fun (k : Γ) (z : W × J) => z.1.1 (r k⁻¹ (x z.2))
  refine ⟨fun K => rk K, fun M K l => mo l, fun K M l o => ?_⟩
  obtain ⟨d, d0, h⟩ := h K M l o
  refine Th_iff_exists_ne_zero_function.2 ⟨d, d0, fun Ψ n c e g m => mem_span_image_of_coefficients_mem_span (w := fun s : W => vl Ψ ∘ s.1) (x := x) (k := fun g => r g⁻¹) (fun _ _ => rfl) (fun c m o => funext fun y => ?_) (by rwa [Set.image_eq_range] at e) (h _ n g m)⟩
  simp [a y Ψ c m, o]
theorem holdsOffThinSet_translate {ζ : Pt p V} (z : ζ ∈ FiniteOrderCharacters₂ p V) (tr : ∀ φ ∈ BoundedCharacterFunctions p V, φ ∘ (· * ζ) ∈ BoundedCharacterFunctions p V) {R : Pt p V → Prop} (h : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => R (ψ * ζ) := by
  obtain ⟨φ, f, ⟨ψ, -, c, n⟩, w⟩ := h
  have z : IsLocallyConstant ζ := z
  refine ⟨_, tr φ f, ⟨ψ * (invMonoidHom.comp ζ), trivial, c.mul (z.comp (·⁻¹)).continuous, ?_⟩, fun χ _ k o => w _ trivial (k.mul z.continuous) o⟩
  have : ψ * invMonoidHom.comp ζ * ζ = ψ := MonoidHom.ext fun y => by simp [((Group.isUnit y).map ζ).ne_zero]
  rwa [Function.comp_apply, this]
theorem holdsOffThinSet_derived_span_le_translates [IsDomain (Br p V)] {I : Type} [Finite I] (ζ : I → Pt p V) (z : ∀ i, ζ i ∈ FiniteOrderCharacters₂ p V) (tr : ∀ i, ∀ φ ∈ BoundedCharacterFunctions p V, φ ∘ (· * ζ i) ∈ BoundedCharacterFunctions p V) (M : Subgroup Γ) [M.Normal] (D : ℕ → Subgroup Γ)
    (c : ∀ k, D (k + 1) ≤ ⁅D k, D k⁆) (l : M ≤ D 0) {n : ℕ} (n0 : 0 < n) (th : HoldsOffThinSet fun ψ : Pt p V => finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = n ∧ ∀ c, ∀ g ∈ D 0, unR r hr ⟨ψ, c⟩ g ∈ span ℂ_[p] (unR r hr ⟨ψ, c⟩ '' M)) :
    HoldsOffThinSet fun ψ => LiesInSpanOnPointSum ((fun k => ⇑(r k)) '' D (n * n + 1)) ((fun k => ⇑(r k)) '' M) fun i => ψ * ζ i := by
  refine holdsOffThinSubset_mono (holdsOffThinSet_forall_finite Set.finite_univ fun i _ => holdsOffThinSet_translate (z i) (tr i) th) fun ψ _ cψ o => ?_
  rintro _ ⟨k, m, rfl⟩
  obtain ⟨b, u, w⟩ := exists_finsupp_comp_sub_sum_eq_zero (k := fun k => ⇑(r k)) (ρ := fun i => unR r hr ⟨ψ * ζ i, cψ.mul (z i).continuous⟩) (fun _ _ _ => rfl) n0 (fun i => (o i trivial).1) M D c l (fun i => (o i trivial).2 _) m
  exact ⟨b, u, fun i c m => (w i c m).symm ▸ zero_mem _⟩
end
theorem holdsOffThinSet_ne_one_of_universal {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x χ) : HoldsOffThinSet fun ψ : Pt p U => ψ ≠ 1 := by
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨ev, c, e, -⟩ := exists_continuous_eval_hasSum (fun _ : Fin h ⊕ Fin h => (p : ℂ_[p])) fun _ => p1
  let y := x (.inl ⟨0, two_pos.trans_le u.2.1.1⟩)
  refine ⟨_, sub_mem (character_apply_mem_boundedFunctions y) (character_apply_mem_boundedFunctions 1), ⟨ev.toMonoidHom.comp χ, trivial, c.comp u.2.2.1, ?_⟩, fun ψ _ _ n e => n (by simp [e])⟩
  simpa [y, u.2.2.2, e] using (Fact.out : p.Prime).ne_zero
theorem spansStabiliseUniformly_of_deepGroupProperties (_ : BoundedFunctionRingProperties) (_ : NormalSubgroupsSpanOnConstituents) (ke : DeepGroupProperties) : SpansStabiliseUniformly := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ k1 k2 U₀ k3 k4 U le o
  replace ke := fun U l o => (ke p Q g a b G₀ h1 h2 h3 h4 h5 E κ k1 k2 U₀ k3 k4 U l o).2
  generalize κ.range = G at *
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U o
  have fv := fv_holds₂ (ub_of_uv h2 u)
  have := fv.1
  obtain ⟨_, ⟨_, -⟩, -, -, -, tr⟩ := boundedRingNoetherianFactorial_holds p U fv
  obtain ⟨-, z1, z2⟩ := sectionsFoxVectorsFibres_holds p Q g a b G₀ h1 h2 h3 h4 h5 U h x χ U u fv (uc p U) ⟨id, 1, continuous_id, IsLocallyConstant.const _, fun Ψ y => (mul_one _).symm⟩
  obtain ⟨O₀, l₀, c₀⟩ := exists_le_cr_of_proP h2 h3 ⟨U, o⟩
  obtain ⟨r, -, hr⟩ := (ke U le o O₀ l₀ c₀).2.2 _ le_rfl
  have e : ∀ Ψ : ContinuousCharacterPoint p U, Ψ.1 = (vl Ψ).toMonoidHom.comp (uc p U) := fun Ψ => MonoidHom.ext fun _ => rfl
  have z3 := fun Ψ => (z2 Ψ _ (e Ψ)).2.1
  simp only [← e] at z1
  obtain ⟨rk, mo, t⟩ := exists_rank_th_unR_mem_span r (fun k => ⟨(hr k).1, (hr k).2.2⟩) (CocycleSectionsAlongFamily (uc p U)) (fun y => (z1 y).imp fun _ h => h.2) fun Ψ => (z2 Ψ _ (e Ψ)).1
  let D : Subgroup Q → ℕ → Subgroup (HomologyTrivialStabilizer p G U) := fun O d => (dr (HomologyTrivialStabilizer p G O) d).subgroupOf _
  have dl : ∀ O ≤ U, IsOpenCharacteristicSubgroup O → ∀ d, dr (HomologyTrivialStabilizer p G O) d ≤ HomologyTrivialStabilizer p G U := fun O l c d => (Subgroup.map_subtype_le _).trans (ke U le o O l c).1
  have dm : ∀ O ≤ U, IsOpenCharacteristicSubgroup O → ∀ O' ≤ O, IsOpenCharacteristicSubgroup O' → ∀ d, ∀ d' ≥ d, D O' d' ≤ D O d := fun O l c O' l' c' d d' m => Subgroup.comap_mono (dr_le_dr_of_le (ke O (l.trans le) c.1 O' l' c').1 m)
  have rd : ∀ O ≤ U, IsOpenCharacteristicSubgroup O → ∀ d, rs (dr (HomologyTrivialStabilizer p G O) d) U = (fun k => ⇑(r k)) '' D O d := fun O l c d => Set.ext fun k =>
    ⟨fun ⟨s, m, e⟩ => ⟨⟨s, dl O l c d m⟩, m, funext fun y => Subtype.ext (((hr _).2.1 y).trans (e y).symm)⟩, by rintro ⟨s, m, rfl⟩; exact ⟨s, m, (hr s).2.1⟩⟩
  obtain ⟨⟨O, d⟩, ⟨l, c⟩, mn⟩ := (measure fun z : Subgroup Q × ℕ => rk (D z.1 z.2)).wf.has_min {z | z.1 ≤ U ∧ IsOpenCharacteristicSubgroup z.1} ⟨(O₀, 0), l₀, c₀⟩
  refine ⟨O, d + ((2 * h - 1) * (2 * h - 1) + 1), c, fun O' l' d' m' c' => ⟨O', d', c', fun O'' l'' d'' m'' c'' I _ ζ z => ?_⟩⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le m'
  have l1 := l'.trans l
  have l2 := l''.trans l1
  have s1 := dm O' l1 c' O'' l'' c'' (d + j) d'' (by omega)
  have th := Th_and_of_isDomain (holdsOffThinSet_ne_one_of_universal u) (t _ _ s1 ((mo (dm O l c O' l' c' d _ (by omega))).trans (not_lt.1 (mn (O'', d'') ⟨l2, c''⟩))))
  have : (D O'' d'').Normal := Subgroup.normal_subgroupOf_of_le_normalizer (inf_le_left.trans ((ke U le o O'' l2 c'').2.1 d'').1)
  rw [rd _ l1 c', rd _ l2 c'', add_right_comm]
  refine holdsOffThinSet_derived_span_le_translates r (fun k => ⟨(hr k).1, (hr k).2.2⟩) ζ z (fun i => tr U id (· * ζ i) _ (z i) continuous_id fun _ _ => rfl) _ (fun k => D O' (d + j + k)) (fun k => ?_) s1 (by have := u.2.1.1; omega)
    (holdsOffThinSubset_mono th fun ψ _ c w => ⟨(z3 ⟨ψ, c⟩ w.1).2, fun c => w.2 c (z3 ⟨ψ, c⟩ w.1).1⟩)
  rw [← Subgroup.map_subtype_le_map_subtype, Subgroup.map_commutator]
  simp only [D, Subgroup.map_subgroupOf_eq_of_le (dl O' l1 c' _)]
  exact ((ke U le o O' l1 c').2.1 _).2.le
end ProPGrothendieck.VirtuallySolubleAction
