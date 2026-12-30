import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.SeparatingElement.SpanningSections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Descent

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V]
theorem mem_sat_of_Th_mem {s : Pt p V → V → ℂ_[p]} (m : ∀ y, (s · y) ∈ BoundedCharacterFunctions p V) (n : ∀ χ : Pt p V, Continuous χ → s χ ∈ ContinuousTwistedCocycles χ) {M : Fa p V} (t : HoldsOffThinSet fun χ => s χ ∈ M χ) (ψ) : s ψ ∈ sat M ψ := mem_sup_right (subset_span ⟨s, m, n, t, rfl⟩)
theorem sat_sat_cocycles : sat (sat ContinuousTwistedCocycles) = (sat ContinuousTwistedCocycles : Fa p V) := (i1_sat fun _ _ o _ => o).antisymm fun ψ => sup_le le_sup_left (span_le.2 (by
  rintro _ ⟨s, m, n, t, rfl⟩
  exact mem_sat_of_Th_mem m n (Th_of_forall_continuous fun φ _ => mem_sat_of_Th_mem m n t φ) ψ))
theorem saturation_cocycles_le {ψ : Pt p V} (c : Continuous ψ) : sat ContinuousTwistedCocycles ψ ≤ ContinuousTwistedCocycles ψ := sup_le (coboundaries_le_cocycles₂ c) (span_le.2 (by rintro _ ⟨s, -, m, -, rfl⟩; exact m ψ c))
theorem exists_bounded_cocycle_sections_spanning {I : Type} [Fintype I] {x : I → V} {μ s} (k : sectionsSpanOffHypersurface x vl (fun Ψ : ContinuousCharacterPoint p V => Ψ.1) μ s) : ∃ f : I → Pt p V → V → ℂ_[p], (∀ i y, (f i · y) ∈ BoundedCharacterFunctions p V) ∧ ∀ Ψ : ContinuousCharacterPoint p V, (∀ i, f i Ψ.1 ∈ ContinuousTwistedCocycles Ψ.1) ∧
    (vl Ψ μ ≠ 0 → ∀ c ∈ ContinuousTwistedCocycles Ψ.1, ∃ η : I → ℂ_[p], ∑ i, η i • f i Ψ.1 = c) := by
  choose f f1 f2 using fun i y => exists_boundedFunction_eq_value (s i y)
  have e : ∀ i (Ψ : ContinuousCharacterPoint p V), (f i · Ψ.1) = vl Ψ ∘ s i := fun i Ψ => funext fun y => f2 i y Ψ
  refine ⟨fun i φ y => f i y φ, f1, fun Ψ => ?_⟩
  simp only [e]
  exact ⟨(k Ψ).2.1, fun n c m => (mem_span_range_iff_exists_fun _).1 (map_cocycle_mem_of_sections k n .id (span _ (Set.range fun i => vl Ψ ∘ s i)) (fun i => subset_span ⟨i, rfl⟩) c m)⟩
theorem comp_mem_cocycles_and_coboundaries_of_twist {O : Type} [Group O] [TopologicalSpace O] {j : O →* V} (c : Continuous j) {ψ ζ : Pt p V} (e : ζ.comp j = 1) {d} : (d ∈ ContinuousTwistedCocycles (ψ * ζ) → d ∘ j ∈ ContinuousTwistedCocycles (ψ.comp j)) ∧ (d ∈ TwistedCoboundaries (ψ * ζ) → d ∘ j ∈ TwistedCoboundaries (ψ.comp j)) := by
  have z : ∀ s, ζ (j s) = 1 := DFunLike.congr_fun e
  exact ⟨fun m => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp c, fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, z]⟩, fun m => mem_bc_iff_smul.2 ((mem_bc_iff_smul.1 m).imp fun t o => by rw [← o]; exact funext fun y => by simp [z])⟩
theorem exists_continuous_mulEquiv_of_conj [IsTopologicalGroup V] [CompactSpace V] [T2Space V] {U : Subgroup V} (o : IsOpen (U : Set V)) (k : U →* U) (q : V) (e : ∀ y, (k y).1 = MulAut.conj q y) : ∃ k' : U ≃* U, k' = k ∧ Continuous k' ∧ Continuous k'.symm := by
  have := U.quotient_finite_of_isOpen o
  have le : U.map (MulAut.conj q : V →* V) ≤ U := by
    rintro _ ⟨y, m, rfl⟩
    have := (k ⟨y, m⟩).2
    rwa [e] at this
  have ge := Subgroup.relIndex_eq_one.1 (mul_right_cancel₀ U.index_ne_zero_of_finite ((Subgroup.relIndex_mul_index le).trans ((U.index_map_equiv _).trans (one_mul _).symm)))
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  have c : Continuous k := continuous_induced_rng.2 ((show Continuous fun y : U => q * y * q⁻¹ by fun_prop).congr fun y => (e y).symm)
  let k' := MulEquiv.ofBijective k ⟨fun y y' h => Subtype.ext ((MulAut.conj q).injective (by rw [← e, ← e, h])), fun y => (ge y.2).elim fun y' h => ⟨⟨y', h.1⟩, Subtype.ext ((e _).trans h.2)⟩⟩
  exact ⟨k', rfl, c, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := k'.toEquiv) c⟩
end
theorem cocycles_le_sat_and_exists_Pe : ForAllGroupsAndCharacteristicLayers fun p _ Q _ _ _ G U₀ => (∀ U : Subgroup Q, IsOpen (U : Set Q) → ∀ ψ : Pt p U, Continuous ψ → ψ ≠ 1 → ContinuousTwistedCocycles ψ ≤ sat ContinuousTwistedCocycles ψ) ∧ ∃ m, IsPersistentOfRank (p := p) G U₀ (fun _ => sat ContinuousTwistedCocycles) m := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 cr
  have uv := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5
  have fv := fun U o => (kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U o o).1
  have z : ∀ U : Subgroup Q, IsOpen (U : Set Q) → ∀ ψ : Pt p U, Continuous ψ → ψ ≠ 1 → ContinuousTwistedCocycles ψ ≤ sat ContinuousTwistedCocycles ψ := fun U o ψ c n d m => by
    obtain ⟨h, x, χ, u⟩ := uv U o
    obtain ⟨μ, s, n, k⟩ := (exists_sections_span_off_hypersurface p Q g a b G₀ p2 hQ h3 h4 h5 U h x χ U u (fv U o) (.id _) (·.1) continuous_id fun _ => rfl).2 ⟨ψ, c⟩ n
    obtain ⟨f, f1, f2⟩ := exists_bounded_cocycle_sections_spanning k
    obtain ⟨η, rfl⟩ := (f2 _).2 n d m
    exact sum_mem fun i _ => smul_mem _ _ (mem_sat_of_Th_mem (f1 i) (fun φ c => (f2 ⟨φ, c⟩).1 i) (Th_of_forall_continuous fun φ c => (f2 ⟨φ, c⟩).1 i) ψ)
  refine ⟨z, 2 * (g - 1) * U₀.index, ⟨?_, fun U l o => ⟨⟨sat_sat_cocycles, ?_⟩, fun O h => ?_⟩⟩, fun U l o => ?_⟩
  · rintro U l o k ⟨_, ⟨q, _, rfl⟩, e⟩ ψ -
    obtain ⟨k, rfl, c, c'⟩ := exists_continuous_mulEquiv_of_conj o k q e
    exact comp_mulEquiv_mem_sat_cocycles (fv U o) k c c' ψ
  · obtain ⟨W, w, cw⟩ := exists_characteristic_le_of_proPSurfaceGroup hQ h3 ⟨U, o⟩
    refine ⟨W, 0, cw, fun O' l' d _ c ψ cψ => ⟨le_sup_left, saturation_cocycles_le cψ, ?_⟩⟩
    obtain ⟨k1, -, k2⟩ := (deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 cr U l o).2 O' (l'.trans w) c
    obtain ⟨r, e, k⟩ := k2 _ ((dr_le_self d).trans k1)
    rw [e]
    rintro _ ⟨t, rfl⟩ s m
    have c' := (k t⁻¹).1
    rw [map_inv] at c'
    have := comp_mulEquiv_mem_sat_cocycles (fv U o) (r t) (k t).1 c' ψ s m
    rwa [show ψ.comp (r t) = ψ from MonoidHom.ext ((k t).2.2 ψ cψ)] at this
  · obtain ⟨_, _, _, u⟩ := uv U o
    have ci : Continuous (Subgroup.inclusion h.2.1) := continuous_subtype_val.subtype_mk _
    refine holdsOffThinSubset_mono (Th_restriction_ne_one h (fv U o) (th_ne u.2.1)) fun ψ _ c n => iSup₂_le fun ζ e => le_trans ?_ (z O h.1 _ (c.comp ci) n)
    rintro _ ⟨d, m, rfl⟩
    exact (comp_mem_cocycles_and_coboundaries_of_twist ci e).1 (saturation_cocycles_le (c.mul ((finite_characters_trivial_on_subgroup₂ h).2 ζ e).continuous) m)
  · obtain ⟨_, _, _, u⟩ := uv U o
    have := (boundedRingNoetherianFactorial_holds p U (fv U o)).2.1.1
    refine holdsOffThinSubset_mono (Th_and_of_isDomain (th_ne u.2.1) (th_rk p2 hQ h3 u)) fun ψ _ c n => ?_
    beta_reduce
    rw [(saturation_cocycles_le c).antisymm (z U o ψ c n.1), n.2, mul_assoc _ U₀.index, mul_comm U₀.index, Subgroup.relIndex_mul_index l]
section
variable {p : ℕ} [Fact p.Prime] {Q K : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group K] {U O : Subgroup Q}
theorem hasSeparatingElement_of_generic_pair (ab : IsOpenAbelianQuotient O U) (fv : HasFreeFiniteRankHomology p (U × U)) {j} (hj : j = Subgroup.inclusion ab.2.1) {N N'} (r : K →* MulAut U) (r' : K →* MulAut O) (e : ∀ k y, j (r' k y) = r k (j y)) (eN : N = Set.range fun k => ⇑(r k)) (eN' : N' = Set.range fun k => ⇑(r' k))
    (hN : isCharacterFixingMonoid p N) (hN' : isCharacterFixingMonoid p N') (fd : ∀ φ : Pt p U, Module.Finite ℂ_[p] (ContinuousTwistedCocycles φ)) (sh : HoldsOffThinSet fun φ : Pt p U => ContinuousTwistedCocycles (φ.comp j) ≤ TwistedCoboundaries (φ.comp j) ⊔ up ab.2.1 (sat ContinuousTwistedCocycles) φ)
    (dj : HoldsOffThinSet fun Ψ : Pt p (U × U) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → OnlyTrivialCommonConstituent N ψ χ ∧ ∀ S' S, IsSimpleStep₃ N ψ S' S → ¬ yk N ψ S ≤ S') {ψ χ : Pt p U} (g : IsGenericPointOf Set.univ (ψ.coprod χ)) {Y}
    (f : TensorHasNoCommonConstituent N' (ψ.comp j) (χ.comp j) Y) (hY : ContinuousTwistedCocycles (χ.comp j) ≤ Y) : hasSeparatingElement N' (ψ.comp j) (χ.comp j) := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen (Subgroup.isOpen_mono ab.2.1 ab.1)).isCompact
  obtain ⟨z1, z2⟩ := finite_characters_trivial_on_subgroup₂ (p := p) ab
  have cj : Continuous j := hj ▸ continuous_subtype_val.subtype_mk _
  have k : ∀ φ : Pt p U, IsGenericPointOf Set.univ φ → ∀ D : Submodule ℂ_[p] (O → ℂ_[p]), (∀ ζ : Pt p U, ζ.comp j = 1 → ∀ c ∈ ContinuousTwistedCocycles (φ * ζ), c ∘ j ∈ D) → ContinuousTwistedCocycles (φ.comp j) ≤ D := fun φ g D h =>
    (g.2.2 _ sh).trans (sup_le (span_le.2 (by rintro _ rfl; exact h 1 rfl (⇑φ - 1) (by rw [mul_one]; exact coboundaries_le_cocycles₂ g.2.1 (sub_one_mem_coboundaries₂ φ)))) (iSup₂_le fun ζ o => by
      subst hj
      rintro _ ⟨d, m, rfl⟩
      exact h ζ o d (saturation_cocycles_le (g.2.1.mul (z2 ζ o).continuous) m)))
  rw [← hj] at z1 z2
  have := z1.to_subtype
  obtain ⟨g1, g2, g3⟩ := (Gp_of_Gp_coprod fv).2 _ _ g
  obtain ⟨g4, -, g5⟩ := (Gp_of_Gp_coprod fv).2 _ _ g2
  rw [mul_comm] at g5
  have g6 := ((Gp_of_Gp_coprod fv).2 _ _ g3).1
  let T (φ : Pt p U) (g : IsGenericPointOf Set.univ φ) (ζ : {ζ : Pt p U | ζ.comp j = 1}) : ContinuousCharacterPoint p U := ⟨φ * ζ.1, g.2.1.mul (z2 _ ζ.2).continuous⟩
  have d : ∀ φ g, IsGenericPointOf Set.univ ((ψ * χ).coprod φ) → ∀ ζ ζ', OnlyTrivialCommonConstituent N (T _ g6 ζ).1 (T φ g ζ').1 ∧ ∀ S' S, IsSimpleStep₃ N (T _ g6 ζ).1 S' S → ¬ yk N (T _ g6 ζ).1 S ≤ S' := fun φ g o ζ ζ' =>
    ((holdsOffThinSet_and_generic_mul_finiteOrder fv (ζ := ζ.1.coprod ζ'.1) (((z2 _ ζ.2).comp_continuous continuous_fst).mul ((z2 _ ζ'.2).comp_continuous continuous_snd))).2 _ o).2.2 _ dj _ _ (MonoidHom.ext fun y => by simp [T]) (MonoidHom.ext fun y => by simp [T])
  obtain ⟨a, m, a1, a2⟩ := exists_element_killing_restricted_cocycles r r' j e eN hN fd (T _ g6) (Sum.elim (T ψ g1) (T χ g4)) fun i => by
    rintro (l | l)
    exacts [d ψ g1 g3 i l, d χ g4 g5 i l]
  rw [← eN'] at m
  refine hasSeparatingElement_of_kills_cocycles hN' (g1.2.1.comp cj) (g4.2.1.comp cj) f hY m (k ψ g1 (LinearMap.ker a.1) fun ζ o => a1 (.inl ⟨ζ, o⟩)) (k χ g4 (LinearMap.ker a.1) fun ζ o => a1 (.inr ⟨ζ, o⟩))
    ?_
  rw [show ψ.comp j * χ.comp j = (ψ * χ).comp j from MonoidHom.ext fun _ => rfl]
  refine fun c n => mem_comap.1 (k _ g6 ((TwistedCoboundaries ((ψ * χ).comp j)).comap (a.1 - 1)) (fun ζ o c n => ?_) n)
  obtain ⟨b, u, v⟩ := a2 ⟨ζ, o⟩ c n
  have := (comp_mem_cocycles_and_coboundaries_of_twist cj o).2 u
  rwa [v] at this
end
theorem separatingElement_of_noCommonConstituent (H : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) (ft : FT) (dj : NoCommonConstituentGeneralPairs) : BoundedStepsSpanAndReadSplittings := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U h8 cr O le mem a2
  obtain ⟨hU, xU, χU, uU⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U cr.1
  have cO : IsOpenCharacteristicSubgroup O := by
    obtain ⟨O', m, c, -⟩ := exists_frattini_sublayer (p := p) xU cr (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ uU)) le_rfl
    rw [pow_one] at m
    rwa [show O = O' from Subgroup.ext fun y => (mem y).trans (m y).symm]
  have ab : IsOpenAbelianQuotient O U := ⟨cO.1, le, Subgroup.commutator_le.2 fun y u z v => (mem _).2 ⟨mul_mem (mul_mem (mul_mem u v) (inv_mem u)) (inv_mem v), fun f o => by
    let T : U →* Multiplicative (ZMod p) := .mk' (fun x => .ofAdd (f x)) fun s t => congrArg Multiplicative.ofAdd (o.2.2 _ s.2 _ t.2)
    exact (map_commutatorElement T ⟨y, u⟩ ⟨z, v⟩).trans (commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _))⟩⟩
  obtain ⟨h, x, χO, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 O cO.1
  obtain ⟨fU, fv, -⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U cr.1 cr.1
  have := fU.1
  have := (boundedRingNoetherianFactorial_holds p U fU).2.1.1
  obtain ⟨_, ⟨_, -⟩, pt, -, -, pb⟩ := boundedRingNoetherianFactorial_holds p _ fv
  obtain ⟨Ψ₀, i0⟩ := pt ⊥ inferInstance
  rw [← RingHom.injective_iff_ker_eq_bot] at i0
  have gp := Gp_univ_iff_value_injective.2 i0
  obtain ⟨z, m, pe⟩ := cocycles_le_sat_and_exists_Pe p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 cr
  have sh := ((((H.2.2.2.1 p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 cr _).2 m pe).2 U le_rfl O ab).2)
  obtain ⟨O₁, d₁, c₁, F⟩ := ft p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 cr U le_rfl cr.1 O ab _ m Set.univ Ψ₀.1 pe (ev_mono₃ a2 fun _ t => holdsOffThinSubset_mono t fun _ _ _ o S' S _ c => o S' S c.2.1.2.1 c) (.inr rfl) gp
  obtain ⟨O₂, d₂, c₂, D⟩ := dj p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 cr O le mem a2
  refine ⟨O₁ ⊓ O₂ ⊓ O, max d₁ d₂, cr_inf₂ (cr_inf₂ c₁ c₂) cO, fun W l d o c => ?_⟩
  replace F := F W (l.trans (inf_le_left.trans inf_le_left)) d (le_of_max_le_left o) c _ _ rfl rfl
  replace D := D W (l.trans (inf_le_left.trans inf_le_right)) d (le_of_max_le_right o) c
  have ke := deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U h8 cr
  obtain ⟨k1, -, k2⟩ := (ke U le_rfl cr.1).2 W ((l.trans inf_le_right).trans le) c
  obtain ⟨r, er, hr⟩ := k2 _ ((dr_le_self d).trans k1)
  obtain ⟨k1, -, k2⟩ := (ke O le cO.1).2 W (l.trans inf_le_right) c
  obtain ⟨r', er', hr'⟩ := k2 _ ((dr_le_self d).trans k1)
  have hN := isCharacterFixingMonoid_range fun k => ⟨(hr' k).1, (hr' k).2.2⟩
  rw [← er'] at hN
  have nj := Th_restriction_ne_one ab fU (th_ne uU.2.1)
  have cj : Continuous (Subgroup.inclusion le) := continuous_subtype_val.subtype_mk _
  have gp' : IsGenericPointOf Set.univ ((Ψ₀.1.comp (.inl _ _)).coprod (Ψ₀.1.comp (.inr _ _))) := by rwa [MonoidHom.coprod_unique]
  obtain ⟨g1, g2, g3⟩ := (Gp_of_Gp_coprod fv).2 _ _ gp'
  replace g2 := ((Gp_of_Gp_coprod fv).2 _ _ g2).1
  replace g3 := ((Gp_of_Gp_coprod fv).2 _ _ g3).1
  have x0 := hasSeparatingElement_of_generic_pair ab fv rfl r r' (fun k y => Subtype.ext (((hr' k).2.1 y).trans ((hr k).2.1 (Subgroup.inclusion le y)).symm)) er er' (er ▸ isCharacterFixingMonoid_range fun k => ⟨(hr k).1, (hr k).2.2⟩) hN
    (fU.2.2.2.elim fun _ ⟨x, _, o⟩ => i1_fd x o.2.2) (holdsOffThinSubset_mono (Th_and_of_isDomain sh nj) fun φ _ c o => (z O cO.1 _ (c.comp cj) o.2).trans o.1.ge) D gp' F (z O cO.1 _ (g2.2.1.comp cj) (g2.2.2 _ nj))
  have n1 := g1.2.2 _ nj
  have n2 := g2.2.2 _ nj
  have n3 := g3.2.2 _ nj
  clear F D sh nj ke k1 k2 pe z
  beta_reduce
  generalize rs (dr (HomologyTrivialStabilizer p κ.range W) d) O = N at *
  generalize Subgroup.inclusion le = j at *
  have cl : ∀ Ψ : ContinuousCharacterPoint p (U × U), Continuous (Ψ.1.comp (.inl U U)) := fun Ψ => Ψ.2.comp (.prodMk_left 1)
  let ψ (Ψ : ContinuousCharacterPoint p (U × U)) : Pt p O := (Ψ.1.comp (.inl _ _)).comp j
  let χ (Ψ : ContinuousCharacterPoint p (U × U)) : Pt p O := (Ψ.1.comp (.inr _ _)).comp j
  have c1 : Continuous ((MonoidHom.inl U U).comp j) := cj.prodMk continuous_const
  have c2 : Continuous ((MonoidHom.inr U U).comp j) := continuous_const.prodMk cj
  have cψ : ∀ Ψ, Continuous (ψ Ψ) := fun Ψ => Ψ.2.comp c1
  have cχ : ∀ Ψ, Continuous (χ Ψ) := fun Ψ => Ψ.2.comp c2
  have e3 : ∀ Ψ, (ψ * χ) Ψ = Ψ.1.comp (j.prod j) := fun Ψ => MonoidHom.ext fun y => by simp [ψ, χ, ← map_mul]
  have ko := exists_sections_span_off_hypersurface p Q g a b G₀ p2 hQ h3 h4 h5 O h x χO (U × U) u fv
  obtain ⟨μ₁, s₁, m1, G1⟩ := (ko _ ψ c1 fun _ => rfl).2 Ψ₀ n1
  obtain ⟨μ₂, s₂, m2, G2⟩ := (ko _ χ c2 fun _ => rfl).2 Ψ₀ n2
  obtain ⟨hα, G3⟩ := ko _ (ψ * χ) (cj.prodMk cj) e3
  obtain ⟨μ₃, s₃, m3, G3⟩ := G3 Ψ₀ n3
  choose α hα using hα
  obtain ⟨μ, γ, m0, hγ⟩ := exists_Pr_bilinear_sections p Q g a b G₀ p2 hQ h3 h4 h5 O h x χO (U × U) u fv _ _ ψ χ c1 c2 (fun _ => rfl) (fun _ => rfl) Ψ₀ n3
  obtain ⟨μU, sU, mU, GU⟩ := (exists_sections_span_off_hypersurface p Q g a b G₀ p2 hQ h3 h4 h5 U hU xU χU U uU fU (.id _) (·.1) continuous_id fun _ => rfl).2 ⟨_, g1.2.1⟩ (g1.2.2 _ (th_ne uU.2.1))
  obtain ⟨f, f1, f2⟩ := exists_bounded_cocycle_sections_spanning GU
  have ix := fun φ : Pt p O => cocycle_eq_zero_of_comp_eq_zero (ub_of_uv hQ u) (ψ := φ)
  have rz : ∀ (Ψ : ContinuousCharacterPoint p (U × U)), ∀ w ∈ ContinuousTwistedCocycles (Ψ.1.comp (.inl U U)), w ∘ j ∈ ContinuousTwistedCocycles (ψ Ψ) := fun Ψ w o => (comp_mem_cocycles_and_coboundaries_of_twist cj (ζ := 1) rfl).1 (by rwa [mul_one])
  obtain ⟨δ, δ0, hx⟩ := hasSeparatingElement_off_hypersurface ix hN cψ cχ G1 G2 G3 er' i0 (fun i => uc p _ (j (x i), j (x i)) - 1) (fun Ψ i => by rw [map_sub, map_one, ← Pi.mul_apply ψ, e3]; rfl) x0
  obtain ⟨v, hv⟩ : ∃ v : _ → O → Br p (U × U), ∀ Ψ i, vl Ψ ∘ v i = f i (Ψ.1.comp (.inl U U)) ∘ j :=
    ⟨fun i y => bq (pb U (·, 1) (·.comp (.inl U U)) 1 one_mem_finiteOrderCharacters₂ (.prodMk_left 1) (by simp) _ (f1 i (j y))), fun _ _ => rfl⟩
  obtain ⟨δ', δ0', n, σ, hσ⟩ := exists_spanning_family_of_steps ix hN cψ cχ G1 G2 G3 er' α hα γ hγ v fun Ψ i => hv Ψ i ▸ rz Ψ _ ((f2 ⟨_, cl Ψ⟩).1 i)
  choose s s1 s2 using fun i a y => exists_boundedFunction_eq_value (σ i a y)
  let ε := (Fintype.equivFin ((Fin n × (Fin hU ⊕ Fin hU)) ⊕ (Fin h ⊕ Fin h))).symm
  let S (i a : (Fin n × (Fin hU ⊕ Fin hU)) ⊕ (Fin h ⊕ Fin h)) : Pt p (U × U) → O → ℂ_[p] := i.elim (fun i => a.elim 0 fun a Ψ y => s i a y Ψ) 0
  let t (i) (Ψ) : End ℂ_[p] (O → ℂ_[p]) := ∑ a, (LinearMap.proj (Sum.elim 1 x a) : _ →ₗ[ℂ_[p]] ℂ_[p]).smulRight (S i a Ψ)
  have ht : ∀ i Ψ c, t i Ψ c = ∑ a, c (Sum.elim 1 x a) • S i a Ψ := fun i Ψ c => LinearMap.sum_apply ..
  refine ⟨_, Sum.elim 1 x ∘ ε, Sum.elim (fun i => f i.2) 0 ∘ ε, fun i a => S (ε i) (ε a), t ∘ ε, fun i => ⟨fun y => ?_, fun a y => ?_, fun Ψ c => (ht _ Ψ c).trans (ε.sum_comp _).symm⟩, ?_⟩
  · show (Sum.elim (fun i => f i.2) 0 (ε i) · y) ∈ _
    rcases ε i with i | i
    exacts [f1 _ y, zero_mem _]
  · show (S (ε i) (ε a) · y) ∈ _
    rcases ε i with i | i <;> rcases ε a with a | a
    exacts [zero_mem _, s1 _ _ y, zero_mem _, zero_mem _]
  have ne : ∀ {q}, vl Ψ₀ q ≠ 0 → q ≠ 0 := fun o => Br_ne_zero_iff_exists_value_ne_zero.2 ⟨_, o⟩
  refine holdsOffThinSubset_mono (Th_and_of_isDomain ((Gp_of_Gp_coprod fv).1 (fun φ => ∀ c ∈ ContinuousTwistedCocycles φ, ∃ η : _ → ℂ_[p], ∑ i, η i • f i φ = c) (Th_iff_exists_ne_zero_function.2 ⟨μU, Br_ne_zero_iff_exists_value_ne_zero.2 ⟨_, mU⟩, fun Ψ => (f2 Ψ).2⟩)) ((Th_iff_exists_ne_zero_function (R := fun Ψ => ∀ c, vl ⟨Ψ, c⟩ (δ * δ' * μ * μ₁ * μ₂ * μ₃) ≠ 0)).2 ⟨δ * δ' * μ * μ₁ * μ₂ * μ₃,
    by simp [δ0, δ0', ne m0, ne m1, ne m2, ne m3], fun Ψ o _ => o⟩)) ?_
  rintro Ψ - c ⟨sp, o⟩ _ _ rfl rfl
  replace o := o c
  simp only [map_mul, mul_ne_zero_iff] at o
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := o
  obtain ⟨t1, t2⟩ := hσ ⟨Ψ, c⟩ o2 o3 o4 o5 o6 (fun i => t (.inl i) Ψ) fun i w => by
    rw [ht, Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => smul_zero _) (Finset.sum_congr rfl fun a _ => congrArg _ (funext fun y => s2 i a y ⟨Ψ, c⟩))).trans (zero_add _)
  simp only [hv] at t1 t2
  have ex : ∀ v ∈ ContinuousTwistedCocycles (ψ ⟨Ψ, c⟩), ∀ w ∈ ContinuousTwistedCocycles (χ ⟨Ψ, c⟩), ∃ s, IsCupProductPrimitive₂ (ψ ⟨Ψ, c⟩) (χ ⟨Ψ, c⟩) v w s := fun v o w o' => ⟨_, smul_inv_smul₀ o3 w ▸ hγ _ v o _ (smul_mem _ (vl ⟨Ψ, c⟩ μ)⁻¹ o')⟩
  have t3 : ∀ a, killsPairsAndProductCocycles N (ψ ⟨Ψ, c⟩) (χ ⟨Ψ, c⟩) a → ∀ w ∈ ContinuousTwistedCocycles (Ψ.comp (.inl U U)), ∃ T ∈ span ℂ_[p] (Set.range fun i => t (ε i) Ψ), ∀ d ∈ ContinuousTwistedCocycles (χ ⟨Ψ, c⟩), ∀ s, IsCupProductPrimitive₂ (ψ ⟨Ψ, c⟩) (χ ⟨Ψ, c⟩) (w ∘ j) d s → a.1 s = T d := fun a m w o => by
    obtain ⟨η, rfl⟩ := sp w o
    obtain ⟨T, q, k⟩ := t2 a m η
    exact ⟨T, span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨ε.symm (.inl i), by simp⟩) q, fun d o s w => k d o s (by convert w using 1; ext; simp)⟩
  refine ⟨fun i => ?_, fun w o T q => ?_, fun C D sC sD k => separatingElement_sq hN (cψ ⟨Ψ, c⟩) (cχ ⟨Ψ, c⟩) (hx _ o1 o4 o5 o6) ((G1 _).1 o4) ((G2 _).1 o5) ex (by rintro _ ⟨w, o, rfl⟩; exact rz ⟨Ψ, c⟩ w o) sC.2.1 sD.1 ?_⟩
  · simp only [Function.comp_apply]
    rcases ε i with i | i
    · exact ⟨(f2 ⟨_, cl ⟨Ψ, c⟩⟩).1 _, t1 i⟩
    · exact ⟨zero_mem _, mem_directionSteps_iff.2 ⟨0, ⟨zero_mem _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun w _ _ _ => (ht _ Ψ w).trans (Finset.sum_eq_zero fun a _ => smul_zero _)⟩⟩
  · obtain ⟨a, m, q⟩ := mem_directionSteps_iff.1 q
    obtain ⟨T', q', k⟩ := t3 a m w o
    refine mem_sup.2 ⟨T - T', fun d o' => ?_, T', q', sub_add_cancel _ _⟩
    obtain ⟨s, e⟩ := ex _ (rz ⟨Ψ, c⟩ w o) d o'
    exact sub_eq_zero.2 ((q d o' s e).trans (k d o' s e))
  · rintro a m _ ⟨w, o, rfl⟩ d o' s e
    obtain ⟨T, q, k'⟩ := t3 a m w o
    rw [k' d (sC.2.1 o') s e]
    exact (span_le (p := C.compatibleMaps D)).2 (by rintro _ ⟨i, rfl⟩; exact k i) q o'
end ProPGrothendieck.VirtuallySolubleAction
