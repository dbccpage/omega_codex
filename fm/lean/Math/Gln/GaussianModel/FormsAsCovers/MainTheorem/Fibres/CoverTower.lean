import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.Main
import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.FiniteCover

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open GaussianFoundations FormsAsCovers.Close FormsAsCovers.Close.Span FormsAsCovers.Close.Hermite Filter Topology NumberField
open Grand (HasField Fld Arith thetaCode)
open GaussianFoundations.Ideles (DegOne)

section
variable {F : Type} [Field F] [NumberField F] {Y Z : Flow} (R : Recurrence F) {Fr : DegOne F → Z}

theorem finite_of_exponent (lie : Y.Lie) {A : Subgroup Y} (compact : IsCompact (A : Set Y)) {e : ℕ} (pos : 0 < e) (h : ∀ a ∈ A, a ^ e = 1) : (A : Set Y).Finite := by
  obtain ⟨V, v, few⟩ := lie
  have near : ∀ᶠ a : A in 𝓝 1, ∀ k ∈ Finset.range e, a.1 ^ k ∈ V :=
    (Finset.eventually_all _).2 fun k _ => (continuous_subtype_val.pow k).tendsto' (1 : A) 1 (one_pow k) v
  have : DiscreteTopology A := discreteTopology_of_isOpen_singleton_one <| isOpen_iff_mem_nhds.2 <| forall_eq.2 <| near.mono fun a k =>
    Subtype.ext <| Subgroup.zpowers_eq_bot.1 <| few _ fun _ m => by
      obtain ⟨j, rfl⟩ := (isOfFinOrder_iff_pow_eq_one.2 ⟨e, pos, h a a.2⟩).mem_powers_iff_mem_zpowers.2 m
      exact Set.mem_of_eq_of_mem (pow_eq_pow_mod j (h a a.2)) (k _ (Finset.mem_range.2 (Nat.mod_lt _ pos)))
  exact compact.finite ⟨this⟩

theorem holds_onto {q : Z →ₜ* Y} (onto : Function.Surjective q) {g : Y → ℝ} : R.Holds Fr (g ∘ q) ↔ R.Holds (q ∘ Fr) g :=
  ⟨fun h => ⟨((q.1.isOpenMap_of_sigmaCompact onto q.2).isQuotientMap q.2 onto).continuous_iff.2 h.1, h.2.mono fun v e θ c => onto.forall.2 fun σ => by
    obtain ⟨x, rfl⟩ := onto.exists.1 (isConj_iff.1 c)
    simpa using e _ (isConj_iff.2 ⟨x, rfl⟩) σ⟩, fun h => ⟨h.1.comp q.2, h.2.mono fun v e θ c σ => by simpa using e _ (q.1.map_isConj c) (q σ)⟩⟩

theorem exists_fixing (cheb : IsChebotarev Fr) (p : Motives.Onto Z Y) (lie : Y.Lie) : ∃ U ∈ 𝓝 (1 : Z), ∀ T ≤ Z.ker, (∀ t ∈ T, ∃ u ∈ U, u⁻¹ * t ∈ fixingSubgroup₂ R Fr) →
    ∀ f, R.Holds (p.hom ∘ Fr) f → ∀ t ∈ T, ∀ z, f (p.hom (z * t)) = f (p.hom z) := by
  have cheb' := FormsAsCovers.Cover.Eqns.isChebotarev_onto cheb p
  refine ⟨_, p.hom.2.tendsto' 1 1 (map_one p.hom) (eventually_small R cheb' (.id Y) lie one_half_pos), fun T le near f h t m z => ?_⟩
  have key (t) (m : t ∈ T) : p.hom t ∈ small R (p.hom ∘ Fr) (1 / 2) := by
    obtain ⟨u, ⟨_, a, (rfl : _ = _)⟩, b⟩ := near t m
    have zero : Y.pos (p.hom u) = 0 := by simpa [p.pos_hom, Z.pos_mul, Z.mem_ker.1 (le m)] using b.1
    replace a : Y.real (-Y.pos (p.hom u)) * p.hom u ∈ small R (p.hom ∘ Fr) (1 / 2) := a
    simpa [zero] using mul_small a (δ := 0) (b := p.hom (u⁻¹ * t)) ⟨(p.pos_hom _).trans b.1, fun f m _ _ => by
      simpa [sub_eq_zero] using fixer_le (R := R) (Fr := Fr) (f := f ∘ p.hom) ⟨m.1.comp p.hom.2, m.2.mono fun v k a b => by simpa using k (p.hom a) (p.hom b)⟩ b 1 1⟩
  simpa using fixer_le (holds_iff.1 h) (mem_fixingSubgroup₂_of_pow fun k => map_pow p.hom t k ▸ key _ (pow_mem m k)) (p.hom z) 1

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] {Z : Flow}
  {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ}

theorem exists_nhds_real (Λ : LanglandsGroupTheory.Labels W (Fld n)) : ∃ V ∈ 𝓝 (1 : Z), ∀ {Y} (f : Z.Hom Y), Y.Lie → (∀ z, f z = 1 → z ∈ V) →
    ∃ C : LieCover Λ, (∀ t, C.q ((flow Λ).real t) = Flow.real _ t) ∧ ∀ w, C.q w = 1 ↔ f (Period.Fast.incl Λ w) = 1 := by
  refine (FormsAsCovers.Cover.exists_nhds_labels Λ).imp fun V => .imp_right fun h Y f lie ker => ?_
  obtain ⟨M, mem, act⟩ := W.exists_quotient f
  have r : Maass.Legs.Restricts W M f.1 := ⟨fun _ _ _ m => (mem.1 m).1, f.surjective, f.pos_map, act⟩
  obtain ⟨⟨Γ, q, e⟩, L', _, _, _, R, rich⟩ := And.intro (h r lie ker) (Powers.Bands.exists_realisation_rich M)
  exact ⟨⟨Y, M, lie, Γ, q, ⟨_, r, e⟩, L', R, rich⟩, fun t => Subtype.ext ((e _).trans (f.map_real t)), fun w => Subtype.ext_iff.trans (e w).congr_left⟩

theorem exists_covers (frob : AreFrobenius Λ Fr) (R : Recurrence (Fld n)) : ∃ C : ℕ → LieCover Λ, (∀ j, ((C j).q '' {w | (C 0).q w = 1}).Finite) ∧
    (∀ j t, (C j).q ((flow Λ).real t) = Flow.real _ t) ∧ (∀ i, ∀ᶠ j in atTop, ∀ w, (C j).q w = 1 → (C i).q w = 1) ∧
      ∀ D : LieCover Λ, ∀ᶠ j in atTop, ∀ f, R.Holds (D.q ∘ Fr) f → ∃ g, R.Holds ((C j).q ∘ Fr) g ∧ f ∘ D.q = g ∘ (C j).q := by
  let ι : flow Λ →ₜ* Z := ⟨Period.Fast.incl Λ, continuous_subtype_val⟩
  have opens {U} (h : U ∈ 𝓝 (1 : flow Λ)) : ι '' U ∈ 𝓝 1 := Λ.isOpen.isOpenMap_subtype_val.image_mem_nhds (x := (1 : Λ.group)) h
  have inj : Function.Injective ι := Subtype.val_injective
  obtain ⟨e, two, tiny⟩ := exists_exponent R frob.isChebotarev
  obtain ⟨U, u, power⟩ := eventually_smallSets.1 (eventually_comap.1 tiny)
  obtain ⟨V, v, covers⟩ := exists_nhds_real Λ
  obtain ⟨Y, π, lie, small⟩ := Integers.exists_lie_hom (inter_mem v (opens u))
  let K := ker π ⊓ ((fixingSubgroup₂ R Fr).map ι.1).normalCore
  have closed : IsClosed (K : Set Z) := (isClosed_eq π.1.2 continuous_const).inter (Subgroup.normalCore_isClosed _ ((isCompact_small R).image ι.2).isClosed)
  have powers (t) (m : t ∈ ker π) : t ^ e ∈ K := ⟨pow_mem m e, fun b => by
    obtain ⟨w, -, eq⟩ := (small _ (Subgroup.Normal.conj_mem inferInstance t m b)).2
    have k : ι w ∈ ker π := eq ▸ Subgroup.Normal.conj_mem inferInstance t m b
    exact ⟨w ^ e, power _ (fun _ m => inj.mem_set_image.1 (small _ m).2) ((ker π).comap ι.1) rfl w k (pos_of_ker (Z := Z) k), (map_pow ι ..).trans (eq ▸ conj_pow)⟩⟩
  have : ∃ (Z' : Flow) (f : Z.Hom Z'), ∀ z, f z = 1 ↔ z ∈ K := ⟨_, Z.toQuotient K closed fun _ m => pos_of_ker m.1, fun _ => QuotientGroup.eq_one_iff _⟩
  obtain ⟨Z', f, null⟩ := this
  choose Y g lies near using fun j : ℕ => Integers.exists_lie_hom (Metric.ball_mem_nhds (1 : Z') (Nat.one_div_pos_of_nat (n := j)))
  have shrink {U} (h : U ∈ 𝓝 (1 : Z)) : ∀ᶠ j in atTop, ∀ z ∈ ker ((g j).comp f), ∃ u ∈ U, u⁻¹ * z ∈ K :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_ball_subset (map_one f ▸ f.isOpenMap.image_mem_nhds h))).mono fun j l z m =>
      (l (near j _ m)).imp fun u k => ⟨k.1, (null _).1 (by rw [map_mul, map_inv, inv_mul_eq_one]; exact k.2)⟩
  have below {Y} (ρ : Z.Hom Y) (lie : Y.Lie) (le : K ≤ ker ρ) : ∀ᶠ j in atTop, ker ((g j).comp f) ≤ ker ρ := let ⟨_, v, few⟩ := lie
    (shrink ((map_continuous ρ).tendsto' 1 1 (map_one ρ) v)).mono fun j h => (Subgroup.map_eq_bot_iff _).1 <| few _ <| Set.image_subset_iff.2 fun z m =>
      let ⟨u, a, b⟩ := h z m; Set.mem_of_eq_of_mem (x := ρ z) (by simpa [inv_mul_eq_one, eq_comm (a := ρ z)] using le b) a
  obtain ⟨k, first⟩ := eventually_atTop.1 (below π lie inf_le_left)
  have each (j : ℕ) : ∃ C : LieCover Λ, (∀ t, C.q ((flow Λ).real t) = Flow.real _ t) ∧ ∀ w, C.q w = 1 ↔ ι w ∈ ker ((g (j + k)).comp f) :=
    covers ((g (j + k)).comp f) (lies _) fun z m => (small z (first _ (Nat.le_add_left ..) m)).1
  choose C real eq using each
  refine ⟨C, fun j => ?_, real, fun i => ((tendsto_add_atTop_nat k).eventually (below ((g (i + k)).comp f) (lies _) fun z m =>
    (congrArg (g _) ((null z).2 m)).trans (map_one _))).mono fun j l w m => (eq i w).2 (l ((eq j w).1 m)), fun D => ?_⟩
  · refine finite_of_exponent (A := (C 0).q.1.ker.map (C j).q.1) (lie_flow _ (C j).lie) (((flow Λ).isCompact_ker.of_isClosed_subset
      (isClosed_eq (C 0).q.2 continuous_const) fun w m => pos_of_ker (Z := Z) ((eq 0 w).1 m)).image (C j).q.2) (e := e) (by omega) ?_
    rintro _ ⟨w, m, rfl⟩
    exact (map_pow (C j).q ..).symm.trans ((eq j _).2 ((congrArg (g _) ((null _).2 (powers _ (first _ (Nat.le_add_left ..) ((eq 0 w).1 m))))).trans (map_one _)))
  obtain ⟨p, same⟩ := FormsAsCovers.Cover.Eqns.exists_onto D.restricts
  obtain ⟨U, u, fix⟩ := exists_fixing R frob.isChebotarev p (lie_flow _ D.lie)
  filter_upwards [(tendsto_add_atTop_nat k).eventually (shrink (opens u))] with j h φ holds
  replace fix := fix (C j).q.1.ker (fun w m => pos_of_ker (Z := Z) ((eq j w).1 m)) (fun t m => by
    obtain ⟨_, ⟨u, a, rfl⟩, b⟩ := h _ ((eq j t).1 m)
    exact ⟨u, a, inj.mem_set_image.1 (Subgroup.normalCore_le _ b.2)⟩) φ (same ▸ holds)
  obtain ⟨γ, e⟩ := (Function.factorsThrough_iff (f := (C j).q) (φ ∘ D.q)).1 fun a b e => by simpa [same] using fix (b⁻¹ * a) (by simp [e]) b
  obtain ⟨r, same⟩ := FormsAsCovers.Cover.Eqns.exists_onto (C j).restricts
  exact ⟨γ, (holds_onto R (same ▸ r.surjective)).1 (e ▸ (holds_onto R (‹p.hom = D.q› ▸ p.surjective)).2 holds), e⟩

end FormsAsCovers.Summit.Fibres
