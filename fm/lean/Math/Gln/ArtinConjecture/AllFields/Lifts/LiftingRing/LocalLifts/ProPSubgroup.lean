import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.PadicPowers
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.FirstOrderGroup
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
open ArtinSoluble ArtinSoluble.CA Gal Topology IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {A B R T : Type} [CommRing A] [IsCNL A] [CommRing B] [CommRing R] [TopologicalSpace T]

def cd (g : El n R) : LieAlgebraIndex n → R := Sum.elim (fun a => g.y a.1 a.2) g.e
@[simp] theorem cd_map_apply (f : B → R) (g : El n B) (i) : cd (g.map f) i = f (cd g i) := by cases i <;> rfl
theorem map_elementCoord_one (f : B →+* R) (i) : f (cd (1 : El n B) i) = cd 1 i := by rw [← cd_map_apply f, El.map_one]
theorem eq_iff_elementCoord_eq {g h : El n R} : g = h ↔ ∀ i, cd g i = cd h i :=
  ⟨fun e _ => e ▸ rfl, fun e => El.ext (Matrix.ext fun i k => e (.inl (i, k))) (funext fun j => e (.inr j))⟩
theorem exists_forall_cd_of_forall_exists {P : LieAlgebraIndex n → R → Prop} (h : ∀ i, ∃ x, P i x) : ∃ g : El n R, ∀ i, P i (cd g i) := by
  choose x h using h
  exact ⟨⟨.of fun i k => x (.inl (i, k)), fun j => x (.inr j)⟩, fun i => by cases i <;> exact h _⟩
theorem map_eq_iff {I : Ideal R} {g h : El n R} : g.map (Ideal.Quotient.mk I) = h.map (Ideal.Quotient.mk I) ↔ ∀ i, cd g i - cd h i ∈ I := by
  simp only [eq_iff_elementCoord_eq, cd_map_apply, Ideal.Quotient.eq]

theorem exists_order (hp : IsNilpotent (p : R)) (t : Fin n → R) {g : El n R} (h : ∀ i, IsNilpotent (cd g i - cd 1 i)) : ∃ a : ℕ, TriangularMonoid.of t g ^ p ^ a = 1 := by
  have N : Pres.Nil p (.span (insert (p : R) (.range fun i => cd g i - cd 1 i))) :=
    ⟨(Ideal.exists_pow_le_of_le_radical_of_fg (J := ⊥) (Ideal.span_le.2 (Set.insert_subset hp (Set.range_subset_iff.2 h)))
      (Submodule.fg_span ((Set.finite_range _).insert _))).imp fun _ => le_bot_iff.1, Ideal.subset_span (.inl rfl)⟩
  exact (N.exists_pow_eq_one_of_residually_trivial t).imp fun a k => k g ⟨fun i k => Ideal.subset_span (.inr ⟨.inl (i, k), rfl⟩), fun j => Ideal.subset_span (.inr ⟨.inr j, rfl⟩)⟩

theorem nil_mk {a : A} (h : a ∈ maximalIdeal A) (k : ℕ) : IsNilpotent (Ideal.Quotient.mk (maximalIdeal A ^ k) a) :=
  ⟨k, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow h k⟩

def ResiduallyTrivialElements (t : Fin n → A) : Type := MonoidHom.mker (groupBaseChange (Ideal.Quotient.mk (maximalIdeal A)) t)

namespace ResiduallyTrivialElements
variable {t : Fin n → A}
instance instMonoid : Monoid (ResiduallyTrivialElements t) := Submonoid.toMonoid _
def el (g : ResiduallyTrivialElements t) : El n A := Subtype.val g
def to_ (f : A →+* R) : ResiduallyTrivialElements t →* TriangularMonoid (f ∘ t) := (groupBaseChange f t).comp (Submonoid.subtype _)
theorem mem (g : ResiduallyTrivialElements t) : ∀ i, cd g.el i - cd 1 i ∈ maximalIdeal A := map_eq_iff.1 (Eq.trans (Subtype.prop g) (El.map_one _).symm)
theorem exists_element_eq_of_coord_sub_mem {g : El n A} (h : ∀ i, cd g i - cd 1 i ∈ maximalIdeal A) : ∃ x : ResiduallyTrivialElements t, x.el = g := ⟨⟨g, (map_eq_iff.2 h).trans (El.map_one _)⟩, rfl⟩
def red (k : ℕ) := to_ (t := t) (Ideal.Quotient.mk (maximalIdeal A ^ k))
theorem red_eq {k} {g h : ResiduallyTrivialElements t} : red k g = red k h ↔ ∀ i, cd g.el i - cd h.el i ∈ maximalIdeal A ^ k := map_eq_iff
theorem ext {g h : ResiduallyTrivialElements t} (e : ∀ k, red k g = red k h) : g = h := Subtype.ext <| (eq_iff_elementCoord_eq (g := g.el) (h := h.el)).2 fun i => sub_eq_zero.1 <|
  (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top).le (Ideal.mem_iInf.2 fun k => red_eq.1 (e k) i)

instance instTopologicalSpace : TopologicalSpace (ResiduallyTrivialElements t) := ⨅ k, .induced (red k) ⊥
theorem continuous_iff {c : T → ResiduallyTrivialElements t} : Continuous c ↔ ∀ k, IsLocallyConstant fun x => red k (c x) :=
  continuous_iInf_rng.trans (forall_congr' fun _ => continuous_induced_rng.trans (@IsLocallyConstant.iff_continuous _ _ _ ⊥ (discreteTopology_bot _) _).symm)
instance : ContinuousMul (ResiduallyTrivialElements t) := ⟨continuous_iff.2 fun k => by
  simp only [map_mul]; exact (continuous_iff.1 continuous_fst k).mul (continuous_iff.1 continuous_snd k)⟩
instance instT2Space : T2Space (ResiduallyTrivialElements t) := ⟨fun g h n => by
  obtain ⟨k, n⟩ := not_forall.1 (mt ext n.symm)
  have := (continuous_iff.1 continuous_id k).isClopen_fiber (red k g)
  exact ⟨_, _, this.2, this.compl.2, rfl, n, disjoint_compl_right⟩⟩

theorem exists_lim (s : ℕ → ResiduallyTrivialElements t) (h : ∀ k l, k ≤ l → red k (s k) = red k (s l)) : ∃ g, ∀ k, red k (s k) = red k g := by
  obtain ⟨g, e⟩ := exists_forall_cd_of_forall_exists (P := fun i x => ∀ k, cd (s k).el i - x ∈ maximalIdeal A ^ k) fun i => by
    simpa [SModEq.sub_mem] using IsPrecomplete.prec' (I := maximalIdeal A) (fun k => cd (s k).el i) fun l => by simpa [SModEq.sub_mem] using red_eq.1 (h _ _ l) i
  obtain ⟨g, rfl⟩ := exists_element_eq_of_coord_sub_mem (t := t) (g := g) fun i => by
    rw [← sub_sub_sub_cancel_left]; exact sub_mem ((s 1).mem i) ((pow_one (maximalIdeal A)).le (e i 1))
  exact ⟨g, fun k => red_eq.2 (e · k)⟩

theorem zPow (hp : (p : A) ∈ maximalIdeal A) : ZPow p (ResiduallyTrivialElements t) := ⟨fun g => by
  obtain ⟨a, mono, o⟩ : ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ k, red k g ^ p ^ a k = 1 := Filter.extraction_forall_of_eventually' (P := fun k a => red k g ^ p ^ a = 1) fun k =>
    (exists_order (p := p) (g := g.el.map (Ideal.Quotient.mk (maximalIdeal A ^ k))) (nil_mk hp k) (Ideal.Quotient.mk _ ∘ t) fun i => by
      simpa only [map_sub, map_elementCoord_one, cd_map_apply] using nil_mk (g.mem i) k).imp fun a e c l =>
        orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one e).trans (pow_dvd_pow p l))
  have key (k) (x : ℤ_[p]) (m : ℕ) (h : x - m ∈ Ideal.span {(p : ℤ_[p]) ^ a k}) : red k (g ^ x.appr (a k)) = red k (g ^ m) := by
    rw [map_pow, map_pow]
    exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).1 (PadicInt.zmod_congr_of_sub_mem_span _ x _ _ (x.appr_spec _) h)) (o k)
  choose f e using fun x : ℤ_[p] => exists_lim (fun k => g ^ x.appr (a k)) fun k l h =>
    key _ _ _ (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (mono.monotone h)) (x.appr_spec _))
  refine ⟨f, continuous_iff.2 fun k => (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, fun m => ext fun k => (e _ k).symm.trans (key _ _ _ (by simp))⟩
  filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-a k : ℤ))] with y h
  rw [mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow] at h
  rw [← e, ← e]
  exact key _ _ _ (by simpa using add_mem h (x.appr_spec _))⟩
end ResiduallyTrivialElements

variable [Algebra A R]
variable (A) in
def IsMaximalModNilpotent (x : R) : Prop := ∃ a ∈ maximalIdeal A, IsNilpotent (x - algebraMap A R a)

theorem exists_ring [Nontrivial R] {ι : Type} [Finite ι] (x : ι → R) (h : ∀ i, IsMaximalModNilpotent A (x i)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (j : B →+* R) (i : A →+* B), IsLocalHom i ∧ Injective j ∧ (∀ i, ∃ y ∈ maximalIdeal B, j y = x i) ∧
      ∀ u : T → B, IsCont B u → IsCont A fun g => j (u g) := by
  choose a m nil using h
  let B := Algebra.adjoin A (.range fun i => x i - algebraMap A R (a i))
  have fin : Module.Finite A B := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (Set.forall_mem_range.2 fun i => Univ.integral_of_nil (nil i))
  have le : B ≤ (⊥ : Subalgebra A (R ⧸ nilradical R)).comap (Ideal.Quotient.mkₐ A _) := Algebra.adjoin_le <| Set.range_subset_iff.2 fun i => by
    rw [SetLike.mem_coe, Subalgebra.mem_comap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 (nil i))]; exact zero_mem _
  have nb (x : B) : IsNilpotent x.1 → IsNilpotent x := (IsNilpotent.map_iff (f := B.val) Subtype.val_injective).1
  have : IsLocalRing B := .of_isUnit_or_isUnit_one_sub_self fun x => by
    obtain ⟨a, e⟩ := Algebra.mem_bot.1 ((Subalgebra.mem_comap ..).1 (le x.2))
    have nl := nb (x - algebraMap A B a) (mem_nilradical.1 (Ideal.Quotient.eq.1 e.symm))
    refine (isUnit_or_isUnit_one_sub_self a).imp (fun u => ?_) fun u => ?_
    · simpa using nl.isUnit_add_left_of_commute (u.map (algebraMap A B)) (.all _ _)
    · simpa using nl.neg.isUnit_add_left_of_commute (u.map (algebraMap A B)) (.all _ _)
  have fi := RingHom.finite_algebraMap.2 fin
  have rad := radical_map_maximalIdeal fi.to_isIntegral
  have lo : IsLocalHom (algebraMap A B) := ((local_hom_TFAE _).out 1 3).2 (Ideal.le_radical.trans rad.le)
  have cnl := isCNL_of_finite_of_isLocalRing _ fi
  obtain ⟨r, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad.ge (IsNoetherian.noetherian _)
  refine ⟨B, _, cnl, B.val, _, lo, Subtype.val_injective, fun i => ⟨⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ + algebraMap A B (a i),
    add_mem (nb _ (nil i)).not_isUnit (map_nonunit _ _ (m i)), sub_add_cancel ..⟩, fun u c => ?_⟩
  refine ((isCont_iff_of_finite (A := A) (h := u)).2 fun k g => (isCont_self_iff.1 c (r * k) g).mono fun _ m => ?_).map B.val.toLinearMap
  rw [ringJacobson_eq_maximalIdeal, Ideal.smul_top_eq_map, Ideal.map_pow]
  rw [pow_mul] at m
  exact Ideal.pow_right_mono le k m

variable (T) in
theorem exists_model [Nontrivial R] (hp : (p : A) ∈ maximalIdeal A) {t : Fin n → R} (ht : ∀ j, IsMaximalModNilpotent A (t j)) {ι : Type} [Finite ι] (γ : ι → El n R)
    (h : ∀ a i, IsMaximalModNilpotent A (cd (γ a) i - cd 1 i)) : ∃ (M : Type) (_ : Monoid M) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ContinuousMul M) (_ : ZPow p M) (j : M →* TriangularMonoid t),
      Injective j ∧ (∀ a, ∃ g, j g = TriangularMonoid.of t (γ a)) ∧ ∀ c : T → M, Continuous c → ∀ i, IsCont A fun g => cd ((TriangularMonoid.of t).symm (j (c g))) i := by
  obtain ⟨B, _, _, j, i, _, inj, ex, ct⟩ := exists_ring (A := A) (T := T) (Sum.elim t fun a : ι × LieAlgebraIndex n => cd (γ a.1) a.2 - cd 1 a.2) (Sum.forall.2 ⟨ht, fun a => h a.1 a.2⟩)
  obtain ⟨s, rfl⟩ : ∃ s, j ∘ s = t := ⟨fun i => (ex (.inl i)).choose, funext fun i => (ex (.inl i)).choose_spec.2⟩
  refine ⟨ResiduallyTrivialElements s, inferInstance, inferInstance, inferInstance, inferInstance, ResiduallyTrivialElements.zPow (map_natCast i p ▸ map_nonunit i _ hp), ResiduallyTrivialElements.to_ j, fun g h e => ?_, fun a => ?_, fun c k i => ?_⟩
  · exact Subtype.ext ((eq_iff_elementCoord_eq (g := g.el) (h := h.el)).2 fun i => inj (by simpa using (eq_iff_elementCoord_eq (g := g.el.map j) (h := h.el.map j)).1 e i))
  · obtain ⟨g, e⟩ := exists_forall_cd_of_forall_exists (P := fun i x => x - cd 1 i ∈ maximalIdeal B ∧ j x = cd (γ a) i) fun i =>
      let ⟨y, m, e⟩ := ex (.inr (a, i)); ⟨y + cd 1 i, by rwa [add_sub_cancel_right], by simp [e, map_elementCoord_one]⟩
    obtain ⟨g, rfl⟩ := ResiduallyTrivialElements.exists_element_eq_of_coord_sub_mem (t := s) fun i => (e i).1
    exact ⟨g, (eq_iff_elementCoord_eq (g := g.el.map j) (h := γ a)).2 fun i => by rw [cd_map_apply, (e i).2]⟩
  · exact (ct (fun g => cd (c g).el i) (isCont_self_iff.2 fun m g => ((ResiduallyTrivialElements.continuous_iff.1 k m).eventually_eq g).mono fun _ e => ResiduallyTrivialElements.red_eq.1 e i)).congr
      fun g => (cd_map_apply j _ i).symm

omit [Algebra A R] in
variable (p) in
theorem exists_pre [ResFin p A] [Nontrivial R] [IsLocalRing B] {f : B →+* R} {g : A →+* R} (l : f.range ≤ g.range) (k : ℕ) {y} (m : y ∈ maximalIdeal B ^ k) :
    ∃ a ∈ maximalIdeal A ^ k, g a = f y := by
  have su := g.rangeRestrict_surjective
  have := IsLocalRing.of_surjective' _ su
  have := IsLocalHom.of_surjective _ su
  have := ResFin.finite p A
  have : ResFin p g.range := ⟨.of_surjective _ (Ideal.quotientMap_surjective (H := IsCont.jacobson_le g.rangeRestrict) su),
    map_natCast g.rangeRestrict p ▸ map_nonunit g.rangeRestrict _ (ResFin.p_mem p A)⟩
  let φ : B →+* g.range := (Subring.inclusion l).comp f.rangeRestrict
  have := isLocalHom_of_resFin p φ
  have e : φ y ∈ (maximalIdeal A ^ k).map g.rangeRestrict := by
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ su]
    exact Ideal.le_comap_pow φ k (Ideal.pow_right_mono (fun a => map_nonunit φ a) k m)
  exact ((Ideal.mem_map_iff_of_surjective _ su).1 e).imp fun a e => ⟨e.1, congrArg Subtype.val e.2⟩

variable (p) in
theorem isCont_of_range [ResFin p A] [Nontrivial R] [IsLocalRing B] {f : B →+* R} (l : f.range ≤ (algebraMap A R).range) {u : T → B} (c : IsCont B u) :
    IsCont A fun g => f (u g) := by
  have key (k : ℕ) {y} (m : y ∈ maximalIdeal B ^ k) : f y ∈ Ring.jacobson A ^ k • Submodule.span A {(1 : R)} := by
    obtain ⟨a, m, e⟩ := exists_pre p l k m
    rw [← e, ringJacobson_eq_maximalIdeal, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem_smul m (Submodule.mem_span_singleton_self _)
  exact ⟨_, Submodule.fg_span_singleton 1, fun g => Submodule.smul_le_right (key 0 (by simp)), fun k g =>
    (isCont_self_iff.1 c k g).mono fun _ m => by rw [← map_sub]; exact key k m⟩

end ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
