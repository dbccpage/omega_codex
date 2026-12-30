import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Correspondence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg MeasureTheory Complex
open QuaternionForms (WeilGroup)
open QuaternionForms.Local.Fields (Inertial isOpen_inertia isCompact_inertia)
open GeneralLinearForms.SatakeSystemBackground (Sys ten ch res)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
open GeneralLinearForms.Local (Has lr CompletionLanglandsSubgroup LG HasArtinLFactor sp IsRec)
open Automorphic (IsChar isChar_iff)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {v : Pl K} {F : LG p → ℂ}

theorem mem_fixing {g : LG p} : g ∈ fixing t ↔ g ∈ CompletionLanglandsSubgroup t :=
  Subgroup.mem_iInf.trans (Iff.trans .rfl (Subgroup.mem_iInf (S := fun x => MulAction.stabilizer (WeilGroup p) (t x)) (x := g.1)).symm)
theorem fixing_eq (t : K →+* PadicAlgCl p) : fixing t = CompletionLanglandsSubgroup t := Subgroup.ext fun _ => mem_fixing

theorem isCharacter_iff' {G : Type} [_root_.Group G] [TopologicalSpace G] {d : ℕ} {f : G → ℂ} : IsCharacter d f ↔ IsChar d f :=
  ⟨fun ⟨ρ, h⟩ => isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, h⟩, fun h => have ⟨ρ, c, h⟩ := isChar_iff.1 h; ⟨⟨ρ, c⟩, h⟩⟩

theorem isCharacter_iff {d : ℕ} : (IsCharacter d fun g : fixing t => F g.1) ↔ IsChar d fun g : CompletionLanglandsSubgroup t => F g := by
  rw [fixing_eq]
  exact isCharacter_iff' (G := CompletionLanglandsSubgroup t) (f := fun g => F g)

theorem mean_eq (W : CommonWitness) {d : ℕ} (c : IsChar d fun g : CompletionLanglandsSubgroup t => F g) {g : LG p} (m : g ∈ CompletionLanglandsSubgroup t) :
    mean (inertia p ⊓ (fixing t).comap (MonoidHom.inl _ _)) (fun τ : WeilGroup p => F (g * (τ, 1))) =
      ⨍ τ in {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}, F (g * (τ.1, 1)) ∂Measure.haar := by
  have o := (((W.liftingCondition.rules K).2.2.2 p).1.isOpen t).1
  have cl : IsClopen (CompletionLanglandsSubgroup t : Set (LG p)) := ⟨(CompletionLanglandsSubgroup t).isClosed_of_isOpen o, o⟩
  have c : Continuous ((CompletionLanglandsSubgroup t : Set (LG p)).indicator F) := by
    obtain ⟨ρ, c, h⟩ := isChar_iff.1 c
    refine continuous_indicator (by simp [cl.frontier_eq]) ?_
    rw [cl.1.closure_eq, continuousOn_iff_continuous_domRestrict]
    exact (Continuous.matrix_trace (continuous_subtype_val.comp c)).congr h
  have ci : Continuous fun τ : WeilGroup p => ((τ, 1) : LG p) := by fun_prop
  have hI : Inertial (EpsilonFactors₂.inert t) := ⟨isOpen_inertia.inter (o.preimage ci), inf_le_left⟩
  have e : inertia p ⊓ (fixing t).comap (MonoidHom.inl _ _) = EpsilonFactors₂.inert t := Subgroup.ext fun τ => and_congr .rfl (mem_fixing (g := (τ, 1)))
  have i (τ : WeilGroup p) (k : (τ, 1) ∈ CompletionLanglandsSubgroup t) : (CompletionLanglandsSubgroup t : Set (LG p)).indicator F (g * (τ, 1)) = F (g * (τ, 1)) := Set.indicator_of_mem ((CompletionLanglandsSubgroup t).mul_mem m k) F
  rw [e]
  refine Eq.trans ?_ ((@Places.mean_eq_average p _ _ _ (WeilGroup.inertia p) isCompact_inertia hI.compact hI.1 hI.2 (c.comp ((continuous_const (y := g)).mul ci))
    (inferInstanceAs (MeasurableSpace (WeilGroup.inertia p))) (inferInstanceAs (BorelSpace (WeilGroup.inertia p))) (Measure.haar (G := WeilGroup.inertia p))
    (inferInstanceAs (Measure.haar (G := WeilGroup.inertia p)).IsHaarMeasure)).trans ?_)
  · unfold mean
    congr 1
    exact funext fun τ => (i τ.1 τ.2.2).symm
  · refine (congrArg (fun s => ⨍ τ in s, (CompletionLanglandsSubgroup t : Set (LG p)).indicator F (g * (τ.1, 1)) ∂Measure.haar (G := WeilGroup.inertia p)) (Set.ext fun τ => and_iff_right τ.2)).trans ?_
    exact setAverage_congr_fun (o.preimage (ci.comp continuous_subtype_val)).measurableSet (.of_forall fun τ k => i τ.1 k)

theorem hasFactor_iff (W : CommonWitness) {d : ℕ} (c : IsChar d fun g : CompletionLanglandsSubgroup t => F g) (h : PlaceOf t v) {β : Multiset ℂ} : HasFactor t v F β ↔ HasArtinLFactor t v F β := by
  have q1 := Places.one_lt_q v
  have q0 := one_pos.trans q1
  have lg (k : ℕ) : -2 * Real.logb (q v) (q v ^ (-(k : ℝ) / 2)) = k := by rw [Real.logb_rpow q0 q1.ne']; ring
  refine ⟨fun ⟨b, u, e, k⟩ => ?_, fun fac => ⟨β.map fun z => (z / ‖z‖, ⌊-2 * Real.logb (q v) ‖z‖⌋₊), ?_, ?_, fun (g : LG p) m j d j0 => ?_⟩⟩
  · have n : ∀ y ∈ b, ‖y.1 * ((q v ^ (-(y.2 : ℝ) / 2) : ℝ) : ℂ)‖ = q v ^ (-(y.2 : ℝ) / 2) := fun y hy => by
      rw [norm_mul, u y hy, one_mul, norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos q0 _).le]
    subst e
    refine ⟨Multiset.forall_mem_map_iff.2 fun y hy => ⟨y.2, n y hy⟩, fun g m j d => ?_⟩
    refine (mean_eq W c m).symm.trans ((k g (mem_fixing.2 m) j ((Places.hasDegree_iff h g j).2 d) j.2).trans ?_)
    rw [Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun y hy => ?_)
    rw [Function.comp, sp, n y hy, lg, Nat.floor_natCast, mul_div_cancel_right₀ _ (ofReal_ne_zero.2 (Real.rpow_pos_of_pos q0 _).ne')]
    rfl
  · refine Multiset.forall_mem_map_iff.2 fun z hz => ?_
    obtain ⟨k, hk⟩ := fac.1 z hz
    have : ‖z‖ ≠ 0 := (hk ▸ Real.rpow_pos_of_pos q0 _).ne'
    simp [this]
  · rw [Multiset.map_map]
    refine ((Multiset.map_congr rfl fun z hz => ?_).trans (Multiset.map_id _)).symm
    obtain ⟨k, hk⟩ := fac.1 z hz
    have : -2 * Real.logb (q v) ‖z‖ = k := hk ▸ lg k
    simp only [Function.comp, this, Nat.floor_natCast, ← hk]
    exact div_mul_cancel₀ _ (ofReal_ne_zero.2 (hk ▸ Real.rpow_pos_of_pos q0 _).ne')
  · rw [Multiset.map_map]
    exact (mean_eq W c (mem_fixing.1 m)).trans (fac.2 g (mem_fixing.1 m) ⟨j, j0⟩ ((Places.hasDegree_iff h g j).1 d))

theorem ofRoots_congr {γ δ : Sys K} (h : γ =ᶠ[cofinite] δ) : ofRoots γ = ofRoots δ :=
  congrArg Classical.epsilon (funext fun _ => propext ⟨fun k => k.trans h, fun k => k.trans h.symm⟩)

theorem fam_ofRoots [Footing] (W : CommonWitness) (g : Good K) {γ : Sys K} (w : IsWeaklyAutomorphic γ) (t : K →+* PadicAlgCl p) : W.M.fam t (ofRoots γ).roots = W.M.fam t γ := by
  obtain ⟨φ, h⟩ := (W.M.aut K γ).1 ⟨w, .inl g⟩
  rw [W.liftingCondition.well K φ _ h, W.liftingCondition.well K φ _ (((W.liftingCondition.rules K).2.2.1.congr φ _ _ h).2 ((GoodField₂.formProperties_of_good g).sum.ex γ w).symm)]

theorem induce_one (W : CommonWitness) [Algebra K E] : induce K (one E) = ofRoots (WhittakerExponentBound.ind E (ch 1)) :=
  ofRoots_congr ((Extension.up (one_roots E W)).mono fun _ h => finsum_mem_congr rfl fun w e => by rw [(h w e).2])

def onSums (W : CommonWitness) : Family := fun {_} _ _ {p} _ t P => W.M.fam (p := ⟨p, Fact.out⟩) t P.roots
def onSystems (R : Family) : Local.Family := fun t γ => R t (ofRoots γ)

theorem local_of (W : CommonWitness) {P : Isobaric K} (o : GoodFieldModel.IsGoodFieldOrRankOne P.roots) (t : K →+* PadicAlgCl p) :
    (IsCharacter P.rank fun g : fixing t => W.M.fam t P.roots g.1) ∧ ∀ v, PlaceOf t v → HasFactor t v (W.M.fam t P.roots) (P.roots v) :=
  have c := W.liftingCondition.char K p t _ _ (has P) o
  ⟨isCharacter_iff.2 (rank P ▸ c), fun v h => (hasFactor_iff W c h).2 (congrFun (lr_eq P) v ▸ W.liftingCondition.factor K p t v _ (wa P) o h)⟩

theorem gives (W : CommonWitness) (g : Good K) : GivesFactors K (onSums W) := fun p _ t _ => local_of (p := ⟨p, Fact.out⟩) W (.inl g) t

section
variable (W : CommonWitness) (g : Good K) {R : Family} (h : GivesFactors K R) (p : Nat.Primes) (t : K →+* PadicAlgCl p)
include g h
theorem char_of [Footing] (Y γ) (k : Has Y γ) : IsChar Y.rank fun g : CompletionLanglandsSubgroup t => onSystems R t γ g :=
  ((GoodField₂.formProperties_of_good g).sum.max _ Y γ k ((GoodField₂.formProperties_of_good g).sum.ex γ ((api K).sat Y γ k).1)).2.1 ▸ isCharacter_iff.1 (h p t _).1
include W
theorem factor_of [Footing] (v γ) (w : IsWeaklyAutomorphic γ) (k : Local.PlaceOf t v) : HasArtinLFactor t v (onSystems R t γ) (lr γ v) := by
  rw [← (api K).congr _ _ ((GoodField₂.formProperties_of_good g).sum.ex γ w), lr_eq]
  exact (hasFactor_iff W (isCharacter_iff.1 (h p t _).1) k).1 ((h p t _).2 v k)
omit h
theorem restricts [Footing] (u : ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) γ, IsWeaklyAutomorphic γ → ∀ g ∈ CompletionLanglandsSubgroup t, onSystems R t γ g = W.M.fam t γ g) : Restricts K W.L R := fun ε p _ P x m => by
  refine .trans ?_ ((u ⟨p, Fact.out⟩ _ _ (wa P) x (mem_fixing.1 m)).trans (fin W ε (.inl g) ⟨p, Fact.out⟩ x).symm)
  exact congrArg (R _ · x) (Extension.of_eq (GoodField₂.formProperties_of_good g).sum .rfl).symm
end

theorem finite [Footing] (W : CommonWitness) (K : Type) [Field K] [NumberField K] (g : Good K) : (∃ R : Family, IsLocal K R) ∧ ∀ R : Family, IsLocal K R → Restricts K W.L R := by
  obtain ⟨a, u, -⟩ := (W.loc K g).parameters
  have ex := (GoodField₂.formProperties_of_good g).sum.ex
  refine ⟨⟨onSums W, gives W g, fun P Q p _ t x m => ?_, fun F _ _ _ p _ t x m => ?_⟩,
    fun R h => restricts W g (u _ _ a ⟨fun p t => char_of g h.factors p t, fun p t => factor_of W g h.factors p t, fun γ δ c d => ⟨(a.mul γ δ c d).1, fun p t x m => ?_⟩, fun F _ _ _ => ⟨(a.zeta F).1, fun p t x m => ?_⟩⟩)⟩
  · obtain ⟨w, k⟩ := a.mul _ _ (wa P) (wa Q)
    exact (congrFun (fam_ofRoots (p := ⟨p, Fact.out⟩) W g w t) x).trans (k ⟨p, Fact.out⟩ t x (mem_fixing.1 m))
  · obtain ⟨w, k⟩ := a.zeta F
    rw [induce_one W]
    refine (congrFun (fam_ofRoots (p := ⟨p, Fact.out⟩) W g w t) x).trans ((k ⟨p, Fact.out⟩ t x (mem_fixing.1 m)).trans ?_)
    congr 2
    exact Finset.ext fun t' => by rw [Finset.mem_filter, Finset.mem_filter]; exact and_congr_right' (and_congr_right' mem_fixing.symm)
  · refine .trans ?_ (h.mul (ofRoots γ) (ofRoots δ) p t x (mem_fixing.2 m))
    exact congrArg (R t · x) (ofRoots_congr (by filter_upwards [ex γ c, ex δ d] with v e f; rw [e, f]))
  · refine .trans (congrArg (R t · x) (induce_one W).symm) ((h.zeta F p t x (mem_fixing.2 m)).trans ?_)
    congr 2
    exact Finset.ext fun t' => by rw [Finset.mem_filter, Finset.mem_filter]; exact and_congr_right' (and_congr_right' mem_fixing)

theorem finiteAll [Footing] (t : AdelicTransferComparison.Transfers) (W : CommonWitness) (K : Type) [Field K] [NumberField K] :
    (∃ R : Family, IsLocalSystem R) ∧ ∀ R : Family, IsLocalSystem R → Restricts K W.L R := by
  have u := ((W.scene t).par.parameters.2.2 K).2.2
  refine ⟨⟨onSums W, fun k _ _ => ⟨gives W (allGood t k), fun F _ _ _ p _ s P x m => ?_⟩⟩, fun R h => restricts W (allGood t K) fun p s γ w x m =>
    (u (onSystems R) ⟨fun k _ _ p s => char_of (allGood t k) (h k).1 p s, fun k _ _ p s => factor_of W (allGood t k) (h k).1 p s, fun k F _ _ _ _ _ p s γ w x m => ?_⟩ p s γ w x m).trans
      (u _ (W.isRec t) p s γ w x m).symm⟩
  · obtain ⟨w, b⟩ := W.liftingCondition.base k F _ (wa P) (.inl (allGood t k)) (.inl (allGood t F))
    exact (congrFun (fam_ofRoots (p := ⟨p, Fact.out⟩) W (allGood t F) w.1 s) x).trans (b ⟨p, Fact.out⟩ s x (mem_fixing.1 m))
  · refine .trans ?_ ((h k).2 F p s (ofRoots γ) x (mem_fixing.2 m))
    exact congrArg (R s · x) (ofRoots_congr ((Extension.down ((goodFieldProperties_of_transfers t k).sum.ex γ w)).mono fun v e => congrArg (Multiset.map _) e.symm))

theorem factor (W : CommonWitness) (ε : E →+* Qbar) (P : Isobaric E) (p : ℕ) [Fact p.Prime] (v) : P.rank = 1 → W.L.IsPlace ε p v →
    HasFactor ((W.L.padic p).comp ε) v (fun g => W.L.χ ε P (W.L.fin p g)) (P.roots v) := fun r h => by
  have o := ok (P := P) (.inr r)
  rw [show (fun g => W.L.χ ε P (W.L.fin p g)) = _ from funext (fin W ε o ⟨p, Fact.out⟩)]
  exact (local_of (p := ⟨p, Fact.out⟩) W o _).2 v h

theorem frobenius (W : CommonWitness) (F : Type) [Field F] [NumberField F] (ε : F →+* Qbar) (v : Pl F) : ∃ z, IsFrobenius W.L ε v z := by
  obtain ⟨p, t, h⟩ := (W.liftingCondition.named F).1 v
  obtain ⟨g, m, d⟩ := (((W.liftingCondition.named F).2 p t).2 v h).1.2
  obtain ⟨y, hy⟩ := ((W.liftingCondition.rules F).2.2.2 p).1.ex t
  obtain ⟨x, hx⟩ := GoodField₂.Group.ex W.toScene ε
  obtain ⟨w, rfl⟩ : ∃ w, y = w * x := ⟨y * x⁻¹, by group⟩
  obtain rfl : t = (W.M.e p).comp (move W.L w ε) := RingHom.ext fun a => (hy a).symm.trans (congrArg (W.M.e p) (carries hx w a))
  refine ⟨⟨w⁻¹ * W.M.j p g * w, (GoodField₂.Group.mem hx _).2 ?_⟩, p, _, w, g, h, (Places.hasDegree_iff h g 1).2 (by simpa using d), ?_⟩
  · convert (((W.liftingCondition.rules F).2.2.2 p).1.mem _ _ g hy).2 m using 1
    group
  · show w * (w⁻¹ * W.M.j p g * w) * w⁻¹ = W.M.j p g
    group

end GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
