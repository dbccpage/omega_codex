import Gln.GaussianModel.QuaternionForms.LocalFactors.ThetaCodeField
import Gln.GaussianModel.LanglandsGroup.TransferCountabilityGerms
import Gln.GaussianModel.LanglandsGroup.Models.Transfer
import Gln.GaussianModel.LanglandsGroup.Models.MatrixModel

noncomputable section
namespace UnramifiedPlaces
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Set Function Filter Topology MeasureTheory QuaternionForms QuaternionForms.Translations
open GaussianFoundations.Motives (GalQ)
open GaussianFoundations.Motives.Conductors (slice slice_univ)
open Maass.Legs (CoverPoint Restricts)

variable {Λ Λ' Ω : Lin} [World Λ] [World Λ'] [Tensor Ω] {Θ : Integers.Theta Λ} {Θ' : Integers.Theta Λ'} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z}
  {K L : Type} [CField K] [CField L] {α : Translations K GaussianFoundations.Flow.line} {β : Translations L Z} {φ : OpsIn K Λ} {ψ : OpsIn L Λ}

variable (Θ) in
def HasTower : Prop := ∃ M : Integers.Cover Θ (.prod GalQ), ∀ U : Subgroup GalQ, U.Normal → IsOpen (U : Set GalQ) →
  ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, LanglandsGroupTheory.IsFrobenius M p θ → ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * GaussianFoundations.Flow.snd GalQ θ ∈ U

theorem eventually_primes {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) : ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, P ⟨p, hp⟩ := by
  have fin : (Subtype.val '' {p : Nat.Primes | ¬P p}).Finite := (eventually_cofinite.1 h).image _
  rw [← Nat.cofinite_eq_atTop]
  exact fin.eventually_cofinite_notMem.mono fun p n hp => by_contra fun k => n ⟨⟨p, hp⟩, k, rfl⟩

theorem noSmallSubgroups_discrete (M : Type) [Group M] [TopologicalSpace M] [DiscreteTopology M] : Galois.NoSmallSubgroups M :=
  ⟨{1}, (isOpen_discrete _).mem_nhds rfl, fun _ l => le_bot_iff.1 l⟩

def toQuotient (U : Subgroup GalQ) [U.Normal] : GaussianFoundations.Flow.prod GalQ →ₜ* GalQ ⧸ U :=
  .comp ⟨QuotientGroup.mk' U, QuotientGroup.continuous_mk⟩ (GaussianFoundations.Flow.snd GalQ)

theorem toQuotient_apply (U : Subgroup GalQ) [U.Normal] (z) : toQuotient U z = (GaussianFoundations.Flow.snd GalQ z : GalQ ⧸ U) := rfl

theorem frobenius_conj {U : Subgroup GalQ} [U.Normal] {p : ℕ} {θ θ' g : GaussianFoundations.Flow.prod GalQ}
    (h : ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * GaussianFoundations.Flow.snd GalQ θ ∈ U) (e : toQuotient U θ' = toQuotient U (g * θ * g⁻¹)) :
    ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * GaussianFoundations.Flow.snd GalQ θ' ∈ U := by
  obtain ⟨σ, s, k⟩ := h
  have q : (σ : GalQ ⧸ U) = GaussianFoundations.Flow.snd GalQ θ := QuotientGroup.eq.2 k
  refine ⟨_, s.conj (GaussianFoundations.Flow.snd GalQ g), QuotientGroup.eq.1 ?_⟩
  rw [toQuotient_apply, toQuotient_apply, map_mul, map_mul, map_inv] at e
  rw [e]
  simp only [QuotientGroup.mk_mul, q]

theorem isTower_of_frobenius {E : α.Extension (.prod GalQ)} {κ} (A : Cone.Arithmetic E.β κ) (f : ∀ (U : Subgroup GalQ) [U.Normal], IsOpen (U : Set GalQ) →
    E.Frobenius (fun σ => (GaussianFoundations.Flow.snd GalQ σ : GalQ ⧸ U)) fun p g => ∃ σ, Motives.IsFrobenius p σ ∧ σ = g) (D μ) (s : Cone.Splits κ D μ) :
    Weil.IsTower (GaussianFoundations.Flow.snd GalQ) D μ := by
  obtain ⟨S, ⟨𝓔, c, g⟩, i⟩ := A.crossing
  refine ⟨⟨mapsTo_univ .., fun _ a _ b => Prod.ext (a.trans b.symm), fun g _ => ⟨(1, g), rfl, rfl⟩⟩, 𝓔, κ, S, ⟨c, g, i, fun V o => ?_⟩, s⟩
  obtain ⟨U, le⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one ⟨V.isClosed_of_isOpen o, o⟩ V.one_mem
  have := QuotientGroup.discreteTopology U.isOpen'
  refine (Extension.Frobenius.ae (f := (QuotientGroup.mk' U.toSubgroup).comp (GaussianFoundations.Flow.snd GalQ).1) (f _ U.isOpen') A).mono fun p k hp j l => ?_
  obtain ⟨θ, ⟨σ, fr, e⟩, k⟩ := k hp
  refine (k j l (GaussianFoundations.Flow.snd GalQ ⁻¹' (QuotientGroup.mk ⁻¹' {x : GalQ ⧸ U.toSubgroup | ∃ σ, Motives.IsFrobenius p σ ∧ ↑(σ ^ j) = x}))
    (((isOpen_discrete _).preimage (QuotientGroup.continuous_mk (N := U.toSubgroup))).preimage (map_continuous _)).measurableSet
      fun g z q => ⟨_, fr.conj (GaussianFoundations.Flow.snd GalQ g), ?_⟩).mono fun _ => .imp fun _ => .imp_right fun e => le (QuotientGroup.eq.1 e)
  replace q : (GaussianFoundations.Flow.snd GalQ z : GalQ ⧸ U.toSubgroup) = ↑σ ^ j := e ▸ q
  simp [q]

variable [Integers.Large Λ]

open GaussianFoundations.Cross in
theorem arithmetic_points (h : ψ.PresentsCover N β) : ∃ κ, Cone.Arithmetic β κ ∧ ∀ (p : Nat.Primes) (Ω : Lin) [Tensor Ω] (x : CoverPoint N Ω),
    Z.HasLength x.periods (Real.log p) → ∀ j > (0 : ℕ), ∀ᵐ z ∂slice κ p j, z ∈ classes x.periods (j * Real.log p) := by
  obtain ⟨Λ', _, R, κ, k, G⟩ := h.globalCurve
  obtain ⟨⟨C, box⟩, primes⟩ := Motives.GaloisCurveConstruction.arithmetic R
  obtain ⟨S, s⟩ := exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (orbits_point (R.curve.place v) l).le_atom k (fun _ => l) l.pos q (weight_of_quadratic (C := R.curve.square) box _)⟩⟩
  refine ⟨κ, ⟨h.algClosed N.act.constants_le, G, S, ⟨_, k, s.gives⟩, s.integral⟩, fun p Ω _ x l j pos => ?_⟩
  rw [← x.extend_periods R] at l ⊢
  have := l.pos
  have big := (orbits_point (R.extend x) l).le_measure k l.pos.le (by positivity) (fun _ => l.multiple j) (weight_one s.binomial (by positivity))
  have total := slice_univ s.full p.2 pos
  rw [slice, Measure.restrict_apply_univ] at total
  have m := (isCompact_classes (R.curve.isClosed_periods (R.extend x)) (j * Real.log p)).measurableSet
  rw [slice, ← Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ => pos_of_classes)
    (by simpa [total, iUnion_const] using big) m.nullMeasurableSet (by simp [total]))]
  exact ae_restrict_mem m

theorem stabiliser_point (h : ψ.PresentsCover N β) {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M] [T2Space M]
    (f : Z →ₜ* M) {p : Nat.Primes} {x : CoverPoint N Ω} (l : Z.HasLength x.periods (Real.log p)) (un : ∀ u ∈ x.periods, Z.pos u = 0 → f u = 1)
    {θ} (t : θ ∈ x.periods) (e : Z.pos θ = Real.log p) {o : β.Place} (k : o.IsOver p) :
    (∀ σ ∈ o.D, Z.pos σ = 0 → f σ = 1) ∧ ∃ τ ∈ o.D, Z.pos τ = Real.log p ∧ IsConj (f θ) (f τ) := by
  obtain ⟨κ, A, cls⟩ := arithmetic_points h
  refine A.stabiliser f (fun j z => (cls p Ω x l j z).mono fun _ ⟨a, u, m, q, w⟩ => isConj_iff.2 ⟨f a, ?_⟩) k
  have := un _ (mul_mem (inv_mem (pow_mem t j)) m) (by simp [e, q])
  simp only [map_mul, map_inv, map_pow, inv_mul_eq_one] at this
  simp [← w, this]

theorem inertia_le (h : ψ.PresentsCover N β) {p : Nat.Primes} {o : β.Place} (k : o.IsOver p) {V : Subgroup Z} (normal : V.Normal)
    (op : IsOpen (V : Set Z)) (ne : V.index ≠ 0) {x : CoverPoint N Ω} (l : Z.HasLength x.periods (Real.log p))
    (un : ∀ u ∈ x.periods, Z.pos u = 0 → u ∈ V) : ∀ u ∈ o.D, Z.pos u = 0 → u ∈ V := by
  have : DiscreteTopology (Z ⧸ V) := QuotientGroup.discreteTopology op
  have : Finite (Z ⧸ V) := Nat.finite_of_card_ne_zero ne
  obtain ⟨θ, t, e⟩ := l.mem
  have key := stabiliser_point h (M := Z ⧸ V) ⟨QuotientGroup.mk' V, QuotientGroup.continuous_mk⟩ l
    (fun u m z => (QuotientGroup.eq_one_iff u).2 (un u m z)) t e k
  exact fun u m z => (QuotientGroup.eq_one_iff u).1 (key.1 u m z)

theorem inertia_le_of_forall (h : ψ.PresentsCover N β) {p : Nat.Primes} {o : β.Place} (k : o.IsOver p) {V : Subgroup Z} (normal : V.Normal)
    (op : IsOpen (V : Set Z)) (ne : V.index ≠ 0) (un : ∀ (Ω : Lin) [Tensor Ω] (x : CoverPoint N Ω), Z.HasLength x.periods (Real.log p) →
      ∀ u ∈ x.periods, Z.pos u = 0 → u ∈ V) : ∀ u ∈ o.D, Z.pos u = 0 → u ∈ V := by
  obtain ⟨θ, -, Ω, _, x, -, l⟩ := LanglandsGroupTheory.exists_frobenius N p
  exact inertia_le h k normal op ne l (un Ω x l)

theorem HasTower.tower (h : φ.PresentsCover Θ.cover α) (t : HasTower Θ) : ∃ (T : α.Extension (.prod GalQ)) (κ : Measure (GaussianFoundations.Flow.prod GalQ)),
    Cone.Arithmetic T.β κ ∧ ∀ D μ, Cone.Splits κ D μ → Weil.IsTower (GaussianFoundations.Flow.snd GalQ) D μ := by
  obtain ⟨M, t⟩ := t
  obtain ⟨X, ψ, k⟩ := h.exists_extension M
  obtain ⟨κ, A, -⟩ := arithmetic_points k
  refine ⟨X, κ, A, isTower_of_frobenius A fun U normal op => ?_⟩
  have : DiscreteTopology (GalQ ⧸ U) := QuotientGroup.discreteTopology op
  have ev := (t U normal op).and (LanglandsGroupTheory.eventually_unramified M (toQuotient U) (noSmallSubgroups_discrete _))
  refine (eventually_primes ev).mono fun p a hp => ?_
  obtain ⟨θ, fr⟩ := LanglandsGroupTheory.exists_frobenius M ⟨p, hp⟩
  obtain ⟨σ, s, near⟩ := (a hp).1 θ fr
  obtain ⟨e, Ω, _, x, m, l⟩ := fr
  obtain ⟨o, ov⟩ := A.exists_place (some ⟨p, hp⟩)
  obtain ⟨one, τ, n, q, c⟩ := stabiliser_point (p := ⟨p, hp⟩) k (toQuotient U) l ((a hp).2 x l) m e ov
  obtain ⟨y, c⟩ := isConj_iff.1 c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have w : toQuotient U θ = (σ : GalQ ⧸ U) := (QuotientGroup.eq.2 near).symm
  have c' : ((g * σ * g⁻¹ : GalQ) : GalQ ⧸ U) = toQuotient U τ := by
    rw [← c, w, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  exact ⟨o, ov, one, τ, n, q, _, s.conj g, c'⟩

theorem HasTower.of_numberFields (h : RayClassTheory.HasNumberFields Θ) : HasTower Θ := by
  obtain ⟨M, t⟩ := h
  refine ⟨M, fun U normal op => ?_⟩
  have : DiscreteTopology (GalQ ⧸ U) := QuotientGroup.discreteTopology op
  have a := exists_of_likely (Filter.Eventually.and (t _ (op.mem_nhds U.one_mem)) (LanglandsGroupTheory.likely_isFrobenius M))
  filter_upwards [a, LanglandsGroupTheory.eventually_conj M (toQuotient U) (noSmallSubgroups_discrete _)] with p ⟨v, ⟨σ, s, near⟩, ⟨u, m, e⟩, fr⟩ conj θ k
  obtain ⟨g, c⟩ := conj u θ (fr u m e) k
  exact frobenius_conj ⟨σ, s, near u m e⟩ c

theorem HasTower.transfer [Integers.Large Λ'] (t : HasTower Θ') (same : LanglandsGroupTheory.SameGroup Θ Θ') : HasTower Θ := by
  obtain ⟨M', t⟩ := t
  obtain ⟨Z, N, a⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  obtain ⟨Z', N', a'⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ'
  obtain ⟨e, mor⟩ := same a a'
  obtain ⟨f, r'⟩ := a'.exists_restricts M'
  obtain ⟨q, onto, m⟩ : ∃ q : Z →ₜ* GaussianFoundations.Flow.prod GalQ, Surjective q ∧ LanglandsGroupTheory.IsMorphism N M' q :=
    ⟨_, r'.surjective.comp e.surjective, (LanglandsGroupTheory.IsMorphism.of_restricts r').comp mor⟩
  obtain ⟨M, r⟩ := Motives.GaloisCurveConstruction.exists_quotient N (Z' := .prod GalQ) ⟨q, onto, m.pos⟩
  have res : Restricts N M q := ⟨fun _ _ _ x => (r.mem.1 x).1, onto, m.pos, fun u _ x => r.act x u⟩
  refine ⟨M, fun U normal op => ?_⟩
  have : DiscreteTopology (GalQ ⧸ U) := QuotientGroup.discreteTopology op
  have lie := noSmallSubgroups_discrete (GalQ ⧸ U)
  filter_upwards [t U normal op, m.frobenius (toQuotient U) lie, LanglandsGroupTheory.eventually_conj M (toQuotient U) lie] with p near mor conj θ k
  obtain ⟨z, fr⟩ := LanglandsGroupTheory.exists_frobenius M' p
  obtain ⟨z', fr'⟩ := LanglandsGroupTheory.exists_frobenius N p
  obtain ⟨g, c⟩ := mor z z' fr fr'
  obtain ⟨g', c'⟩ := conj _ θ (fr'.restrict res) k
  exact frobenius_conj (frobenius_conj (near z fr) c) c'

theorem hasTower (eq : LanglandsGroupTheory.Equipped Λ) (Θ : Integers.Theta Λ) : HasTower Θ := by
  obtain ⟨O, copy⟩ := eq.exists_origin (‹Integers.Large Λ›).swaps
  have first : HasTower O.codes.Θ := .of_numberFields O.codes.hasNumberFields
  obtain ⟨_, _, _, Θ', same, t⟩ := (copy.inherits.reaches (LanglandsGroupTheory.reaches_self (P := fun _ _ Θ => HasTower Θ) first)).sameGroup eq.hard Θ
  exact t.transfer same

end UnramifiedPlaces
