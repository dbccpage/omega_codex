import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.GeneratorPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.TorsionCuspInfiniteOrder

namespace AbsoluteGrothendieck.CrossedProductTowers.LA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.GA
noncomputable section

def Reps {α : Type} (r : α → α → Prop) (R : α → Prop) (B : Finset α) : Prop :=
  (∀ a ∈ B, R a) ∧ (∀ a ∈ B, ∀ b ∈ B, r a b → a = b) ∧ ∀ a, R a → ∃ b ∈ B, r b a

theorem lc_sum {α M : Type} [AddCommMonoid M] {r : α → α → Prop} (hr : Equivalence r) {R : α → Prop} {B B' : Finset α}
    (h : Reps r R B) (h' : Reps r R B') (φ : α → M) (hφ : ∀ a b, R a → r a b → φ a = φ b) :
    ∑ a ∈ B, φ a = ∑ a ∈ B', φ a := by
  choose f hf using fun a (ha : a ∈ B) => h'.2.2 a (h.1 a ha)
  refine Finset.sum_bij f (fun a ha => (hf a ha).1) (fun a ha b hb e => h.2.1 a ha b hb ?_) (fun b hb => ?_)
    fun a ha => hφ _ _ (h.1 a ha) (hr.symm (hf a ha).2)
  · exact hr.trans (hr.symm (hf a ha).2) (e ▸ (hf b hb).2)
  · obtain ⟨a, ha, h1⟩ := h.2.2 b (h'.1 b hb)
    exact ⟨a, ha, h'.2.1 _ (hf a ha).1 _ hb (hr.trans (hf a ha).2 h1)⟩

theorem lc_ex {α : Type} {r : α → α → Prop} (hr : Equivalence r) (R : α → Prop) {S : Set α} (hS : S.Finite)
    (h : ∀ a, R a → ∃ b ∈ S, r b a) : ∃ B, Reps r R B := by
  classical
  let s : Setoid α := ⟨r, hr⟩
  have hfin : (Quotient.mk s '' {a | R a}).Finite := (hS.image (Quotient.mk s)).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, h1⟩ := h a ha
    exact ⟨b, hb, Quotient.sound h1⟩)
  choose f hf1 hf2 using fun q : hfin.toFinset => (hfin.mem_toFinset.1 q.2)
  refine ⟨Finset.univ.image f, fun a ha => ?_, fun a ha b hb e => ?_, fun a ha => ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ha
    exact hf1 q
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hb
    rw [show q = q' from Subtype.ext ((hf2 q).symm.trans ((Quotient.sound e).trans (hf2 q')))]
  · exact ⟨f ⟨_, hfin.mem_toFinset.2 ⟨a, ha, rfl⟩⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Quotient.exact (s := s) (hf2 _)⟩

theorem lc_filter {α : Type} {r : α → α → Prop} (hr : Equivalence r) {R R' : α → Prop} [DecidablePred R']
    {B : Finset α} (h : Reps r R B) (h1 : ∀ a, R' a → R a) (h2 : ∀ a b, R' a → r a b → R' b) :
    Reps r R' (B.filter R') :=
  ⟨fun a ha => (Finset.mem_filter.1 ha).2,
    fun a ha b hb => h.2.1 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1, fun a ha => by
      obtain ⟨b, hb, h3⟩ := h.2.2 a (h1 a ha)
      exact ⟨b, Finset.mem_filter.2 ⟨hb, h2 a b ha (hr.symm h3)⟩, h3⟩⟩

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

def ConjugateCuspPowerHom₂ (A : Arith X) (c : Fin X.n) (t : X.F) : Multiplicative ℤ_[p] →* X.F :=
  (MulAut.conj t).toMonoidHom.comp (A.marked c).choose

theorem continuous_conjCuspParam (c : Fin X.n) (t : X.F) : Continuous (ConjugateCuspPowerHom₂ A c t) :=
  (continuous_const.mul (A.marked c).choose_spec.1).mul continuous_const

theorem conjCuspParam_one (c : Fin X.n) (t : X.F) : ConjugateCuspPowerHom₂ A c t (Multiplicative.ofAdd 1) = t * X.x c * t⁻¹ := by
  rw [← (A.marked c).choose_spec.2.1]; rfl

theorem conjCuspParam_injective (c : Fin X.n) (t : X.F) : Function.Injective (ConjugateCuspPowerHom₂ A c t) :=
  (MulAut.conj t).injective.comp (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_inj p X.hyp.2.1 c _ (A.marked c).choose_spec.1
    (A.marked c).choose_spec.2.1)

theorem range_conjCuspParam (c : Fin X.n) (t : X.F) : (ConjugateCuspPowerHom₂ A c t).range = Cyc (t * X.x c * t⁻¹) := by
  rw [range_padicHom_eq_procyclic (continuous_conjCuspParam c t), conjCuspParam_one]

theorem conjCuspParam_mul (c : Fin X.n) (v t : X.F) {s : X.F} (hs : s ∈ Cyc (X.x c)) (a : Multiplicative ℤ_[p]) :
    ConjugateCuspPowerHom₂ A c (v * t * s) a = v * ConjugateCuspPowerHom₂ A c t a * v⁻¹ := by
  rw [← (A.marked c).choose_spec.2.1, ← range_padicHom_eq_procyclic (A.marked c).choose_spec.1] at hs
  obtain ⟨b, rfl⟩ := hs
  show v * t * _ * _ * _ = v * (t * _ * t⁻¹) * v⁻¹
  rw [mul_assoc (v * t), ← map_mul, mul_comm b a, map_mul]
  group

variable (T : Pre A)
def gn (V : Subgroup X.F) (O : Place (Qb p) T.KK) : X.F := Classical.epsilon (T.Gen V O)
def cu (O : Place (Qb p) T.KK) : Fin X.n := (T.cusp O).choose
def tu (O : Place (Qb p) T.KK) : X.F := (T.cusp O).choose_spec.choose
def hh (V : Subgroup X.F) (O : Place (Qb p) T.KK) : ℤ_[p] :=
  Classical.epsilon fun h => ConjugateCuspPowerHom₂ A (cu T O) (tu T O) (Multiplicative.ofAdd h) = gn T V O
def placesConjugateUnder₂ (V : Subgroup X.F) (O O' : Place (Qb p) T.KK) : Prop := ∃ d ∈ V, T.MapsPlaceTo₃ d O O'
def IsBranchPlaceOverCusp₂ (V : Subgroup X.F) (c : Fin X.n) (t : X.F) (O : Place (Qb p) T.KK) : Prop :=
  gn T V O ≠ 1 ∧ cu T O = c ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c), tu T O = v * t * s

theorem placeConjRel_equivalence (V : Subgroup X.F) : Equivalence (placesConjugateUnder₂ T V) :=
  ⟨fun O => ⟨1, one_mem _, lb_mv_one O⟩, fun ⟨_, h1, h2⟩ => ⟨_, inv_mem h1, lb_mv_inv h2⟩,
    fun ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ => ⟨_, mul_mem h3 h1, lb_mv_mul h2 h4⟩⟩

variable {T} {V : Subgroup X.F} (hG : GaloisTheoryStatement p) (hV : IsOpen (V : Set X.F))
include hG hV

theorem inertiaGenerator_spec (O : Place (Qb p) T.KK) : T.Gen V O (gn T V O) :=
  Classical.epsilon_spec ((hG X A T.toPre0 V hV).2.2.2.2.2.1 O).2.exists

theorem inertiaGenerator_eq {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) : gn T V O = ν :=
  ((hG X A T.toPre0 V hV).2.2.2.2.2.1 O).2.unique (inertiaGenerator_spec hG hV O) h

theorem inertiaGenerator_mem (O : Place (Qb p) T.KK) : gn T V O ∈ V ∧ T.MapsPlaceTo₃ (gn T V O) O O :=
  ((inertiaGenerator_spec hG hV O).1 _).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))

theorem inertiaExponent_spec (O : Place (Qb p) T.KK) : ConjugateCuspPowerHom₂ A (cu T O) (tu T O) (Multiplicative.ofAdd (hh T V O)) = gn T V O := by
  have h := (inertiaGenerator_mem hG hV O).2
  have h1 : gn T V O ∈ Cyc (tu T O * X.x (cu T O) * (tu T O)⁻¹) :=
    (T.cusp O).choose_spec.choose_spec ⟨_, h.1⟩ rfl fun z => by rw [h.2, towerAction_eq_act_of_inl_mem₃ T.toPre0 h.1]
  rw [← range_conjCuspParam (A := A)] at h1
  exact Classical.epsilon_spec (p := fun h => ConjugateCuspPowerHom₂ A (cu T O) (tu T O) (Multiplicative.ofAdd h) = gn T V O) h1

variable (hC : Cus_Cut p)
include hC

theorem inertiaExponent_eq {O : Place (Qb p) T.KK} {c : Fin X.n} {t : X.F} {h : ℤ_[p]} (h0 : gn T V O ≠ 1)
    (h1 : ConjugateCuspPowerHom₂ A c t (Multiplicative.ofAdd h) = gn T V O) :
    cu T O = c ∧ (∃ s ∈ Cyc (X.x c), tu T O = t * s) ∧ hh T V O = h := by
  have h2 := inertiaExponent_spec hG hV O
  obtain ⟨h3, h4⟩ := (hC X A V hV).1 c (cu T O) t (tu T O) _ h0 (range_conjCuspParam (A := A) c t ▸ ⟨_, h1⟩)
    (range_conjCuspParam (A := A) _ _ ▸ ⟨_, h2⟩)
  subst h3
  refine ⟨rfl, ⟨_, h4, by group⟩, ?_⟩
  have h5 := conjCuspParam_mul (A := A) (cu T O) 1 t h4 (Multiplicative.ofAdd (hh T V O))
  rw [one_mul, mul_inv_cancel_left, h2, one_mul, inv_one, mul_one, ← h1] at h5
  exact (Multiplicative.ofAdd.injective (conjCuspParam_injective _ _ h5)).symm

theorem inertiaExponent_translate {O O' : Place (Qb p) T.KK} {d : X.F} (hd : d ∈ V) (h : T.MapsPlaceTo₃ d O O') (h0 : gn T V O ≠ 1) :
    gn T V O' = d * gn T V O * d⁻¹ ∧ gn T V O' ≠ 1 ∧ cu T O' = cu T O ∧
      (∃ s ∈ Cyc (X.x (cu T O)), tu T O' = d * tu T O * s) ∧ hh T V O' = hh T V O := by
  have h1 := inertiaGenerator_eq hG hV (lb_gen h hd (inertiaGenerator_spec hG hV O))
  have h2 : gn T V O' ≠ 1 := by rw [h1]; simpa using h0
  refine ⟨h1, h2, inertiaExponent_eq hG hV hC h2 ?_⟩
  rw [h1, ← inertiaExponent_spec hG hV O, ← conjCuspParam_mul _ _ _ (one_mem _), mul_one]

theorem RC_mv {c : Fin X.n} {t : X.F} (O O' : Place (Qb p) T.KK) (h : IsBranchPlaceOverCusp₂ T V c t O) (h' : placesConjugateUnder₂ T V O O') :
    IsBranchPlaceOverCusp₂ T V c t O' := by
  obtain ⟨d, hd, h1⟩ := h'
  obtain ⟨h2, rfl, v, hv, s, hs, h3⟩ := h
  obtain ⟨-, h4, h5, ⟨s', hs', h6⟩, -⟩ := inertiaExponent_translate hG hV hC hd h1 h2
  exact ⟨h4, h5, d * v, mul_mem hd hv, s * s', mul_mem hs hs', by rw [h6, h3]; group⟩

theorem branchRepsOverCusp_iff {c : Fin X.n} {t : X.F} (B : Finset (Place (Qb p) T.KK)) (h : Place (Qb p) T.KK → ℤ_[p]) :
    T.BranchRepsOverCusp V (t * X.x c * t⁻¹) B h ↔ Reps (placesConjugateUnder₂ T V) (IsBranchPlaceOverCusp₂ T V c t) B ∧ ∀ O ∈ B, hh T V O = h O := by
  have e1 : ∀ v : X.F, v * (t * X.x c * t⁻¹) * v⁻¹ = v * t * X.x c * (v * t)⁻¹ := fun v => by group
  have k1 : ∀ O, IsBranchPlaceOverCusp₂ T V c t O → ∃ v ∈ V, ConjugateCuspPowerHom₂ A c (v * t) (Multiplicative.ofAdd (hh T V O)) = gn T V O := by
    rintro O ⟨-, rfl, v, hv, s, hs, h3⟩
    refine ⟨v, hv, ?_⟩
    rw [← inertiaExponent_spec hG hV O, h3, conjCuspParam_mul _ _ _ hs, ← conjCuspParam_mul _ _ _ (one_mem _), mul_one]
  have k2 : ∀ O a, ∀ v ∈ V, gn T V O ≠ 1 → ConjugateCuspPowerHom₂ A c (v * t) (Multiplicative.ofAdd a) = gn T V O →
      IsBranchPlaceOverCusp₂ T V c t O ∧ hh T V O = a := fun O a v hv h0 h1 => by
    obtain ⟨h2, ⟨s, hs, h3⟩, h4⟩ := inertiaExponent_eq hG hV hC h0 h1
    exact ⟨⟨h0, h2, v, hv, s, hs, h3⟩, h4⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    have k3 : ∀ O ∈ B, IsBranchPlaceOverCusp₂ T V c t O ∧ hh T V O = h O := fun O hO => by
      obtain ⟨ν, v, hv, g1, g2, e, g3, g4, g5⟩ := h1 O hO
      obtain rfl := inertiaGenerator_eq hG hV g1
      exact k2 O _ v hv g2 (by rw [← g5]; exact continuous_padicHom_ext (continuous_conjCuspParam _ _) g3 (by rw [conjCuspParam_one, g4, e1]) _)
    refine ⟨⟨fun O hO => (k3 O hO).1, fun O hO O' hO' ⟨d, hd, hm⟩ => h2 O hO O' hO' d hd hm, fun O hO => ?_⟩,
      fun O hO => (k3 O hO).2⟩
    obtain ⟨v, hv, h4⟩ := k1 O hO
    exact h3 O _ v hv (inertiaGenerator_spec hG hV O) hO.1 (by rw [e1, ← range_conjCuspParam (A := A)]; exact ⟨_, h4⟩)
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨fun O hO => ?_, fun O hO O' hO' d hd hm => h2 O hO O' hO' ⟨d, hd, hm⟩, fun O ν v hv g1 g2 g3 => ?_⟩
    · obtain ⟨v, hv, h5⟩ := k1 O (h1 O hO)
      exact ⟨_, v, hv, inertiaGenerator_spec hG hV O, (h1 O hO).1, _, continuous_conjCuspParam c (v * t), by rw [conjCuspParam_one, e1], h4 O hO ▸ h5⟩
    · obtain rfl := inertiaGenerator_eq hG hV g1
      rw [e1, ← range_conjCuspParam (A := A)] at g3
      obtain ⟨a, ha⟩ := g3
      exact h3 O (k2 O a.toAdd v hv g2 ha).1

omit hC in
theorem lc_B0 : ∃ B, Reps (placesConjugateUnder₂ T V) (fun O => gn T V O ≠ 1) B := by
  obtain ⟨S, hS⟩ := T.ram
  haveI : Finite (X.F ⧸ V) := V.quotient_finite_of_isOpen hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  choose mv hmv using fun (d : T.D) O => lb_ex (T := T.toPre0) d.2 O
  refine lc_ex (placeConjRel_equivalence T V) _ (S := Set.image2 (fun (q : T.D ⧸ V.subgroupOf T.D) O => mv q.out⁻¹ O) Set.univ S)
    (Set.finite_univ.image2 _ S.finite_toSet) fun O hO => ?_
  have h := (inertiaGenerator_mem hG hV O).2
  obtain ⟨O0, h0, e, he, h1⟩ := hS O ⟨_, h.1⟩ rfl
    (fun h2 => hO (SemidirectProduct.inl_injective ((congrArg Subtype.val h2).trans (map_one _).symm)))
    fun z => by rw [h.2, towerAction_eq_act_of_inl_mem₃ T.toPre0 h.1]
  have h2 : (e : ArithSemidirectProduct₂ A) = SemidirectProduct.inl (e : ArithSemidirectProduct₂ A).left := by ext <;> simp [he]
  let d : T.D := ⟨(e : ArithSemidirectProduct₂ A).left, show SemidirectProduct.inl _ ∈ T.E from h2 ▸ e.2⟩
  have h3 : T.MapsPlaceTo₃ d O0 O := ⟨d.2, fun z => by
    rw [h1, towerAction_eq_act_of_inl_mem₃ T.toPre0 d.2]
    congr! 3
    exact Subtype.ext h2⟩
  let q : T.D ⧸ V.subgroupOf T.D := QuotientGroup.mk d⁻¹
  have h4 : d * q.out ∈ V.subgroupOf T.D := by
    have := QuotientGroup.eq.1 (q.out_eq.symm : QuotientGroup.mk d⁻¹ = _)
    rwa [inv_inv] at this
  exact ⟨_, ⟨q, trivial, O0, h0, rfl⟩, _, h4, by simpa using lb_mv_mul (lb_mv_inv (hmv q.out⁻¹ O0)) h3⟩

end
end AbsoluteGrothendieck.CrossedProductTowers.LA
