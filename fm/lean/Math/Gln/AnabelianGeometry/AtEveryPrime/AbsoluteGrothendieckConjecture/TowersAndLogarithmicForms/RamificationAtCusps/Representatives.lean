import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.Representatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.GeneratorPowers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements


namespace AbsoluteGrothendieck.CrossedProductTowers.LA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.GA

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def ConjugateCuspPowerHom₂AtEveryPrime (A : ArithAtEveryPrime X) (c : Fin X.n) (t : X.F) : Multiplicative ℤ_[p] →* X.F :=
  (MulAut.conj t).toMonoidHom.comp (A.marked c).choose

theorem continuous_conjCuspParam_atEveryPrime (c : Fin X.n) (t : X.F) : Continuous (ConjugateCuspPowerHom₂AtEveryPrime A c t) :=
  (continuous_const.mul (A.marked c).choose_spec.1).mul continuous_const

theorem conjCuspParam_one_atEveryPrime (c : Fin X.n) (t : X.F) : ConjugateCuspPowerHom₂AtEveryPrime A c t (Multiplicative.ofAdd 1) = t * X.x c * t⁻¹ := by
  rw [← (A.marked c).choose_spec.2.1]; rfl

theorem conjCuspParam_injective_atEveryPrime (c : Fin X.n) (t : X.F) : Function.Injective (ConjugateCuspPowerHom₂AtEveryPrime A c t) :=
  (MulAut.conj t).injective.comp (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_inj p X.hyp.2.1 c _ (A.marked c).choose_spec.1
    (A.marked c).choose_spec.2.1)

theorem range_conjCuspParam_atEveryPrime (c : Fin X.n) (t : X.F) : (ConjugateCuspPowerHom₂AtEveryPrime A c t).range = Cyc (t * X.x c * t⁻¹) := by
  rw [range_padicHom_eq_procyclic (continuous_conjCuspParam_atEveryPrime c t), conjCuspParam_one_atEveryPrime]

theorem conjCuspParam_mul_atEveryPrime (c : Fin X.n) (v t : X.F) {s : X.F} (hs : s ∈ Cyc (X.x c)) (a : Multiplicative ℤ_[p]) :
    ConjugateCuspPowerHom₂AtEveryPrime A c (v * t * s) a = v * ConjugateCuspPowerHom₂AtEveryPrime A c t a * v⁻¹ := by
  rw [← (A.marked c).choose_spec.2.1, ← range_padicHom_eq_procyclic (A.marked c).choose_spec.1] at hs
  obtain ⟨b, rfl⟩ := hs
  show v * t * _ * _ * _ = v * (t * _ * t⁻¹) * v⁻¹
  rw [mul_assoc (v * t), ← map_mul, mul_comm b a, map_mul]
  group
variable (T : PreAtEveryPrime A)

def gnAtEveryPrime (V : Subgroup X.F) (O : Place (Qb p) T.KK) : X.F := Classical.epsilon (T.Gen V O)

def cuAtEveryPrime (O : Place (Qb p) T.KK) : Fin X.n := (T.cusp O).choose

def tuAtEveryPrime (O : Place (Qb p) T.KK) : X.F := (T.cusp O).choose_spec.choose

def hhAtEveryPrime (V : Subgroup X.F) (O : Place (Qb p) T.KK) : ℤ_[p] :=
  Classical.epsilon fun h => ConjugateCuspPowerHom₂AtEveryPrime A (cuAtEveryPrime T O) (tuAtEveryPrime T O) (Multiplicative.ofAdd h) = gnAtEveryPrime T V O

def placesConjugateUnder₂AtEveryPrime (V : Subgroup X.F) (O O' : Place (Qb p) T.KK) : Prop := ∃ d ∈ V, T.MapsPlaceTo₃ d O O'

def IsBranchPlaceOverCusp₂AtEveryPrime (V : Subgroup X.F) (c : Fin X.n) (t : X.F) (O : Place (Qb p) T.KK) : Prop :=
  gnAtEveryPrime T V O ≠ 1 ∧ cuAtEveryPrime T O = c ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c), tuAtEveryPrime T O = v * t * s

theorem placeConjRel_equivalence_atEveryPrime (V : Subgroup X.F) : Equivalence (placesConjugateUnder₂AtEveryPrime T V) :=
  ⟨fun O => ⟨1, one_mem _, lb_mv_one_atEveryPrime O⟩, fun ⟨_, h1, h2⟩ => ⟨_, inv_mem h1, lb_mv_inv_atEveryPrime h2⟩,
    fun ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ => ⟨_, mul_mem h3 h1, lb_mv_mul_atEveryPrime h2 h4⟩⟩
variable {T} {V : Subgroup X.F} (hG : GaloisTheoryStatementAtEveryPrime p) (hV : IsOpen (V : Set X.F))
include hG hV

theorem inertiaGenerator_spec_atEveryPrime (O : Place (Qb p) T.KK) : T.Gen V O (gnAtEveryPrime T V O) :=
  Classical.epsilon_spec ((hG X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2.exists

theorem inertiaGenerator_eq_atEveryPrime {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) : gnAtEveryPrime T V O = ν :=
  ((hG X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2.unique (inertiaGenerator_spec_atEveryPrime hG hV O) h

theorem inertiaGenerator_mem_atEveryPrime (O : Place (Qb p) T.KK) : gnAtEveryPrime T V O ∈ V ∧ T.MapsPlaceTo₃ (gnAtEveryPrime T V O) O O :=
  ((inertiaGenerator_spec_atEveryPrime hG hV O).1 _).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))

theorem inertiaExponent_spec_atEveryPrime (O : Place (Qb p) T.KK) : ConjugateCuspPowerHom₂AtEveryPrime A (cuAtEveryPrime T O) (tuAtEveryPrime T O) (Multiplicative.ofAdd (hhAtEveryPrime T V O)) = gnAtEveryPrime T V O := by
  have h := (inertiaGenerator_mem_atEveryPrime hG hV O).2
  have h1 : gnAtEveryPrime T V O ∈ Cyc (tuAtEveryPrime T O * X.x (cuAtEveryPrime T O) * (tuAtEveryPrime T O)⁻¹) :=
    (T.cusp O).choose_spec.choose_spec ⟨_, h.1⟩ rfl fun z => by rw [h.2, towerAction_eq_act_of_inl_mem₃_atEveryPrime T.toPre0AtEveryPrime h.1]
  rw [← range_conjCuspParam_atEveryPrime (A := A)] at h1
  exact Classical.epsilon_spec (p := fun h => ConjugateCuspPowerHom₂AtEveryPrime A (cuAtEveryPrime T O) (tuAtEveryPrime T O) (Multiplicative.ofAdd h) = gnAtEveryPrime T V O) h1
variable (hC : Cus_Cut_atEveryPrime p)
include hC

theorem inertiaExponent_eq_atEveryPrime {O : Place (Qb p) T.KK} {c : Fin X.n} {t : X.F} {h : ℤ_[p]} (h0 : gnAtEveryPrime T V O ≠ 1)
    (h1 : ConjugateCuspPowerHom₂AtEveryPrime A c t (Multiplicative.ofAdd h) = gnAtEveryPrime T V O) :
    cuAtEveryPrime T O = c ∧ (∃ s ∈ Cyc (X.x c), tuAtEveryPrime T O = t * s) ∧ hhAtEveryPrime T V O = h := by
  have h2 := inertiaExponent_spec_atEveryPrime hG hV O
  obtain ⟨h3, h4⟩ := (hC X A V hV).1 c (cuAtEveryPrime T O) t (tuAtEveryPrime T O) _ h0 (range_conjCuspParam_atEveryPrime (A := A) c t ▸ ⟨_, h1⟩)
    (range_conjCuspParam_atEveryPrime (A := A) _ _ ▸ ⟨_, h2⟩)
  subst h3
  refine ⟨rfl, ⟨_, h4, by group⟩, ?_⟩
  have h5 := conjCuspParam_mul_atEveryPrime (A := A) (cuAtEveryPrime T O) 1 t h4 (Multiplicative.ofAdd (hhAtEveryPrime T V O))
  rw [one_mul, mul_inv_cancel_left, h2, one_mul, inv_one, mul_one, ← h1] at h5
  exact (Multiplicative.ofAdd.injective (conjCuspParam_injective_atEveryPrime _ _ h5)).symm

theorem inertiaExponent_translate_atEveryPrime {O O' : Place (Qb p) T.KK} {d : X.F} (hd : d ∈ V) (h : T.MapsPlaceTo₃ d O O') (h0 : gnAtEveryPrime T V O ≠ 1) :
    gnAtEveryPrime T V O' = d * gnAtEveryPrime T V O * d⁻¹ ∧ gnAtEveryPrime T V O' ≠ 1 ∧ cuAtEveryPrime T O' = cuAtEveryPrime T O ∧
      (∃ s ∈ Cyc (X.x (cuAtEveryPrime T O)), tuAtEveryPrime T O' = d * tuAtEveryPrime T O * s) ∧ hhAtEveryPrime T V O' = hhAtEveryPrime T V O := by
  have h1 := inertiaGenerator_eq_atEveryPrime hG hV (lb_gen_atEveryPrime h hd (inertiaGenerator_spec_atEveryPrime hG hV O))
  have h2 : gnAtEveryPrime T V O' ≠ 1 := by rw [h1]; simpa using h0
  refine ⟨h1, h2, inertiaExponent_eq_atEveryPrime hG hV hC h2 ?_⟩
  rw [h1, ← inertiaExponent_spec_atEveryPrime hG hV O, ← conjCuspParam_mul_atEveryPrime _ _ _ (one_mem _), mul_one]

theorem RC_mv_atEveryPrime {c : Fin X.n} {t : X.F} (O O' : Place (Qb p) T.KK) (h : IsBranchPlaceOverCusp₂AtEveryPrime T V c t O) (h' : placesConjugateUnder₂AtEveryPrime T V O O') :
    IsBranchPlaceOverCusp₂AtEveryPrime T V c t O' := by
  obtain ⟨d, hd, h1⟩ := h'
  obtain ⟨h2, rfl, v, hv, s, hs, h3⟩ := h
  obtain ⟨-, h4, h5, ⟨s', hs', h6⟩, -⟩ := inertiaExponent_translate_atEveryPrime hG hV hC hd h1 h2
  exact ⟨h4, h5, d * v, mul_mem hd hv, s * s', mul_mem hs hs', by rw [h6, h3]; group⟩

theorem branchRepsOverCusp_iff_atEveryPrime {c : Fin X.n} {t : X.F} (B : Finset (Place (Qb p) T.KK)) (h : Place (Qb p) T.KK → ℤ_[p]) :
    T.BranchRepsOverCusp V (t * X.x c * t⁻¹) B h ↔ Reps (placesConjugateUnder₂AtEveryPrime T V) (IsBranchPlaceOverCusp₂AtEveryPrime T V c t) B ∧ ∀ O ∈ B, hhAtEveryPrime T V O = h O := by
  have e1 : ∀ v : X.F, v * (t * X.x c * t⁻¹) * v⁻¹ = v * t * X.x c * (v * t)⁻¹ := fun v => by group
  have k1 : ∀ O, IsBranchPlaceOverCusp₂AtEveryPrime T V c t O → ∃ v ∈ V, ConjugateCuspPowerHom₂AtEveryPrime A c (v * t) (Multiplicative.ofAdd (hhAtEveryPrime T V O)) = gnAtEveryPrime T V O := by
    rintro O ⟨-, rfl, v, hv, s, hs, h3⟩
    refine ⟨v, hv, ?_⟩
    rw [← inertiaExponent_spec_atEveryPrime hG hV O, h3, conjCuspParam_mul_atEveryPrime _ _ _ hs, ← conjCuspParam_mul_atEveryPrime _ _ _ (one_mem _), mul_one]
  have k2 : ∀ O a, ∀ v ∈ V, gnAtEveryPrime T V O ≠ 1 → ConjugateCuspPowerHom₂AtEveryPrime A c (v * t) (Multiplicative.ofAdd a) = gnAtEveryPrime T V O →
      IsBranchPlaceOverCusp₂AtEveryPrime T V c t O ∧ hhAtEveryPrime T V O = a := fun O a v hv h0 h1 => by
    obtain ⟨h2, ⟨s, hs, h3⟩, h4⟩ := inertiaExponent_eq_atEveryPrime hG hV hC h0 h1
    exact ⟨⟨h0, h2, v, hv, s, hs, h3⟩, h4⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    have k3 : ∀ O ∈ B, IsBranchPlaceOverCusp₂AtEveryPrime T V c t O ∧ hhAtEveryPrime T V O = h O := fun O hO => by
      obtain ⟨ν, v, hv, g1, g2, e, g3, g4, g5⟩ := h1 O hO
      obtain rfl := inertiaGenerator_eq_atEveryPrime hG hV g1
      exact k2 O _ v hv g2 (by rw [← g5]; exact continuous_padicHom_ext (continuous_conjCuspParam_atEveryPrime _ _) g3 (by rw [conjCuspParam_one_atEveryPrime, g4, e1]) _)
    refine ⟨⟨fun O hO => (k3 O hO).1, fun O hO O' hO' ⟨d, hd, hm⟩ => h2 O hO O' hO' d hd hm, fun O hO => ?_⟩,
      fun O hO => (k3 O hO).2⟩
    obtain ⟨v, hv, h4⟩ := k1 O hO
    exact h3 O _ v hv (inertiaGenerator_spec_atEveryPrime hG hV O) hO.1 (by rw [e1, ← range_conjCuspParam_atEveryPrime (A := A)]; exact ⟨_, h4⟩)
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨fun O hO => ?_, fun O hO O' hO' d hd hm => h2 O hO O' hO' ⟨d, hd, hm⟩, fun O ν v hv g1 g2 g3 => ?_⟩
    · obtain ⟨v, hv, h5⟩ := k1 O (h1 O hO)
      exact ⟨_, v, hv, inertiaGenerator_spec_atEveryPrime hG hV O, (h1 O hO).1, _, continuous_conjCuspParam_atEveryPrime c (v * t), by rw [conjCuspParam_one_atEveryPrime, e1], h4 O hO ▸ h5⟩
    · obtain rfl := inertiaGenerator_eq_atEveryPrime hG hV g1
      rw [e1, ← range_conjCuspParam_atEveryPrime (A := A)] at g3
      obtain ⟨a, ha⟩ := g3
      exact h3 O (k2 O a.toAdd v hv g2 ha).1

omit hC in
theorem lc_B0_atEveryPrime : ∃ B, Reps (placesConjugateUnder₂AtEveryPrime T V) (fun O => gnAtEveryPrime T V O ≠ 1) B := by
  obtain ⟨S, hS⟩ := T.ram
  haveI : Finite (X.F ⧸ V) := V.quotient_finite_of_isOpen hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  choose mv hmv using fun (d : T.D) O => lb_ex_atEveryPrime (T := T.toPre0AtEveryPrime) d.2 O
  refine lc_ex (placeConjRel_equivalence_atEveryPrime T V) _ (S := Set.image2 (fun (q : T.D ⧸ V.subgroupOf T.D) O => mv q.out⁻¹ O) Set.univ S)
    (Set.finite_univ.image2 _ S.finite_toSet) fun O hO => ?_
  have h := (inertiaGenerator_mem_atEveryPrime hG hV O).2
  obtain ⟨O0, h0, e, he, h1⟩ := hS O ⟨_, h.1⟩ rfl
    (fun h2 => hO (SemidirectProduct.inl_injective ((congrArg Subtype.val h2).trans (map_one _).symm)))
    fun z => by rw [h.2, towerAction_eq_act_of_inl_mem₃_atEveryPrime T.toPre0AtEveryPrime h.1]
  have h2 : (e : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl (e : ArithSemidirectProduct₂AtEveryPrime A).left := by ext <;> simp [he]
  let d : T.D := ⟨(e : ArithSemidirectProduct₂AtEveryPrime A).left, show SemidirectProduct.inl _ ∈ T.E from h2 ▸ e.2⟩
  have h3 : T.MapsPlaceTo₃ d O0 O := ⟨d.2, fun z => by
    rw [h1, towerAction_eq_act_of_inl_mem₃_atEveryPrime T.toPre0AtEveryPrime d.2]
    congr! 3
    exact Subtype.ext h2⟩
  let q : T.D ⧸ V.subgroupOf T.D := QuotientGroup.mk d⁻¹
  have h4 : d * q.out ∈ V.subgroupOf T.D := by
    have := QuotientGroup.eq.1 (q.out_eq.symm : QuotientGroup.mk d⁻¹ = _)
    rwa [inv_inv] at this
  exact ⟨_, ⟨q, trivial, O0, h0, rfl⟩, _, h4, by simpa using lb_mv_mul_atEveryPrime (lb_mv_inv_atEveryPrime (hmv q.out⁻¹ O0)) h3⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.LA
