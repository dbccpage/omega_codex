import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.TowerForms.Part01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.BranchPlacesFinite
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.KummerLogarithmicDerivatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaussPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.KummerElementOrders.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.LinearForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.Main

section

namespace AbsoluteGrothendieck.CrossedProductTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.DeltaOfPadicIntHomAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    ∃ (m : ℕ) (g : Fin m → T.M V), LinearIndependent (Qb p) g ∧
      (∀ (i : Fin m) (b : Place (Qb p) (T.M V)), -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b (g i)) ∧
      (∀ z : T.M V, (∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z)) → z ∈ Submodule.span (Qb p) (Set.range g)) ∧
      (∀ (i : Fin m) (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b (g i)) ∧
      ∀ l : X.F → ℤ_[p], IsHom p V l → ∃ a : Fin m → ℂ_[p],
        LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) ![1] (fun v => ![l v]) a (fun i => (g i : T.KK)) ∧
        ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
          O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
          ∑ i, a i * algebraMap (Qb p) ℂ_[p] (placeResidue b (g i)) = GaussFieldAbelConverse.zc p (l ν)

def _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.ConjugationStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A), ∃ (T' : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (φ : T.KK ≃+* T'.KK),
    (∀ s : Qb p, φ (algebraMap (Qb p) T.KK s) = algebraMap (Qb p) T'.KK (((f.right : A.G1) : padicAbsGaloisGroup p) s)) ∧
    φ T.x = T'.x ∧ (∀ e : ArithSemidirectProduct₂AtEveryPrime A, f * e * f⁻¹ ∈ T'.E ↔ e ∈ T.E) ∧
    (∀ (e : T.E) (e' : T'.E), (e' : ArithSemidirectProduct₂AtEveryPrime A) = f * e * f⁻¹ → ∀ z, T'.act e' (φ z) = φ (T.act e z)) ∧
    (∀ (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v v', SemidirectProduct.inl v' = f * SemidirectProduct.inl v * f⁻¹ →
        (v' ∈ V' ↔ v ∈ V) ∧ w' v' = chi p f.right * ((f.right : A.G1) : padicAbsGaloisGroup p) • w v) →
      IsOpen (V' : Set X.F) ∧ (w' ∈ WeightOneHomomorphismsAtEveryPrime A V' ↔ w ∈ WeightOneHomomorphismsAtEveryPrime A V) ∧ ∀ g, T'.IsFormOfHomomorphism V' w' (φ g) ↔ T.IsFormOfHomomorphism V w g) ∧
    (T.Tower → T'.Tower) ∧ (T.Br → T'.Br)

end

end AbsoluteGrothendieck.CrossedProductTowers

end

section

namespace AbsoluteGrothendieck.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_place_over_tower_level_atEveryPrime (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (V : Subgroup X.F) (b : Place (Qb p) (T.M V)) :
    ∃ O : Place (Qb p) T.KK, O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₁₆ (algebraMap (T.M V) T.KK) b.1
  refine ⟨⟨O, fun c => ?_, fun h => ?_⟩, hO⟩
  · have h1 : algebraMap (Qb p) (T.M V) c ∈ b.1 := b.2.1 c
    rw [← hO, ValuationSubring.mem_comap] at h1
    exact h1
  · apply b.2.2
    rw [← hO, h]
    ext z
    simp

end

end AbsoluteGrothendieck.CrossedProductTowers.DE

end

section

namespace AbsoluteGrothendieck.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.finite_branchPlaces_atEveryPrime (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    (deBAtEveryPrime T.toPre0AtEveryPrime V).Finite := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  obtain ⟨R, hR1, hR2⟩ := exists_finset_coset_representatives_open_atEveryPrime T.toPre0AtEveryPrime V hV
  let P : X.F × Place (Qb p) T.KK → Set (Place (Qb p) (T.M V)) := fun q =>
    {b | ∀ z : T.M V, z ∈ b.1 ↔ T.a q.1⁻¹ (z : T.KK) ∈ q.2.1}
  have hsub : ∀ q, (P q).Subsingleton := by
    intro q b hb b' hb'
    apply Subtype.ext
    ext z
    rw [hb z, hb' z]
  refine ((R ×ˢ S : Finset _).finite_toSet.biUnion fun q _ => (hsub q).finite).subset ?_
  rintro b ⟨O, ν, hO, hν, hne⟩
  have hν' : ν ∈ Cyc ν := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν)
  obtain ⟨hνV, hM⟩ := (hν.1 ν).1 hν'
  have hD : ν ∈ T.D := hM.1
  obtain ⟨O0, hO0, e, he1, he2⟩ := hS O ⟨_, hD⟩ rfl
    (fun h => hne (SemidirectProduct.inl_injective (congrArg Subtype.val h)))
    (fun z => by rw [← towerAction_eq_act_inl_of_mem₂_atEveryPrime hD]; exact hM.2 z)
  have he : (e : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl (e : ArithSemidirectProduct₂AtEveryPrime A).left := by
    refine SemidirectProduct.ext rfl ?_
    rw [he1]; rfl
  set d := (e : ArithSemidirectProduct₂AtEveryPrime A).left
  have hdD : d ∈ T.D := by
    show SemidirectProduct.inl d ∈ T.E
    rw [← he]; exact e.2
  have hact : ∀ z, T.act e z = T.a d z := by
    intro z; rw [towerAction_eq_act_inl_of_mem₂_atEveryPrime hdD]; congr 2; exact Subtype.ext he
  obtain ⟨r, hr, hrV⟩ := hR2 d hdD
  have hrD := hR1 r hr
  refine Set.mem_biUnion (x := (r, O0)) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨hr, hO0⟩)) ?_
  intro z
  have hvD : d * r⁻¹ ∈ T.D := T.D.mul_mem hdD (T.D.inv_mem hrD)
  have h1 : T.a (d * r⁻¹)⁻¹ (z : T.KK) = z := towerAction_apply_eq_self_of_mem_fixedField_atEveryPrime ⟨T.D.inv_mem hvD, V.inv_mem hrV⟩ _ z.2
  have h2 : (d⁻¹ : X.F) = r⁻¹ * (d * r⁻¹)⁻¹ := by group
  have h3 : T.a d⁻¹ (z : T.KK) = T.a r⁻¹ (z : T.KK) := by
    rw [h2, towerAction_mul_apply₂_atEveryPrime (T.D.inv_mem hrD) (T.D.inv_mem hvD), h1]
  have h4 := he2 (T.a d⁻¹ (z : T.KK))
  rw [hact, towerAction_apply_inv_apply_atEveryPrime hdD] at h4
  rw [← h3, h4, ← hO]
  rfl

end

end AbsoluteGrothendieck.CrossedProductTowers.DE

end

section

namespace AbsoluteGrothendieck.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.negBranchDivisorAtEveryPrime (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V) :=
  ∑ b ∈ (AbsoluteGrothendieck.SmoothCurveNoNode.R.finite_branchPlaces_atEveryPrime T V hV).toFinset, Finsupp.single b (-1)

open Classical in
theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.negBranchDivisor_apply_atEveryPrime (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (b : Place (Qb p) (T.M V)) :
    AbsoluteGrothendieck.SmoothCurveNoNode.R.negBranchDivisorAtEveryPrime T V hV b = if b ∈ deBAtEveryPrime T.toPre0AtEveryPrime V then -1 else 0 := by
  unfold AbsoluteGrothendieck.SmoothCurveNoNode.R.negBranchDivisorAtEveryPrime
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (AbsoluteGrothendieck.SmoothCurveNoNode.R.finite_branchPlaces_atEveryPrime T V hV).toFinset b (fun _ => (-1 : ℤ))]
  simp

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.order_bound_iff_mem_negBranchDivisor_space_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) (z : T.M V) :
    (∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z)) ↔ z ∈ FunctionFieldAdelesRiemannRoch.WW (AbsoluteGrothendieck.SmoothCurveNoNode.R.negBranchDivisorAtEveryPrime T V hV) := by
  classical
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    refine Or.inr fun b => ?_
    obtain ⟨O, hO⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_place_over_tower_level_atEveryPrime T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
    rw [AbsoluteGrothendieck.SmoothCurveNoNode.R.negBranchDivisor_apply_atEveryPrime]
    by_cases hb : b ∈ deBAtEveryPrime T.toPre0AtEveryPrime V
    · rw [if_pos hb]; exact (h b O ν hO hν).1
    · rw [if_neg hb]
      refine (h b O ν hO hν).2 ?_
      by_contra hne
      exact hb ⟨O, ν, hO, hν, hne⟩
  · intro h b O ν hO hν
    rcases h with h | h
    · subst h; simp [FunctionFieldAdelesRiemannRoch.ordw_zero_eq_zero]
    have h1 := h b
    rw [AbsoluteGrothendieck.SmoothCurveNoNode.R.negBranchDivisor_apply_atEveryPrime] at h1
    by_cases hb : b ∈ deBAtEveryPrime T.toPre0AtEveryPrime V
    · rw [if_pos hb] at h1
      exact ⟨h1, fun h1' => absurd h1' (gen_ne_one_of_mem_branch_places_atEveryPrime hGal hV hb hO hν)⟩
    · rw [if_neg hb] at h1
      exact ⟨by omega, fun _ => h1⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_basis_with_simple_poles_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) :
    ∃ (m : ℕ) (g : Fin m → T.M V), LinearIndependent (Qb p) g ∧ ∀ z : T.M V,
      z ∈ Submodule.span (Qb p) (Set.range g) ↔ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z) := by
  set D := AbsoluteGrothendieck.SmoothCurveNoNode.R.negBranchDivisorAtEveryPrime T V hV
  set W := Submodule.span (Qb p) (FunctionFieldAdelesRiemannRoch.WW D)
  have hfin : FiniteDimensional (Qb p) W := ((FunctionFieldAdelesRiemannRoch.riemannRochTheorem_holds (Qb p) (T.M V)) D).2.1
  have hset : (W : Set (T.M V)) = FunctionFieldAdelesRiemannRoch.WW D := ((FunctionFieldAdelesRiemannRoch.w63_Ord (Qb p) (T.M V)).2.2 D).2
  let b := Module.finBasis (Qb p) W
  refine ⟨Module.finrank (Qb p) W, fun i => (b i : T.M V), ?_, fun z => ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · have hspan : Submodule.span (Qb p) (Set.range fun i => (b i : T.M V)) = W := by
      have : (Set.range fun i => (b i : T.M V)) = W.subtype '' Set.range b := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [hspan, AbsoluteGrothendieck.SmoothCurveNoNode.R.order_bound_iff_mem_negBranchDivisor_space_atEveryPrime hGal T V hV z, ← hset]
    rfl

end

end AbsoluteGrothendieck.CrossedProductTowers.DE

end

section

namespace AbsoluteGrothendieck.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

set_option maxHeartbeats 800000 in
theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_logFormPullbackAt_of_isHom_atEveryPrime (hHy : EtaExistsUnique p) (hEta : AbsoluteGrothendieck.GaussFieldAbelConverse.EtaFormProperties) (hFld : EtaBoundByIndex p) (apply_eq_root_pow_mul : kummerFunctionsExistAtEveryPrime p)
    (hOrd : kummerFunctionOrderAtEveryPrime p) (hGal : GaloisTheoryStatementAtEveryPrime p)
    (hPnt : Pnt_Cut_atEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) (m : ℕ) (g : Fin m → T.M V) (hgi : LinearIndependent (Qb p) g)
    (hgs : ∀ z : T.M V,
      z ∈ Submodule.span (Qb p) (Set.range g) ↔ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z))
    (l : X.F → ℤ_[p]) (hl : IsHom p V l) : ∃ a : Fin m → ℂ_[p],
        LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) ![1] (fun v => ![l v]) a (fun i => (g i : T.KK)) ∧
        ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
          O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
          ∑ i, a i * algebraMap (Qb p) ℂ_[p] (placeResidue b (g i)) = GaussFieldAbelConverse.zc p (l ν) := by
  classical
  choose f s hf using apply_eq_root_pow_mul X A T.toPre0AtEveryPrime V hV l hl
  have ho := fun j => hOrd X A T.toPre0AtEveryPrime V hV l hl j (f j) (s j) (hf j).1 (hf j).2.1 (hf j).2.2
  have hl1 : l 1 = 0 := by
    have := hl.2 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    exact left_eq_add.1 this
  let S := (AbsoluteGrothendieck.SmoothCurveNoNode.R.finite_branchPlaces_atEveryPrime T V hV).toFinset
  have hS : ∀ b, b ∈ S ↔ b ∈ deBAtEveryPrime T.toPre0AtEveryPrime V := fun b => Set.Finite.mem_toFinset _
  have hoff : ∀ j, ∀ Q ∉ S, ‖(FunctionFieldAdelesRiemannRoch.ord Q (f j) : Qb p)‖ ≤ ((p : ℝ)⁻¹) ^ j := by
    intro j Q hQ
    obtain ⟨O, hO⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_place_over_tower_level_atEveryPrime T V Q
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
    obtain rfl : ν = 1 := by_contra fun h => hQ ((hS Q).2 ⟨O, ν, hO, hν, h⟩)
    have := norm_cast_sub_le_inv_pow_of_toZModPow_eq (ho j Q O 1 hO hν)
    rwa [hl1, map_zero, sub_zero, norm_algebraMap_padicComplex_eq] at this
  obtain ⟨W1, ξ1, f1, p1, r1, b1⟩ := logDerivModFiniteDimAtPlaces_liesOverInfty (k := Qb p) (F := T.M V) S
  obtain ⟨W2, ξ2, f2, p2, r2, b2⟩ := logDerivModFiniteDimAtPlaces_invertedCoord_zero (k := Qb p) (F := T.M V) S
  have hW : W1 ⊓ W2 ≤ Submodule.span (Qb p) (Set.range g) := by
    intro z hz
    refine (hgs z).2 fun b O ν hO hν => ?_
    have hb : ν = 1 → b ∉ S := fun h hb => gen_ne_one_of_mem_branch_places_atEveryPrime hGal hV ((hS b).1 hb) hO hν h
    by_cases hI : LiesOverInfty b
    · have := p2 z hz.2 b fun h => not_liesOverInfty_of_placeInInvertedCoord 0 b h hI
      exact ⟨this.1, fun h => this.2 (hb h)⟩
    · have := p1 z hz.1 b hI
      exact ⟨this.1, fun h => this.2 (hb h)⟩
  have hsl : ∀ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC),
      (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) →
      isSemilinearOverExtension (Qb p) ℂ_[p] (io.comp (algebraMap (T.M V) T.KK)).toAddMonoidHom := by
    intro n G io hs c z
    show io (algebraMap (T.M V) T.KK (c • z)) = G.io _ * io _
    rw [Algebra.smul_def, map_mul, map_mul, ← hs]
    rfl
  obtain ⟨n0, G0, io0, q0, L0, x0, F0, hL0, D0, hs0, hx0, hxL0, hD0, hEv0⟩ := (hPnt X A T.toPre0AtEveryPrime).1 V hV
  obtain ⟨hi0, h0⟩ := (hPnt X A T.toPre0AtEveryPrime).2 n0 G0 io0 hs0 hx0
  obtain ⟨k0, hk0⟩ := (h0 L0 x0 F0 hL0 D0 hxL0 hD0).1
  have t0 := ((gHom_and_tendsto_logDeriv_kummer_at_point_atEveryPrime hHy hFld hEta hPnt T.toPre0AtEveryPrime V l hl f s hf n0 G0 io0 q0 L0 x0 F0 hL0 D0 hs0 hx0 hxL0 hD0
    hEv0).2 k0).div_const (D0 k0 (io0 T.x))
  simp only [mul_div_cancel_right₀ _ hk0] at t0
  have t1 := t0.sub (exists_norm_logDeriv_sub_le_mul_of_norm_ord_le G0 (io0.comp (algebraMap (T.M V) T.KK)) hs0 hx0 S ξ1 b1 f (fun j => (hf j).1) hoff)
  have t2 := t0.sub (exists_norm_logDeriv_sub_le_mul_of_norm_ord_le G0 (io0.comp (algebraMap (T.M V) T.KK)) hs0 hx0 S ξ2 b2 f (fun j => (hf j).1) hoff)
  obtain ⟨a, ha⟩ := @tendsto_semilinearOverExtension_sum_smul_both (Qb p) ℂ_[p] (T.M V) _ _ _ _ _ _ G0.CC _ (gaussFieldNormedSpace G0) _ (hsl n0 G0 io0 hs0)
    (fun n c y hy h => hi0 n c (fun i => (y i : T.KK))
      (hy.map' ((T.M V).val.toLinearMap.restrictScalars (Qb p)) (LinearMap.ker_eq_bot.2 Subtype.val_injective)) h)
    W1 W2 f1 f2 m g hgi hW (fun j => ξ1 (f j)) (fun j => ξ2 (f j)) (fun j => (r1 _ (hf j).1).1)
    (fun j => (r2 _ (hf j).1).1) _ (t1.congr fun j => sub_sub_cancel _ _) (t2.congr fun j => sub_sub_cancel _ _)
  refine ⟨a, fun n G io q L x1 F hL D hs hx hxL hD hEv => ?_, fun b O ν hO hν => ?_⟩
  · obtain ⟨h1, h2⟩ := gHom_and_tendsto_logDeriv_kummer_at_point_atEveryPrime hHy hFld hEta hPnt T.toPre0AtEveryPrime V l hl f s hf n G io q L x1 F hL D hs hx hxL hD hEv
    refine ⟨h1, fun k => ?_⟩
    have u1 := (exists_norm_logDeriv_sub_le_mul_of_norm_ord_le G (io.comp (algebraMap (T.M V) T.KK)) hs hx S ξ1 b1 f (fun j => (hf j).1) hoff).add
      (@ha G.CC _ (gaussFieldNormedSpace G) _ (hsl n G io hs)).1
    have u2 := tendsto_nhds_unique (h2 k) ((u1.congr fun j => sub_add_cancel _ _).mul_const (D k (io T.x)))
    rw [zero_add] at u2
    unfold GaussField₂.frm
    rw [Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul]
    exact u2
  · by_cases hb : b ∈ S
    · have v : Tendsto (fun j => algebraMap (Qb p) ℂ_[p] (FunctionFieldAdelesRiemannRoch.ord b (f j) : Qb p)) atTop (𝓝 (GaussFieldAbelConverse.zc p (l ν))) :=
        tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun j => norm_cast_sub_le_inv_pow_of_toZModPow_eq (ho j b O ν hO hν)) tendsto_inv_prime_pow_zero₂)
      obtain ⟨w1, w2⟩ := ha ℂ_[p] (padicComplexResidue b) (isSemilinearOverExtension_padicComplexResidue b)
      by_cases hI : LiesOverInfty b
      · exact tendsto_nhds_unique w2 (v.congr fun j =>
          congrArg (algebraMap (Qb p) ℂ_[p]) ((r2 _ (hf j).1).2 b hb fun h => not_liesOverInfty_of_placeInInvertedCoord 0 b h hI).symm)
      · exact tendsto_nhds_unique w1 (v.congr fun j => congrArg (algebraMap (Qb p) ℂ_[p]) ((r1 _ (hf j).1).2 b hb hI).symm)
    · obtain rfl : ν = 1 := by_contra fun h => hb ((hS b).2 ⟨O, ν, hO, hν, h⟩)
      rw [hl1, map_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dlog_resF_eq_zero_of_isRegularAt b ((FunctionFieldAdelesRiemannRoch.regular_iff b _).2
        (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩) b O 1 hO hν).2 rfl)), map_zero, mul_zero]

end

end AbsoluteGrothendieck.CrossedProductTowers.DE

end

section

namespace AbsoluteGrothendieck.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.connecting_differential_of_eta_atEveryPrime (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hGal : GaloisTheoryStatementAtEveryPrime p)
    (hPnt : Pnt_Cut_atEveryPrime p) : AbsoluteGrothendieck.SmoothCurveNoNode.R.DeltaOfPadicIntHomAtEveryPrime p := by
  intro X A T V _ hV
  obtain ⟨m, g, hgi, hgs⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_basis_with_simple_poles_atEveryPrime hGal T V hV
  refine ⟨m, g, hgi, ?_, fun z hz => (hgs z).2 hz, ?_, fun l hl =>
    AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_logFormPullbackAt_of_isHom_atEveryPrime hHy AbsoluteGrothendieck.GaussFieldAbelConverse.etaFormProperties_holds₂ hFld (AbsoluteGrothendieck.CrossedProductTowers.KU.kummerFunctionsExist_holds₇_atEveryPrime p) (AbsoluteGrothendieck.CrossedProductTowers.KU.kummerFunctionOrder_holds₇_atEveryPrime p) hGal hPnt T V hV m g hgi hgs l hl⟩
  · intro i b
    obtain ⟨O, hO⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_place_over_tower_level_atEveryPrime T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O ν hO hν).1
  · intro i b O hO hν
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O 1 hO hν).2 rfl

end

end AbsoluteGrothendieck.CrossedProductTowers.DE

end

section

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}
variable {A : ArithAtEveryPrime X} (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A)

def _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.placeToConjugateAtEveryPrime (O : Place (Qb p) T.KK) : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹) :=
  ⟨O.1, fun _ => O.2.1 _, O.2.2⟩

def _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.placeOfConjugateAtEveryPrime (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹)) : Place (Qb p) T.KK :=
  ⟨O.1, fun c => by
    have h := O.2.1 (omSAtEveryPrime f c)
    rw [show algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹) (omSAtEveryPrime f c) =
      (algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f c)) : T.KK) from rfl, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at h
    exact h, O.2.2⟩

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.mem_conjBarePretower_D_iff_atEveryPrime (d : X.F) : d ∈ (conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f).D ↔ (omKAtEveryPrime A f).symm d ∈ T.D := by
  show SemidirectProduct.inl d ∈ omEAtEveryPrime T.toPre0AtEveryPrime f ↔ SemidirectProduct.inl _ ∈ T.E
  rw [mem_conjSubgroup_iff₃_atEveryPrime, inv_conj_inl_eq_inl_kernelConj_symm_atEveryPrime]

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.conjBarePretower_a_apply_atEveryPrime (d : X.F) (z : T.KK) : (conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f).a d z = T.a ((omKAtEveryPrime A f).symm d) z := by
  by_cases h : SemidirectProduct.inl d ∈ omEAtEveryPrime T.toPre0AtEveryPrime f
  · have h' : SemidirectProduct.inl ((omKAtEveryPrime A f).symm d) ∈ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConj_symm_atEveryPrime, ← mem_conjSubgroup_iff₃_atEveryPrime]; exact h
    have e1 : ((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm ⟨_, h⟩ : T.E) = ⟨_, h'⟩ := by
      apply Subtype.ext
      rw [conjSubgroupEquiv_symm_atEveryPrime]
      exact inv_conj_inl_eq_inl_kernelConj_symm_atEveryPrime A f d
    exact (geometricAction_of_mem_atEveryPrime (T := conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f) h z).trans
      ((congrArg (fun e : T.E => T.act e z) e1).trans (geometricAction_of_mem_atEveryPrime h' z).symm)
  · have h' : SemidirectProduct.inl ((omKAtEveryPrime A f).symm d) ∉ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConj_symm_atEveryPrime, ← mem_conjSubgroup_iff₃_atEveryPrime]; exact h
    exact (geometricAction_of_notMem_atEveryPrime (T := conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f) h z).trans (geometricAction_of_notMem_atEveryPrime h' z).symm

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.conjSubgroupAction_ramification_atEveryPrime : ∃ S : Finset (Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹)),
    ∀ (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹)) (e : omEAtEveryPrime T.toPre0AtEveryPrime f), (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ conjSubgroupActionAtEveryPrime T.toPre0AtEveryPrime f e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : omEAtEveryPrime T.toPre0AtEveryPrime f,
      (d : ArithSemidirectProduct₂AtEveryPrime A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ conjSubgroupActionAtEveryPrime T.toPre0AtEveryPrime f d z ∈ O.1 := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S.image (AbsoluteGrothendieck.SmoothCurveNoNode.R.placeToConjugateAtEveryPrime T f), fun O e he1 he2 he3 => ?_⟩
  have k1 : (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : ArithSemidirectProduct₂AtEveryPrime A).right = 1 := by rw [conjSubgroupEquiv_symm_atEveryPrime]; simp [he1]
  have k2 : (conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e ≠ 1 := fun h => he2 (by
    have := congrArg (conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f) h
    rwa [MulEquiv.apply_symm_apply, map_one] at this)
  obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS (AbsoluteGrothendieck.SmoothCurveNoNode.R.placeOfConjugateAtEveryPrime T f O) _ k1 k2 he3
  refine ⟨AbsoluteGrothendieck.SmoothCurveNoNode.R.placeToConjugateAtEveryPrime T f O0, Finset.mem_image_of_mem _ hO0, conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f d, ?_, fun z => ?_⟩
  · rw [conjSubgroupEquiv_apply_atEveryPrime]; simp [hd1]
  · have e2 := conjSubgroupAction_iso_atEveryPrime T.toPre0AtEveryPrime f d z
    refine (hd2 z).trans ?_
    exact iff_of_eq (congrArg (fun y => y ∈ O.1) e2.symm)

end

end AbsoluteGrothendieck.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A)

def _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A where
  toPre0AtEveryPrime := conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f
  ram := AbsoluteGrothendieck.SmoothCurveNoNode.R.conjSubgroupAction_ramification_atEveryPrime T f

end

end AbsoluteGrothendieck.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A)

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_x_atEveryPrime : ((AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).x : T.KK) = T.x := by
  show algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism _ RatFunc.X) = _
  rw [ratFuncCoeffAutomorphism_X]
  rfl

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_a_apply_atEveryPrime (d : X.F) (z : T.KK) : (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).a d z = T.a ((omKAtEveryPrime A f).symm d) z := AbsoluteGrothendieck.SmoothCurveNoNode.R.conjBarePretower_a_apply_atEveryPrime T f d z

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_om_of_om_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w') (g : T.KK) (hg : T.IsFormOfHomomorphism V w g) : (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).IsFormOfHomomorphism V' w' g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  have hV' : ∀ v', v' ∈ V' ↔ (omKAtEveryPrime A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  refine ⟨h, fun i => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • c i, fun v' => P ((omKAtEveryPrime A f).symm v'),
    fun i => isHom_comp_kernelConj_symm_atEveryPrime f V V' (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hV' v').1 hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · exact logFormPullbackAt_single_transport (KK' := (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).KK) (iF' := (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).iF) (iK' := (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).iK) hE hN (omSAtEveryPrime f) (RingEquiv.refl T.KK)
      (fun s => by
        show _ = algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s))
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl)
      T.x (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).x (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_x_atEveryPrime T f).symm T.a (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).a (T.D ⊓ V) ((AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).D ⊓ V') (omKAtEveryPrime A f).symm
      (fun d hd => ⟨(AbsoluteGrothendieck.SmoothCurveNoNode.R.mem_conjBarePretower_D_iff_atEveryPrime T f d).1 hd.1, (hV' d).1 hd.2⟩) (fun d z => AbsoluteGrothendieck.SmoothCurveNoNode.R.conjBarePretower_a_apply_atEveryPrime T f d z) c _ (fun i => rfl) P _
      (fun d => rfl) g g rfl hD

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.om_of_conjPretower_om_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w') (g : T.KK) (hg : (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).IsFormOfHomomorphism V' w' g) : T.IsFormOfHomomorphism V w g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  refine ⟨h, fun i => chi p (omSAtEveryPrime f)⁻¹ * (omSAtEveryPrime f)⁻¹ • c i, fun v => P (omKAtEveryPrime A f v),
    fun i => om_isHomComp_atEveryPrime f V V' (fun v hv => (hr v).1.2 hv) _ (hP i), fun v hv => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hr v).1.2 hv), (hr v).2, chi_inv_mul_inv_smul_chi_mul_smul]
  · exact logFormPullbackAt_single_transport (KK := (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).KK) (KK' := T.KK) (iF := (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).iF) (iK := (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).iK) hE hN (omSAtEveryPrime f)⁻¹ (RingEquiv.refl T.KK)
      (fun s => rfl) (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).x T.x (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_x_atEveryPrime T f) (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).a T.a ((AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).D ⊓ V') (T.D ⊓ V) (omKAtEveryPrime A f)
      (fun d hd => ⟨(AbsoluteGrothendieck.SmoothCurveNoNode.R.mem_conjBarePretower_D_iff_atEveryPrime T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact hd.1), (hr d).1.2 hd.2⟩)
      (fun d z => ((AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_a_apply_atEveryPrime T f (omKAtEveryPrime A f d) z).trans
        (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omKAtEveryPrime A f) d))).symm)
      c _ (fun i => rfl) P _ (fun d => rfl) g g rfl hD

end

end AbsoluteGrothendieck.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_tower_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A)
    (hT : T.Tower) : (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  let V' : Subgroup X.F := V.comap (omKAtEveryPrime A f).symm.toMonoidHom
  have hr : ∀ w : X.F → ℂ_[p], ConjugateCharacterRelAtEveryPrime A f V V' w fun v' => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm v') :=
    fun w v => ⟨by
      show (omKAtEveryPrime A f).symm (omKAtEveryPrime A f v) ∈ V ↔ v ∈ V
      rw [MulEquiv.symm_apply_apply], by
      show chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm (omKAtEveryPrime A f v)) = _
      rw [MulEquiv.symm_apply_apply]⟩
  refine ⟨V', isOpen_of_conjugateCharacterRel₆_atEveryPrime A f V V' 0 _ (hr 0) hV, ?_⟩
  have hsub : ∀ g, g ∈ T.Frm V → g ∈ (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨_, (weightOne_iff_of_conjugateCharacterRel_atEveryPrime A f V V' w _ (hr w) hV).2 hw, AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_om_of_om_atEveryPrime T f hE hN V V' w _ (hr w) g hg⟩
  have h1 : z ∈ Subfield.closure (Set.range (algebraMap (Qb p) T.KK) ∪
      {y | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, y = g / g'}) := by
    rw [← IntermediateField.adjoin_toSubfield]; exact hz
  show z ∈ (IntermediateField.adjoin (Qb p) _).toSubfield
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_mono (K := T.KK) ?_ h1
  rintro y (⟨s, rfl⟩ | ⟨g, hg, g', hg', rfl⟩)
  · left
    refine ⟨omSAtEveryPrime f s, ?_⟩
    show algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s)) = _
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · right
    exact ⟨g, hsub g hg, g', hsub g' hg', rfl⟩

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_br_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A) (hT : T.Br) : (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).Br := by
  obtain ⟨O, d, hd, h1, h2⟩ := hT
  refine ⟨AbsoluteGrothendieck.SmoothCurveNoNode.R.placeToConjugateAtEveryPrime T f O, omKAtEveryPrime A f d, fun h => hd ((omKAtEveryPrime A f).injective (h.trans (map_one _).symm)),
    (AbsoluteGrothendieck.SmoothCurveNoNode.R.mem_conjBarePretower_D_iff_atEveryPrime T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact h1), fun z => (h2 z).trans ?_⟩
  exact iff_of_eq (congrArg (fun y => y ∈ O.1) ((AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_a_apply_atEveryPrime T f (omKAtEveryPrime A f d) z).trans
    (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omKAtEveryPrime A f) d))).symm)

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.conj_main_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) : AbsoluteGrothendieck.SmoothCurveNoNode.R.ConjugationStatementAtEveryPrime p := by
  intro X A T f
  refine ⟨AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f, (RingEquiv.refl T.KK : T.KK ≃+* (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretowerAtEveryPrime T f).KK), fun s => ?_, (AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_x_atEveryPrime T f).symm,
    fun e => ?_, fun e e' he z => ?_, fun V V' w w' hV hrel => ?_, AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_tower_atEveryPrime hE hN T f, AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_br_atEveryPrime T f⟩
  · show _ = algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s))
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl
  · show f * e * f⁻¹ ∈ omEAtEveryPrime T.toPre0AtEveryPrime f ↔ _
    rw [mem_conjSubgroup_iff₃_atEveryPrime, show f⁻¹ * (f * e * f⁻¹) * f = e by group]
  · have h1 := conjSubgroupEquiv_symm_atEveryPrime T.toPre0AtEveryPrime f e'
    have h2 : f⁻¹ * (e' : ArithSemidirectProduct₂AtEveryPrime A) * f = e := by rw [he]; group
    have k : (conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e' = e := Subtype.ext (h1.trans h2)
    exact congrArg (fun x => T.act x z) k
  · have hr : ConjugateCharacterRelAtEveryPrime A f V V' w w' := fun v => hrel v (omKAtEveryPrime A f v) (conj_inl_eq_inl_kernelConj_atEveryPrime A f v).symm
    exact ⟨isOpen_of_conjugateCharacterRel₆_atEveryPrime A f V V' w w' hr hV, weightOne_iff_of_conjugateCharacterRel_atEveryPrime A f V V' w w' hr hV,
      fun g => ⟨AbsoluteGrothendieck.SmoothCurveNoNode.R.om_of_conjPretower_om_atEveryPrime T f hE hN V V' w w' hr g, AbsoluteGrothendieck.SmoothCurveNoNode.R.conjPretower_om_of_om_atEveryPrime T f hE hN V V' w w' hr g⟩⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_form_with_residues_atEveryPrime (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hP : Pnt_Cut_atEveryPrime p) (hDe : AbsoluteGrothendieck.SmoothCurveNoNode.R.DeltaOfPadicIntHomAtEveryPrime p) (T : AbsoluteGrothendieck.SmoothCurveNoNode.FinitelyRamifiedTowerAtEveryPrime A)
    {V : Subgroup X.F} [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hV : IsOpen (V : Set X.F)) {R : ℕ}
    {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]} (hb : IsDualCoordinatesAtEveryPrime V b P0) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) :
    ∃ g0 : T.M V, LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![(g0 : T.KK)] ∧
      ∀ (y : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = y.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ y g0 ∧ algebraMap (Qb p) ℂ_[p] (placeResidue y g0) = w ν := by
  obtain ⟨m, g, hg, ho, -, -, hl⟩ := hDe X A T V hV
  choose a ha hr using fun j => hl _ (hb.2.1 j)
  have H := logFormPullbackAt_sum hH ha fun j => w (b j)
  have hg' : LinearIndependent (Qb p) fun i => (g i : T.KK) := linearIndependent_coe_intermediate (T.M V) g hg
  choose β hβ using logForm_coeff_mem_range_algebraMap_atEveryPrime hH hE hN hP T.toPre0AtEveryPrime hV hb hw hg' H
  rw [← funext hβ] at H
  refine ⟨∑ i, β i • g i, ?_, fun y O ν h1 h2 => ⟨neg_one_le_ordw_sum_smul y β g fun i => ho i y, ?_⟩⟩
  · have e : ((∑ i, β i • g i : T.M V) : T.KK) = ∑ i, β i • (g i : T.KK) := coe_sum_smul_intermediate (T.M V) β g
    rw [e]
    exact logFormPullbackAt_single_sum_smul H
  · have hν : ν ∈ V := ((h2.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))).1
    have h3 : ∀ j, GaussFieldAbelConverse.zc p (P0 ν j) = ∑ i, a j i * algebraMap (Qb p) ℂ_[p] (placeResidue y (g i)) :=
      fun j => (hr j y O ν h1 h2).symm
    rw [resF_sum_smul, hb.2.2 w hw.1 hw.2.1 ν hν, form]
    simp only [map_sum, map_mul, hβ, h3, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end

end AbsoluteGrothendieck.CrossedProductTowers.OM

end

section

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem _root_.AbsoluteGrothendieck.SmoothCurveNoNode.R.connectingDifferentialProperties_of_hyps_atEveryPrime (hX : GenusZeroDataExistAtEveryPrime p) (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hG : GaloisTheoryStatementAtEveryPrime p)
    (hP : Pnt_Cut_atEveryPrime p) (hDe : AbsoluteGrothendieck.SmoothCurveNoNode.R.DeltaOfPadicIntHomAtEveryPrime p) : AbsoluteGrothendieck.SmoothCurveNoNode.ConnectingDifferentialPropertiesAtEveryPrime p := by
  intro X A T V _ hV
  obtain ⟨R, b, P0, hb⟩ := exists_isDualCoordinates₄_atEveryPrime hX X V hV
  have key : ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A V, ∀ g, T.IsFormOfHomomorphism V w g ↔
      LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![g] := fun w hw g => by
    obtain ⟨g0, h0, -⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_form_with_residues_atEveryPrime hH hE hN hP hDe T hV hb hw
    exact ⟨fun ⟨h, c, P, h1, h2, h3⟩ => (logFormPullbackAt_iff_dualCoordinates₂_atEveryPrime hH T.toPre0AtEveryPrime hb h0 h1 h2 _ _).1 h3,
      fun H => ⟨R, _, P0, hb.2.1, hb.2.2 w hw.1 hw.2.1, H⟩⟩
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨g0, h0, hr⟩ := AbsoluteGrothendieck.SmoothCurveNoNode.R.exists_form_with_residues_atEveryPrime hH hE hN hP hDe T hV hb hw
    have huni : ∀ g, T.IsFormOfHomomorphism V w g → g = g0 := fun g hg => logFormPullbackAt_function_unique₄_atEveryPrime hP T.toPre0AtEveryPrime hV ((key w hw g).1 hg) h0
    refine ⟨⟨g0, (key w hw _).2 h0, huni⟩, fun g hg => ⟨fun h c P h1 h2 => ?_, ⟨g0, (huni g hg).symm,
      fun y O ν h1 h2 => ?_⟩, fun V' hV' hle => ⟨weightOneHomomorphisms_restrict_atEveryPrime hV' hle hw, ?_⟩,
      fun w' hw' g' hg' s => ⟨weightOneHomomorphisms_add_smul_atEveryPrime hw hw' s, ?_⟩, fun e V' w' Dx hDx hrel => ?_⟩⟩
    · exact (logFormPullbackAt_iff_dualCoordinates₂_atEveryPrime hH T.toPre0AtEveryPrime hb h0 h1 h2 _ _).2 ((key w hw g).1 hg)
    · obtain ⟨k1, k2⟩ := hr y O ν h1 h2
      exact ⟨Or.inr ⟨k1, fun h => ordw_nonneg_of_resF_eq_zero y g0 k1
        ((algebraMap (Qb p) ℂ_[p]).injective (by rw [k2, h, map_zero]))⟩, k2⟩
    · obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      exact ⟨h, c, P, fun i => ⟨(h1 i).1.mono hle, fun x hx y hy => (h1 i).2 x (hle hx) y (hle hy)⟩,
        fun v hv => h2 v (hle hv), logFormPullbackAt_mono (SetLike.coe_subset_coe.2 (inf_le_inf_left _ hle)) h3⟩
    · exact (key _ (weightOneHomomorphisms_add_smul_atEveryPrime hw hw' s) _).2 (logFormPullbackAt_add_mul s ((key w hw g).1 hg) ((key w' hw' g').1 hg'))
    · have hr : ConjugateCharacterRelAtEveryPrime A e V V' w w' := fun v => hrel v (omKAtEveryPrime A e v) (conj_inl_eq_inl_kernelConj_atEveryPrime A e v).symm
      have hV' : ∀ v' ∈ V', (omKAtEveryPrime A e).symm v' ∈ V := fun v' hv' =>
        (hr _).1.1 (by rwa [MulEquiv.apply_symm_apply])
      obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      have H := om_logFormPullbackAt_cxT_atEveryPrime hP T.toPre0AtEveryPrime _ Dx hDx (derivation_act_coordinate_ne_zero₄_atEveryPrime hP T.toPre0AtEveryPrime Dx hDx e) _ _ _ _ _
        (om_logFormPullbackAt_E_atEveryPrime hE hN T.toPre0AtEveryPrime e hV' h3)
      rw [absGalois_smul_vec_one, show (fun i => T.act e ((![g] : Fin 1 → T.KK) i) * Dx (T.act e T.x)) =
        ![T.act e g * Dx (T.act e T.x)] from funext fun i => by fin_cases i; rfl] at H
      refine ⟨weightOne_of_conjugateCharacterRel_atEveryPrime A e V V' w w' hr hV hw, h, _, _, fun i => isHom_comp_kernelConj_symm_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) V V' hV' _ (h1 i),
        fun v' hv' => ?_, H⟩
      rw [form_chi_mul_smul, ← h2 _ (hV' v' hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · have := (hG X A T.toPre0AtEveryPrime V hV).2.1
    have := isScalarTower_intermediate (k := Qb p) (T.M V)
    obtain ⟨D, hD⟩ := exists_derivation_extension_of_isSeparable (K := T.KK) (dx (Qb p) (T.M V))
    refine ⟨D, ?_, hD⟩
    have h1 := hD (algebraMap (RatFunc (Qb p)) (T.M V) RatFunc.X)
    rw [extendsRatFuncDeriv_dx, ← RatFunc.algebraMap_X, ratDeriv_algebraMap_thm, Polynomial.derivative_X, map_one, map_one,
      map_one, RatFunc.algebraMap_X] at h1
    exact h1

end

end AbsoluteGrothendieck.CrossedProductTowers.OM

end

namespace AbsoluteGrothendieck.SmoothCurveNoNode.R
open AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem gal1AtEveryPrime : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p := CrossedProductTowers.GA.gal_main_atEveryPrime (p := p)

theorem de1AtEveryPrime : DeltaOfPadicIntHomAtEveryPrime p := connecting_differential_of_eta_atEveryPrime (p := p) (etaExistsUnique_holds₂ p) (etaBoundByIndex_holds p) (gal1AtEveryPrime p) (CrossedProductTowers.GA.gauss_points_statement_of_existence_atEveryPrime (p := p) (w71_Ex_atEveryPrime p))

theorem om1AtEveryPrime : ConnectingDifferentialPropertiesAtEveryPrime p := connectingDifferentialProperties_of_hyps_atEveryPrime (p := p) (w71_Ex_atEveryPrime p) (etaExistsUnique_holds₂ p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p) (gal1AtEveryPrime p)
  (CrossedProductTowers.GA.gauss_points_statement_of_existence_atEveryPrime (p := p) (w71_Ex_atEveryPrime p)) (de1AtEveryPrime p)

theorem conjugationStatement_holds_atEveryPrime : ConjugationStatementAtEveryPrime p := conj_main_atEveryPrime (p := p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p)

end AbsoluteGrothendieck.SmoothCurveNoNode.R
