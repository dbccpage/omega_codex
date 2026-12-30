import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CyclicCompositum
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
namespace CyclicCompositum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open BaseChangeAndInduction.TwistActionPoleCount
variable (c : Kf)
theorem onT (I : AutomorphicTensorProduct.In) (WS : WsA) (W : ExactLiftsAreWeakLifts) (S : SyA) (DE : DeepEx) (CU : CliffU) (SC : SplitC) (hAC : CyclicInductionAndBaseChange) (hT : TwF) (hA : SolubleTowers.ArtinReciprocityForCharacters)
    (hO : EqualOrbitSums) {n : ℕ} (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n) (des : c.DeepInductionsCuspidalDistinct) (fin : c.Fin) (flds : c.FlatSystemDescent)
    (aix : AIx c.F c.K) {X₁ : Isob c.K₁} {Θ : PrimeIndexedFunctionSystem} (inv : c.Inv X₁) (fl : c.IsFlatSystemOf X₁ Θ) (T : Finset (Ideal Zb)) (hT₀ : T.Nonempty)
    (mx : ∀ P ∈ T, P.IsMaximal) : ∃ X : Isob c.K, AutomorphicTensorProduct.Unit X ∧ WBC c.D.le X X₁ ∧ ∀ P ∈ T, Θ P = wS X P := by
  have acK := hAC c.K c.K₁ c.p c.t c.τ _ c.D c.pp (admissible_compositum_base c hT)
  have acF := hAC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp (admF c hT)
  obtain ⟨X₀, uX₀, wX₀⟩ := acK.2.2.2.2.1 X₁ inv.1 inv.2
  obtain ⟨m, x, rfl⟩ : ∃ (m : ℕ) (x : Fin m → CF c.K), X₀ = Finset.univ.val.map x := by
    refine ⟨X₀.toList.length, X₀.toList.get, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_get]
    simp
  have ux : ∀ i, (x i).f.Unitary := fun i => uX₀ _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have hS : ∀ i, ∃ S₁ : Isob c.K₁, AutomorphicTensorProduct.Unit S₁ ∧ WBC c.D.le {x i} S₁ := fun i =>
    At.exists_unitary_weakBaseChange I c.D.le acK.2.1 {x i} (At.un1 (ux i))
  choose S₁ uS₁ wS₁ using hS
  let Cn : Finset (Isob c.K) := (fin.2 X₁).toFinset
  let Ss : Finset PrimeIndexedFunctionSystem := insert Θ (Cn.image wS ∪ Finset.univ.image fun i => wS (S₁ i))
  obtain ⟨N, hN, lev⟩ := lvl_all (At.gal_over c.sol) (Ss ×ˢ T) (fun p N => LevAt c.F N p.1 p.2)
    (fun p N N' le l => lev_mono le l) (fun p hp N₀ f l => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      have hP := mx _ h2
      rcases Finset.mem_insert.1 h1 with e | h1
      · rw [e]; exact lev_ex S c.h c.hM fl.1 hP N₀ f l
      rcases Finset.mem_union.1 h1 with h1 | h1
      · obtain ⟨X, -, e⟩ := Finset.mem_image.1 h1
        rw [← e]; exact lev_ex S c.h c.hM (WS c.K X 0).1 hP N₀ f l
      · obtain ⟨i, -, e⟩ := Finset.mem_image.1 h1
        rw [← e]; exact lev_ex S (c.h.trans c.D.le) (k1M c) (WS c.K₁ (S₁ i) 0).1 hP N₀ f l)
  have lv : ∀ θ ∈ Ss, ∀ P ∈ T, LevAt c.F N θ P := fun θ hθ P hP =>
    lev (θ, P) (Finset.mem_product.2 ⟨hθ, hP⟩)
  have hNK : Lvl c.F c.K N := ⟨hN.1, hN.2.1, c.hM.trans hN.2.2⟩
  obtain ⟨ψ, fψ, dψ⟩ := DE c.F c.K c.h N T hNK mx
  obtain ⟨μ, art, fo⟩ := (hA c.K).1 ψ fψ
  have uμ : UH μ := BaseChangeAndInduction.QuadraticCharacterInduction.isUnitaryHeckeCharacter_of_isOfFinOrder fo
  obtain ⟨P₀, hP₀⟩ := hT₀
  have hz : ∀ i, ∃ z : Isob c.F, IsExactInduction c.F (twI μ {x i}) z := fun i => aix _ (CuspFormLocalComponents₂.unitary_isobaricTwist uμ (At.un1 (ux i)))
  choose z xz using hz
  have cz : ∀ i, (z i).card = 1 := fun i =>
    single c I SC W hAC hT q hc des (ux i) (uS₁ i) (wS₁ i) (mx P₀ hP₀) hN fψ
      (lv _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) P₀ hP₀)
      (dψ P₀ hP₀) art uμ (xz i)
  have hz' : ∀ i, ∃ a : CF c.F, z i = {a} := fun i => Multiset.card_eq_one.1 (cz i)
  choose a ea using hz'
  have ua : ∀ i, (a i).f.Unitary := fun i => (xz i).1 (a i) (by rw [ea]; exact Multiset.mem_singleton_self _)
  have wa : ∀ i, wS {a i} = IndS c.F c.K (wS {x i} * cS c.K ψ) := fun i => by
    rw [← ea, (xz i).2, (WS c.K {x i} 0).2.2.2.1 ψ μ fψ art]
  obtain ⟨y, uy, wy⟩ := fl.2.2 ψ fψ
  obtain ⟨-, Y, uY, wyY, wYS⟩ := flds X₁ _ Θ ψ y inv.1 fl fψ ⟨μ, art, rfl⟩ uy wy
  have hY : ∀ i, ∃ Y : Isob c.F₁, AutomorphicTensorProduct.Unit Y ∧ WBC c.C.le {a i} Y := fun i =>
    At.exists_unitary_weakBaseChange I c.C.le acF.2.1 {a i} (At.un1 (ua i))
  choose Yi uYi wYi using hY
  have wZ : WBC c.C.le (Finset.univ.val.map a : Isob c.F) (∑ i, Yi i) := by
    rw [univ_map_eq_sum_singleton a]; exact At.weakBaseChange_finset_sum I c.C.le _ _ _ wYi
  have wA : IsWeakAutomorphicInduction c.h (twI μ (Finset.univ.val.map x)) (Finset.univ.val.map a : Isob c.F) := by
    rw [univ_map_eq_sum_singleton a, univ_map_eq_sum_singleton x, CMBaseChange.twI_sum]
    refine isWeakInduction_sum I c.h _ _ _ fun i => ?_
    rw [← ea]
    exact (W c.F c.K c.h (z i) _).1 (CuspFormLocalComponents₂.unitary_isobaricTwist uμ (At.un1 (ux i))) (xz i)
  have wB : WBC c.D.le (twI μ (Finset.univ.val.map x)) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) X₁) := BaseChangeAndInduction.weakBaseChange_twist I.glob wX₀ μ
  have eY : (∑ i, Yi i) = Y :=
    SC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp _ _ (split_eq I c.C c.D c.pp c.h₁ c.e (hD c) wB wA wZ wYS)
  rw [eY] at wZ
  have uZ : AutomorphicTensorProduct.Unit (Finset.univ.val.map a : Isob c.F) := fun π hπ => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    exact ua i
  have orb := ((I.p1 c.F c.F₁ c.p c.s c.σ c.η c.C c.pp y _ Y Y uy uZ uY uY).1 wyY).2.2.2.1 wZ
  rw [At.twistOrbit_eq_sum_iterate, At.twistOrbit_eq_sum_iterate] at orb
  obtain ⟨e, he⟩ := hO (CF c.F) (Fin m) (HeckePowerTwist c.η 1) c.p y a c.pp.pos (per' c.C c.pp) orb
  let xt : Fin m → CF c.K := fun i => (HeckePowerTwist (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.h c.η) 1)^[e i] (x i)
  have hx : ∀ i, (xt i).f.Unitary ∧ WBC c.D.le {xt i} (S₁ i) := fun i =>
    dn_it' I c.D c.pp (x i) (S₁ i) (ux i) (uS₁ i) (wS₁ i) (e i)
  have uX : AutomorphicTensorProduct.Unit (Finset.univ.val.map xt : Isob c.K) := fun π hπ => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    exact (hx i).1
  have w1 : WBC c.D.le (Finset.univ.val.map xt : Isob c.K) (∑ i, S₁ i) := by
    rw [univ_map_eq_sum_singleton xt]; exact At.weakBaseChange_finset_sum I c.D.le _ _ _ fun i => (hx i).2
  have w2 : WBC c.D.le (Finset.univ.val.map x : Isob c.K) (∑ i, S₁ i) := by
    rw [univ_map_eq_sum_singleton x]; exact At.weakBaseChange_finset_sum I c.D.le _ _ _ wS₁
  have eS : (∑ i, S₁ i) = X₁ := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I c.K₁ _ _ (by
    filter_upwards [w2, wX₀] with v a b
    rw [a, b])
  rw [eS] at w1
  have mX : (Finset.univ.val.map xt : Isob c.K) ∈ Cn := (Set.Finite.mem_toFinset _).2 ⟨uX, w1⟩
  have wyX : wS y = IndS c.F c.K (wS (Finset.univ.val.map xt : Isob c.K) * cS c.K ψ) := by
    have := ind_sum WS S c.h fψ (Finset.univ.val.map fun i => ((HeckePowerTwist c.η 1)^[e i] (a i), xt i)) (fun p hp => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
      exact iter_T c WS S fψ (wa i) (e i))
    simp only [Multiset.map_map, Function.comp_def] at this
    rw [he]
    exact this
  refine ⟨_, uX, w1, fun P hP => ?_⟩
  have := CU c.F c.K c.h N ψ P _ _ Θ _ hNK fψ (mx P hP) (dψ P hP) fl.1 (WS c.K _ 0).1
    (lv Θ (Finset.mem_insert_self _ _) P hP)
    (lv _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ mX))) P hP)
    (congrFun (wy.symm.trans wyX) P) 1 (one_mem _)
  simpa using this
theorem cand (I : AutomorphicTensorProduct.In) (WS : WsA) (W : ExactLiftsAreWeakLifts) (S : SyA) (DE : DeepEx) (CU : CliffU) (SC : SplitC) (hAC : CyclicInductionAndBaseChange) (hT : TwF) (hA : SolubleTowers.ArtinReciprocityForCharacters)
    (hO : EqualOrbitSums) {n : ℕ} (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n) (des : c.DeepInductionsCuspidalDistinct) (fin : c.Fin) (flds : c.FlatSystemDescent)
    (aix : AIx c.F c.K) : c.FlatSystemsAutomorphic := by
  intro X₁ Θ inv fl
  by_contra hno
  let Cn : Finset (Isob c.K) := (fin.2 X₁).toFinset
  have bad : ∀ X, X ∈ Cn → ∃ P, P.IsMaximal ∧ Θ P ≠ wS X P := fun X hX => by
    by_contra h
    push_neg at h
    refine hno ⟨X, ((Set.Finite.mem_toFinset _).1 hX).1, funext fun P => ?_⟩
    by_cases hP : P.IsMaximal
    · exact (h P hP).symm
    · rw [fl.1.2.1 P hP, wS, dif_neg hP]
  choose! f hf using bad
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  obtain ⟨X, uX, wX, e⟩ := onT c I WS W S DE CU SC hAC hT hA hO q hc des fin flds aix inv fl (insert P₀ (Cn.image f))
    ⟨P₀, Finset.mem_insert_self _ _⟩ fun P hP => by
      rcases Finset.mem_insert.1 hP with rfl | hP
      · exact hP₀
      · obtain ⟨X, m, rfl⟩ := Finset.mem_image.1 hP
        exact (hf X m).1
  have m : X ∈ Cn := (Set.Finite.mem_toFinset _).2 ⟨uX, wX⟩
  exact (hf X m).2 (e _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f m)))
end CyclicCompositum
end SolubleTowers.N
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
namespace CyclicCompositum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open BaseChangeAndInduction.TwistActionPoleCount
section gen
variable {k K : Fld} [NumberField k] [NumberField K]
theorem temperedAE_singleton_of_mem {X : Isob k} {x : CF k} (t : CMBaseChange.IsTemperedAlmostEverywhere₃ X) (m : x ∈ X) : CMBaseChange.IsTemperedAlmostEverywhere₃ {x} :=
  t.mono fun v h => ⟨fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact h.1 x m, fun α hα => h.2 α (by
    obtain ⟨π, hπ, ha⟩ := Multiset.mem_bind.1 hα
    rw [Multiset.mem_singleton.1 hπ] at ha
    exact Multiset.mem_bind.2 ⟨x, m, ha⟩)⟩
theorem temperedAE_weakBaseChange (I : AutomorphicTensorProduct.In) (h : k ≤ K) {X : Isob k} {S : Isob K} (w : WBC h X S) (t : CMBaseChange.IsTemperedAlmostEverywhere₃ X) : CMBaseChange.IsTemperedAlmostEverywhere₃ S := by
  have t' : ∀ᶠ u : AutomorphicTensorProduct.Pl K in cofinite, CMBaseChange.Tp X (und h u) := BaseChangeAndInduction.eventually_placeUnder t
  filter_upwards [w, t', UnitarityOfLifts.all_sph I.glob S] with u a b s
  refine ⟨s, fun α hα => ?_⟩
  rw [a] at hα
  obtain ⟨β, m, rfl⟩ := Multiset.mem_map.1 hα
  rw [norm_pow, b.2 β m, one_pow]
theorem eq_of_weilSystem_eq (I : AutomorphicTensorProduct.In) (WS : WsA) {A B : Isob k} (e : wS A = wS B) : A = B := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I k A B ?_
  filter_upwards [UnitarityOfLifts.all_sph I.glob A, UnitarityOfLifts.all_sph I.glob B] with v a b
  obtain ⟨P, hP, rfl⟩ := CMBaseChange.exists_maximal_ideal_place_eq v
  have s := ((WS k A B).2.2.2.2.2.1 P hP).1 (congrFun e P)
  rw [AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support I A _ a, AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support I B _ b, s]
end gen
variable (c : Kf)
theorem ai1 (WS : WsA) (hA : SolubleTowers.ArtinReciprocityForCharacters) (aix : AIx c.F c.K) {a : CF c.K} (u : a.f.Unitary) : c.HasTwistedInduction a := fun ψ f => by
  obtain ⟨μ, art, fo⟩ := (hA c.K).1 ψ f
  obtain ⟨A, xa⟩ := aix _ (CuspFormLocalComponents₂.unitary_isobaricTwist (BaseChangeAndInduction.QuadraticCharacterInduction.isUnitaryHeckeCharacter_of_isOfFinOrder fo) (At.un1 u))
  exact ⟨A, xa.1, by rw [xa.2, (WS c.K {a} 0).2.2.2.1 ψ μ f art]⟩
theorem Inv_of_isExactTensor (I : AutomorphicTensorProduct.In) (WS : WsA) {S S' B : Isob c.K₁} (i : c.Inv S) (i' : c.Inv S') (t : IsExactTensor S S' B) : c.Inv B := by
  refine ⟨t.1, eq_of_weilSystem_eq I WS (funext fun P => funext fun g => ?_)⟩
  have cj := fun A : Isob c.K₁ => (WS c.K₁ A 0).2.2.2.2.2.2 c.t c.τ c.D.res P g
  rw [cj B, t.2]
  show wS S _ _ * wS S' _ _ = (wS S * wS S') P g
  rw [← cj S, ← cj S', i.2, i'.2]
  rfl
theorem exists_isExactTensor_singleton (I : AutomorphicTensorProduct.In) (WS : WsA) (hAC : CyclicInductionAndBaseChange) (hT : TwF) (hA : SolubleTowers.ArtinReciprocityForCharacters) {n : ℕ} (q : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n)
    (flm : c.FlatSystemMul) (res : c.WeakCyclicLiftsExact) (cnd : c.FlatSystemsAutomorphic) (aix : AIx c.F c.K) {x z : CF c.K} (ux : x.f.Unitary) (uz : z.f.Unitary)
    (tx : CMBaseChange.IsTemperedAlmostEverywhere₃ {x}) : ∃ B, IsExactTensor {x} {z} B := by
  have acK := hAC c.K c.K₁ c.p c.t c.τ _ c.D c.pp (admissible_compositum_base c hT)
  obtain ⟨S, uS, wz⟩ := At.exists_unitary_weakBaseChange I c.D.le acK.2.1 {z} (At.un1 uz)
  obtain ⟨S', uS', wx⟩ := At.exists_unitary_weakBaseChange I c.D.le acK.2.1 {x} (At.un1 ux)
  have iS : c.Inv S := ⟨uS, ((I.p1 c.K c.K₁ c.p c.t c.τ _ c.D c.pp {z} {z} S S (At.un1 uz) (At.un1 uz) uS uS).1 wz).1⟩
  have iS' : c.Inv S' := ⟨uS', ((I.p1 c.K c.K₁ c.p c.t c.τ _ c.D c.pp {x} {x} S' S' (At.un1 ux) (At.un1 ux) uS' uS').1 wx).1⟩
  have tS' := temperedAE_weakBaseChange I c.D.le wx tx
  obtain ⟨B, t⟩ := (qq c hT q hc).2 S' S uS' uS tS'
  have t' : IsExactTensor S S' B := ⟨t.1, t.2.trans (mul_comm _ _)⟩
  have fl := flm S S' B _ _ iS iS' tS' (res z S uz (ai1 c WS hA aix uz) uS wz) (res x S' ux (ai1 c WS hA aix ux) uS' wx) t'
  obtain ⟨W, uW, eW⟩ := cnd B _ (Inv_of_isExactTensor c I WS iS iS' t') fl
  exact ⟨W, uW, eW.trans (mul_comm _ _)⟩
theorem exactTensor_of_forall_singleton (WS : WsA) (H : ∀ x z : CF c.K, x.f.Unitary → z.f.Unitary → CMBaseChange.IsTemperedAlmostEverywhere₃ {x} → ∃ B, IsExactTensor {x} {z} B) :
    TPx c.K := by
  have un0 : AutomorphicTensorProduct.Unit (0 : Isob c.K) := fun π h => by simp at h
  have e1 : ∀ (x : CF c.K) (Z : Isob c.K), x.f.Unitary → AutomorphicTensorProduct.Unit Z → CMBaseChange.IsTemperedAlmostEverywhere₃ {x} → ∃ B, IsExactTensor {x} Z B := fun x Z ux => by
    induction Z using Multiset.induction_on with
    | empty => exact fun _ _ => ⟨0, un0, by rw [w0 WS, mul_zero]⟩
    | cons z Z ih =>
      intro uZ t
      obtain ⟨B, b1, b2⟩ := ih (fun π h => uZ π (Multiset.mem_cons_of_mem h)) t
      obtain ⟨B', b1', b2'⟩ := H x z ux (uZ z (Multiset.mem_cons_self _ _)) t
      refine ⟨B' + B, fun π h => (Multiset.mem_add.1 h).elim (b1' π) (b1 π), ?_⟩
      rw [← Multiset.singleton_add, (WS _ B' B).2.1, (WS _ {z} Z).2.1, b2, b2', mul_add]
  intro X Z uX uZ tX
  induction X using Multiset.induction_on with
  | empty => exact ⟨0, un0, by rw [w0 WS, zero_mul]⟩
  | cons x X ih =>
    have tX' : CMBaseChange.IsTemperedAlmostEverywhere₃ X := tX.mono fun v h => ⟨fun π m => h.1 π (Multiset.mem_cons_of_mem m), fun α hα => h.2 α (by
      obtain ⟨π, hπ, ha⟩ := Multiset.mem_bind.1 hα
      exact Multiset.mem_bind.2 ⟨π, Multiset.mem_cons_of_mem hπ, ha⟩)⟩
    obtain ⟨B, b1, b2⟩ := ih (fun π h => uX π (Multiset.mem_cons_of_mem h)) tX'
    obtain ⟨B', b1', b2'⟩ := e1 x Z (uX x (Multiset.mem_cons_self _ _)) uZ (temperedAE_singleton_of_mem tX (Multiset.mem_cons_self _ _))
    refine ⟨B' + B, fun π h => (Multiset.mem_add.1 h).elim (b1' π) (b1 π), ?_⟩
    rw [← Multiset.singleton_add, (WS _ B' B).2.1, (WS _ {x} X).2.1, b2, b2', add_mul]
end CyclicCompositum
end SolubleTowers.N
end
end
section
namespace SolubleTowers.N
theorem gCand (I : AutomorphicTensorProduct.In) (WS : WsA) (W : ExactLiftsAreWeakLifts) (S : SyA) (DE : DeepEx) (CU : CliffU) (SC : SplitC) (hAC : CyclicInductionAndBaseChange) (hT : TwF) (hA : SolubleTowers.ArtinReciprocityForCharacters)
    (hO : EqualOrbitSums) : AllCandidatesFinite :=
  fun _ q c hc des fin flds aix => CyclicCompositum.cand c I WS W S DE CU SC hAC hT hA hO q hc des fin flds aix
theorem gT (I : AutomorphicTensorProduct.In) (WS : WsA) (hAC : CyclicInductionAndBaseChange) (hT : TwF) (hA : SolubleTowers.ArtinReciprocityForCharacters) : ExactTensorOfInduction :=
  fun _ q c hc flm res cnd aix => CyclicCompositum.exactTensor_of_forall_singleton c WS fun _ _ ux uz t => CyclicCompositum.exists_isExactTensor_singleton c I WS hAC hT hA q hc flm res cnd aix ux uz t
end SolubleTowers.N
end
