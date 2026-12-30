import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Halving
import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Patching
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplittingCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.MackeyIdentity
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct BaseChangeAndInduction.TwistActionPoleCount
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def doubledMultiset (a : ℂ) (t : Multiset ℂ) : Multiset ℂ := t + t.map (a * ·)
theorem dM_dM_comm (a b : ℂ) (t : Multiset ℂ) : doubledMultiset a (doubledMultiset b t) = doubledMultiset b (doubledMultiset a t) := by
  simp only [doubledMultiset, Multiset.map_add, Multiset.map_map, Function.comp_def]
  have e : (fun x => a * (b * x)) = fun x => b * (a * x) := by funext x; ring
  rw [e]; abel
theorem dM_dM_dM_dM_swap (a b c d : ℂ) (t : Multiset ℂ) : doubledMultiset a (doubledMultiset b (doubledMultiset c (doubledMultiset d t))) = doubledMultiset c (doubledMultiset d (doubledMultiset a (doubledMultiset b t))) := by
  rw [dM_dM_comm b c, dM_dM_comm a c, dM_dM_comm b d, dM_dM_comm a d]
theorem doubledMultiset_map_mul (a b : ℂ) (t : Multiset ℂ) : (doubledMultiset a t).map (· * b) = doubledMultiset a (t.map (· * b)) := by
  simp only [doubledMultiset, Multiset.map_add, Multiset.map_map, Function.comp_def]
  have e : (fun x => a * x * b) = fun x => a * (x * b) := by funext x; ring
  rw [e]
theorem quad_split {α : Type} (X : Multiset α) (τ₁ τ₂ : α → α) (s : α → Prop) (i₁ : ∀ x, τ₁ (τ₁ x) = x) (i₂ : ∀ x, τ₂ (τ₂ x) = x)
    (c : ∀ x, τ₁ (τ₂ x) = τ₂ (τ₁ x)) (n₁ : ∀ x, s x → ¬ s (τ₁ x)) (n₂ : ∀ x, s x → ¬ s (τ₂ x)) (n₃ : ∀ x, s x → ¬ s (τ₁ (τ₂ x)))
    (cov : ∀ x ∈ X, s x ∨ s (τ₁ x) ∨ s (τ₂ x) ∨ s (τ₁ (τ₂ x))) (h₁ : X.map τ₁ = X) (h₂ : X.map τ₂ = X) :
    X = (X.filter s + (X.filter s).map τ₂) + (X.filter s + (X.filter s).map τ₂).map τ₁ := by
  have a := swap_split X τ₁ (fun x => s x ∨ s (τ₂ x)) i₁ (fun x hx hy => by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact n₁ x hx hy
    · rw [← c] at hy; exact n₃ x hx hy
    · have := n₃ _ hx; rw [i₂] at this; exact this hy
    · rw [← c] at hy; exact n₁ _ hx hy)
    (fun x hx => by
      rcases cov x hx with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · right; right; rw [← c]; exact h) h₁
  have hY : (X.filter fun x => s x ∨ s (τ₂ x)).map τ₂ = X.filter fun x => s x ∨ s (τ₂ x) := by
    conv_rhs => rw [← h₂]
    rw [Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun x _ => ?_
    simp only [Function.comp_def, i₂]
    exact or_comm
  have b := swap_split (X.filter fun x => s x ∨ s (τ₂ x)) τ₂ s i₂ n₂ (fun x hx => (Multiset.mem_filter.1 hx).2) hY
  have f : (X.filter fun x => s x ∨ s (τ₂ x)).filter s = X.filter s := by
    rw [Multiset.filter_filter]
    exact Multiset.filter_congr fun x _ => ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩
  rw [f] at b
  rw [← b]; convert a
variable {k : Fld} [NumberField k]
def tq (χ : Hecke k) (π : CF k) : CF k := cf (π.f.tw χ) π.2
theorem quadraticTwist_quadraticTwist {χ : Hecke k} (q : ∀ a, χ.χ a ^ 2 = 1) (x : CF k) : tq χ (tq χ x) = x := by
  show cf ((x.f.tw χ).tw χ) x.2 = x
  rw [PotentialAutomorphyCyclicTowers.tw_tw, PotentialAutomorphyCyclicTowers.tw_one]; · rfl
  intro y
  show χ.χ y * χ.χ y = 1
  rw [← sq]; exact q y
theorem tq_tq_comm (χ ξ : Hecke k) (x : CF k) : tq χ (tq ξ x) = tq ξ (tq χ x) := by
  show cf ((x.f.tw ξ).tw χ) x.2 = cf ((x.f.tw χ).tw ξ) x.2
  rw [PotentialAutomorphyCyclicTowers.tw_tw, PotentialAutomorphyCyclicTowers.tw_tw, show ξ.mul χ = χ.mul ξ from Hecke.ext' fun y => mul_comm _ _]
theorem sat_dbl (hG : Glob) (χ : Hecke k) (A : Isob k) : ∀ᶠ v in cofinite,
    satI (dbl χ A) v = doubledMultiset (lch χ v (SymplecticTransfer.unif v) : ℂ) (satI A v) := by
  filter_upwards [eventually_satake_twist hG χ A] with v a
  show satI (A + twI χ A) v = _
  rw [satakeOfIsobaric_add, a]
  simp only [doubledMultiset, mul_comm]
def sp2 (p₁ p₂ : AutomorphicTensorProduct.Pl k) (π : CF k) : Prop := (π.f.loc p₁).Sph ∧ (π.f.loc p₂).Sph
theorem quart_step (SM : AutomorphicTensorProduct.StrongMultiplicityOneNonunitary) (hG : Glob) {t : AutomorphicTensorProduct.Pl k → Multiset ℂ} {χ1 χ2 χ3 χ4 : Hecke k} {X X' : Isob k}
    (q1 : ∀ a, χ1.χ a ^ 2 = 1) (q2 : ∀ a, χ2.χ a ^ 2 = 1)
    (d : ∀ᶠ v in cofinite, satI X v = doubleByTwist χ1 v (doubleByTwist χ2 v (t v)))
    (d' : ∀ᶠ v in cofinite, satI X' v = doubleByTwist χ3 v (doubleByTwist χ4 v (t v)))
    {p₁ p₂ : AutomorphicTensorProduct.Pl k} (s₁ : SphI X' p₁) (s₂ : SphI X' p₂) (r₁ : ¬ χ1.Unr p₁) (u₁ : χ2.Unr p₁) (r₂ : ¬ χ2.Unr p₂) :
    ∃ U, U ≤ X' ∧ X = dbl χ1 (dbl χ2 U) := by
  have c1 : ∀ x, (χ1.χ x : ℂ) ^ 2 = 1 := fun x => by simpa using congrArg Units.val (q1 x)
  have c2 : ∀ x, (χ2.χ x : ℂ) ^ 2 = 1 := fun x => by simpa using congrArg Units.val (q2 x)
  have hE : dbl χ3 (dbl χ4 X) = dbl χ1 (dbl χ2 X') := SM k _ _ (by
    filter_upwards [d, d', sat_dbl hG χ3 (dbl χ4 X), sat_dbl hG χ4 X, sat_dbl hG χ1 (dbl χ2 X'), sat_dbl hG χ2 X'] with v a b e f g h
    rw [e, f, g, h, a, b]
    exact dM_dM_dM_dM_swap _ _ _ _ _)
  have h₁ : X.map (tq χ1) = X := SM k _ _ (by
    filter_upwards [d, eventually_satake_twist hG χ1 X] with v a c
    refine c.trans ?_
    rw [a]
    exact dbl_tw _ (loc_sq c1 v _))
  have h₂ : X.map (tq χ2) = X := SM k _ _ (by
    filter_upwards [d, eventually_satake_twist hG χ2 X] with v a c
    refine c.trans ?_
    rw [a]
    refine (doubledMultiset_map_mul _ _ _).trans ?_
    exact congrArg (doubledMultiset _) (dbl_tw _ (loc_sq c2 v _)))
  let s : CF k → Prop := sp2 p₁ p₂
  have n₁ : ∀ x, s x → ¬ s (tq χ1 x) := fun x a b => r₁ (unr_of_sph hG x.f x.2 χ1 a.1 b.1)
  have n₂ : ∀ x, s x → ¬ s (tq χ2 x) := fun x a b => r₂ (unr_of_sph hG x.f x.2 χ2 a.2 b.2)
  have n₃ : ∀ x, s x → ¬ s (tq χ1 (tq χ2 x)) := fun x a b => by
    have w : (χ2.mul χ1).Unr p₁ := unr_of_sph hG x.f x.2 _ a.1 (by rw [← PotentialAutomorphyCyclicTowers.tw_tw]; exact b.1)
    refine r₁ fun u hu => ?_
    have := w u hu
    rwa [LocalCoefficients.Lift.mul_loc, u₁ u hu, one_mul] at this
  have hsX : ∀ x ∈ X', s x := fun x hx => And.intro (s₁ x hx) (s₂ x hx)
  have i₁ := quadraticTwist_quadraticTwist q1
  have i₂ := quadraticTwist_quadraticTwist q2
  have hle : X ≤ dbl χ3 (dbl χ4 X) :=
    (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)
  have cov : ∀ x ∈ X, s x ∨ s (tq χ1 x) ∨ s (tq χ2 x) ∨ s (tq χ1 (tq χ2 x)) := fun x hx => by
    have m : x ∈ dbl χ1 (dbl χ2 X') := hE ▸ Multiset.mem_of_le hle hx
    rcases Multiset.mem_add.1 m with h | h
    · rcases Multiset.mem_add.1 h with h | h
      · exact Or.inl (hsX x h)
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h
        right; right; left
        show s (tq χ2 (tq χ2 y))
        rw [i₂]; exact hsX y hy
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 h
      rcases Multiset.mem_add.1 hz with h | h
      · right; left
        show s (tq χ1 (tq χ1 z))
        rw [i₁]; exact hsX z h
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h
        right; right; right
        show s (tq χ1 (tq χ2 (tq χ1 (tq χ2 y))))
        rw [tq_tq_comm χ1 χ2 y, i₂, i₁]; exact hsX y hy
  refine ⟨X.filter s, ?_, quad_split X (tq χ1) (tq χ2) s i₁ i₂ (tq_tq_comm χ1 χ2) n₁ n₂ n₃ cov h₁ h₂⟩
  have f : (dbl χ1 (dbl χ2 X')).filter s = X' := by
    show ((X' + X'.map (tq χ2)) + (X' + X'.map (tq χ2)).map (tq χ1)).filter s = X'
    have z₁ : (X'.map (tq χ1)).filter s = 0 := Multiset.filter_eq_nil.2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact n₁ y (hsX y hy)
    have z₂ : (X'.map (tq χ2)).filter s = 0 := Multiset.filter_eq_nil.2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact n₂ y (hsX y hy)
    have z₃ : ((X'.map (tq χ2)).map (tq χ1)).filter s = 0 := Multiset.filter_eq_nil.2 fun x hx => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      exact n₃ y (hsX y hy)
    rw [Multiset.map_add, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 hsX, z₁, z₂, z₃]
    simp
  calc X.filter s ≤ (dbl χ3 (dbl χ4 X)).filter s := Multiset.monotone_filter_left s hle
    _ = X' := by rw [hE, f]
theorem quartering_of_strongMultiplicityOne (hG : BaseChangeAndInduction.Glob) (smo : AutomorphicTensorProduct.StrongMultiplicityOneNonunitary) : Quartering := by
  intro k _ t P anti H
  obtain ⟨χ3, χ4, X', -, -, d'⟩ := H ∅
  have ev : ∀ᶠ v in cofinite, SphI X' v := by
    have : ∀ᶠ v in cofinite, ∀ y ∈ X'.toFinset, (y.f.loc v).Sph :=
      (Filter.eventually_all_finset _).2 fun y _ => UnitarityOfLifts.glob_sph hG y
    filter_upwards [this] with v hv y hy using hv y (Multiset.mem_toFinset.2 hy)
  have fin : {v | ¬ SphI X' v}.Finite := Filter.eventually_cofinite.1 ev
  by_contra hne
  have hno : ∀ U : Isob k, ∃ B : Finset (AutomorphicTensorProduct.Pl k), ¬ ∃ χ₁ χ₂, Pair B χ₁ χ₂ ∧ P B (dbl χ₁ (dbl χ₂ U)) :=
    fun U => not_forall.1 (not_exists.1 hne U)
  choose f hf using hno
  obtain ⟨χ1, χ2, X, ⟨sq, tr, p₁, m₁, p₂, m₂, r₁, u₁, u₂, r₂⟩, pX, d⟩ := H (fin.toFinset ∪ X'.powerset.toFinset.biUnion f)
  have sph : ∀ p, p ∉ fin.toFinset ∪ X'.powerset.toFinset.biUnion f → SphI X' p := fun p hp => by
    by_contra h
    exact hp (Finset.mem_union_left _ (fin.mem_toFinset.2 h))
  obtain ⟨U, hU, e⟩ := quart_step smo hG (fun a => (sq a).1) (fun a => (sq a).2) d d' (sph _ m₁) (sph _ m₂) r₁ u₁ r₂
  have hm : f U ⊆ fin.toFinset ∪ X'.powerset.toFinset.biUnion f := fun v hv =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨U, Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 hU), hv⟩)
  rw [e] at pX
  exact hf U ⟨χ1, χ2, ⟨sq, fun v hv => tr v (hm hv), p₁, fun h => m₁ (hm h), p₂, fun h => m₂ (hm h), r₁, u₁, u₂, r₂⟩, anti _ _ _ hm pX⟩
end TotallyRealFunctoriality
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.TwistActionPoleCount
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section art
variable {k : Fld} [NumberField k]
theorem eq_of_hecke_eq_of_finite_level {χ χ' : Gal k →* ℂˣ} (h : ClassFieldsTheory.D.HasFiniteLevel₄ χ) (h' : ClassFieldsTheory.D.HasFiniteLevel₄ χ') (e : ∀ a, hecke k χ a = hecke k χ' a) : χ = χ' := by
  have hθ : ClassFieldsTheory.D.HasFiniteLevel₄ (χ * χ'⁻¹) := h.mul h'.inv
  obtain ⟨L, hL, c⟩ := ClassFieldsTheory.K.Op.cut (χ := χ * χ'⁻¹) hθ
  have hk : ∀ a, hecke k (χ * χ'⁻¹) a = 1 := fun a => by
    rw [ClassFieldsTheory.D.hecke_mul h h'.inv, ClassFieldsTheory.D.hecke_inv h', MonoidHom.mul_apply, MonoidHom.inv_apply, e a, mul_inv_cancel]
  refine MonoidHom.ext fun g => ?_
  obtain ⟨a, g', e1, e2⟩ := ((ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.2 L hL).2 g
  have t1 : (χ * χ'⁻¹) g' = 1 := by
    have := WeilDeligneTheory.F.hecke_spec hθ.cont a g' e1
    rw [hk a] at this
    exact inv_eq_one.1 this.symm
  have t2 : (χ * χ'⁻¹) (g'⁻¹ * g) = 1 := (c _).2 (by simpa using e2)
  have t3 : (χ * χ'⁻¹) g = 1 := by
    have : g = g' * (g'⁻¹ * g) := by group
    rw [this, map_mul, t1, t2, one_mul]
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply] at t3
  exact mul_inv_eq_one.1 t3
end art
theorem sq_gal {F : Fld} [NumberField F] (Q : QuadraticTowerSquare F) (q : ∀ a, Q.χ₂.χ a ^ 2 = 1) : GalOver F Q.k := by
  obtain ⟨χG, N, hN, hk, ha⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.exists_artinCharacter_of_finite_order LocalCoefficients.wlf Q.χ₂ two_pos q
  have fG : ClassFieldsTheory.D.HasFiniteLevel₄ χG := ⟨N, hN, hk⟩
  have a1 := AutomorphicTensorProduct.isArt_res Q.C₁.le fG.cont ha
  obtain ⟨χ', hχ', ha'⟩ := Q.C₂.eta
  have f' : ClassFieldsTheory.D.HasFiniteLevel₄ χ' := ⟨Q.k, inferInstance, fun g hg => (hχ' g).2 hg⟩
  have e := eq_of_hecke_eq_of_finite_level (fG.res (CharactersWithLocalConditions.Gal_anti Q.C₁.le)) f' fun a => (a1 a).symm.trans (ha' a)
  have hE := AutomorphicTensorProduct.galOver_of_cyc Q.C₁
  refine ⟨Q.le, fun g hg h hh => ?_⟩
  have hhE : h ∈ Gal Q.E := CharactersWithLocalConditions.Gal_anti Q.C₂.le hh
  have m := hE.2 g hg h hhE
  refine (hχ' ⟨_, m⟩).1 ?_
  rw [← e]
  have e1 : χ' ⟨h, hhE⟩ = 1 := (hχ' ⟨h, hhE⟩).2 hh
  rw [← e] at e1
  show χG ⟨_, _⟩ = 1
  have : (⟨g * h * g⁻¹, CharactersWithLocalConditions.Gal_anti Q.C₁.le m⟩ : Gal F) = ⟨g, hg⟩ * ⟨h, CharactersWithLocalConditions.Gal_anti Q.C₁.le hhE⟩ * (⟨g, hg⟩ : Gal F)⁻¹ := rfl
  have e2 : χG ⟨h, CharactersWithLocalConditions.Gal_anti Q.C₁.le hhE⟩ = 1 := e1
  rw [this, map_mul, map_mul, e2, mul_one, map_inv, mul_inv_cancel]
section
variable {F K : Fld} [NumberField F] [NumberField K]
def IsAutomorphismOver (h : F ≤ K) (σ : K ≃+* K) : Prop := σ.toRingHom.comp (incl h) = incl h
theorem orb_gal (h : F ≤ K) (hg : GalOver F K) (w w' : AutomorphicTensorProduct.Pl K) (e : und h w = und h w') :
    ∃ σ : K ≃+* K, IsAutomorphismOver h σ ∧ plE σ w = w' := by
  let _ := ClassFieldsTheory.I.alg h
  have gal := (ClassFieldsTheory.I.gal_res hg).1
  have hu : (und h w).asIdeal = w.asIdeal.under (𝓞 F) := (UnitarityOfLifts.placeUnder_eq_iff_asIdeal_eq_comap (h := h)).1 rfl
  have hu' : (und h w).asIdeal = w'.asIdeal.under (𝓞 F) := (UnitarityOfLifts.placeUnder_eq_iff_asIdeal_eq_comap (h := h)).1 e.symm
  have : w.asIdeal.LiesOver (und h w).asIdeal := ⟨hu⟩
  have : w'.asIdeal.LiesOver (und h w).asIdeal := ⟨hu'⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (und h w).asIdeal w'.asIdeal w.asIdeal (K ≃ₐ[F] K)
  refine ⟨τ.toRingEquiv, RingHom.ext fun a => τ.commutes a, ?_⟩
  rw [← below_eq_placeEquiv₂]
  refine (BaseChangeAndInduction.below_eq).2 (Ideal.ext fun x => ?_)
  rw [Ideal.mem_comap, ← hτ, ← Ideal.smul_mem_pointwise_smul_iff (a := τ)]
  have e : τ • x = RingOfIntegers.mapRingHom τ.toRingEquiv.toRingHom x := rfl
  rw [e]
theorem und_plE_eq_und_of_fixF {h : F ≤ K} {σ : K ≃+* K} (hσ : IsAutomorphismOver h σ) (v : AutomorphicTensorProduct.Pl K) : und h (plE σ v) = und h v := by
  rw [← below_eq_placeEquiv₂]
  show below (incl h) (below σ.toRingHom v) = _
  rw [← BaseChangeAndInduction.below_comp, hσ]
theorem residueDegree_conjPlace {h : F ≤ K} {σ : K ≃+* K} (hσ : IsAutomorphismOver h σ) (v : AutomorphicTensorProduct.Pl K) : fd h (plE σ v) = fd h v := by
  unfold fd; rw [und_plE_eq_und_of_fixF hσ, absNorm_placeEquiv₃]
theorem conj_eq_self_of_satake_from_base (I : In) (SM : AutomorphicTensorProduct.StrongMultiplicityOneNonunitary) {h : F ≤ K} {σ : K ≃+* K} (hσ : IsAutomorphismOver h σ) {A : Isob K} (t : AutomorphicTensorProduct.Pl F → Multiset ℂ)
    (sat1 : ∀ᶠ w in cofinite, satI A w = (t (und h w)).map (· ^ fd h w)) : cjI σ A = A := by
  have ce : cjI σ A = AutomorphicTensorProduct.Pn.mk ((AutomorphicTensorProduct.Pn.pr A).map (AutomorphicTensorProduct.Pn.cjP σ)) := by
    conv_lhs => rw [← AutomorphicTensorProduct.Pn.mk_pr_eq_self A]
    simp only [BaseChangeAndInduction.cjI, AutomorphicTensorProduct.Pn.mk, Multiset.map_map, Function.comp_def, AutomorphicTensorProduct.Pn.cjP]
    refine Multiset.map_congr rfl fun p _ => ?_
    exact congrArg (fun x => cf x p.1.2) (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.cusp_conj_twAbs _ _ _)
  rw [ce]
  set L := AutomorphicTensorProduct.Pn.pr A with hL
  have key : ∀ᶠ v in cofinite, satI (AutomorphicTensorProduct.Pn.mk (L.map (AutomorphicTensorProduct.Pn.cjP σ))) (plE σ v) = satI A (plE σ v) := by
    have ev : ∀ᶠ v in cofinite, ∀ p ∈ L.toFinset, sat ((twF p.2 (cf (p.1.f.cj σ) p.1.2)).f.loc (plE σ v)) =
        sat ((twF p.2 p.1).f.loc v) := (Filter.eventually_all_finset _).2 fun p m =>
      AutomorphicTensorProduct.Pn.satake_conj_twist_eventually_eq I σ p.1 (AutomorphicTensorProduct.Pn.unitary_of_mem_pr A p (Multiset.mem_toFinset.1 m)) p.2
    have ev3 := (plE σ).injective.tendsto_cofinite.eventually sat1
    filter_upwards [ev, sat1, ev3] with v h1 h2 h3
    rw [h3, und_plE_eq_und_of_fixF hσ, residueDegree_conjPlace hσ, ← h2]
    conv_rhs => rw [← AutomorphicTensorProduct.Pn.mk_pr_eq_self A, ← hL]
    unfold satI AutomorphicTensorProduct.Pn.mk
    rw [Multiset.map_map, Multiset.bind_map, Multiset.bind_map]
    exact Multiset.bind_congr fun p m => h1 p (Multiset.mem_toFinset.2 m)
  exact SM K _ _ (by
    have := (plE σ).symm.injective.tendsto_cofinite.eventually key
    simpa using this)
theorem cuspidalSupport_conj (hG : Glob) (σ : K ≃+* K) (A : Isob K) (x : AutomorphicTensorProduct.Pl K) :
    isobaricSupport (cjI σ A) (plE σ x) = (isobaricSupport A x).map (pull (show (ptV K (plE σ x)).K ≃+* (ptV K x).K from completionTransportEquiv σ x).toRingHom) := by
  simp only [isobaricSupport, BaseChangeAndInduction.cjI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π _ => ?_
  have gl := hG K _ π.f x π.2
  have e1 : localComponentClass (π.f.cj σ) (plE σ x) = pull (show (ptV K (plE σ x)).K ≃+* (ptV K x).K from completionTransportEquiv σ x).toRingHom (localComponentClass π.f x) :=
    (gl.2.2.2.2.2.2.2.2.1 σ).2 _ _ ⟨continuous_completionTransportEquiv x, fun a => completionTransportEquiv_toV x a⟩
  let c : (ptV K (plE σ x)).K ≃+* (ptV K x).K := completionTransportEquiv σ x
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c := ⟨norm_completionTransportEquiv x, (Over.residue_card_eq_of_over (over_placeTransport σ x)).symm⟩
  have dm0 : 0 < dm (localComponentClass π.f x) := by rw [gl.2.2.2.1]; exact π.2
  show supp (localComponentClass (π.f.cj σ) (plE σ x)) = _
  rw [e1]; exact supp_pull (x := ptV K x) (y := ptV K (plE σ x)) (c := c) tp dm0
theorem splitIso_localConjEquiv {σ : K ≃+* K} (x : AutomorphicTensorProduct.Pl K) : IsSplitCompletionIso σ.toRingHom (plE σ x) x (show (ptV K (plE σ x)).K ≃+* (ptV K x).K from completionTransportEquiv σ x) :=
  ⟨continuous_completionTransportEquiv x, fun a => completionTransportEquiv_toV x a⟩
theorem exists_splitIso_of_same_place_below {h : F ≤ K} (hg : GalOver F K) {v : AutomorphicTensorProduct.Pl F} {x x' : AutomorphicTensorProduct.Pl K} {e} (he : IsSplitCompletionIso (incl h) v x e)
    (hx : und h x' = v) : ∃ e', IsSplitCompletionIso (incl h) v x' e' := by
  obtain ⟨σ, hσ, rfl⟩ := orb_gal h hg x' x (hx.trans (placeUnder_eq_of_splE he).symm)
  have := isSplitCompletionIso_comp he (splitIso_localConjEquiv (σ := σ) x')
  rw [hσ] at this
  exact ⟨_, this⟩
theorem summand (hG : Glob) {h : F ≤ K} (hg : GalOver F K) {A : Isob K} (st : ∀ σ, IsAutomorphismOver h σ → cjI σ A = A)
    {v : AutomorphicTensorProduct.Pl F} {x x' : AutomorphicTensorProduct.Pl K} {e e'} (he : IsSplitCompletionIso (incl h) v x e) (he' : IsSplitCompletionIso (incl h) v x' e') :
    (isobaricSupport A x').map (pull e'.toRingHom) = (isobaricSupport A x).map (pull e.toRingHom) := by
  obtain ⟨σ, hσ, rfl⟩ := orb_gal h hg x x' ((placeUnder_eq_of_splE he).trans (placeUnder_eq_of_splE he').symm)
  have s := cuspidalSupport_conj hG σ A x
  rw [st σ hσ] at s
  rw [s, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp]
  rw [pull_pull]
  congr 1
  have c := isSplitCompletionIso_comp he' (splitIso_localConjEquiv (σ := σ) x)
  rw [hσ] at c
  exact congrArg RingEquiv.toRingHom (isSplitCompletionIso_unique c he)
end
end TotallyRealFunctoriality
end
end
