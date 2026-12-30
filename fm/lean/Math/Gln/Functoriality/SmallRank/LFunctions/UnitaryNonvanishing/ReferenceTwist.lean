import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.DifferentRanks
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.N.B
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] [IsCMField k] {n N : ℕ}
theorem prod_S (T : Types k N) (g : AutomorphicTensorProduct.Pl k → ℂ) : ∏ u ∈ T.S, g u = ∏ w ∈ T.S1, (g w * g (cv w)) := by
  rw [Types.S, Finset.prod_union, Finset.prod_image, Finset.prod_mul_distrib]
  · intro a _ b _ e
    simpa [conjPlace_conjPlace₂] using congrArg cv e
  · rw [Finset.disjoint_left]
    intro w hw m
    obtain ⟨w', h', rfl⟩ := Finset.mem_image.1 m
    exact T.sp w' h' hw
omit [IsCMField k] in
theorem q_ne (w : AutomorphicTensorProduct.Pl k) : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
def sF (X : Isob k) (ff : CF k → AutomorphicTensorProduct.Pl k → ℤ) (u : AutomorphicTensorProduct.Pl k) : ℤ := (X.map fun π => ff π u).sum
def kap (X : Isob k) (ff : CF k → AutomorphicTensorProduct.Pl k → ℤ) (w : AutomorphicTensorProduct.Pl k) : ℤ := sF X ff w - sF X ff (cv w)
def H0 (T : Types k N) (X : Isob k) (cc : CF k → AutomorphicTensorProduct.Pl k → ℂ) (ff : CF k → AutomorphicTensorProduct.Pl k → ℤ) (zr : AutomorphicTensorProduct.Pl k → ℂ) (x : ℂ) : ℂ :=
  ∏ w ∈ T.S1, ((X.map fun π => cc π w * cc π (cv w)).prod * (SymplecticTransfer.qv w : ℂ) ^ (-(((sF X ff w + sF X ff (cv w) : ℤ) : ℂ) * x)) *
    (SymplecticTransfer.qv w : ℂ) ^ ((kap X ff w : ℂ) * zr w))
theorem S_part (T : Types k N) (X : Isob k) (cc : CF k → AutomorphicTensorProduct.Pl k → ℂ) (ff : CF k → AutomorphicTensorProduct.Pl k → ℤ) (zr z : AutomorphicTensorProduct.Pl k → ℂ)
    (e : CF k → AutomorphicTensorProduct.Pl k → ℂ) (x : ℂ)
    (h1 : ∀ π ∈ X, ∀ w ∈ T.S1, e π w = cc π w * (SymplecticTransfer.qv w : ℂ) ^ (-((ff π w : ℂ) * (x + (z w - zr w)))))
    (h2 : ∀ π ∈ X, ∀ w ∈ T.S1, e π (cv w) = cc π (cv w) * (SymplecticTransfer.qv w : ℂ) ^ (-((ff π (cv w) : ℂ) * (x + (zr w - z w))))) :
    (X.map fun π => ∏ u ∈ T.S, e π u).prod =
      H0 T X cc ff zr x * ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((kap X ff w : ℂ) * z w)) := by
  simp only [prod_S T]
  have sw := Multiset.prod_map_prod_map X T.S1.val (f := fun π w => e π w * e π (cv w))
  refine sw.trans ?_
  rw [H0, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hq := q_ne w
  rw [Multiset.map_congr rfl (fun π m => by rw [h1 π m w hw, h2 π m w hw]), mono_prod X hq]
  have e1 : -((((X.map fun π => ff π w).sum : ℤ) : ℂ) * (x + (z w - zr w))) +
      -((((X.map fun π => ff π (cv w)).sum : ℤ) : ℂ) * (x + (zr w - z w))) =
      -(((sF X ff w + sF X ff (cv w) : ℤ) : ℂ) * x) + ((kap X ff w : ℂ) * zr w + -((kap X ff w : ℂ) * z w)) := by
    simp only [kap, sF]; push_cast; ring
  rw [mul_assoc, ← Complex.cpow_add _ _ hq, e1, Complex.cpow_add _ _ hq, Complex.cpow_add _ _ hq]
  ring
structure Ref (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) (X : Isob k) where
  τr : Cusp k (Fin (2 * n + 1))
  zr : AutomorphicTensorProduct.Pl k → ℂ
  hr : TwZ T l τr zr
  a : CF k → ℂ → ℂ
  b : CF k → ℂ → ℂ
  P : CF k → AutomorphicTensorProduct.Pl k → ℂ[X]
  Pd : CF k → AutomorphicTensorProduct.Pl k → ℂ[X]
  ε : CF k → AutomorphicTensorProduct.Pl k → ℂ → ℂ
  cc : CF k → AutomorphicTensorProduct.Pl k → ℂ
  ff : CF k → AutomorphicTensorProduct.Pl k → ℤ
  hJ : ∀ π ∈ X, RankinSelbergTheory.AreFiniteLocalFactors τr π.f (P π) (Pd π) (ε π)
  hG : ∀ π ∈ X, ∀ τ : Cusp k (Fin (2 * n + 1)), τ.Unitary → RankinSelbergTheory.SameInf τr τ → RankinSelbergTheory.Gam τ π.f (a π) (b π)
  hm : ∀ π ∈ X, ∀ u s, ε π u s = cc π u * (SymplecticTransfer.qv u : ℂ) ^ (-((ff π u : ℂ) * s))
theorem nonempty_referenceTwist (I : In) {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {X : Isob k} (uX : AutomorphicTensorProduct.Unit X) {τr zr} (h : TwZ T l τr zr) :
    Nonempty (Ref T l X) := by
  have u : τr.Unitary := h.1
  have N0 : 0 < 2 * n + 1 := Nat.succ_pos _
  have ex : ∀ π : CF k, ∃ (a b : ℂ → ℂ) (P Pd : AutomorphicTensorProduct.Pl k → ℂ[X]) (ε : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (cc : AutomorphicTensorProduct.Pl k → ℂ) (ff : AutomorphicTensorProduct.Pl k → ℤ),
      π ∈ X → RankinSelbergTheory.AreFiniteLocalFactors τr π.f P Pd ε ∧ (∀ τ : Cusp k (Fin (2 * n + 1)), τ.Unitary → RankinSelbergTheory.SameInf τr τ → RankinSelbergTheory.Gam τ π.f a b) ∧
        ∀ u s, ε u s = cc u * (SymplecticTransfer.qv u : ℂ) ^ (-((ff u : ℂ) * s)) := by
    intro π
    by_cases m : π ∈ X
    · obtain ⟨P, Pd, ε, J⟩ := AutomorphicTensorProduct.Ar.exists_jpss_factors I τr π.f N0 π.2
      obtain ⟨a, b, F⟩ := I.fe k _ _ τr π.f N0 π.2 u (uX π m)
      obtain ⟨F₀, -, mo⟩ := eps_fin I N0 π.2 J
      choose cc ff hc0 hs using mo
      exact ⟨a, b, P, Pd, ε, cc, ff, fun _ => ⟨J, fun τ uτ sm => F τ π.f uτ (uX π m) sm (RankinSelbergTheory.WhittakerModels.same_self _), hs⟩⟩
    · exact ⟨0, 0, 0, 0, 0, 0, 0, fun h => absurd h m⟩
  choose a b P Pd ε cc ff hh using ex
  exact ⟨⟨τr, zr, h, a, b, P, Pd, ε, cc, ff, fun π m => (hh π m).1, fun π m => (hh π m).2.1, fun π m => (hh π m).2.2⟩⟩
structure TwistAnalyticData {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {X : Isob k} (R : Ref T l X) (τ : Cusp k (Fin (2 * n + 1))) (z : AutomorphicTensorProduct.Pl k → ℂ) where
  P : CF k → AutomorphicTensorProduct.Pl k → ℂ[X]
  Pd : CF k → AutomorphicTensorProduct.Pl k → ℂ[X]
  ε : CF k → AutomorphicTensorProduct.Pl k → ℂ → ℂ
  f : CF k → ℂ → ℂ
  fd : CF k → ℂ → ℂ
  B : Finset (AutomorphicTensorProduct.Pl k)
  hB : T.S ⊆ B
  hJ : ∀ π ∈ X, RankinSelbergTheory.AreFiniteLocalFactors τ π.f (P π) (Pd π) (ε π)
  df : ∀ π ∈ X, Differentiable ℂ (f π)
  pf : ∀ π ∈ X, RankinSelbergTheory.Poly (f π)
  lf : ∀ π ∈ X, RankinSelbergTheory.HasEulerProductFarRight (P π) 1 (f π)
  dfd : ∀ π ∈ X, Differentiable ℂ (fd π)
  hp : ∀ π ∈ X, ∀ s : ℂ, 1 < s.re → HasProd (fun v => (evq v (P π v) s)⁻¹) (f π s) ∧ fd π s ≠ 0 ∧
    HasProd (fun v => (evq v (Pd π v) s)⁻¹) (fd π s)
  e1 : ∀ π ∈ X, ∀ v ∉ B, ∀ s, ε π v s = 1
  ec : ∀ π ∈ X, ∀ v, Continuous (ε π v) ∧ ∀ s, ε π v s ≠ 0
  p1 : ∀ π ∈ X, ∀ u ∈ T.S, P π u = 1 ∧ Pd π u = 1
  w1 : ∀ π ∈ X, ∀ w ∈ T.S1, ∀ x, ε π w x = R.cc π w * (SymplecticTransfer.qv w : ℂ) ^ (-((R.ff π w : ℂ) * (x + (z w - R.zr w))))
  w2 : ∀ π ∈ X, ∀ w ∈ T.S1, ∀ x, ε π (cv w) x = R.cc π (cv w) * (SymplecticTransfer.qv w : ℂ) ^ (-((R.ff π (cv w) : ℂ) * (x + (R.zr w - z w))))
  fe : ∀ π ∈ X, ∀ s, f π s * R.b π s = R.a π s * (∏ᶠ v, ε π v s) * fd π (1 - s)
theorem continuous_and_ne_zero_of_monomial {v : AutomorphicTensorProduct.Pl k} {e : ℂ → ℂ} (h : LocalHarmonicAnalysis.Ja.Mono v e) : Continuous e ∧ ∀ s, e s ≠ 0 :=
  ⟨(BaseChangeAndInduction.G.mono_diff (x := ptV k v) h).continuous, fun s => by
    obtain ⟨c, f, c0, h⟩ := h
    rw [h]
    exact mul_ne_zero c0 (by rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => q_ne v h.1)⟩
theorem nonempty_twistData (I : In) {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {X : Isob k} (R : Ref T l X) (uX : AutomorphicTensorProduct.Unit X)
    (hr : ∀ π ∈ X, π.rk ≤ n) {τ z} (h : TwZ T l τ z) : Nonempty (TwistAnalyticData R τ z) := by
  have u : τ.Unitary := h.1
  obtain ⟨same, hcv⟩ := I.twC k n T l R.τr R.zr τ z R.hr h
  have N0 : 0 < 2 * n + 1 := Nat.succ_pos _
  have ex : ∀ π : CF k, ∃ (P Pd : AutomorphicTensorProduct.Pl k → ℂ[X]) (ε : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (f fd : ℂ → ℂ) (F : Finset (AutomorphicTensorProduct.Pl k)), π ∈ X →
      RankinSelbergTheory.AreFiniteLocalFactors τ π.f P Pd ε ∧ Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ RankinSelbergTheory.HasEulerProductFarRight P 1 f ∧ Differentiable ℂ fd ∧ RankinSelbergTheory.HasEulerProductFarRight Pd 1 fd ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => (evq v (P v) s)⁻¹) (f s) ∧ fd s ≠ 0 ∧ HasProd (fun v => (evq v (Pd v) s)⁻¹) (fd s)) ∧
      (∀ v ∉ F, ε v = 1) ∧ ∀ v, LocalHarmonicAnalysis.Ja.Mono v (ε v) := by
    intro π
    by_cases m : π ∈ X
    · have hne : 2 * n + 1 ≠ π.rk := by have := hr π m; omega
      obtain ⟨P, Pd, ε, f, fd, J, a1, a2, a3, a4, a5, a6⟩ := pair_all I τ N0 u π (uX π m) hne
      obtain ⟨F, b1, b2⟩ := eps_fin I N0 π.2 J
      exact ⟨P, Pd, ε, f, fd, F, fun _ => ⟨J, a1, a2, a3, a4, a5, a6, b1, b2⟩⟩
    · exact ⟨0, 0, 0, 0, 0, ∅, fun h => absurd h m⟩
  choose P Pd ε f fd F hh using ex
  have sW : ∀ π ∈ X, ∀ w ∈ T.S1, P π w = 1 ∧ Pd π w = 1 ∧ ε π w = fun s => R.ε π w (s + (z w - R.zr w)) := fun π m w hw => by
    refine s_loc I R.τr τ π N0 w _ ?_ (by have := hr π m; omega) ?_ (R.hJ π m w) ((hh π m).1 w)
    · rw [R.hr.2.2.2 w hw]; exact ((T.cu w hw).1).tw (nu_cont _)
    · rw [h.2.2.2 w hw, R.hr.2.2.2 w hw, tw_tw, ← nu_add]; congr 2; ring
  have sC : ∀ π ∈ X, ∀ w ∈ T.S1, P π (cv w) = 1 ∧ Pd π (cv w) = 1 ∧ ε π (cv w) = fun s => R.ε π (cv w) (s + (R.zr w - z w)) :=
    fun π m w hw => s_loc I R.τr τ π N0 (cv w) _ (hcv w hw).2.1 (by have := hr π m; omega) (hcv w hw).2.2
      (R.hJ π m (cv w)) ((hh π m).1 (cv w))
  refine ⟨⟨P, Pd, ε, f, fd, T.S ∪ X.toFinset.biUnion F, Finset.subset_union_left, fun π m => (hh π m).1, fun π m => (hh π m).2.1,
    fun π m => (hh π m).2.2.1, fun π m => (hh π m).2.2.2.1, fun π m => (hh π m).2.2.2.2.1,
    fun π m => (hh π m).2.2.2.2.2.2.1, fun π m v hv s => ?_, fun π m v => continuous_and_ne_zero_of_monomial ((hh π m).2.2.2.2.2.2.2.2 v), ?_, ?_, ?_, ?_⟩⟩
  · have : v ∉ F π := fun c => hv (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨π, Multiset.mem_toFinset.2 m, c⟩))
    rw [(hh π m).2.2.2.2.2.2.2.1 v this]; rfl
  · intro π m u hu
    rcases Finset.mem_union.1 hu with hw | hw
    · exact ⟨(sW π m u hw).1, (sW π m u hw).2.1⟩
    · obtain ⟨w, hw2, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨(sC π m w hw2).1, (sC π m w hw2).2.1⟩
  · intro π m w hw x
    rw [(sW π m w hw).2.2]
    exact R.hm π m w _
  · intro π m w hw x
    rw [congrFun (sC π m w hw).2.2 x, R.hm π m _ _, (hcv w hw).1]
  · intro π m s
    obtain ⟨J, a1, a2, a3, a4, a5, a6, b1, b2⟩ := hh π m
    have hc : Continuous fun s => ∏ᶠ v, ε π v s := by
      have e : (fun s => ∏ᶠ v, ε π v s) = fun s => ∏ v ∈ F π, ε π v s := funext fun s =>
        finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
          by_contra c
          exact hv (show ε π v s = 1 by rw [b1 v c]; rfl)
      rw [e]
      exact continuous_finset_prod _ fun v _ => (continuous_and_ne_zero_of_monomial (b2 v)).1
    exact pair_finitePart_functional_equation (R.hG π m τ u same) J a1 a4 a3 a5 hc s
end UnitaryConverseTheorem.N.B
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.N.B
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {n N : ℕ}
theorem eval_residueCard_multiset_prod {ι : Type*} (v : AutomorphicTensorProduct.Pl k) (X : Multiset ι) (p : ι → ℂ[X]) (s : ℂ) :
    evq v (X.map p).prod s = (X.map fun i => evq v (p i) s).prod := by
  rw [evq, Polynomial.eval_multiset_prod, Multiset.map_map]; rfl
theorem fin_split (e : AutomorphicTensorProduct.Pl k → ℂ) {S B : Finset (AutomorphicTensorProduct.Pl k)} (hS : S ⊆ B) (h : ∀ v ∉ B, e v = 1) :
    ∏ᶠ v, e v = (∏ u ∈ S, e u) * ∏ v ∈ B \ S, e v := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := B) e (fun v hv => by
    by_contra c
    exact hv (h v c)), mul_comm, Finset.prod_sdiff hS]
theorem hp_out (S : Finset (AutomorphicTensorProduct.Pl k)) (X : Multiset (CF k)) (Q : CF k → AutomorphicTensorProduct.Pl k → ℂ[X]) (F : CF k → ℂ) (s : ℂ)
    (h : ∀ π ∈ X, HasProd (fun v => (evq v (Q π v) s)⁻¹) (F π)) (h1 : ∀ π ∈ X, ∀ u ∈ S, Q π u = 1)
    (W : SymplecticTransfer.Pf k S → ℂ) (hW : ∀ v, W v = (X.map fun π => evq v.1 (Q π v.1) s).prod) :
    HasProd (fun v => (W v)⁻¹) (X.map F).prod := by
  have a := hasProd_mprod X (fun π v => (evq v (Q π v) s)⁻¹) F h
  have one : ∀ v ∈ S, (X.map fun π => (evq v (Q π v) s)⁻¹).prod = 1 := fun v hv =>
    Multiset.prod_eq_one fun y m => by
      obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 m
      simp [h1 π hπ v hv, evq]
  have b := BaseChangeAndInduction.Ai.hasProd_compl S (x := fun v => (X.map fun π => (evq v (Q π v) s)⁻¹).prod)
    (fun v hv => by simp only [one v hv]; exact one_ne_zero) a
  rw [Finset.prod_eq_one (fun v hv => by simp only [one v hv, inv_one]), mul_one] at b
  convert b using 1
  funext v
  rw [hW, Multiset.prod_map_inv]
theorem finprod_multiset_prod_eq_prod_sdiff₂ (S B : Finset (AutomorphicTensorProduct.Pl k)) (X : Multiset (CF k)) (e : CF k → AutomorphicTensorProduct.Pl k → ℂ) (h : ∀ π ∈ X, ∀ v ∉ B, e π v = 1) :
    ∏ᶠ v : SymplecticTransfer.Pf k S, (X.map fun π => e π v.1).prod = (X.map fun π => ∏ v ∈ B \ S, e π v).prod := by
  rw [BaseChangeAndInduction.Ai.fpS (S := S) (fun v => (X.map fun π => e π v).prod) B fun v hv _ => Multiset.prod_eq_one fun y m => by
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 m
    exact h π hπ v hv]
  exact Multiset.prod_map_prod_map (B \ S).val X
def mp (X : Multiset (CF k)) (a : CF k → ℂ → ℂ) (s : ℂ) : ℂ := (X.map fun π => a π s).prod
variable [IsCMField k]
def gammaLimitReferenceFunction {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {X : Isob k} (R : Ref T l X) : ℂ → ℂ :=
  BaseChangeAndInduction.Ai.gLim (mp X R.a) (mp X R.b) fun s => H0 T X R.cc R.ff R.zr (1 - s)
theorem twist (I : In) (hA : GenericClassSegments) (hC : IrreducibleProductProperties) {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {X : Isob k} (R : Ref T l X)
    {φ : AutomorphicTensorProduct.Datum T.S n 0} {c : ∀ v : SymplecticTransfer.Pf k T.S, Fin n → Chr (ptV k v.1)} (hφ : UnitaryConverseTheorem.N.IsUnitaryCharacterDatum φ c)
    (hc : ∀ v i, Continuous (c v i) ∧ ∀ u, ‖(c v i u : ℂ)‖ = 1)
    (hS : ∀ v : SymplecticTransfer.Pf k T.S, isobaricSupport X v.1 = Finset.univ.val.map fun i => ch (c v i)) {τ z} (h : TwZ T l τ z) (D : TwistAnalyticData R τ z) :
    φ.IsFunctionalEquationContinuation τ (fun s => gammaLimitReferenceFunction R s * ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((kap X R.ff w : ℂ) * z w))) (fun s => (X.map fun π => D.f π s).prod) := by
  have N0 : 0 < 2 * n + 1 := Nat.succ_pos _
  have same := (I.twC k n T l R.τr R.zr τ z R.hr h).1
  have Gm := fun π m => R.hG π m τ h.1 same
  have hb : Differentiable ℂ (mp X R.b) := diff_mprod X R.b fun π m => (Gm π m).2.1
  have hb0 : mp X R.b ≠ 0 := ne_mprod X R.b (fun π m => (Gm π m).2.1) fun π m => (Gm π m).2.2.2.1
  refine ⟨diff_mprod _ _ D.df, poly_mprod _ _ D.pf, fun P' Pd' ε' hl s hs => ?_⟩
  have hs2 : 2 ≤ s.re := by simpa using hs
  have hz : ∀ v i, φ.z v i = 0 := fun v i => by rw [(hφ v).1]; rfl
  have O := fun v : SymplecticTransfer.Pf k T.S => out_loc I hA hC τ N0 X v.1 (fun π => D.P π v.1) (fun π => D.Pd π v.1)
    (fun π => D.ε π v.1) (fun π m => D.hJ π m v.1) (c v) (fun a => P' v ((φ.fam v).β.blk a))
    (fun a => Pd' v ((φ.fam v).β.blk a)) (fun a => ε' v ((φ.fam v).β.blk a)) (hc v)
    (fun a => gammaData_characterDatum I hφ τ N0 v a (hc v a).1 (hl v _)) (hS v)
  have bij : ∀ v, Function.Bijective (φ.fam v).β.blk := fun v => ⟨(hφ v).2.1, (φ.fam v).β.surj⟩
  have W1 : ∀ (v : SymplecticTransfer.Pf k T.S) t, ∏ i, evq v.1 (P' v i) t = (X.map fun π => evq v.1 (D.P π v.1) t).prod := fun v t => by
    rw [← eval_residueCard_multiset_prod, (O v).1, eval_residueCard_multiset_prod]
    exact ((bij v).prod_comp fun i => evq v.1 (P' v i) t).symm
  have W2 : ∀ (v : SymplecticTransfer.Pf k T.S) t, ∏ i, evq v.1 (Pd' v i) t = (X.map fun π => evq v.1 (D.Pd π v.1) t).prod := fun v t => by
    rw [← eval_residueCard_multiset_prod, (O v).2.1, eval_residueCard_multiset_prod]
    exact ((bij v).prod_comp fun i => evq v.1 (Pd' v i) t).symm
  have W3 : ∀ (v : SymplecticTransfer.Pf k T.S) t, ∏ i, ε' v i t = (X.map fun π => D.ε π v.1 t).prod := fun v t => by
    rw [(O v).2.2 t]
    exact ((bij v).prod_comp fun i => ε' v i t).symm
  simp only [hz, add_zero, sub_zero]
  have h1 : 1 < s.re := by linarith
  refine ⟨(X.map fun π => D.fd π s).prod, ?_, ?_, ?_⟩
  · exact hp_out T.S X D.P (fun π => D.f π s) s (fun π m => (D.hp π m s h1).1) (fun π m u hu => (D.p1 π m u hu).1)
      (fun v => ∏ i, evq v.1 (P' v i) s) fun v => W1 v s
  · exact hp_out T.S X D.Pd (fun π => D.fd π s) s (fun π m => (D.hp π m s h1).2.2) (fun π m u hu => (D.p1 π m u hu).2)
      (fun v => ∏ i, evq v.1 (Pd' v i) s) fun v => W2 v s
  · set Rr : CF k → ℂ → ℂ := fun π x => ∏ v ∈ D.B \ T.S, D.ε π v x with hRr
    have eEp : ∀ x, ∏ᶠ v : SymplecticTransfer.Pf k T.S, ∏ i, ε' v i x = (X.map fun π => Rr π x).prod := fun x => by
      simp only [W3]
      exact finprod_multiset_prod_eq_prod_sdiff₂ T.S D.B X (fun π v => D.ε π v x) fun π m v hv => D.e1 π m v hv x
    have cR : ∀ π ∈ X, Continuous (Rr π) := fun π m => continuous_finsetProd _ fun v _ => (D.ec π m v).1
    have hc0 : (∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((kap X R.ff w : ℂ) * z w))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => q_ne w h.1
    refine lim_id (aa := mp X R.a) (bb := mp X R.b) (H := fun s => H0 T X R.cc R.ff R.zr (1 - s))
      (E := fun s => (X.map fun π => D.f π s).prod) (Ep := fun s => ∏ᶠ v : SymplecticTransfer.Pf k T.S, ∏ i, ε' v i (1 - s))
      (D := fun s => (X.map fun π => D.fd π s).prod) (x₀ := 2) hc0 hb hb0 (diff_mprod _ _ D.df).continuous
      (diff_mprod _ _ D.dfd).continuous.continuousOn ?_ (fun t ht => ⟨?_, ?_⟩) (fun t ht => ?_) s hs2
    · simp only [eEp]
      exact (continuous_multiset_prod _ fun π m => (cR π m).comp (by fun_prop : Continuous fun s : ℂ => 1 - s)).continuousOn
    · have ht1 : 1 < t.re := by linarith
      refine Multiset.prod_ne_zero fun e0 => ?_
      obtain ⟨π, m, e⟩ := Multiset.mem_map.1 e0
      exact (D.hp π m t ht1).2.1 e
    · simp only [eEp]
      refine Multiset.prod_ne_zero fun e0 => ?_
      obtain ⟨π, m, e⟩ := Multiset.mem_map.1 e0
      exact Finset.prod_ne_zero_iff.2 (fun v _ => (D.ec π m v).2 _) e
    · have P1 : (X.map fun π => D.f π (1 - t) * R.b π (1 - t)).prod =
          (X.map fun π => R.a π (1 - t) * ((∏ u ∈ T.S, D.ε π u (1 - t)) * Rr π (1 - t)) * D.fd π (1 - (1 - t))).prod :=
        congrArg Multiset.prod (Multiset.map_congr rfl fun π m => by
          rw [D.fe π m, fin_split (fun v => D.ε π v (1 - t)) D.hB fun v hv => D.e1 π m v hv _])
      simp only [Multiset.prod_map_mul, sub_sub_cancel] at P1
      rw [S_part T X R.cc R.ff R.zr z (fun π u => D.ε π u (1 - t)) (1 - t) (fun π m w hw => D.w1 π m w hw _)
        (fun π m w hw => D.w2 π m w hw _)] at P1
      simp only [eEp, mp]
      rw [P1]
      ring
theorem core (I : In) (hA : GenericClassSegments) (hC : IrreducibleProductProperties) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) (X : Isob k) (uX : AutomorphicTensorProduct.Unit X)
    (hr : ∀ π ∈ X, π.rk ≤ n) {φ : AutomorphicTensorProduct.Datum T.S n 0} {c : ∀ v : SymplecticTransfer.Pf k T.S, Fin n → Chr (ptV k v.1)} (hφ : UnitaryConverseTheorem.N.IsUnitaryCharacterDatum φ c)
    (hc : ∀ v i, Continuous (c v i) ∧ ∀ u, ‖(c v i u : ℂ)‖ = 1)
    (hS : ∀ v : SymplecticTransfer.Pf k T.S, isobaricSupport X v.1 = Finset.univ.val.map fun i => ch (c v i)) :
    ∃ (g : ℂ → ℂ) (κ : AutomorphicTensorProduct.Pl k → ℤ), ∀ τ z, TwZ T l τ z → ∃ f : CF k → ℂ → ℂ,
      φ.IsFunctionalEquationContinuation τ (fun s => g s * ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-(κ w * z w))) (fun s => (X.map fun π => f π s).prod) ∧
      ∀ π ∈ X, ∃ P Pd ε, RankinSelbergTheory.AreFiniteLocalFactors τ π.f P Pd ε ∧ Differentiable ℂ (f π) ∧ RankinSelbergTheory.HasEulerProductFarRight P 1 (f π) := by
  by_cases e : ∃ τ z, TwZ T l τ z
  · obtain ⟨τr, zr, h⟩ := e
    obtain ⟨R⟩ := nonempty_referenceTwist I uX h
    refine ⟨gammaLimitReferenceFunction R, kap X R.ff, fun τ z hz => ?_⟩
    obtain ⟨D⟩ := nonempty_twistData I R uX hr hz
    exact ⟨D.f, twist I hA hC R hφ hc hS hz D, fun π m => ⟨_, _, _, D.hJ π m, D.df π m, D.lf π m⟩⟩
  · exact ⟨0, 0, fun τ z hz => absurd ⟨τ, z, hz⟩ e⟩
end UnitaryConverseTheorem.N.B
end
end
