import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out ClassSubquotientOfProduct)
open AutomorphicComparison (Rp GLv)
open BaseChangeAndInduction.G
namespace InductionLocalClassLemmas
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
def LocalGammaIdentities (C : CycExt k k' d s σ η) {N : ℕ} (τ : Cusp k (Fin N)) (Tk : Cusp k' (Fin N)) (c : AutomorphicTensorProduct.Pl k → ℂ) : Prop :=
  ∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (fun s => ∏ w ∈ ov C.le v, gam (localComponentClass Tk w) (ch (cN C.le w χ)) (ψv w) s)
     fun s => c v * ∏ j ∈ Finset.range d, gam (localComponentClass τ v) (ch (χ * lch η v ^ j)) (ψv v) s
theorem c_eq [Fact AutomorphicRepresentationsGL.CharCusp] (gl : Glob) (LN : WeakLiftNonSplitProperties) (p1 : P1) (P : AutomorphicTensorProduct.Places) (Ar : Arch) (twc : TwistComponentsAgree) (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂)
    [IsCMField k] [IsCMField k'] (C : CycExt k k' d s σ η) (hd : d.Prime) {m : ℕ} (T : Types k (2 * m + 1)) (l : ArithProgressionWeights k)
    {τ τ' : Cusp k (Fin (2 * m + 1))} {z z' : AutomorphicTensorProduct.Pl k → ℂ} {Tk Tk' : Cusp k' (Fin (2 * m + 1))} (hτ : TwZ T l τ z)
    (hτ' : TwZ T l τ' z') (L : Ai.Lift C (Nat.succ_pos _) τ Tk) (L' : Ai.Lift C (Nat.succ_pos _) τ' Tk')
    {c c' : AutomorphicTensorProduct.Pl k → ℂ} (c0 : ∀ v, c v ≠ 0) (c1 : ∀ᶠ v in cofinite, c v = 1) (c1' : ∀ᶠ v in cofinite, c' v = 1)
    (loc : LocalGammaIdentities C τ Tk c) (loc' : LocalGammaIdentities C τ' Tk' c') (I : ArchimedeanGammaIdentity₂ C τ Tk (∏ᶠ v, c v)) (I' : ArchimedeanGammaIdentity₂ C τ' Tk' (∏ᶠ v, c' v)) :
    ∏ᶠ v : {v // v ∉ T.S}, c v = ∏ᶠ v : {v // v ∉ T.S}, c' v := by
  have hN : 0 < 2 * m + 1 := Nat.succ_pos _
  have tc := twc k m T l τ z τ' z' hτ hτ'
  have uτ := hτ.1
  have uτ' := hτ'.1
  have a1 := hτ.2.2.2
  have a1' := hτ'.2.2.2
  obtain ⟨uT, W, X⟩ := L
  obtain ⟨uT', W', X'⟩ := L'
  obtain ⟨S, Sj⟩ := same_all Ar gl p1 C hd τ τ' Tk Tk' hN uτ uτ' uT uT' W W' tc.1
  have e0 := c_prod hFE C hd τ τ' Tk Tk' hN uτ uτ' uT uT' S Sj I I'
  have eS : ∀ v ∈ T.S, c v = c' v := fun v hv => by
    by_cases hs : SplitIn C.le v
    · rw [c_split gl P C hd hs τ Tk hN X (c v) (loc v 1 continuous_const),
        c_split gl P C hd hs τ' Tk' hN X' (c' v) (loc' v 1 continuous_const)]
    · obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton P C hd v).1 hs
      have hΔ : ∃ Δ, localComponentClass τ' v = tw (nu _ Δ) (localComponentClass τ v) := by
        rcases Finset.mem_union.1 hv with h1 | h1
        · refine ⟨z' v - z v, ?_⟩
          rw [a1 v h1, a1' v h1, tw_tw, ← nu_add, sub_add_cancel]
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h1
          exact ⟨_, (tc.2 u hu).2.2⟩
      obtain ⟨Δ, he⟩ := hΔ
      exact gamma_const_eq_of_nonsplit gl LN C hd hw τ τ' Tk Tk' hN uτ uτ' uT uT' W W' Δ he (c v) (c' v) (loc v 1 continuous_const)
        (loc' v 1 continuous_const)
  rw [fp_split' c1 T.S, fp_split' c1' T.S, Finset.prod_congr rfl fun v hv => (eS v hv).symm] at e0
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun v _ => c0 v) e0
theorem loc_all [Fact AutomorphicRepresentationsGL.CharCusp] (gl : Glob) (g1 : G1L) (P' : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (b : CF k') {N : ℕ} (hN : 0 < N) {S : Finset (AutomorphicTensorProduct.Pl k)} (hout : ∀ v ∉ S, SplitIn C.le v ∨ ∀ w ∈ ov C.le v, (b.f.loc w).Sph)
    (φ : CD S (d * b.rk)) (hφ : ∀ v, φ.D v = Ai.Dat C.le η d b v) {τ : Cusp k (Fin N)} (uτ : τ.Unitary) {Tk : Cusp k' (Fin N)}
    (uT : Tk.Unitary) (X : IsExactAtSplitPlaces C.le {cf τ hN} {cf Tk hN}) {c : AutomorphicTensorProduct.Pl k → ℂ} (c0 : ∀ v, c v ≠ 0) (loc : LocalGammaIdentities C τ Tk c)
    {PK PdK : AutomorphicTensorProduct.Pl k' → Polynomial ℂ} {εK : AutomorphicTensorProduct.Pl k' → ℂ → ℂ} (J : RankinSelbergTheory.AreFiniteLocalFactors Tk b.f PK PdK εK) :
    ∀ P Pd ε, φ.LE τ P Pd ε → ∀ v ∉ S, ∀ s,
      ((φ.D v).map fun a => evq v (P v a) s).prod = ∏ w ∈ ov C.le v, evq w (PK w) s ∧
      ((φ.D v).map fun a => evq v (Pd v a) s).prod = ∏ w ∈ ov C.le v, evq w (PdK w) s ∧
      ((φ.D v).map fun a => ε v a s).prod = (c v)⁻¹ ^ b.rk * ∏ w ∈ ov C.le v, εK w s := by
  intro P Pd ε Lφ v hv s
  have hg : ∀ a ∈ Ai.Dat C.le η d b v, 0 < dm a ∧ IsGenericClass (ψv v) a := fun a m => (φ.gen v hv).1 a (by rw [hφ]; exact m)
  have LL : ∀ a ∈ Ai.Dat C.le η d b v, HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) (P v a) (Pd v a) (ε v a) := fun a m =>
    Lφ v hv a (by rw [hφ]; exact m)
  rw [hφ v]
  by_cases hs : SplitIn C.le v
  · have cv1 : c v = 1 := c_split gl P' C hd hs τ Tk hN X (c v) (loc v 1 continuous_const)
    have per := fun (w : AutomorphicTensorProduct.Pl k') (m : w ∈ ov C.le v) =>
      local_factors_prod_of_split gl P' C hd (mem_placesOver₆.1 m) hs τ Tk hN X b (Pf := P v) (Pdf := Pd v) (εf := ε v)
        (fun a h => hg a (Multiset.mem_sum.2 ⟨w, m, h⟩)) (fun a h => LL a (Multiset.mem_sum.2 ⟨w, m, h⟩)) (J w)
    have ev : ∀ w ∈ ov C.le v, ∀ Q : Polynomial ℂ, evq w Q s = evq v Q s := fun w m Q => by
      have hu := mem_placesOver₆.1 m
      have hq : SymplecticTransfer.qv w = SymplecticTransfer.qv v := by
        rw [qv_eq_qv_placeUnder_pow_residueDegree C.le w, hu, fd_split P' C hd hu hs, pow_one]
      simp only [evq, hq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Ai.Dat, sum_map_prod]
      refine Finset.prod_congr rfl fun w m => ?_
      rw [(per w m).1, ev w m, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    · rw [Ai.Dat, sum_map_prod]
      refine Finset.prod_congr rfl fun w m => ?_
      rw [(per w m).2.1, ev w m, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    · rw [Ai.Dat, sum_map_prod, cv1, inv_one, one_pow, one_mul]
      exact Finset.prod_congr rfl fun w m => (congrFun (per w m).2.2 s).symm
  · obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton P' C hd v).1 hs
    have sph := (hout v hv).resolve_left hs w (by rw [hw]; exact Finset.mem_singleton_self w)
    have eD : Ai.Dat C.le η d b v = Ai.InductionLocalDatum C.le η d b v w := by simp [Ai.Dat, hw]
    rw [eD] at hg LL ⊢
    simp only [hw, Finset.prod_singleton]
    exact local_identity_at_nonsplit_place gl g1 C hd hw hs τ hN uτ Tk uT (c v) (c0 v) (loc v) b sph hg LL (J w) s
end InductionLocalClassLemmas
theorem locP [Fact AutomorphicRepresentationsGL.CharCusp] (gl : Glob) (g1 : G1L) (gB : G1B) (LN : WeakLiftNonSplitProperties) (p1 : P1) (P' : AutomorphicTensorProduct.Places) (Ar : Arch) (twc : TwistComponentsAgree)
    (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂) : Ai.LocalIdentitiesOutsideS := by
  intro k k' _ _ d s σ η C hd _ _ _ _ _ _ b m T u₀ t ρ₀ l₀ ub hb hT φ hφ l
  have hout := hT.2.2.2.2.2.2.2.2.2
  have u1 : UH (Hecke.one k) := fun a => by simp [Hecke.one]
  by_cases he : ∃ τ z Tk, TwZ T l τ z ∧ Ai.Lift C (Nat.succ_pos _) τ Tk
  · obtain ⟨τ₀, z₀, Tk₀, h0, L0⟩ := he
    obtain ⟨c₀, -, c₀1, loc₀, inf₀⟩ := gB k k' d s σ η C hd (cf τ₀ (Nat.succ_pos _)) (cf Tk₀ (Nat.succ_pos _)) h0.1 L0.1 L0.2.1
    refine ⟨((∏ᶠ v : {v // v ∉ T.S}, c₀ v)⁻¹) ^ b.rk, fun τ z h Tk L PK PdK εK J => ?_⟩
    obtain ⟨c, c0, c1, loc, inf⟩ := gB k k' d s σ η C hd (cf τ (Nat.succ_pos _)) (cf Tk (Nat.succ_pos _)) h.1 L.1 L.2.1
    have key : ∏ᶠ v : {v // v ∉ T.S}, c v = ∏ᶠ v : {v // v ∉ T.S}, c₀ v :=
      InductionLocalClassLemmas.c_eq gl LN p1 P' Ar twc hFE C hd T l h h0 L L0 c0 c1 c₀1 loc loc₀
        (fun x y x' y' g g' => inf (Hecke.one k) x y x' y' u1 g g') (fun x y x' y' g g' => inf₀ (Hecke.one k) x y x' y' u1 g g')
    have fin : {v | ¬ c v = 1}.Finite := Filter.eventually_cofinite.1 c1
    refine ⟨fun v => (c v)⁻¹ ^ b.rk, fun v => pow_ne_zero _ (inv_ne_zero (c0 v)), ?_, ?_,
      InductionLocalClassLemmas.loc_all gl g1 P' C hd b (Nat.succ_pos _) hout φ hφ h.1 L.1 L.2.2 c0 loc J⟩
    · refine fin.subset fun v hv h1 => hv ?_
      simp [h1]
    · have fs : (Function.mulSupport fun v : {v // v ∉ T.S} => (c v)⁻¹).Finite := by
        refine (fin.preimage Subtype.val_injective.injOn).subset fun v hv h1 => hv ?_
        simp [show c v = 1 from h1]
      rw [← finprod_pow fs, finprod_inv_distrib, key]
  · exact ⟨1, fun τ z h Tk L => absurd ⟨τ, z, Tk, h, L⟩ he⟩
end BaseChangeAndInduction
