import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.ClassLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Main
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FunctionalEquation
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.FunctionalEquation
section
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
variable {n m N : ℕ} {k k' : Fld} [NumberField k] [NumberField k']
theorem split_core (gl : Glob) {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) (hf : fd h w = 1) (τ : Cusp k (Fin N)) (Tk : Cusp k' (Fin N)) (hN : 0 < N)
    (hex : supp (localComponentClass Tk w) = (supp (localComponentClass τ v)).map (pull e.symm.toRingHom)) (b : Cusp k' (Fin m)) (hm : 0 < m)
    (D : Multiset (Cl (ptV k v))) (hg : ∀ a ∈ D, 0 < dm a ∧ IsGenericClass (ψv v) a)
    (hi : IrrM (ψv w) (D.map (pull e.symm.toRingHom)))
    (hb : supp (localComponentClass b w) = (D.map (pull e.symm.toRingHom)).bind supp)
    {Q Qd : Polynomial ℂ} {ηK : ℂ → ℂ} {Pf Pdf : Cl (ptV k v) → Polynomial ℂ} {εf : Cl (ptV k v) → ℂ → ℂ}
    (L : ∀ a ∈ D, HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) (Pf a) (Pdf a) (εf a))
    (K : HasPairLAndEpsilonFactors (Tk.loc w) (b.loc w) (ψv w) Q Qd ηK) :
    Q = (D.map Pf).prod ∧ Qd = (D.map Pdf).prod ∧ ηK = fun s => (D.map fun a => εf a s).prod := by
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := splE_incl hs hf
  have ts : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e.symm := tp.symm
  have hp := psi_pull_eq' hs
  obtain ⟨-, -, G, dT, gT, -⟩ := gl _ _ Tk w hN
  obtain ⟨-, -, -, dτ, gτ, -⟩ := gl _ _ τ v hN
  have pτ : 0 < dm (localComponentClass τ v) := dτ.symm ▸ hN
  have clT : localComponentClass Tk w = pull e.symm.toRingHom (localComponentClass τ v) := by
    refine eq_of_generic_of_support_eq G (by rw [rank_pull_class ts]; exact pτ) (hp ▸ generic_pull_class ts gτ) (dT.symm ▸ hN) gT ?_
    rw [hex, supp_pull ts pτ]
  have d : ∀ a' ∈ D.map (pull e.symm.toRingHom), IsClassRankinSelbergData (ψv w) (localComponentClass Tk w) a' (Pf (pull e.toRingHom a'))
      (Pdf (pull e.toRingHom a')) (εf (pull e.toRingHom a')) := fun a' m' => by
    obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 m'
    rw [pull_symm', clT, ← hp]
    exact classRankinSelbergData_pull ts (classRankinSelbergData_localComponentClass gl τ hN v (hg a ma).1 (hg a ma).2 (L a ma))
  have hh : ∀ a' ∈ D.map (pull e.symm.toRingHom), 0 < dm a' ∧ IsGenericClass (ψv w) a' := fun a' m' => by
    obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 m'
    exact ⟨by rw [rank_pull_class ts]; exact (hg a ma).1, hp ▸ generic_pull_class ts (hg a ma).2⟩
  have q := (classRankinSelbergData_cuspForm_pair gl Tk hN b hm w K).symm G
  obtain ⟨r1, r2, r3⟩ := BaseChangeAndInduction.GL2ConverseAnalysis.gammaData_irreducible_product G hh hi hb d q
  simp only [Multiset.map_map, Function.comp_def, pull_symm'] at r1 r2 r3
  exact ⟨r1, r2, r3⟩
theorem prod_map_twistOrbit {M : Type*} [CommMonoid M] (η : Hecke k) (d : ℕ) (τ : Cusp k (Fin N)) (hN : 0 < N) (f : CF k → M) :
    ((twistOrbitSum η d {cf τ hN}).map f).prod = ∏ j ∈ Finset.range d, f (cf (τ.tw (η.pow j)) hN) := by
  have : ∀ t : Finset ℕ, ((∑ j ∈ t, twI (η.pow j) {cf τ hN}).map f).prod = ∏ j ∈ t, f (cf (τ.tw (η.pow j)) hN) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.map_add, Multiset.prod_add, ih]
      simp [twI]
  exact this _
variable {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem classRankinSelbergData_twist {x : Pt} {ψ : AddChar x.K Circle} {a : Cl x} {χ μ : Chr x} (cμ : Continuous μ) {P Pd : Polynomial ℂ}
    {ε : ℂ → ℂ} (q : IsClassRankinSelbergData ψ a (ch (χ * μ)) P Pd ε) :
    IsClassRankinSelbergData ψ (tw μ a) (ch χ) (AutomorphicRepresentationsGL.Ld.sh x.v 0 P) (AutomorphicRepresentationsGL.Ld.sh x.v (-0) Pd) fun s => ε (s + 0) := by
  have H : μ * μ⁻¹ = nu x 0 := (mul_inv_cancel μ).trans nu_zero.symm
  have e : tw μ⁻¹ (ch (χ * μ)) = ch χ := by
    rw [twist_charClass]; congr 1; ext u; simp [mul_comm]
  have := IsClassRankinSelbergData.tw H cμ (show Continuous fun a => (μ a)⁻¹ from cμ.inv) q
  rwa [e] at this
theorem local_identity_twist_nonsplit [Fact AutomorphicRepresentationsGL.CharCusp] (gl : Glob) (g1 : G1L) (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le v = {w}) (τ : Cusp k (Fin N)) (hN : 0 < N) (uτ : τ.Unitary) (Tk : Cusp k' (Fin N)) (uT : Tk.Unitary) (c : ℂ)
    (H : ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (fun s => ∏ w' ∈ ov C.le v, gam (localComponentClass Tk w') (ch (cN C.le w' χ)) (ψv w') s)
      fun s => c * ∏ j ∈ Finset.range d, gam (localComponentClass τ v) (ch (χ * lch η v ^ j)) (ψv v) s)
    (χ : Chr (ptV k v)) (hχ : Continuous χ) {P' Pd' : Polynomial ℂ} {ε' : ℂ → ℂ}
    (K : HasPairLAndEpsilonFactors (Tk.loc w) (LocalCoefficients.chr (ptV k' w) (cN C.le w χ)) (ψv w) P' Pd' ε') {Pf Pdf : ℕ → Polynomial ℂ} {εf : ℕ → ℂ → ℂ}
    (L : ∀ j < d, IsClassRankinSelbergData (ψv v) (localComponentClass τ v) (ch (χ * lch η v ^ j)) (Pf j) (Pdf j) (εf j)) :
    (∀ s, evq w P' s = ∏ j ∈ Finset.range d, evq v (Pf j) s) ∧ (∀ s, evq w Pd' s = ∏ j ∈ Finset.range d, evq v (Pdf j) s) ∧
      ∀ s, ε' s = c * ∏ j ∈ Finset.range d, εf j s := by
  have uη : UH η := LocalBaseChange₃.isUnitaryHeckeCharacter_of_cyclic C hd.ne_zero
  have uA : AutomorphicTensorProduct.Unit (twistOrbitSum η d {cf τ hN}) := LocalBaseChange₃.unitary_twistOrbit₂ gl uη d (fun _ h => Multiset.mem_singleton.1 h ▸ uτ)
  have G : GoodPsi (ptV k v) (ψv v) := CuspFormLocalComponents₂.psi_good v
  have tj := fun j : ℕ => (gl _ _ τ v hN).2.2.2.2.2.2.2.1 (η.pow j)
  obtain ⟨-, -, -, dτ, gτ, -⟩ := gl _ _ τ v hN
  have pτ : 0 < dm (localComponentClass τ v) := dτ.symm ▸ hN
  have Hy : ∀ χ' : Chr (ptV k v), Continuous χ' → MeromorphicEq (fun s => gam (localComponentClass Tk w) (ch (cN C.le w χ')) (ψv w) s)
      fun s => c * ((twistOrbitSum η d {cf τ hN}).map fun π => gam (localComponentClass π.f v) (ch χ') (ψv v) s).prod := fun χ' c' => by
    have := H χ' c'
    simp only [hw, Finset.prod_singleton] at this
    refine this.trans (MeromorphicEq.of_eq fun s => ?_)
    rw [prod_map_twistOrbit]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    show _ = gam (localComponentClass (τ.tw (η.pow j)) v) (ch χ') (ψv v) s
    rw [(tj j).1, gam_tw_move G (continuous_heckeChar_localChar _ v) pτ (cuspidal_charClass c').pos gτ ((cuspidal_charClass c').gp G), twist_charClass, localCharacter_npow]
    congr 2
    exact MonoidHom.ext fun _ => mul_comm _ _
  have ex : ∀ π : CF k, ∃ (Q Qd : Polynomial ℂ) (e : ℂ → ℂ), IsClassRankinSelbergData (ψv v) (localComponentClass π.f v) (ch χ) Q Qd e := fun π => by
    obtain ⟨-, -, -, dπ, a2, -⟩ := gl _ _ π.f v π.2
    exact exists_classRankinSelbergData G (dπ.symm ▸ π.2) (cuspidal_charClass hχ).pos a2 ((cuspidal_charClass hχ).gp G)
  choose Q Qd eq hq using ex
  have Lq : ∀ π : CF k, HasPairLAndEpsilonFactors (π.f.loc v) (LocalCoefficients.chr (ptV k v) χ) (ψv v) (Q π) (Qd π) (eq π) := fun π =>
    IsClassRankinSelbergData.any (gl _ _ π.f v π.2).1 (good_chr hχ) (hq π)
  obtain ⟨e1, e2, e3⟩ := g1 k k' d s σ η C hd v w hw (cf Tk hN) _ c uT uA Hy χ P' Pd' ε' Q Qd eq hχ K fun π _ => Lq π
  have key : ∀ j < d, Q (cf (τ.tw (η.pow j)) hN) = AutomorphicRepresentationsGL.Ld.sh (ptV k v).v 0 (Pf j) ∧
      Qd (cf (τ.tw (η.pow j)) hN) = AutomorphicRepresentationsGL.Ld.sh (ptV k v).v (-0) (Pdf j) ∧ eq (cf (τ.tw (η.pow j)) hN) = fun s => εf j (s + 0) := fun j hj => by
    have t := classRankinSelbergData_twist (continuous_heckeChar_localChar (η.pow j) v) (χ := χ) (a := localComponentClass τ v) (ψ := ψv v) (by
      rw [localCharacter_npow]; exact L j hj)
    rw [← (tj j).1] at t
    exact uniq_aux G (hq _) (Or.inl t)
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
  · rw [e1, prod_map_twistOrbit]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [(key j (Finset.mem_range.1 hj)).1]
    exact (Ld.evalQPowNeg_shift _ _ _).trans (by simp)
  · rw [e2, prod_map_twistOrbit]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [(key j (Finset.mem_range.1 hj)).2.1]
    exact (Ld.evalQPowNeg_shift _ _ _).trans (by simp)
  · rw [e3, prod_map_twistOrbit]
    refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
    rw [(key j (Finset.mem_range.1 hj)).2.2]; simp
end InductionLocalClassLemmas
end BaseChangeAndInduction
end
end
section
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
variable {n m N : ℕ} {k k' : Fld} [NumberField k] [NumberField k']
theorem sum_map_prod {ι α : Type*} {M : Type*} [CommMonoid M] (t : Finset ι) (F : ι → Multiset α) (f : α → M) :
    ((∑ i ∈ t, F i).map f).prod = ∏ i ∈ t, ((F i).map f).prod := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.map_add, Multiset.prod_add, ih]
theorem bind_cu' {x : Pt} {D : Multiset (Cl x)} (h : AllCuspidal D) : D.bind supp = D := by
  rw [Multiset.bind_congr (g := fun a => ({a} : Multiset (Cl x))) fun a m => (h a m).supp]
  exact (Multiset.bind_singleton _ _).trans (Multiset.map_id' _)
theorem support_eq_map_inductionExponents (gl : Glob) (b : CF k') (w : AutomorphicTensorProduct.Pl k') (hs : (b.f.loc w).Sph) :
    supp (localComponentClass b.f w) = (Ai.Zs (localComponentClass b.f w)).map fun z => ch (nu _ z) := by
  obtain ⟨-, Z, -, hZ⟩ := (gl _ _ b.f w b.2).2.2.2.2.2.2.2.2.2.1 hs
  exact Ai.supp_eq_map_Zs ⟨Z, hZ⟩
theorem rk_map_ch' {x : Pt} (Z : Multiset ℂ) : rk (Z.map fun z => ch (nu x z)) = Z.card := by
  simp only [rk, Multiset.map_map, Function.comp_def, dim_charClass (nu_cont _)]
  simp
theorem card_inductionExponents (gl : Glob) (b : CF k') (w : AutomorphicTensorProduct.Pl k') (hs : (b.f.loc w).Sph) : (Ai.Zs (localComponentClass b.f w)).card = b.rk := by
  obtain ⟨-, -, -, d, -⟩ := gl _ _ b.f w b.2
  rw [← rk_map_ch' (x := ptV k' w), ← support_eq_map_inductionExponents gl b w hs, rk_supp (d.symm ▸ b.2), d]
theorem irr_sph (gl : Glob) (b : CF k') (w : AutomorphicTensorProduct.Pl k') (hs : (b.f.loc w).Sph) : IrrM (ψv w) (supp (localComponentClass b.f w)) := by
  obtain ⟨gd, ge, G, -⟩ := gl _ _ b.f w b.2
  exact (AutomorphicTensorProduct.segment_irreducible_product_holds _ _ 0 G (by simp [AutomorphicTensorProduct.AllClassesGenericPosDim])).2.2.2.2 b.rk (b.f.loc w) b.2 gd ge hs
theorem generic_of_mem_support_localComponentClass (gl : Glob) (b : CF k') (w : AutomorphicTensorProduct.Pl k') : ∀ a ∈ supp (localComponentClass b.f w), 0 < dm a ∧ IsGenericClass (ψv w) a := fun a m => by
  obtain ⟨-, -, G, d, -⟩ := gl _ _ b.f w b.2
  have := allCuspidal_support (d.symm ▸ b.2 : 0 < dm (localComponentClass b.f w)) a m
  exact ⟨this.pos, this.gp G⟩
variable {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem local_factors_prod_of_split (gl : Glob) (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hu : und C.le w = v) (hv : SplitIn C.le v) (τ : Cusp k (Fin N)) (Tk : Cusp k' (Fin N)) (hN : 0 < N)
    (hex : IsExactAtSplitPlaces C.le {cf τ hN} {cf Tk hN}) (b : CF k') {Q Qd : Polynomial ℂ} {ηK : ℂ → ℂ}
    {Pf Pdf : Cl (ptV k v) → Polynomial ℂ} {εf : Cl (ptV k v) → ℂ → ℂ}
    (hg : ∀ a ∈ Ai.InductionLocalDatum C.le η d b v w, 0 < dm a ∧ IsGenericClass (ψv v) a)
    (L : ∀ a ∈ Ai.InductionLocalDatum C.le η d b v w, HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) (Pf a) (Pdf a) (εf a))
    (K : HasPairLAndEpsilonFactors (Tk.loc w) (b.f.loc w) (ψv w) Q Qd ηK) :
    Q = ((Ai.InductionLocalDatum C.le η d b v w).map Pf).prod ∧ Qd = ((Ai.InductionLocalDatum C.le η d b v w).map Pdf).prod ∧
      ηK = fun s => ((Ai.InductionLocalDatum C.le η d b v w).map fun a => εf a s).prod := by
  have hx : ∃ e, IsSplitCompletionIso (incl C.le) v w e := exists_isSplitCompletionIso_of_splitIn P C hd hu hv
  have he := hx.choose_spec
  have hf := fd_split P C hd hu hv
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso hx.choose := splE_incl he hf
  have hex' : supp (localComponentClass Tk w) = (supp (localComponentClass τ v)).map (pull hx.choose.symm.toRingHom) := by
    have := hex v w _ he
    simpa [isobaricSupport] using this
  obtain ⟨-, -, G, dB, gB, -⟩ := gl _ _ b.f w b.2
  have pB : 0 < dm (localComponentClass b.f w) := dB.symm ▸ b.2
  by_cases hs : (b.f.loc w).Sph
  · have e : Ai.InductionLocalDatum C.le η d b v w = (Ai.Zs (localComponentClass b.f w)).map fun z => ch (nu _ z) := by
      simp [Ai.InductionLocalDatum, hv, hs]
    have e' : (Ai.InductionLocalDatum C.le η d b v w).map (pull hx.choose.symm.toRingHom) = supp (localComponentClass b.f w) := by
      rw [e, support_eq_map_inductionExponents gl b w hs, Multiset.map_map]
      refine Multiset.map_congr rfl fun z _ => ?_
      simp only [Function.comp]
      rw [pull_character_class, nu_pull tp.symm]
    refine split_core gl he hf τ Tk hN hex' b.f b.2 _ hg (e' ▸ irr_sph gl b w hs) ?_ L K
    rw [e', bind_cu' (allCuspidal_support pB)]
  · have e : Ai.InductionLocalDatum C.le η d b v w = {pull hx.choose.toRingHom (localComponentClass b.f w)} := by
      simp [Ai.InductionLocalDatum, hv, hs, hx]
    have e' : (Ai.InductionLocalDatum C.le η d b v w).map (pull hx.choose.symm.toRingHom) = {localComponentClass b.f w} := by
      rw [e, Multiset.map_singleton, pull_symm]
    refine split_core gl he hf τ Tk hN hex' b.f b.2 _ hg (e' ▸ irreducible_singleton_of_generic pB gB) ?_ L K
    rw [e']; simp
theorem local_identity_at_nonsplit_place [Fact AutomorphicRepresentationsGL.CharCusp] (gl : Glob) (g1 : G1L) (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le v = {w}) (hv : ¬ SplitIn C.le v) (τ : Cusp k (Fin N)) (hN : 0 < N) (uτ : τ.Unitary)
    (Tk : Cusp k' (Fin N)) (uT : Tk.Unitary) (c : ℂ) (c0 : c ≠ 0)
    (H : ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (fun s => ∏ w' ∈ ov C.le v, gam (localComponentClass Tk w') (ch (cN C.le w' χ)) (ψv w') s)
      fun s => c * ∏ j ∈ Finset.range d, gam (localComponentClass τ v) (ch (χ * lch η v ^ j)) (ψv v) s)
    (b : CF k') (hs : (b.f.loc w).Sph) {Q Qd : Polynomial ℂ} {ηK : ℂ → ℂ}
    {Pf Pdf : Cl (ptV k v) → Polynomial ℂ} {εf : Cl (ptV k v) → ℂ → ℂ}
    (hg : ∀ a ∈ Ai.InductionLocalDatum C.le η d b v w, 0 < dm a ∧ IsGenericClass (ψv v) a)
    (L : ∀ a ∈ Ai.InductionLocalDatum C.le η d b v w, HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) (Pf a) (Pdf a) (εf a))
    (K : HasPairLAndEpsilonFactors (Tk.loc w) (b.f.loc w) (ψv w) Q Qd ηK) (t : ℂ) :
    ((Ai.InductionLocalDatum C.le η d b v w).map fun a => evq v (Pf a) t).prod = evq w Q t ∧
    ((Ai.InductionLocalDatum C.le η d b v w).map fun a => evq v (Pdf a) t).prod = evq w Qd t ∧
    ((Ai.InductionLocalDatum C.le η d b v w).map fun a => εf a t).prod = c⁻¹ ^ b.rk * ηK t := by
  have hu : und C.le w = v := mem_placesOver₆.1 (by rw [hw]; exact Finset.mem_singleton_self w)
  set Z := Ai.Zs (localComponentClass b.f w) with hZ
  have eD : Ai.InductionLocalDatum C.le η d b v w = Z.bind fun z => (Finset.range d).val.map fun j : ℕ => ch (nu _ z * lch η v ^ j) := by
    simp [Ai.InductionLocalDatum, hv, hs, hZ]
  obtain ⟨gT, -, G, dT, pT, -⟩ := gl _ _ Tk w hN
  have pT0 : 0 < dm (localComponentClass Tk w) := dT.symm ▸ hN
  have eS : supp (localComponentClass b.f w) = Z.map fun z => ch (nu _ z) := support_eq_map_inductionExponents gl b w hs
  obtain ⟨-, -, -, dB, -⟩ := gl _ _ b.f w b.2
  have pB : 0 < dm (localComponentClass b.f w) := dB.symm ▸ b.2
  have ex : ∀ a : Cl (ptV k' w), ∃ (P Pd : Polynomial ℂ) (e : ℂ → ℂ), (0 < dm a ∧ IsGenericClass (ψv w) a) →
      IsClassRankinSelbergData (ψv w) (localComponentClass Tk w) a P Pd e := fun a => by
    by_cases h : 0 < dm a ∧ IsGenericClass (ψv w) a
    · obtain ⟨P, Pd, e, q⟩ := exists_classRankinSelbergData G pT0 h.1 pT h.2
      exact ⟨P, Pd, e, fun _ => q⟩
    · exact ⟨0, 0, 0, fun h' => absurd h' h⟩
  choose R Rd re hR using ex
  have q := (classRankinSelbergData_cuspForm_pair gl Tk hN b.f b.2 w K).symm G
  obtain ⟨r1, r2, r3⟩ := BaseChangeAndInduction.GL2ConverseAnalysis.gammaData_irreducible_product G (generic_of_mem_support_localComponentClass gl b w) (irr_sph gl b w hs) (bind_cu' (allCuspidal_support pB)).symm
    (fun a m => hR a (generic_of_mem_support_localComponentClass gl b w a m)) q
  have per : ∀ z ∈ Z, (∀ t, evq w (R (ch (nu _ z))) t =
        ∏ j ∈ Finset.range d, evq v (Pf (ch (nu _ z * lch η v ^ j))) t) ∧
      (∀ t, evq w (Rd (ch (nu _ z))) t = ∏ j ∈ Finset.range d, evq v (Pdf (ch (nu _ z * lch η v ^ j))) t) ∧
      ∀ t, re (ch (nu _ z)) t = c * ∏ j ∈ Finset.range d, εf (ch (nu _ z * lch η v ^ j)) t := fun z hz => by
    have hm : ch (nu (ptV k' w) z) ∈ supp (localComponentClass b.f w) := by
      rw [eS]; exact Multiset.mem_map_of_mem (fun z => ch (nu _ z)) hz
    have hc := hR _ (generic_of_mem_support_localComponentClass gl b w _ hm)
    have eN : cN C.le w (nu (ptV k v) z) = nu (ptV k' w) z := characterCompNorm_nu hu z
    have K' : HasPairLAndEpsilonFactors (Tk.loc w) (LocalCoefficients.chr (ptV k' w) (cN C.le w (nu (ptV k v) z))) (ψv w) (R (ch (nu _ z))) (Rd (ch (nu _ z)))
        (re (ch (nu _ z))) := by
      rw [eN]; exact IsClassRankinSelbergData.any gT (good_chr (nu_cont z)) hc
    have mj : ∀ j < d, ch (nu (ptV k v) z * lch η v ^ j) ∈ Ai.InductionLocalDatum C.le η d b v w := fun j hj => by
      rw [eD]
      exact Multiset.mem_bind.2 ⟨z, hz, Multiset.mem_map.2 ⟨j, Finset.mem_range.2 hj, rfl⟩⟩
    exact local_identity_twist_nonsplit gl g1 C hd hw τ hN uτ Tk uT c H (nu _ z) (nu_cont z) K' (Pf := fun j => Pf (ch (nu _ z * lch η v ^ j)))
      (Pdf := fun j => Pdf (ch (nu _ z * lch η v ^ j))) (εf := fun j => εf (ch (nu _ z * lch η v ^ j)))
      fun j hj => classRankinSelbergData_localComponentClass gl τ hN v (hg _ (mj j hj)).1 (hg _ (mj j hj)).2 (L _ (mj j hj))
  have bp : ∀ f : Cl (ptV k v) → ℂ, ((Ai.InductionLocalDatum C.le η d b v w).map f).prod =
      (Z.map fun z => ∏ j ∈ Finset.range d, f (ch (nu _ z * lch η v ^ j))).prod := fun f => by
    rw [eD, Multiset.map_bind, Multiset.prod_bind]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    rw [Multiset.map_map]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [bp, r1, eS, Multiset.map_map, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    exact congrArg _ (Multiset.map_congr rfl fun z hz => ((per z hz).1 t).symm)
  · rw [bp, r2, eS, Multiset.map_map, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    exact congrArg _ (Multiset.map_congr rfl fun z hz => ((per z hz).2.1 t).symm)
  · have r3' : ηK t = (Z.map fun z => c * ∏ j ∈ Finset.range d, εf (ch (nu _ z * lch η v ^ j)) t).prod := by
      rw [r3]
      simp only [eS, Multiset.map_map, Function.comp_def]
      exact congrArg _ (Multiset.map_congr rfl fun z hz => (per z hz).2.2 t)
    have cz : Z.card = b.rk := card_inductionExponents gl b w hs
    rw [bp, r3', Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, cz, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ c0, one_pow, one_mul]
end InductionLocalClassLemmas
end BaseChangeAndInduction
end
end
section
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
variable {n m N : ℕ} {k k' : Fld} [NumberField k] [NumberField k']
theorem cl_eq_pull (gl : Glob) {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) (hf : fd h w = 1) (τ : Cusp k (Fin N)) (Tk : Cusp k' (Fin N)) (hN : 0 < N)
    (hex : IsExactAtSplitPlaces h {cf τ hN} {cf Tk hN}) : localComponentClass Tk w = pull e.symm.toRingHom (localComponentClass τ v) := by
  have ts : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e.symm := (splE_incl hs hf).symm
  have hp := psi_pull_eq' hs
  obtain ⟨-, -, G, dT, gT, -⟩ := gl _ _ Tk w hN
  obtain ⟨-, -, -, dτ, gτ, -⟩ := gl _ _ τ v hN
  have pτ : 0 < dm (localComponentClass τ v) := dτ.symm ▸ hN
  refine eq_of_generic_of_support_eq G (by rw [rank_pull_class ts]; exact pτ) (hp ▸ generic_pull_class ts gτ) (dT.symm ▸ hN) gT ?_
  have := hex v w _ hs
  rw [supp_pull ts pτ]
  simpa [isobaricSupport] using this
variable {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem continuous_one_mul_localCharacter_pow (v : AutomorphicTensorProduct.Pl k) (j : ℕ) : Continuous (1 * lch η v ^ j : Chr (ptV k v)) := by
  rw [one_mul (lch η v ^ j), ← localCharacter_npow]; exact continuous_heckeChar_localChar _ v
theorem c_split (gl : Glob) (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} (hv : SplitIn C.le v)
    (τ : Cusp k (Fin N)) (Tk : Cusp k' (Fin N)) (hN : 0 < N) (hex : IsExactAtSplitPlaces C.le {cf τ hN} {cf Tk hN}) (c : ℂ)
    (H : MeromorphicEq (fun s => ∏ w' ∈ ov C.le v, gam (localComponentClass Tk w') (ch (cN C.le w' (1 : Chr (ptV k v)))) (ψv w') s)
      fun s => c * ∏ j ∈ Finset.range d, gam (localComponentClass τ v) (ch (1 * lch η v ^ j)) (ψv v) s) : c = 1 := by
  have l1 : lch η v = 1 := (splitIn_iff P C hd v).1 hv
  obtain ⟨-, -, G, dτ, gτ, -⟩ := gl _ _ τ v hN
  have pτ : 0 < dm (localComponentClass τ v) := dτ.symm ▸ hN
  have c1 : Continuous (1 : Chr (ptV k v)) := continuous_const
  have hg : IsMeromorphicNowhereLocallyZero (gam (localComponentClass τ v) (ch 1) (ψv v)) := isMeromorphicNowhereLocallyZero_gamma G pτ (cuspidal_charClass c1).pos gτ ((cuspidal_charClass c1).gp G)
  have e1 : ∀ w' ∈ ov C.le v, gam (localComponentClass Tk w') (ch (cN C.le w' (1 : Chr (ptV k v)))) (ψv w') = gam (localComponentClass τ v) (ch 1) (ψv v) := fun w' m' => by
    have hu : und C.le w' = v := mem_placesOver₆.1 m'
    obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn P C hd hu hv
    have hf := fd_split P C hd hu hv
    have ts : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e.symm := (splE_incl he hf).symm
    have q : ch (cN C.le w' (1 : Chr (ptV k v))) = pull e.symm.toRingHom (ch (1 : Chr (ptV k v))) := by
      rw [pull_character_class]; rfl
    rw [cl_eq_pull gl he hf τ Tk hN hex, q, ← psi_pull_eq' he]
    exact gam_pull ts G pτ (cuspidal_charClass c1).pos gτ ((cuspidal_charClass c1).gp G)
  have cov : (ov C.le v).card = d := by
    have := hv
    unfold SplitIn at this
    rwa [ncard_places_above_eq_card_ov, relfinrank_cyc C hd] at this
  have e2 : (fun s => ∏ w' ∈ ov C.le v, gam (localComponentClass Tk w') (ch (cN C.le w' (1 : Chr (ptV k v)))) (ψv w') s) =
      fun s => ∏ _j ∈ Finset.range d, gam (localComponentClass τ v) (ch 1) (ψv v) s := funext fun s => by
    rw [Finset.prod_congr rfl fun w' m' => congrFun (e1 w' m') s, Finset.prod_const, Finset.prod_const, Finset.card_range, cov]
  have e3 : (fun s => c * ∏ j ∈ Finset.range d, gam (localComponentClass τ v) (ch (1 * lch η v ^ j)) (ψv v) s) =
      fun s => c * ∏ _j ∈ Finset.range d, gam (localComponentClass τ v) (ch 1) (ψv v) s := funext fun s => by
    have e : ∀ j : ℕ, (1 * lch η v ^ j : Chr (ptV k v)) = 1 := fun j => by
      rw [l1, one_pow (M := Chr (ptV k v)) j, one_mul (1 : Chr (ptV k v))]
    simp only [e]
  rw [e2, e3] at H
  have e4 : MeromorphicEq (fun s => (1 : ℂ) * ∏ _j ∈ Finset.range d, gam (localComponentClass τ v) (ch 1) (ψv v) s)
      fun s => c * ∏ _j ∈ Finset.range d, gam (localComponentClass τ v) (ch 1) (ψv v) s := by simpa using H
  have := MeromorphicEq.cancel_right (IsMeromorphicNowhereLocallyZero.prod (Finset.range d) fun _ _ => hg) e4
  exact (congrFun (this.eq_of_cont continuous_const continuous_const) 0).symm
theorem gamma_const_eq_of_nonsplit (gl : Glob) (LN : WeakLiftNonSplitProperties) (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le v = {w}) (τ τ' : Cusp k (Fin N)) (Tk Tk' : Cusp k' (Fin N)) (hN : 0 < N) (uτ : τ.Unitary) (uτ' : τ'.Unitary)
    (uT : Tk.Unitary) (uT' : Tk'.Unitary) (hW : WBC C.le {cf τ hN} {cf Tk hN}) (hW' : WBC C.le {cf τ' hN} {cf Tk' hN}) (Δ : ℂ)
    (he : localComponentClass τ' v = tw (nu _ Δ) (localComponentClass τ v)) (c c' : ℂ)
    (H : MeromorphicEq (fun s => ∏ w' ∈ ov C.le v, gam (localComponentClass Tk w') (ch (cN C.le w' (1 : Chr (ptV k v)))) (ψv w') s)
      fun s => c * ∏ j ∈ Finset.range d, gam (localComponentClass τ v) (ch (1 * lch η v ^ j)) (ψv v) s)
    (H' : MeromorphicEq (fun s => ∏ w' ∈ ov C.le v, gam (localComponentClass Tk' w') (ch (cN C.le w' (1 : Chr (ptV k v)))) (ψv w') s)
      fun s => c' * ∏ j ∈ Finset.range d, gam (localComponentClass τ' v) (ch (1 * lch η v ^ j)) (ψv v) s) : c = c' := by
  have hu : und C.le w = v := mem_placesOver₆.1 (by rw [hw]; exact Finset.mem_singleton_self w)
  have us : ∀ {K : Fld} [NumberField K] {π : Cusp K (Fin N)}, π.Unitary → AutomorphicTensorProduct.Unit ({cf π hN} : Isob K) :=
    fun u _ h => Multiset.mem_singleton.1 h ▸ u
  have ch1 := (((LN k k' d s σ η C hd v w hw).1 {cf τ hN} {cf Tk hN} (us uτ) (us uT) hW).2.2 {cf τ' hN} {cf Tk' hN} (nu _ Δ)
    (us uτ') (us uT') (nu_cont Δ) hW').2.1
  obtain ⟨-, -, Gv, dτ, gτ, -⟩ := gl _ _ τ v hN
  obtain ⟨-, -, Gw, dT, gT, -⟩ := gl _ _ Tk w hN
  obtain ⟨-, -, -, dT', gT', -⟩ := gl _ _ Tk' w hN
  have pτ : 0 < dm (localComponentClass τ v) := dτ.symm ▸ hN
  have pT : 0 < dm (localComponentClass Tk w) := dT.symm ▸ hN
  have pT' : 0 < dm (localComponentClass Tk' w) := dT'.symm ▸ hN
  have s2 := ch1 (by simp only [isobaricSupport, Multiset.singleton_bind]; rw [he, supp_tw (nu_cont Δ) pτ])
  simp only [isobaricSupport, Multiset.singleton_bind] at s2
  rw [characterCompNorm_nu hu Δ] at s2
  have clT : localComponentClass Tk' w = tw (nu _ Δ) (localComponentClass Tk w) :=
    eq_of_generic_of_support_eq Gw (by rw [rank_class_twist (nu_cont Δ)]; exact pT) (gT.tw (nu_cont Δ)) pT' gT' (by rw [supp_tw (nu_cont Δ) pT]; exact s2)
  have c1 : Continuous (1 : Chr (ptV k' w)) := continuous_const
  have cN1 : cN C.le w (1 : Chr (ptV k v)) = 1 := rfl
  simp only [hw, Finset.prod_singleton, cN1] at H H'
  have e1 : (fun s => gam (localComponentClass Tk' w) (ch 1) (ψv w) s) = fun s => gam (localComponentClass Tk w) (ch 1) (ψv w) (s + Δ) := by
    rw [clT, gam_nu Gw Δ pT (cuspidal_charClass c1).pos gT ((cuspidal_charClass c1).gp Gw)]
  have e2 : (fun s => c' * ∏ j ∈ Finset.range d, gam (localComponentClass τ' v) (ch (1 * lch η v ^ j)) (ψv v) s) =
      fun s => c' * ∏ j ∈ Finset.range d, gam (localComponentClass τ v) (ch (1 * lch η v ^ j)) (ψv v) (s + Δ) := funext fun s => by
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have cj := continuous_one_mul_localCharacter_pow (η := η) v j
    rw [he, gam_nu Gv Δ pτ (cuspidal_charClass cj).pos gτ ((cuspidal_charClass cj).gp Gv)]
  rw [e1, e2] at H'
  have hX : IsMeromorphicNowhereLocallyZero fun s => ∏ j ∈ Finset.range d, gam (localComponentClass τ v) (ch (1 * lch η v ^ j)) (ψv v) s :=
    IsMeromorphicNowhereLocallyZero.prod _ fun j _ => isMeromorphicNowhereLocallyZero_gamma Gv pτ (cuspidal_charClass (continuous_one_mul_localCharacter_pow v j)).pos gτ ((cuspidal_charClass (continuous_one_mul_localCharacter_pow v j)).gp Gv)
  have E := MeromorphicEq.cancel_right (f := fun _ => c) (g := fun _ => c') (hX.shift Δ) ((H.shift Δ).symm.trans H')
  exact congrFun (E.eq_of_cont continuous_const continuous_const) 0
end InductionLocalClassLemmas
end BaseChangeAndInduction
end
end
section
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
variable {n m N : ℕ} {k k' : Fld} [NumberField k] [NumberField k']
theorem ext_gen {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (ψ : K →+* ℂ) :
    ∃ φ : L →+* ℂ, φ.comp (algebraMap K L) = ψ := by
  let _ := ψ.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[K] ℂ).toRingHom, RingHom.ext fun a => AlgHom.commutes (IsAlgClosed.lift : L →ₐ[K] ℂ) a⟩
theorem ext_emb (h : k ≤ k') (ψ : k →+* ℂ) : ∃ φ : k' →+* ℂ, φ.comp (incl h) = ψ := by
  let _ := (incl h).toAlgebra
  have : IsScalarTower ℚ k k' := IsScalarTower.rat
  have : Module.Finite k k' := Module.Finite.of_restrictScalars_finite ℚ k k'
  exact ext_gen (K := k) (L := k') ψ
variable {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem weakBaseChange_twist_pow (gl : Glob) (p1 : P1) (C : CycExt k k' d s σ η) (hd : d.Prime) (a : CF k) (T : CF k') (ua : a.f.Unitary)
    (uT : T.f.Unitary) (hW : WBC C.le {a} {T}) (j : ℕ) : WBC C.le (twI (η.pow j) {a}) {T} := by
  have uη : UH η := LocalBaseChange₃.isUnitaryHeckeCharacter_of_cyclic C hd.ne_zero
  have uT' : AutomorphicTensorProduct.Unit ({T} : Isob k') := fun _ h => Multiset.mem_singleton.1 h ▸ uT
  have ua' : AutomorphicTensorProduct.Unit ({a} : Isob k) := fun _ h => Multiset.mem_singleton.1 h ▸ ua
  induction j with
  | zero =>
    have : twI (η.pow ((0 : ℕ) : ℤ)) ({a} : Isob k) = {a} := by
      simp only [twI, Multiset.map_singleton]
      rw [Cusp.tw_triv a.f (χ := η.pow ((0 : ℕ) : ℤ)) fun x => by simp [Hecke.pow]]
      rfl
    rwa [this]
  | succ j ih =>
    have uA : AutomorphicTensorProduct.Unit (twI (η.pow j) {a}) := LocalBaseChange₃.unitary_isobaricTwist_of_unitary gl ua' (LocalBaseChange₃.isUnitaryHeckeCharacter_pow uη j)
    have := ((p1 k k' d s σ η C hd _ _ {T} {T} uA uA uT' uT').1 ih).2.1
    have e : (η.pow j).mul η = η.pow ((j + 1 : ℕ) : ℤ) := AutomorphicRepresentationsGL.Hecke.ext' fun x => by
      simp [Hecke.pow, Hecke.mul, zpow_add_one₀]
    rwa [CuspFormLocalComponents₂.isobaricTwist_isobaricTwist, e] at this
theorem same_all [Fact AutomorphicRepresentationsGL.CharCusp] (Ar : Arch) (gl : Glob) (p1 : P1) [IsCMField k] [IsCMField k'] (C : CycExt k k' d s σ η)
    (hd : d.Prime) (τ τ' : Cusp k (Fin N)) (Tk Tk' : Cusp k' (Fin N)) (hN : 0 < N) (uτ : τ.Unitary) (uτ' : τ'.Unitary)
    (uT : Tk.Unitary) (uT' : Tk'.Unitary) (hW : WBC C.le {cf τ hN} {cf Tk hN}) (hW' : WBC C.le {cf τ' hN} {cf Tk' hN})
    (S : RankinSelbergTheory.SameInf τ τ') : RankinSelbergTheory.SameInf Tk Tk' ∧ ∀ j : ℕ, RankinSelbergTheory.SameInf (τ.tw (η.pow j)) (τ'.tw (η.pow j)) := by
  have uη : UH η := LocalBaseChange₃.isUnitaryHeckeCharacter_of_cyclic C hd.ne_zero
  have us : ∀ {K : Fld} [NumberField K] {π : Cusp K (Fin N)}, π.Unitary → AutomorphicTensorProduct.Unit ({cf π hN} : Isob K) :=
    fun u _ h => Multiset.mem_singleton.1 h ▸ u
  have pτ : ∀ φ, τ.parameterAtEmbedding φ = τ'.parameterAtEmbedding φ := ((Ar.1 k N τ τ' hN uτ uτ').1).2 S
  have tk : ∀ (π : Cusp k (Fin N)) (T : Cusp k' (Fin N)), π.Unitary → T.Unitary → WBC C.le {cf π hN} {cf T hN} →
      ∀ φ : k' →+* ℂ, T.parameterAtEmbedding φ = π.parameterAtEmbedding (φ.comp (incl C.le)) := fun π T u u' W φ => by
    have := Ar.2 k k' d s σ η C hd inferInstance {cf π hN} {cf T hN} (us u) (us u') W φ
    simpa [pE] using this
  refine ⟨(Ar.1 k' N Tk Tk' hN uT uT').1.1 fun φ => by rw [tk τ Tk uτ uT hW, tk τ' Tk' uτ' uT' hW', pτ], fun j => ?_⟩
  have hj : (η.pow j).cusp.Unitary := (Hecke.unitary_iff _).2 (LocalBaseChange₃.isUnitaryHeckeCharacter_pow uη j)
  have W : ∀ (π : Cusp k (Fin N)) (T : Cusp k' (Fin N)), π.Unitary → T.Unitary → WBC C.le {cf π hN} {cf T hN} →
      WBC C.le {cf (π.tw (η.pow j)) hN} {cf T hN} := fun π T u u' W => by
    simpa [twI] using weakBaseChange_twist_pow gl p1 C hd (cf π hN) (cf T hN) u u' W j
  have u1 := uτ.tw hj
  have u2 := uτ'.tw hj
  refine (Ar.1 k N _ _ hN u1 u2).1.1 fun ψ => ?_
  obtain ⟨φ, rfl⟩ := ext_emb C.le ψ
  rw [← tk _ Tk u1 uT (W τ Tk uτ uT hW), ← tk _ Tk' u2 uT' (W τ' Tk' uτ' uT' hW'), tk τ Tk uτ uT hW, tk τ' Tk' uτ' uT' hW', pτ]
def ArchimedeanGammaIdentity₂ (C : CycExt k k' d s σ η) (τ : Cusp k (Fin N)) (Tk : Cusp k' (Fin N)) (c : ℂ) [Fact AutomorphicRepresentationsGL.CharCusp] : Prop :=
  ∀ (x y : ℂ → ℂ) (x' y' : ℕ → ℂ → ℂ), RankinSelbergTheory.Gam Tk ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (Hecke.one k))) x y →
    (∀ j < d, RankinSelbergTheory.Gam (τ.tw (η.pow j)) ((Hecke.one k).cusp.tw (Hecke.one k)) (x' j) (y' j)) →
    ∀ s, c * x s * ∏ j ∈ Finset.range d, y' j s = (∏ j ∈ Finset.range d, x' j s) * y s
theorem c_prod [Fact AutomorphicRepresentationsGL.CharCusp] (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂) (C : CycExt k k' d s σ η) (hd : d.Prime) (τ τ' : Cusp k (Fin N))
    (Tk Tk' : Cusp k' (Fin N)) (hN : 0 < N) (uτ : τ.Unitary) (uτ' : τ'.Unitary) (uT : Tk.Unitary) (uT' : Tk'.Unitary)
    (S : RankinSelbergTheory.SameInf Tk Tk') (Sj : ∀ j : ℕ, RankinSelbergTheory.SameInf (τ.tw (η.pow j)) (τ'.tw (η.pow j))) {c c' : ℂ}
    (I : ArchimedeanGammaIdentity₂ C τ Tk c) (I' : ArchimedeanGammaIdentity₂ C τ' Tk' c') : c = c' := by
  have uη : UH η := LocalBaseChange₃.isUnitaryHeckeCharacter_of_cyclic C hd.ne_zero
  have u1 : UH (Hecke.one k) := fun a => by simp [Hecke.one]
  have u1' : UH (Hecke.one k') := fun a => by simp [Hecke.one]
  have v1 : (Hecke.one k).cusp.Unitary := (Hecke.unitary_iff _).2 u1
  have v1' : (Hecke.one k').cusp.Unitary := (Hecke.unitary_iff _).2 u1'
  have w0 : ((Hecke.one k).cusp.tw (Hecke.one k)).Unitary := v1.tw v1
  have u2 : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (Hecke.one k)) := SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm C.le u1
  have w1 : ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (Hecke.one k))).Unitary := v1'.tw ((Hecke.unitary_iff _).2 u2)
  obtain ⟨x, y, hxy⟩ := hFE k' N 1 Tk ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (Hecke.one k))) hN one_pos uT w1
  have ex : ∀ j : ℕ, ∃ a b, ∀ π₁ π₁', π₁.Unitary → π₁'.Unitary → RankinSelbergTheory.SameInf (τ.tw (η.pow j)) π₁ →
      RankinSelbergTheory.SameInf ((Hecke.one k).cusp.tw (Hecke.one k)) π₁' → RankinSelbergTheory.Gam π₁ π₁' a b := fun j =>
    hFE k N 1 _ _ hN one_pos (uτ.tw ((Hecke.unitary_iff _).2 (LocalBaseChange₃.isUnitaryHeckeCharacter_pow uη j))) w0
  choose x' y' hj using ex
  have s0 := RankinSelbergTheory.WhittakerModels.same_self ((Hecke.one k).cusp.tw (Hecke.one k))
  have s1 := RankinSelbergTheory.WhittakerModels.same_self ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (Hecke.one k)))
  have G1 := hxy _ _ uT w1 (RankinSelbergTheory.WhittakerModels.same_self _) s1
  have G2 := hxy _ _ uT' w1 S s1
  have Gj : ∀ j : ℕ, RankinSelbergTheory.Gam (τ.tw (η.pow j)) ((Hecke.one k).cusp.tw (Hecke.one k)) (x' j) (y' j) := fun j =>
    hj j _ _ (uτ.tw ((Hecke.unitary_iff _).2 (LocalBaseChange₃.isUnitaryHeckeCharacter_pow uη j))) w0 (RankinSelbergTheory.WhittakerModels.same_self _) s0
  have Gj' : ∀ j : ℕ, RankinSelbergTheory.Gam (τ'.tw (η.pow j)) ((Hecke.one k).cusp.tw (Hecke.one k)) (x' j) (y' j) := fun j =>
    hj j _ _ (uτ'.tw ((Hecke.unitary_iff _).2 (LocalBaseChange₃.isUnitaryHeckeCharacter_pow uη j))) w0 (Sj j) s0
  have E := I x y x' y' G1 fun j _ => Gj j
  have E' := I' x y x' y' G2 fun j _ => Gj' j
  have mer : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → f ≠ 0 → IsMeromorphicNowhereLocallyZero f := fun df f0 => by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 f0
    exact isMeromorphicNowhereLocallyZero_of_entire df hz
  have M : IsMeromorphicNowhereLocallyZero fun s => x s * ∏ j ∈ Finset.range d, y' j s :=
    (mer G1.1 G1.2.2.1).mul (IsMeromorphicNowhereLocallyZero.prod _ fun j _ => mer (Gj j).2.1 (Gj j).2.2.2.1)
  obtain ⟨s₀, h₀⟩ := (ev_cod.1 M.ne 0).exists
  have e := (E s₀).trans (E' s₀).symm
  rw [mul_assoc, mul_assoc] at e
  exact mul_right_cancel₀ h₀ e
theorem fp_split' {f : AutomorphicTensorProduct.Pl k → ℂ} (hf : ∀ᶠ v in cofinite, f v = 1) (S : Finset (AutomorphicTensorProduct.Pl k)) :
    ∏ᶠ v, f v = (∏ᶠ v : {v // v ∉ S}, f v) * ∏ v ∈ S, f v := by
  have fin : {v | ¬ f v = 1}.Finite := Filter.eventually_cofinite.1 hf
  set B := fin.toFinset ∪ S with hB
  have hS : S ⊆ B := Finset.subset_union_right
  rw [finprod_eq_prod_of_mulSupport_subset (s := B) f, Ai.fpS f B, Finset.prod_sdiff hS]
  · intro v h1 _
    by_contra h
    exact h1 (Finset.mem_union_left _ (fin.mem_toFinset.2 h))
  · intro v hv
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (fin.mem_toFinset.2 hv))
end InductionLocalClassLemmas
end BaseChangeAndInduction
end
end
