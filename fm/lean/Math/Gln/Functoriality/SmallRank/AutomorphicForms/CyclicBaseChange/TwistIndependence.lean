import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NonSplitTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.RankinSelbergPair
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Niceness
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
namespace CyclicBaseChange₃
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k} {N N' : ℕ}

def TrivialCharacterArchIdentity [Fact AutomorphicRepresentationsGL.CharCusp] (C : CycExt k k' d s σ η) (τ : Cusp k' (Fin N)) (Sg : CF k) (c : ℂ) : Prop :=
  ∀ (x y : ℂ → ℂ) (x' y' : CF k → ℂ → ℂ), RankinSelbergTheory.Gam τ ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (Hecke.one k))) x y →
    (∀ π ∈ ({Sg} : Isob k), RankinSelbergTheory.Gam π.f ((Hecke.one k).cusp.tw (Hecke.one k)) (x' π) (y' π)) →
    ∀ s, c * x s * (({Sg} : Isob k).map fun π => y' π s).prod = (({Sg} : Isob k).map fun π => x' π s).prod * y s

theorem archConstant_eq_of_sameInf [Fact AutomorphicRepresentationsGL.CharCusp] (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂) (C : CycExt k k' d s σ η) (τ τ' : Cusp k' (Fin N))
    (Sg Sg' : Cusp k (Fin N')) (hN : 0 < N) (hN' : 0 < N') (uτ : τ.Unitary) (uτ' : τ'.Unitary) (uS : Sg.Unitary)
    (uS' : Sg'.Unitary) (S : RankinSelbergTheory.SameInf τ τ') (S' : RankinSelbergTheory.SameInf Sg Sg') {c c' : ℂ}
    (I : TrivialCharacterArchIdentity C τ (cf Sg hN') c) (I' : TrivialCharacterArchIdentity C τ' (cf Sg' hN') c') : c = c' := by
  have u1 : UH (Hecke.one k) := fun a => by simp [Hecke.one]
  have u1' : UH (Hecke.one k') := fun a => by simp [Hecke.one]
  have v1 : (Hecke.one k).cusp.Unitary := (Hecke.unitary_iff _).2 u1
  have v1' : (Hecke.one k').cusp.Unitary := (Hecke.unitary_iff _).2 u1'
  have w0 : ((Hecke.one k).cusp.tw (Hecke.one k)).Unitary := v1.tw v1
  have u2 : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (Hecke.one k)) := SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm C.le u1
  have w1 : ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (Hecke.one k))).Unitary := v1'.tw ((Hecke.unitary_iff _).2 u2)
  obtain ⟨x, y, hxy⟩ := hFE k' N 1 τ ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (Hecke.one k))) hN one_pos uτ w1
  obtain ⟨x', y', hxy'⟩ := hFE k N' 1 Sg ((Hecke.one k).cusp.tw (Hecke.one k)) hN' one_pos uS w0
  have s0 := RankinSelbergTheory.WhittakerModels.same_self ((Hecke.one k).cusp.tw (Hecke.one k))
  have s1 := RankinSelbergTheory.WhittakerModels.same_self ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (Hecke.one k)))
  have G1 := hxy _ _ uτ w1 (RankinSelbergTheory.WhittakerModels.same_self _) s1
  have G2 := hxy _ _ uτ' w1 S s1
  have H1 := hxy' _ _ uS w0 (RankinSelbergTheory.WhittakerModels.same_self _) s0
  have H2 := hxy' _ _ uS' w0 S' s0
  have E := I x y (fun _ => x') (fun _ => y') G1 fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact H1
  have E' := I' x y (fun _ => x') (fun _ => y') G2 fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact H2
  simp only [Multiset.map_singleton, Multiset.prod_singleton] at E E'
  have mer : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → f ≠ 0 → IsMeromorphicNowhereLocallyZero f := fun df f0 => by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 f0
    exact isMeromorphicNowhereLocallyZero_of_entire df hz
  have M : IsMeromorphicNowhereLocallyZero fun s => x s * y' s := (mer G1.1 G1.2.2.1).mul (mer H1.2.1 H1.2.2.2.1)
  obtain ⟨s₀, h₀⟩ := (ev_cod.1 M.ne 0).exists
  have e := (E s₀).trans (E' s₀).symm
  rw [mul_assoc, mul_assoc] at e
  exact mul_right_cancel₀ h₀ e
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CyclicBaseChange₃
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem rank_of_isWeakInduction (hWO : WeakLiftFormalProperties) (h : k ≤ k') (τ : CF k') (Sg : CF k) (hW : IsWeakAutomorphicInduction h {τ} {Sg}) :
    Sg.rk = τ.rk * k.relfinrank k' := by
  have e := ((hWO k k' h {Sg} {Sg} {τ} {τ}).1 hW).2.1
  simpa only [rank, Multiset.map_singleton, Multiset.sum_singleton] using e

theorem gam_eq_le (hGL : GammaFactorDependsOnSupports) (hG : Glob) (Sg a : CF k) (u : AutomorphicTensorProduct.Pl k) {P Pd : Polynomial ℂ} {ε : ℂ → ℂ}
    (hl : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (Sg.f.loc u) (a.f.loc u) (ψv u) P Pd ε) :
    gam (localComponentClass Sg.f u) (localComponentClass a.f u) (ψv u) = fun t => ε t * evq u P t / evq u Pd (1 - t) := by
  obtain ⟨g1, gen1, G1, -⟩ := hG k Sg.rk Sg.f u Sg.2
  obtain ⟨g2, gen2, -⟩ := hG k a.rk a.f u a.2
  obtain ⟨h1, h2, -⟩ := hGL (ptV k u) Sg.rk a.rk (Sg.f.loc u) (a.f.loc u) (ψv u) Sg.2 a.2 G1 g1 g2 gen1 gen2
  rw [h2]
  funext t
  exact h1 P Pd ε hl t
theorem nice_all [Fact AutomorphicRepresentationsGL.CharCusp] [IsCMField k] [IsCMField k'] (hG : Glob) (hE : LocalExponentBounds) (hL : WeakLiftNonSplitProperties) (hTw : TwistComponentsAgree)
    (hWO : WeakLiftFormalProperties) (hCD : InductionConjSelfDual) (hSI : InductionSameInfiniteComponents) (hFE : RankinSelbergTheory.GlobalFunctionalEquation₂) (hSh : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hEnt : RankinSelbergTheory.Ent)
    (hNZ : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (hGL : GammaFactorDependsOnSupports) (hDL : DivLoc) (hLS : LocIdS) (hLN : LocIdN) (hMD : DatumEulerProductMultipliable) (hCS : ConstSplit)
    (hg1 : G1I) (C : CycExt k k' d s σ η) (hd : d.Prime) (a : CF k) (ha : a.f.Unitary) {m : ℕ} (hn : a.rk ≤ m)
    (St : Setup C a (2 * m + 1)) (hAI : ∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b}) (l : ArithProgressionWeights k')
    (hS' : ∀ w ∉ St.T.S, (a.f.loc (und C.le w)).Sph ∨ SplitIn C.le (und C.le w)) :
    IsNiceConverseDatum St.T l (dat hG hE AutomorphicTensorProduct.places C hd a ha St.T.S hS') 3 := by
  have hN : 0 < 2 * m + 1 := by omega
  by_cases hex : ∃ τ z, TwZ St.T l τ z
  swap
  · exact ⟨fun _ => 1, fun _ => 0, fun τ z hz => absurd ⟨τ, z, hz⟩ hex⟩
  obtain ⟨τ₀, z₀, hz₀⟩ := hex
  obtain ⟨Sg₀, hS₀, hW₀, -, hd₀⟩ := sig_ex hG hL hTw hWO hCD C hd a St hAI hz₀
  obtain ⟨aa, bb, hab⟩ := hFE k Sg₀.rk a.rk Sg₀.f a.f Sg₀.2 a.2 hS₀ ha
  have sameA : RankinSelbergTheory.SameInf a.f a.f := RankinSelbergTheory.WhittakerModels.same_self _
  have G0 : RankinSelbergTheory.Gam Sg₀.f a.f aa bb := hab _ _ hS₀ ha (RankinSelbergTheory.WhittakerModels.same_self _) sameA
  obtain ⟨g, hg⟩ := gam_S_twist hG hL hDL hTw C hd a hn St hz₀ Sg₀ hS₀ hW₀ hd₀
  obtain ⟨cG₀, hyp375, hyp371, hc0E, hc0I⟩ := hg1 k k' d s σ η C hd (cf τ₀ hN) {Sg₀} hz₀.1 (unit_single hS₀) hW₀
  have hc0f : {v | cG₀ v ≠ 1}.Finite := Filter.eventually_cofinite.1 hyp371
  set φ := dat hG hE AutomorphicTensorProduct.places C hd a ha St.T.S hS'
  refine nice_baseChange_datum C.le St.T l φ 3 aa bb G0.2.1 G0.2.2.2.1 conjPlace_conjPlace₂ qv_conjPlace_eq St.Sk St.hS St.hSk St.hinj g z₀
    (fun w => gam (localComponentClass Sg₀.f (und C.le w)) (localComponentClass a.f (und C.le w)) (ψv (und C.le w)))
    (∏ᶠ u : {u // u ∉ St.Sk}, cG₀ u ^ a.rk) fun τ z hz => ?_
  obtain ⟨Sg, hSg, hW, hEx, -⟩ := sig_ex hG hL hTw hWO hCD C hd a St hAI hz
  have hrk : Sg.rk = Sg₀.rk := by
    rw [rank_of_isWeakInduction hWO C.le _ Sg hW, rank_of_isWeakInduction hWO C.le _ Sg₀ hW₀]
  obtain ⟨⟨n1, f1⟩, p1⟩ := Sg
  subst hrk
  have sameS : RankinSelbergTheory.SameInf Sg₀.f f1 := hSI k k' d s σ η C hd (2 * m + 1) Sg₀.rk hN Sg₀.2 τ₀ τ Sg₀.f f1 hz₀.1 hz.1 hS₀ hSg
    hW₀ hW (hTw k' m St.T l τ₀ z₀ τ z hz₀ hz).1
  have GS : RankinSelbergTheory.Gam f1 a.f aa bb := hab _ _ hSg ha sameS sameA
  obtain ⟨PK, PdK, εK, J⟩ := Ai.localFactors_ex' hG f1 a.f Sg₀.2 a.2
  have hne : Sg₀.rk ≠ a.rk := by
    have e := rank_of_isWeakInduction hWO C.le _ Sg₀ hW₀
    have hp : 0 < Sg₀.rk := Sg₀.2
    rw [e] at hp
    have hr : 0 < k.relfinrank k' := Nat.pos_of_mul_pos_left hp
    have : 2 * m + 1 ≤ Sg₀.rk := by rw [e]; exact Nat.le_mul_of_pos_right _ hr
    omega
  obtain ⟨fK, fd, F, k1, k2, k3, k4, k5, k6, k7⟩ := Ai.rankinSelberg_pair_functional_equation hG hSh hP hEnt hNZ Sg₀.2 a.2 hne hSg ha GS J
  obtain ⟨cG, hcne, hcae, hcE, hcI⟩ := hg1 k k' d s σ η C hd (cf τ hN) {cf f1 Sg₀.2} hz.1 (unit_single hSg) hW
  have hcf : {v | cG v ≠ 1}.Finite := Filter.eventually_cofinite.1 hcae
  have notS : ∀ u ∉ St.Sk, ∀ w ∈ ov C.le u, w ∉ St.T.S := fun u hu w hw hwS =>
    hu (by rw [← mem_placesOver₆.1 hw]; exact (St.hS w).1 hwS)
  have u1 : UH (Hecke.one k) := fun x => by simp [Hecke.one]
  refine ⟨fK, fd, PK, PdK, εK, F, fun u => cG u ^ a.rk, TwistShift St.T.S1 z z₀, k1, k2, k3,
    fun s hs => ⟨(k4 s (by linarith)).1, (k4 s (by linarith)).2.1, (k4 s (by linarith)).2.2.1,
      fun u _ => (k4 s (by linarith)).2.2.2 u⟩, k5, k6, k7, fun u => pow_ne_zero _ (hcne u),
    hcf.subset fun u hu h => hu (by show cG u ^ a.rk = 1; rw [h, one_pow]), ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro P Pd ε hl
    obtain ⟨hm1, hm2⟩ := hMD k k' C.le a (cf τ hN) ha hz.1 St.T.S φ (fun w => rfl) P Pd ε hl
    refine ⟨hm1, hm2, fun u hu s' => ?_⟩
    by_cases hsp : SplitIn C.le u
    · have hc1 : cG u = 1 := hCS k k' d s σ η C hd (cf τ hN) (cf f1 Sg₀.2) hz.1 hSg hW hEx u (cG u) hsp
        fun χ hχ => by simpa using hcE u χ hχ
      obtain ⟨e1, e2, e3⟩ := hLS k k' d s σ η C hd (cf τ hN) (cf f1 Sg₀.2) a hz.1 hSg ha hW hEx u hsp P Pd ε
        (PK u) (PdK u) (εK u) (fun w hw c hc => hl w (notS u hu w hw) c hc) (J u) s'
      exact ⟨e1, e2, by beta_reduce; rw [hc1, one_pow, one_mul]; exact e3⟩
    · obtain ⟨w, hov⟩ := (not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd u).1 hsp
      have hsph : (a.f.loc u).Sph := by
        by_contra h'; exact hu (St.hbad u hsp h')
      have hwS : w ∉ St.T.S := notS u hu w (by rw [hov]; exact Finset.mem_singleton_self w)
      obtain ⟨e1, e2, e3⟩ := hLN k k' d s σ η C hd (cf τ hN) (cf f1 Sg₀.2) a hz.1 hSg ha u w hov hsph (cG u)
        (fun χ hχ => by
          have := hcE u χ hχ
          simpa only [hov, Finset.prod_singleton, Multiset.map_singleton, Multiset.prod_singleton] using this)
        (P w) (Pd w) (ε w) (PK u) (PdK u) (εK u) (fun c hc => hl w hwS c hc) (J u) s'
      rw [hov, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton]
      exact ⟨e1, e2, e3⟩
  ·
    have h2 : ∏ᶠ v, cG v = ∏ᶠ v, cG₀ v := (archConstant_eq_of_sameInf hFE C τ₀ τ Sg₀.f f1 hN Sg₀.2 hz₀.1 hz.1 hS₀ hSg
      (hTw k' m St.T l τ₀ z₀ τ z hz₀ hz).1 sameS (fun x y x' y' h1 h2 => hc0I (Hecke.one k) x y x' y' u1 h1 h2)
      (fun x y x' y' h1 h2 => hcI (Hecke.one k) x y x' y' u1 h1 h2)).symm
    have h3 : ∀ v ∈ St.Sk, cG v = cG₀ v := fun v hv =>
      cG_eq hG hL hTw C hd St hz hz₀ (cf f1 Sg₀.2) Sg₀ hSg hS₀ hW hW₀ hv (cG v) (cG₀ v)
        (hcE v 1 continuous_const) (hc0E v 1 continuous_const)
    exact const_indep cG cG₀ hcf hc0f St.Sk (fun v _ => hyp375 v) h2 h3 a.rk
  · intro w hw; simp only [TwistShift, if_pos hw]
  · intro w hw; unfold TwistShift; rw [if_neg (St.T.sp w hw), conjPlace_conjPlace₂]
  · intro w hw
    have := hg τ z hz (cf f1 Sg₀.2) hSg hW w hw
    rwa [gam_eq_le hGL hG (cf f1 Sg₀.2) a (und C.le w) (J (und C.le w))] at this
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
