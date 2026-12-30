import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NonInvariantTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Unitarity
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.FunctionalEquation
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
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem cpow_pow_q {q : ℝ} (hq : 0 < q) (f : ℕ) (z : ℂ) : ((q : ℂ) ^ (-z)) ^ f = ((q ^ f : ℝ) : ℂ) ^ (-z) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← Complex.cpow_nat_mul, Complex.cpow_def_of_ne_zero hq', Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos hq f).ne')]
  have hl : Complex.log (((q ^ f : ℝ)) : ℂ) = f * Complex.log q := by
    rw [← Complex.ofReal_log (by positivity), Real.log_pow, Complex.ofReal_mul, Complex.ofReal_log hq.le]
    push_cast; ring
  rw [hl]; ring_nf

theorem bind_support_map_unramifiedChar {x : Pt} (Z : Multiset ℂ) : (Z.map fun z => ch (nu x z)).bind supp = Z.map fun z => ch (nu x z) := by
  rw [Multiset.bind_map]
  conv_rhs => rw [← Multiset.bind_singleton Z (fun z => ch (nu x z))]
  exact Multiset.bind_congr fun z _ => (cuspidal_charClass (nu_cont z)).supp
theorem qv_ptV_v_eq_qv {K : Fld} [NumberField K] (w : AutomorphicTensorProduct.Pl K) : SymplecticTransfer.qv (ptV K w).v = SymplecticTransfer.qv w := rfl

theorem satake_and_support_eq_formUnramifiedExponents (hG : Glob) (A' : Isob k') (w : AutomorphicTensorProduct.Pl k') (hs : SphI A' w) :
    satI A' w = (A'.bind fun π => Zs π w).map (fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)) ∧
    isobaricSupport A' w = (A'.bind fun π => Zs π w).map (fun z => ch (nu _ z)) := by
  constructor
  · rw [satI, Multiset.map_bind]
    exact Multiset.bind_congr fun π hπ => (formUnramifiedExponents_spec hG π w (hs π hπ)).1
  · rw [isobaricSupport, Multiset.map_bind]
    exact Multiset.bind_congr fun π hπ => (formUnramifiedExponents_spec hG π w (hs π hπ)).2

variable {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k} {n : ℕ}
theorem weakBaseChange_of_converse₂ (hG : Glob) (h : k ≤ k') (a : CF k) {S' : Finset (AutomorphicTensorProduct.Pl k')} (φ : CD S' n)
    (hD : ∀ w, φ.D w = BaseChangeLocalDatum h a w) (A' : Isob k') (hc : φ.Concl A') : WBC h {a} A' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := hG k a.rk a.f (Classical.arbitrary _) a.2
  filter_upwards [eventually_placeUnder (h := h) hev, S'.finite_toSet.eventually_cofinite_notMem] with w hsph hwS
  obtain ⟨h1, h2, -⟩ := hc w hwS
  have hDw : φ.D w = (Zs a (und h w)).map (fun z => ch (nu _ z)) := by rw [hD, BaseChangeLocalDatum, if_pos hsph]
  rw [hDw] at h1 h2
  have hsI : SphI A' w := h2 fun c hc => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hc
    exact ⟨z, rfl⟩
  obtain ⟨e1, e2⟩ := satake_and_support_eq_formUnramifiedExponents hG A' w hsI
  rw [bind_support_map_unramifiedChar, e2] at h1
  have e3 := CuspFormLocalComponents₂.map_qPow_eq_of_map_charClass_eq h1
  rw [qv_ptV_v_eq_qv] at e3
  have e4 : satI {a} (und h w) = sat (a.f.loc (und h w)) := by simp [satI]
  rw [e1, e3, e4, (formUnramifiedExponents_spec hG a _ hsph).1, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [cpow_pow_q (SymplecticTransfer.residueCard_pos₃ _), ← qv_eq_qv_placeUnder_pow_residueDegree]

theorem exactBaseChange_of_converse (hG : Glob) (h : k ≤ k') (a : CF k) {S' : Finset (AutomorphicTensorProduct.Pl k')} (φ : CD S' n)
    (hD : ∀ w, φ.D w = BaseChangeLocalDatum h a w) (A' : Isob k') (hc : φ.Concl A')
    (hsp : ∀ v w e, IsSplitCompletionIso (incl h) v w e → fd h w = 1 ∧ w ∉ S') : IsExactAtSplitPlaces h {a} A' := by
  intro v w e hs
  have hv := placeUnder_eq_of_splE hs
  subst hv
  obtain ⟨hf, hwS⟩ := hsp _ w e hs
  have hT : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e.symm := (splE_incl hs hf).symm
  obtain ⟨-, -, -, hdm, -⟩ := hG k a.rk a.f (und h w) a.2
  have p0 : 0 < dm (localComponentClass a.f (und h w)) := by rw [hdm]; exact a.2
  obtain ⟨h1, -, -⟩ := hc w hwS
  rw [h1, hD, isobaricSupport_singleton₄]
  unfold BaseChangeLocalDatum
  split_ifs with hsph hh
  · rw [bind_support_map_unramifiedChar, (formUnramifiedExponents_spec hG a _ hsph).2, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    show ch (nu _ z) = pull e.symm.toRingHom (ch (nu _ z))
    rw [pull_character_class, nu_pull hT]
  · have he : hh.choose = e := RingEquiv.toRingHom_injective (WeilDeligneTheory.F.Ex.uniq hh.choose_spec hs)
    rw [he, Multiset.singleton_bind, supp_pull hT p0]
  · exact absurd ⟨e, hs⟩ hh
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

def dat (hG : Glob) (hE : LocalExponentBounds) (P : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (a : CF k) (ha : a.f.Unitary)
    (S' : Finset (AutomorphicTensorProduct.Pl k')) (hS' : ∀ w ∉ S', (a.f.loc (und C.le w)).Sph ∨ SplitIn C.le (und C.le w)) : CD S' a.rk where
  D := BaseChangeLocalDatum C.le a
  gen := fun w hw => baseChangeLocalDatum_generic_and_rank hG P C hd a w (hS' w hw)
  unr := baseChangeLocalDatum_eventually_unramified hG hE C.le a ha

theorem hasBaseChange_of_nice [IsCMField k'] (hC : ConverseTheoremClassForm) (hG : Glob) (hE : LocalExponentBounds) (hU : WeakLiftUnitarity) (hBd : BdEx) (P : AutomorphicTensorProduct.Places)
    (C : CycExt k k' d s σ η) (hd : d.Prime) (hu' : IsUnramifiedCMField k')
    (hSp : ∀ v w e, IsSplitCompletionIso (incl C.le) v w e → SplitIn C.le v) (a : CF k) (ha : a.f.Unitary)
    {m : ℕ} (hp : (2 * m + 1).Prime) (hn : a.rk ≤ m) (T : Types k' (2 * m + 1)) (Sk : Finset (AutomorphicTensorProduct.Pl k))
    (hS : ∀ w, w ∈ T.S ↔ und C.le w ∈ Sk) (hns : ∀ u ∈ Sk, ¬ SplitIn C.le u)
    (hbad : ∀ u, ¬ SplitIn C.le u → ¬ (a.f.loc u).Sph → u ∈ Sk)
    (hNice : ∀ (l : ArithProgressionWeights k') (hS' : ∀ w ∉ T.S, (a.f.loc (und C.le w)).Sph ∨ SplitIn C.le (und C.le w)),
      IsNiceConverseDatum T l (dat hG hE P C hd a ha T.S hS') 3) : HasBaseChange C.le {a} := by
  have hS' : ∀ w ∉ T.S, (a.f.loc (und C.le w)).Sph ∨ SplitIn C.le (und C.le w) := fun w hw => by
    by_contra h'
    push Not at h'
    exact hw ((hS w).2 (hbad _ h'.2 h'.1))
  set φ := dat hG hE P C hd a ha T.S hS'
  obtain ⟨b, hb⟩ := hBd k' T.S a.rk φ
  obtain ⟨κ0, hκ⟩ := hC k' m a.rk T b 3 hu' a.2 hn hp
  let l : ArithProgressionWeights k' := { c := fun _ => 0, st := fun _ => κ0, c_conj := fun _ => by simp, st_conj := fun _ => rfl }
  obtain ⟨A', -, hc⟩ := hκ l (fun _ => le_rfl) φ hb (hNice l hS')
  have hw : WBC C.le {a} A' := weakBaseChange_of_converse₂ hG C.le a φ (fun _ => rfl) A' hc
  have hua : AutomorphicTensorProduct.Unit ({a} : Isob k) := fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact ha
  refine ⟨A', (hU k k' d s σ η C hd {a} A').1 hua hw, hw, exactBaseChange_of_converse hG C.le a φ (fun _ => rfl) A' hc ?_⟩
  intro v w e hs
  have hv := hSp v w e hs
  have hwv := placeUnder_eq_of_splE hs
  refine ⟨fd_split P C hd hwv hv, fun hwS => ?_⟩
  exact hns _ ((hS w).1 hwS) (hwv ▸ hv)
end CyclicBaseChange₃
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
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CyclicBaseChange₃
def LocIdS : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' d s σ η), d.Prime → ∀ (τ : CF k') (Sg a : CF k), τ.f.Unitary → Sg.f.Unitary → a.f.Unitary →
  IsWeakAutomorphicInduction C.le {τ} {Sg} → ExactInductionAtSplit C.le {τ} {Sg} → ∀ u, SplitIn C.le u →
  ∀ (P Pd : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → Polynomial ℂ) (ε : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → ℂ → ℂ)
    (PK PdK : Polynomial ℂ) (εK : ℂ → ℂ),
  (∀ w ∈ ov C.le u, ∀ c ∈ BaseChangeLocalDatum C.le a w, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.f.loc w) c.out.2 (ψv w) (P w c) (Pd w c) (ε w c)) →
  AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (Sg.f.loc u) (a.f.loc u) (ψv u) PK PdK εK → ∀ z,
    ∏ w ∈ ov C.le u, ((BaseChangeLocalDatum C.le a w).map fun c => evq w (P w c) z).prod = evq u PK z ∧
    ∏ w ∈ ov C.le u, ((BaseChangeLocalDatum C.le a w).map fun c => evq w (Pd w c) z).prod = evq u PdK z ∧
    ∏ w ∈ ov C.le u, ((BaseChangeLocalDatum C.le a w).map fun c => ε w c z).prod = εK z
def LocIdN : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' d s σ η), d.Prime → ∀ (τ : CF k') (Sg a : CF k), τ.f.Unitary → Sg.f.Unitary → a.f.Unitary →
  ∀ u w, ov C.le u = {w} → (a.f.loc u).Sph → ∀ c : ℂ,
  (∀ χ : Chr (ptV k u), Continuous χ → MeromorphicEq (fun z => gam (localComponentClass τ.f w) (ch (cN C.le w χ)) (ψv w) z)
     fun z => c * gam (localComponentClass Sg.f u) (ch χ) (ψv u) z) →
  ∀ (P Pd : Cl (ptV k' w) → Polynomial ℂ) (ε : Cl (ptV k' w) → ℂ → ℂ) (PK PdK : Polynomial ℂ) (εK : ℂ → ℂ),
  (∀ c' ∈ BaseChangeLocalDatum C.le a w, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.f.loc w) c'.out.2 (ψv w) (P c') (Pd c') (ε c')) →
  AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (Sg.f.loc u) (a.f.loc u) (ψv u) PK PdK εK → ∀ z,
    ((BaseChangeLocalDatum C.le a w).map fun c' => evq w (P c') z).prod = evq u PK z ∧
    ((BaseChangeLocalDatum C.le a w).map fun c' => evq w (Pd c') z).prod = evq u PdK z ∧
    ((BaseChangeLocalDatum C.le a w).map fun c' => ε c' z).prod = c ^ a.rk * εK z
def DatumEulerProductMultipliable : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k') (a : CF k) (τ : CF k'),
  a.f.Unitary → τ.f.Unitary → ∀ (S' : Finset (AutomorphicTensorProduct.Pl k')) (φ : CD S' a.rk), (∀ w, φ.D w = BaseChangeLocalDatum h a w) →
  ∀ P Pd ε, φ.LE τ.f P Pd ε → (∀ s : ℂ, 3 ≤ s.re → Multipliable (Ai.TwistedLocalLFactor φ P s) ∧ Multipliable (Ai.TwistedLocalLFactor φ Pd s)) ∧
    {w | ∃ t, ((φ.D w).map fun c => ε w c t).prod ≠ 1}.Finite
def InductionSameInfiniteComponents : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (d : ℕ) (s : G)
  (σ : k' ≃+* k') (η : Hecke k) (C : CycExt k k' d s σ η), d.Prime → ∀ (n N' : ℕ) (hn : 0 < n) (hN' : 0 < N')
  (τ τ₀ : Cusp k' (Fin n)) (Sg Sg₀ : Cusp k (Fin N')), τ.Unitary → τ₀.Unitary → Sg.Unitary → Sg₀.Unitary →
  IsWeakAutomorphicInduction C.le {cf τ hn} {cf Sg hN'} → IsWeakAutomorphicInduction C.le {cf τ₀ hn} {cf Sg₀ hN'} → RankinSelbergTheory.SameInf τ τ₀ → RankinSelbergTheory.SameInf Sg Sg₀
def InductionConjSelfDual : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (d : ℕ) (s : G)
  (σ : k' ≃+* k') (η : Hecke k) (C : CycExt k k' d s σ η), d.Prime → ∀ (τ : CF k') (Sg : CF k), τ.f.Unitary →
  Sg.f.Unitary → IsWeakAutomorphicInduction C.le {τ} {Sg} → τ.f.cj (IsCMField.complexConj k').toRingEquiv = τ.f.dual →
  Sg.f.cj (IsCMField.complexConj k).toRingEquiv = Sg.f.dual
def ConstSplit : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' d s σ η), d.Prime → ∀ (τ : CF k') (Sg : CF k), τ.f.Unitary → Sg.f.Unitary →
  IsWeakAutomorphicInduction C.le {τ} {Sg} → ExactInductionAtSplit C.le {τ} {Sg} → ∀ (v : AutomorphicTensorProduct.Pl k) (c : ℂ), SplitIn C.le v →
  (∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (fun z => ∏ w ∈ ov C.le v, gam (localComponentClass τ.f w) (ch (cN C.le w χ)) (ψv w) z)
    fun z => c * gam (localComponentClass Sg.f v) (ch χ) (ψv v) z) → c = 1
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
