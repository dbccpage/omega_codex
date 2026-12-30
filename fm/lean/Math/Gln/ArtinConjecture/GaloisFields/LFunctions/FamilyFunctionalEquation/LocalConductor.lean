import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.AdditiveCharacterUnique
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers
def IsDeepConductorDatum (ε : LocalCorrespondence.EpsilonFactorFunction) {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (e : ℕ) : Prop :=
  V.Irr ∧ (∃ z : ℂ, (x.q : ℂ) ^ z ≠ 1 ∧ V.tr * LocalCorrespondence.LF.nrm z = V.tr) ∧ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = n * e ∧
    ∀ (χ : LocalCorrespondence.WD x 1) (T : LocalCorrespondence.WD x (n * 1)), ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε χ ≤ e → V.IsTensorProductWD χ T → ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε T = n * e
def DeepLoc : Prop := FamilyFunctionalEquationHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) (t : Tw.Dat)
  (f : RamanujanSelberg.Form k), Tw.Member e t f → ∀ v ∈ Tw.Sd, ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (φ : ArtinGalois.Par.Fam k),
    LocalCorrespondence.IsLocalLanglandsData a ε r → ArtinGalois.Par.OfForm r f φ → IsDeepConductorDatum ε (φ.fin v) e
def FixLoc : Prop := FamilyFunctionalEquationHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ) (t : Tw.Dat)
  (f : RamanujanSelberg.Form k), Tw.Member e t f → ∀ v ∈ Tw.Sf, ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (φ : ArtinGalois.Par.Fam k),
    LocalCorrespondence.IsLocalLanglandsData a ε r → ArtinGalois.Par.OfForm r f φ → ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin v) ≤ Tw.e₀
end ArtinGaloisProofs.TensorFunctionalEquation

namespace ArtinGaloisProofs.TensorFunctionalEquation
open LocalCorrespondence LocalCorrespondence.LF

section aw
variable {x : LocalCorrespondence.LF} {n m l : ℕ}

theorem conductorExponent_iso {V U : WD x n} (h : V.Iso U) (ε : LocalCorrespondence.EpsilonFactorFunction) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  congr 1
  ext c
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨D, Φ, b, h1, h2, h3⟩
    exact ⟨D, Φ, b, h1, h2, fun s => by rw [← iso_eps h]; exact h3 s⟩
  · rintro ⟨D, Φ, b, h1, h2, h3⟩
    exact ⟨D, Φ, b, h1, h2, fun s => by rw [iso_eps h]; exact h3 s⟩

theorem conductorExponent_cast {n' : ℕ} (h : n = n') (V : WD x n) (ε : LocalCorrespondence.EpsilonFactorFunction) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (h ▸ V : WD x n') = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V := by
  subst h; rfl

theorem isCond_uniq {V : WD x n} {f f' : ℕ} (h : WeilDeligneDictionary.IsCond V f) (h' : WeilDeligneDictionary.IsCond V f') : f = f' := by
  obtain ⟨⟨L, hL⟩, h1⟩ := h
  have e1 := h1 L hL
  have e2 := h'.2 L hL
  exact_mod_cast e1.symm.trans e2

theorem aW_eq_of_isL₂ (hAw : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent) {a a' : LocalCorrespondence.ArtinMapFamily} {ε ε' : LocalCorrespondence.EpsilonFactorFunction} {r r' : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hL' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') (V : WD x n) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε' V :=
  (hAw a ε r hL x n V).2.symm.trans (hAw a' ε' r' hL' x n V).2

theorem aW_eq_zero_of_unramified (hAw : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent) (hCZ : WeilDeligneDictionary.CondZero) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (V : WD x n) (hV : V.Unr) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = 0 :=
  isCond_uniq (hAw a ε r hL x n V).1 ((hCZ x n V).2 hV)

theorem tensorConductorInequality' (hCT : ArtinGalois.AutomorphicAnalyticInputs.TensorConductorInequality) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (V : WD x n) (V' : WD x m) (U : WD x l) (h : V.IsTensorProductWD V' U) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U ≤ m * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V + n * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V' ∧
      (V.Unr → ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U = n * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V') := by
  have hl : l = n * m := h.1
  subst hl
  have := hCT a ε r hL x n m V V' U h
  exact ⟨this.1, this.2.2⟩

theorem condDeep' (hCD : ArtinGalois.AutomorphicAnalyticInputs.CondDeep) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (e : ℕ) (V : WD x n) (V' : WD x m) (U : WD x l) (hn : n.Prime) (hm : m < n) (he : 2 ≤ e)
    (hV : ArtinGaloisProofs.TensorFunctionalEquation.IsDeepConductorDatum ε V e) (h : V.IsTensorProductWD V' U) : n * m * e ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε U := by
  have hl : l = n * m := h.1
  subst hl
  exact (hCD a ε r hL x n m e V V' U hn hm he hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 h).1
end aw

theorem place_ne (k : Type) [Field k] [NumberField k] : Nonempty (RamanujanSelberg.Pl k) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 k)
  have hb : M ≠ ⊥ := fun h => by
    have := RingOfIntegers.not_isField k
    exact this (Ring.isField_iff_maximal_bot.2 (h ▸ hM))
  exact ⟨⟨M, hM.isPrime, hb⟩⟩

theorem condLoc_of (hD : ArtinGaloisProofs.TensorFunctionalEquation.DeepLoc) (hF : ArtinGaloisProofs.TensorFunctionalEquation.FixLoc) : ArtinGaloisProofs.TensorFunctionalEquation.CondLoc := by
  intro hP
  unfold ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π hNn hr
  have hllc : LocalCorrespondence.LLC := hP.1.llc
  have hAw : ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCZ : WeilDeligneDictionary.CondZero := hP.2.2.2.2.2.2.2.2.1.1
  obtain ⟨a0, ε0, r0, hL0⟩ := hllc.2.2.1
  have hops := ArtinGalois.EN.nOpsEx_holds hllc a0 ε0 r0 hL0 k k
  obtain ⟨ψ0, hψ00⟩ := (hP.1.comp a0 ε0 r0 hL0 k (ArtinGalois.Par.single π.out.1) (fun _ => π.out.2.1)).1
  have hψ0 : ArtinGalois.Par.OfForm r0 π.out.1 ψ0 := (hops.2.2.2.2.2 _ ψ0).1 hψ00
  set R := (ArtinGalois.PW.base T).rank π with hR
  let A : RamanujanSelberg.Pl k → ℕ := fun v => (if v ∈ Tw.Sf then R * Tw.e₀ else 0) + Tw.N * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε0 (ψ0.fin v)
  have hAfin : {v | A v ≠ 0}.Finite := by
    have h1 : {v | ¬ (ψ0.fin v).Unr}.Finite := Filter.eventually_cofinite.1 ψ0.unr
    refine ((Finset.finite_toSet Tw.Sf).union h1).subset fun v hv => ?_
    by_contra hc
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_setOf_eq, not_or, not_not] at hc
    apply hv
    simp only [A, if_neg hc.1, aW_eq_zero_of_unramified hAw hCZ hL0 _ hc.2]
    simp
  refine ⟨A, hAfin, fun i t f ht hm a ε r φ ψ η hL hφ hψ hT => ?_⟩
  obtain ⟨vd, hvd⟩ := Tw.ne
  have hfN : f.n = Tw.N := hm.1.1
  obtain ⟨hφn, -⟩ := id hφ
  obtain ⟨hψn, -⟩ := id hψ
  have hηn : η.n = φ.n * ψ.n := (hT.1 vd).1
  have hφN : φ.n = Tw.N := hφn.symm.trans hfN
  have hψR : ψ.n = R := hψn.symm
  refine ⟨by rw [hηn, hφN, hψR], fun v => ?_⟩
  have hψv : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ψ.fin v) = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε0 (ψ0.fin v) := by
    obtain ⟨e1, i1⟩ := par_iso hP.1 hllc hL hL0 π.out.1 π.out.2.1 hψ hψ0 v
    rw [← conductorExponent_cast e1 (ψ.fin v) ε, conductorExponent_iso i1, aW_eq_of_isL₂ hAw hL hL0]
  have hten := tensorConductorInequality' hP.2.2.2.1 hL (φ.fin v) (ψ.fin v) (η.fin v) (hT.1 v)
  have hNP := hP.2.2.2.2.2.2.2.2.2.2.1
  by_cases hd : v ∈ Tw.Sd
  · have hok := hD hP k Tw i.1 t f hm v hd a ε r φ hL hφ
    have hfS : v ∉ Tw.Sf := Finset.disjoint_left.1 Tw.disj hd
    have he2 : 2 ≤ i.1 := (hm.2.2.2.1 v hd).1
    have hprime : φ.n.Prime := hφN ▸ Tw.prime
    have hlt : ψ.n < φ.n := by rw [hφN, hψR]; exact hr
    have hlow := condDeep' hP.2.2.2.2.1 hL i.1 (φ.fin v) (ψ.fin v) (η.fin v) hprime hlt he2 hok (hT.1 v)
    refine ⟨fun _ => by rw [hφN, hψR] at hlow; exact hlow, ?_⟩
    have h1 := hten.1
    rw [hok.2.2.1, hψv, hφN, hψR] at h1
    simp only [A, if_pos hd, if_neg hfS, zero_add]
    calc ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) ≤ R * (Tw.N * i.1) + Tw.N * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε0 (ψ0.fin v) := h1
      _ = Tw.N * R * i.1 + Tw.N * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε0 (ψ0.fin v) := by ring
  · refine ⟨fun h => absurd h hd, ?_⟩
    simp only [A, if_neg hd, zero_add]
    by_cases hf' : v ∈ Tw.Sf
    · have hfix := hF hP k Tw i.1 t f hm v hf' a ε r φ hL hφ
      have h1 := hten.1
      rw [hψv] at h1
      set X := ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin v) with hX
      rw [hφN, hψR] at h1
      rw [if_pos hf']
      calc ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) ≤ R * X + Tw.N * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε0 (ψ0.fin v) := h1
        _ ≤ R * Tw.e₀ + Tw.N * ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε0 (ψ0.fin v) := by gcongr
    · have hvS : v ∉ Tw.S := by simp [ArtinGalois.FieldTowers.Tower.S, hd, hf']
      have hunr := ((hNP a ε r hL k f φ hφ).2.1 v (t ⟨v, hvS⟩) (hm.2.2.1 ⟨v, hvS⟩)).1
      have h2 := hten.2 hunr
      rw [hψv, hφN] at h2
      rw [if_neg hf', zero_add, h2]

end ArtinGaloisProofs.TensorFunctionalEquation
