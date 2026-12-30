import Gln.ArtinConjecture.GaloisFields.Assembly.InductionBaseChange.TwistsAndSums
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLanglandsHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedParameterFamily
open ArtinGalois.Par (IsSameParameterFamily OfForm OfSum RepOf)
open AutomorphicRepComparison (FamPar sumParameterFamily famC HasDeterminantExponent)

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K)

theorem rep_ext {n : ℕ} {π π' : AutomorphicRepresentation.Rep K n} (h : π.Cuspidal) (h' : π'.Cuspidal) (e : π.V = π'.V) : π = π' := by
  have hw : π.W = π'.W := h.2.1.trans h'.2.1.symm
  cases π; cases π'; cases e; cases hw; rfl

theorem form_fam {r : LocalCorrespondence.Rec} {g : RamanujanSelberg.Form K} {φ : ArtinGalois.Par.Fam K} (h : OfForm r g φ) :
    ∃ (e : φ.n = g.n) (π : AutomorphicRepresentation.Rep K g.n) (ψ : AutomorphicRepresentation.Fam K φ.n), RepOf g π ∧ IsSameParameterFamily φ ψ ∧ π.Rec r (e ▸ ψ) := by
  obtain ⟨e, π, ψ, h1, h2, h3⟩ := h
  obtain ⟨nφ, fin, re, co, dR, dC, unr⟩ := φ
  change g.n = nφ at e
  subst e
  exact ⟨rfl, π, ψ, h1, h3, h2⟩

theorem src (L : ArtinGalois.AutomorphicParameterComparison.Lent) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {n : ℕ} {π : AutomorphicRepresentation.Rep K n} (hπ : π.Cuspidal) {x : ℝ} (hx : π.HasCentralExponent₃ x) :
    ∃ (g : RamanujanSelberg.Form K), g.n = n ∧ ArtinGalois.Aut.Sph g.φ ∧ ∀ φJ, OfForm r g φJ →
      ∃ (e : φJ.n = n) (ψ : AutomorphicRepresentation.Fam K φJ.n), IsSameParameterFamily φJ ψ ∧ π.Rec r (e ▸ twFam x ψ) := by
  obtain ⟨k, ik, ⟨σ⟩⟩ := L2.models.1 K
  obtain ⟨π', hk⟩ := (L2.liftC a ε r hL k K σ n).1 π hπ
  have hu : (π'.twAbs ((-x : ℝ) : ℂ)).Unitary := (hk.expo x).1 hx
  obtain ⟨ρ, h0⟩ := (L2.liftC a ε r hL k K σ n).2 hπ.1 (π'.twAbs ((-x : ℝ) : ℂ))
  have hρu : ρ.Unitary := h0.uni.2 hu
  obtain ⟨hform, hae, f, hf, hf0, hfs⟩ := ((L.ck.1.2.1 K).1 n ρ h0.cusp hρu)
  obtain ⟨π₂, hc2, -, hs2⟩ := (L.ck.1.2.1 K).2 ⟨n, hπ.1, f, hform f hf hf0⟩
  refine ⟨⟨n, hπ.1, f, hform f hf hf0⟩, rfl, hae.mono fun v ⟨b, hb⟩ => ⟨b, hfs v b hb⟩, fun φJ hJ => ?_⟩
  obtain ⟨e, π₁, ψ, ⟨hc1, -, hs1⟩, hX, hR⟩ := form_fam hJ
  obtain ⟨nφ, fin, re, co, dR, dC, unr⟩ := φJ
  change nφ = n at e
  subst e
  have e2 : ρ = π₂ := rep_ext h0.cusp hc2
    (L.ck.1.2.2.1 K nφ ρ π₂ h0.cusp hc2 (hae.mono fun v ⟨b, hb⟩ => ⟨b, hb, hs2 v b (hfs v b hb)⟩))
  have e1 : π₁ = π₂ := rep_ext hc1 hc2
    (L.ck.1.2.2.1 K nφ π₁ π₂ hc1 hc2 (hs1.mono fun v ⟨b, hb, hb'⟩ => ⟨b, hb', hs2 v b hb⟩))
  subst e1 e2
  refine ⟨rfl, ψ, hX, (hk.rc _).2 ?_⟩
  have := famPar_tw σ L2.auxiliaryHypotheses₃.df ((h0.rc ψ).1 hR) x
  rwa [← AutomorphicRepComparison.J.famC_twAbs L2.auxiliaryHypotheses₃.sch L2.auxiliaryHypotheses₃.df.dim, AutomorphicRepComparison.J.tw_back] at this

theorem nonempty_finite_place₂ (F : Type) [Field F] [NumberField F] : Nonempty (RamanujanSelberg.Pl F) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨I, hI.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField F)⟩⟩

theorem shift_family_sum {r : ℕ} (c : Fin r → TotallyRealAndCMFunctoriality.Fam k) (x : ℝ) :
    AutomorphicRepComparison.J.shFam x (sumParameterFamily c) = sumParameterFamily fun i => AutomorphicRepComparison.J.shFam x (c i) := by
  refine AutomorphicRepComparison.J.fam_ext (fun v => ?_) (fun w => ?_) fun w => ?_
  all_goals simp only [AutomorphicRepComparison.J.shFam, sumParameterFamily, SymmetricPowerDeduction.Loc.shift, AutomorphicRepComparison.J.shRe, AutomorphicRepComparison.J.shCo, AutomorphicRepComparison.J.multiset_map_finset_sum₉]

theorem formal_aut (L : ArtinGalois.AutomorphicParameterComparison.Lent) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {N : ℕ} {ψ : AutomorphicRepresentation.Fam K N} {x : ℝ} (h : AutomorphicRepresentation.Formal r ψ {x}) :
    AutomorphicRepresentation.Automorphic r (fun rec _ _ _ _ => AutomorphicRepresentation.Rep.Rec rec) ψ {x} := by
  obtain ⟨l, m, ρ, y, hI, hy⟩ := h
  obtain ⟨k, ik, ⟨σ⟩⟩ := L2.models.1 K
  have hc : ∀ i, (ρ i).Cuspidal := by
    obtain ⟨φ, hφ, -⟩ := hI.1
    exact fun i => (hφ i).1
  choose π' hk using fun i => (L2.liftC a ε r hL k K σ (m i)).1 (ρ i) (hc i)
  obtain ⟨hN, -⟩ := (L2.liftS a ε r hL k K σ).2.2 N ψ l m ρ π' hk hI.1
  subst hN
  have hA : Antitone y := fun i j _ => le_of_eq ((Set.mem_singleton_iff.1 (hy j)).trans (Set.mem_singleton_iff.1 (hy i)).symm)
  obtain ⟨P, hP, hM⟩ := (L.fn.1.2.2 a ε r hL).2.1 K l m ρ y ψ hI hA
  exact ⟨l, m, ρ, y, rfl, P, hI, hy, hA, hP, hM⟩

theorem tgt (L : ArtinGalois.AutomorphicParameterComparison.Lent) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {S : RamanujanSelberg.RealIsobaricSum K} (hS : S.Unitary) {J : ArtinGalois.Par.Fam K} (hJ : OfSum r S J) {Θ : AutomorphicRepresentation.Fam K J.n} (hX : IsSameParameterFamily J Θ) (x : ℝ) :
    J.n = S.rank ∧ AutomorphicRepresentation.Automorphic r (fun rec _ _ _ _ => AutomorphicRepresentation.Rep.Rec rec) (twFam x Θ) {x} := by
  obtain ⟨θ, hθ, hs, hre, hco⟩ := hJ
  obtain ⟨k, ik, ⟨σ⟩⟩ := L2.models.1 K
  choose e π ψ hπ hψ hR using fun i => form_fam (hθ i)
  choose π' hk using fun i => (L2.liftC a ε r hL k K σ _).1 (π i) (hπ i).1
  have hx : ∀ i, S.x i = 0 := hS
  have hs' : ∀ v, LocalCorrespondence.WD.IsSum (fun i => (θ i).fin v) (fun _ => 0) (J.fin v) := fun v => by
    have := hs v
    simpa [hx] using this
  have hN : J.n = ∑ i, (θ i).n := by
    obtain ⟨v⟩ := nonempty_finite_place₂ K
    have := (hs' v).1
    omega
  refine ⟨hN.trans (Finset.sum_congr rfl fun i _ => e i), formal_aut L L2 hL ?_⟩
  have hc : ∀ i, FamPar σ (ψ i) (famC (π' i)) := fun i => by
    have := ((hk i).rc _).1 (hR i)
    exact cast_par σ (e i) this
  have hP := famPar_tw σ L2.auxiliaryHypotheses₃.df (famPar_sum σ L2.auxiliaryHypotheses₃.df hc hψ hX hs' (fun w hw => by simpa [hx] using hre w hw)
    (fun w hw => by simpa [hx] using hco w hw)) x
  rw [shift_family_sum] at hP
  refine ((L2.liftS a ε r hL k K σ).1 _ J.n {x} ?_).2 _ hP
  refine ⟨S.r, fun i => (S.f i).n, fun i => (π' i).twAbs (x : ℂ), fun _ => x,
    hN.trans (Finset.sum_congr rfl fun i _ => e i), fun i => ⟨(S.f i).pos,
      AutomorphicRepComparison.J.expI_twAbs _ ((hk i).uni.1 (hπ i).2.1) x, rfl⟩, ?_⟩
  simp only [AutomorphicRepComparison.J.famC_twAbs L2.auxiliaryHypotheses₃.sch L2.auxiliaryHypotheses₃.df.dim]

end ArtinGaloisProofs.TwistedParameterFamily
