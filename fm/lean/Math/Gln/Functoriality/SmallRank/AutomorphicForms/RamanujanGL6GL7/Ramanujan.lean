import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.TemperednessLemmas
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
open CuspFormSystem TemperedGLSixSeven
theorem k6 (I : AutomorphicTensorProduct.In) (s : SysEx) (c : AbstractTemperednessRankSix) (bd : CyclicBaseChange.BdDn) (t : CyclicBaseChange.T4S) : K6 := by
  intro k _ tr π r
  refine t k tr π (temperedAE_of_bound_zero I π.2.2 (bd k tr (ofUnitaryCusp π) 0 π.2.2 fun Q A' _ _ uA rA σ m => ?_))
  exact bd6 s c (uA σ m) ((rk_le m).trans (rA.le.trans r))
theorem bd7 {K : Fld} [NumberField K] [IsCMField K] (I : AutomorphicTensorProduct.In) (du : CyclicBaseChange.A.Dua) (s : SysEx) (c7 : AbstractTemperednessRankSeven) {σ : CF K}
    (u : σ.f.Unitary) (r : σ.rk = 7) {B : Isob K} (uB : AutomorphicTensorProduct.Unit B) (c : AutomorphicTensorProduct.Pl K → ℂ)
    (hc : ∀ᶠ w in cofinite, satI B w = {c w} ∧ (satI {σ} w).map (fun z => c w * z⁻¹) = satI {σ} w) : CyclicBaseChange.ExponentBoundAE {σ} 0 := by
  obtain ⟨β, rfl, rβ⟩ := one_form I (hc.mono fun _ h => h.1)
  have ub : β.f.Unitary := uB β (Multiset.mem_singleton_self β)
  let bU : UC K := ⟨β.1, β.2, ub⟩
  let sU : UC K := ⟨σ.1, σ.2, u⟩
  obtain ⟨β', rb, eb, -⟩ := (du K).1 bU
  obtain ⟨ψ, uψ, eψ⟩ := (du K).2.2.2.1 β' (rb.trans rβ)
  obtain ⟨ω, -, eω, -⟩ := (du K).2.1 sU
  obtain ⟨ω1, -, e1⟩ := (du K).2.2.2.2 ω ψ uψ
  obtain ⟨ω2, -, e2⟩ := (du K).2.2.2.2 ω1 ψ uψ
  obtain ⟨ω3, -, e3⟩ := (du K).2.2.2.2 ω2 ψ uψ
  have X : ∀ᶠ w in cofinite, (satI {σ} w).map (fun z => c w * z⁻¹) = satI {σ} w ∧
      satI {ofUnitaryCusp ω3} w = {(satI {σ} w).prod / c w ^ 3} := by
    filter_upwards [hc, eψ, e1, e2, e3, BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob β, BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob σ] with w h p q1 q2 q3 sβ sσ
    obtain ⟨h1, h2⟩ := h
    refine ⟨h2, ?_⟩
    have x1 : ArtinSatoTate.sa bU w = {c w} := (satake_singleton₄ β w).symm.trans h1
    have x2 : ArtinSatoTate.sa sU w = satI {σ} w := (satake_singleton₄ σ w).symm
    have x3 : ArtinSatoTate.sa β' w = {(c w)⁻¹} := by
      rw [((eb w).2 sβ), x1]; rfl
    have x4 : CyclicBaseChange.A.cx ψ w = (c w)⁻¹ := by
      rw [x3] at p
      exact (Multiset.singleton_inj.1 p).symm
    have x5 : ArtinSatoTate.sa ω w = {(satI {σ} w).prod} := by
      rw [(eω w sσ).2, x2]
    have x6 : satI {ofUnitaryCusp ω3} w = ArtinSatoTate.sa ω3 w := satake_singleton₄ (ofUnitaryCusp ω3) w
    rw [x6, q3, q2, q1, x5, x4]
    simp only [Multiset.map_singleton]
    congr 1
    ring
  obtain ⟨A, i, a, b, hq, ra, ha, hb⟩ := s K σ (ofUnitaryCusp ω3) u ω3.2.2
  refine bd_tr ha (c7 A a b (c ∘ i) (ra.trans r) ?_)
  filter_upwards [i.injective.tendsto_cofinite.eventually X] with v h
  rw [ha, hb]
  exact h
theorem k7 (I : AutomorphicTensorProduct.In) (hb : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (du : CyclicBaseChange.A.Dua) (s : SysEx) (c : AbstractTemperednessRankSix) (c7 : AbstractTemperednessRankSeven) (bd : CyclicBaseChange.BdDn) (t : CyclicBaseChange.T4S) : K7 := by
  intro k _ tr π χ r7 r1 sd
  refine t k tr π (temperedAE_of_bound_zero I π.2.2 (bd k tr (ofUnitaryCusp π) 0 π.2.2 fun Q A' w _ uA rA σ m => ?_))
  have rl := rk_le m
  have rA' : AutomorphicTensorProduct.rank A' = 7 := rA.trans r7
  rcases Nat.lt_or_ge σ.rk 7 with h | h
  · exact bd6 s c (uA σ m) (by omega)
  have r : σ.rk = 7 := by omega
  have e : A' = {σ} := eq_single m (rA'.trans r.symm)
  subst e
  obtain ⟨B, uB, wB⟩ := hb k Q.k Q.le tr (Or.inr inferInstance) {ofUnitaryCusp χ}
    (fun ρ hρ => by rw [Multiset.mem_singleton.1 hρ]; exact χ.2.2)
  refine bd7 I du s c7 (uA σ m) r uB (fun x => (satI {ofUnitaryCusp χ} (und Q.le x)).sum ^ fd Q.le x) ?_
  filter_upwards [wB, w, TotallyRealFunctoriality.x2.eventually_cofinite_under₂ Q.le sd] with x h1 h2 h3
  obtain ⟨d, e1, e2⟩ := h3
  rw [h1, h2, e1]
  refine ⟨by simp, ?_⟩
  simpa using sd_pow _ d (fd Q.le x) e2
theorem ramanujanRankLeSix_of_model (m : CyclicBaseChange.Model) (h : K6) : CyclicBaseChange.RamanujanRankLeSix := by
  rintro F _ _ hF f r
  obtain ⟨k, _, σ, pl, tr, -, -, mm⟩ := m F hF
  obtain ⟨π, M⟩ := mm f
  exact M.tmp (h k tr π (M.rk.le.trans r))
theorem ramanujanEssentiallySelfDualGL7_of_model (m : CyclicBaseChange.Model) (h : K7) : CyclicBaseChange.RamanujanEssentiallySelfDualGL7 := by
  rintro F _ _ hF f r ⟨χ, r1, e⟩
  obtain ⟨k, _, σ, pl, tr, -, -, mm⟩ := m F hF
  obtain ⟨π, M⟩ := mm f
  obtain ⟨ψ, N⟩ := mm χ
  refine M.tmp (h k tr π ψ (M.rk.trans r) (N.rk.trans r1) ?_)
  filter_upwards [pl.symm.injective.tendsto_cofinite.eventually e] with w h
  obtain ⟨a, c, h1, h2, h3⟩ := h
  have x1 := (M.sat _ a h1).2
  have x2 := (N.sat _ _ h2).2
  rw [Equiv.apply_symm_apply] at x1 x2
  refine ⟨c, ?_, ?_⟩
  · exact (satake_singleton₄ (ofUnitaryCusp ψ) w).trans x2
  · rw [satake_singleton₄ (ofUnitaryCusp π) w]
    show (AutomorphicTensorProduct.sat (π.1.2.loc w)).map _ = AutomorphicTensorProduct.sat (π.1.2.loc w)
    rw [x1]; exact h3
end CyclicBaseChange.RamanujanGL6
