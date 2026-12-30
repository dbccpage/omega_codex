import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RankOneForms
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ExactBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.InfinitesimalCharacters
section
open NumberField Polynomial Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.BaseChangeInfinitesimalCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp Hecke CP UC incl)
open PolarisedDeformation (pt c1 UnramifiedWithFrobeniusCharpoly apM)
open AutomorphicTensorProduct (cf und fd)
open BaseChangeAndInduction (isobaricInfinitesimalCharacter)
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem bcU_aux (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) : G.BcU := by
  intro k K _ _ _ _ h π hw
  let u : UC k := ⟨⟨2, π⟩, two_pos, hw⟩
  obtain ⟨S, uS, hR⟩ := C.isobaricBaseChangeCM k K h ‹_› u
  have key := Bx.res_key h u uS hR
  have ae : ∀ᶠ w in cofinite, (π.loc (und h w)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  have W : AutomorphicTensorProduct.WBC h {cf π two_pos} (Bx.toI S) :=
    ae.mono fun w s => (key w s).2.trans (by rw [Bx.satI_singleton₂])
  refine ⟨Bx.toI S, Bx.unitary_toI₂ S, ?_, W, ?_⟩
  · rw [BaseChangeAndInduction.rank_eq_of_weakBaseChange (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha) W, ChebotarevDegreeOne₃.rank_singleton_eq_rk]
  · rintro P hP ⟨hP', s⟩ hl
    have e : und h (pt K P hP).v = (pt k P hP).v := CMBaseChange.und_eq_of_under_eq h P _ _ rfl rfl
    have f : fd h (pt K P hP).v = 1 := CMBaseChange.inertiaDeg_eq_one_of_decomposition_le h P hP _ rfl hl
    have t := key (pt K P hP).v (e ▸ s)
    refine ⟨t.1, ?_⟩
    rw [sI, t.2, e, f]
    simp
    rfl

theorem split2 {A : AutomorphicTensorProduct.Isob K} (rk : AutomorphicTensorProduct.rank A = 2) : (∃ π : Cusp K (Fin 2), A = {cf π two_pos}) ∨
    ∃ π₁ π₂ : Cusp K (Fin 1), A = {cf π₁ one_pos, cf π₂ one_pos} := by
  have h1 : ∀ B : Multiset (AutomorphicTensorProduct.CF K), Multiset.card B ≤ (B.map AutomorphicTensorProduct.CF.rk).sum := fun B => by
    induction B using Multiset.induction with
    | empty => simp
    | cons c s ih =>
      have : 0 < c.rk := c.2
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
  have h1 : Multiset.card A ≤ 2 := (h1 A).trans_eq rk
  obtain h0 | h0 | h0 : Multiset.card A = 0 ∨ Multiset.card A = 1 ∨ Multiset.card A = 2 := by omega
  · rw [Multiset.card_eq_zero] at h0
    subst h0
    simp [AutomorphicTensorProduct.rank] at rk
  · obtain ⟨c, rfl⟩ := Multiset.card_eq_one.1 h0
    rw [ChebotarevDegreeOne₃.rank_singleton_eq_rk] at rk
    obtain ⟨⟨n, π⟩, hn⟩ := c
    obtain rfl : n = 2 := rk
    exact .inl ⟨π, rfl⟩
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h0
    rw [ChebotarevDegreeOne₃.rank_pair_eq_add] at rk
    obtain ⟨⟨n, π₁⟩, hn⟩ := a
    obtain ⟨⟨m, π₂⟩, hm⟩ := b
    have e : n + m = 2 := rk
    have hn' : 0 < n := hn
    have hm' : 0 < m := hm
    obtain rfl : n = 1 := by omega
    obtain rfl : m = 1 := by omega
    exact .inr ⟨π₁, π₂, rfl⟩

theorem hp_pair [IsCMField K] {u : ℕ} (hu : Odd u) {π₁ π₂ : Cusp K (Fin 1)}
    (hi : ∀ φ, isobaricInfinitesimalCharacter {cf π₁ one_pos, cf π₂ one_pos} φ = apM 2 u) : HasIntegralWeightsHalfTwist π₁ ∧ HasIntegralWeightsHalfTwist π₂ := by
  have key : ∀ φ, ∀ x ∈ π₁.inf φ + π₂.inf φ, x = (u : ℂ) / 2 ∨ x = -(u : ℂ) / 2 := fun φ x hx => by
    have e : isobaricInfinitesimalCharacter {cf π₁ one_pos, cf π₂ one_pos} φ = π₁.inf φ + π₂.inf φ := by
      rw [isobaricInfinitesimalCharacter, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
    rw [← e, hi φ] at hx
    simp only [apM, Multiset.mem_map, Multiset.mem_range] at hx
    obtain ⟨i, hi', rfl⟩ := hx
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · right; push_cast; ring
    · left; push_cast; ring
  exact ⟨hp_of hu fun τ x hx => key τ x (Multiset.mem_add.2 (.inl hx)),
    hp_of hu fun τ x hx => key τ x (Multiset.mem_add.2 (.inr hx))⟩

theorem sI_pair_eq_of_sat_eq_singleton {π₁ π₂ : Cusp K (Fin 1)} {P : Ideal Zb} (hP : P.IsMaximal) {α β : ℂ}
    (a : AutomorphicTensorProduct.sat (π₁.loc (pt K P hP).v) = {α}) (b : AutomorphicTensorProduct.sat (π₂.loc (pt K P hP).v) = {β}) :
    sI {cf π₁ one_pos, cf π₂ one_pos} P hP = {α, β} := by
  simp only [sI, AutomorphicTensorProduct.satI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
  rw [a, b]; rfl

theorem twoCharactersParallelWeight_aux : G.TwoCharactersParallelWeight := by
  intro l u _ K _ _ ι A hu uA rk hi
  rcases split2 rk with h | ⟨π₁, π₂, rfl⟩
  · exact .inl h
  obtain ⟨h₁, h₂⟩ := hp_pair hu hi
  obtain ⟨ν₁, -, c₁, -, d₁⟩ := char_at ι h₁
  obtain ⟨ν₂, -, c₂, -, d₂⟩ := char_at ι h₂
  refine .inr ⟨TensorProductLifting.dg ![ν₁, ν₂], TensorProductLifting.isRep_diagonalCharacters_iff.2 fun j => ?_, fun g _ => by simp [TensorProductLifting.dg], fun P hP hl s => ?_⟩
  · fin_cases j
    · exact c₁
    · exact c₂
  obtain ⟨i₁, α, a1, a2⟩ := d₁ P hP hl (s (cf π₁ one_pos) (by simp))
  obtain ⟨i₂, β, b1, b2⟩ := d₂ P hP hl (s (cf π₂ one_pos) (by simp))
  rw [sI_pair_eq_of_sat_eq_singleton hP a1 b1]
  exact frobH_diagonal_hs (fun g hg => ⟨i₁ g hg, i₂ g hg⟩) fun φ hφ => ⟨a2 φ hφ, b2 φ hφ⟩

theorem pair_false [IsCMField K] (ι : Ql l ≃+* ℂ) {π₁ π₂ : Cusp K (Fin 1)} (h₁ : HasIntegralWeightsHalfTwist π₁) (h₂ : HasIntegralWeightsHalfTwist π₂)
    {R : Rep 2 (Ol l)} (hR : IsRep (Gal K) R) (irr : Irr (Gal K) (red R))
    (hf : AlmostAllDegreeOnePlaces K fun P hP => UnramifiedWithFrobeniusCharpoly ι K P R (hs (GaloisComparison.qq K P) (sI {cf π₁ one_pos, cf π₂ one_pos} P hP))) : False := by
  obtain ⟨ν₁, B₁, c₁, o₁, d₁⟩ := char_at ι h₁
  obtain ⟨ν₂, B₂, c₂, o₂, d₂⟩ := char_at ι h₂
  obtain ⟨B₃, d₃⟩ := hf
  have t : ∀ g ∈ Gal K, (gen R g).val.trace = ((ν₁ g : Ol l) : Ql l) + ((ν₂ g : Ol l) : Ql l) := fun g hg => by
    refine UnitarySimilitudeShimura.FromSplitPrimes.dense_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (f := fun g => (gen R g).val.trace)
      (f' := fun g => ((ν₁ g : Ol l) : Ql l) + ((ν₂ g : Ol l) : Ql l))
      (continuous_id.matrix_trace.comp_continuousOn hR.2) (c₁.2.add c₂.2) (B₁ ∪ B₂ ∪ B₃)
      (fun P hP o hD φ hφ => ?_) hg
    obtain ⟨l₁, s₁⟩ := o₁ P hP fun p hp => o p (by simp [hp])
    obtain ⟨l₂, s₂⟩ := o₂ P hP fun p hp => o p (by simp [hp])
    obtain ⟨-, α, a1, a2⟩ := d₁ P hP l₁ s₁
    obtain ⟨-, β, b1, b2⟩ := d₂ P hP l₂ s₂
    have F := (d₃ P hP (fun p hp => o p (by simp [hp])) hD).2 φ hφ
    rw [sI_pair_eq_of_sat_eq_singleton hP a1 b1] at F
    apply ι.injective
    have c := congrArg (fun p => p.coeff 1) F
    simp only [Polynomial.coeff_map, ChebotarevDegreeOne₃.hs_coeff] at c
    show ι (gen R φ⁻¹).val.trace = ι (((ν₁ φ⁻¹ : Ol l) : Ql l) + ((ν₂ φ⁻¹ : Ol l) : Ql l))
    rw [map_add, a2 φ hφ, b2 φ hφ, Matrix.trace_eq_neg_charpoly_coeff, map_neg]
    simpa using congrArg Neg.neg c
  have t2 : ∀ g ∈ Gal K, (red R g).val.trace =
      IsLocalRing.residue (Ol l) (ν₁ g) + IsLocalRing.residue (Ol l) (ν₂ g) := fun g hg => by
    have e : (R g).val.trace = (ν₁ g : Ol l) + (ν₂ g : Ol l) := by
      apply FaithfulSMul.algebraMap_injective (Ol l) (Ql l)
      have := t g hg
      simpa [gen, Matrix.trace_fin_two] using this
    have := congrArg (IsLocalRing.residue (Ol l)) e
    simpa [red, Matrix.trace_fin_two] using this
  refine ChebotarevDegreeOne₃.not_irr (A := kl l) (fun a ha b hb => ?_) irr _ _ (fun a ha b hb => ?_) (fun a ha b hb => ?_) t2
  · simp [red, hR.1 a ha b hb]
  · simp [c₁.1 a ha b hb]
  · simp [c₂.1 a ha b hb]

theorem cuspidalityParallelWeight_aux : G.CuspidalityParallelWeight := by
  intro l u _ K _ _ ι A R hu uA rk hi hR irr hf
  rcases split2 rk with h | ⟨π₁, π₂, rfl⟩
  · exact h
  obtain ⟨h₁, h₂⟩ := hp_pair hu hi
  exact (pair_false ι h₁ h₂ hR irr hf).elim
end TotallyRealModularity.BaseChangeInfinitesimalCharacter
end
end
section
noncomputable section
namespace TotallyRealModularity.G
theorem infinitesimalCharWeakBaseChange_of_weakInduction (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (rr : TotallyRealFunctoriality.ReRes) (it : ArchimedeanWhittakerTheory.WeakTensorInfinitesimalCharacter) : InfinitesimalCharWeakBaseChange := BaseChangeInfinitesimalCharacter.infinitesimalCharWeakBaseChange_aux ai rr it
theorem bcU (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) : BcU := BaseChangeInfinitesimalCharacter.bcU_aux C
theorem twoCharactersParallelWeight_holds : TwoCharactersParallelWeight := BaseChangeInfinitesimalCharacter.twoCharactersParallelWeight_aux
theorem cuspidalityParallelWeight_holds : CuspidalityParallelWeight := BaseChangeInfinitesimalCharacter.cuspidalityParallelWeight_aux
end TotallyRealModularity.G
end
end
