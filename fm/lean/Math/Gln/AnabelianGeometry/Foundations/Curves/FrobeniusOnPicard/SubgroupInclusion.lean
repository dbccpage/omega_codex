import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnPicard.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularOffDiscs
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.Existence
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Main
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Part02
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section P
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem iterate_push_place_eq_comap (s : ConstantPreservingAut₃ Ω F) : ∀ (n : ℕ) (Q : HPlace Ω F),
    ((HPlace.push s)^[n] Q).1 = Q.1.comap ((s.σ ^ n).symm.toRingHom) := by
  intro n
  induction n with
  | zero => intro Q; ext a; exact Iff.rfl
  | succ n ih =>
    intro Q
    rw [Function.iterate_succ_apply']
    change ((HPlace.push s)^[n] Q).1.comap s.σ.symm.toRingHom = _
    rw [ih, ValuationSubring.comap_comap]
    ext a
    rw [pow_succ']; exact Iff.rfl

theorem hPlace_push_eq_iterate_of_eq_pow (s s' : ConstantPreservingAut₃ Ω F) (n : ℕ) (h : s'.σ = s.σ ^ n) (Q : HPlace Ω F) :
    HPlace.push s' Q = (HPlace.push s)^[n] Q := by
  apply Subtype.ext
  rw [iterate_push_place_eq_comap, ← h]; rfl

theorem finite_zeros_of_ne_zero₂ [IsAlgClosed Ω] (hF : IsFunField Ω F) (u : F) (hu : u ≠ 0) :
    {V : HPlace Ω F | V.1.valuation u < 1}.Finite := by
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨D, hD⟩ := hdiv u hu
  refine D.support.finite_toSet.subset (fun V hV => ?_)
  obtain ⟨t, ht⟩ := hunif V
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  have := hD V t ht
  rw [h0, zpow_zero] at this
  exact (ne_of_lt hV) this

theorem exists_iterate_push_eq_of_fixed_zero [IsAlgClosed Ω] (hF : IsFunField Ω F) (s : ConstantPreservingAut₃ Ω F) (u : F) (hu : u ≠ 0) (hsu : s.σ u = u)
    (Q : HPlace Ω F) (hQ : Q.1.valuation u < 1) : ∃ n > 0, (HPlace.push s)^[n] Q = Q := by
  set Z := {V : HPlace Ω F | V.1.valuation u < 1}
  have hZ : Z.Finite := finite_zeros_of_ne_zero₂ hF u hu
  have hsu' : s.σ.symm u = u := by rw [RingEquiv.symm_apply_eq]; exact hsu.symm
  have hmap : ∀ V ∈ Z, HPlace.push s V ∈ Z := by
    intro V hV
    change (HPlace.push s V).1.valuation u < 1
    have := (HPlace.push_lt_iff s V u 1).2 (by rw [hsu', map_one]; exact hV)
    simpa using this
  have hmem : ∀ n, (HPlace.push s)^[n] Q ∈ Z := by
    intro n; induction n with
    | zero => exact hQ
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmap _ ih
  have : Finite Z := hZ.to_subtype
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨_, hmem n⟩ : Z))
  have he' : (HPlace.push s)^[i] Q = (HPlace.push s)^[j] Q := congrArg Subtype.val he
  have hinj : ∀ m, Function.Injective (HPlace.push s)^[m] := fun m => (HPlace.push_injective s).iterate m
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, by omega, hinj i ?_⟩
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact he'.symm
  · refine ⟨i - j, by omega, hinj j ?_⟩
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact he'
end P

theorem gk_mul₃ {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (σ σ' : Au l) (h : IsIsometryFixingField k σ) (h' : IsIsometryFixingField k σ') : IsIsometryFixingField k (σ * σ') :=
  ⟨fun z => by rw [RingAut.mul_apply, h.1, h'.1], fun a ha => by rw [RingAut.mul_apply, h'.2 a ha, h.2 a ha]⟩

theorem gk_pow₃ {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (σ : Au l) (h : IsIsometryFixingField k σ) : ∀ n : ℕ, IsIsometryFixingField k (σ ^ n) := by
  intro n; induction n with
  | zero => exact fixingGroup_one k
  | succ n ih => rw [pow_succ']; exact gk_mul₃ k σ _ h ih

theorem ringEquiv_pow_apply_eq_self {F : Type} [Field F] (e : F ≃+* F) (t : F) (ht : e t = t) : ∀ n : ℕ, (e ^ n) t = t := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', RingAut.mul_apply, ih, ht]

theorem exists_push_pow_place_eq {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (hA : Ac b.j k τ) (t : F) (ht : Transcendental Ω t)
    (σ : Au l) (hσ : IsIsometryFixingField k σ) (htσ : (τ σ).σ t = t) (Q : HPlace Ω F) :
    ∃ N > 0, HPlace.push (τ (σ ^ N)) Q = Q := by
  have : IsAlgClosed Ω := hA.ff.1
  have hF : IsFunField Ω F := hA.ff.2.1
  have hpowfix : ∀ n, (τ (σ ^ n)).σ t = t := fun n => by
    rw [action_map_pow hA hσ n]; exact ringEquiv_pow_apply_eq_self _ t htσ n
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  by_cases hQt : t ∈ Q.1
  · obtain ⟨c, hc⟩ := PadicSections.G.LocalCurveModels.Q.DeL.exists_value_of_deg_one Q ((PadicSections.V.CBaseT_base Ω F hF).2.2.2.2.2.1 Q) hQt
    have hint : IsIntegral ℚ_[l] (b.j c) := ((b.ok.2.2.2 (b.j c)).1 ⟨c, rfl⟩).isIntegral
    let k'' : FinitePadicSubfield l := ⟨IntermediateField.adjoin ℚ_[l] {b.j c}, IntermediateField.adjoin.finiteDimensional hint⟩
    have hQl : ∀ q : ℚ_[l], σ (algebraMap ℚ_[l] ℂ_[l] q) = algebraMap ℚ_[l] ℂ_[l] q :=
      fun q => hσ.2 _ (k.1.algebraMap_mem q)
    obtain ⟨N1, hN1, hG⟩ := exists_pow_mem_fixingGroup k'' σ hσ.1 hQl
    have hσ1 : IsIsometryFixingField k (σ ^ N1) := gk_pow₃ k σ hσ N1
    obtain ⟨g, hg, hgj⟩ := exists_ringEquiv_onK_galois b.j k τ hA (σ ^ N1) hσ1
    have hgc : g c = c := b.j.injective (by
      rw [hgj]; exact hG.2 _ (IntermediateField.subset_adjoin ℚ_[l] _ (Set.mem_singleton _)))
    set u := t - algebraMap Ω F c with hu_def
    have hu : u ≠ 0 := fun h => ht (by rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap c)
    have hsu : (τ (σ ^ N1)).σ u = u := by
      rw [hu_def, map_sub, hpowfix N1, hg c, hgc]
    obtain ⟨n, hn, hfix⟩ := exists_iterate_push_eq_of_fixed_zero hF (τ (σ ^ N1)) u hu hsu Q hc
    refine ⟨N1 * n, Nat.mul_pos hN1 hn, ?_⟩
    rw [hPlace_push_eq_iterate_of_eq_pow (τ (σ ^ N1)) (τ (σ ^ (N1 * n))) n (by rw [pow_mul]; exact action_map_pow hA hσ1 n) Q]
    exact hfix
  · have h1 : 1 < Q.1.valuation t := by rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hQt
    have h2 : Q.1.valuation t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
    have hsu : (τ σ).σ t⁻¹ = t⁻¹ := by rw [map_inv₀, htσ]
    obtain ⟨n, hn, hfix⟩ := exists_iterate_push_eq_of_fixed_zero hF (τ σ) t⁻¹ (inv_ne_zero ht0) hsu Q h2
    exact ⟨n, hn, by rw [hPlace_push_eq_iterate_of_eq_pow (τ σ) (τ (σ ^ n)) n (action_map_pow hA hσ n) Q]; exact hfix⟩

theorem galois_preserves_integral_constants {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (hA : Ac b.j k τ) (σ : Au l) (hσ : IsIsometryFixingField k σ) :
    ∀ c, ∃ c', (τ σ).σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O) := by
  intro c
  obtain ⟨c', h1, h2⟩ := hA.cst σ hσ c
  exact ⟨c', h1, by rw [b.ok.2.2.1 c, b.ok.2.2.1 c', h2, hσ.1]⟩

theorem LtL_auxiliaryPrimeStatement_P_pfnz {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (hD3 : D3) (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (hRa : M.IsRationalAction k τ) (J : Finset F)
    (σ : Au l) (hσ : IsIsometryFixingField k σ) (f : ℕ) (hf : 0 < f) (hfr : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (4 * f)‖ < 1)
    (hJ : ArtinSchreierPicard.Fx J (τ σ)) : M.SameDiscClasses ≤ ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J := by
  have hA := hRa.1
  have : IsAlgClosed Ω := hA.ff.1
  have hF : IsFunField Ω F := hA.ff.2.1
  have hl : l.Prime := Fact.out
  rw [GaussModel.SameDiscClasses, AddSubgroup.closure_le]
  rintro _ ⟨Q, Q', w, hw, hQo, hQ'o, rfl⟩
  have ht : ∀ σ', IsIsometryFixingField k σ' → (τ σ').σ M.t = M.t := fun σ' h => ((hRa.2 σ' h).1)
  obtain ⟨N1, hN1, hQ⟩ := exists_push_pow_place_eq b k τ hA M.t M.ff.2.1 σ hσ (ht σ hσ) Q
  have hσ1 : IsIsometryFixingField k (σ ^ N1) := gk_pow₃ k σ hσ N1
  obtain ⟨N2, hN2, hQ'⟩ := exists_push_pow_place_eq b k τ hA M.t M.ff.2.1 (σ ^ N1) hσ1 (ht _ hσ1) Q'
  set N := N1 * N2 with hN
  have hσN : IsIsometryFixingField k (σ ^ N) := gk_pow₃ k σ hσ N
  have hQN : HPlace.push (τ (σ ^ N)) Q = Q := by
    rw [hN, pow_mul, hPlace_push_eq_iterate_of_eq_pow (τ (σ ^ N1)) (τ ((σ ^ N1) ^ N2)) N2 (action_map_pow hA hσ1 N2) Q]
    exact Function.iterate_fixed hQ N2
  have hQ'N : HPlace.push (τ (σ ^ N)) Q' = Q' := by rw [hN, pow_mul]; exact hQ'
  have hxfix : Pic.push (τ (σ ^ N)) (df Q Q') = df Q Q' := by rw [push_df, hQN, hQ'N]
  have hNpos : 0 < N := Nat.mul_pos hN1 hN2
  set q := l ^ (2 * (f * N)) with hq
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ hl.pos
  have hndvd : ¬ l ∣ q - 1 := by
    intro h
    have h2 : l ∣ q := dvd_pow_self l (by positivity)
    have h3 : l ∣ q - (q - 1) := Nat.dvd_sub h2 h
    rw [Nat.sub_sub_self hq1] at h3
    exact hl.one_lt.ne' (Nat.dvd_one.1 h3)
  have hx : df Q Q' ∈ M.SameDiscClasses := AddSubgroup.subset_closure ⟨Q, Q', w, hw, hQo, hQ'o, rfl⟩
  obtain ⟨y, ⟨hyP, hyx⟩, hyu⟩ := hD3 l Ω κ F b M (q - 1) hndvd _ hx
  have hy'P : Pic.push (τ (σ ^ N)) y ∈ M.SameDiscClasses :=
    semilinearAutPreservesPicSubgroup_holds l Ω κ F b M (τ (σ ^ N)) (galois_preserves_integral_constants b k τ hA _ hσN) (ht _ hσN) y hyP
  have hy'x : (q - 1) • Pic.push (τ (σ ^ N)) y = df Q Q' := by rw [← map_nsmul, hyx, hxfix]
  have hfixy : Pic.push (τ (σ ^ N)) y = y := hyu _ ⟨hy'P, hy'x⟩
  have hZ : HasDegreeZeroRepresentative y := hasDegreeZeroRepresentative_of_mem_closure _ (by
    rintro _ ⟨Q, Q', w, -, -, -, rfl⟩; exact hasDegreeZeroRepresentative_placeDifference hF Q Q') y hyP
  have hfrN : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖(σ ^ N) c - c ^ l ^ (4 * (f * N))‖ < 1 := by
    intro c hc; rw [show 4 * (f * N) = 4 * f * N by ring]; exact norm_pow_apply_sub_frobenius_pow_lt_one σ (4 * f) hσ.1 hfr N c hc
  have hJN : ArtinSchreierPicard.Fx J (τ (σ ^ N)) := fun z hz => by
    rw [action_map_pow hA hσ N]; exact ringEquiv_pow_apply_eq_self _ z (hJ z hz) N
  have hg := push_sub_pow_smul_mem_nz b.j k τ hA J (σ ^ N) hσN (f * N) (Nat.mul_pos hf hNpos) hfrN hJN y hZ
  rw [hfixy] at hg
  have hqy : q • y = (q - 1) • y + y := by rw [← succ_nsmul, Nat.sub_add_cancel hq1]
  have e : df Q Q' = -(y - l ^ (2 * (f * N)) • y) := by rw [← hyx, ← hq, hqy]; abel
  rw [e]; exact neg_mem hg
end PadicSections.G.LocalCurveModels
