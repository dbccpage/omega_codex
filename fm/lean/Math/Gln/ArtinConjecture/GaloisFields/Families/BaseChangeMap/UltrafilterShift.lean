import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.MovedLimitPrimes
import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.FiniteOrderPoints
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.NormsOfDeepUnits
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.Conclusion
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShiftedDatumTransfer
open ArtinGalois.Fam ArtinGalois.Fam.ShiftedDatumTransfer

theorem over_fin {A A' : DworkFamily.St.Fld} [NumberField A] [NumberField A'] (v : RamanujanSelberg.Pl A) :
    {v' : RamanujanSelberg.Pl A' | PlaceLiesAbove v' v}.Finite := by
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hne : Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 A')} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 (by omega)
  refine (Ideal.finite_factors hne).subset ?_
  intro v' hv'
  simp only [Set.mem_ofPred_eq] at hv' ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ArtinGaloisProofs.DescentLocalUnramified.natCast_mem_asIdeal_iff_of_over hv']
  exact Ideal.absNorm_mem v.asIdeal

theorem shift_ex (M : ℕ) : ∃ σ : ℕ → ℕ, Function.Injective σ ∧ (∀ n, n ≤ σ n) ∧ (∀ n, M ≤ σ n) ∧
    ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, σ n = n := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r < 2 ∧ ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, n % 2 ≠ r := by
    have hor : ∀ᶠ n in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), n % 2 = 0 ∨ n % 2 = 1 :=
      Filter.Eventually.of_forall fun n => Nat.mod_two_eq_zero_or_one n
    rcases Ultrafilter.eventually_or.1 hor with h | h
    · exact ⟨1, by omega, h.mono fun n hn => by omega⟩
    · exact ⟨0, by omega, h.mono fun n hn => by omega⟩
  refine ⟨fun n => if n % 2 = r ∨ n < M then 2 * (M + n) + r else n, ?_, ?_, ?_, ?_⟩
  · intro a b e
    simp only at e
    split_ifs at e with ha hb hb <;> omega
  · intro n
    simp only
    split_ifs <;> omega
  · intro n
    simp only
    split_ifs with hn <;> omega
  · have hc : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, M ≤ n := by
      show ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), M ≤ n
      exact Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop M)
    filter_upwards [hr.2, hc] with n h1 h2
    exact if_neg (by omega)

theorem ultrafilter_shift_modification_holds : ExistsLargerSetAndShift := by
  intro B D D' S
  let T : Set (RamanujanSelberg.Pl D'.F) := ⋃ v ∈ S, {v' | PlaceLiesAbove v' v}
  have hT : T.Finite := S.finite_toSet.biUnion fun v _ => over_fin v
  let bad : Set ℕ := Prod.snd '' ((fun x : Fin D'.r × ℕ => D'.q x.1 x.2) ⁻¹' T)
  have hbad : bad.Finite := (hT.preimage D'.hq.injOn).image _
  obtain ⟨M, hM⟩ := hbad.bddAbove
  obtain ⟨σ, hσ, hle, hMσ, hσe⟩ := shift_ex (M + 1)
  refine ⟨D'.S0 ∪ hT.toFinset, σ, Finset.subset_union_left, fun v' v ho hv => ?_, fun v' hv' => ?_, hσ, hle, hσe,
    fun i n hin => ?_⟩
  · exact Finset.mem_union_right _ (hT.mem_toFinset.2 (Set.mem_iUnion₂.2 ⟨v, hv, ho⟩))
  · rcases Finset.mem_union.1 hv' with h | h
    · exact Or.inl h
    · obtain ⟨v, hv, ho⟩ := Set.mem_iUnion₂.1 (hT.mem_toFinset.1 h)
      exact Or.inr ⟨v, hv, ho⟩
  · rcases Finset.mem_union.1 hin with h | h
    · exact D'.qS i (σ n) h
    · have h1 : σ n ∈ bad := ⟨(i, σ n), hT.mem_toFinset.1 h, rfl⟩
      have h2 := hM h1
      have h3 := hMσ n
      omega

theorem ultrafilterShift_holds : BasePointFixedVectorAtLargerSet := by
  intro hI B D' χ' φ' hok hanc S'' h'' σ hσ hle hq''
  have hold := hanc.2.1
  have hCu : IsAlmostSphericalCuspForm φ' := ⟨hold.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form hold.1⟩
  have htor := hanc.2.2.2.2.2
  have hfwd := (hI.lev B D' φ' hCu hok.1 htor).1 hold.1.2.2.2.2.1
  refine (hI.lev B (sq D' S'' h'' σ hσ hle hq'') φ' hCu (shiftedDatum_ok hok S'' h'' σ hσ hle hq'').1 htor).2 ?_
  intro ar ε r hL w ⟨v, hv, ho⟩ V U hV hU u j hx hd
  by_cases h0 : v ∈ D'.S0
  · exact hfwd ar ε r hL w ⟨v, ⟨h0, hv.2⟩, ho⟩ V U hV hU u j hx hd
  · have hnot : ¬ D'.LiesAbovePlaceSet₂ ↑D'.S0 w := fun ⟨v2, hv2, ho2⟩ => by
      obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D' ho ho2
      exact h0 hv2
    obtain ⟨-, ψ, hψ, hne, a, hsat⟩ := hold.1.2.2.2.1 w (ArtinGaloisProofs.UnramifiedAnchorFamily.not_in_union_Rn_zero (D := D') hnot)
    have hVu : V.Unr := ArtinGaloisProofs.F10_one.unr_V (D := D') hI.smo hCu w ⟨a, ψ, hψ, hne, hsat⟩ hL hV
    exact (ArtinGaloisProofs.F8f_lev.sum_iff hU u).1 (ArtinGaloisProofs.F8B_lev.rho_one hVu hd) j

end ArtinGaloisProofs.ShiftedDatumTransfer
