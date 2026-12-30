import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.Reduction
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.Entireness
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.entLocA
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par Matrix

theorem localFactor_bound_of_localEigenvalue (hE : LocEig) : ArtinGalois.FamilyConductorBounds.EntLocA := by
  classical
  unfold ArtinGalois.FamilyConductorBounds.EntLocA
  intro htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 k k' L K _ _ _ _ hS T Tw hB hd a ε r hL Bv hBv hn hAE
  obtain ⟨ϑ, hϑ, e₁, he⟩ := hE htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 k k' L K hS T Tw hB hd a ε r hL Bv hBv hn hAE
  let _ := ArtinGalois.alg (hS.le1.trans hS.le2)
  have hF := over_finite (k := k) (K := K) (Tw.S ∪ T.Sig)
  refine ⟨hF.toFinset.card * (Tw.N * T.B.n), ϑ, hF.toFinset.sup fun v => (LocalCorrespondence.lf v).q, hϑ, e₁, ?_⟩
  intro e he1 t ht SK m c η SKp hc hBC hη hpl Φ hΦ _
  have hEig := he e he1 t ht SK m c η SKp hc hBC hη hpl Φ hΦ
  choose M hMc hMe hMf using fun (i : Fin m) (v : RamanujanSelberg.Pl K) => inverse_lFactor_eq_prod_eigenvalues ((η i).fin v) (Φ v)
  have hSKp : SKp ⊆ hF.toFinset := fun v hv => by
    obtain ⟨w, hw, hvw⟩ := hpl v hv
    rw [Set.Finite.mem_toFinset]
    show v.under (𝓞 k) ∈ Tw.S ∪ T.Sig
    rw [hvw]
    exact Finset.mem_union.2 hw
  set MM : Multiset (ℂ × ℕ) := ∑ i, ∑ v ∈ SKp,
    (M i v).map fun l => (l * ((LocalCorrespondence.lf v).q : ℂ) ^ (-(1 / 2 : ℂ)), (LocalCorrespondence.lf v).q) with hMM
  have hmem : ∀ x ∈ MM, ∃ i, ∃ v ∈ SKp, ∃ l ∈ M i v,
      x = (l * ((LocalCorrespondence.lf v).q : ℂ) ^ (-(1 / 2 : ℂ)), (LocalCorrespondence.lf v).q) := by
    intro x hx
    rw [hMM] at hx
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
    obtain ⟨v, hv, hv'⟩ := Multiset.mem_sum.1 hi
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hv'
    exact ⟨i, v, hv, l, hl, rfl⟩
  set Ls := MM.toList with hLs
  have hLmem : ∀ j : Fin Ls.length, Ls.get j ∈ MM := fun j => Multiset.mem_toList.1 (List.get_mem _ _)
  have hsum : ∑ i, (SK.f (c i)).n ≤ Tw.N := by
    rw [← rank_eq hS Tw e t ht SK hBC, RamanujanSelberg.RealIsobaricSum.rank]
    calc ∑ i, (SK.f (c i)).n = ∑ x ∈ Finset.univ.image c, (SK.f x).n :=
          (Finset.sum_image (f := fun x => (SK.f x).n) (s := Finset.univ) (fun i _ j _ h => hc h)).symm
      _ ≤ ∑ x, (SK.f x).n := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine ⟨Ls.length, fun j => (Ls.get j).1, fun j => (Ls.get j).2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLs, Multiset.length_toList, hMM, Multiset.card_sum]
    calc ∑ i, (∑ v ∈ SKp, (M i v).map fun l => (l * ((LocalCorrespondence.lf v).q : ℂ) ^ (-(1 / 2 : ℂ)), (LocalCorrespondence.lf v).q)).card
        = ∑ i, ∑ v ∈ SKp, (M i v).card := by simp [Multiset.card_sum, Multiset.card_map]
      _ ≤ ∑ i, ∑ v ∈ SKp, (SK.f (c i)).n * T.B.n := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => ?_
          refine (hMc i v).trans (le_of_eq ?_)
          rw [eta_n (hη i).2 v, hn]
      _ = SKp.card * ((∑ i, (SK.f (c i)).n) * T.B.n) := by
          simp only [Finset.sum_const, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      _ ≤ hF.toFinset.card * (Tw.N * T.B.n) :=
          Nat.mul_le_mul (Finset.card_le_card hSKp) (Nat.mul_le_mul_right _ hsum)
  · intro j
    obtain ⟨i, v, hv, l, hl, hx⟩ := hmem _ (hLmem j)
    obtain ⟨p, n, hp, hn1, hq, hpw⟩ := q_primePow (k := k) v
    obtain ⟨w, hw, hvw⟩ := hpl v hv
    refine ⟨p, n, hp, hn1, ?_, w, hw, ?_⟩
    · show (Ls.get j).2 = p ^ n
      rw [hx]; exact hq
    · rw [← hvw]; exact hpw
  · intro j
    obtain ⟨i, v, hv, l, hl, hx⟩ := hmem _ (hLmem j)
    show (Ls.get j).2 ≤ _
    rw [hx]
    exact Finset.le_sup (f := fun v => (LocalCorrespondence.lf v).q) (hSKp hv)
  · intro j
    obtain ⟨i, v, hv, l, hl, hx⟩ := hmem _ (hLmem j)
    obtain ⟨y, hy, hy0, hyl⟩ := hMe i v l hl
    have hb := hEig i v hv l y hy hy0 hyl
    have hqpos : (0 : ℝ) < ((LocalCorrespondence.lf v).q : ℝ) := by
      exact_mod_cast Nat.lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    show ‖(Ls.get j).1‖ ≤ (((Ls.get j).2 : ℕ) : ℝ) ^ (-ϑ)
    rw [hx]
    show ‖l * ((LocalCorrespondence.lf v).q : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ ((LocalCorrespondence.lf v).q : ℝ) ^ (-ϑ)
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hqpos)]
    have hre : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by simp
    rw [hre]
    calc ‖l‖ * ((LocalCorrespondence.lf v).q : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ ((LocalCorrespondence.lf v).q : ℝ) ^ ((1 : ℝ) / 2 - ϑ) * ((LocalCorrespondence.lf v).q : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hqpos.le _)
      _ = ((LocalCorrespondence.lf v).q : ℝ) ^ (-ϑ) := by
          rw [← Real.rpow_add hqpos]
          congr 1
          ring
  · intro u _
    have h1 : ∏ j : Fin Ls.length, (1 - (Ls.get j).1 * (((Ls.get j).2 : ℕ) : ℂ) ^ (-u)) =
        (MM.map fun p : ℂ × ℕ => 1 - p.1 * (p.2 : ℂ) ^ (-u)).prod := by
      rw [list_prod_fin Ls (fun p : ℂ × ℕ => 1 - p.1 * (p.2 : ℂ) ^ (-u))]
      rw [hLs, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [h1, hMM, prod_map_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [prod_map_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hMf i v, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun l _ => ?_
    have hq : ((LocalCorrespondence.lf v).q : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
    simp only [Function.comp_apply]
    rw [neg_add, Complex.cpow_add _ _ hq, mul_assoc]

end ArtinGaloisProofs.entLocA

theorem ArtinGalois.FamilyConductorBounds.localEntirenessOfLocalBound_holds : ArtinGalois.FamilyConductorBounds.LocalEntirenessOfLocalBound := by
  unfold ArtinGalois.FamilyConductorBounds.LocalEntirenessOfLocalBound
  intro hLB
  exact ArtinGaloisProofs.entLocA.localFactor_bound_of_localEigenvalue (ArtinGaloisProofs.entLocA.locEig_of hLB)
