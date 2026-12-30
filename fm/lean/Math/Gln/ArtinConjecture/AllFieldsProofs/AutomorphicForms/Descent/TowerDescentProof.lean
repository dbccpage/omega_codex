import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.SplitTowers
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.LemmasAboveP
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.CyclicBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.CyclicAutomorphicInduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.StrongMultiplicityOne
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.Desc.Desc26G
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGaloisProofs.b1_b91

variable {p n : ℕ} [Fact p.Prime] {ι : DworkFamily.St.Ql p ≃+* ℂ} {r : DworkFamily.St.Rep p n}

theorem of_frobAt {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {b : Multiset ℂ} (h : FrobAt ι F r v b)
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (hv : v.asIdeal = Q.under (𝓞 F)) {g : G} (hg : IsFrob F Q g) :
    FrobeniusParameters ι r g = b := by
  unfold FrobeniusParameters
  rw [h Q hQ hv g hg]
  have : ((b.map fun z => Polynomial.X - Polynomial.C z).prod).map ι.symm.toRingHom =
      ((b.map ι.symm).map fun z => Polynomial.X - Polynomial.C z).prod := by
    simp [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def]
  rw [this, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  simp

theorem frobenius_charpoly_inv_eq_prod_roots {a : Multiset ℂ} {g : G} (e : a = FrobeniusParameters ι r g) :
    (r g⁻¹).val.charpoly = ((a.map fun z => Polynomial.X - Polynomial.C z).prod).map ι.symm.toRingHom := by
  subst e
  unfold FrobeniusParameters
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _)).trans ?_
  exact congrArg _ (Multiset.map_congr rfl fun x _ => by simp)

theorem shiftedMatch_of_satake_frobenius {F : Fld} [NumberField F] (S : RamanujanSelberg.RealIsobaricSum F) {x : ℝ} (hx : Shift S x) (hsph : ∀ j, Sph (S.f j).φ)
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (hu : RegularReciprocity.St.UnrAt F Q r)
    (h : ∃ b, IsobaricHasSatakeParameter S (pl F Q hQ) b ∧ FrobAt ι F r (pl F Q hQ) b) : MtS ι r x F (cls S hsph) Q := by
  obtain ⟨b, hb, hf⟩ := h
  obtain ⟨h1, h2⟩ := satake_parameter_shift hx hsph hb
  refine ⟨hu, fun _ => ⟨h1, fun g hg => ?_⟩⟩
  rw [h2, ← of_frobAt hf hQ rfl hg]
  rfl

theorem shiftedSumMatches_of {K F : Fld} [NumberField K] [NumberField F] (hKF : K ≤ F) {S0 : Finset ℕ}
    (hu : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt K Q r) (T : Finset ℕ) (hTp : ∀ l ∈ T, l.Prime)
    (hTS : Disjoint T S0) (S : RamanujanSelberg.RealIsobaricSum F) {x : ℝ} (hx : Shift S x) (hsph : ∀ j, Sph (S.f j).φ)
    (hT : ∀ w : RamanujanSelberg.Pl F, (∃ l ∈ T, (l : 𝓞 F) ∈ w.asIdeal) → ∃ b, IsobaricHasSatakeParameter S w b ∧ FrobAt ι F r w b)
    (hcof : ∀ᶠ w in cofinite, ∃ b, IsobaricHasSatakeParameter S w b ∧ FrobAt ι F r w b) : ShiftedSumMatches ι r F T := by
  obtain ⟨B, hB⟩ := ev_off hcof
  have unr : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt F Q r :=
    fun Q hQ o g hg => hu Q hQ o g ⟨hg.1, Gal_anti hKF hg.2⟩
  refine ⟨inferInstance, x, cls S hsph, B ∪ S0, fun Q hQ ⟨l, hl, hlQ⟩ => shiftedMatch_of_satake_frobenius S hx hsph hQ
    (unr Q hQ (over_off hQ (hTp l hl) hlQ (Finset.disjoint_left.1 hTS hl))) (hT _ ⟨l, hl, ?_⟩),
    fun Q hQ o => shiftedMatch_of_satake_frobenius S hx hsph hQ (unr Q hQ (off_r o)) (hB Q hQ (off_l o))⟩
  show (l : 𝓞 F) ∈ Q.under (𝓞 F)
  simpa [Ideal.under, Ideal.mem_comap] using hlQ

theorem matchOff_of {K : Fld} [NumberField K] {S0 : Finset ℕ} {x : ℝ} {J : Multiset (Cl K)}
    (hJ : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → MtS ι r x K J Q) : MatchOff ι K S0 r (shiftedIsobaricSum J x) := by
  refine ⟨⟨x, shiftedIsobaricSum_shift J x⟩, shiftedIsobaricSum_sph J x, fun v hv => ?_⟩
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_place v
  have off : ∀ Q' : Ideal Zb, Q'.IsMaximal → (pl K Q hQ).asIdeal = Q'.under (𝓞 K) → Off S0 Q' :=
    fun Q' hQ' hv' l hl hlp hlQ => hv l hl hlp (by
      rw [hv']
      show (l : 𝓞 K) ∈ Q'.under (𝓞 K)
      simpa [Ideal.under, Ideal.mem_comap] using hlQ)
  obtain ⟨hg, -⟩ := (hJ Q hQ (off Q hQ rfl)).2 hQ
  refine ⟨_, shiftedIsobaricSum_satake (x := x) hg, fun Q' hQ' hv' g' hg' => frobenius_charpoly_inv_eq_prod_roots ?_⟩
  have e : pl K Q' hQ' = pl K Q hQ := (eq_place_of_asIdeal_eq hQ' hv').symm
  have h2 := ((hJ Q' hQ' (off Q' hQ' hv')).2 hQ').2 g' hg'
  rw [e] at h2
  rw [h2, ← e]
  exact scaledRoots_map_unscale (F := K) x hQ' g'

theorem main : ThetaMeasures.Desc.Desc26G := by
  intro p _ n ι K _ S0 r hK hr hu H
  have hbc := ArtinGalois.BEnd.inCycBC_holds
  have hai := ArtinGalois.BEnd.cyclicWeakAutomorphicInduction_holds
  have hs := ArtinGalois.BEnd.strongMultiplicityOne_holds
  have H' : HasTowersToMatchingSums ι r S0 K := fun T T' hT hd => by
    obtain ⟨m, t, -, ht, hNF, S, ⟨x', hx'⟩, hsph, h1, h2⟩ := H T T' hT hd
    exact ⟨m, t, ht, shiftedSumMatches_of (tower_mono ht m le_rfl) hu T hT hd S hx' hsph h1 h2⟩
  obtain ⟨m, t, hm, ht, hNF, S, ⟨x, hx⟩, hsph, -, hcof⟩ :=
    H ∅ ∅ (fun l hl => absurd hl (Finset.notMem_empty l)) (Finset.disjoint_empty_left _)
  haveI := hNF
  obtain ⟨B0, hB0⟩ := ev_off hcof
  have unr : ∀ i, i ≤ m → ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt (t i) Q r :=
    fun i hi Q hQ o g hg => hu Q hQ o g ⟨hg.1, Gal_anti (tower_mono ht i hi) hg.2⟩
  have desc' : ∀ k, k < m → ∃ (_ : NumberField (t (m - k))) (J : Multiset (Cl (t (m - k)))) (D : Finset ℕ),
      ∀ Q : Ideal Zb, Q.IsMaximal → Off D Q → MtS ι r x (t (m - k)) J Q := fun k => by
    induction k with
    | zero =>
      intro _
      exact ⟨hNF, cls S hsph, B0 ∪ S0, fun Q hQ o =>
        shiftedMatch_of_satake_frobenius S hx hsph hQ (unr m le_rfl Q hQ (off_r o)) (hB0 Q hQ (off_l o))⟩
    | succ k ih =>
      intro hk
      obtain ⟨i, hi, hi'⟩ : ∃ i, m - (k + 1) = i ∧ m - k = i + 1 := ⟨_, rfl, by omega⟩
      rw [hi]
      obtain ⟨hN1, M, B, hM⟩ := hi' ▸ ih (Nat.lt_of_succ_lt hk)
      haveI := hN1
      haveI := tower_nf ht i (by omega)
      obtain ⟨e, he, hc, -⟩ := ht.2 i (by omega)
      obtain ⟨BL, hBL⟩ := exists_finset_unramified_off K (t i)
      have hKi := tower_mono ht i (by omega)
      obtain ⟨J, hJ⟩ := keyS he hc hbc hai hs (totallyComplex_mono hKi hK) (rep_mono hKi hr)
        (D := S0 ∪ BL) Finset.subset_union_left (unr i (by omega))
        (hasTowersToMatchingSums_tower ht hbc hK hr H' (by omega) hBL) hM
      exact ⟨inferInstance, J, S0 ∪ BL, hJ⟩
  obtain ⟨hN1, M, B, hM⟩ := desc' (m - 1) (by omega)
  haveI := hN1
  have e1 : m - (m - 1) = 0 + 1 := by omega
  obtain ⟨e, he, hc, -⟩ := ht.2 0 hm
  rw [ht.1, ← e1] at hc
  obtain ⟨J, hJ⟩ := keyS he hc hbc hai hs hK hr subset_rfl hu H' hM
  exact ⟨shiftedIsobaricSum J x, matchOff_of hJ⟩

end ThetaMeasures.Desc.Desc26G
