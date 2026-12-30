import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.GroundField
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ReciprocityGaloisIdentification
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Off)
open ArtinSoluble.Main

variable {B : Base}

theorem off_of_ofSeq_notMem_pR {Δ : FamilySystemData B} {D : Datum B} {A : F0 D} {S : Setting B.p} (hf : Fits Δ A S) (hS0 : D.S0p)
    {v : ℕ → QPlace} (hv : Place.ofSeq B.p v ∉ S.pR) : Off D fun n => LayerFamilies.pl D.K (v n) := by
  unfold Off
  by_contra hc
  rw [Ultrafilter.eventually_not, not_not] at hc
  simp only [LayerFamilies.in_place_iff_place_mem] at hc
  have hpos : ∀ᶠ n : ℕ in NatHyperfilter, n ≠ 0 :=
    Filter.hyperfilter_le_cofinite (Set.finite_singleton 0).compl_mem_cofinite
  have h2 : ∀ᶠ n in NatHyperfilter, LayerFamilies.pl D.F (v n) ∈ D.S0 ∨ ∃ i, D.q i n = LayerFamilies.pl D.F (v n) := by
    filter_upwards [hc, hpos] with n h hn
    rcases h with h | h
    · exact .inl h
    · rw [Datum.AuxiliaryPlaceSet₂, if_neg hn] at h
      exact .inr h
  rcases Ultrafilter.eventually_or.1 h2 with h | h
  · apply hv; left
    show (Place.ofSeq B.p v).char = _
    rw [Place.char_ofSeq]
    exact Germ.coe_eq.2 (h.mono fun n hn => QPlace.char_eq_of_mem Fact.out (LayerFamilies.natCast_mem_place_iff.1 ((hS0 _).1 hn)))
  · obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 h
    apply hv; right
    exact (hf.R v).2 ⟨i, hi.mono fun n e => e ▸ ⟨(v n).isMaximal, rfl⟩⟩

theorem conj_iff {K : LimitField B.p} {g : 𝔾 B.p} (hg : g ∈ K) (x : 𝔾 B.p) : g * x * g⁻¹ ∈ K ↔ x ∈ K := by
  refine ⟨fun h => ?_, fun h => mul_mem (mul_mem hg h) (inv_mem hg)⟩
  have := mul_mem (mul_mem (inv_mem hg) h) hg
  rwa [show g⁻¹ * (g * x * g⁻¹) * g = x by group] at this

variable {Δ : Data B} {Bz : Z.Base B.p}

theorem hEq (hext : K_ext) (x x' : Pt (toReciprocityData Δ)) (M : (ground x).Model Bz) (M' : (ground x').Model Bz)
    (f : x'.𝓕.TT →+* x.𝓕.TT) (hE : Ext x.S x'.S)
    (hHT : ∀ w' w, Off x'.D w' → Off x.D w → (∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.LiesOverWithResidueDegree (w' n) (w n) 1) →
      (x'.𝓕.FamilyHeckePolynomial w').map f = x.𝓕.FamilyHeckePolynomial w)
    (w : Place B.p) (hw : w ∉ M.S.pR ∪ M'.S.pR) (hsp : w.Split M.S.K M'.S.K) :
    (M'.Y.H w).map (M.e.symm.toRingHom.comp (f.comp M'.e.toRingHom)) = M.Y.H w := by
  have hs := same hext x M
  have hs' := same hext x' M'
  have hKK : x'.S.K ≤ x.S.K := by rw [hE.K]; exact inf_le_left
  obtain ⟨g', hg', v', -, rfl, -, -⟩ := ArtinGaloisProofs.CoordinateCoefficientChange.core x'.D x'.S x'.fits.F x'.fits.K x'.fits.R w
  have hgK : g' ∈ x.S.K := hKK hg'
  have hv : Place.ofSeq B.p v' ∉ x.S.pR := fun h => hw (.inl (by rw [← hs.badPlaces_eq_of_same]; exact smul_mem_pR hgK h))
  have hv' : Place.ofSeq B.p v' ∉ x'.S.pR := fun h => hw (.inr (by rw [← hs'.badPlaces_eq_of_same]; exact smul_mem_pR hg' h))
  have hsplit : (g' • Place.ofSeq B.p v').resDeg x'.S.K = (g' • Place.ofSeq B.p v').resDeg x.S.K := by
    have h1 : (g' • Place.ofSeq B.p v').Split x.S.K x'.S.K := by rw [hs.K, hs'.K]; exact hsp
    have hKK' : (x'.S.K : Subgroup (𝔾 B.p)) ≤ x.S.K := hKK
    have h1' : (g' • Place.ofSeq B.p v').D ⊓ (x.S.K : Subgroup (𝔾 B.p)) ≤ x'.S.K := h1
    unfold Place.resDeg
    rw [le_antisymm (inf_le_inf_left _ hKK') (le_inf inf_le_left h1')]
  have hdeg : ∀ᶠ m in NatHyperfilter, Z.resDeg (x'.D.K).fixingSubgroup (v' m) = Z.resDeg (x.D.K).fixingSubgroup (v' m) := by
    filter_upwards [Z.IsFieldSeq.resDeg (LayerFamilies.fieldSeq x'.fits.K) v', Z.IsFieldSeq.resDeg (LayerFamilies.fieldSeq x.fits.K) v']
      with m h1 h2
    rw [h1, h2, ← Place.Aux.resDeg_conj (conj_iff hg'), ← Place.Aux.resDeg_conj (conj_iff hgK), hsplit]
  have hY : M.Y.H (g' • Place.ofSeq B.p v') = M.Y.H (Place.ofSeq B.p v') := M.H_smul _ g' ((hs.mem_K g').1 hgK)
  have hY' : M'.Y.H (g' • Place.ofSeq B.p v') = M'.Y.H (Place.ofSeq B.p v') :=
    M'.H_smul _ g' ((hs'.mem_K g').1 hg')
  rw [hY, hY']
  have h1 := M.H v' (fun n => LayerFamilies.pl x.D.K (v' n)) (by rw [← hs.badPlaces_eq_of_same]; exact hv) fun n => ⟨(v' n).isMaximal, rfl⟩
  have h1' := M'.H v' (fun n => LayerFamilies.pl x'.D.K (v' n)) (by rw [← hs'.badPlaces_eq_of_same]; exact hv') fun n => ⟨(v' n).isMaximal, rfl⟩
  have h2 := hHT _ _ (off_of_ofSeq_notMem_pR x'.fits x'.seed.2.1 hv') (off_of_ofSeq_notMem_pR x.fits x.seed.2.1 hv)
    (hdeg.mono fun m hm => ⟨LayerFamilies.place_lies_over_place, by rw [LayerFamilies.absNorm_place, LayerFamilies.absNorm_place, pow_one, hm]⟩)
  rw [← Polynomial.map_map, ← Polynomial.map_map, h1', h2, ← h1, Polynomial.map_map]
  convert Polynomial.map_id using 2
  ext a; simp

end ArtinGaloisProofs.ReciprocityGaloisIdentification
