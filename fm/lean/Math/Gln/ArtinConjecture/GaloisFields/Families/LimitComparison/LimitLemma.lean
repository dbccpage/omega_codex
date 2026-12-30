import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.FromFiniteModels
import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.SlopeDecomposition
import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.ExactLimit
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LimitComplexComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem limIsoH : LimIsoH := by
  intro B A I rankAtPoint rkZ dY dZ ι κ τ uZ nZ tY tZ huZ hnZ htY htZ fι fκ ddY ddZ hbd a1 aI aF aC hcomm hlev i
  obtain ⟨m0, hb⟩ := hbd
  have hc : Cplt I := cplt a1 aI aF aC
  have hbZ : ∀ j, m0 < j → rkZ j = 0 := fun j hj => (hb j hj).2
  let xs : ι ⊕ κ → EndomorphismFamily A rkZ := Sum.elim uZ nZ
  have hxs : ∀ s, IsCM dZ dZ (xs s) := fun s => by cases s with
    | inl j => exact huZ j
    | inr k => exact hnZ k
  have hproj := fun s => proj hc hbZ (hxs s)
  choose e v he hv hee hxe hvx _ hlim using hproj
  let q : ι ⊕ κ → EndomorphismFamily A rkZ := Sum.elim (fun j => e (Sum.inl j)) (fun k => 1 - e (Sum.inr k))
  have hq : ∀ s, IsCM dZ dZ (q s) := fun s => by cases s with
    | inl j => exact he _
    | inr k => exact cm_sub cm_unit (he _)
  have hqq : ∀ s, q s * q s = q s := fun s => by cases s with
    | inl j => exact hee _
    | inr k =>
      show (1 - e (Sum.inr k)) * (1 - e (Sum.inr k)) = 1 - e (Sum.inr k)
      rw [mul_sub, mul_one, sub_mul, one_mul, hee, sub_self, sub_zero]
  have hxy : ∀ s y, MatrixFamiliesHomotopic dZ dZ (xs s * Sum.elim xs tZ y) (Sum.elim xs tZ y * xs s) := fun s y => hcomm s y
  have hqc : ∀ s y, IsCM dZ dZ y → MatrixFamiliesHomotopic dZ dZ (xs s * y) (y * xs s) → MatrixFamiliesHomotopic dZ dZ (q s * y) (y * q s) := by
    intro s y hy h
    have h1 := proj_comm hc hbZ (hxs s) hy (hlim s) h
    cases s with
    | inl j => exact h1
    | inr k =>
      refine h_sub (fun i => ?_) (h_symm h1)
      show ((1 - e (Sum.inr k)) * y) i - (y * (1 - e (Sum.inr k))) i = (y * e (Sum.inr k)) i - (e (Sum.inr k) * y) i
      rw [← Pi.sub_apply, ← Pi.sub_apply, show (1 - e (Sum.inr k)) * y - y * (1 - e (Sum.inr k)) =
        y * e (Sum.inr k) - e (Sum.inr k) * y by rw [sub_mul, mul_sub, one_mul, mul_one]; abel]
  obtain ⟨X, hX, hXX, hXc, hXr⟩ := exists_prod_commuting_idempotents q hq hqq fun s s' =>
    hqc s (q s') (hq s') (h_symm (hqc s' (xs s) (hxs s) (hxy s' (Sum.inl s))))
  obtain ⟨E, V, hE, _, hEE, _, _, _, hElim⟩ := proj hc hbZ hX
  have hEX : MatrixFamiliesHomotopic dZ dZ E X := limit_idempotent_homotopic hc hbZ hX hElim hXX
  have hEt : ∀ t, MatrixFamiliesHomotopic dZ dZ (E * tZ t) (tZ t * E) := fun t =>
    h_trans (h_right (htZ t) hEX) (h_trans (hXc _ (htZ t) fun s => hqc s _ (htZ t) (hxy s (Sum.inr t)))
      (h_left (htZ t) (h_symm hEX)))
  have hEr : ∀ (S : Type) [CommRing S] (φ : A →+* S) (i : ℕ),
      LinearMap.range (hh φ hE i) = (⨅ j, LinearMap.range (hh φ (he (Sum.inl j)) i)) ⊓
        ⨅ k, LinearMap.range (hh φ (cm_sub (cm_unit (d := dZ)) (he (Sum.inr k))) i) := fun S _ φ i => by
    rw [hh_eq_of_homotopic φ hE hX hEX, hXr, iInf_sum]
    rfl
  have hlevel : ∀ j, ∃ F G, Good (Ideal.Quotient.mk (I j)) dY dZ E tY tZ F G := by
    intro j
    obtain ⟨F, hF, hbij, hFt⟩ := hlev j
    refine good_level _ hb ddY ddZ hE hEE htY hEt hF (fun i => (hbij i).1) (fun i => ?_) hFt
    rw [hEr]
    refine (hbij i).2.trans ?_
    congr 1
    · exact iInf_congr fun u => (fitting_parts_eq_range_of_idempotent (hxs (Sum.inl u)) (he _) (hee _) (hlim _) j i).1
    · exact iInf_congr fun u => (fitting_parts_eq_range_of_idempotent (hxs (Sum.inr u)) (he _) (hee _) (hlim _) j i).2
  obtain ⟨F, G, hgood⟩ := limit hc hb hlevel
  have hQ : Good A.subtype dY dZ E tY tZ (mp A.subtype F) (mp A.subtype G) := good_map (RingHom.id A) A.subtype hgood
  obtain ⟨hF, hG, g1, g2, g3⟩ := hQ
  have hGF : ∀ z, cohomologyMapOfChainMap hG i (cohomologyMapOfChainMap hF i z) = z := fun z => by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp hG hF (cm_cmp hG hF) i, hmapF_eq_of_homotopic (cm_cmp hG hF) cm_one g1 i, cohomologyMap_one₃]
    rfl
  have hFG : cohomologyMapOfChainMap hF i ∘ₗ cohomologyMapOfChainMap hG i = hh A.subtype hE i := by
    rw [← cohomologyMap_comp hF hG (cm_cmp hF hG) i]; exact hmapF_eq_of_homotopic _ _ g2 i
  have hrange : LinearMap.range (cohomologyMapOfChainMap hF i) = LinearMap.range (hh A.subtype hE i) := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      exact ⟨cohomologyMapOfChainMap hF i z, by rw [← hFG, LinearMap.comp_apply, hGF]⟩
    · rw [← hFG]; exact LinearMap.range_comp_le_range _ _
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    (cohomologyMapOfChainMap hF i ∘ₗ Submodule.mkQ ((Bd (dp A.subtype dY) i).comap (Cy (dp A.subtype dY) i).subtype))
  have hgx : ∀ (x) (hx : x ∈ Cy (dp A.subtype dY) i), g x = cohomologyMapOfChainMap hF i (Submodule.Quotient.mk ⟨x, hx⟩) :=
    fun x hx => LinearMap.congr_fun hg ⟨x, hx⟩
  refine ⟨g, fun x hx => ?_, ?_, fun t x hx => ?_⟩
  · refine (Iff.of_eq (congrArg (fun z => z = 0) (hgx x hx))).trans ?_
    constructor
    · intro h
      have h' := congrArg (cohomologyMapOfChainMap hG i) h
      rw [hGF, map_zero] at h'
      exact (Submodule.Quotient.mk_eq_zero ((Bd (dp A.subtype dY) i).comap (Cy (dp A.subtype dY) i).subtype)).1 h'
    · intro h
      rw [(Submodule.Quotient.mk_eq_zero ((Bd (dp A.subtype dY) i).comap (Cy (dp A.subtype dY) i).subtype)).2
        (show (⟨x, hx⟩ : Cy (dp A.subtype dY) i) ∈ _ from h), map_zero]
  · have h1 : (Cy (dp A.subtype dY) i).map g = LinearMap.range (cohomologyMapOfChainMap hF i) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨_, (hgx x hx).symm⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        exact ⟨x.1, x.2, hgx x.1 x.2⟩
    refine h1.trans (hrange.trans ((hEr _ A.subtype i).trans ?_))
    congr 1
    · exact iInf_congr fun u => (parts a1 aI (hxs (Sum.inl u)) (he _) (hv _) (hee _) (hxe _) (hvx _) (hlim _) i).1.symm
    · exact iInf_congr fun u => (parts a1 aI (hxs (Sum.inr u)) (he _) (hv _) (hee _) (hxe _) (hvx _) (hlim _) i).2.symm
  · have htY' : IsCM (dp A.subtype dY) (dp A.subtype dY) (mp A.subtype (tY t)) := (htY t).map A.subtype
    have htZ' : IsCM (dp A.subtype dZ) (dp A.subtype dZ) (mp A.subtype (tZ t)) := (htZ t).map A.subtype
    have h := (cohomologyMap_comp hF htY' (cm_cmp hF htY') i).symm.trans
      ((hmapF_eq_of_homotopic (cm_cmp hF htY') (cm_cmp htZ' hF) (g3 t) i).trans (cohomologyMap_comp htZ' hF (cm_cmp htZ' hF) i))
    have hmem := mulVec_mem_matrixComplexCycles htY' i x hx
    refine (hgx _ hmem).trans ?_
    refine Eq.trans ?_ (congrArg (cohomologyMapOfChainMap htZ' i) (hgx x hx).symm)
    exact LinearMap.congr_fun h (Submodule.Quotient.mk ⟨x, hx⟩)
end ArtinGaloisProofs.LimitComplexComparison
