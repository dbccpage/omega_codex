import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LocalFields.Completions.IdeleNorm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LocalFields.Completions.WeilGroupAdditiveCharacter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants)

namespace ArtinMapIndependence
open GeneralLinearForms.Deligne GeneralLinearForms.Deligne.LocalArtinMap₄ GeneralLinearForms.WeilForms
open GaussianFoundations.Ideles (Adele Idele ev atFin continuous_ev)
open Maass.Legs.ReciprocityClassField.ClassField (adeleMap₃ adeleMap_both₂ ev_both ext_both continuous_adeleMap₄ below ev_adeleMap_eq_one_iff)
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {p : Nat.Primes} {v : Pl K} {v' : Pl E} {t : K →+* PadicAlgCl p} {t' : E →+* PadicAlgCl p}
theorem place_below (h : PlaceOf t' v') (f : K →+* E) : PlaceOf (t'.comp f) (below f v') := fun x => h (RingOfIntegers.mapRingHom f x)
theorem gives {R : Family} (L : Laws R) {a} (h : IsArtinMap t v a) : Gives R t v a := by
  have := Main.Top.s_Ra_adelesLocallyCompact K
  obtain ⟨b, g, -⟩ := (Deligne.s_artin K R p t v L h.1).1
  exact artin_unique h (isArtinMap L h.1 g) ▸ g
theorem exists_embedding (h : PlaceOf t v) : ∃ ι : kv v →+* PadicAlgCl p, Continuous ι ∧ ∀ x, ι (algebraMap K (kv v) x) = t x := by
  let b := Module.finBasis ℚ K
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := Set.range (t ∘ b)) fun x _ => Algebra.IsIntegral.isIntegral x
  refine (SolubleGlobalisation.extend h (.adjoin ℚ_[p] (Set.range (t ∘ b))) fun x => ?_).imp fun _ c => ⟨c.1.continuous, c.2.1⟩
  rw [← b.sum_repr x, map_sum]
  exact sum_mem fun i _ => map_rat_smul t _ _ ▸ SubfieldClass.qsmul_mem _ _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
theorem compositum (t : K →+* PadicAlgCl p) (t' : E →+* PadicAlgCl p) : ∃ (N : Type) (_ : Field N) (_ : NumberField N) (u : N →+* PadicAlgCl p) (f : K →+* N) (f' : E →+* N),
    u.comp f = t ∧ u.comp f' = t' ∧ Weil t ⊓ Weil t' ≤ Weil u := by
  have := t.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := t'.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let N := t.toRatAlgHom.fieldRange ⊔ t'.toRatAlgHom.fieldRange
  have : NumberField N := {}
  refine ⟨N, _, this, N.val.toRingHom, t.codRestrict N fun x => (le_sup_left : _ ≤ N) ⟨x, rfl⟩, t'.codRestrict N fun x => (le_sup_right : _ ≤ N) ⟨x, rfl⟩, rfl, rfl,
    fun g hg => mem_weil.2 fun x => sup_le (c := ((move g (.id _)).eqLocusField (.id _)).toIntermediateField (by simp)) ?_ ?_ x.2⟩ <;> rintro _ ⟨y, rfl⟩
  exacts [mem_weil.1 hg.1 y, mem_weil.1 hg.2 y]
theorem ascend [Footing] (f : K →+* E) (ht : t'.comp f = t) (le : Weil t ≤ Weil t') {a a'} (ha : IsArtinMap t v a) (ha' : IsArtinMap t' v' a') {ι : kv v →+* PadicAlgCl p} {ι' : kv v' →+* PadicAlgCl p}
    (c : Continuous ι) (h : ∀ x, ι (algebraMap K (kv v) x) = t x) (c' : Continuous ι') (h' : ∀ x, ι' (algebraMap E (kv v') x) = t' x) (w : Weil t) : ι' (a' ⟨w, le w.2⟩).val = ι (a w).val := by
  have := Main.Top.s_Ra_adelesLocallyCompact E
  obtain ⟨Z, A, fd, eQ, k⟩ := ArtinMapAndLocalConstantLaws.model
  have L : Laws Z.fam := ⟨(k ℚ GoodFieldModel.goodField_rat).sources.1, A, fun K _ _ => ⟨fun g => ⟨k K g, ArtinMapAndLocalConstantLaws.constants eQ K g⟩, (fd.named K).1, fun _ => ArtinMapAndLocalConstantLaws.lawsAt fd⟩⟩
  obtain ⟨M, _, _, _, _, -⟩ := WeilGroupSubfields.closure E 1
  let _ := f.toAlgebra
  let _ := ((algebraMap E M).comp f).toAlgebra
  have : IsScalarTower K E M := .of_algebraMap_eq' rfl
  have := IsGalois.tower_top_of_isGalois ℚ K M
  obtain ⟨n, hn, cn, rn⟩ := exists_norm K E M
  obtain ⟨z, hz, -⟩ := norm_atFin hn v' (a' ⟨w, le w.2⟩)
  obtain ⟨e, rfl⟩ := exists_extension t' M
  subst ht
  obtain rfl := WeilGroupSubfields.place_unique ha.1 (place_below ha'.1 (algebraMap K E))
  obtain rfl : a w = z := separate fun χ => Circle.ext (by
    have i := Hecke.isChar χ
    obtain ⟨χ', u⟩ := Hecke.exists_eta (η := (Hecke.eta χ).comp n) ⟨i.1.comp cn, fun _ => i.2 _, fun x => have ⟨y, r⟩ := rn x; (congrArg _ r).trans (i.3 y)⟩
    replace u (x : Idele E) : χ' x = χ (n x) := Circle.ext (DFunLike.congr_fun u x)
    rw [loc_apply χ z, ← hz, ← u, ← loc_apply, ← cu_eta_eq_loc, ← cu_eta_eq_loc, ← gives L ha _ _ 1 i, ← gives L ha' _ _ 1 (Hecke.isChar χ')]
    exact ((fd.base K E _ (ArtinMapAndLocalConstantLaws.weaklyAutomorphic_system_of_isChar i) (ok _) (.inr (.of_forall fun _ => rfl))).2 p _ _ (le w.2)).symm.trans
      (congrFun ((lawsAt L _).congr _ _ (ArtinMapAndLocalConstantLaws.weaklyAutomorphic_system_of_isChar (Hecke.isChar χ')) (ok _) (system_norm hn u)) _))
  obtain ⟨Q, hQ⟩ := PlaceOfEmbedding₆.place e
  obtain rfl := WeilGroupSubfields.place_unique ha'.1 (place_below hQ _)
  have := congrArg (ev Q) (hn (atFin _ (a' ⟨w, le w.2⟩)))
  rw [hz, map_prod, Fintype.prod_eq_single (IsScalarTower.toAlgHom K E M) fun σ ne => (ev_adeleMap_eq_one_iff _).2 (SteinbergRankThree.ev_atFin_ne (fun d => ne ?_) _)] at this
  · rw [← SteinbergRankThree.ev_atFin (a' _), ← (ev_iff _).1 ((congrArg _ (SteinbergRankThree.adeleMap_comp₂ f _ _)).symm.trans this), ← SteinbergRankThree.ev_atFin (a w)]
    exact ext_both (f := fun x => ι' (ev _ (adeleMap₃ f x))) (g := fun x => ι (ev _ x)) (fun _ _ => by rw [adeleMap_both₂, ev_both, ev_both, h, h']; rfl)
      (c'.comp ((continuous_ev _).comp (continuous_adeleMap₄ _))) (c.comp (continuous_ev _)) _
  obtain ⟨y, m⟩ := ((s_fields E p _).2.1 _ _ ha'.1).1 (d ▸ place_below hQ (σ : E →+* M))
  exact AlgHom.ext fun x => e.injective ((DFunLike.congr_fun m x).symm.trans
    (mem_weil.1 (le (mem_weil (w := y).2 fun x => (DFunLike.congr_fun m (f x)).trans (congrArg e (σ.commutes x)))) x))
end ArtinMapIndependence

open ArtinMapIndependence Deligne.LocalArtinMap₄ in
theorem s_artin [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {a : Deligne.Weil t →ₜ* (SpinorDefinitions.kv v)ˣ} (ha : Deligne.IsArtinMap t v a) : St_artin t a := by
  intro K' _ _ t' v' a' e ⟨w, hw⟩ ⟨_, hw'⟩ s ha' rfl
  have W := (s_additive v t K' t' v' e s).1
  obtain ⟨ι, c', c, h', h⟩ := s
  obtain ⟨E, _, _, u, f, f', rfl, rfl, le⟩ := compositum t t'
  obtain ⟨x, hu⟩ := PlaceOfEmbedding₆.place u
  obtain ⟨b, hb, -⟩ := exists_artin hu
  obtain ⟨j, d, k⟩ := exists_embedding hu
  exact ι.injective ((ascend f' rfl ((le_inf W.ge le_rfl).trans le) ha' hb c' h' d k ⟨w, hw'⟩).symm.trans
    (ascend (ι := ι.comp e.toRingHom) f rfl ((le_inf le_rfl W.le).trans le) ha hb c h d k ⟨w, hw⟩))

end GeneralLinearForms.LocalBijection
