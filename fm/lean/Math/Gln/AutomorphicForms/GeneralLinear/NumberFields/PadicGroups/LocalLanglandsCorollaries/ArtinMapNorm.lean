import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

namespace TransfersLc
open GeneralLinearForms.Deligne GeneralLinearForms.Deligne.LocalArtinMap₄ GeneralLinearForms.WeilForms ArtinMapIndependence
open GaussianFoundations.Ideles (Adele Idele atFin continuous_ev)
open Maass.Legs.ReciprocityClassField.ClassField (adeleMap₃ adeleMap_both₂ ev_both ext_both continuous_adeleMap₄ below ev_adeleMap_eq_one_iff)
variable {K E M : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Field M] [NumberField M] {p : Nat.Primes} {v : Pl K} {w : Pl E} {Q : Pl M} {t : K →+* PadicAlgCl p} {t' : E →+* PadicAlgCl p}
theorem through {f : E →+* M} {ι : kv w →+* PadicAlgCl p} {j : kv Q →+* PadicAlgCl p} (c : Continuous ι) (d : Continuous j) (h : ∀ x, j (algebraMap M (kv Q) (f x)) = ι (algebraMap E (kv w) x))
    (y : (kv w)ˣ) : j (GaussianFoundations.Ideles.ev Q (adeleMap₃ f (atFin w y).val)) = ι y.val := by
  rw [← SteinbergRankThree.ev_atFin y]
  exact ext_both (f := fun x => j (GaussianFoundations.Ideles.ev Q (adeleMap₃ f x))) (g := fun x => ι (GaussianFoundations.Ideles.ev w x)) (fun _ _ => by rw [adeleMap_both₂, ev_both, ev_both, h])
    (d.comp ((continuous_ev _).comp (continuous_adeleMap₄ _))) (c.comp (continuous_ev _)) _
variable [Algebra K E] (ht : t'.comp (algebraMap K E) = t) {a a'} (ha : IsArtinMap t v a) (ha' : IsArtinMap t' w a') (u : Weil t) (m : u.1 ∈ Weil t')
include ht ha ha'
theorem idele [Footing] [Algebra E M] [Algebra K M] [IsScalarTower K E M] [IsGalois K M] : ∃ n : Idele E →* Idele K, IsNorm M n ∧ n (atFin w (a' ⟨u, m⟩)) = atFin v (a u) := by
  obtain ⟨Z, A, fd, eQ, k⟩ := ArtinMapAndLocalConstantLaws.model
  have L : Laws Z.fam := ⟨(k ℚ GoodFieldModel.goodField_rat).sources.1, A, fun K _ _ => ⟨fun g => ⟨k K g, ArtinMapAndLocalConstantLaws.constants eQ K g⟩, (fd.named K).1, fun _ => ArtinMapAndLocalConstantLaws.lawsAt fd⟩⟩
  obtain ⟨n, hn, cn, rn⟩ := exists_norm K E M
  obtain ⟨z, hz, -⟩ := norm_atFin hn w (a' ⟨u, m⟩)
  subst ht
  obtain rfl := WeilGroupSubfields.place_unique ha.1 (place_below ha'.1 (algebraMap K E))
  refine ⟨n, hn, hz.trans (congrArg _ (separate fun χ => Circle.ext ?_).symm)⟩
  have i := Hecke.isChar χ
  obtain ⟨χ', k⟩ := Hecke.exists_eta (η := (Hecke.eta χ).comp n) ⟨i.1.comp cn, fun _ => i.2 _, fun x => have ⟨y, r⟩ := rn x; (congrArg _ r).trans (i.3 y)⟩
  replace k (x : Idele E) : χ' x = χ (n x) := Circle.ext (DFunLike.congr_fun k x)
  rw [loc_apply χ z, ← hz, ← k, ← loc_apply, ← cu_eta_eq_loc, ← cu_eta_eq_loc, ← gives L ha _ _ 1 i, ← gives L ha' _ _ 1 (Hecke.isChar χ')]
  exact ((fd.base K E _ (ArtinMapAndLocalConstantLaws.weaklyAutomorphic_system_of_isChar i) (ok _) (.inr (.of_forall fun _ => rfl))).2 p _ _ m).symm.trans
    (congrFun ((lawsAt L _).congr _ _ (ArtinMapAndLocalConstantLaws.weaklyAutomorphic_system_of_isChar (Hecke.isChar χ')) (ok _) (system_norm hn k)) _)
theorem norm [Footing] {ι : kv v →+* PadicAlgCl p} {ι' : kv w →+* PadicAlgCl p} (c : Continuous ι) (c' : Continuous ι') (h : ι.comp (algebraMap K (kv v)) = t) (h' : ι'.comp (algebraMap E (kv w)) = t') :
    ι (a u).val = ∏ᶠ b : Weil t ⧸ (Weil t').subgroupOf (Weil t), b.out.1 • ι' (a' ⟨u, m⟩).val := by
  obtain ⟨M, _, _, _, _, -⟩ := WeilGroupSubfields.closure E 1
  let _ := ((algebraMap E M).comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E M := .of_algebraMap_eq' rfl
  have := IsGalois.tower_top_of_isGalois ℚ K M
  obtain ⟨n, hn, hz⟩ := idele (M := M) ht ha ha' u m
  have := WeilGroupSubfields.finiteIndex t'
  have := Fintype.ofFinite (Weil t ⧸ (Weil t').subgroupOf (Weil t))
  obtain ⟨e, rfl⟩ := exists_extension t' M
  subst ht
  obtain ⟨Q, hQ⟩ := PlaceOfEmbedding₆.place e
  obtain ⟨j, d, k⟩ := exists_embedding hQ
  obtain ⟨s, hs⟩ := WeilGroupSubfields.exists_hom (K := K) e
  rw [← through (f := algebraMap K M) c d fun x => (k _).trans (DFunLike.congr_fun h x).symm, ← hz, hn, map_prod, map_prod, finprod_eq_prod_of_fintype]
  refine (Fintype.prod_of_injective (fun b => (s b.out).toAlgHom.comp (IsScalarTower.toAlgHom K E M)) (fun b b' z => ?_) _ _ (fun σ z => ?_) fun b => ?_).symm
  · rw [← b.out_eq, ← b'.out_eq]
    refine QuotientGroup.eq.2 (mem_weil.2 fun x => (mul_smul b.out.1⁻¹ b'.out.1 _).trans (inv_smul_eq_iff.2 ?_))
    exact (hs _ _).symm.trans ((congrArg e (DFunLike.congr_fun z x).symm).trans (hs _ _))
  · rw [(ev_adeleMap_eq_one_iff _).2 (SteinbergRankThree.ev_atFin_ne (fun o => z ?_) _), map_one]
    obtain ⟨y, r⟩ := WeilGroupSubfields.conjugate ha'.1 (o ▸ place_below hQ (σ : E →+* M))
    obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul ((Weil (e.comp (algebraMap E M))).subgroupOf (Weil ((e.comp (algebraMap E M)).comp (algebraMap K E))))
      ⟨y, mem_weil.2 fun x => (DFunLike.congr_fun r _).trans (congrArg e (σ.commutes x))⟩
    refine ⟨_, AlgHom.ext fun x => e.injective ((hs _ _).trans ((congrArg (·.1 • _) hg).trans ((mul_smul y g.1.1 _).trans ?_)))⟩
    exact (congrArg (y • ·) (mem_weil.1 g.2 x)).trans (DFunLike.congr_fun r x)
  · exact (through (ι := (MulSemiringAction.toRingHom _ _ b.out.1).comp ι')
      ((AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom _ _ b.out.1) (QuaternionForms.Local.Fields.norm_act _)).continuous.comp c') d
      (fun x => (k _).trans ((hs _ _).trans (congrArg (b.out.1 • ·) (DFunLike.congr_fun h' x).symm))) _).symm
end TransfersLc

end GeneralLinearForms.LocalBijection
