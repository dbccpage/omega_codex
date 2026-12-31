import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.KindExtension
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMeasure.BoxDensity
import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.ChangeOfVariables
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourResidueLimit
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem groupPairFactor_inl_eq_prod (ξ : KindPoint B) (p : B.Form) (s : ℂ) :
    pfG W 0 ξ (.inl p, s) = ((kindPointMembers ξ).map fun u => W.pf 0 u (p, s)).prod := by
  simp [pfG, kindPointMembers]

theorem groupPairFactor_inr_eq_mul (ξ : KindPoint B) (p p' : B.Form) (w s : ℂ) :
    pfG W 0 ξ (.inr (p, p', w), s) = pfG W 0 ξ (.inl p, s) * pfG W 0 ξ (.inl p', s - w) := by
  simp [pfG, kindPointMembers, List.prod_map_mul]

theorem continuousAt_groupPairFactor_inl {ξ : KindPoint B} {p : B.Form} {s0 : ℂ} (h : ∀ u ∈ kindPointMembers ξ, ContinuousAt (fun s => W.pf 0 u (p, s)) s0) :
    ContinuousAt (fun s => pfG W 0 ξ (.inl p, s)) s0 := by
  simp only [groupPairFactor_inl_eq_prod]
  exact tendsto_list_prod _ h

theorem continuousAt_pairFactor (ax : W.Ax c) {u : Ptc B} {p : B.Form} {s0 : ℂ} (hr : B.rank u.1 ≤ c.R) (hp : B.rank p ≤ c.R)
    (c1 : -c.ϑ ≤ (0 - u.2 - s0).re) (c1' : 0 - u.2 - s0 ≠ 0)
    (c2 : -c.ϑ ≤ (0 + u.2 + s0).re) (c2' : 0 + u.2 + s0 ≠ 0)
    (c3 : -c.ϑ ≤ (0 + u.2 - s0).re) (c3' : W.DL u.1 p (0 + u.2 - s0) ≠ 0) (c3'' : u.1 = p → 0 + u.2 - s0 ≠ 0)
    (c4 : -c.ϑ ≤ (0 + s0 - u.2).re) (c4' : W.DL p u.1 (0 + s0 - u.2) ≠ 0) (c4'' : p = u.1 → 0 + s0 - u.2 ≠ 0) :
    ContinuousAt (fun s => W.pf 0 u (p, s)) s0 := by
  have hs : B.rank (B.star u.1) ≤ c.R := (ax.a4.star u.1).2.1.le.trans hr
  have hs' : B.rank (B.star p) ≤ c.R := (ax.a4.star p).2.1.le.trans hp
  unfold TowerWithFamilies.pf
  refine (((continuousAt_DL_comp ax hs hp (f := fun s => 0 - u.2 - s) (by fun_prop) c1 fun _ => c1').mul
    (continuousAt_DL_comp ax hr hs' (f := fun s => 0 + u.2 + s) (by fun_prop) c2 fun _ => c2')).mul
    ((continuousAt_DL_comp ax hr hp (f := fun s => 0 + u.2 - s) (by fun_prop) c3 c3'').inv₀ c3')).mul
    ((continuousAt_DL_comp ax hp hr (f := fun s => 0 + s - u.2) (by fun_prop) c4 c4'').inv₀ c4')

theorem groupPairFactor_zero_symm (h4 : W.A4 c) (hS : ArtinGalois.A6.Symm) {ξ ξ' : KindPoint B}
    (h : ∀ u ∈ kindPointMembers ξ, B.rank u.1 ≤ c.R ∧ |u.2.re| ≤ c.ϑ / 2) (h' : ∀ u ∈ kindPointMembers ξ', B.rank u.1 ≤ c.R ∧ |u.2.re| ≤ c.ϑ / 2) :
    pfG W 0 ξ ξ' = pfG W 0 ξ' ξ := by
  unfold pfG
  rw [ArtinGaloisProofs.MatchingCount.prod_prod_swap]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  congr 1
  exact List.map_congr_left fun a ha => ArtinGaloisProofs.MatchingCount.pairFactor_zero_symm h4 hS (h a ha) (h' b hb)

theorem coe_flatMap_members_eq_sum {m : ℕ} (p : Fin m → Prop) [DecidablePred p] [Fintype {a // p a}] (f : Fin m → KindPoint B) :
    (((((Finset.univ : Finset {a // p a}).sort).map fun a => f a.1).flatMap kindPointMembers : List (Ptc B)) : Multiset (Ptc B)) =
      ∑ j ∈ Finset.univ.filter p, ((kindPointMembers (f j) : List (Ptc B)) : Multiset (Ptc B)) := by
  rw [← Multiset.coe_bind, ← Multiset.map_coe, Finset.sort_eq, Multiset.bind_map]
  rw [Finset.sum_subtype (p := p) (Finset.univ.filter p) (by simp) (fun j => ((kindPointMembers (f j) : List (Ptc B)) : Multiset (Ptc B)))]
  rfl

end ArtinGaloisProofs.ContourResidueLimit
