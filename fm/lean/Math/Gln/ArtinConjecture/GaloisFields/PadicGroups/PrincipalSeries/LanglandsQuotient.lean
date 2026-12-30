import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.SphericalAndToral
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.IsomorphismClasses
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesQuotient
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory

variable {x : WeilDeligneTheory.Pt} {n : ℕ}

theorem mem_congr {β : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} (e : ∀ i, (π i).Y ≃ₗ[ℂ] (π' i).Y)
    (he : ∀ i g y, e i ((π i).π g y) = (π' i).π g (e i y)) {f : GLv (Fin n) x.v → ⨂[ℂ] i, (π i).Y}
    (hf : f ∈ ParabolicInducedSpace β π 0) : (PiTensorProduct.congr e).toLinearMap.compLeft _ f ∈ ParabolicInducedSpace β π' 0 := by
  refine mem_I.2 ⟨(mem_I.1 hf).1.comp _, fun l p g k => ?_⟩
  show PiTensorProduct.congr e (f (p * g)) = act β π' 0 l (PiTensorProduct.congr e (f g))
  rw [(mem_I.1 hf).2 l p g k]
  induction f g using PiTensorProduct.induction_on with
  | smul_tprod c y => simp [act, he]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem quo_congr {β : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} (h : ∀ i, AutomorphicRepresentationsGL.IsIsomorphicRep (π' i) (π i))
    {ρ : Rp (GLv (Fin n) x.v)} (q : Quo (ParabolicInducedSpace β π' 0) ρ) : Quo (ParabolicInducedSpace β π 0) ρ := by
  choose e he using h
  have he' : ∀ i g y, (e i).symm ((π i).π g y) = (π' i).π g ((e i).symm y) := fun i g y =>
    (e i).injective (by rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply])
  obtain ⟨T, a, b⟩ := q
  let S := (PiTensorProduct.congr e).toLinearMap.compLeft (GLv (Fin n) x.v)
  let S' := (PiTensorProduct.congr fun i => (e i).symm).toLinearMap.compLeft (GLv (Fin n) x.v)
  have hSS : ∀ f, S' (S f) = f := fun f => funext fun g => by
    show PiTensorProduct.congr (fun i => (e i).symm) (PiTensorProduct.congr e (f g)) = f g
    induction f g using PiTensorProduct.induction_on with
    | smul_tprod c y => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  refine ⟨T ∘ₗ S', eq_top_iff.2 fun y _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨F, hF, rfl⟩ : y ∈ (ParabolicInducedSpace β π' 0).map T := by rw [a]; trivial
    exact ⟨S F, mem_congr e he hF, by simp only [LinearMap.comp_apply, hSS]⟩
  · have h1 : S' f ∈ ParabolicInducedSpace β π' 0 := mem_congr (fun i => (e i).symm) he' hf
    have h2 := b g _ h1
    exact h2

theorem quo_dat {β β' : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {π' : ∀ i, Rp (GLv (β'.B i) x.v)}
    {L : List (LocalHarmonicAnalysis.LinkedSegments.Cl x)} (d : LocalHarmonicAnalysis.LinkedSegments.Dat β π L) (d' : LocalHarmonicAnalysis.LinkedSegments.Dat β' π' L) {ρ : Rp (GLv (Fin n) x.v)}
    (q : Quo (ParabolicInducedSpace β' π' 0) ρ) : Quo (ParabolicInducedSpace β π 0) ρ := by
  have e := d.2.trans d'.2.symm
  obtain ⟨r, b, m, s⟩ := β
  obtain ⟨r', b', m', s'⟩ := β'
  obtain rfl : r = r' := by simpa using congrArg List.length e
  have e := congrFun (List.ofFn_injective e)
  have f := fun i => Fintype.equivOfCardEq ((LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (d.1 i)).symm.trans (e i ▸ LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (d'.1 i)))
  have k : b = b' ∘ Equiv.ofFiberEquiv f := funext fun a => (Equiv.ofFiberEquiv_map f a).symm
  obtain rfl : b = b' := k.trans (Tuple.unique_monotone (τ := 1) (k ▸ m) m')
  exact quo_congr (fun i => LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (d'.1 i) (d.1 i) (e i).symm) q

theorem isQuotient_induced_of_langlandsQuotient {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {L : List (LocalHarmonicAnalysis.LinkedSegments.Cl x)}
    {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (d : LocalHarmonicAnalysis.LinkedSegments.Dat β π L) (h : LocalHarmonicAnalysis.LinkedSegments.IsQuotientOfProduct₂ (LocalHarmonicAnalysis.LinkedSegments.cl ρ) L) :
    Quo (ParabolicInducedSpace β π 0) ρ := by
  obtain ⟨m, ρ', β', π', a, b, c, q⟩ := h
  obtain rfl : m = n := (LocalHarmonicAnalysis.LinkedSegments.Dat.sum c).symm.trans (LocalHarmonicAnalysis.LinkedSegments.Dat.sum d)
  exact AutomorphicRepresentationsGL.Lc.quo_iso (quo_dat d c q) (LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ a g b)

end ArtinGaloisProofs.PrincipalSeriesQuotient
