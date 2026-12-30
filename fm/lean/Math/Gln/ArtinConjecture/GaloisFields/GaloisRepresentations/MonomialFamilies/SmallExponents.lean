import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MonomialFamilies.VirtualDeterminants
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Traces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.MonomialFamilySmallness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem real_tensor_parameter_add (P Q R : RealParameter₄) : tensorReal (P + Q) R = tensorReal P R + tensorReal Q R := Multiset.add_bind _ _ _
theorem complex_tensor_parameter_add (P Q R : ComplexParameter₅) : tensorComplex (P + Q) R = tensorComplex P R + tensorComplex Q R := Multiset.add_bind _ _ _
theorem realTensor_sum_left {ι : Type} [Fintype ι] (P : ι → RealParameter₄) (R : RealParameter₄) : tensorReal (∑ i, P i) R = ∑ i, tensorReal (P i) R :=
  map_sum (⟨⟨fun P => tensorReal P R, rfl⟩, fun a b => real_tensor_parameter_add a b R⟩ : RealParameter₄ →+ RealParameter₄) _ _
theorem complexTensor_sum_left₂ {ι : Type} [Fintype ι] (P : ι → ComplexParameter₅) (R : ComplexParameter₅) : tensorComplex (∑ i, P i) R = ∑ i, tensorComplex (P i) R :=
  map_sum (⟨⟨fun P => tensorComplex P R, rfl⟩, fun a b => complex_tensor_parameter_add a b R⟩ : ComplexParameter₅ →+ ComplexParameter₅) _ _

theorem sumEq_tensor {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {c : Fam F}
    {φ φ' : ι → Fam F} {ψ ψ' : κ → Fam F} (hφ : ∀ i, IsTensorFamily₃ (φ i) c (φ' i)) (hψ : ∀ i, IsTensorFamily₃ (ψ i) c (ψ' i))
    (h : ArtinGalois.Par.SumEq φ ψ) : ArtinGalois.Par.SumEq φ' ψ' := by
  refine ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · simp only [fun i => ArtinGaloisProofs.e_ranks.trace_of_isTensor ((hφ i).1 v), fun i => ArtinGaloisProofs.e_ranks.trace_of_isTensor ((hψ i).1 v), ← Finset.sum_mul,
      h.1 v]
  · simp only [fun i => (hφ i).2.1 w hw, fun i => (hψ i).2.1 w hw, ← realTensor_sum_left, h.2.1 w hw]
  · simp only [fun i => (hφ i).2.2 w hw, fun i => (hψ i).2.2 w hw, ← complexTensor_sum_left₂, h.2.2 w hw]

theorem monomial_facts (hM : Main) (hB : Base) (hO : Ops) (hS : FunSum) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F : DworkFamily.St.Fld} [NumberField F] {θ : Fam F} (hθ : Monomial r θ) :
    (∀ v m (A : WD (lf v) m), A.Irr → ArtinGalois.EL.hom (θ.fin v) A ≠ 0 → ∀ u, ‖(A.ρ u).det‖ = 1) ∧
    ((∀ v hv, Unit0R (θ.re v hv)) ∧ ∀ v hv, Unit0C (θ.co v hv)) ∧
    Small θ ∧ HasAutomorphicDeterminant r θ ∧ Functional ε r θ := by
  obtain ⟨E, hE, h, χ, c, hn, hc, hind⟩ := hθ
  letI := ArtinGalois.Top.alg h
  have hsph : Sph χ.φ := ArtinGaloisProofs.e_r1.sph_one hB.hk χ hn
  have hsum : IsSum (single χ) := ⟨fun _ => rfl, fun _ => hsph⟩
  have hof : OfSum r (single χ) c := ((hO.1 a ε r hL E E).2.2.2.2.2 χ c).2 hc
  have hcn : c.n = 1 := by
    obtain ⟨h', -⟩ := hc
    omega
  refine ⟨fun v m A hA hh => ind_constituent hM.llc c θ hind hcn (fun w z => char_det hM.compOne hL hn hc w z) v A hA hh,
    ind_inf c θ hind (char_inf hM.compOne hL hn hc).1 (char_inf hM.compOne hL hn hc).2,
    ((hO.2.1 a ε r hL F E).1 c θ hind).1 (hM.small a ε r hL E (single χ) c hsum hof),
    ((hO.2.1 a ε r hL F E).1 c θ hind).2.1 ((hM.comp a ε r hL E (single χ) fun _ => hsph).2 c hof).2.2.1,
    (hS a ε r hL F E (single χ) (single χ) c c c hsum hsum hof hof).2.2 θ hind⟩

theorem exists_detOK (hM : Main) (hB : Base) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (F : Type) [Field F] [NumberField F] : ∃ c : Fam F, HasAutomorphicDeterminant r c := by
  let o : RamanujanSelberg.Form F := ⟨1, one_pos, fun _ => 1, ArtinGaloisProofs.e_tw.cusp_one⟩
  have ho : Sph o.φ := ArtinGaloisProofs.e_r1.sph_one hB.hk o rfl
  obtain ⟨c, hc⟩ := (hM.comp a ε r hL F (single o) fun _ => ho).1
  exact ⟨c, ((hM.comp a ε r hL F (single o) fun _ => ho).2 c hc).2.2.1⟩

theorem main (hM : Main) (hB : Base) (hO : Ops) (hS : FunSum) : MonomialSmallFunctional := by
  intro a ε r hL F _ V hV
  obtain ⟨hN, k, l, θ, θ', hθ, hθ', hsum⟩ := hV
  have f := fun i => monomial_facts hM hB hO hS hL (hθ i)
  have f' := fun j => monomial_facts hM hB hO hS hL (hθ' j)
  have hsm : Small V := small_of V θ θ' hN hsum (fun i v m A => (f i).1 v m A) fun i => (f i).2.1
  have hex := (hO.1 a ε r hL F F).1
  have keep := hO.2.1 a ε r hL F F
  refine ⟨hsm, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := exists_detOK hM hB hL F
    exact detOK_of_virtual_sum (fun φ ψ => (hex φ ψ).2.2.1) (fun φ => (hex φ φ).2.1) (fun φ ψ η h => (keep.2.2.2.1 φ ψ η h).1)
      (fun φ η h => ((keep.2.2.2.2.1 φ η).1 h).2) c hc V θ θ' (fun i => (f i).2.2.2.1) (fun j => (f' j).2.2.2.1) hsum
  · rintro η ⟨χ, c, hn, hc, hη⟩
    choose t ht using fun i => (hex (θ i) c).1
    choose t' ht' using fun j => (hex (θ' j) c).1
    have tw : ∀ φ ψ : Fam F, Small φ → IsTensorFamily₃ φ c ψ → Poly ψ := fun φ ψ h1 h2 =>
      (keep.2.2.2.2.1 ψ ψ).2.2 ((keep.2.2.2.2.1 φ ψ).2.1 ⟨χ, c, hn, hc, h2⟩ h1)
    refine (hO.2.2.2.2 a ε r hL F F).1 k l η t t' ?_ (tw V η hsm hη)
      (fun i => ⟨tw _ _ (f i).2.2.1 (ht i), (f i).2.2.2.2 _ ⟨χ, c, hn, hc, ht i⟩⟩)
      (fun j => ⟨tw _ _ (f' j).2.2.1 (ht' j), (f' j).2.2.2.2 _ ⟨χ, c, hn, hc, ht' j⟩⟩)
    refine sumEq_tensor (c := c) ?_ ht hsum
    rintro (_ | j)
    · exact hη
    · exact ht' j

end ArtinGaloisProofs.MonomialFamilySmallness

theorem ArtinGalois.LocalConstantReductions.monomialSmallReduction_holds : ArtinGalois.LocalConstantReductions.MonomialSmallReduction := fun _ hM hB hO hS => ArtinGaloisProofs.MonomialFamilySmallness.main hM hB hO hS
