import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LinkedForms.WeilDeligneIrreducibility
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding

set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped NumberField Classical Pointwise Matrix
open NumberField DworkFamily.St
open ArtinGalois.Data (I1 I2 I3 I4 stepWeights Break HasStepHodgeTateWeights)
noncomputable section
namespace ArtinGaloisProofs.IrreducibilityTransfer₂

variable {p : ℕ} [Fact p.Prime]

theorem conj_res {j j' : Qb →+* Ql p} {γ : Γ p} (h : ∀ x, j' x = γ (j x)) (δ : Γ p) :
    res j' (γ * δ * γ⁻¹) = res j δ := by
  refine AlgEquiv.ext fun x => j'.injective ?_
  refine (PadicHodge.res_spec j' (γ * δ * γ⁻¹) x).trans ?_
  rw [h, h]
  have e : j (res j δ x) = δ (j x) := PadicHodge.res_spec j δ x
  rw [e]
  change γ (δ (γ⁻¹ (γ (j x)))) = γ (δ (j x))
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

theorem weil_lift {k : Fld} [NumberField k] (hLS : RegularReciprocity.St.LocalComponentsWellDefined) {v : RamanujanSelberg.Pl k} {P : Ideal Zb} (hP : P.IsMaximal)
    (hv : v.asIdeal = P.under (𝓞 k)) (hp : (p : Zb) ∈ P) {m : ℕ} (hq : qN k P = p ^ m) {j' : Qb →+* Ql p} (hj : Ind j' P) :
    ∃ i, RegularReciprocity.St.Over v i ∧ RegularReciprocity.St.InduceSamePrime i j' P ∧
      ∀ w, ∃ γ ∈ localGaloisSubgroup j' k P, RegularReciprocity.St.IsWeilGroupImage i w (res j' γ) ∧ ∃ a c, PadicHodge.Deg γ a c := by
  obtain ⟨-, ⟨i₀, hi₀⟩, -, -, hL⟩ := hLS.2 k v
  have hpv : (p : 𝓞 k) ∈ v.asIdeal := by
    rw [hv, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hp
  obtain ⟨j₀, P₀, hS₀, hv₀, -⟩ := hL p i₀ hi₀ hpv
  have : P₀.IsPrime := (PadicHodge.Ind.max hS₀.1).isPrime
  have := hP.isPrime
  obtain ⟨g, hg, hgP⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F k P₀ P (hv₀.symm.trans hv)
  let i : Qb →+* (LocalCorrespondence.lf v).Kb := i₀.comp (g⁻¹ : AbsGaloisRat).toAlgHom.toRingHom
  have hi : RegularReciprocity.St.Over v i := fun a => by
    show i₀ (g⁻¹ (a : Qb)) = _
    rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 (inv_mem hg) _ a.2]
    exact hi₀ a
  have hsame : RegularReciprocity.St.InduceSamePrime i j' P := ⟨hj, fun z => by
    rw [hgP, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact hS₀.2 (g⁻¹ • z)⟩
  obtain ⟨j₁, P₁, hS₁, -, hw⟩ := hL p i hi hpv
  obtain rfl : P₁ = P := Ideal.ext fun z => (hS₁.2 z).trans (hsame.2 z).symm
  obtain ⟨γ, hγ⟩ := (PadicHodge.trans p).conj P₁ j₁ j' hS₁.1 hj
  refine ⟨i, hi, hsame, fun w => ?_⟩
  obtain ⟨δ, ⟨hmem, himg, hdeg⟩, -⟩ := hw w
  refine ⟨γ * δ * γ⁻¹, ?_, ?_, ((m : ℤ) * LocalCorrespondence.LF.deg w).toNat, (-((m : ℤ) * LocalCorrespondence.LF.deg w)).toNat,
    EichlerShimuraIwahori.LocalPropertyConjugation.deg_conj.2 (hdeg m _ _ hq (by omega))⟩
  · simp only [localGaloisSubgroup, Subgroup.mem_comap] at hmem ⊢
    rw [conj_res hγ]
    exact hmem
  · rw [conj_res hγ]
    exact himg

variable {b κ n : ℕ}

theorem no_break (hB : ∀ (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p (2 * b + 1)) r N,
      (∀ γ, HasHodgeTateWeightMultiset H U γ (stepWeights b κ)) → PadicHodge.IsWeilDeligneRepOf H U r N →
      (∀ V : Submodule (PadicHodge.Qp p) (Fin (2 * b + 1) → PadicHodge.Qp p),
        (∀ g ∈ H, (∃ a c, PadicHodge.Deg g a c) → ∀ v ∈ V, (r g) *ᵥ v ∈ V) → (∀ v ∈ V, N *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) →
      ∀ i, ¬ Break H U κ i)
    (hn : n = 2 * b + 1) {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k} {i : Qb →+* (LocalCorrespondence.lf v).Kb} {ι : Ql p ≃+* ℂ}
    (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (hV : V.Irr) {ρ : Rep p n} {j' : Qb →+* Ql p} {P : Ideal Zb}
    (hS : RegularReciprocity.St.InduceSamePrime i j' P) (hT : ∀ w, ∃ γ ∈ localGaloisSubgroup j' k P, RegularReciprocity.St.IsWeilGroupImage i w (res j' γ) ∧ ∃ a c, PadicHodge.Deg γ a c)
    (hW : RegularReciprocity.St.IsWeilDeligneAtP True ι ρ i V 0) (hH : ∀ γ, HasHodgeTateWeightMultiset (localGaloisSubgroup j' k P) (pullbackToLocalGalois j' ρ) γ (stepWeights b κ)) (a : ℕ) :
    ¬ Break (localGaloisSubgroup j' k P) (pullbackToLocalGalois j' ρ) κ a := by
  obtain ⟨r, N, hwd, -, hfull⟩ := hW j' P hS
  obtain ⟨u, X, hu, hc, -, -, hr⟩ := hfull trivial
  subst hn
  refine hB _ _ r N hH hwd (fun W hW' _ => ?_) a
  refine irr_move ι V hV u X hu (fun w => (hc w).eq) r {γ | γ ∈ localGaloisSubgroup j' k P ∧ ∃ a c, PadicHodge.Deg γ a c} (fun w => ?_) W
    fun γ hγ => hW' γ hγ.1 hγ.2
  obtain ⟨γ, hγ, him, hd⟩ := hT w
  exact ⟨γ, ⟨hγ, hd⟩, hr γ hγ w him⟩

theorem claims {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} (d4 : I4 d3) (hLS : RegularReciprocity.St.LocalComponentsWellDefined)
    (hB : ∀ (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p (2 * d3.b + 1)) r N,
      (∀ γ, HasHodgeTateWeightMultiset H U γ (stepWeights d3.b d4.κ)) → PadicHodge.IsWeilDeligneRepOf H U r N →
      (∀ V : Submodule (PadicHodge.Qp p) (Fin (2 * d3.b + 1) → PadicHodge.Qp p),
        (∀ g ∈ H, (∃ a c, PadicHodge.Deg g a c) → ∀ v ∈ V, (r g) *ᵥ v ∈ V) → (∀ v ∈ V, N *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) →
      ∀ i, ¬ Break H U d4.κ i)
    (hst : HasStepHodgeTateWeights d2.k d3.b d4.κ d4.r) : d4.Claims := by
  have := d4.cm
  intro j' hj a
  let v : RamanujanSelberg.Pl d2.k := RegularReciprocity.WeilDeligneComparison₂.placeUnder₃ d3.v1 d3.o1.1
  obtain ⟨σ, hσ, hsc⟩ := d4.linked.sc1 v rfl
  obtain ⟨-, -, ⟨A, ε, rc, hL⟩, -⟩ := hLS.1
  obtain ⟨i, hi, hS, hT⟩ := weil_lift (m := 2) hLS (v := v) d3.o1.1 rfl d3.o1.2 d3.deg1 hj
  have hpv : (p : 𝓞 d2.k) ∈ v.asIdeal := by
    show _ ∈ d3.v1.under _
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact d3.o1.2
  refine no_break hB d4.linked.rank (rc _ _ σ) ?_ hS hT
    ((d4.linked.bel.2.2.2 A ε rc hL v σ i hσ hi).2 hpv) (hst d3.v1 d3.o1 j' hj).2 a
  exact (hL.2.2.sc _ _ σ d4.f.pos).1 hsc

end ArtinGaloisProofs.IrreducibilityTransfer₂
