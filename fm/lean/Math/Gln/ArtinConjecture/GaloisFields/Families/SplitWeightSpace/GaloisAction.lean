import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.ActionOnGenerators
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.WeightGaloisAction
open ArtinGalois.Fam ArtinGaloisProofs.rk_cyc
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam.WeightGaloisAction (PDense NormInvariantUnderConjugation PTorsor SplitWeightSpaceProduct SplitDiamondGroupPower)

theorem sum_single {r s p : ℕ} [Fact p.Prime] (ρ : Fin r → Fin s) (a : Fin r) (z : ℤ_[p]) (j : Fin s) :
    ∑ k with ρ k = j, (Pi.single a z : Fin r → ℤ_[p]) k = if ρ a = j then z else 0 := by
  simp [Pi.single_apply]

section
variable [CanP] {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') (γ : AbsGaloisRat) (hγF : γ ∈ Gal D.F)
  (hn : ∀ g ∈ Gal D.F, ∀ x ∈ D'.F, g x ∈ D'.F)

theorem sig_inv_sig_weightGenerator (v : D'.P) (x : D'.F) (u : (v.1.adicCompletionIntegers D'.F)ˣ)
    (hu : ((u : v.1.adicCompletionIntegers D'.F) : v.1.adicCompletion D'.F) = algebraMap D'.F _ x) :
    sig L γ⁻¹ (inv_mem hγF) hn (sig L γ hγF hn (QuotientGroup.mk (atv v u), 1)) = (QuotientGroup.mk (atv v u), 1) := by
  obtain ⟨v', x', u', hm, hx, hu'⟩ := gen_W L γ hγF hn v x u hu
  rw [sig_W L γ hγF hn v v' x x' u u' hm hx hu hu']
  exact sig_W L γ⁻¹ (inv_mem hγF) hn v' v x' x u' u (moves_inv₂ hm) (by rw [hx, inv_app]) hu' hu

theorem sig_inv_sig_diamondGenerator (i : Fin D'.r) (z : ℤ_[B.p]) :
    sig L γ⁻¹ (inv_mem hγF) hn (sig L γ hγF hn (1, Multiplicative.ofAdd (Pi.single i z))) =
      (1, Multiplicative.ofAdd (Pi.single i z)) := by
  rw [sig_D L γ hγF hn i _ (gen_D L γ hγF hn i).1]
  exact sig_D L γ⁻¹ (inv_mem hγF) hn _ i ((gen_D L γ hγF hn i).1.mono fun n h => moves_inv₂ h) z

theorem sig_inv (hD : PDense) :
    (sig L γ⁻¹ (inv_mem hγF) hn).comp (sig L γ hγF hn) = MonoidHom.id _ := by
  have := t2Space_weight_prod_diamond D'
  exact ext_gen hD _ _ ((sig_cont L _ _ hn).comp (sig_cont L _ _ hn)) continuous_id
    (fun v x u hu => sig_inv_sig_weightGenerator L γ hγF hn v x u hu) (fun i z => sig_inv_sig_diamondGenerator L γ hγF hn i z)
end

theorem galois_action_of_dense_of_norm (hD : PDense) (hN : NormInvariantUnderConjugation) : ArtinGalois.Fam.F12_zero.WeightGaloisActionBijective := by
  unfold ArtinGalois.Fam.F12_zero.WeightGaloisActionBijective
  intro _ B D D' c A A' f Y φ0' _
  have hγF : Y.γ ∈ Gal D.F := IntermediateField.fixingSubgroup_le D.hFK Y.hγ.1
  have hn : ∀ g ∈ Gal D.F, ∀ x ∈ D'.F, g x ∈ D'.F := Y.cF.2.2.2.1
  have := t2Space_weight_prod_diamond D'
  have := t2Space_weight_prod_diamond D
  have e1 : Y.σ = sig Y.L Y.γ hγF hn := by
    refine ext_gen hD _ _ Y.cont (sig_cont _ _ _ _) (fun v x u hu => ?_) (fun i z => ?_)
    · obtain ⟨v', x', u', hm, hx, hu'⟩ := gen_W Y.L Y.γ hγF hn v x u hu
      rw [Y.σW v v' x x' u u' hm hx hu hu', sig_W Y.L Y.γ hγF hn v v' x x' u u' hm hx hu hu']
    · rw [Y.σD i _ (gen_D Y.L Y.γ hγF hn i).1, sig_D Y.L Y.γ hγF hn i _ (gen_D Y.L Y.γ hγF hn i).1]
  have hl := sig_inv Y.L Y.γ hγF hn hD
  have hγ' : Y.γ⁻¹⁻¹ = Y.γ := inv_inv _
  have hr : (sig Y.L Y.γ hγF hn).comp (sig Y.L Y.γ⁻¹ (inv_mem hγF) hn) = MonoidHom.id _ := by
    have h2 := sig_inv Y.L Y.γ⁻¹ (inv_mem hγF) hn hD
    have e : ∀ (g : AbsGaloisRat) (hg hg' : g ∈ Gal D.F), g = Y.γ → sig Y.L g hg hn = sig Y.L Y.γ hγF hn := by
      rintro g hg hg' rfl; rfl
    rw [e _ _ (inv_mem (inv_mem hγF)) hγ'] at h2
    exact h2
  refine ⟨?_, fun x => ?_, fun z => ?_⟩
  · rw [e1]
    refine Function.bijective_iff_has_inverse.2 ⟨sig Y.L Y.γ⁻¹ (inv_mem hγF) hn, fun z => ?_, fun z => ?_⟩
    · exact DFunLike.congr_fun hl z
    · exact DFunLike.congr_fun hr z
  · rw [e1]
    show dmap D'.r B.p (πI Y.γ hγF hn) 1 = 1
    exact map_one _
  · have h3 : Y.L.ν.comp Y.σ = Y.L.ν := by
      refine ext_gen hD _ _ (Y.L.cont.comp Y.cont) Y.L.cont (fun v x u hu => ?_) (fun i z => ?_)
      · obtain ⟨v', x', u', hm, hx, hu'⟩ := gen_W Y.L Y.γ hγF hn v x u hu
        show Y.L.ν (Y.σ _) = _
        rw [Y.σW v v' x x' u u' hm hx hu hu']
        exact (hN B D D' Y.L Y.γ hγF (hn _ hγF) (hn _ (inv_mem hγF)) v v' x x' u u' hm hx hu hu').symm
      · show Y.L.ν (Y.σ _) = _
        rw [Y.σD i _ (gen_D Y.L Y.γ hγF hn i).1, Y.L.νD, Y.L.νD]
        congr 2
        funext j
        rw [sum_single, sum_single, (gen_D Y.L Y.γ hγF hn i).2]
    exact DFunLike.congr_fun h3 z
end ArtinGaloisProofs.WeightGaloisAction
