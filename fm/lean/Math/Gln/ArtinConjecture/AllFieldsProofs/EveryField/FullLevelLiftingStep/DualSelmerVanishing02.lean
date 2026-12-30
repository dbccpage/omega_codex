import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.MovingPlaceInertia
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.KernelFinite
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.LocalOrthogonality
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.ConjugationActionTrivial
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.ResidualTriviality
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.DualClassInertia
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.KernelClassInvariance
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.kills [Finite σ] [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {ι₀ : Type}
    [Fintype ι₀] {w₀ : ι₀ → Place p} {τ φ : ι₀ → D.k.toSubgroup} (hR : DeepRepresentatives D Z v w₀ τ φ) {a : ℕ}
    {ρ' : Representation ℤ D.k.toSubgroup (Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a))}
    (hB : IsDual H.rep ρ' AddMonoidHom.eval) {y : D.k.toSubgroup → (Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a))}
    (hy : y ∈ Z1S ρ' Z) (o : ∀ i, ∀ h ∈ H.L w₀ τ φ i, pair (W v w₀ i) AddMonoidHom.eval h y = 0)
    (g : D.k.toSubgroup) (hg : (g : 𝔾 p) ∈ D.Γ) (b : R) (hb : b ∈ 𝔟) :
    y g (Submodule.Quotient.mk ⟨b • x g, Submodule.smul_mem_smul hb (H.hx.memΓ g hg)⟩) = 0 := by
  obtain ⟨w, hwZ, hmov, hwD, hwI, φ', hφ', hgφ'⟩ := H.hF g hg
  obtain ⟨j, γ, hγ, rfl⟩ := hR.reps.surj w hwZ
  have hwp := hmov.not_mem_pPlaces
  rcases j with j | j | i
  · exact absurd (Place.smul_mem_pPlaces.2 (H.hv.mem j)) hwp
  · exact absurd (Place.smul_mem_pPlaces.2 (Place.smul_mem_pPlaces.2 (H.hv.mem j))) hwp
  set γ' : D.k.toSubgroup := ⟨γ, hγ⟩ with hγ'
  set ψ : D.k.toSubgroup := γ' * φ i * γ'⁻¹ with hψ
  have hψF : (γ • w₀ i).IsFrobQ (ψ : 𝔾 p) := by
    have h1 := (hR.deep i).isFrob.smul hγ
    have h2 : Place.Split ⊤ D.k.toSubgroup (γ • w₀ i) := fun z hz => kills_Γ_le_k D (hwD hz.1)
    exact Place.isFrob_top.1 ((h2.isFrob_iff le_top).1 h1)
  have hψΓ : (ψ : 𝔾 p) ∈ D.Γ := hwD (Place.Aux.frob_mem hψF)
  have hφΓ : ((φ i : D.k.toSubgroup) : 𝔾 p) ∈ D.Γ := hR.split i (hR.deep i).isFrob.mem_D
  set h : D.k.toSubgroup := g⁻¹ * ψ with hh
  have hhM : (h : 𝔾 p) ∈ M₂ := by
    have := M₂.mul_mem hgφ' (hwI ((Place.Aux.frob_iff hφ').1 hψF))
    simpa [h, mul_assoc] using this
  have hhΓ : (h : 𝔾 p) ∈ D.Γ := D.Γ.mul_mem (D.Γ.inv_mem hg) hψΓ
  have hgh : g * h = ψ := by simp [h]
  have hyψ : y ψ = y g := by rw [← hgh, oneCocycle_map_mul hy.1, H.kills_M₂ hR hB hy o h hhM, map_zero, add_zero]
  have m1 : b • x (ψ : 𝔾 p) ∈ IdealSmulOrder 𝒜 𝔟 := Submodule.smul_mem_smul hb (H.hx.memΓ _ hψΓ)
  have m2 : b • x ((φ i : D.k.toSubgroup) : 𝔾 p) ∈ IdealSmulOrder 𝒜 𝔟 := Submodule.smul_mem_smul hb (H.hx.memΓ _ hφΓ)
  rw [← H.kills_shift hb g h ψ hgh hg hhM hhΓ m1, ← hyψ, show y ψ = _ from kills_conj_eq hy.1 γ' (φ i)]
  set m₀ : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) := Submodule.Quotient.mk ⟨_, m2⟩ with hm₀
  have hfr := H.kills_frob hb γ' (φ i) hφΓ hψΓ m1 m2
  have hrr (m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) : H.rep γ' (H.rep γ'⁻¹ m) = m := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have eq1 := hB.equiv γ' (H.rep γ'⁻¹ (Submodule.Quotient.mk ⟨_, m1⟩))
    (y (φ i) + ρ' (φ i) (y γ'⁻¹) - y γ'⁻¹)
  change (ρ' γ' _) (H.rep γ' (H.rep γ'⁻¹ _)) = pmul _ ((y (φ i) + ρ' (φ i) (y γ'⁻¹) - y γ'⁻¹) (H.rep γ'⁻¹ _)) at eq1
  rw [hrr, hfr] at eq1
  rw [eq1]
  have hfix : H.rep (φ i) m₀ = m₀ := by
    rw [hm₀, H.rep_apply]
    congr 1
    apply Subtype.ext
    show x (φ i : 𝔾 p) * (b • x (φ i : 𝔾 p)) * (x (φ i : 𝔾 p))⁻¹ = b • x (φ i : 𝔾 p)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv_cancel_right _ _ (H.det_x (φ i).2)]
  have hN : m₀ ∈ PolyImageInKernel 𝒜 𝔟 (IsLocalRing.maximalIdeal R) (x (φ i : 𝔾 p)) :=
    Submodule.mem_map.2 ⟨⟨_, m2⟩, Submodule.smul_mem_smul hb (Algebra.self_mem_adjoin_singleton R _), rfl⟩
  have heps : ((eps p ((φ i : D.k.toSubgroup) : 𝔾 p) : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [mem_epsKer.1 ((hR.deep i).deep.2 ⟨(hR.deep i).isFrob.mem_D, (φ i).2⟩), Units.val_one]
  have eq2 := hB.equiv (φ i) m₀ (y γ'⁻¹)
  change (ρ' (φ i) (y γ'⁻¹)) (H.rep (φ i) m₀) = pmul _ ((y γ'⁻¹) m₀) at eq2
  rw [hfix, kills_pmul_one heps] at eq2
  rw [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, (H.kills_rep hR hB hy o i).2 m₀ hN hfix, zero_add, eq2,
    sub_self, map_zero]

end ArtinAllFieldsProofs.OrderLiftingStep
