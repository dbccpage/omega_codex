import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.FormStatement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.EmbeddingsAndInertia
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.TwistSatakeParameters₂
open DworkFamily.St (Fld Gal AbsGaloisRat Qb Zb IsFrob DecompositionGroupAt Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem iso_one {x : LocalCorrespondence.LF} {n : ℕ} (V V' : LocalCorrespondence.WD x n) (hN : V'.N = V.N) (hρ : ∀ u, V'.ρ u = V.ρ u) :
    LocalCorrespondence.WD.Iso V V' :=
  ⟨1, by simp [hN], fun u => by simp [hρ u]⟩

theorem iso_trans {x : LocalCorrespondence.LF} {n : ℕ} {U V W : LocalCorrespondence.WD x n} (h1 : LocalCorrespondence.WD.Iso U V) (h2 : LocalCorrespondence.WD.Iso V W) :
    LocalCorrespondence.WD.Iso U W := by
  obtain ⟨X, hXN, hXρ⟩ := h1
  obtain ⟨Y, hYN, hYρ⟩ := h2
  refine ⟨Y * X, ?_, fun u => ?_⟩
  · rw [Units.val_mul, ← mul_assoc, hYN, mul_assoc, hXN, ← mul_assoc]
  · rw [Units.val_mul, ← mul_assoc, hYρ, mul_assoc, hXρ, ← mul_assoc]

theorem localParameter_of_iso {F : Fld} [NumberField F] {n : ℕ} {r : LocalCorrespondence.Rec} {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ}
    {V V' : LocalCorrespondence.WD (lf v) n} (h : ArtinGalois.Aut.HasFiniteLocalParameter r v φ V) (h' : LocalCorrespondence.WD.Iso V V') : ArtinGalois.Aut.HasFiniteLocalParameter r v φ V' := by
  obtain ⟨σ, hσ, hi⟩ := h
  exact ⟨σ, hσ, iso_trans hi h'⟩

theorem sph_of {F : Fld} [NumberField F] {n : ℕ} {φ ψ : RamanujanSelberg.G F n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) (h0 : ψ ≠ 0) :
    ArtinGalois.Aut.Sph φ := by
  by_contra h
  apply h0
  have hb : ArtinGalois.Aut.SatakeSpan φ = ⊥ := by
    unfold ArtinGalois.Aut.SatakeSpan
    rw [Submodule.span_eq_bot]
    intro x hx
    exact absurd hx.1 h
  rw [hb] at hψ
  exact (Submodule.mem_bot ℂ).1 hψ

theorem dec_of_img {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} {P : Ideal Zb}
    (hP : ∀ z : Zb, z ∈ P ↔ ArtinGaloisProofs.F10_two.sp (i z) < 1) {u : (lf v).W} {g : AbsGaloisRat} (hg : RegularReciprocity.St.IsWeilGroupImage i u g) :
    g ∈ DecompositionGroupAt P := by
  show g • P = P
  ext z
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hP, hP]
  have e : i (z : Qb) = u.1.1 (i ((g⁻¹ • z : Zb) : Qb)) := by
    rw [← hg]
    congr 1
    show (z : Qb) = g (g⁻¹ (z : Qb))
    simp
  rw [e]
  unfold ArtinGaloisProofs.F10_two.sp
  rw [← spectralNorm_eq_of_equiv u.1.1]

theorem P_over_p {B : Base} (D : Datum B) {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) : (B.p : 𝓞 D.F) ∈ v.asIdeal := by
  unfold Datum.P at hv
  split_ifs at hv with h
  · obtain ⟨w, ⟨P, -, hwP, hvP⟩, -, ⟨Q, -, hwQ, hvQ⟩⟩ := hv
    have h0 : (B.p : Zb) ∈ Q := by
      have := D.hvv
      rw [← hvQ] at this
      simpa [Ideal.under] using this
    have h1 : (B.p : 𝓞 D.kF) ∈ w.asIdeal := by
      rw [← hwQ]; simpa [Ideal.under] using h0
    rw [← hwP] at h1
    rw [← hvP]
    simpa [Ideal.under] using h1
  · exact absurd hv (Set.notMem_empty _)

end ArtinGaloisProofs.TwistSatakeParameters₂
