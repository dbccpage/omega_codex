import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.Part02
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Main
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section RDbT
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F) {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {σ : Au l}

theorem exists_galois_algebraMap_eq_const (hR : M.IsRationalAction k τ) (hσ : IsIsometryFixingField k σ) (c : Ω) :
    ∃ c', (τ σ).σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ b.j c' = σ (b.j c) ∧ (c ∈ b.O ↔ c' ∈ b.O) := by
  obtain ⟨c', h1, h2⟩ := hR.1.cst σ hσ c
  refine ⟨c', h1, h2, ?_⟩
  rw [b.ok.2.2.1 c, b.ok.2.2.1 c', h2, hσ.1]

theorem preservesIntegralConstants_of_ra_of_gk (hR : M.IsRationalAction k τ) (hσ : IsIsometryFixingField k σ) : PreservesIntegralConstants b M.t (τ σ).σ :=
  preservesIntegralConstants_of_kAut b M.t (τ σ) (fun c => by
    obtain ⟨c', h1, -, h3⟩ := exists_galois_algebraMap_eq_const M hR hσ c
    exact ⟨c', h1, h3⟩) (hR.2 σ hσ).1

theorem mem_part_iff_galois_symm_mem (hR : M.IsRationalAction k τ) (hσ : IsIsometryFixingField k σ) (i : Fin M.n) :
    ∀ z, z ∈ M.V i ↔ (τ σ).σ.symm z ∈ M.V i := fun z => by
  have h := (hR.2 σ hσ).2.1 i ((τ σ).σ.symm z)
  rw [RingEquiv.apply_symm_apply] at h
  exact h

def GaloisPartFieldEquiv (hR : M.IsRationalAction k τ) (hσ : IsIsometryFixingField k σ) (i : Fin M.n) : M.Fb i ≃+* M.Fb i :=
  ComponentResidueFieldEquiv M (τ σ).σ i i (mem_part_iff_galois_symm_mem M hR hσ i)

theorem red_galois_eq_galoisPartFieldEquiv (hR : M.IsRationalAction k τ) (hσ : IsIsometryFixingField k σ) (i : Fin M.n) (a : F) :
    M.red i ((τ σ).σ a) = GaloisPartFieldEquiv M hR hσ i (M.red i a) :=
  red_map_eq_componentResidueFieldEquiv M _ i i _ a

theorem galoisPartFieldEquiv_algebraMap (hR : M.IsRationalAction k τ) (hσ : IsIsometryFixingField k σ) (i : Fin M.n) (c c' : b.O)
    (hc : (τ σ).σ (algebraMap Ω F c.1) = algebraMap Ω F c'.1) :
    GaloisPartFieldEquiv M hR hσ i (algebraMap κ _ (b.r c)) = algebraMap κ _ (b.r c') :=
  componentResidueFieldEquiv_algebraMap_r M _ i i _ c c' hc

def GaloisPartAutomorphism (hR : M.IsRationalAction k τ) (hσ : IsIsometryFixingField k σ) (i : Fin M.n) : ConstantPreservingAut₃ κ (M.Fb i) where
  σ := GaloisPartFieldEquiv M hR hσ i
  keep := by
    intro c
    obtain ⟨c0, rfl⟩ := b.ok.2.1 c
    obtain ⟨c', h1, -, h3⟩ := exists_galois_algebraMap_eq_const M hR hσ c0.1
    exact ⟨b.r ⟨c', h3.1 c0.2⟩, galoisPartFieldEquiv_algebraMap M hR hσ i c0 ⟨c', h3.1 c0.2⟩ h1⟩
  keep_symm := exists_componentResidueFieldEquiv_symm_algebraMap M (preservesIntegralConstants_of_ra_of_gk M hR hσ) i i (mem_part_iff_galois_symm_mem M hR hσ i)

theorem discTransport_eq_push_galoisPartAutomorphism (hR : M.IsRationalAction k τ) (hσ : IsIsometryFixingField k σ) (w : M.SpecialFibrePlace) :
    DiscTransport M (preservesIntegralConstants_of_ra_of_gk M hR hσ) w w.1 (mem_part_iff_galois_symm_mem M hR hσ w.1) =
      ⟨w.1, HPlace.push (GaloisPartAutomorphism M hR hσ w.1) w.2⟩ := rfl

end RDbT
end PadicSections.G.LocalCurveModels
