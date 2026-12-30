import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.CoprimeTorsion
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOnPoints

noncomputable section
open Classical Polynomial

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.ArtinSchreierPicard

theorem LtL_B3_S3j (hB2 : B2) (hTB : ArtinSchreierPicard.PicardTorsionBasisExists) (hE2 : E2) (hE3 : E3) {l : ℕ} {κ F : Type} [Field κ] [Field F]
    [Algebra κ F] (hX : IsConstantFieldExtension₄ l κ F κ F) {a : κ} {ε : ℤˣ} {f n N : ℕ} (u0 u0' : Fin n → PtL a F) (s0 : ConstantPreservingAut₃ κ F)
    (hS : IsSupersingularParameter l ε a) (hf : 0 < f) (hN : 0 < N) (hFo : IsFrobeniusWithFiniteOrbits (F := F) (l ^ (2 * f)) s0)
    (hu : ∀ i, HasCoordsIn₂ {z | s0.σ z = z} (u0 i) ∧ HasCoordsIn₂ {z | s0.σ z = z} (u0' i)) (hNc : ∀ i, IsNonconstantPoint a (u0 i))
    (hcl3 : ∀ v0 : PtL a F, ∀ x ∈ P0 κ F, pu a v0 (N • x - ∑ i, pl a (u0 i) (pu a (u0' i) x)) = 0)
    (μ c : Polynomial ℤ) (r : ℕ)
    (hμ : ∀ (x : Pic κ F) (M : ℕ), ¬ l ∣ M → M • x = 0 →
      aeval ((Pic.push s0).toIntLinearMap : Module.End ℤ (Pic κ F)) μ x = 0)
    (hμc : μ = (X - C ((((ε : ℤ) * l) ^ f))) ^ r * c) :
    ∀ (x : Pic κ F) (M : ℕ), ¬ l ∣ M → M • x = 0 →
      aeval ((Pic.push s0).toIntLinearMap : Module.End ℤ (Pic κ F)) c
        (N • x - ∑ i, pl a (u0 i) (pu a (u0' i) x)) = 0 := by
  obtain ⟨hl, hch, hac, hFb, -, hF, -, -, -⟩ := id hX
  have := hch
  have := hac
  set ka : ℤ := ((ε : ℤ) * l) ^ f
  let e0 : Pic κ F →+ Pic κ F := N • AddMonoidHom.id _ - ∑ i, (pl a (u0 i)).comp (pu a (u0' i))
  have he0 : ∀ x, e0 x = N • x - ∑ i, pl a (u0 i) (pu a (u0' i) x) := fun x => by
    simp [e0]
  have hs : ∀ d, s0.σ (algebraMap κ F d) = algebraMap κ F (d ^ l ^ (2 * f)) := hFo.1
  have hpu : ∀ i x, pu a (u0' i) (Pic.push s0 x) = ka • pu a (u0' i) x := fun i x =>
    pu_push_eq_frobenius_smul (κ := κ) (K := κ) (L := F) hE2 hF hS f s0 hs (u0' i) (hu i).2 x
  have hpl : ∀ i P, Pic.push s0 (pl a (u0 i) P) = pl a (u0 i) (ka • P) := fun i P =>
    push_pl_eq_pl_smul (κ := κ) (K := κ) (L := F) hE3 hF hl hS f s0 hs (u0 i) (hu i).1 (hNc i) P
  have hcomm : ∀ x, e0 (Pic.push s0 x) = Pic.push s0 (e0 x) := by
    intro x
    rw [he0, he0, map_sub, map_nsmul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hpu, hpl]
  have hP0 : ∀ (p : ℕ), p.Prime → ∀ t : Pic κ F, (∃ m : ℕ, p ^ m • t = 0) → t ∈ P0 κ F := by
    rintro p hp t ⟨m, hm⟩
    exact mem_p0_of_torsion hF t (p ^ m) (Nat.one_le_pow _ _ hp.pos) hm
  let A : Pic κ F →+ Pic κ F :=
    (aeval ((Pic.push s0).toIntLinearMap : Module.End ℤ (Pic κ F)) c).toAddMonoidHom.comp e0
  have hpp : ∀ p : ℕ, p.Prime → p ≠ l → ∀ (r' : ℕ) (x : Pic κ F), p ^ r' • x = 0 → A x = 0 := by
    intro p hp hpl' r' x hx
    have : Fact p.Prime := ⟨hp⟩
    have hp0 : (p : κ) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff κ l p]
      intro h
      exact hpl' ((Nat.prime_dvd_prime_iff_eq hl hp).1 h).symm
    obtain ⟨T⟩ := hTB p κ F (Or.inr hFb) hF hp0
    obtain ⟨C0, hC0⟩ := hB2 l p f κ F a ε s0 hX hp hpl' hf hS hFo
    have key := aeval_eq_zero_on_prime_power_torsion (Pic.push s0) e0 p N ka r c μ (by omega) hp.ne_zero hcomm
      (fun t ht => by
        have htP := hP0 p hp t ht
        have h0 : ∀ i, pu a (u0' i) (e0 t) = 0 := fun i => by rw [he0]; exact hcl3 (u0' i) t htP
        rw [he0 (e0 t)]
        simp [h0])
      ⟨C0, fun t ht => by
        obtain ⟨m, hm⟩ := ht
        have htP := hP0 p hp t ⟨m, hm⟩
        obtain ⟨y, hy1, hy2⟩ := hC0 (e0 t) m (by rw [← map_nsmul, hm, map_zero])
          (fun v => by rw [he0]; exact hcl3 v t htP)
        exact ⟨y, ⟨m, hy2⟩, hy1⟩⟩
      (fun t k hk ht => by
        obtain ⟨m, hm⟩ := ht
        exact exists_primary_torsion_nsmul_eq T t m hm k hk)
      (fun t ht => by
        obtain ⟨m, hm⟩ := ht
        exact hμ t (p ^ m) (fun h => hpl' ((Nat.prime_dvd_prime_iff_eq hl hp).1
          (hl.prime.dvd_of_dvd_pow h)).symm) hm)
      hμc
    exact key x ⟨r', hx⟩
  intro x M hM hx
  have h := map_eq_zero_on_coprime_torsion A l hpp M hM x hx
  simpa [A, he0] using h

end PadicSections.G.LocalCurveModels
