import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Defs

noncomputable section

namespace PadicSections
namespace G

theorem GrdNineBTrans_holds : ReductionTranscendental := by
  intro k₁ L _ _ _ p O z hS ι _ Wv Fb _ _ res hD i hz
  have hG := hD.2.1 i
  have hc : ∀ c : O, algebraMap k₁ L c ∈ Wv i := fun c => by
    have h : (c : k₁) ∈ (Wv i).comap (algebraMap k₁ L) := by rw [hG.1]; exact c.2
    exact h
  let ψ : O →+* Wv i := RingHom.codRestrict ((algebraMap k₁ L).comp O.subtype) (Wv i) hc
  have hψ : ∀ c : O, res i (ψ c) = algebraMap _ (Fb i) (IsLocalRing.residue O c) := fun c =>
    (hD.2.2.2 i).2.2.1 c c.2 (hc c)
  rintro ⟨Pb, hne, hroot⟩
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts Pb).1
    ((Polynomial.lifts_iff_coeff_lifts Pb).2 (fun n => IsLocalRing.residue_surjective _))
  have heval : res i (Q.eval₂ ψ ⟨z, hz⟩) = Polynomial.aeval (res i ⟨z, hz⟩) Pb := by
    rw [Polynomial.hom_eval₂, ← hQ, Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext c
    exact hψ c
  have hcoe : ((Q.eval₂ ψ ⟨z, hz⟩ : Wv i) : L) = Polynomial.aeval z (Q.map O.subtype) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact Polynomial.hom_eval₂ Q ψ (Wv i).subtype ⟨z, hz⟩
  obtain ⟨n, hn⟩ : ∃ n, Pb.coeff n ≠ 0 := by
    by_contra h; push_neg at h; exact hne (Polynomial.ext h)
  have hQn : IsLocalRing.residue O (Q.coeff n) ≠ 0 := by
    rw [← Polynomial.coeff_map, hQ]; exact hn
  have hu : IsUnit (Q.coeff n) := by
    by_contra hnu
    exact hQn ((IsLocalRing.residue_eq_zero_iff _).2 (by
      by_contra hm; exact hnu (IsLocalRing.notMem_maximalIdeal.1 hm)))
  have h1 := hG.2 (Q.map O.subtype) (fun m => by rw [Polynomial.coeff_map]; exact (Q.coeff m).2)
    ⟨n, by rw [Polynomial.coeff_map]; exact (ValuationSubring.valuation_eq_one_iff O _).1 hu⟩
  have h2 : (Wv i).valuation ((Q.eval₂ ψ ⟨z, hz⟩ : Wv i) : L) < 1 :=
    ((hD.2.2.2 i).2.1 _).1 (by rw [heval]; exact hroot)
  rw [hcoe, h1] at h2
  exact lt_irrefl _ h2
