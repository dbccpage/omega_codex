import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.AxSenTate
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.CyclotomicKernelAction
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.ApproximateInvariants
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.fin178
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem mem_fixR_iff {H : Subgroup (Γ p)} {x : Fl p} : x ∈ fixedFieldIntegers H ↔ ∀ g ∈ H, σF g x = x := Iff.rfl

open Classical in
def rep (G' : Subgroup (Γ p)) (q : Γ p ⧸ G') : Γ p :=
  if h : ∃ k ∈ kerEps (p := p), (k : Γ p ⧸ G') = q then h.choose else 1

theorem rep_mem (G' : Subgroup (Γ p)) (q : Γ p ⧸ G') : rep G' q ∈ kerEps (p := p) := by
  unfold rep
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_mem _

theorem rep_spec (G' : Subgroup (Γ p)) {s : Γ p} (hs : s ∈ kerEps (p := p)) :
    (rep G' (s : Γ p ⧸ G'))⁻¹ * s ∈ G' ⊓ kerEps := by
  have h : ∃ k ∈ kerEps (p := p), (k : Γ p ⧸ G') = (s : Γ p ⧸ G') := ⟨s, hs, rfl⟩
  have e : rep G' (s : Γ p ⧸ G') = h.choose := by unfold rep; rw [dif_pos h]
  rw [e]
  refine Subgroup.mem_inf.2 ⟨QuotientGroup.eq.1 h.choose_spec.2, ?_⟩
  exact mul_mem (inv_mem h.choose_spec.1) hs

theorem σ_rep (G' : Subgroup (Γ p)) {x : Fl p} (hx : x ∈ OE' G') {s : Γ p} (hs : s ∈ kerEps (p := p)) :
    σF s x = σF (rep G' (s : Γ p ⧸ G')) x := by
  have e : s = rep G' (s : Γ p ⧸ G') * ((rep G' (s : Γ p ⧸ G'))⁻¹ * s) := by group
  conv_lhs => rw [e]
  rw [σF_mul, hx _ (rep_spec G' hs)]

def phi (G' : Subgroup (Γ p)) (x : Fl p) : Γ p ⧸ G' → FractionRing (Fl p) :=
  fun q => algebraMap (Fl p) _ (σF (rep G' q) x)

theorem phi_apply (G' : Subgroup (Γ p)) (x : Fl p) (q : Γ p ⧸ G') :
    phi G' x q = algebraMap (Fl p) _ (σF (rep G' q) x) := rfl

theorem exists_pow_dvd {z : Fl p} (hz : IsZeta z) {D : Fl p} (hD : D ≠ 0) : ∃ k : ℕ, D ∣ varpi z ^ k := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos hD) (ArtinGaloisProofs.CyclotomicDescentTrace.norm_varpi_lt_one hz)
  exact ⟨k, (tilt_dvd_iff_nF_le _ _).2 (by rw [tiltNorm_pow₃]; exact hk.le)⟩

end
end ArtinGaloisProofs.fin178
