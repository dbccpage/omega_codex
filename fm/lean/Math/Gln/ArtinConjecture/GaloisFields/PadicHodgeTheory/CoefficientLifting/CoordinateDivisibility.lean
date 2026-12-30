import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CoefficientLifting.LinearCombination
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.lift178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tiltIntegerSubring_sub {G' : Subgroup (Γ p)} {x : Fl p} (hx : x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) : x ∈ OE' G' :=
  fun g hg => hx g (Subgroup.mem_inf.1 hg).2

theorem fix_of_mem {G' : Subgroup (Γ p)} {x : Fl p} (hx : x ∈ OE' G') {g : Γ p} (hg : g ∈ Hof p G') :
    σF g x = x := hx g hg

theorem mem_of_mul {z : Fl p} (hz : IsZeta z) {G' : Subgroup (Γ p)} {k : ℕ} {y : Fl p}
    (h : varpi z ^ k * y ∈ OE' G') : y ∈ OE' G' := by
  intro g hg
  have h1 := h g hg
  rw [map_mul, map_pow, ArtinGaloisProofs.gap178k.varpi_mem_fixedFieldIntegers hz g (Subgroup.mem_inf.1 hg).2] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (ArtinGaloisProofs.gap178k.varpi_ne hz)) h1

section coords
variable {G' : Subgroup (Γ p)} {n : ℕ} {b : Fin n → Fl p} {d : Fl p}

theorem uniq (hind : ∀ a : Fin n → Fl p, (∀ i, a i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) → ∑ i, a i * b i = 0 → ∀ i, a i = 0)
    {a a' : Fin n → Fl p} (ha : ∀ i, a i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) (ha' : ∀ i, a' i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p))
    (h : ∑ i, a i * b i = ∑ i, a' i * b i) (i : Fin n) : a i = a' i := by
  have := hind (fun i => a i - a' i) (fun i => (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).sub_mem (ha i) (ha' i))
    (by simp only [sub_mul, Finset.sum_sub_distrib, h, sub_self]) i
  exact sub_eq_zero.1 this

open Classical in
def co (hspan : ∀ x ∈ OE' G', ∃ a : Fin n → Fl p, (∀ i, a i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) ∧ d * x = ∑ i, a i * b i)
    (x : Fl p) : Fin n → Fl p :=
  if h : x ∈ OE' G' then (hspan x h).choose else 0

variable (hspan : ∀ x ∈ OE' G', ∃ a : Fin n → Fl p, (∀ i, a i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) ∧ d * x = ∑ i, a i * b i)

theorem co_mem (x : Fl p) (i : Fin n) : co hspan x i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
  unfold co
  split_ifs with h
  · exact (hspan x h).choose_spec.1 i
  · exact (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).zero_mem

theorem co_spec {x : Fl p} (hx : x ∈ OE' G') : d * x = ∑ i, co hspan x i * b i := by
  unfold co; rw [dif_pos hx]; exact (hspan x hx).choose_spec.2

theorem co_dvd {z : Fl p} (hz : IsZeta z)
    (hind : ∀ a : Fin n → Fl p, (∀ i, a i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) → ∑ i, a i * b i = 0 → ∀ i, a i = 0)
    {x : Fl p} (hx : x ∈ OE' G') {k : ℕ} (hk : varpi z ^ k ∣ x) (i : Fin n) : varpi z ^ k ∣ co hspan x i := by
  obtain ⟨y, rfl⟩ := hk
  have hy : y ∈ OE' G' := mem_of_mul hz hx
  have hpk : varpi z ^ k ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).pow_mem (ArtinGaloisProofs.gap178k.varpi_mem_fixedFieldIntegers hz) _
  have e := uniq hind (co_mem hspan _) (fun i => (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).mul_mem hpk (co_mem hspan y i))
    (by rw [← co_spec hspan hx]; simp only [mul_assoc, ← Finset.mul_sum]; rw [← co_spec hspan hy]; ring) i
  rw [e]; exact dvd_mul_right _ _

include hspan in
theorem dvd_coeffs {z : Fl p} (hz : IsZeta z) (hdE : d ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) (hb : ∀ i, b i ∈ OE' G')
    (hind : ∀ a : Fin n → Fl p, (∀ i, a i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) → ∑ i, a i * b i = 0 → ∀ i, a i = 0)
    {w : Fin n → Fl p} (hw : ∀ i, w i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) {c : ℕ} (h : varpi z ^ c ∣ ∑ i, b i * w i)
    (i : Fin n) : varpi z ^ c ∣ d * w i := by
  obtain ⟨y, hy⟩ := h
  have hmem : ∑ i, b i * w i ∈ OE' G' :=
    (OE' G').sum_mem fun i _ => (OE' G').mul_mem (hb i) (tiltIntegerSubring_sub (hw i))
  rw [hy] at hmem
  have hy' : y ∈ OE' G' := mem_of_mul hz hmem
  have hpc : varpi z ^ c ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).pow_mem (ArtinGaloisProofs.gap178k.varpi_mem_fixedFieldIntegers hz) _
  have hdw : ∀ i, d * w i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := fun i => (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).mul_mem hdE (hw i)
  have e := uniq hind hdw (fun i => (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).mul_mem hpc (co_mem hspan y i))
    (by
      have h1 : ∑ i, d * w i * b i = d * ∑ i, b i * w i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hy, mul_left_comm, co_spec hspan hy', Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring) i
  rw [e]; exact dvd_mul_right _ _

end coords
end
end ArtinGaloisProofs.lift178
