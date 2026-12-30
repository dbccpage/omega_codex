import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.IntegralArtinLemma.CosetRepresentatives
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.IntegralArtinLemma.Finiteness
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.fin178b
open ArtinGaloisProofs.fin178
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

set_option maxHeartbeats 800000 in
theorem artin {z : Fl p} (hz : IsZeta z) (G' : Subgroup (Γ p)) (hG' : IsOpen (G' : Set (Γ p))) :
    ∃ (n : ℕ) (b : Fin n → Fl p) (k : ℕ), (∀ i, b i ∈ OE' G') ∧
      (∀ a : Fin n → Fl p, (∀ i, a i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) → ∑ i, a i * b i = 0 → ∀ i, a i = 0) ∧
      ∀ x ∈ OE' G', ∃ a : Fin n → Fl p, (∀ i, a i ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) ∧ varpi z ^ k * x = ∑ i, a i * b i := by
  classical
  have : Finite (Γ p ⧸ G') := Subgroup.quotient_finite_of_isOpen G' hG'
  let _ : Fintype (Γ p ⧸ G') := Fintype.ofFinite _
  obtain ⟨B, hBS, hspan, hli⟩ := exists_linearIndependent (FractionRing (Fl p)) (phi G' '' (OE' G' : Set (Fl p)))
  have hfin : B.Finite := hli.set_finite_of_isNoetherian
  have : Finite B := hfin.to_subtype
  let e : Fin (Nat.card B) ≃ B := (Finite.equivFin B).symm
  let v : Fin (Nat.card B) → (Γ p ⧸ G' → FractionRing (Fl p)) := fun i => (e i : _)
  have hv : LinearIndependent (FractionRing (Fl p)) v := hli.comp e e.injective
  have hvS : ∀ i, ∃ x, x ∈ (OE' G' : Set (Fl p)) ∧ phi G' x = v i := fun i => hBS (e i).2
  choose b hbA hbΦ using hvS
  have hrange : Set.range v = B := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro h; exact ⟨e.symm ⟨y, h⟩, by simp only [v, Equiv.apply_symm_apply]⟩
  have hΦspan : ∀ x ∈ OE' G', ∃ c : Fin (Nat.card B) → FractionRing (Fl p), ∑ i, c i • v i = phi G' x :=
    fun x hx => (Submodule.mem_span_range_iff_exists_fun _).1
      (by rw [hrange, hspan]; exact Submodule.subset_span ⟨x, hx, rfl⟩)
  let F := Fintype.linearCombination (FractionRing (Fl p)) v
  have hker : LinearMap.ker F = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.1 hv c (by rwa [Fintype.linearCombination_apply] at hc) i
  obtain ⟨ψ, hψ⟩ := F.exists_leftInverse_of_injective hker
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Fl p))
    (Finset.univ : Finset ((Γ p ⧸ G') × Fin (Nat.card B))) (fun qi => ψ (Pi.single qi.1 1) qi.2)
  have hw : ∀ q i, ∃ w : Fl p, algebraMap (Fl p) (FractionRing (Fl p)) w = (D : Fl p) • ψ (Pi.single q 1) i :=
    fun q i => hD (q, i) (Finset.mem_univ _)
  choose w hw using hw
  have hD0 : (D : Fl p) ≠ 0 := nonZeroDivisors.ne_zero D.2
  obtain ⟨k, e', he'⟩ := exists_pow_dvd hz hD0
  have inj := IsFractionRing.injective (Fl p) (FractionRing (Fl p))
  refine ⟨Nat.card B, b, k, hbA, fun a ha h0 i => ?_, fun x hx => ?_⟩
  · have key : ∀ q, ∑ i, a i * σF (rep G' q) (b i) = 0 := by
      intro q
      have h1 := congrArg (σF (rep G' q)) h0
      rw [map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ha j _ (rep_mem G' q)]
    have hl := Fintype.linearIndependent_iff.1 hv (fun i => algebraMap (Fl p) (FractionRing (Fl p)) (a i))
      (by
        funext q
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, ← hbΦ, phi_apply, ← map_mul, ← map_sum, key q, map_zero, Pi.zero_apply]) i
    exact inj (by rw [hl, map_zero])
  obtain ⟨c, hc⟩ := hΦspan x hx
  have hcψ : ψ (phi G' x) = c := by
    rw [← hc]
    have := LinearMap.congr_fun hψ c
    rwa [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.id_apply] at this
  have hdec : phi G' x = ∑ q, (phi G' x q) • (Pi.single q (1 : FractionRing (Fl p)) : Γ p ⧸ G' → FractionRing (Fl p)) := by
    funext q'
    simp [Finset.sum_apply, Pi.single_apply]
  let a0 : Fin (Nat.card B) → Fl p := fun i => ∑ q, σF (rep G' q) x * w q i
  have ha0 : ∀ i, algebraMap (Fl p) (FractionRing (Fl p)) (a0 i) = algebraMap (Fl p) _ (D : Fl p) * c i := by
    intro i
    rw [← hcψ, hdec, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, a0, map_sum, map_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hw q i, Algebra.smul_def, phi_apply]; ring
  have hq : ∀ q, (D : Fl p) * σF (rep G' q) x = ∑ i, a0 i * σF (rep G' q) (b i) := by
    intro q
    apply inj
    have h1 := congrFun hc q
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul, ← hbΦ, phi_apply] at h1
    rw [map_mul, map_sum, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ha0]; ring
  let a : Fin (Nat.card B) → Fl p := fun i => e' * a0 i
  have hq' : ∀ q, varpi z ^ k * σF (rep G' q) x = ∑ i, a i * σF (rep G' q) (b i) := by
    intro q
    rw [he', mul_comm (D : Fl p) e', mul_assoc, hq, Finset.mul_sum]
    simp only [a, mul_assoc]
  have hs : ∀ s ∈ kerEps (p := p), varpi z ^ k * σF s x = ∑ i, a i * σF s (b i) := by
    intro s hs
    rw [σ_rep G' hx hs]
    simp_rw [σ_rep G' (hbA _) hs]
    exact hq' _
  refine ⟨a, fun i u hu => ?_, ?_⟩
  · have hu_fix : σF u (varpi z ^ k) = varpi z ^ k := by
      rw [map_pow, ArtinGaloisProofs.CyclotomicDescentTrace.varpi_fix hz u (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem hu)]
    have key : ∀ q, ∑ i, (σF u (a i) - a i) * σF (rep G' q) (b i) = 0 := by
      intro q
      have h1 := congrArg (σF u) (hs (u⁻¹ * rep G' q) (mul_mem (inv_mem hu) (rep_mem G' q)))
      rw [map_mul, hu_fix, map_sum] at h1
      simp only [map_mul, ← σF_mul, mul_inv_cancel_left] at h1
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← h1, ← hq' q, sub_self]
    have hl := Fintype.linearIndependent_iff.1 hv (fun i => algebraMap (Fl p) (FractionRing (Fl p)) (σF u (a i) - a i))
      (by
        funext q
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, ← hbΦ, phi_apply, ← map_mul, ← map_sum, key q, map_zero, Pi.zero_apply]) i
    exact sub_eq_zero.1 (inj (by rw [hl, map_zero]))
  · have := hs 1 (one_mem _)
    simpa only [σF_one] using this

end
end ArtinGaloisProofs.fin178b
