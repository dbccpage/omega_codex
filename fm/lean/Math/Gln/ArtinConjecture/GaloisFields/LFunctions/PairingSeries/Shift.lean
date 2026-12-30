import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TransferShift
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
open NumberField Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.brS

theorem star_pow_imag {q : ℝ} (hq : 0 < q) (t : ℝ) (n : ℕ) :
    star ((q : ℂ) ^ (-(t * I) * n)) = (q : ℂ) ^ (t * I * n) := by
  have h : ((q : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hq.le]; exact Real.pi_ne_zero.symm
  have e := Complex.cpow_conj (q : ℂ) (-(t * I) * n) h
  simp only [Complex.conj_ofReal] at e
  rw [Complex.star_def]
  rw [← e]
  simp

theorem term_shift {F : Type} [Field F] [NumberField F] (a b : ArtinGalois.Pair.Dat F) (t : ℝ) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    ArtinGalois.Pair.term a (fun v m => b v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t * I) * m)) z p =
      ArtinGalois.Pair.term a b (z - t * I) p := by
  have hq := ArtinGaloisProofs.WeakTransferDataEquality.q_pos p.1
  have hq' : ((RamanujanSelberg.q p.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  unfold ArtinGalois.Pair.term
  rw [star_mul', star_pow_imag hq,
    show ((p.2 : ℂ) + 1) * (1 + (z - t * I)) = ((p.2 : ℂ) + 1) * (1 + z) - t * I * ((p.2 + 1 : ℕ) : ℂ) by
      push_cast; ring,
    Complex.cpow_sub _ _ hq', ← mul_div_assoc, div_div_eq_mul_div]
  ring

theorem Z_shift {F : Type} [Field F] [NumberField F] (a b : ArtinGalois.Pair.Dat F) (t : ℝ) (z : ℂ) :
    ArtinGalois.Pair.Z a (fun v m => b v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t * I) * m)) z =
      ArtinGalois.Pair.Z a b (z - t * I) := by
  unfold ArtinGalois.Pair.Z
  exact tsum_congr fun p => term_shift a b t z p

theorem mero_shift (c : ℂ) (hc : c.re = 0) {G H : ℂ → ℂ} (hH : ∀ z, H z = G (z + c))
    (h : ∃ U : Set ℂ, IsOpen U ∧ {z | 0 ≤ z.re} ⊆ U ∧ MeromorphicOn G U) :
    ∃ U : Set ℂ, IsOpen U ∧ {z | 0 ≤ z.re} ⊆ U ∧ MeromorphicOn H U := by
  obtain ⟨U, ho, hs, hm⟩ := h
  refine ⟨(fun z => z + c) ⁻¹' U, ho.preimage (continuous_add_const c), fun z hz => hs ?_, fun z hz => ?_⟩
  · simpa [hc] using hz
  · rw [show H = G ∘ (fun z => z + c) from funext hH]
    exact (hm _ hz).comp_analyticAt (g := fun z => z + c) (analyticAt_id.add analyticAt_const)

end ArtinGaloisProofs.brS

theorem ArtinGalois.PW.pairingShift_holds : ArtinGalois.PW.BrS := by
  unfold ArtinGalois.PW.BrS
  intro F _ _ a b t G
  constructor
  · rintro ⟨hU, hG⟩
    refine ⟨ArtinGaloisProofs.brS.mero_shift (-(t * I)) (by simp) (fun z => by rw [sub_eq_add_neg]) hU, fun z hz => ?_⟩
    show G (z - t * I) = _
    rw [hG _ (by simpa using hz), ArtinGaloisProofs.brS.Z_shift]
  · rintro ⟨hU, hG⟩
    refine ⟨ArtinGaloisProofs.brS.mero_shift (t * I) (by simp) (fun z => by simp) hU, fun z hz => ?_⟩
    have h := hG (z + t * I) (by simpa using hz)
    rw [ArtinGaloisProofs.brS.Z_shift] at h
    simpa using h
