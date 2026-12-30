import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AxSenTateTilt.CyclotomicIntegers
set_option autoImplicit false
open PadicHodge ArtinSoluble.L.Blk.Tilt ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.AxSenTateTilt
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem rt_eq_iterateFrobeniusEquiv_symm (n : ℕ) (x : Fl p) : rt n x = (iterateFrobeniusEquiv (Fl p) p n).symm x := by
  rw [RingEquiv.eq_symm_apply, iterateFrobeniusEquiv_apply, iterateFrobenius_def, tiltRoot_pow₂]

theorem exists_isPrimitiveRoot_eq_untilt_root {z : Fl p} (hz : IsZeta z) (n : ℕ) :
    ∃ ζ : Qp p, (ζ : ℂ_[p]) = ((rt n z).untilt : ℂ_[p]) ∧ IsPrimitiveRoot ζ (p ^ n) := by
  obtain ⟨h1, h2⟩ := hz n
  rw [← rt_eq_iterateFrobeniusEquiv_symm] at h1 h2
  obtain ⟨ζ, hζ⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := ((rt n z).untilt : ℂ_[p]))
    (IsIntegral.of_pow (pow_pos hp.out.pos n) (h1 ▸ isIntegral_one))
  refine ⟨ζ, hζ, ?_⟩
  have c : ∀ k, ζ ^ k = 1 ↔ ((rt n z).untilt : ℂ_[p]) ^ k = 1 := fun k => by
    rw [← hζ]
    show _ ↔ (algebraMap (Qp p) ℂ_[p] ζ) ^ k = 1
    rw [← map_pow, map_eq_one_iff _ (algebraMap (Qp p) ℂ_[p]).injective]
  have e1 : ζ ^ p ^ n = 1 := (c _).2 h1
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one e1)
  have : i = n := by
    by_contra hne
    exact h2 i (lt_of_le_of_ne hi hne) ((c _).1 (he ▸ pow_orderOf_eq_one ζ))
  rw [← this, ← he]; exact IsPrimitiveRoot.orderOf ζ

theorem chi_of_ker {g : Γ p} (hg : g ∈ (kerEps : Subgroup (Γ p))) : chi g = 1 := by
  show ((padicCyclotomicCharacter₄ g : ℤ_[p]ˣ) : ℤ_[p]) = 1
  rw [(mem_kerEps g).1 hg, Units.val_one]

theorem ker_of_chi {g : Γ p} (hg : chi g = 1) : g ∈ (kerEps : Subgroup (Γ p)) :=
  (mem_kerEps g).2 (Units.ext (by rw [Units.val_one]; exact hg))

theorem σF_z {z : Fl p} (hz : IsZeta z) {g : Γ p} (hg : chi g = 1) : σF g z = z := by
  refine tilt_ext_untilt_rt fun n => ?_
  obtain ⟨ζ, e, pr⟩ := exists_isPrimitiveRoot_eq_untilt_root hz n
  rw [rt_galois_comm, untilt_σF]
  apply Subtype.ext
  show σC g ((rt n z).untilt : ℂ_[p]) = _
  rw [← e, σC_coe, (fix_iff pr g).2 (by rw [hg, sub_self, norm_zero]; positivity)]

theorem galois_root_eq_of_chi_eq_one {z : Fl p} (hz : IsZeta z) {g : Γ p} (hg : chi g = 1) (k : ℕ) : σF g (rt k z) = rt k z := by
  rw [← rt_galois_comm, σF_z hz hg]

theorem norm_p_padicComplex₅ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [show (p : ℂ_[p]) = algebraMap (Qp p) ℂ_[p] (p : Qp p) by simp]
  show ‖((p : Qp p) : ℂ_[p])‖ = _
  rw [PadicComplex.norm_extends, norm_natCast_padicAlgClosure, Padic.norm_p]

theorem approxA {z : Fl p} (hz : IsZeta z) {X : Fl p} (hX : ∀ g : Γ p, chi g = 1 → σF g X = X) :
    ∃ (k : ℕ) (Q : Polynomial ℤ), nF (X - Polynomial.aeval (rt k z) Q) ≤ ‖(p : ℂ_[p])‖ := by
  have pp : (0 : ℝ) < (p : ℝ) ^ p := by have := hp.out.pos; positivity
  have fix : ∀ g ∈ (kerEps : Subgroup (Γ p)), ‖σC g (X.untilt : ℂ_[p]) - X.untilt‖ ≤ ‖(p : ℂ_[p])‖ / (p : ℝ) ^ p := by
    intro g hg
    have e : σC g (X.untilt : ℂ_[p]) = X.untilt := by
      have := congrArg (fun y : PadicComplexIntegers₃ p => (y : ℂ_[p])) (untilt_σF g X)
      rw [hX g (chi_of_ker hg)] at this
      exact this.symm
    rw [e, sub_self, norm_zero]; have := norm_p_padicComplex_pos (p := p); positivity
  obtain ⟨b, bfix, bx⟩ := axC kerEps _ _ (by have := norm_p_padicComplex_pos (p := p); positivity) fix
  rw [mul_div_cancel₀ _ pp.ne'] at bx
  have b1 : ‖b‖ ≤ 1 := by
    rw [← PadicComplex.norm_extends]
    have e : (b : ℂ_[p]) = X.untilt - ((X.untilt : ℂ_[p]) - b) := by ring
    rw [e]
    exact (norm_sub_le_max_ultrametric₃ _ _).trans (max_le (nOC _) (bx.trans norm_p_lt.le))
  choose ζ hζe hζp using exists_isPrimitiveRoot_eq_untilt_root hz
  obtain ⟨n, hn⟩ := mem_adj (fun n => ζ (n + 1)) (fun n => hζp (n + 1)) (b := b)
    (fun g hg => bfix g (ker_of_chi hg))
  let w := rt (n + 1) z
  let T : Subring (PadicComplexIntegers₃ p) := (((PreTilt.coeff 0).comp
    (Polynomial.aeval w : Polynomial ℤ →ₐ[ℤ] Fl p).toRingHom).range).comap (Ideal.Quotient.mk _)
  let R : Subring (Qp p) := (T.map (𝓞_ℂ_[p]).subtype).comap (algebraMap (Qp p) ℂ_[p])
  have zR : ζ (n + 1) ∈ R := by
    refine ⟨w.untilt, ⟨Polynomial.X, ?_⟩, (hζe (n + 1)).symm⟩
    simp [PreTilt.mk_untilt_eq_coeff_zero]
  have u := unif_root (hζp (n + 1))
  obtain ⟨a, ha, hab⟩ := approxR u R (sub_mem (one_mem _) zR) ((p ^ (n + 1)).totient) b hn b1
  rw [norm_pi (hζp (n + 1))] at hab
  obtain ⟨o, ⟨Q, hQ⟩, hoa⟩ := ha
  refine ⟨n + 1, Q, (coeff0_iff' _ _).2 ?_⟩
  have h3 : ‖((Polynomial.aeval w Q).untilt : ℂ_[p]) - o‖ ≤ ‖(p : ℂ_[p])‖ := by
    rw [← mk_eq_iff, PreTilt.mk_untilt_eq_coeff_zero]; exact hQ
  have h2 : ‖(b : ℂ_[p]) - (a : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
    rw [← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends, norm_p_padicComplex₅]; exact hab
  have hoa' : ((o : PadicComplexIntegers₃ p) : ℂ_[p]) = (a : ℂ_[p]) := hoa
  have e : (X.untilt : ℂ_[p]) - (Polynomial.aeval w Q).untilt =
      ((X.untilt : ℂ_[p]) - b) + (((b : ℂ_[p]) - a) - (((Polynomial.aeval w Q).untilt : ℂ_[p]) - o)) := by
    rw [hoa']; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le bx ((norm_sub_le_max_ultrametric₃ _ _).trans (max_le h2 h3)))

end
end ArtinGaloisProofs.AxSenTateTilt
