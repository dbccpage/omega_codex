import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.F8B_loc
open DworkFamily.St (Fld Qb Zb)

abbrev alg {K K' : Fld} (h : K ≤ K') : Algebra K K' := (IntermediateField.inclusion h).toRingHom.toAlgebra

section
variable {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K')

theorem algebraMap_O_comp :
    letI := alg h
    (algebraMap (𝓞 K') Zb).comp (algebraMap (𝓞 K) (𝓞 K')) = algebraMap (𝓞 K) Zb := by
  letI := alg h
  ext x
  rfl

theorem under_of_liesOver {w' : RamanujanSelberg.Pl K'} {w : RamanujanSelberg.Pl K} (hov : ArtinGalois.Fam.PlaceLiesAbove w' w) :
    letI := alg h
    w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  letI := alg h
  obtain ⟨P, -, h1, h2⟩ := hov
  rw [← h2, ← h1, Ideal.under_def, Ideal.under_def, Ideal.under_def, Ideal.comap_comap, algebraMap_O_comp h]

instance intZb : Algebra.IsIntegral (𝓞 K') Zb := by
  constructor
  intro x
  have hx : IsIntegral ℤ x := RingOfIntegers.isIntegral x
  exact IsIntegral.tower_top hx

theorem liesOver_under₄ (w' : RamanujanSelberg.Pl K') :
    letI := alg h
    ArtinGalois.Fam.PlaceLiesAbove w' (w'.under (𝓞 K)) := by
  letI := alg h
  have hinj : Function.Injective (algebraMap (𝓞 K') Zb) := fun x y e ↦ Subtype.ext (Subtype.ext (by
    have := congrArg (fun z : Zb ↦ (z : Qb)) e
    exact this))
  obtain ⟨P, hP, hc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w'.asIdeal
    (P_max := w'.isMaximal) (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  refine ⟨P, hP, hc, ?_⟩
  change Ideal.comap _ P = Ideal.comap _ w'.asIdeal
  rw [← hc, Ideal.comap_comap, algebraMap_O_comp h]

theorem f_eq {w' : RamanujanSelberg.Pl K'} {w : RamanujanSelberg.Pl K} {f : ℕ} (hd : ArtinGalois.Fam.LiesOverWithResidueDegree w' w f) :
    letI := alg h
    f = w'.asIdeal.inertiaDeg (𝓞 K) := by
  letI := alg h
  have hu := under_of_liesOver h hd.1
  haveI : w'.asIdeal.LiesOver w.asIdeal := ⟨hu.symm⟩
  have e := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 K) (S := 𝓞 K') w.asIdeal w'.asIdeal
  rw [hd.2] at e
  have h2 : 2 ≤ Ideal.absNorm w.asIdeal := by
    have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
    omega
  exact (Nat.pow_right_injective h2 e).symm

theorem ev_under {P : RamanujanSelberg.Pl K → Prop} (hP : ∀ᶠ v in cofinite, P v) :
    letI := alg h
    ∀ᶠ w' : RamanujanSelberg.Pl K' in cofinite, P (w'.under (𝓞 K)) := by
  letI := alg h
  rw [Filter.eventually_cofinite] at hP ⊢
  have hfin : ∀ v : RamanujanSelberg.Pl K, ((fun u : RamanujanSelberg.Pl K' ↦ u.asIdeal) ⁻¹' (v.asIdeal.primesOver (𝓞 K'))).Finite :=
    fun v ↦ (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K')).preimage
      (fun a _ b _ e ↦ HeightOneSpectrum.ext e)
  refine (hP.biUnion fun v _ ↦ hfin v).subset fun w' hw ↦ ?_
  refine Set.mem_biUnion (x := w'.under (𝓞 K)) hw ?_
  exact ⟨w'.isPrime, ⟨rfl⟩⟩
end

end ArtinGaloisProofs.F8B_loc
