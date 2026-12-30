import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing MvPowerSeries
noncomputable section
namespace ArtinGaloisProofs.B3large
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

def psC (C : CompleteNoetherianLocalAlgebra E) : CompleteNoetherianLocalAlgebra E :=
  have := C.complete
  have := LocalLiftingRing.A.ps_prec (σ := Unit) (O := C.R)
  { R := MvPowerSeries Unit C.R
    complete := ⟨⟩
    lam := fun o ho => LocalLiftingRing.A.mem_max.2 (by simpa [MvPowerSeries.algebraMap_apply] using C.lam o ho)
    res := fun r => by
      obtain ⟨o, ho⟩ := C.res (constantCoeff r)
      refine ⟨o, LocalLiftingRing.A.mem_max.2 ?_⟩
      simpa [MvPowerSeries.algebraMap_apply] using ho }

def ev0 (C : CompleteNoetherianLocalAlgebra E) (z : C.R →ₐ[OE E] OE E) (a : OE E) : MvPolynomial Unit C.R →ₐ[OE E] OE E :=
  { MvPolynomial.eval₂Hom (z : C.R →+* OE E) (fun _ => a) with
    commutes' := fun o => by
      show MvPolynomial.eval₂ _ _ (MvPolynomial.C (algebraMap (OE E) C.R o)) = o
      rw [MvPolynomial.eval₂_C]; exact z.commutes o }

theorem idealOfVars_pow_le_comap_eval (C : CompleteNoetherianLocalAlgebra E) (z : C.R →ₐ[OE E] OE E) {a : OE E} (ha : a ∈ maximalIdeal (OE E)) (N : ℕ) :
    MvPolynomial.idealOfVars Unit C.R ^ N ≤ (maximalIdeal (OE E) ^ N).comap (ev0 C z a).toRingHom := by
  have h1 : MvPolynomial.idealOfVars Unit C.R ≤ (maximalIdeal (OE E)).comap (ev0 C z a).toRingHom :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by
      change MvPolynomial.eval₂ (z : C.R →+* OE E) (fun _ => a) (MvPolynomial.X i) ∈ maximalIdeal (OE E)
      rw [MvPolynomial.eval₂_X]; exact ha)
  exact le_trans (Ideal.pow_right_mono h1 N) (Ideal.le_comap_pow (ev0 C z a).toRingHom N)

def evF (C : CompleteNoetherianLocalAlgebra E) (z : C.R →ₐ[OE E] OE E) {a : OE E} (ha : a ∈ maximalIdeal (OE E)) (N : ℕ) :
    MvPowerSeries Unit C.R →ₐ[OE E] OE E ⧸ maximalIdeal (OE E) ^ N :=
  { (Ideal.quotientMap _ (ev0 C z a).toRingHom (idealOfVars_pow_le_comap_eval C z ha N)).comp
      (truncTotalAlgHom Unit C.R N).toRingHom with
    commutes' := fun o => by
      have h1 := (truncTotalAlgHom Unit C.R N).commutes (MvPolynomial.C (algebraMap (OE E) C.R o))
      have h2 : algebraMap (OE E) (MvPowerSeries Unit C.R) o =
          algebraMap (MvPolynomial Unit C.R) (MvPowerSeries Unit C.R)
            (MvPolynomial.C (algebraMap (OE E) C.R o)) := by
        rw [MvPowerSeries.algebraMap_apply, LocalLiftingRing.A.alg_eq, MvPolynomial.coe_C]
      show Ideal.quotientMap _ (ev0 C z a).toRingHom (idealOfVars_pow_le_comap_eval C z ha N)
        (truncTotalAlgHom Unit C.R N (algebraMap (OE E) _ o)) = _
      rw [h2, h1, Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk, Ideal.Quotient.algebraMap_eq]
      congr 1
      show MvPolynomial.eval₂ _ _ (MvPolynomial.C (algebraMap (OE E) C.R o)) = o
      rw [MvPolynomial.eval₂_C]; exact z.commutes o }

theorem factor_comp_evF (C : CompleteNoetherianLocalAlgebra E) (z : C.R →ₐ[OE E] OE E) {a : OE E} (ha : a ∈ maximalIdeal (OE E))
    {m N : ℕ} (h : m ≤ N) :
    (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)).comp (evF C z ha N) = evF C z ha m :=
  AlgHom.ext fun q => Ideal.Quotient.eq.2 (by
    have := idealOfVars_pow_le_comap_eval C z ha m (truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl q)
    simpa [evF] using this)

def ev (C : CompleteNoetherianLocalAlgebra E) (fd : FiniteDimensional ℚ_[p] E) (z : C.R →ₐ[OE E] OE E) {a : OE E}
    (ha : a ∈ maximalIdeal (OE E)) : MvPowerSeries Unit C.R →ₐ[OE E] OE E :=
  have := LocalLiftingRing.complO' fd
  IsAdicComplete.liftAlgHom (maximalIdeal (OE E)) (evF C z ha) (fun h => factor_comp_evF C z ha h)

theorem ev_C (C : CompleteNoetherianLocalAlgebra E) (fd : FiniteDimensional ℚ_[p] E) (z : C.R →ₐ[OE E] OE E) {a : OE E}
    (ha : a ∈ maximalIdeal (OE E)) (c : C.R) :
    ev C fd z ha (MvPowerSeries.C c) = z c := by
  have := LocalLiftingRing.complO' fd
  refine LocalLiftingRing.haus_eq (I := maximalIdeal (OE E)) fun N => Ideal.Quotient.eq.1 ?_
  rw [ev, IsAdicComplete.mk_liftAlgHom]
  have h1 := (truncTotalAlgHom Unit C.R N).commutes (MvPolynomial.C c)
  rw [LocalLiftingRing.A.alg_eq, MvPolynomial.coe_C] at h1
  show Ideal.quotientMap _ (ev0 C z a).toRingHom (idealOfVars_pow_le_comap_eval C z ha N)
    (truncTotalAlgHom Unit C.R N (MvPowerSeries.C c)) = _
  rw [h1, Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk]
  congr 1
  show MvPolynomial.eval₂ _ _ (MvPolynomial.C c) = _
  rw [MvPolynomial.eval₂_C]; rfl

theorem ev_X (C : CompleteNoetherianLocalAlgebra E) (fd : FiniteDimensional ℚ_[p] E) (z : C.R →ₐ[OE E] OE E) {a : OE E}
    (ha : a ∈ maximalIdeal (OE E)) : ev C fd z ha (X ()) = a := by
  have := LocalLiftingRing.complO' fd
  refine LocalLiftingRing.haus_eq (I := maximalIdeal (OE E)) fun N => Ideal.Quotient.eq.1 ?_
  rw [ev, IsAdicComplete.mk_liftAlgHom]
  have := (truncTotalAlgHom Unit C.R N).commutes (MvPolynomial.X ())
  rw [LocalLiftingRing.A.alg_eq, MvPolynomial.coe_X] at this
  show Ideal.quotientMap _ (ev0 C z a).toRingHom (idealOfVars_pow_le_comap_eval C z ha N)
    (truncTotalAlgHom Unit C.R N (X ())) = _
  rw [this, Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk]
  congr 1
  show MvPolynomial.eval₂ _ _ (MvPolynomial.X ()) = _
  rw [MvPolynomial.eval₂_X]
theorem ev_lin (C : CompleteNoetherianLocalAlgebra E) (fd : FiniteDimensional ℚ_[p] E) (z : C.R →ₐ[OE E] OE E) {a : OE E}
    (ha : a ∈ maximalIdeal (OE E)) (x y : C.R) :
    ev C fd z ha (MvPowerSeries.C x + MvPowerSeries.C y * X ()) = z x + z y * a := by
  rw [map_add, map_mul, ev_C, ev_C, ev_X]

theorem psStep (C : CompleteNoetherianLocalAlgebra E) (fd : FiniteDimensional ℚ_[p] E) [IsDomain C.R]
    (z₀ z₁ : C.R →ₐ[OE E] OE E) :
    ∃ (B' : CompleteNoetherianLocalAlgebra E) (φ : C.R →+* B'.R) (y₀ y₁ : B'.R →ₐ[OE E] OE E), IsDomain B'.R ∧
      (∀ c ∈ maximalIdeal C.R, φ c ∈ maximalIdeal B'.R) ∧ (∀ c, y₀ (φ c) = z₀ c) ∧
      (∀ c, y₁ (φ c) = z₁ c) ∧ (∀ o : OE E, φ (algebraMap _ C.R o) = algebraMap (OE E) B'.R o) ∧
      ∀ a b : OE E, rs E a = rs E b → ∃ d, y₀ d = a ∧ y₁ d = b := by
  obtain ⟨ϖ, -, h1, h2⟩ := LocalLiftingRing.unif fd
  have hϖ : ϖ ∈ maximalIdeal (OE E) := LocalLiftingRing.mem_lam.2 h1
  refine ⟨psC C, (MvPowerSeries.C : C.R →+* MvPowerSeries Unit C.R), ev C fd z₀ (zero_mem _),
    ev C fd z₁ hϖ, ?_, ?_, fun c => ev_C C fd z₀ _ c, fun c => ev_C C fd z₁ _ c, ?_, ?_⟩
  · show IsDomain (MvPowerSeries Unit C.R)
    exact NoZeroDivisors.to_isDomain _
  · intro c hc
    show MvPowerSeries.C c ∈ maximalIdeal (MvPowerSeries Unit C.R)
    rw [LocalLiftingRing.A.mem_max]; simpa using hc
  · intro o
    show MvPowerSeries.C _ = algebraMap _ (MvPowerSeries Unit C.R) o
    rw [MvPowerSeries.algebraMap_apply]
  · intro a b hab
    have hn : ‖((b - a : OE E) : Ql p)‖ < 1 := LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.1 (by rw [map_sub, hab, sub_self])
    obtain ⟨c, hc⟩ := h2 _ hn
    have e0 := ev_lin C fd z₀ (zero_mem _) (algebraMap _ C.R a) (algebraMap _ C.R c)
    have e1 := ev_lin C fd z₁ hϖ (algebraMap _ C.R a) (algebraMap _ C.R c)
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply] at e0 e1
    exact ⟨_, e0.trans (by ring), e1.trans (by linear_combination -hc)⟩
end ArtinGaloisProofs.B3large
