import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.AnnulusCohomology.PartsOfClass
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies
open ArtinSoluble.P Filter Topology IsLocalRing
open PadicHodge (Qp Γ)
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {d f r : ℕ}

set_option maxHeartbeats 800000 in
theorem exists_split (h7 : 7 ≤ p) [NeZero f] (hH : IsExt f H) {U : Set (Γ p)} (hU : U ∈ 𝓝 1) {lg : Γ p → ℤ_[p]} (hl : ∀ g, lg g = logEps g)
    (z : Roots p) {ω₀ : Qp p} (hω : IsPrimitiveRoot ω₀ (p ^ f - 1)) (J : Type) [Fintype J] (d : ℕ) :
    ∃ b : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (X ω : R) [IsAdicComplete (Ideal.span {X}) R], (∀ a, X * a = 0 → a = 0) → X ^ b ∣ p →
      ∀ (τ : Γ p → Matrix (Fin d) (Fin d) R) (θ : Γ p → R), IsMat (.span {X}) H τ → (∀ g ∈ U, ∀ i j, X ^ b ∣ (τ g - 1) i j) →
        (∀ g k, X ^ k ∣ θ g - (1 + X) ^ (lg g).appr k) → ∀ c : J → Γ p → Fin d → R, (∀ j, IsCoc (.span {X}) H (fun g => θ g • τ g) (c j)) →
        ∃ (m : ℕ) (y : ZMod f → J → Γ p → Fin d → R), ∀ n > 0, ∀ x : R →+* Qp p, IsPt (.span {X}) x → x X = z.ζ n - 1 → x ω = ω₀ →
          (∀ g, x (θ g) = z.e (.ofAdd (logEps g / (p : ℚ_[p]) ^ n))) ∧
          Parts H (far z τ x n) n (x X ^ m) (fun j g => x ∘ c j g) fun ν j g => x ∘ y ν j g := by
  obtain ⟨r⟩ := ArtinGaloisProofs.WeightLogAdditivity.nonempty_rootOfUnityInTilt (p := p) (NeZero.pos f)
  have : NeZero r.N := ⟨r.N0.ne'⟩
  rw [AnnulusCohomology.N_eq r] at hω
  obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one r.prim.pow_eq_one
  obtain rfl : lg = ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ := funext fun g => by rw [ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂, ← hl]; symm; exact dif_pos (lg g).2
  obtain ⟨b, b0, four⟩ := AnnulusCohomology.exists_iso (AnnulusCohomology.gen r hH) (thm4 p) h7 (circ p h7) (open178 p) (annulusQuotModPIsoCircle_holds p) hH.1 hU d
  refine ⟨b, fun R _ _ X ω cpl reg dvd τ θ mat triv tw c hc => ?_⟩
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra (Polynomial ℤ_[p]) R, ArtinGalois.AinfAnnulus.PolynomialVariableImage p R = X := ⟨(Polynomial.aeval X).toRingHom.toAlgebra, Polynomial.aeval_X X⟩
  have sm : AnnulusCohomology.Small H τ θ U b (ArtinGalois.AinfAnnulus.PolynomialVariableImage p R) := ⟨dvd, mat, triv, tw⟩
  obtain ⟨m, iso⟩ := four R cpl reg τ θ sm
  obtain ⟨u, hu⟩ := ((AnnulusCohomology.N_unit r).map (algebraMap _ R)).exists_left_inv
  choose y hy rel using fun (ν : ZMod f) j => iso.surj (c j) (hc j) (u • AnnulusCohomology.pol p (ω ^ i) ν)
  refine ⟨m, y, fun n n0 x pt eX eω => ?_⟩
  have lt := pt.lt _ (Ideal.mem_span_singleton_self _)
  have ap (g) {k} (l : n ≤ k) : x ((1 + ArtinGalois.AinfAnnulus.PolynomialVariableImage p R) ^ (ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr k) = z.e (.ofAdd (logEps g / (p : ℚ_[p]) ^ n)) := by
    rw [← hl, ← AnnulusCohomology.ζ_appr z _ l]; simp [eX]
  have eθ (g) : x (θ g) = z.e (.ofAdd (logEps g / (p : ℚ_[p]) ^ n)) := dist_le_zero.1 <| ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt) <|
    (eventually_ge_atTop n).mono fun k l => ap g l ▸ AnnulusCohomology.dist_le x pt.le (tw g k)
  refine ⟨eθ, AnnulusCohomology.parts_of hH fun a w => ?_⟩
  simp only [far, ← eθ]
  have dv := (dvd_pow_self _ b0).trans dvd
  have X0 := ne_zero_of_dvd_ne_zero (by simp [NeZero.ne p]) (map_dvd x dv)
  obtain ⟨O, _, ι, x, rfl, inj, fin, s, s0, hs⟩ := AnnulusCohomology.exists_ringOfIntegers_clearing_denominators pt (Sum.elim a w)
  let _ := (x.comp (algebraMap (Polynomial ℤ_[p]) R)).toAlgebra
  have L : ArtinGalois.AinfAnnulus.IsLayer p O f n z ι := ⟨inj, eX, pt.zp ((algebraMap (Polynomial ℤ_[p]) R).comp Polynomial.C), fin.complete inj X0 lt, fin.le, fun ξ h => by
    obtain ⟨k, -, rfl⟩ := hω.eq_pow_of_pow_eq_one (AnnulusCohomology.N_eq r ▸ h)
    exact ⟨x ω ^ k, by rw [map_pow, ← eω]; rfl⟩⟩
  obtain ⟨k, iso'⟩ := four O L.complete (fun a e => inj (mul_left_cancel₀ X0 ((ι.map_mul _ _).symm.trans ((congrArg ι e).trans (by simp))))) _ _ (sm.map x)
  rw [← map_pow]
  exact AnnulusCohomology.at_up_integers L r hH h7 n0 fin lt (sm.map x).mat (t := x (ArtinGalois.AinfAnnulus.PolynomialVariableImage p R ^ m)) (m := m) (by simpa using map_dvd x (pow_dvd_pow_of_dvd dv m))
    (θ := fun g => x (θ g)) (funext fun g => (inj ((eθ g).trans (ap g le_rfl).symm)).trans (by rw [map_pow, map_add, map_one]; rfl))
    iso' (by rw [map_pow]; exact pow_ne_zero k X0) (F := fun ν => (u • AnnulusCohomology.pol p (ω ^ i) ν).map x) (fun ν μ => by
      have := congrArg (ι.comp x) hu
      rw [map_natCast, map_mul, map_natCast, map_one] at this
      rw [Polynomial.eval₂_map, Polynomial.eval₂_smul, AnnulusCohomology.idempotentPolynomial_eval_conjugateRoot r (by rw [map_pow, eω, hi]), mul_ite, this, mul_zero])
    (fun j => AnnulusCohomology.up_mem_cocycles x (hc j)) (fun ν j => AnnulusCohomology.up_mem_cocycles x (hy ν j)) (fun ν j => by rw [← Polynomial.map_smul]; exact AnnulusCohomology.cl_map _ x (fun _ => rfl) (rel ν j))
    s0 (fun j => hs (.inl j)) fun j => hs (.inr j)

end ArtinSoluble.X.CohomologyInFamilies
