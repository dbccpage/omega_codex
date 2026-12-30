import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicCharacterWeight
noncomputable section
namespace ArtinSoluble.Z.Form.CentralCharacterDeterminant
open scoped NumberField
open FC PadicHeckeCharacter Filter Polynomial
variable {p : ℕ} [Fact p.Prime] {B : Base p} {π : Form}

theorem top_coeff' {w V Φ} (h : π.IsPar w V) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (ne : V.inertiaInvariantsKerMonodromy = ⊤ ∨ (π.euler w).coeff π.f.n ≠ 0) :
    -(π.euler w).coeff π.f.n = (((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ)) ^ π.f.n * (V.ρ Φ).det := by
  have ev := h.eval_euler hΦ
  generalize ((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ) = c at *
  have e : ∀ {n} (b : Module.Basis (Fin n) ℂ V.inertiaInvariantsKerMonodromy), π.euler w = (c • LinearMap.toMatrix b b (frob V Φ)).charpoly.reverse := fun b =>
    Polynomial.funext fun t => by
      rw [ev, Matrix.reverse_charpoly, Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det, ← LinearMap.det_toMatrix b, map_sub, map_sub, RingHom.map_one]
      congr 1; ext; simp; ring
  have top : V.inertiaInvariantsKerMonodromy = ⊤ := ne.elim id fun ne => Submodule.eq_of_le_of_finrank_le le_top (by
    rw [e (Module.finBasis _ _)] at ne; simpa using (le_natDegree_of_ne_zero ne).trans (reverse_natDegree_le _))
  let b := (Pi.basisFun ℂ (Fin π.f.n)).map (LinearEquiv.ofTop _ top).symm
  rw [e b, show LinearMap.toMatrix b b (frob V Φ) = V.ρ Φ by ext; rw [LinearMap.toMatrix_apply]; simp [b, frob_val]]
  simpa [coeff_reverse, π.odd.neg_one_pow] using (c • V.ρ Φ).det_eq_sign_charpoly_coeff.symm

theorem top_coeff {w V Φ} (h : π.IsPar w V) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (ne : (π.euler w).coeff π.f.n ≠ 0) :
    -(π.euler w).coeff π.f.n = (((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ)) ^ π.f.n * (V.ρ Φ).det := top_coeff' h hΦ (.inr ne)

theorem exists_det (π : Form) : ∃ (a : LocalCorrespondence.ArtinMapFamily) (η : AutomorphicRepresentationsGL.Hecke π.K), LocalCorrespondence.IsArt a ∧
    ∀ w V, π.IsPar w V → ∀ u, (V.ρ u).det = η.loc w (a (LocalCorrespondence.lf w) u) := by
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨η, cc⟩ := P.exists_cc
  refine ⟨a, η, L.1, fun w V hV u => ?_⟩
  obtain ⟨σ, ⟨e, he⟩, hσ⟩ := hP.par L w
  obtain ⟨X, -, hX⟩ := (hσ V).1 hV
  have act : ∀ z y, (P.loc w).π (RamanujanSelberg.blockScalarDiagonal π.f.n z) y = (η.loc w z : ℂ) • y := fun z y => by
    rw [show RamanujanSelberg.blockScalarDiagonal π.f.n z = Matrix.GeneralLinearGroup.scalar (Fin π.f.n) z by ext : 1; simp [RamanujanSelberg.blockScalarDiagonal],
      (LocalHarmonicAnalysis.locAll.1 _ _ P w).2.2.2.2.2.1 _ cc z]; rfl
  refine Eq.trans ?_ (L.2.2.cc _ _ σ (η.loc w) (fun z y => e.injective ((he _ _).trans ((act z _).trans (e.map_smul _ _).symm))) u)
  rw [← Matrix.det_units_conj X ((r _ _ σ).ρ u), ← hX, Units.mul_inv_cancel_right]

set_option maxHeartbeats 1000000 in
theorem at_place {ω} (al : C.IsAlg B π.G ω 0) (cc : ∀ᶠ v in almostAll, ∀ φ, IsFrob π.G v φ → ω φ = -(π.H B.ι v).coeff π.N)
    {v V} (hV : π.IsPar (π.pl v) V) : (∀ i ∈ π.G, i ∈ v.I → ∃ u, LocalCorrespondence.LF.deg u = 0 ∧ ω i = B.ι (V.ρ u).det) ∧
      (v.char ≠ p → V.inertiaInvariantsKerMonodromy = ⊤ → (∀ i ∈ π.G, i ∈ v.I → ω i = 1) → ∀ φ, IsFrob π.G v φ → ω φ = -(π.H B.ι v).coeff π.N) := by
  obtain ⟨a, θ, art, det⟩ := exists_det π
  obtain ⟨-, ν, ch, wt, eν⟩ := isAlg_iff.1 al
  obtain ⟨η, k, alg, k0, av⟩ := wt.exists_hecke (K := π.K) ch
  replace av : IsPadicAvatar₂ B.ι η ω := av.congr eν
  obtain rfl : k = 0 := funext fun σ => by
    obtain ⟨g, rfl⟩ : ∃ g, C.Zeta.emb π.K g = σ := by
      let _ := Qb.toC.toAlgebra
      let _ : Algebra π.K ℂ := σ.toAlgebra
      obtain ⟨f, hf⟩ : ∃ f : Qb →+* ℂ, ∀ x : π.K, f x = σ x := let f : Qb →ₐ[π.K] ℂ := IsAlgClosed.lift; ⟨f, f.commutes⟩
      exact ⟨f.toRatAlgHom.restrictNormal' Qb, RingHom.ext fun x => (f.toRatAlgHom.restrictNormal_commutes Qb x).trans (hf x)⟩
    exact congrFun k0.symm g
  have lift : ∀ (w : RamanujanSelberg.Pl π.K) (z : (AdelicSymplecticBasics.Fv π.K w)ˣ) (n : ℤ), ‖z.1‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ n → ∃ u, LocalCorrespondence.LF.deg u = n ∧ a (LocalCorrespondence.lf w) u = z := fun w z n h => by
    obtain ⟨u, rfl⟩ := (art (LocalCorrespondence.lf w)).1 z
    exact ⟨u, (zpow_right_strictMono₀ (Nat.one_lt_cast.2 (one_lt_q (LocalCorrespondence.lf w)))).injective (((art _).2.1 u).symm.trans h), rfl⟩
  obtain ⟨α, eα, hα, -⟩ := al
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_comap.1 (cc.and (ArtinSoluble.Z.PartialLFunctionIdentity.ae_unr hα)))
  have fin := Ideal.finite_factors (I := Ideal.span {(b.factorial : 𝓞 π.K) * p}) (by simp [b.factorial_ne_zero, NeZero.ne p])
  have eη : η = unit θ (-(π.x * π.f.n)) := LocalCoefficients.Lift.heckeChar_eq_of_loc_eq fin.toFinset fun w hw z => by
    obtain ⟨v, rfl⟩ := C.Zeta.place_surjective_of_field π.K w
    have nd : ¬ v.char ∣ b.factorial * p := fun e => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2
      (show algebraMap (𝓞 π.K) AlgebraicIntegers₃ _ ∈ v.ideal by rw [← Nat.cast_mul, map_natCast]; exact v.ideal.mem_of_dvd (Nat.cast_dvd_cast e) v.char_mem)))
    have hv : v.char ≠ p := fun e => nd (by simp [e])
    obtain ⟨cc, u⟩ := hb _ (le_of_not_ge fun l => nd ((Nat.dvd_factorial v.char_prime.pos l).mul_right _)) v rfl
    rw [eα] at u
    obtain ⟨φ, hφ⟩ : ∃ φ, IsFrob π.G v φ := PartialLFunctionIdentity.exists_frob π v
    obtain ⟨V, hV⟩ := π.exists_isPar (C.Zeta.pl π.K v)
    have key : ∀ z : (AdelicSymplecticBasics.Fv π.K (C.Zeta.pl π.K v))ˣ, ‖z.1‖ = ((LocalCorrespondence.lf (C.Zeta.pl π.K v)).q : ℝ)⁻¹ →
        η.loc _ z = (unit θ (-(π.x * π.f.n))).loc _ z := fun z h => Units.ext <| by
      obtain ⟨Φ, d, e⟩ := lift _ z (-1) (h.trans (zpow_neg_one _).symm)
      have : (η.loc _ z).1 = -(π.euler (C.Zeta.pl π.K v)).coeff π.f.n := B.ι.injective (by
        rw [← av.frob hv ((av.unr_iff hv).2 u) hφ h, cc φ hφ, H, coeff_map, map_neg]; rfl)
      rw [this, top_coeff hV d (neg_ne_zero.1 (this ▸ Units.ne_zero _)), det _ _ hV, e, unit_loc, ← Complex.cpow_mul_nat, mul_comm]
      push_cast; rw [neg_mul]; congr 1
      rw [h, Complex.ofReal_inv, Complex.inv_cpow _ _ (by simp [Real.pi_ne_zero.symm]), ← Complex.cpow_neg]; simp
    obtain ⟨ϖ, hϖ⟩ : ∃ z : (AdelicSymplecticBasics.Fv π.K (C.Zeta.pl π.K v))ˣ, ‖z.1‖ = _ := ⟨_, (frob_recip (K := π.K) hφ).2⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, ‖z.1‖ = ((LocalCorrespondence.lf (C.Zeta.pl π.K v)).q : ℝ) ^ n := by obtain ⟨w, rfl⟩ := recip_surj z; exact ⟨_, norm_recip w⟩
    simpa only [map_mul, map_zpow, key ϖ hϖ, mul_left_inj] using key (z * ϖ ^ n * ϖ) (by
      rw [Units.val_mul, Units.val_mul, norm_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, hn, hϖ, ← mul_zpow,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (one_lt_q _).ne_bot), one_zpow, one_mul])
  refine .symm ⟨fun hv top u φ hφ => ?_, fun i hG hI => ?_⟩
  · obtain ⟨z, h⟩ : ∃ z : (AdelicSymplecticBasics.Fv π.K (π.pl v))ˣ, ‖z.1‖ = ((LocalCorrespondence.lf (π.pl v)).q : ℝ)⁻¹ := ⟨_, (frob_recip (K := π.K) hφ).2⟩
    obtain ⟨Φ, d, e⟩ := lift _ z (-1) (h.trans (zpow_neg_one _).symm)
    rw [av.frob hv ((av.unr_iff hv).2 u) hφ h, H, coeff_map, ← map_neg]
    refine congrArg _ (show (η.loc (π.pl v) z).1 = -(π.euler (π.pl v)).coeff π.f.n from .symm ?_)
    rw [eη, top_coeff' hV d (.inl top), det _ _ hV, e, unit_loc, ← Complex.cpow_mul_nat, mul_comm]
    push_cast; rw [neg_mul]; congr 1
    rw [h, Complex.ofReal_inv, Complex.inv_cpow _ _ (by simp [Real.pi_ne_zero.symm]), ← Complex.cpow_neg]; simp
  obtain ⟨j, c⟩ := exists_compatible_embedding B.ι
  obtain ⟨μ, rc, eμ⟩ := av.exists_rChar c alg
  let w : (pt π.K v).W := ⟨i, WeilDeligneTheory.localInertiaGroup_le_weilGroup ⟨hI, hG⟩⟩
  have nw := (norm_recip w).trans (congrArg _ ((WeilDeligneTheory.weil.ker (pt π.K v) w w.2).1.2 ⟨hI, hG⟩))
  obtain ⟨u, d, e⟩ := lift _ _ 0 nw
  refine ⟨u, d, ?_⟩
  have l : ((μ i).1 : PadicAlgCl p) = j.symm (η.loc _ (recip π.K v w)) := (rc.loc v.ideal v.isMaximal w).trans
    ((congrArg _ (Finset.prod_eq_one fun _ _ => zpow_zero _)).trans (mul_one _))
  rw [← eμ i hG, l]
  refine Eq.trans (b := B.ι (η.loc _ (recip π.K v w))) (by first | exact c _ (algebraic alg _ _) | exact (c _ (algebraic alg _ _)).symm) (congrArg _ ?_)
  rw [eη, unit_loc, nw, zpow_zero, Complex.ofReal_one, Complex.one_cpow, mul_one, ← e]
  exact (det _ _ hV u).symm

theorem inertia {ω} (al : C.IsAlg B π.G ω 0) (cc : ∀ᶠ v in almostAll, ∀ φ, IsFrob π.G v φ → ω φ = -(π.H B.ι v).coeff π.N)
    {v V} (hV : π.IsPar (π.pl v) V) {i} (hG : i ∈ π.G) (hI : i ∈ v.I) : ∃ u, LocalCorrespondence.LF.deg u = 0 ∧ ω i = B.ι (V.ρ u).det := (at_place al cc hV).1 i hG hI

end ArtinSoluble.Z.Form.CentralCharacterDeterminant
