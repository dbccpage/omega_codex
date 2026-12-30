import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.CentralCharacter
noncomputable section
namespace ArtinSoluble.Z.Form.CentralCharacterDeterminant
open scoped NumberField
open FC PadicHeckeCharacter Filter Polynomial
variable {p : ℕ} [Fact p.Prime] {B : Base p} {π : Form}

theorem unr_of_coeff {w V} (h : π.IsPar w V) (ne : (π.euler w).coeff π.f.n ≠ 0) : V.inertiaInvariantsKerMonodromy = ⊤ := by
  obtain ⟨Φ, hΦ⟩ := exists_frob (LocalCorrespondence.lf w)
  have ev := h.eval_euler hΦ
  generalize ((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ) = c at *
  have e : ∀ {n} (b : Module.Basis (Fin n) ℂ V.inertiaInvariantsKerMonodromy), π.euler w = (c • LinearMap.toMatrix b b (frob V Φ)).charpoly.reverse := fun b =>
    Polynomial.funext fun t => by
      rw [ev, Matrix.reverse_charpoly, Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det, ← LinearMap.det_toMatrix b, map_sub, map_sub, RingHom.map_one]
      congr 1; ext; simp; ring
  exact Submodule.eq_of_le_of_finrank_le le_top (by
    rw [e (Module.finBasis _ _)] at ne; simpa using (le_natDegree_of_ne_zero ne).trans (reverse_natDegree_le _))

theorem det_unr {x n} {V : LocalCorrespondence.WD x n} (h : V.inertiaInvariantsKerMonodromy = ⊤) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) (t u) :
    LocalCorrespondence.LF.nrm t u ^ n * (V.ρ u).det = (((x.q : ℂ) ^ (-t)) ^ n * (V.ρ Φ).det) ^ (-LocalCorrespondence.LF.deg u) := by
  rw [mul_zpow]
  refine congrArg₂ _ ?_ ?_
  · simp only [LocalCorrespondence.LF.nrm, ← Complex.cpow_mul_nat, ← Complex.cpow_mul_int]; refine congrArg _ ?_; push_cast; ring
  have : V.ρ (u * Φ ^ LocalCorrespondence.LF.deg u) = 1 := Matrix.mulVec_injective (_root_.funext fun y => by
    rw [Matrix.one_mulVec]
    exact (mem_inertiaInvariants_ker_monodromy₂.1 (h.ge (Submodule.mem_top (x := y)))).1 _
      (show LocalCorrespondence.LF.deg u + LocalCorrespondence.LF.deg u * LocalCorrespondence.LF.deg Φ = 0 by simp [hΦ]))
  have : (Matrix.detMonoidHom.comp V.ρ) (u * Φ ^ LocalCorrespondence.LF.deg u) = 1 := by rw [MonoidHom.comp_apply, this, map_one]
  rw [map_mul, map_zpow] at this
  rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left this

variable {ω : GQ → ℂ_[p]} (al : C.IsAlg B π.G ω 0) (cc : ∀ᶠ v in almostAll, ∀ φ, IsFrob π.G v φ → ω φ = -(π.H B.ι v).coeff π.N)
include al cc

set_option maxHeartbeats 1000000 in
theorem on_weil : ∃ a, LocalCorrespondence.IsArt a ∧ ∀ v (w : (pt π.K v).W), ∃ u, LocalCorrespondence.LF.deg u = WeilDeligneTheory.deg π.K v.ideal w ∧ a (LocalCorrespondence.lf (π.pl v)) u = recip π.K v w ∧
    ∀ V, π.IsPar (π.pl v) V → ω w = B.ι (LocalCorrespondence.LF.nrm π.x u ^ π.f.n * (V.ρ u).det) := by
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
  obtain ⟨j, c⟩ := exists_compatible_embedding B.ι
  obtain ⟨μ, rc, eμ⟩ := av.exists_rChar c alg
  refine ⟨a, art, fun v w => ?_⟩
  obtain ⟨u, d, e⟩ := lift _ _ _ (norm_recip w)
  refine ⟨u, d, e, fun V hV => ?_⟩
  have l : ((μ w).1 : PadicAlgCl p) = j.symm (η.loc _ (recip π.K v w)) := (rc.loc v.ideal v.isMaximal w).trans
    ((congrArg _ (Finset.prod_eq_one fun _ _ => zpow_zero _)).trans (mul_one _))
  rw [← eμ w (mem_grp w), l]
  refine Eq.trans (b := B.ι (η.loc _ (recip π.K v w))) (c _ (algebraic alg _ _)) (congrArg _ ?_)
  rw [eη, unit_loc, norm_recip, ← e, ← d, mul_comm]
  refine congrArg₂ _ ?_ (det _ _ hV u).symm
  have aux (q n : ℕ) (d : ℤ) (x : ℝ) : (((q : ℝ) ^ d : ℝ) : ℂ) ^ (x * n : ℂ) = ((q : ℂ) ^ (d * x : ℂ)) ^ n := by
    rw [Complex.cpow_mul_nat, Complex.cpow_int_mul' (by simp [Real.pi_pos]) (by simp [Real.pi_nonneg])]; simp
  refine Eq.trans ?_ (aux ..)
  congr 1; simp

theorem of_full {v} (ne : (π.H B.ι v).coeff π.N ≠ 0) (w : (pt π.K v).W) : ω w = (-(π.H B.ι v).coeff π.N) ^ (-WeilDeligneTheory.deg π.K v.ideal w) := by
  obtain ⟨_, -, h⟩ := on_weil al cc
  obtain ⟨u, d, -, h⟩ := h v w
  obtain ⟨V, hV⟩ := π.exists_isPar (π.pl v)
  obtain ⟨Φ, hΦ⟩ := exists_frob (LocalCorrespondence.lf (π.pl v))
  rw [H, coeff_map, N] at ne ⊢
  replace ne := (map_ne_zero B.ι).1 ne
  rw [h V hV, ← map_neg, top_coeff hV hΦ ne, ← map_zpow₀, ← d, det_unr (unr_of_coeff hV ne) hΦ]

end ArtinSoluble.Z.Form.CentralCharacterDeterminant
