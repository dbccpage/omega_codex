import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.GenericCoefficient
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology PS
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {R : Type} [CommRing R] [Algebra ℂ_[p] R]
  [FiniteDimensional ℂ_[p] R] [IsLocalRing R] {Λ : Line K N} {η : Fin N → Kˣ →* Rˣ} {ω : GL (Fin N) K → R}

theorem Line.IsSph.follows (h : Λ.IsSph η ω) (gen : Generic η) {M : Type} [AddCommGroup M] [Module R M] {F : GL (Fin N) K → M}
    {s : Bool} {c : ℕ} (hF : Inv s c F)
    (H : ∀ x : GL (Fin N) K →₀ MvPolynomial (GL (Fin N) K) ℂ_[p],
      (∀ (η' : Fin N → Kˣ →* ℂ_[p]ˣ) ω', Λ.IsSph η' ω' → Rel s ω' (x.mapRange (MvPolynomial.aeval ω') (map_zero _))) →
      comb (x.mapRange (MvPolynomial.aeval ω) (map_zero _)) F = 0) : Follows s ω F := by
  obtain ⟨m, le, sm⟩ := ((eventually_ge_atTop c).and (eventually_small Λ.isOpen Λ.smooth)).exists
  obtain ⟨n, r, hr⟩ := exists_reps K N m
  choose I _ u a av using finite_avg (J := CongruenceSubgroupOfDepth K N m) congruenceSubgroupOfDepth_le_K0 (ϰ := 1) ⟨le_rfl, fun _ _ => rfl⟩ s
  simp only [MonoidHom.one_apply, Units.val_one, inv_one, one_smul] at av
  have fin : ∀ {R : Type} [CommRing R] [Algebra ℂ_[p] R] {η} {ω : _ → R}, Λ.IsSph η ω → ∀ g y,
      ∑ i, a g i • ω (onSide s y (onSide s (u g i).1 g)) = avg p fun u : CongruenceSubgroupOfDepth K N m => ω (onSide s y (onSide s u.1 g)) := fun {R _ _ _ ω} h g y =>
    (av g R (ω ∘ onSide s y) fun k hk => funext fun g => by
      have := h.isSph_equivariant_onSide (!s) ⟨k, sm.1 hk⟩ (onSide s y g)
      cases s <;> simpa [sm.2 ⟨k, sm.1 hk⟩ hk, mul_assoc] using this).symm
  obtain ⟨gd, w, v, e⟩ := exists_coef h
  obtain ⟨A, B, AB, sp⟩ := (dual η).factor (gd m sm) hr e s
  obtain ⟨⟨z, uz⟩, y, uy⟩ := ((cyclic_pair h gen e).elim sp).imp exists_minor exists_minor
  obtain ⟨d, φ, ud, eq⟩ : ∃ (d : R) (φ : Fin n → M), IsUnit d ∧ ∀ g, d • F g = ∑ j, (A g ⬝ᵥ B (y j)) • φ j := by
    let X := Matrix.of (A ∘ z) * (Matrix.of (B ∘ y)).transpose
    refine ⟨X.det, fun j => ∑ k, X.adjugate j k • F (z k), by rw [Matrix.det_mul, Matrix.det_transpose]; exact uz.mul uy, fun g => ?_⟩
    obtain ⟨x, hx⟩ := exists_relation a (fun g i => onSide s (u g i).1 g) (fun j => onSide s (y j)) z g
    refine sub_eq_zero.1 ((hx ω (fun g j => A g ⬝ᵥ B (y j)) F F (fun g j => (fin h _ _).trans (AB _ _)) fun g => ?_).symm.trans (H x fun η' ω' h' t => ?_))
    · have one : 1 = ∑ i, a g i := by simpa using av g ℂ_[p] 1 fun _ _ => rfl
      have : ∀ u : CongruenceSubgroupOfDepth K N m, F (onSide s u.1 g) = F g := fun u => congrFun (hF u (Kc_antitone le u.2)) g
      simp only [this, ← Finset.sum_smul, ← map_sum, ← one, map_one, one_smul]
    obtain ⟨gd, w, v, e⟩ := exists_coef h'
    obtain ⟨A, B, AB, -⟩ := (dual η').factor (gd m sm) hr e s
    exact (hx ω' (fun g j => A g ⬝ᵥ B (y j)) (ω' ∘ onSide s t) (A · ⬝ᵥ B t) (fun g j => (fin h' _ _).trans (AB _ _))
      fun g => (fin h' g t).trans (AB _ _)).trans (sub_eq_zero.2 (bordered (.of (A ∘ z)) (.of (B ∘ y)) (A g) (B t)))
  intro x hx
  have zero : ∀ y, ∑ g ∈ x.support, x g * A g ⬝ᵥ B y = 0 := fun y => by
    have l : HasCongruenceLevel _ ω := fun u m g => by rw [e, e]; exact congrArg (pair w) (hasLevel_translate₂ v u m g)
    simp only [← AB]
    refine (comb_avg x fun g => l.lc (fun u : CongruenceSubgroupOfDepth K N m => onSide s y (onSide s u.1 g)) (by cases s <;> simp only [onSide] <;> fun_prop)).trans
      ((congrArg _ (funext fun u => ?_)).trans (avg_const 0))
    have := hx (onSide s y u)
    cases s <;> simpa [Function.comp_def, mul_assoc] using this
  rw [← ud.smul_eq_zero, comb, Finsupp.sum, Finset.smul_sum]
  simp only [smul_comm d, eq, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_smul, ← Finset.sum_smul, zero, zero_smul, Finset.sum_const_zero]

variable (η ω) in
structure IsEdge (y : Bool → ℕ → GL (Fin N) K →₀ R) : Prop where
  borel : ∀ (M : Type) [AddCommGroup M] [Module R M] (F : GL (Fin N) K → M) s c c' b d, Follows s ω F → Upper b d → Inv s c F →
    Inv s c' (F ∘ onSide s b) → comb (y s c') (F ∘ onSide s b) = Multivectors.borel η s d • comb (y s c) F
  unit : ∀ s, ∃ g, ∃ᶠ c in atTop, IsUnit (comb (y s c) (ω ∘ onSide s g))

theorem Line.IsSph.exists_edge (h : Λ.IsSph η ω) (gen : Generic η) : ∃ y, IsEdge η ω y := by
  obtain ⟨m, sm⟩ := (eventually_small Λ.isOpen Λ.smooth).exists
  obtain ⟨gd, w, v, e⟩ := exists_coef h
  obtain ⟨cw, cv⟩ := cyclic_pair h gen e
  have D := dual η
  have gd := gd m sm
  have e' : ∀ g, ω g = pair v (tr g⁻¹ w) := fun g => by rw [pair_comm, D.adj, inv_inv, e]
  choose x hx using fun c => cw.onto true (dirac _ (max m c))
  choose y hy using fun c => cv.onto false (dirac _ (max m c))
  refine ⟨Bool.rec y x, fun M _ _ F s c c' b d f u i i' => ?_, fun s => Exists.imp (fun _ => Eventually.frequently) ?_⟩
  · obtain ⟨b, rfl, rfl⟩ := of_upper u
    cases s
    · exact (cv.borel (s := false) D.symm e gd hy f b i i').trans (by rw [chi_opp, inv_inv]; rfl)
    · exact (cw.borel (s := true) D e' (D.symm.good gd) hx f b i i').trans (by rw [show (PS.side true b)⁻¹ = b from inv_inv b]; rfl)
  · cases s
    exacts [cw.isUnit (s := false) D.symm e gd hy, cv.isUnit (s := true) D e' (D.symm.good gd) hx]

end ArtinSoluble.L.Multivectors
