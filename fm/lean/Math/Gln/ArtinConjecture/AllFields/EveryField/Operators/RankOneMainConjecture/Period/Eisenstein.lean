import Gln.ArtinConjecture.AllFields.EveryField.Operators.DifferentialsThirdKind.SeparationModP
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.AlgebraicCharacterPeriod
open ArtinSoluble.L.Loc ArtinSoluble.L.Op ArtinSoluble.L.Op.EllipticFunctions PowerSeries
open ArtinSoluble.C.Rec (Pole M)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {s : Bool} {Ω Ω' : ℂ_[p]}
  {μ μ' : (k → ℤ) → Pole p Unit → ℂ_[p]} {φ : k → ℤ}

theorem pair_eq (E : Q.IsEis s Ω μ) (d : IsDiv p φ) (a r) :
    Ω ^ (r + 1) * M.pair (μ φ) (univariateClassicalVector 𝔈 s (EllipticFunctions.ball 0 a) r 0) = Q.ι (ek (Q.emb s) (fun l => φ l * EllipticFunctions.ball 0 a (Q.e l)) r 0) := by
  have bl : Q.ι ∘ EllipticFunctions.ball 0 a = EllipticFunctions.ball 0 a := by ext; simp [EllipticFunctions.ball]
  have cc := bl ▸ Tr.isCc_ball (p := p) 0 a
  rw [← bl, E.val φ d _ (cc.1.desc _ _ Q.ι.injective) ((hasCompactSupport_comp_left (map_eq_zero Q.ι)).1 cc.2), Quad.val1, Quad.per, pow_zero, add_zero,
    one_div, mul_inv_cancel_left₀ (pow_ne_zero _ E.ne)]

theorem pair_zero (E : Q.IsEis s Ω μ) (E' : Q.IsEis s Ω' μ') (ne : Ω ≠ Ω') (d : IsDiv p φ) (r) : M.pair (μ φ) (univariateClassicalVector 𝔈 s (EllipticFunctions.ball 0 0) (r + 1) 0) = 0 := by
  obtain ⟨h, l, e⟩ := exists_trace (𝔈 := 𝔈) (s := s) (μ := μ φ) fun α => ArtinSoluble.Z.wittSubring_le_integers (E.witt φ α)
  obtain ⟨h', l', e'⟩ := exists_trace (𝔈 := 𝔈) (s := s) (μ := μ' φ) fun α => ArtinSoluble.Z.wittSubring_le_integers (E'.witt φ α)
  have key (a r) : Ω ^ (r + 1) * jet 𝔈 s h r a = Ω' ^ (r + 1) * jet 𝔈 s h' r a := by rw [← e, ← e', pair_eq E d, pair_eq E' d]
  have z {g : ℂ_[p]⟦X⟧} {c} (b : SeriesBoundedBy g c) (z : ∀ a, jet 𝔈 s g 0 a = 0) (r a) : jet 𝔈 s g r a = 0 := by
    have : g = 0 := ext fun n => norm_le_zero_iff.1 (Bdd.le_of_tor (𝔈 := 𝔈) (s := s) ⟨_, b⟩ (fun a => norm_le_zero_iff.2 (z a)) n)
    rw [this, ← zero_smul ℂ_[p] g, Kron.j_smul, zero_mul]
  have lin (r a) : jet 𝔈 s (Ω • h + -Ω' • h') r a = Ω * jet 𝔈 s h r a + -Ω' * jet 𝔈 s h' r a := by
    rw [Kron.j_add (l.conv.smul _) (l'.conv.smul _), Kron.j_smul, Kron.j_smul]
  have one := z (SeriesBoundedBy.add (f := Ω • h) (g := -Ω' • h') (fun n => (l.smul Ω n).trans (le_max_left ..)) fun n => (l'.smul (-Ω') n).trans (le_max_right ..))
    (fun a => by rw [lin]; linear_combination key a 0) 1
  rw [e, Kron.j_succ]
  refine z (c := 1 / ‖𝔈.per s s‖ / ‖𝔈.per s s‖) ((le_der_iff ..).2 fun n => ?_) (fun a => mul_left_cancel₀ (mul_ne_zero E.ne (sub_ne_zero.2 ne)) ?_) r 0
  · rw [mul_div_cancel₀ _ (norm_ne_zero_iff.2 (𝔈.per_ne_zero s s)), coeff_derivative, norm_mul, ← Nat.cast_succ]
    exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (l _)
  · rw [← Kron.j_succ]; linear_combination key a 1 - Ω' * (lin 1 a).symm.trans (one a)

theorem isParam (E' : Q.IsEis s Ω' μ') : IsParam Q s Ω' := by
  obtain ⟨𝔭, P⟩ := exists_periods Q
  obtain ⟨μ, E⟩ : ∃ μ, Q.IsEis s (𝔭.Ω s) μ := ⟨_, 𝔭.isEis s⟩
  suffices e : 𝔭.Ω s = Ω' from e ▸ P s
  by_contra ne
  obtain ⟨φ, g, l⟩ := ArtinAllFields.EF.Op.DifferentialsThirdKind.separate (P s) E (Nat.not_dvd_of_pos_of_lt three_pos (by have := Q.seven_le; omega)) {Tr.dg p s 0} 1 (by simp)
    (Finset.mem_singleton_self _) (by simp)
  have : μ φ = 0 := eq_zero_of_pair_univariateClassicalVector (𝔈 := 𝔈) (s := s) (fun α => ArtinSoluble.Z.wittSubring_le_integers (E.witt φ α)) 0 0 1 fun n _ r h => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Deuring₂.pair_scale E g.thetaAdmissible_of_good, pair_zero E E' ne (Deuring₂.div_scale g.thetaAdmissible_of_good n), mul_zero]
  norm_num [this] at l

end ArtinAllFields.EF.MC.RankOneMainConjecture.AlgebraicCharacterPeriod
