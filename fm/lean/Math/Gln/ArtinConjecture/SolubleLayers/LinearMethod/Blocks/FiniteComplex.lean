import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.BaseChange
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R n : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
  [Fintype n] [DecidableEq n]

structure Model (ρ : ContinuousWeilRep K R n) where
  (a b c : ℕ)
  d₀ : Matrix (Fin b) (Fin a) R
  d₁ : Matrix (Fin c) (Fin b) R
  e : Matrix (Fin c) (Fin c) R
  d_d : d₁ * d₀ = 0
  e_e : e * e = e
  e_d : e * d₁ = d₁
  κ : ∀ {S : Type} [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {f : R →+* S} {ρ' : ContinuousWeilRep K S n}, Over f ρ ρ' →
    (LinearMap.ker (d₁.map f).mulVecLin →ₗ[S] Coh ρ')
  surj : ∀ {S : Type} [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {f : R →+* S} {ρ'} (h : Over f ρ ρ'), Function.Surjective (κ h)
  κ_eq_zero : ∀ {S : Type} [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {f : R →+* S} {ρ'} (h : Over f ρ ρ') (x),
    κ h x = 0 ↔ ∃ y, d₀.map f *ᵥ y = x.1
  map_κ : ∀ {S T : Type} [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] [NormedCommRing T] [Algebra (Unr p) T] [Coef p T]
    {f : R →+* S} {g : S →+* T} {f' : R →+* T} {ρ' ρ''} (h : Over f ρ ρ') (k : Over g ρ' ρ'') (h' : Over f' ρ ρ''), g.comp f = f' →
    ∀ x y, (∀ i, g (x.1 i) = y.1 i) → k.map (κ h x) = κ h' y
  h0 : ∀ {S : Type} [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {f : R →+* S} {ρ'}, Over f ρ ρ' →
    Nonempty (LinearMap.ker (d₀.map f).mulVecLin ≃ₗ[S] LinearMap.ker (cob ρ'))
  top : ∀ {S : Type} [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {f : R →+* S} {ρ'}, Over f ρ ρ' →
    (∃ w : weil K, deg w.1 < 0 ∧ ∀ i j, ‖ρ' w i j‖ < 1) ∨ (∃ s, Acyclic (.pure s) ρ') →
    ∃ X : Matrix (Fin b) (Fin c) S, d₁.map f * X = e.map f

open HerrComplex in
theorem exists_model_two (hp : p ≠ 2) (ρ : ContinuousWeilRep K R n) : ∃ (M : Model ρ) (γ : inertia K) (Φ : weil K) (I J : Ivl) (h : Fund Φ I J), Gen γ ∧
    ∀ {S : Type} [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {f : R →+* S} {ρ'}, Over f ρ ρ' → (∀ r, ‖f r‖ ≤ ‖r‖) →
      ∀ (g : S) (X : Matrix (Fin M.b) (Fin M.c) S), M.d₁.map f * X = g • M.e.map f → ∀ y, ∃ x, (HerrComplex.sq ρ' γ h).d₁ x = g • y := by
  obtain ⟨γ, G⟩ := exists_gen K hp
  obtain ⟨Φ, fr⟩ := exists_isFrob K
  obtain ⟨I, J, h, a, b, c, ⟨P⟩⟩ := exists_fund_res ρ G fr
  obtain ⟨dd, ee, de⟩ := P.rels
  choose κ sur zero rep using fun (S : Type) [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] (f : R →+* S) (ρ') (o : Over f ρ ρ') => (fib o G P).1.pad_map ee de
  refine ⟨⟨a, b + a, c + a, rows P.m₀ (1 - P.e), diag P.m₁ P.e, diag 1 P.e, diag_rows _ _ _ _ dd (by simp [mul_sub, ee]), by simp [diag_mul, ee],
    by simp [diag_mul, ee], fun o => κ _ _ _ o, fun o => sur _ _ _ o, fun o => zero _ _ _ o,
    fun o k o' e x y q => HerrComplex.Rep.map G k (RingHom.congr_fun e) (fun _ => q _) (rep _ _ _ o x) (rep _ _ _ o' y),
    fun o => by rw [rows_map]; exact IsSubquotientIsoWithin.pad₀ (fib o G P).2.1, @fun S _ _ _ f ρ' o H => ?_⟩, γ, Φ, I, J, h, G, @fun S _ _ _ f ρ' o bd g X e => ?_⟩
  · obtain ⟨X, e⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 ((fib o G P).2.2 H)
    exact ⟨diag X 1, by simp [diag_map, diag_mul, e]⟩
  · refine (fib₀ o G P bd).2.2.2 g (X.submatrix (Fin.castAdd a) (Fin.castAdd a)) (Matrix.ext fun i j => ?_)
    simpa [diag, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply] using congr($e (Fin.castAdd a i) (Fin.castAdd a j))

theorem nonempty_model (hp : p ≠ 2) (ρ : ContinuousWeilRep K R n) : Nonempty (Model ρ) := (exists_model_two hp ρ).nonempty

end ArtinSoluble.L.Blk
