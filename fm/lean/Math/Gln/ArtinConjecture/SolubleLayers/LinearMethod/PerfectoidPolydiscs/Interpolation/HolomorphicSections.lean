import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Interpolation.MultilinearForm
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation
open Loc Blk Chars
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K}
  {A B : Type} [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra ℂ_[p] A] [IsScalarTower (PadicAlgCl p) ℂ_[p] A]
  [NormedCommRing B] [NormedAlgebra (PadicAlgCl p) B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B]
  [NormedAlgebra ℂ_[p] B] [IsScalarTower (PadicAlgCl p) ℂ_[p] B]
  [HasQuad K] {Λ : Legs F} {N a : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [IsUltrametricDist V] [CompleteSpace V]
  [FiniteDimensional ℂ_[p] A] [IsLocalRing A] {D : Dat Λ N a V} {β : Fin N → Kˣ →ₜ* Aˣ} {χ : Chars Kˣ ℂ_[p]}
open scoped Matrix
namespace At
variable (E : At D β)

def zariskiNhds (χ : Chars Kˣ ℂ_[p]) : Filter (Chars Kˣ ℂ_[p]) where
  sets := {s | ∃ g : _ → A, UnifLim (monomials Kˣ ℂ_[p]) E.U g ∧ IsUnit (g χ) ∧ ∀ ψ ∈ E.U, IsUnit (g ψ) → ψ ∈ s}
  univ_sets := ⟨_, .const 1, by simp⟩
  sets_of_superset := fun ⟨g, a, b, c⟩ le => ⟨g, a, b, fun ψ m u => le (c ψ m u)⟩
  inter_sets := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul E.aff.unif a', b.mul b', fun ψ m u => (IsUnit.mul_iff.1 u).imp (c ψ m) (c' ψ m)⟩

variable {E} (m : χ ∈ E.U) (cl : Clear a β χ)
include m cl

theorem clear [NeZero a] : ∀ᶠ ψ in E.zariskiNhds χ, Clear a β ψ := by
  refine .and (eventually_all.2 fun k => ?_) ?_
  · obtain ⟨g, _, u, -, h⟩ := chart m cl (k, 0); exact ⟨_, E.hol g, u, fun ψ m u => (h ψ m u).1⟩
  refine ((((Set.finite_Iic fun _ : Fin N => 2 ^ (N * a)).diff (t := {0})).eventually_all
    (p := fun e (ψ : Chars Kˣ ℂ_[p]) => AvoidsH2Collisions (∏ k, twist (β k) (.id _) ψ ^ e k))).2 fun e q => ?_).mono fun ψ h e n l => h e ⟨l, n⟩
  have sp {ψ} (m : ψ ∈ E.U) : Spec (E.φ ψ) (∏ k, E.η (k, 0) ^ e k) (∏ k, twist (β k) (.id _) ψ ^ e k) :=
    ⟨(E.lin ψ).isHom (E.cont.comp (E.R.continuous ψ)), fun u => by simp only [prod_val, map_prod, map_pow, (E.spec m _).eq]⟩
  generalize ∏ k, E.η (k, 0) ^ e k = δ at sp
  have one (l : Emb p K → ℤ) : ∀ᶠ ψ in E.zariskiNhds χ, (∀ σ, 0 < l σ) → Avoids (∏ k, twist (β k) (.id _) ψ ^ e k) (mono l * absK) := eventually_imp_distrib_left.2 fun pos => by
    obtain ⟨u, h⟩ := avoids_iff.1 (cl.2 e q.2 q.1 l pos)
    exact ⟨_, ((E.hol (δ u)).congr fun ψ m => (sp m).eq u).sub (.const _), h, fun _ _ => .of_isUnit⟩
  obtain ⟨g, hol, u, h⟩ := (finite_collisions δ).eventually_all.2 fun l _ => one l
  exact ⟨g, hol, u, fun ψ m u l pos => (em _).elim (Avoids.map · (sp m) (E.lin ψ)) fun n => h ψ m u l (.inr ⟨pos, n⟩) pos⟩

variable {U : Set (Chars Kˣ ℂ_[p])} (aff : Affinoid U) (sub : U ⊆ E.U) (mem : χ ∈ U)
omit m
include aff sub mem

theorem frame (j) : ∃ (w : Emb p K → H (E.η j)) (G : _ → A), UnifLim (monomials Kˣ ℂ_[p]) U G ∧ IsUnit (G χ) ∧
    ∀ s : ∀ ψ : Chars Kˣ ℂ_[p], H (twist (β j.1) (.id _) ψ), IsSec (monomials Kˣ ℂ_[p]) U s → ∃ c : _ → _ → A,
      (∀ σ, UnifLim (monomials Kˣ ℂ_[p]) U (c σ)) ∧ ∀ ψ m, G ψ • s ψ = ∑ σ, c σ ψ • (E.spec (sub m) j).map (w σ) := by
  classical
  have m := mem
  obtain ⟨_, w, u, -, h⟩ := chart (sub m) cl j
  obtain ⟨b, hb⟩ := (h χ (sub m) u).2
  obtain ⟨R, η, is⟩ := (isFam_twist aff (β j.1) (.id _)).exists_fn ⟨χ, m⟩
  have lift (σ) : ∃ y, ∀ ψ m, (is ψ m).map y = (E.spec (sub m) j).map (w σ) := (is.exists_cls (s := fun ψ => if m : ψ ∈ U then (E.spec (sub m) j).map (w σ) else 0)
    ⟨E.R.R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, E.φ, 1, _, w σ, aff.unif, fun r => (E.hol r).mono sub, fun ψ m =>
      ⟨E.lin ψ, fun r => (E.ρ_le _).trans (by simpa using E.R.le_norm ψ r), E.spec (sub m) j, by simp [m]⟩⟩).imp fun y h ψ m => by simp [h ψ m, m]
  choose y hy using lift
  obtain ⟨n, g, s, d, e, k⟩ := exists_charts D.hp η
  replace k := k A _ _ (is χ m) (R.lin χ)
  obtain ⟨i, u⟩ := exists_unit (k.1.1 (cl.1 _))
  let M : Matrix _ _ R.R := .of fun σ => d i (y σ)
  have cr (x) : (M.det * g i) • x = ∑ σ, ((d i x ᵥ* M.adjugate) σ * g i) • y σ := by
    simp only [mul_smul, e, ← Fintype.linearCombination_apply R.R (s i), ← LinearMap.map_smul (Fintype.linearCombination R.R (s i)), ← map_sum]
    exact congrArg _ (.trans (by simp [Matrix.adjugate_mul, Matrix.vecMul_smul]) (Matrix.vecMul_eq_sum _ M))
  refine ⟨w, _, R.hol (M.det * g i), ?_, fun t sec => (is.exists_cls sec).elim fun x hx => ⟨_, fun σ => R.hol ((d i x ᵥ* M.adjugate) σ * g i), fun ψ m => ?_⟩⟩
  · rw [map_mul, RingHom.map_det]
    refine (isUnit_of_mul_isUnit_left (y := (Matrix.of fun σ τ => b.repr ((is χ m).map (s i σ)) τ).det) ?_).mul u
    rw [← Matrix.det_mul, show _ * _ = Matrix.diagonal fun _ => R.ev χ (g i) from Matrix.ext fun σ τ => ?_, Matrix.det_diagonal]
    · exact IsUnit.prod_univ_iff.2 fun _ => u
    simpa [hy _ _ m, ← hb, M, Matrix.mul_apply, Matrix.diagonal_apply, Finsupp.single_apply] using congrArg (fun x => b.repr ((is χ m).map x) τ) (e i (y σ)).symm
  · simpa only [map_sum, LinearMap.map_smulₛₗ, hx ψ m, hy _ ψ m] using congrArg (is ψ m).map (cr x)

theorem interp [NeZero a] {z : Transfer a V β} (hz : ∀ ψ Z, Clear a β ψ → Z ∈ D.forms β ψ → ∀ m, E.IsMultilinearFormOf Z (z ψ Z) m) :
    ∃ g : Chars Kˣ ℂ_[p] → ℂ_[p], Approx U g ∧ g χ ≠ 0 ∧
    ∀ s : ∀ (j : Fin N × Fin a) ψ, H (twist (β j.1) (.id _) ψ), (∀ j, IsSec (monomials Kˣ ℂ_[p]) U (s j)) →
      ∃ (n : ℕ) (r : Fin n → A) (t : Fin n → Chars Kˣ ℂ_[p] → V), (∀ k, Approx U (t k)) ∧ ∀ ψ ∈ U,
        (∀ k, t k ψ ∈ D.S ψ) ∧ ∀ Z ∈ D.forms β ψ, g ψ • z ψ Z (s · ψ) = ∑ k, r k * Z (t k ψ) := by
  classical
  have bd := aff.unif
  choose w G hG uG crd using frame cl aff sub mem
  choose r t ur rel using fun σ : _ → Emb p K => exists_rel (sub mem) cl fun j => w j (σ j)
  obtain ⟨g, hg, ug, clear⟩ := clear (sub mem) cl
  obtain ⟨x, ux, n, nil⟩ := exists_res p A
  obtain ⟨Δ, hΔ, eΔ⟩ : ∃ Δ, UnifLim (monomials Kˣ ℂ_[p]) U Δ ∧ ∀ ψ, Δ ψ = g ψ * E.φ ψ (∏ σ, r σ) * ∏ j, G j ψ :=
    ⟨_, ((hg.mul E.aff.unif (E.hol _)).mono sub).mul bd (.prod bd _ fun j _ => hG j), fun _ => rfl⟩
  have hx : UnifLim _ U fun ψ => x (Δ ψ) := hΔ.map x.toLinearMap.toContinuousLinearMap
  have hx' := hx.smul bd (.const (1 : A))
  obtain ⟨Q, hQ, eQ⟩ : ∃ Q : _ → A, UnifLim (monomials Kˣ ℂ_[p]) U Q ∧ ∀ ψ, Q ψ * Δ ψ = x (Δ ψ) ^ n • 1 := by
    refine ⟨_, .sum (.range n) fun i _ => (hx'.pow bd i).mul bd ((hx'.sub hΔ).pow bd (n - 1 - i)), fun ψ => ?_⟩
    have zero : (x (Δ ψ) • 1 - Δ ψ) ^ n = 0 := nil.le (Ideal.pow_mem_pow (by simp) n)
    simpa only [sub_sub_cancel, zero, sub_zero, smul_pow, one_pow] using geom_sum₂_mul (x (Δ ψ) • 1 : A) (x (Δ ψ) • 1 - Δ ψ) n
  refine ⟨_, (hx.pow bd (n + 1)).approx, pow_ne_zero _ ((ux _).1 (by simp [eΔ, ug, ur, uG])), fun s sec => ?_⟩
  choose c hc ec using fun j => crd j _ (sec j)
  obtain ⟨C, hC, eC⟩ : ∃ C : _ → _ → A, (∀ σ, UnifLim (monomials Kˣ ℂ_[p]) U (C σ)) ∧ ∀ ψ ∈ U, ∀ Z ∈ D.forms β ψ,
      x (Δ ψ) ^ (n + 1) • z ψ Z (s · ψ) = ∑ σ, C σ ψ * Z (t σ ψ) := by
    refine ⟨_, fun σ => hx.smul bd (hQ.mul bd (((hg.mul E.aff.unif (E.hol (∏ τ ∈ {σ}ᶜ, r τ))).mono sub).mul bd (.prod bd .univ fun j _ => hc j (σ j)))), fun ψ m Z hZ => ?_⟩
    by_cases u : x (Δ ψ) = 0; simp [u]
    replace u := (ux _).2 u; rw [eΔ, mul_assoc] at u
    have val (σ) := (hz ψ Z (clear ψ (sub m) (isUnit_of_mul_isUnit_left u)) hZ (sub m) _).eq (sub m) hZ (rel σ)
    have ex := congrArg (z ψ Z) (funext fun j => ec j ψ m)
    simp only [MultilinearMap.map_sum, MultilinearMap.map_smul_univ, smul_eq_mul] at ex
    simp only [smul_mul_assoc, ← Finset.smul_sum, pow_succ', mul_smul]
    refine congrArg _ ?_
    rw [← smul_one_mul, ← eQ, eΔ, mul_assoc, mul_assoc, ex, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [val, Fintype.prod_eq_mul_prod_compl σ, map_mul]; ring
  have b := Module.finBasis ℂ_[p] A
  refine ⟨_, b, fun k ψ => ∑ σ, b.repr (C σ ψ) k • t σ ψ, fun k => (UnifLim.sum _ fun σ _ =>
    ((hC σ).map (b.coord k).toContinuousLinearMap).smul bd ((rel σ).hol.mono sub).unif).approx, fun ψ m => ⟨fun k P h => ?_, fun Z hZ => ?_⟩⟩
  · simp [(rel _).mem (sub m) P h]
  · simp only [eC ψ m Z hZ, map_sum, Finset.mul_sum, map_smul, mul_smul_comm]
    rw [Finset.sum_comm]; simp only [← smul_mul_assoc, ← Finset.sum_mul, b.sum_repr]

end At
end ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation
