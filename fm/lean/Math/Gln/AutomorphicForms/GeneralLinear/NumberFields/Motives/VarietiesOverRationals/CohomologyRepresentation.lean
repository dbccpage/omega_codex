import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.PointCountsUniqueness
import Gln.GaussianModel.Varieties.Tate.Spectrum
import Gln.GaussianModel.Varieties.PointCounts.IntegralModel

open Filter GaussianFoundations GaussianFoundations.Integers GaussianVarieties GaussianVarieties.Statement Matrix

noncomputable section
namespace GeneralLinearForms.Link.V

theorem matrices {H V : Type} [Group H] [TopologicalSpace H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (U : Representation ℂ H V)
    (c : ∀ v, Continuous fun z => U z v) (n : ∀ z v, ‖U z v‖ = ‖v‖) : ∃ (m : ℕ) (ρ : H →ₜ* unitaryGroup (Fin m) ℂ), ∀ z, (ρ z).val.charpoly = (U z).charpoly := by
  let b := stdOrthonormalBasis ℂ V
  let M := LinearMap.toMatrixOrthonormal b
  have u (z) : M (U z) ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', ← map_star, ← map_mul, ← map_one M]
    congr 1
    refine LinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
    rw [Module.End.mul_apply, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
    exact LinearIsometry.inner_map_map ⟨U z, n z⟩ x y
  refine ⟨_, ⟨⟨⟨fun z => ⟨_, u z⟩, Subtype.ext (by simp)⟩, fun z w => Subtype.ext (by simp)⟩, .subtype_mk (continuous_matrix fun i j => ?_) _⟩, fun z => LinearMap.charpoly_toMatrix _ b.toBasis⟩
  simp only [M, LinearMap.toMatrixOrthonormal_apply_apply]
  exact continuous_const.inner (c _)

theorem roots_smul {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (e : V ≃ₗ[ℂ] W)
    {f : Module.End ℂ V} {g : Module.End ℂ W} {c : ℂ} (c0 : c ≠ 0) (h : ∀ v, g (e v) = c • e (f v)) : f.charpoly.roots = g.charpoly.roots.map (· / c) := by
  have : g = e.conj (c • f) := LinearMap.ext fun w => by obtain ⟨v, rfl⟩ := e.surjective w; simp [h]
  rw [this, e.charpoly_conj]
  refine GaussianCohomology.Weil.eq_of_powerSum fun r => ?_
  have := GaussianCohomology.Weil.trace_pow_complex (c • f) r
  rw [smul_pow, map_smul, GaussianCohomology.Weil.trace_pow_complex] at this
  simp only [GaussianCohomology.Weil.powerSum, Multiset.map_map, Function.comp_def, div_eq_mul_inv, mul_pow, Multiset.sum_map_mul_right] at this ⊢
  rw [← this, smul_eq_mul, inv_pow]
  field_simp

theorem nss (m : ℕ) : Galois.NoSmallSubgroups (unitaryGroup (Fin m) ℂ) := by
  open scoped Matrix.Norms.Operator in
  exact Galois.noSmallSubgroups_of_injective (unitaryGroup (Fin m) ℂ).subtype continuous_subtype_val Subtype.val_injective

theorem rep [Setting] {Z : GaussianFoundations.Flow} {N : Cover Setting.Θ Z} {e : Z →ₜ* Setting.G} (fx : ∀ v, ∀ u ∈ N.act.periods v, Setting.Fixes (.ofAdd (Z.pos u), (e u)⁻¹) v)
    {γ σ} {T : EquivariantWeilCohomology γ Setting.modulus σ fun z => Setting.actOp z} (t2 : FrobeniusCountsPoints T) (X : Factor) {c} {S : Set (MvPolynomial (Fin (X.d + c + 1)) ℤ)}
    (hX : ∀ᶠ p in atTop, ∀ (K : Type) [Field K] [CharP K p], (X.points K).ncard = {x : Projectivization K (Fin (X.d + c + 1) → K) | ∀ f ∈ S, MvPolynomial.aeval x.rep f = 0}.ncard) :
    (∃ n α, Counts X.d c S n α) ∧ ∀ n α, Counts X.d c S n α → ∀ j ≤ 2 * X.d, ∃ (m : ℕ) (π : Z →ₜ* unitaryGroup (Fin m) ℂ),
      (∀ u, (π u).val.charpoly.roots = (T.spec X j (.ofAdd (Z.pos u), (e u)⁻¹)).map (· / Complex.exp (Z.pos u * (j / 2)))) ∧
      ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, LanglandsGroupTheory.IsFrobenius N p θ → (π θ).val.charpoly.roots = normalised α j p := by
  let ψ (u : Z) : Setting.Z := (.ofAdd (Z.pos u), (e u)⁻¹)
  have ψm (u v) : ψ (u * v) = ψ v * ψ u := Prod.ext (by simp [ψ, Z.pos_mul, mul_comm]) (by simp [ψ])
  have md {p : Nat.Primes} {u} (h : Z.pos u = Real.log p) : Setting.modulus (ψ u) = p := (congrArg Real.exp h).trans (Real.exp_log (by exact_mod_cast p.2.pos))
  have ex : ∀ᶠ p : Nat.Primes in cofinite, ∃ u, LanglandsGroupTheory.IsFrobenius N p u ∧ T.Counts X p (ψ u) :=
    (exists_of_likely ((likely_iff (Q := fun x => (∃ z, Setting.modulus z = x.1 ∧ Setting.Fixes z x.2) ∧
      ∀ z, Setting.modulus z = x.1 → Setting.Fixes z x.2 → T.Counts X x.1 z)).2 (t2 X) |>.and (LanglandsGroupTheory.Main.frobenius N).likely)).mono
      fun p ⟨v, ⟨_, h⟩, ⟨u, hu, l⟩, k⟩ => ⟨u, k u hu l, h _ (md l) (fx v u hu)⟩
  have ex' : ∀ᶠ p : ℕ in atTop, ∃ u, ∀ h : p.Prime, LanglandsGroupTheory.IsFrobenius N ⟨p, h⟩ u ∧ T.Counts X p (ψ u) := by
    rw [← Nat.cofinite_eq_atTop]
    refine ((eventually_cofinite.1 ex).image Subtype.val).subset fun p hp => ?_
    by_cases h : p.Prime
    · exact ⟨⟨p, h⟩, fun ⟨u, k⟩ => hp ⟨u, fun _ => k⟩, rfl⟩
    · exact absurd ⟨1, fun k => absurd k h⟩ hp
  obtain ⟨θ, hθ⟩ := ex'.choice
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hθ.and hX)
  have ct : Counts X.d c S n fun j p => T.spec X j (ψ (θ p)) := fun p l hp => by
    obtain ⟨⟨f, k⟩, x⟩ := (hn p l).imp_left (· hp)
    refine ⟨fun j a ha => (EquivariantWeilCohomology.norm_spec ha).trans (by rw [md f.pos]), fun K _ _ m hm => ?_⟩
    have := Fintype.ofFinite K
    have : Fact p.Prime := ⟨hp⟩
    have : CharP K p := charP_of_card_eq_prime_pow (Nat.card_eq_fintype_card.symm.trans hm)
    rw [← x K, k K m hm]
    exact Finset.sum_congr rfl fun j _ => by rw [T.trace_pow]; rfl
  refine ⟨⟨_, _, ct⟩, fun n' α hα j hj => ?_⟩
  obtain ⟨V, _, _, U, i, c1, c2, c3⟩ := EquivariantWeilCohomology.exists_unitary T X j
  have := i.symm.finiteDimensional
  obtain ⟨m, ρ, hρ⟩ := matrices U c1 c2
  let π : Z →ₜ* unitaryGroup (Fin m) ℂ := ⟨MonoidHom.mk' (fun u => ⟨(ρ (ψ u)).valᵀ, transpose_mem_unitaryGroup_iff.2 (ρ (ψ u)).2⟩) fun u v => Subtype.ext (by simp [ψm]),
    .subtype_mk (continuous_subtype_val.comp (ρ.continuous.comp ((continuous_ofAdd.comp Z.continuous_pos).prodMk e.continuous.inv))).matrix_transpose _⟩
  have big : ∀ᶠ p : Nat.Primes in cofinite, n ≤ p.1 ∧ n' ≤ p.1 :=
    (Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite).eventually ((eventually_ge_atTop n).and (eventually_ge_atTop n'))
  have r (u) : (π u).val.charpoly.roots = (T.spec X j (ψ u)).map (· / Complex.exp (Z.pos u * (j / 2))) := by
    change (ρ _).valᵀ.charpoly.roots = _
    rw [charpoly_transpose, hρ, roots_smul i (Complex.exp_ne_zero _) (c3 _)]
    rfl
  refine ⟨m, π, r, (big.and ((LanglandsGroupTheory.Main.frobenius N).conj.frobenius π (nss m))).mono fun p ⟨⟨l, l'⟩, h⟩ z hz => ?_⟩
  have f := ((hn p l).1 p.2).1
  obtain ⟨g, hg⟩ := h _ _ f hz
  have : (π z).val.charpoly = (π (θ p)).val.charpoly := by
    rw [show π z = _ from hg, map_mul, map_mul, Submonoid.coe_mul, charpoly_mul_comm, ← Submonoid.coe_mul, map_inv, inv_mul_cancel_left]
  rw [this, normalised, ← s_uniq _ _ _ _ _ _ _ ct hα p l l' p.2 j hj, r]
  congr 2 with x
  congr 1
  rw [f.pos, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos (by exact_mod_cast p.2.pos)]
  push_cast
  congr 1
  ring

theorem core (g : St_ground) (holds : ∀ [Ground], Holds) : Core := by
  obtain ⟨_, Z, N, e, hE, hA, fx⟩ := g
  obtain ⟨γ, σ, T, -, -, t2, -⟩ := holds
  refine ⟨_, _, inferInstance, _, Z, N, hE, hA, fun d c S hS => ?_⟩
  obtain ⟨X, rfl, hX⟩ := Count.exists_points hS
  exact (rep fx t2 X hX).imp_right fun h n α c j l => let ⟨m, π, _, k⟩ := h n α c j l; ⟨m, π, k⟩

end GeneralLinearForms.Link.V
