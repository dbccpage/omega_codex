import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Purity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.TaylorCoefficients
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Chars Multivectors

variable {p N : ℕ} [Fact p.Prime] {ι G G₁ C V : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [CommGroup G₁] [TopologicalSpace G₁] [IsFiniteZpModule p G₁]
  [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [IsAlgClosed C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)] {ϖ : C} (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1)
include h0 h1

theorem exists_off (β : Blocks N C K) {loc : ∀ v, (K v)ˣ →ₜ* G} (ind : ∀ v, ∃ a b, Indep p (loc v a) (loc v b))
    {π : tateAlg (Chars.ball C (.univ : Set G) ‖ϖ‖)} (hπ : π = 0 ∨ Prime π) : ∃ χ, π.1 χ = 0 ∧ ∀ v i, Blk.Off (blk β loc χ.1 v i) := by
  have := Tate.isRad h0 h1
  choose a b ind using ind
  have pr : (Ideal.span {π}).IsPrime := hπ.elim (fun e => e ▸ Tate.isPrime_zero) fun h => (Ideal.span_singleton_prime h.ne_zero).2 h
  let u (a : ∀ v, (K v)ˣ) (x : Σ x : V × Fin N, (K x.1)ˣ →ₜ* Cˣ) :=
    Tate.form ‖ϖ‖ (.single (loc _ (a x.1.1)) 1) (logForm (.single (a x.1.1) 1) (x.2 / β x.1.1 x.1.2))
  have big : Tate.Big Tate.pt {χ : Chars.ball C (.univ : Set G) ‖ϖ‖ | ∀ v i, Blk.Off (blk β loc χ.1 v i)} := by
    refine .of_relPrime (Finset.univ.sigma fun x : V × Fin N => (TaylorCoefficients.finite_bad (K x.1) C ‖(β x.1 x.2 Blk.primeUnit₂ : C)‖).toFinset) (u a) (u b) fun χ n => ?_
    obtain ⟨v, n⟩ := not_forall.1 n
    obtain ⟨i, n⟩ := not_forall.1 n
    obtain ⟨l, m, h⟩ := ind v
    obtain ⟨η, h1, h2⟩ := TaylorCoefficients.exists_log C ⟨l, m, h⟩
    obtain ⟨η', h3, -⟩ := TaylorCoefficients.exists_log C ⟨l, m, h.symm⟩
    exact ⟨⟨(v, i), blk β loc χ.1 v i⟩, by simp [n, Chars.norm_eq_one], Tate.isRelPrime_form h1 h2 h3 _ _, by simp [u, Tate.pt_form]⟩
  obtain ⟨χ, m, e, -⟩ := big.exists_mem (Tate.good G C _) pr (a := 1) fun h => pr.one_notMem (Ideal.mem_span_singleton.2 h)
  exact ⟨χ, e, m⟩

theorem approx_lead {β : Blocks N C K} {loc : ∀ v, (K v)ˣ →ₜ* G₁} {z} (an : IsAnalytic (C := C) β loc z) (hp : p ≠ 2) (χ₀ : Chars G₁ C) (π : G₁ →ₜ* G)
    (n : ℕ) {y : G₁ →ₜ* Multiplicative ℤ_[p]} (hy : ∀ v u, y (loc v u) = 1) {x : Chars G C} (hx : x ∈ Chars.ball C .univ ‖ϖ‖)
    (off : ∀ v i, Blk.Off (blk β loc (χ₀ * x.comp π) v i)) : ∃ g : Chars G C → C, Approx (Chars.ball C .univ ‖ϖ‖) g ∧ g x ≠ 0 ∧
      ∀ s : ∀ χ : Chars G C, Position (blk β loc (χ₀ * χ.comp π)), (∀ a, Blk.IsSec (monomials G C) (Chars.ball C .univ ‖ϖ‖) (s · a)) →
        ∃ f : Chars G C → C, Approx (Chars.ball C .univ ‖ϖ‖) f ∧
          ∀ χ ∈ Chars.ball C .univ ‖ϖ‖, ∀ d, HasLead n y (z · _ (s χ)) (χ₀ * χ.comp π) d → f χ = g χ * d := by
  have aff := affinoid_ball (G := G × Multiplicative ℤ_[p]) (C := C) h1
  have up {χ : Chars G C} (h : χ ∈ Chars.ball C .univ ‖ϖ‖) : χ.comp (.fst G (Multiplicative ℤ_[p])) ∈ Chars.ball C .univ ‖ϖ‖ := fun _ _ => h _ trivial
  obtain ⟨g, hg, g0, -, H⟩ := an.coset hp χ₀ (π.prod y) (δ := fun ψ => blk β loc (χ₀ * (ψ.comp (.inl _ _)).comp π))
    (fun ψ => funext₂ fun v i => ext_val fun u => by simp [hy]) aff (up hx) off
  refine ⟨fun χ => g (χ.comp (.fst _ _)), by simpa using hg.affine (affinoid_ball h1) 1 (.fst _ _) fun χ h => by simpa using up h, g0, fun s hs => ?_⟩
  obtain ⟨θ, θ0, θ1, T⟩ := TaylorCoefficients.exists_taylor (p := p) G h0 h1
  obtain ⟨a, ha, sa⟩ := T _ (H (fun ψ => s (ψ.comp (.inl _ _))) fun a => (hs a).comp aff.unif (·.comp (.inl _ _)) (fun _ h _ _ => h _ trivial)
    (by rintro _ ⟨g, rfl⟩; exact .of_mem ⟨(g, 1), rfl⟩))
  obtain ⟨b, -, sb⟩ := T _ hg
  refine ⟨_, ha n, fun χ hχ d ld => TaylorCoefficients.coeff_eq (nhdsWithin_le_nhds (sa χ hχ)) ?_⟩
  have b0 : g (χ.comp (.fst _ _)) = b χ 0 := by simpa [θ0, show (1 : Chars _ C).comp (.snd G (Multiplicative ℤ_[p])) = 1 from rfl] using (sb χ hχ).self_of_nhds.unique (hasSum_single 0 fun m n => by simp [n])
  replace θ1 := θ1.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [b0]
  refine ((TaylorCoefficients.tendsto (nhdsWithin_le_nhds (sb χ hχ))).mul (Tendsto.comp (f := θ) ld (tendsto_comap_iff.2 (tendsto_id.congr' (EventuallyEq.symm θ1))))).congr'
    (θ1.mono fun t e => ?_)
  simp only [Function.comp_apply, e, smul_eq_mul, mul_div_assoc]
  exact congrArg _ (congrArg₂ (fun ξ ψ => z ξ _ (s ψ) / t ^ n) (mul_assoc ..) (ext_val fun g => by simp))

end ArtinSoluble.L.LagrangianBundles
