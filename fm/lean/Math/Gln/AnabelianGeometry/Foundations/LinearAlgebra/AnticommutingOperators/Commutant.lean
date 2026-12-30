import Gln.AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.SimpleDimensionFour

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingCommutant

open Module Polynomial

variable {F L : Type} [Field F] [CharZero F] [AddCommGroup L] [Module F L]

theorem comm_aeval (η f : Module.End F L) (hf : f * η = η * f) (r : F[X]) :
    f * aeval η r = aeval η r * f := by
  have hle : Algebra.adjoin F {η} ≤ Subalgebra.centralizer F {f} := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact hf
  have hmem := hle (Polynomial.aeval_mem_adjoin_singleton (p := r) F η)
  rw [Subalgebra.mem_centralizer_iff] at hmem
  exact hmem f rfl

theorem false_of_comm (u v : (Module.End F L)ˣ) (h : u.1 * v.1 = v.1 * u.1) :
    ((u * v * u⁻¹ * v⁻¹).1 - 1) ^ 2 = 0 := by
  have huv : u * v = v * u := Units.ext (by rw [Units.val_mul, Units.val_mul, h])
  have h1 : u * v * u⁻¹ * v⁻¹ = 1 := by rw [huv]; group
  rw [h1]; simp

variable [FiniteDimensional F L]

theorem no_field (q : F[X]) [hq : Fact (Irreducible q)] (η : Module.End F L) (hqη : aeval η q = 0)
    (hdeg : 2 ≤ q.natDegree) (a b : Module.End F L) (u v : (Module.End F L)ˣ) (m n : F)
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a * a = m • 1) (hb : b * b = n • 1) (hab : a * b = -(b * a))
    (hua : a * u.1 = u.1 * a) (hub : b * u.1 = u.1 * b) (hva : a * v.1 = v.1 * a)
    (hvb : b * v.1 = v.1 * b)
    (hηa : a * η = η * a) (hηb : b * η = η * b) (hηu : u.1 * η = η * u.1) (hηv : v.1 * η = η * v.1)
    (hL : finrank F L = 4) : u.1 * v.1 = v.1 * u.1 := by
  let ψ : AdjoinRoot q →ₐ[F] Module.End F L :=
    Ideal.Quotient.liftₐ (Ideal.span {q}) (aeval η) (fun r hr => by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      rw [map_mul, hqη, mul_zero])
  have hψ : ∀ f : Module.End F L, f * η = η * f → ∀ k, f * ψ k = ψ k * f := by
    intro f hf k
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective k
    have e : ψ (AdjoinRoot.mk q r) = aeval η r := rfl
    rw [e]
    exact comm_aeval η f hf r
  let _ : Module (AdjoinRoot q) L := Module.compHom L ψ.toRingHom
  have hsmul : ∀ (k : AdjoinRoot q) (x : L), k • x = ψ k x := fun k x => rfl
  have _ : IsScalarTower F (AdjoinRoot q) L := ⟨fun c k x => by
    rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  have _ : FiniteDimensional F (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.out.ne_zero).finite
  have _ : FiniteDimensional (AdjoinRoot q) L := Module.Finite.of_restrictScalars_finite F _ L
  have hK : finrank F (AdjoinRoot q) = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hq.out.ne_zero).finrank]; rfl
  have htow := Module.finrank_mul_finrank F (AdjoinRoot q) L
  rw [hK, hL] at htow
  have hpos : 0 < finrank (AdjoinRoot q) L := by
    rcases Nat.eq_zero_or_pos (finrank (AdjoinRoot q) L) with h | h
    · rw [h] at htow; omega
    · exact h
  have h3 : finrank (AdjoinRoot q) L ≤ 3 := by nlinarith
  let lin : ∀ f : Module.End F L, f * η = η * f → Module.End (AdjoinRoot q) L := fun f hf =>
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun k x => by
        show f (ψ k x) = ψ k (f x)
        exact congrArg (fun φ : Module.End F L => φ x) (hψ f hf k) }
  have hlin : ∀ f hf x, lin f hf x = f x := fun _ _ _ => rfl
  have h2K : (2 : AdjoinRoot q) ≠ 0 := by
    have := (_root_.map_ne_zero (algebraMap F (AdjoinRoot q))).mpr (two_ne_zero (α := F))
    rwa [map_ofNat] at this
  have hmK : algebraMap F (AdjoinRoot q) m ≠ 0 := (_root_.map_ne_zero _).mpr hm
  have hnK : algebraMap F (AdjoinRoot q) n ≠ 0 := (_root_.map_ne_zero _).mpr hn
  have sq : ∀ (f : Module.End F L) hf (c : F), f * f = c • 1 →
      lin f hf * lin f hf = algebraMap F (AdjoinRoot q) c • 1 := by
    intro f hf c h
    refine LinearMap.ext fun x => ?_
    show f (f x) = algebraMap F (AdjoinRoot q) c • x
    rw [algebraMap_smul]
    have := congrArg (fun φ : Module.End F L => φ x) h
    simpa using this
  have cm : ∀ (f g : Module.End F L) hf hg, f * g = g * f → lin f hf * lin g hg = lin g hg * lin f hf := by
    intro f g hf hg h
    exact LinearMap.ext fun x => congrArg (fun φ : Module.End F L => φ x) h
  have an : ∀ (f g : Module.End F L) hf hg, f * g = -(g * f) →
      lin f hf * lin g hg = -(lin g hg * lin f hf) := by
    intro f g hf hg h
    exact LinearMap.ext fun x => congrArg (fun φ : Module.End F L => φ x) h
  obtain ⟨_, hs⟩ := AnticommutingSmallDimension.small h2K (lin a hηa) (lin b hηb) _ _ hmK hnK (sq a hηa m ha)
    (sq b hηb n hb) (an a b hηa hηb hab) hpos h3
  obtain ⟨c, hc⟩ := hs (lin u.1 hηu) (cm _ _ hηa hηu hua) (cm _ _ hηb hηu hub)
  obtain ⟨e, he⟩ := hs (lin v.1 hηv) (cm _ _ hηa hηv hva) (cm _ _ hηb hηv hvb)
  have hu : ∀ x, u.1 x = c • x := fun x => by
    have := congrArg (fun φ : Module.End (AdjoinRoot q) L => φ x) hc
    simp only [LinearMap.smul_apply, Module.End.one_apply] at this
    exact this
  have hv : ∀ x, v.1 x = e • x := fun x => by
    have := congrArg (fun φ : Module.End (AdjoinRoot q) L => φ x) he
    simp only [LinearMap.smul_apply, Module.End.one_apply] at this
    exact this
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, hu (v.1 x), hv x, hv (u.1 x), hu x, smul_smul,
    smul_smul, mul_comm]

theorem commutant (a b : Module.End F L) (u v : (Module.End F L)ˣ) (m n : F)
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a * a = m • 1) (hb : b * b = n • 1) (hab : a * b = -(b * a))
    (hua : a * u.1 = u.1 * a) (hub : b * u.1 = u.1 * b) (hva : a * v.1 = v.1 * a)
    (hvb : b * v.1 = v.1 * b) (hL : finrank F L = 4)
    (hsim : ∀ N : Submodule F L, (∀ x ∈ N, a x ∈ N) → (∀ x ∈ N, b x ∈ N) →
      (∀ x ∈ N, u.1 x ∈ N) → (∀ x ∈ N, v.1 x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hC : ((u * v * u⁻¹ * v⁻¹).1 - 1) ^ 2 ≠ 0)
    (η : Module.End F L) (hηa : a * η = η * a) (hηb : b * η = η * b) (hηu : u.1 * η = η * u.1)
    (hηv : v.1 * η = η * v.1) : ∃ c : F, η = c • 1 := by
  have _ : Nontrivial L := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank F L)
  have hint : IsIntegral F η := IsIntegral.of_finite F η
  have hp0 : minpoly F η ≠ 0 := minpoly.ne_zero hint
  have hpu : ¬ IsUnit (minpoly F η) := minpoly.not_isUnit F η
  obtain ⟨q, hqirr, s, hs⟩ := WfDvdMonoid.exists_irreducible_factor hpu hp0
  have inv : ∀ f : Module.End F L, f * η = η * f →
      ∀ x ∈ LinearMap.ker (aeval η q), f x ∈ LinearMap.ker (aeval η q) := by
    intro f hf x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := congrArg (fun φ : Module.End F L => φ x) (comm_aeval η f hf q)
    simp only [Module.End.mul_apply] at this
    rw [← this, hx, map_zero]
  have hq0 : aeval η q = 0 := by
    rcases hsim _ (inv a hηa) (inv b hηb) (inv u.1 hηu) (inv v.1 hηv) with h | h
    · exfalso
      have hinj : Function.Injective (aeval η q) := LinearMap.ker_eq_bot.mp h
      have hs0 : aeval η s = 0 := by
        refine LinearMap.ext fun x => hinj ?_
        have h1 := congrArg (fun φ : Module.End F L => φ x) (minpoly.aeval F η)
        rw [hs, map_mul] at h1
        simpa using h1
      have hsne : s ≠ 0 := by rintro rfl; rw [mul_zero] at hs; exact hp0 hs
      have hdeg := minpoly.degree_le_of_ne_zero F η hsne hs0
      have hle := Polynomial.natDegree_le_natDegree hdeg
      rw [hs, Polynomial.natDegree_mul hqirr.ne_zero hsne] at hle
      have := hqirr.natDegree_pos
      omega
    · exact LinearMap.ker_eq_top.mp h
  by_cases hd : 2 ≤ q.natDegree
  · exfalso
    have _ : Fact (Irreducible q) := ⟨hqirr⟩
    exact hC (false_of_comm u v (no_field q η hq0 hd a b u v m n hm hn ha hb hab hua hub hva hvb
      hηa hηb hηu hηv hL))
  · have hq1 : q.natDegree = 1 := by
      have := hqirr.natDegree_pos
      omega
    have heq := Polynomial.eq_X_add_C_of_natDegree_le_one hq1.le
    have hc1 : q.coeff 1 ≠ 0 := by
      rw [← hq1, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hqirr.ne_zero
    have e1 : (q.coeff 1) • η + (q.coeff 0) • (1 : Module.End F L) = 0 := by
      rw [heq] at hq0
      simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using hq0
    refine ⟨-(q.coeff 0) / q.coeff 1, ?_⟩
    calc η = (q.coeff 1)⁻¹ • ((q.coeff 1) • η) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
      _ = (q.coeff 1)⁻¹ • (-((q.coeff 0) • (1 : Module.End F L))) := by
        rw [eq_neg_of_add_eq_zero_left e1]
      _ = (-(q.coeff 0) / q.coeff 1) • 1 := by
        rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring

end AnticommutingCommutant
end PadicSections.G.LocalCurveModels
