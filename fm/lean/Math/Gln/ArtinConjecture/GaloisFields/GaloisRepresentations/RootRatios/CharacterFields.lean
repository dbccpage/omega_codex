import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r15_2
open ArtinGalois.ReciprocityTheoremAssembly
variable {p : ℕ} [Fact p.Prime]

theorem exists_sep {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (hc : Fintype.card ι ≤ Fintype.card κ)
    (U : Set (ι → κ → ℤ_[p])) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ v ∈ U, LinearIndependent ℤ_[p] v := by
  classical
  obtain ⟨u, hu⟩ := hne
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  set A : Matrix ι ι ℤ_[p] := Matrix.of fun i j => u i (e j) with hA
  let v : ℤ_[p] → ι → κ → ℤ_[p] := fun t i => u i + t • Pi.single (e i) 1
  have hv : Continuous v := continuous_pi fun i => continuous_pi fun c => by
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hp0 : Tendsto (fun m : ℕ => (p : ℤ_[p]) ^ m) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hin : Function.Injective (fun m : ℕ => (p : ℤ_[p]) ^ m) := fun a b h => by
    simpa using congrArg PadicInt.valuation h
  have hroots : {t : ℤ_[p] | (-A).charpoly.IsRoot t}.Finite :=
    Polynomial.finite_setOf_isRoot (Matrix.charpoly_monic _).ne_zero
  have h1 : ∀ᶠ m : ℕ in atTop, ¬ (-A).charpoly.IsRoot ((p : ℤ_[p]) ^ m) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hin.tendsto_cofinite.eventually hroots.compl_mem_cofinite
  have h2 : ∀ᶠ m : ℕ in atTop, v ((p : ℤ_[p]) ^ m) ∈ U := by
    refine ((hv.tendsto 0).comp hp0).eventually (hU.mem_nhds ?_)
    simpa [v] using hu
  obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
  refine ⟨_, hm2, ?_⟩
  apply LinearIndependent.of_comp (LinearMap.funLeft ℤ_[p] ℤ_[p] e)
  have hd : (Matrix.scalar ι ((p : ℤ_[p]) ^ m) + A).det ≠ 0 := by
    intro h0; apply hm1
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, sub_neg_eq_add, h0]
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hd
  convert hrows using 1
  funext i j
  by_cases hij : i = j
  · subst hij; simp [v, A, LinearMap.funLeft, add_comm]
  · simp [v, A, LinearMap.funLeft, Matrix.diagonal, hij, Pi.single_apply, Ne.symm hij]

variable {D₀ D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} {X : Fam D k m} {ρ : Det D.GK (ZMod p) X.T} (a : AxOn D₀ X ρ)

def ent (g : 𝔾 p) (b : ZMod p) : WeightAlgebra k D₀.d := MvPowerSeries.C (a.ψ b g : k.O) * (a.θ (D₀.ξ b g) : WeightAlgebra k D₀.d)

theorem r_K1 (g : D₀.GK) (h : (g : 𝔾 p) ∈ D₀.K1) : a.r g = Matrix.diagonal (ent a g) := by
  ext i j
  rw [a.hr, D₀.act_K1 h]
  by_cases hij : i = j
  · subst hij; simp [ent]
  · simp [hij]

theorem ent_mul {g h : 𝔾 p} (hg : g ∈ D₀.K1) (hh : h ∈ D₀.K1) (b : ZMod p) :
    ent a (g * h) b = ent a g b * ent a h b := by
  have := a.r.map_mul (⟨g, D₀.K1_le_K hg⟩ : D₀.GK) ⟨h, D₀.K1_le_K hh⟩
  rw [r_K1 a _ (mul_mem hg hh), r_K1 a _ hg, r_K1 a _ hh, Matrix.diagonal_mul_diagonal] at this
  exact congrFun (Matrix.diagonal_injective this) b

theorem psi_mul {g h : 𝔾 p} (hg : g ∈ D₀.K1) (hh : h ∈ D₀.K1) (b : ZMod p) :
    a.ψ b (g * h) = a.ψ b g * a.ψ b h := by
  have := ent_mul a hg hh b
  simp only [ent, D₀.ξ_mul_K1 (D₀.K1_le_K hg) hh, map_mul, Units.val_mul] at this
  apply Units.ext
  apply MvPowerSeries.C_injective (σ := Fin D₀.d) (R := k.O)
  apply mul_right_cancel₀ (mul_ne_zero (Units.ne_zero (a.θ (D₀.ξ b g))) (Units.ne_zero (a.θ (D₀.ξ b h))))
  rw [Units.val_mul, map_mul]
  linear_combination this

theorem charpolyRev_diagonal {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (v : ι → R) :
    (Matrix.diagonal v).charpolyRev = ∏ i, (1 - C (v i) * Polynomial.X) := by
  have : ((1 : Matrix ι ι R[X]) - (Polynomial.X : R[X]) • (Matrix.diagonal v).map C) =
      Matrix.diagonal fun i => 1 - C (v i) * Polynomial.X := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [Matrix.charpolyRev, this, Matrix.det_diagonal]

theorem map_C_pow (d n : ℕ) (o : k.O) (h : o ∈ Ring.jacobson k.O ^ n) :
    (MvPowerSeries.C o : WeightAlgebra k d) ∈ Ring.jacobson (WeightAlgebra k d) ^ n := by
  have h1 : (Ring.jacobson k.O).map (MvPowerSeries.C : k.O →+* WeightAlgebra k d) ≤ Ring.jacobson (WeightAlgebra k d) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro x hx hu
    exact hx (by simpa using hu.map (MvPowerSeries.constantCoeff))
  exact Ideal.pow_right_mono h1 n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)

def grp (n : ℕ) : Subgroup (𝔾 p) where
  carrier := {h | h ∈ D₀.K1 ∧ ∀ b, (a.ψ b h : k.O) - 1 ∈ Ring.jacobson k.O ^ n ∧ ∃ y, D₀.ξ b h = y ^ p ^ n}
  one_mem' := by
    refine ⟨one_mem _, fun b => ⟨?_, 1, ?_⟩⟩
    · have := psi_mul a (one_mem D₀.K1) (one_mem D₀.K1) b
      rw [one_mul, left_eq_mul] at this
      simp [this]
    · have := D₀.ξ_mul_K1 (one_mem D₀.K) (one_mem D₀.K1) b
      rw [one_mul, left_eq_mul] at this
      simp [this]
  mul_mem' := by
    rintro g h ⟨hg, g'⟩ ⟨hh, h'⟩
    refine ⟨mul_mem hg hh, fun b => ?_⟩
    obtain ⟨g1, y, gy⟩ := g' b
    obtain ⟨h1, z, hz⟩ := h' b
    refine ⟨?_, y * z, by rw [D₀.ξ_mul_K1 (D₀.K1_le_K hg) hh, gy, hz, mul_pow]⟩
    rw [psi_mul a hg hh, Units.val_mul]
    have e : (a.ψ b g : k.O) * a.ψ b h - 1 = (a.ψ b g : k.O) * ((a.ψ b h : k.O) - 1) + ((a.ψ b g : k.O) - 1) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ h1) g1
  inv_mem' := by
    rintro g ⟨hg, g'⟩
    refine ⟨inv_mem hg, fun b => ?_⟩
    obtain ⟨g1, y, gy⟩ := g' b
    have e := psi_mul a hg (inv_mem hg) b
    have e' := D₀.ξ_mul_K1 (D₀.K1_le_K hg) (inv_mem hg) b
    have o := psi_mul a (one_mem D₀.K1) (one_mem D₀.K1) b
    have o' := D₀.ξ_mul_K1 (one_mem D₀.K) (one_mem D₀.K1) b
    rw [one_mul, left_eq_mul] at o o'
    rw [mul_inv_cancel, o] at e
    rw [mul_inv_cancel, o', gy] at e'
    refine ⟨?_, y⁻¹, by rw [inv_pow]; exact (inv_eq_of_mul_eq_one_right e'.symm).symm⟩
    have u : (a.ψ b g⁻¹ : k.O) - 1 = -((a.ψ b g⁻¹ : k.O) * ((a.ψ b g : k.O) - 1)) := by
      have := congrArg Units.val e
      rw [Units.val_one, Units.val_mul] at this
      linear_combination -this
    rw [u]
    exact neg_mem (Ideal.mul_mem_left _ _ g1)

theorem grp_open (n : ℕ) : IsOpen (grp a n : Set (𝔾 p)) := by
  have o1 : (1 : 𝔾 p) ∈ grp a n := one_mem _
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hK : 𝓝 (1 : 𝔾 p) = Filter.map Subtype.val (𝓝 (1 : D₀.GK)) :=
    ((D₀.K.isOpen.isOpenEmbedding_subtypeVal).map_nhds_eq (1 : D₀.GK)).symm
  have hψ : ∀ b, ∀ᶠ h in 𝓝 (1 : 𝔾 p), (a.ψ b h : k.O) - 1 ∈ Ring.jacobson k.O ^ n := by
    intro b
    obtain ⟨N, -, -, hc⟩ := a.ψ_cont b
    rw [hK, Filter.eventually_map]
    filter_upwards [hc n 1] with t ht
    have e : (a.ψ b ((1 : D₀.GK) : 𝔾 p) : k.O) = 1 := by
      have := psi_mul a (one_mem D₀.K1) (one_mem D₀.K1) b
      rw [one_mul, left_eq_mul] at this
      simp [this]
    rw [e] at ht
    exact Ideal.mul_le_left (show _ ∈ Ring.jacobson k.O ^ n * N from ht)
  have hξ : ∀ b, ∀ᶠ h in 𝓝 (1 : 𝔾 p), ∃ y, D₀.ξ b h = y ^ p ^ n := by
    intro b
    have e : D₀.ξ b 1 = 1 := by
      have := D₀.ξ_mul_K1 (one_mem D₀.K) (one_mem D₀.K1) b
      rwa [one_mul, left_eq_mul] at this
    have hc := (D₀.ξ_continuousOn b).continuousAt (D₀.K.isOpen.mem_nhds (one_mem D₀.K))
    have hlim : Tendsto (fun h => Multiplicative.toAdd (D₀.ξ b h)) (𝓝 1) (𝓝 0) := by
      have := (continuous_toAdd.tendsto _).comp hc.tendsto
      rwa [e, toAdd_one] at this
    have hball : ∀ i, ∀ᶠ h in 𝓝 (1 : 𝔾 p), Multiplicative.toAdd (D₀.ξ b h) i ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
      intro i
      filter_upwards [((tendsto_pi_nhds.1 hlim) i).eventually (Metric.ball_mem_nhds (0 : ℤ_[p])
        (show (0:ℝ) < (p : ℝ) ^ (-n : ℤ) from zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _))] with h hh
      rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
      exact le_of_lt (mem_ball_zero_iff.1 hh)
    filter_upwards [eventually_all.2 hball] with h hh
    choose c hc using fun i => Ideal.mem_span_singleton'.1 (hh i)
    refine ⟨Multiplicative.ofAdd c, ?_⟩
    rw [← ofAdd_nsmul, ← ofAdd_toAdd (D₀.ξ b h)]
    congr 1
    funext i
    rw [← hc i]; simp [mul_comm]
  filter_upwards [D₀.K1.isOpen.mem_nhds (one_mem D₀.K1), eventually_all.2 hψ, eventually_all.2 hξ] with h h1 h2 h3
  exact ⟨h1, fun b => ⟨h2 b, h3 b⟩⟩

theorem exists_field (n : ℕ) : ∃ L : LimitField p, IsFixedField L.toSubgroup ∧ ∀ h ∈ L, h ∈ grp a n := by
  refine ⟨⟨grp a n, grp_open a n⟩, ?_, fun h hh => hh⟩
  refine ArtinSoluble.isFixedField_of_unramOutside (K := D₀.K1) D₀.K1_fixed (isLevel_pPlaces _).toIsPrimeSet
    (fun w hw => ⟨p, hw⟩) ?_
  rintro w hw g ⟨gI, gK⟩
  refine ⟨gK, fun b => ⟨?_, 1, ?_⟩⟩
  · simp [a.ψ_unr b w hw g gI gK]
  · rw [D₀.ξ_unram b w hw g gI (D₀.K1_le_K gK), one_pow]

theorem ent_near {n : ℕ} {g h : 𝔾 p} (hg : g ∈ D₀.K1) (hh : h ∈ grp a n) (b : ZMod p) :
    ent a (g * h) b - ent a g b ∈ Ring.jacobson (WeightAlgebra k D₀.d) ^ n := by
  obtain ⟨hK, hh⟩ := hh
  obtain ⟨h1, y, hy⟩ := hh b
  obtain ⟨z, ez, hz⟩ := a.univ.2 y n
  have e : ent a h b - 1 = MvPowerSeries.C ((a.ψ b h : k.O) - 1) * (a.θ (D₀.ξ b h) : WeightAlgebra k D₀.d) + z := by
    rw [← ez, hy, ent, hy, map_sub, map_one]; ring
  rw [ent_mul a hg hK, ← mul_sub_one, e]
  exact Ideal.mul_mem_left _ _ (add_mem (Ideal.mul_mem_right _ _ (map_C_pow D₀.d n _ h1)) hz)

end ArtinGaloisProofs.r15_2
