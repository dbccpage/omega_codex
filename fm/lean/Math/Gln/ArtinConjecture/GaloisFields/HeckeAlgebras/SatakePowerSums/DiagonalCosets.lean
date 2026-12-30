import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.SatakeExpansions
import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.Reduction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCosetBounds
open ArtinGaloisProofs.a5_e1a ArtinGaloisProofs.InducingDimensionUpperBound
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem norm_unif {x : LocalCorrespondence.LF} {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (x.q : ℝ)⁻¹ := by
  rw [NumberField.FinitePlace.norm_def]
  unfold RamanujanSelberg.Unif at h
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp only [LocalCorrespondence.LF.q]
  erw [WithZero.unzero_coe]
  simp

variable {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) {N : ℕ}

def integralUniformizer {ϖ : (w.adicCompletion k)ˣ} (h : RamanujanSelberg.Unif w ϖ) : O (LocalCorrespondence.lf w) :=
  ⟨(ϖ : (LocalCorrespondence.lf w).K), (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2
    (le_of_eq_of_le h (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by norm_num)))⟩

theorem ncard_orbit_diagonal_le_pow {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) (g : GL (Fin N) (w.adicCompletion k)) (m : Fin N → ℕ)
    (M : ℕ) (hm : ∀ i, m i ≤ M) (hg : g.val = (diagonal fun i => integralUniformizer w hϖ ^ m i).map (inc (LocalCorrespondence.lf w))) :
    (MulAction.orbit (RamanujanSelberg.KO w N) (g : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N)).Finite ∧
      (MulAction.orbit (RamanujanSelberg.KO w N) (g : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N)).ncard ≤
        ((LocalCorrespondence.lf w).q ^ M) ^ (N * N) := by
  set p := integralUniformizer w hϖ with hp_def
  have hp : Valued.v (p : (LocalCorrespondence.lf w).K) = WithZero.exp (-1) := hϖ
  let R := O (LocalCorrespondence.lf w) ⧸ UniformiserPowerIdeal p M
  have hR : Nat.card R = (LocalCorrespondence.lf w).q ^ M := card_quot hp M
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [hR]; exact pow_ne_zero _ q_ne)
  have inj : Function.Injective fun A : Matrix (Fin N) (Fin N) (O (LocalCorrespondence.lf w)) => A.map (inc (LocalCorrespondence.lf w)) :=
    Matrix.map_injective Subtype.val_injective
  let cl : GL (Fin N) (O (LocalCorrespondence.lf w)) → GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N :=
    fun U => QuotientGroup.mk (GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) U * g)
  let r : GL (Fin N) (O (LocalCorrespondence.lf w)) → (Fin N → Fin N → R) := fun U a b => Ideal.Quotient.mk _ (U.val a b)
  have conj : ∀ U V : GL (Fin N) (O (LocalCorrespondence.lf w)), r U = r V → ∃ Z : Matrix (Fin N) (Fin N) (O (LocalCorrespondence.lf w)),
      (g⁻¹ * (GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) U)⁻¹ * GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) V * g).val =
        Z.map (inc (LocalCorrespondence.lf w)) := by
    intro U V hUV
    have hd : ∀ a b, p ^ M ∣ V.val a b - U.val a b := fun a b => by
      have e : Ideal.Quotient.mk (UniformiserPowerIdeal p M) (V.val a b) = Ideal.Quotient.mk (UniformiserPowerIdeal p M) (U.val a b) :=
        (congrFun (congrFun hUV a) b).symm
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at e
      exact e
    choose X hX using hd
    let Y : Matrix (Fin N) (Fin N) (O (LocalCorrespondence.lf w)) := (U⁻¹).val * Matrix.of X
    have hUV' : (U⁻¹ * V).val = 1 + p ^ M • Y := by
      have e : V.val = U.val + p ^ M • Matrix.of X := by
        refine Matrix.ext fun a b => ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        linear_combination hX a b
      rw [Units.val_mul, e, Matrix.mul_add, Units.inv_mul, Matrix.mul_smul]
    let Z : Matrix (Fin N) (Fin N) (O (LocalCorrespondence.lf w)) := 1 + Matrix.of fun a b => p ^ (M - m a + m b) * Y a b
    let D : Matrix (Fin N) (Fin N) (O (LocalCorrespondence.lf w)) := diagonal fun i => p ^ m i
    have hDZ : (U⁻¹ * V).val * D = D * Z := by
      rw [hUV']
      refine Matrix.ext fun a b => ?_
      have hab : m a + (M - m a + m b) = M + m b := by have := hm a; omega
      have he : p ^ M * Y a b * p ^ m b = p ^ m a * (p ^ (M - m a + m b) * Y a b) := by
        rw [← mul_assoc (p ^ m a), ← pow_add, hab, pow_add]; ring
      simp only [D, Z, mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        mul_add, add_mul]
      rw [he]
      by_cases h : a = b
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    refine ⟨Z, ?_⟩
    have e1 : (GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) (U⁻¹ * V)).val * g.val = g.val * Z.map (inc (LocalCorrespondence.lf w)) := by
      rw [hg]
      change ((U⁻¹ * V).val).map (inc (LocalCorrespondence.lf w)) * D.map (inc (LocalCorrespondence.lf w)) = _
      rw [← Matrix.map_mul, ← Matrix.map_mul, hDZ]
    rw [mul_assoc g⁻¹, ← map_inv, ← map_mul, mul_assoc g⁻¹, Units.val_mul, Units.val_mul, e1, Units.inv_mul_cancel_left]
  have key : ∀ U V, r U = r V → cl U = cl V := by
    intro U V h
    obtain ⟨Z, hZ⟩ := conj U V h
    obtain ⟨Z', hZ'⟩ := conj V U h.symm
    refine QuotientGroup.eq.2 ?_
    have e : (GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) U * g)⁻¹ * (GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) V * g) =
        g⁻¹ * (GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) U)⁻¹ * GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) V * g := by group
    have e' : g⁻¹ * (GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) V)⁻¹ * GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) U * g =
        (g⁻¹ * (GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) U)⁻¹ * GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) V * g)⁻¹ := by group
    rw [e]
    generalize g⁻¹ * (GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) U)⁻¹ * GeneralLinearGroup.map (inc (LocalCorrespondence.lf w)) V * g = T
      at hZ e'
    rw [e'] at hZ'
    have m1 : Z * Z' = 1 := inj (by
      simp only [Matrix.map_mul, ← hZ, ← hZ', Units.mul_inv]
      exact (Matrix.map_one _ (map_zero _) (map_one _)).symm)
    have m2 : Z' * Z = 1 := inj (by
      simp only [Matrix.map_mul, ← hZ, ← hZ', Units.inv_mul]
      exact (Matrix.map_one _ (map_zero _) (map_one _)).symm)
    exact ⟨⟨Z, Z', m1, m2⟩, Units.ext hZ.symm⟩
  let G' : (Fin N → Fin N → R) → GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N :=
    fun A => if h : ∃ U, r U = A then cl h.choose else cl 1
  have hsub : MulAction.orbit (RamanujanSelberg.KO w N) (g : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N) ⊆ Set.range G' := by
    rintro _ ⟨⟨u, U, rfl⟩, rfl⟩
    have hex : ∃ V, r V = r U := ⟨U, rfl⟩
    refine ⟨r U, ?_⟩
    simp only [G', dif_pos hex]
    exact key _ _ hex.choose_spec
  refine ⟨(Set.finite_range G').subset hsub, ?_⟩
  calc (MulAction.orbit (RamanujanSelberg.KO w N) (g : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N)).ncard
      ≤ (Set.range G').ncard := Set.ncard_le_ncard hsub (Set.finite_range G')
    _ ≤ Nat.card (Fin N → Fin N → R) := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (Set.ncard_univ _).le
    _ = _ := by simp only [Nat.card_fun, Nat.card_fin, hR, ← pow_mul, mul_assoc]

theorem dpow_data {ϖ : (w.adicCompletion k)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) (μ : Fin N → ℤ) (h0 : ∀ i, 0 ≤ μ i)
    (g : GL (Fin N) (w.adicCompletion k)) (hg : ArtinGalois.AutomorphicAnalyticInputs.dpow w ϖ μ g) :
    (∀ a b, ‖(g.val a b : (LocalCorrespondence.lf w).K)‖ ≤ 1) ∧
    (MulAction.orbit (RamanujanSelberg.KO w N) (g : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N)).Finite ∧
    ‖(g.val.det : (LocalCorrespondence.lf w).K)‖⁻¹ = ((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, μ i) ∧
    ((MulAction.orbit (RamanujanSelberg.KO w N) (g : GL (Fin N) (w.adicCompletion k) ⧸ RamanujanSelberg.KO w N)).ncard : ℝ) ≤
      (((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, μ i)) ^ (N * N) := by
  obtain ⟨m, rfl⟩ : ∃ m : Fin N → ℕ, μ = fun i => (m i : ℤ) :=
    ⟨fun i => (μ i).toNat, funext fun i => (Int.toNat_of_nonneg (h0 i)).symm⟩
  have hD : g.val = (diagonal fun i => integralUniformizer w hϖ ^ m i).map (inc (LocalCorrespondence.lf w)) := by
    rw [hg, Matrix.diagonal_map (map_zero _)]
    congr 1
  have hs : (((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, (m i : ℤ))) = (((LocalCorrespondence.lf w).q ^ (∑ i, m i) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, zpow_natCast, Nat.cast_pow]
  have hc := ncard_orbit_diagonal_le_pow w hϖ g m (∑ i, m i) (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) hD
  refine ⟨fun a b => ?_, hc.1, ?_, ?_⟩
  · rw [hD]; exact nrm_le _
  · rw [hs, hD, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_diagonal, Finset.prod_pow_eq_pow_sum, map_pow]
    have hn : ‖(inc (LocalCorrespondence.lf w)) (integralUniformizer w hϖ)‖ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹ := norm_unif (x := LocalCorrespondence.lf w) hϖ
    rw [norm_pow, hn, inv_pow, inv_inv, Nat.cast_pow]
  · rw [hs]; exact_mod_cast hc.2

end ArtinGaloisProofs.HeckeCosetBounds
