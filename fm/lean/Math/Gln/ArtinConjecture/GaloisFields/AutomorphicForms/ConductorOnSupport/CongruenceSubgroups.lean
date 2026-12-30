import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConductorOnSupport.LevelGroup
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConductorCarrier
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGaloisProofs.SpectralMeasureRelations

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem lev_KL (v : RamanujanSelberg.Pl k) (L : ℕ) (w : RamanujanSelberg.G k r → ℂ) (hw : Lev L w) (y : GL (Fin r) (v.adicCompletion k))
    (hy : y ∈ LocalPrincipalCongruenceSubgroup v r L) (g : RamanujanSelberg.G k r) : w (g * RamanujanSelberg.finitePlaceEmbedding v y) = w g := by
  refine hw _ (fun i j => ?_) (fun u => ?_) g
  · rw [jFin_entry]
    show ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 + (singleFiniteAdele v ((y.val - 1) i j)).1 = _
    by_cases h : i = j
    · subst h; simp [singleFiniteAdele]; rfl
    · simp [h, singleFiniteAdele]; rfl
  · by_cases hu : u = v
    · subst hu; rw [cpt_jFin_same]; exact hy
    · rw [cpt_jFin_ne hu]
      refine ⟨(RamanujanSelberg.KO u r).one_mem, fun i j => ?_⟩
      simp

theorem exists_exp (v : RamanujanSelberg.Pl k) (L : ℕ) (hL : 0 < L) :
    ∃ e : ℕ, Valued.v (L : v.adicCompletion k) = WithZero.exp (-(e : ℤ)) := by
  have hL0 : (L : v.adicCompletion k) ≠ 0 := by exact_mod_cast hL.ne'
  have h0 : Valued.v (L : v.adicCompletion k) ≠ 0 := (Valuation.ne_zero_iff _).2 hL0
  have h1 : Valued.v (L : v.adicCompletion k) ≤ 1 := val_natCast_le_one v L
  have hlog : WithZero.log (Valued.v (L : v.adicCompletion k)) ≤ 0 := by
    rw [WithZero.log_le_iff_le_exp h0]; simpa using h1
  refine ⟨(-(WithZero.log (Valued.v (L : v.adicCompletion k)))).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log h0]

def mI (v : RamanujanSelberg.Pl k) : Ideal (v.adicCompletionIntegers k) where
  carrier := {a | Valued.v (a : v.adicCompletion k) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    push_cast
    exact lt_of_le_of_lt (Valuation.map_add_le_max' _ _ _) (max_lt ha hb)
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    push_cast
    rw [Valuation.map_mul]
    have hc : Valued.v (c : v.adicCompletion k) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 k) (K := k) v).1 c.2
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) ha

theorem mem_maximalCompact_of_sub_one_small (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k))
    (h : ∀ i j, Valued.v ((g.val - 1) i j) < 1) : g ∈ RamanujanSelberg.KO v r := by
  have hint : ∀ i j, Valued.v (g.val i j) ≤ 1 := by
    intro i j
    have e : g.val i j = (g.val - 1) i j + (1 : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j := by simp
    rw [e]
    refine le_trans (Valuation.map_add_le_max' _ _ _) (max_le (h i j).le ?_)
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let O := v.adicCompletionIntegers k
  let A : Matrix (Fin r) (Fin r) O := Matrix.of fun i j =>
    ⟨g.val i j, (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 k) (K := k) v).2 (hint i j)⟩
  have hA : O.subtype.mapMatrix A = g.val := by ext i j; rfl
  have hAI : (Ideal.Quotient.mk (mI v)).mapMatrix A = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
    have hmem : A i j - (1 : Matrix (Fin r) (Fin r) O) i j ∈ mI v := by
      show Valued.v ((A i j - (1 : Matrix (Fin r) (Fin r) O) i j : O) : v.adicCompletion k) < 1
      have : ((A i j - (1 : Matrix (Fin r) (Fin r) O) i j : O) : v.adicCompletion k) = (g.val - 1) i j := by
        by_cases hij : i = j <;> simp [A, Matrix.one_apply, hij]
      rw [this]; exact h i j
    have := (Ideal.Quotient.eq (I := mI v)).2 hmem
    rw [this, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  have hdet : A.det - 1 ∈ mI v := by
    rw [← Ideal.Quotient.eq, RingHom.map_det, hAI, Matrix.det_one, map_one]
  have hv1 : Valued.v (A.det : v.adicCompletion k) = 1 := by
    have e : (A.det : v.adicCompletion k) = 1 + ((A.det - 1 : O) : v.adicCompletion k) := by push_cast; ring
    rw [e]
    exact Valuation.map_one_add_of_lt _ hdet
  have hne : (A.det : v.adicCompletion k) ≠ 0 := by
    intro h0; rw [h0, Valuation.map_zero] at hv1; exact zero_ne_one hv1
  have hu : IsUnit A.det := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(A.det : v.adicCompletion k)⁻¹,
      (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 k) (K := k) v).2 (by rw [map_inv₀, hv1, inv_one])⟩, ?_⟩
    apply Subtype.ext
    simp [hne]
  obtain ⟨A', hA'⟩ := (Matrix.isUnit_iff_isUnit_det A).2 hu
  refine ⟨A', Units.ext ?_⟩
  rw [← hA, ← hA']
  rfl

end ArtinGaloisProofs.ConductorCarrier
