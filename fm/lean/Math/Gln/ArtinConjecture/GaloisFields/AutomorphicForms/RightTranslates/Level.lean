import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RightTranslates.Statement
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RightTranslatePreservesGood
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities IsDedekindDomain

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

section loc
variable (v : RamanujanSelberg.Pl k)

theorem conj_bound (n : v.adicCompletion k) (hn : Valued.v n ≠ 0) (A A' D : Matrix (Fin r) (Fin r) (v.adicCompletion k))
    (hA : ∀ i j, Valued.v (n * A i j) ≤ 1) (hA' : ∀ i j, Valued.v (n * A' i j) ≤ 1) (β : WithZero (Multiplicative ℤ))
    (hD : ∀ i j, Valued.v (D i j) ≤ β * Valued.v n ^ 2) (i j : Fin r) : Valued.v ((A' * D * A) i j) ≤ β := by
  have e : n ^ 2 * (A' * D * A) i j = ∑ l, ∑ m, (n * A' i m) * D m l * (n * A l j) := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have hb : Valued.v (n ^ 2 * (A' * D * A) i j) ≤ β * Valued.v n ^ 2 := by
    rw [e]
    refine Valuation.map_sum_le _ fun l _ => Valuation.map_sum_le _ fun m _ => ?_
    rw [map_mul, map_mul]
    calc Valued.v (n * A' i m) * Valued.v (D m l) * Valued.v (n * A l j) ≤ 1 * (β * Valued.v n ^ 2) * 1 :=
          mul_le_mul' (mul_le_mul' (hA' i m) (hD m l)) (hA l j)
      _ = β * Valued.v n ^ 2 := by rw [one_mul, mul_one]
  rw [map_mul, map_pow] at hb
  have hn2 : Valued.v n ^ 2 ≠ 0 := pow_ne_zero 2 hn
  calc Valued.v ((A' * D * A) i j) = (Valued.v n ^ 2)⁻¹ * (Valued.v n ^ 2 * Valued.v ((A' * D * A) i j)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn2, one_mul]
    _ ≤ (Valued.v n ^ 2)⁻¹ * (β * Valued.v n ^ 2) := mul_le_mul' le_rfl hb
    _ = β := by rw [mul_comm β, ← mul_assoc, inv_mul_cancel₀ hn2, one_mul]

theorem val_conj (v : RamanujanSelberg.Pl k) (a x : GL (Fin r) (v.adicCompletion k)) :
    ((a⁻¹ * x * a : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1 =
      ((a⁻¹ : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) *
        ((x : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1) * (a : Matrix (Fin r) (Fin r) (v.adicCompletion k)) := by
  rw [Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul]

theorem inv_sub_one (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) :
    ((x⁻¹ : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1 =
      -(((x⁻¹ : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) *
        ((x : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1)) := by
  rw [Matrix.mul_sub, Units.inv_mul, Matrix.mul_one, neg_sub]

theorem loc_conj (v : RamanujanSelberg.Pl k) (a x : GL (Fin r) (v.adicCompletion k)) (n : v.adicCompletion k) (hn : Valued.v n ≠ 0)
    (hA : ∀ i j, Valued.v (n * (a : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j) ≤ 1)
    (hA' : ∀ i j, Valued.v (n * ((a⁻¹ : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j) ≤ 1)
    (β : WithZero (Multiplicative ℤ)) (hβ : β ≤ 1) (hx : x ∈ RamanujanSelberg.KO v r)
    (hxl : ∀ i j, Valued.v (((x : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1) i j) ≤ β * Valued.v n ^ 2) :
    a⁻¹ * x * a ∈ RamanujanSelberg.KO v r ∧
      ∀ i j, Valued.v ((((a⁻¹ * x * a : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1) i j) ≤ β := by
  have h1 : ∀ i j, Valued.v ((((a⁻¹ * x * a : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1) i j) ≤ β := by
    intro i j
    rw [val_conj]
    exact conj_bound v n hn _ _ _ hA hA' β hxl i j
  obtain ⟨hxi, hxi'⟩ := (ArtinGaloisProofs.HeckeLevelConjugation.mem_integralGL_iff_entries₂ v r).1 hx
  have hinv : ∀ i j, Valued.v ((((x⁻¹ : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1) i j) ≤
      β * Valued.v n ^ 2 := by
    intro i j
    rw [inv_sub_one, Matrix.neg_apply, Valuation.map_neg, Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul]
    calc _ ≤ 1 * (β * Valued.v n ^ 2) := mul_le_mul' ((IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (hxi' i l)) (hxl l j)
      _ = _ := one_mul _
  have h2 : ∀ i j, Valued.v (((((a⁻¹ * x * a)⁻¹ : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1) i j) ≤ β := by
    intro i j
    have e : (a⁻¹ * x * a)⁻¹ = a⁻¹ * x⁻¹ * a := by group
    rw [e, val_conj]
    exact conj_bound v n hn _ _ _ hA hA' β hinv i j
  have hint : ∀ (M : Matrix (Fin r) (Fin r) (v.adicCompletion k)), (∀ i j, Valued.v ((M - 1) i j) ≤ β) →
      ∀ i j, M i j ∈ v.adicCompletionIntegers k := by
    intro M hM i j
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    have : M i j = (M - 1) i j + (1 : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j := by
      rw [Matrix.sub_apply, sub_add_cancel]
    rw [this]
    refine Valuation.map_add_le _ ((hM i j).trans hβ) ?_
    rw [Matrix.one_apply]; split_ifs <;> simp
  exact ⟨(ArtinGaloisProofs.HeckeLevelConjugation.mem_integralGL_iff_entries₂ v r).2 ⟨hint _ h1, hint _ h2⟩, h1⟩

end loc

theorem moLevTr : ArtinGalois.AutomorphicHeckeAnalysis.RightTranslateHasLevel := by
  intro k _ _ r c L hL
  let C : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ k) := Set.range (fun p : Fin r × Fin r => (c.val p.1 p.2).2) ∪
    Set.range (fun p : Fin r × Fin r => ((c⁻¹ : RamanujanSelberg.G k r).val p.1 p.2).2)
  have hC : IsCompact C := ((Set.finite_range _).union (Set.finite_range _)).isCompact
  obtain ⟨N, hN0, hN⟩ := RankinSelbergTheory.den_cpt hC
  have hden : ∀ y ∈ C, ∀ v : RamanujanSelberg.Pl k, Valued.v ((N : v.adicCompletion k) * y v) ≤ 1 := by
    intro y hy v
    have := (SymplecticTransfer.mem_int_iff _).mpr (hN y hy v)
    rw [map_mul, map_natCast] at this
    exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 this
  refine ⟨L * N ^ 2, by positivity, fun f hf => ?_⟩
  intro u hu1 hu2 g
  show f (g * u * c) = f (g * c)
  have e : g * u * c = g * c * (c⁻¹ * u * c) := by group
  rw [e]
  refine hf _ ?_ (fun v => ?_) _
  ·
    let P : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k := RingHom.fst (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)
    have hu : (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)).map P = 1 := by
      ext i j; rw [Matrix.map_apply, Matrix.one_apply]; exact hu1 i j
    have hm : ((c⁻¹ * u * c : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)).map P = 1 := by
      rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, hu, Matrix.mul_one, ← Matrix.map_mul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero P) (map_one P)]
    intro i j
    have := congrFun (congrFun hm i) j
    rw [Matrix.map_apply, Matrix.one_apply] at this
    exact this
  · have hn : Valued.v (N : v.adicCompletion k) ≠ 0 := by
      rw [Valuation.ne_zero_iff, ← map_natCast (algebraMap k (v.adicCompletion k))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hN0.ne')
    rw [map_mul, map_mul, map_inv]
    obtain ⟨hx, hxl⟩ := hu2 v
    refine loc_conj v (cpt v c) (cpt v u) N hn (fun i j => hden _ (Or.inl ⟨(i, j), rfl⟩) v)
      (fun i j => ?_) _ (ArtinGaloisProofs.EigenfunctionModule₂.valued_natCast_le_one₃ v L) hx (fun i j => ?_)
    · rw [← map_inv]; exact hden _ (Or.inr ⟨(i, j), rfl⟩) v
    · have := hxl i j
      rwa [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow] at this

end ArtinGaloisProofs.RightTranslatePreservesGood
