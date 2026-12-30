import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.FrobeniusOrder
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

theorem mem_kx_of_mem_boundedValuationMatrices {V : P ka K} {g : GL (Fin k) K} (h : g.val ∈ BoundedValuationMatrices k V 1) (h' : (g⁻¹).val ∈ BoundedValuationMatrices k V 1) : g ∈ Kx k V := by
  obtain ⟨y, hy⟩ := exists_mapMatrix_eq_of_mem_boundedValuationMatrices h
  obtain ⟨z, hz⟩ := exists_mapMatrix_eq_of_mem_boundedValuationMatrices h'
  have hi : Function.Injective (V.1.subtype.mapMatrix : Matrix (Fin k) (Fin k) V.1 →+* _) := Matrix.map_injective Subtype.val_injective
  exact ⟨⟨y, z, hi (by rw [map_mul, hy, hz, Units.mul_inv, map_one]), hi (by rw [map_mul, hy, hz, Units.inv_mul, map_one])⟩, Units.ext hy⟩

theorem valuation_unif_pos₃ {V : P ka K} {t : K} (ht : B.IsUnif V t) : 0 < V.1.valuation t := by
  simpa [pos_iff_ne_zero] using ne_zero_of_isUnif₁₂ ht

theorem exists_mem_boundedValuationMatrices (hF : B.IsFunField ka K) {V : P ka K} {t : K} (ht : B.IsUnif V t) (y : Matrix (Fin k) (Fin k) K) :
    ∃ r : ℕ, y ∈ BoundedValuationMatrices k V (V.1.valuation t ^ (-(r : ℤ))) := by
  have : ∀ a : K, ∃ r : ℕ, V.1.valuation a ≤ V.1.valuation t ^ (-(r : ℤ)) := fun a => by
    by_cases h : a = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨n, hn⟩ := IdeleDivisorExistence.ord_ex hF V a h
    exact ⟨n.natAbs, by rw [hn t ht]; exact zpow_le_zpow_right_of_le_one₀ (valuation_unif_pos₃ ht) ht.1.le (by omega)⟩
  choose r hr using this
  refine ⟨Finset.univ.sup fun p : Fin k × Fin k => r (y p.1 p.2), fun a b => (hr _).trans
    (zpow_le_zpow_right_of_le_one₀ (valuation_unif_pos₃ ht) ht.1.le ?_)⟩
  have := Finset.le_sup (f := fun p : Fin k × Fin k => r (y p.1 p.2)) (Finset.mem_univ (a, b))
  simpa using this

theorem lattice_exists_conj_mem_maximalCompact_of_bounded_zpow (hF : B.IsFunField ka K) {V : P ka K} (c : GL (Fin k) K) (s : K)
    (h : ∀ i : ℤ, (c ^ i).val ∈ BoundedValuationMatrices k V (V.1.valuation s)) : ∃ g, g⁻¹ * c * g ∈ Kx k V := by
  have := PadicSections.H.place_isDiscreteValuationRing₂ hF V
  let M : Submodule V.1 (Fin k → K) :=
    { carrier := {v | ∀ (i : ℤ) a, V.1.valuation (((c ^ i).val *ᵥ v) a) ≤ V.1.valuation s}
      add_mem' := fun hy hz i a => by rw [mulVec_add]; exact Valuation.map_add_le _ (hy i a) (hz i a)
      zero_mem' := fun i a => by simp
      smul_mem' := fun o v hv i a => by
        have : (o • v : Fin k → K) = o.1 • v := rfl
        rw [this, mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
        simpa using mul_le_mul' (V.1.valuation_le_one o) (hv i a) }
  have hM : ∀ (j : ℤ), ∀ v ∈ M, (c ^ j).val *ᵥ v ∈ M := fun j v hv i a => by
    rw [mulVec_mulVec, ← Units.val_mul, ← _root_.zpow_add]; exact hv _ a
  have : Submodule.IsLattice K M := by
    refine ⟨Submodule.FG.of_le (T := Submodule.span V.1 (Set.range fun a => Pi.single a s))
      (Submodule.fg_span (Set.finite_range _)) fun v hv => ?_, eq_top_iff.2 ?_⟩
    · rw [← Finset.univ_sum_single v]
      refine sum_mem fun a _ => ?_
      obtain ⟨o, ho⟩ := (V.1.valuation_le_iff (v a) s).1 (by simpa using hv 0 a)
      have : (Pi.single a (v a) : Fin k → K) = o • Pi.single a s := by rw [← Pi.single_smul, ← ho]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · rw [← (Pi.basisFun K (Fin k)).span_eq]
      refine Submodule.span_mono ?_
      rintro _ ⟨b, rfl⟩ i a
      simpa using h i a b
  let b := Module.finBasisOfFinrankEq V.1 M ((Submodule.IsLattice.finrank_of_pi K M).trans (Fintype.card_fin k))
  obtain ⟨g, hg⟩ : IsUnit (Matrix.of fun i j => (b j).1 i) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    have : (Matrix.of fun i j => (b j).1 i).col = b.extendOfIsLattice K := by
      ext j i; simp [Matrix.col]
    rw [this]; exact (b.extendOfIsLattice K).linearIndependent
  have key : ∀ j : ℤ, (g⁻¹ * c ^ j * g).val ∈ BoundedValuationMatrices k V 1 := fun j => by
    have : (c ^ j).val * g.val = g.val * Matrix.of fun i l => (b.repr ⟨_, hM j _ (b l).2⟩ i).1 := by
      ext i l
      have := congrArg (fun v : M => v.1 i) (b.sum_repr ⟨_, hM j _ (b l).2⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at this
      rw [hg]
      exact this.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    rw [mul_assoc, Units.val_mul, Units.val_mul, this, Units.inv_mul_cancel_left]
    exact fun i l => V.1.valuation_le_one _
  exact ⟨g, mem_kx_of_mem_boundedValuationMatrices (by simpa using key 1) (by simpa [mul_assoc] using key (-1))⟩

theorem isUnit_cyclic_matrix_of_irreducible_charpoly (γ : Matrix (Fin k) (Fin k) K) (h : Irreducible γ.charpoly) (i₀ : Fin k) :
    IsUnit (Matrix.of fun i j : Fin k => (γ ^ j.1) i i₀) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun a ha => ?_
  by_contra h0
  let p := (degreeLTEquiv K k).symm a
  have hp : p.1 ≠ 0 := fun e => h0 ((degreeLTEquiv K k).symm.map_eq_zero_iff.1 (Subtype.ext e))
  obtain ⟨u, v, e⟩ := (h.coprime_iff_not_dvd (n := p.1)).2 (not_dvd_of_degree_lt hp (by
    rw [charpoly_degree_eq_dim, Fintype.card_fin]; exact mem_degreeLT.1 p.2))
  have e2 := congrFun (congrFun (congrArg (aeval γ) e) i₀) i₀
  have e3 : ∀ i, aeval γ p.1 i i₀ = 0 := fun i => by
    have : p.1 = ∑ j : Fin k, monomial j (a j) := rfl
    rw [this, map_sum, Matrix.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (congrFun ha i)
    rw [aeval_monomial, ← Algebra.smul_def]; exact mul_comm _ _
  simp [aeval_self_charpoly, Matrix.mul_apply, e3] at e2

theorem eq_sum_smul_pow_of_commute_cyclic (γ Q y : Matrix (Fin k) (Fin k) K) (i₀ : Fin k) (hQ : (Matrix.of fun i j : Fin k => (γ ^ j.1) i i₀) * Q = 1)
    (hy : Commute γ y) : y = ∑ j : Fin k, (Q * y) j i₀ • γ ^ j.1 := by
  rw [← sub_eq_zero]
  generalize e : y - ∑ j : Fin k, (Q * y) j i₀ • γ ^ j.1 = z
  have h1 : Commute γ z := e ▸ hy.sub_right (Commute.sum_right _ _ _ fun j _ => ((Commute.refl γ).pow_right _).smul_right _)
  have h2 : ∀ i, z i i₀ = 0 := fun i => by
    have : ((Matrix.of fun i j : Fin k => (γ ^ j.1) i i₀) * (Q * y)) i i₀ = y i i₀ := by rw [← mul_assoc, hQ, one_mul]
    rw [← e, Matrix.sub_apply, ← this, Matrix.sum_apply, sub_eq_zero, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_comm]; rfl
  have h3 : z * (Matrix.of fun i j : Fin k => (γ ^ j.1) i i₀) = 0 := by
    ext i j
    show (z * γ ^ j.1) i i₀ = 0
    rw [← (h1.pow_left j.1).eq]; simp [Matrix.mul_apply, h2]
  rw [← mul_one z, ← hQ, ← mul_assoc, h3, zero_mul]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
