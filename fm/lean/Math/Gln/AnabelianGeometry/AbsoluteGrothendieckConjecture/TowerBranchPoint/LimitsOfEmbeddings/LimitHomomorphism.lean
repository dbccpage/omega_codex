import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.LinearIndependence

namespace AbsoluteGrothendieck.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {A : Arith X}


theorem exists_limit_ringHom {K CC CC' : Type} [Field K] [Field CC] [NormedField CC'] (φ : CC →+* CC') (𝒰 : Ultrafilter ℕ)
    (io : ℕ → (K →+* CC')) (h : ∀ a, ∃ c, Tendsto (fun N => io N a) 𝒰 (𝓝 (φ c))) :
    ∃ io0 : K →+* CC, ∀ a, Tendsto (fun N => io N a) 𝒰 (𝓝 (φ (io0 a))) := by
  choose c hc using h
  have hu : ∀ a (d : CC), Tendsto (fun N => io N a) 𝒰 (𝓝 (φ d)) → c a = d := fun a d hd =>
    φ.injective (tendsto_nhds_unique (hc a) hd)
  refine ⟨{ toFun := c, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hc⟩
  · exact hu 1 1 (by simp only [map_one]; exact tendsto_const_nhds)
  · intro a b
    exact hu (a * b) _ (by simp only [map_mul]; exact (hc a).mul (hc b))
  · exact hu 0 0 (by simp only [map_zero]; exact tendsto_const_nhds)
  · intro a b
    exact hu (a + b) _ (by simp only [map_add]; exact (hc a).add (hc b))

theorem ratFunc_map_mem_subfield {K L : Type} [Field K] [Field L] (ρ : RatFunc K →+* L) (C : Subfield L)
    (hX : ρ RatFunc.X ∈ C) (hc : ∀ c : K, ρ (algebraMap K (RatFunc K) c) ∈ C) : ∀ r, ρ r ∈ C := by
  let S : Subfield (RatFunc K) := C.comap ρ
  have hpoly : ∀ P : Polynomial K, algebraMap (Polynomial K) (RatFunc K) P ∈ S := fun P => by
    induction P using Polynomial.induction_on with
    | C a =>
      change ρ _ ∈ C
      have e : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C a) = algebraMap K (RatFunc K) a := by
        rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), Polynomial.algebraMap_eq]
      rw [e]
      exact hc a
    | add P Q hP hQ => rw [map_add]; exact S.add_mem hP hQ
    | monomial n a h0 =>
      rw [pow_succ, ← mul_assoc, map_mul]
      refine S.mul_mem h0 ?_
      change ρ _ ∈ C
      rw [RatFunc.algebraMap_X]
      exact hX
  intro r
  rw [← RatFunc.num_div_denom r]
  exact S.div_mem (hpoly _) (hpoly _)

theorem embedding_coordinate_not_mem_constants (h : In p) (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io0 : T.KK →+* G.CC) (hov : IsEmbeddingOverAlgClosure₃ T G io0)
    (f : Fin n → T.KK) (hf0 : f ≠ 0) (hz : ∑ j, G.θ j * io0 (f j) = 0) : io0 T.x ∉ G.C' := by
  intro hx
  have := G.C'_alg
  have hrat : ∀ r : RatFunc (Qb p), (io0.comp (algebraMap (RatFunc (Qb p)) T.KK)) r ∈ G.C' :=
    ratFunc_map_mem_subfield _ G.C' hx fun c => by
      change io0 (algebraMap (RatFunc (Qb p)) T.KK (algebraMap (Qb p) (RatFunc (Qb p)) c)) ∈ G.C'
      rw [← IsScalarTower.algebraMap_apply, hov c]
      exact (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
  have hall : ∀ a, io0 a ∈ G.C' := fun a => by
    have hT : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := by rw [Subgroup.coe_top]; exact isOpen_univ
    obtain ⟨W, hW, haW⟩ := (h.h.gal X A T ⊤ hT).2.2.2.2.1 a
    have := (h.h.gal X A T W hW).1
    obtain ⟨P, hPm, hP⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) (⟨a, haW⟩ : T.M W)
    have e1 := congrArg (algebraMap (T.M W) T.KK) hP
    rw [Polynomial.hom_eval₂, map_zero, ← IsScalarTower.algebraMap_eq] at e1
    have e2 := congrArg io0 e1
    rw [Polynomial.hom_eval₂, map_zero] at e2
    refine mem_subfield_of_algebraic_of_isAlgClosed G.C' ⟨P.map (io0.comp (algebraMap (RatFunc (Qb p)) T.KK)), (hPm.map _).ne_zero,
      fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hrat _
    · rw [Polynomial.eval_map]
      exact e2
  have h3 := eq_zero_of_sum_theta_mul_eq_zero G (fun j => io0 (f j)) (fun j => hall _) hz
  exact hf0 (funext fun j => (map_eq_zero io0).mp (h3 j))

end
end AbsoluteGrothendieck.W82.Ff
