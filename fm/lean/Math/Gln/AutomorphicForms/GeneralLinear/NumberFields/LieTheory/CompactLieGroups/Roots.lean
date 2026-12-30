import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Function Module
open GaussianFoundations.Lie (IsLie Exp Ad inner_lie)
open scoped RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Unique
namespace RootsP
variable {G : Cpt} [IsLie G] {r : ℕ}

def IsAbelianSubspace (A : Submodule ℝ (CompactLieAlgebra G)) : Prop := ∀ X ∈ A, ∀ Y ∈ A, ⁅X, Y⁆ = 0

theorem torus (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G) (i : Injective j) (a : ∀ Z Z', ⁅j Z, j Z'⁆ = 0) (m : ∀ A : Submodule ℝ (CompactLieAlgebra G), IsAbelianSubspace A → finrank ℝ A ≤ r) : Torus j := by
  refine ⟨i, fun W => ⟨fun h => ?_, by rintro ⟨Z', rfl⟩ Z; exact a Z Z'⟩⟩
  have h' (Z) : ⁅W, j Z⁆ = 0 := by rw [← lie_skew, h, neg_zero]
  have b : IsAbelianSubspace (j.range ⊔ ℝ ∙ W) := by
    intro X x Y y
    obtain ⟨_, ⟨Z, rfl⟩, _, p, rfl⟩ := Submodule.mem_sup.1 x
    obtain ⟨_, ⟨Z', rfl⟩, _, q, rfl⟩ := Submodule.mem_sup.1 y
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 p
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 q
    simp [a, h, h']
  have e : j.range = j.range ⊔ ℝ ∙ W := Submodule.eq_of_le_of_finrank_le le_sup_left (by
    rw [LinearMap.finrank_range_of_inj i]; simpa using m _ b)
  show W ∈ j.range
  rw [e]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self W)

variable (G) in
theorem exists_max : ∃ (r : ℕ) (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G), Injective j ∧ (∀ Z Z', ⁅j Z, j Z'⁆ = 0) ∧ ∀ A : Submodule ℝ (CompactLieAlgebra G), IsAbelianSubspace A → finrank ℝ A ≤ r := by
  classical
  let P : ℕ → Prop := fun n => ∃ A : Submodule ℝ (CompactLieAlgebra G), IsAbelianSubspace A ∧ finrank ℝ A = n
  obtain ⟨A, a, e⟩ : P (Nat.findGreatest P (finrank ℝ (CompactLieAlgebra G))) :=
    Nat.findGreatest_spec (m := 0) (Nat.zero_le _) ⟨⊥, fun X x Y _ => by rw [(Submodule.mem_bot ℝ).1 x, zero_lie], finrank_bot _ _⟩
  refine ⟨finrank ℝ A, A.subtype ∘ₗ (finBasis ℝ A).equivFun.symm.toLinearMap, Subtype.val_injective.comp (finBasis ℝ A).equivFun.symm.injective,
    fun Z Z' => a _ (Subtype.prop _) _ (Subtype.prop _), fun B b => ?_⟩
  rw [e]; exact Nat.le_findGreatest B.finrank_le ⟨B, b, rfl⟩

abbrev V (G : Cpt) [IsLie G] := WithLp 2 (CompactLieAlgebra G × CompactLieAlgebra G)

def D (Z : CompactLieAlgebra G) : V G →ₗ[ℝ] V G where
  toFun u := WithLp.toLp 2 (-⁅Z, u.snd⁆, ⁅Z, u.fst⁆)
  map_add' u v := by
    apply WithLp.ofLp_injective 2; ext <;> simp [add_comm]
  map_smul' t u := by
    apply WithLp.ofLp_injective 2; ext <;> simp [-lie_skew]
theorem D_fst (Z : CompactLieAlgebra G) (u : V G) : (D Z u).fst = -⁅Z, u.snd⁆ := rfl
theorem D_snd (Z : CompactLieAlgebra G) (u : V G) : (D Z u).snd = ⁅Z, u.fst⁆ := rfl
theorem V_ext {u v : V G} (a : u.fst = v.fst) (b : u.snd = v.snd) : u = v := WithLp.ofLp_injective 2 (Prod.ext a b)

theorem D_symm (Z : CompactLieAlgebra G) : (D Z).IsSymmetric := fun u v => by
  have k (X Y : CompactLieAlgebra G) : ⟪⁅Z, X⁆, Y⟫ = -⟪X, ⁅Z, Y⁆⟫ := by rw [← inner_lie, ← lie_skew, inner_neg_left]
  simp only [WithLp.prod_inner_apply]
  show ⟪-⁅Z, u.snd⁆, v.fst⟫ + ⟪⁅Z, u.fst⁆, v.snd⟫ = ⟪u.fst, -⁅Z, v.snd⁆⟫ + ⟪u.snd, ⁅Z, v.fst⁆⟫
  rw [inner_neg_left, inner_neg_right, k, k]; ring

theorem D_comm {Z Z' : CompactLieAlgebra G} (h : ⁅Z, Z'⁆ = 0) : Commute (D Z) (D Z') := by
  have k (X : CompactLieAlgebra G) : ⁅Z, ⁅Z', X⁆⁆ = ⁅Z', ⁅Z, X⁆⁆ := by rw [leibniz_lie, h, zero_lie, zero_add]
  refine LinearMap.ext fun u => V_ext ?_ ?_ <;> simp only [End.mul_apply, D_fst, D_snd, lie_neg, k]

theorem D_eq {Z : CompactLieAlgebra G} {u : V G} {c : ℝ} : D Z u = c • u ↔ ⁅Z, u.fst⁆ = c • u.snd ∧ ⁅Z, u.snd⁆ = -c • u.fst :=
  ⟨fun h => ⟨congrArg WithLp.snd h, by rw [neg_smul]; exact neg_eq_iff_eq_neg.1 (congrArg WithLp.fst h)⟩,
    fun h => V_ext (by rw [D_fst, h.2, neg_smul, neg_neg]; rfl) h.1⟩

theorem finite (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G) : (Roots j).Finite := by
  refine Set.Finite.of_finite_image (f := fun (c : RealWeightSpace r) (k : Fin r) => c (Pi.single k 1)) ?_ fun c _ c' _ e => ?_
  · refine (Set.Finite.pi' fun k : Fin r => End.finite_hasEigenvalue (D (j (Pi.single k 1)))).subset ?_
    rintro _ ⟨c, ⟨-, X, Y, n, h⟩, rfl⟩ k
    exact End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 (X, Y)) ⟨End.mem_eigenspace_iff.2 (D_eq.2 (h _)), fun e => n (congrArg WithLp.fst e)⟩
  · exact (Pi.basisFun ℝ (Fin r)).ext fun k => by simpa using congrFun e k

theorem reg_iff {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} (t : Torus j) (H : RealCoordinateSpace₂ r) : Reg j H ↔ ∀ W, ⁅j H, W⁆ = 0 → W ∈ Set.range j := by
  constructor
  · intro g W w
    refine (t.2 W).1 fun Z => ?_
    have top := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (T := fun Z => D (j Z)) (fun Z => D_symm _) fun Z Z' _ => D_comm (t.lie Z Z')
    have k : ⊤ ≤ (D (j H)).range.comap (D (j Z)) := by
      rw [← top]
      refine iSup_le fun χ u hu => ?_
      have e (Z) : D (j Z) u = χ Z • u := End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hu Z)
      by_cases n : χ Z • u = 0
      · rw [Submodule.mem_comap, e, n]; exact zero_mem _
      obtain ⟨n, u0⟩ := smul_ne_zero_iff.1 n
      let c : RealWeightSpace r := ⟨⟨χ, fun a b => smul_left_injective ℝ u0 (by
        simp only [add_smul, ← e]
        refine V_ext ?_ ?_ <;> simp [D_fst, D_snd, add_comm])⟩, fun s a => smul_left_injective ℝ u0 (by
        simp only [RingHom.id_apply, smul_assoc, ← e]
        refine V_ext ?_ ?_ <;> simp [D_fst, D_snd, -lie_skew])⟩
      have h : χ H ≠ 0 := g.2 c ⟨fun z => n (congrArg (fun f : RealWeightSpace r => f Z) z), u.fst, u.snd, fun z => u0 (V_ext z (by
        have := (D_eq.1 (e Z)).1
        rw [z, lie_zero] at this
        exact (smul_eq_zero.1 this.symm).resolve_left n)), fun Z => D_eq.1 (e Z)⟩
      exact ⟨(χ Z / χ H) • u, by rw [map_smul, e, e, smul_smul, div_mul_cancel₀ _ h]⟩
    let v : V G := WithLp.toLp 2 (W, 0)
    have z : D (j H) v = 0 := V_ext (by simp [D_fst, v]) w
    obtain ⟨y, hy⟩ := k (Submodule.mem_top (x := D (j Z) v))
    have : D (j Z) v = 0 := inner_self_eq_zero (𝕜 := ℝ).1 (by rw [D_symm, ← hy, ← D_symm, z, inner_zero_left])
    exact congrArg WithLp.snd this
  · rintro h
    refine ⟨t, ?_⟩
    rintro c ⟨n, X, Y, x, k⟩ z
    have y := (t.2 Y).2 (h Y (by rw [(k H).2, z]; simp))
    refine n (LinearMap.ext fun Z => ?_)
    have := (k Z).2
    rw [y] at this
    simpa using (smul_eq_zero.1 this.symm).resolve_right x

theorem exists_off {s : Set (RealWeightSpace r)} (f : s.Finite) (n : ∀ c ∈ s, c ≠ 0) : ∃ H, ∀ c ∈ s, c H ≠ 0 := by
  have := f.to_subtype
  obtain ⟨H, h⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (fun c : s => c.1) fun c => by
    by_contra! e
    exact n c.1 c.2 (LinearMap.ext e)
  exact ⟨H, fun c m => h ⟨c, m⟩⟩
end RootsP

open RootsP in
theorem s_roots : St_roots := fun G _ => by
  refine ⟨?_, fun r => torus, fun r j t => ⟨finite j, reg_iff t⟩⟩
  obtain ⟨r, j, i, a, m⟩ := exists_max G
  obtain ⟨H, h⟩ := exists_off (finite j) fun c m => m.1
  exact ⟨r, j, H, torus j i a m, h⟩

end GeneralLinearForms.Unique
