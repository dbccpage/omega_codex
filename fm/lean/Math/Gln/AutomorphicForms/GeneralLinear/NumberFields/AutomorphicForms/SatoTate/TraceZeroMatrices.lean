import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas

open Matrix ComplexConjugate Module
open SteinbergRankThree.Full.Input (Mean mean_mul)
open scoped ComplexOrder

noncomputable section
namespace GeneralLinearForms.Link.ST
namespace Proj

abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {p q : ℕ}

def cj (d : ℕ) : unitaryGroup (Fin d) ℂ →* Module.End ℂ (M d) where
  toFun U := LinearMap.mulRight ℂ (star U.1) ∘ₗ LinearMap.mulLeft ℂ U.1
  map_one' := by ext1 X; simp
  map_mul' U V := by ext1 X; simp [mul_assoc]

theorem unitaryConj_apply₂ (U : unitaryGroup (Fin p) ℂ) (X : M p) : cj p U X = U.1 * X * star U.1 := rfl

def A (d : ℕ) : unitaryGroup (Fin d) ℂ →* Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (LinearMap.toMatrixAlgEquiv (stdBasis ℂ (Fin d) (Fin d))).toMulEquiv.toMonoidHom.comp (cj d)

theorem A_eq (U : unitaryGroup (Fin p) ℂ) : A p U = LinearMap.toMatrix (stdBasis ℂ _ _) (stdBasis ℂ _ _) (cj p U) := rfl

theorem A_apply (U : unitaryGroup (Fin p) ℂ) (x y) : A p U x y = U.1 x.1 y.1 * conj (U.1 x.2 y.2) := by
  obtain ⟨c, d⟩ := y
  rw [A_eq, LinearMap.toMatrix_apply, stdBasis_eq_single, unitaryConj_apply₂]
  simp [stdBasis, mul_apply, single, ite_and]

theorem A_inv (U : unitaryGroup (Fin p) ℂ) : A p U⁻¹ = (A p U)ᴴ := by
  ext x y; simp [A_apply]

theorem A_trace (U : unitaryGroup (Fin p) ℂ) : (A p U).trace = traceNormSq U := by
  simp [Matrix.trace, A_apply, traceNormSq, Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem exists_space {G : Type} [Group G] (ρ : G →* unitaryGroup (Fin p) ℂ) (σ : G →* unitaryGroup (Fin q) ℂ) :
    ∃ V : Submodule ℂ (M q →ₗ[ℂ] M p), (∀ L, (∀ g X, L (cj q (σ g) X) = cj p (ρ g) (L X)) → L ∈ V) ∧
      Mean (fun g => traceNormSq (ρ g) * traceNormSq (σ g)) (finrank ℂ V) := by
  obtain ⟨V, mem, m⟩ := mean_mul (ρ := (A p).comp ρ) (σ := (A q).comp σ) (fun g => by simp only [MonoidHom.comp_apply, ← A_inv, ρ.map_inv])
    (fun g => by simp only [MonoidHom.comp_apply, ← A_inv, σ.map_inv])
  let e := LinearMap.toMatrix (stdBasis ℂ (Fin q) (Fin q)) (stdBasis ℂ (Fin p) (Fin p))
  refine ⟨V.map e.symm.1, fun L h => ⟨e L, (mem _).2 fun g => ?_, e.symm_apply_apply L⟩, ?_⟩
  · simp only [MonoidHom.comp_apply, A_eq, e, ← LinearMap.toMatrix_comp]
    congr 1
    ext1 X
    simp only [LinearMap.comp_apply, ← h]
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Module.End.one_apply]
  · rw [e.symm.finrank_map_eq]
    convert m using 2
    simp only [MonoidHom.comp_apply, A_trace, traceNormSq, map_mul, Complex.conj_conj]
    ring

def T (q p : ℕ) : M q →ₗ[ℂ] M p := (traceLinearMap (Fin q) ℂ ℂ).smulRight 1

theorem T_apply (X : M q) : T q p X = X.trace • 1 := rfl

theorem map_unitaryConjugation (U : unitaryGroup (Fin p) ℂ) (V : unitaryGroup (Fin q) ℂ) (X) : T q p (cj q V X) = cj p U (T q p X) := by
  rw [T_apply, T_apply, unitaryConj_apply₂, unitaryConj_apply₂, trace_mul_cycle, show star V.1 * V.1 = 1 from V.2.1, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, show U.1 * star U.1 = 1 from U.2.2]

theorem pos {X : M p} (h : ¬Scalar X) : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; exact h ⟨0, Subsingleton.elim ..⟩)

theorem T_ne (hp : 0 < p) (hq : 0 < q) : T q p ≠ 0 := fun z => by
  have := congr($z 1 ⟨0, hp⟩ ⟨0, hp⟩)
  simp [T_apply, hq.ne'] at this

theorem off {V : Submodule ℂ (M q →ₗ[ℂ] M p)} (hp : 0 < p) (hq : 0 < q) (le : finrank ℂ V ≤ 1) (t : T q p ∈ V) {L} (l : L ∈ V) :
    ∃ b : ℂ, ∀ X, L X = (b * X.trace) • 1 := by
  have : ℂ ∙ T q p = V := Submodule.eq_of_le_of_finrank_le (by simpa) (by rwa [finrank_span_singleton (T_ne hp hq)])
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (this.ge l)
  exact ⟨b, fun X => by simp [T_apply, smul_smul]⟩

theorem diag {V : Submodule ℂ (M p →ₗ[ℂ] M p)} {Z : M p} (h : ¬Scalar Z) (le : finrank ℂ V ≤ 2) (t : T p p ∈ V) (o : LinearMap.id ∈ V) {L} (l : L ∈ V) :
    ∃ a b : ℂ, ∀ X, L X = a • X + (b * X.trace) • 1 := by
  have li : LinearIndependent ℂ ![T p p, LinearMap.id] := (LinearIndependent.pair_iff' (T_ne (pos h) (pos h))).2 fun a e =>
    h ⟨a * Z.trace, by simpa [T_apply, smul_smul] using congr($e Z).symm⟩
  have : Submodule.span ℂ (Set.range ![T p p, LinearMap.id]) = V := Submodule.eq_of_le_of_finrank_le
    (by rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exacts [t, o]) (by rw [finrank_span_eq_card li]; simpa)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (this.ge l)
  exact ⟨c 1, c 0, fun X => by simp [T_apply, smul_smul, add_comm]⟩

variable {J : Type} [Fintype J] {n : J → ℕ}

def flat (n : J → ℕ) : MM n ≃ₗ[ℂ] EuclideanSpace ℂ (Σ i, Fin (n i) × Fin (n i)) where
  toFun X := .toLp 2 fun x => X x.1 x.2.1 x.2.2
  invFun v i a b := v ⟨i, a, b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inner_flat (X Y : MM n) : inner ℂ (flat n X) (flat n Y) = ∑ i, (Y i * star (X i)).trace := by
  simp [flat, PiLp.inner_apply, Fintype.sum_sigma, Fintype.sum_prod_type, Matrix.trace, mul_apply]
  rfl

theorem inner_adj (g : UnitaryGroupProduct₂ n) (X Y : MM n) : inner ℂ (flat n X) (flat n (adj g Y)) = inner ℂ (flat n (adj g⁻¹ X)) (flat n Y) := by
  simp only [inner_flat, adj, Pi.inv_apply, UnitaryGroup.inv_val, star_mul, star_star, mul_assoc]
  exact Finset.sum_congr rfl fun i _ => by rw [trace_mul_comm]; simp only [mul_assoc]

theorem exists_proj (G : Subgroup (UnitaryGroupProduct₂ n)) (W : Submodule ℂ (MM n)) (h : ∀ X ∈ W, ∀ g ∈ G, adj g X ∈ W) :
    ∃ P : MM n →ₗ[ℂ] MM n, (∀ X, P X ∈ W) ∧ (∀ X ∈ W, P X = X) ∧ ∀ g ∈ G, ∀ X, P (adj g X) = adj g (P X) := by
  let W' := W.map (flat n).1
  let P : MM n →ₗ[ℂ] MM n := (flat n).symm.1 ∘ₗ W'.starProjection.toLinearMap ∘ₗ (flat n).1
  have Pe X : flat n (P X) = W'.starProjection (flat n X) := (flat n).apply_symm_apply _
  have mem X : P X ∈ W := by
    obtain ⟨Y, y, e⟩ := W'.starProjection_apply_mem (flat n X)
    rwa [← (flat n).injective (e.trans (Pe X).symm)]
  refine ⟨P, mem, fun X x => (flat n).injective ?_, fun g hg X => (flat n).injective ?_⟩
  · rw [Pe]; exact Submodule.starProjection_eq_self_iff.2 ⟨X, x, rfl⟩
  · rw [Pe]
    refine Submodule.eq_starProjection_of_mem_orthogonal ⟨_, h _ (mem X) g hg, rfl⟩ ?_
    rintro _ ⟨Y, y, rfl⟩
    have : adj g X - adj g (P X) = adj g (X - P X) := by ext1 i; simp [adj, mul_sub, sub_mul]
    rw [← map_sub, this]
    refine (inner_adj ..).trans ?_
    rw [map_sub, Pe]
    exact W'.sub_starProjection_mem_orthogonal _ _ ⟨_, h _ y _ (inv_mem hg), rfl⟩
end Proj

open Proj in
theorem st_proj {J : Type} [Fintype J] (n : J → ℕ) : St_proj n := fun G W few inv non Y tr => by
  classical
  obtain ⟨P, mem, fix, comm⟩ := exists_proj G W inv
  choose X x non using non
  let ρ i : G →* unitaryGroup (Fin (n i)) ℂ := (Pi.evalMonoidHom _ i).comp G.subtype
  let L i j : M (n j) →ₗ[ℂ] M (n i) := LinearMap.proj i ∘ₗ P ∘ₗ LinearMap.single ℂ (fun i => M (n i)) j
  have sum Z i : P Z i = ∑ j, L i j (Z j) := by
    conv_lhs => rw [← Finset.univ_sum_single Z, map_sum, Finset.sum_apply]
    rfl
  choose V v m using fun i j => exists_space (ρ i) (ρ j)
  have le i j := few i j _ (m i j)
  have l i j : L i j ∈ V i j := v i j _ fun g Z => by
    have : (Pi.single j (cj _ (ρ j g) Z) : MM n) = adj g.1 (Pi.single j Z) := by
      ext1 k
      by_cases e : k = j
      · subst e; simp only [adj, Pi.single_eq_same]; rfl
      · simp [adj, e]
    show P (Pi.single j _) i = _
    rw [this, comm _ g.2]; rfl
  have t i j : T (n j) (n i) ∈ V i j := v i j _ fun g Z => map_unitaryConjugation ..
  suffices P Y = Y from this ▸ mem Y
  ext1 i
  obtain ⟨a, b, d⟩ := diag (non i) (by simpa using le i i) (t i i) (v i i _ fun _ _ => rfl) (l i i)
  have o j : ∃ b : ℂ, j ≠ i → ∀ Z, L i j Z = (b * Z.trace) • 1 := by
    by_cases e : j = i
    · exact ⟨0, fun h => absurd e h⟩
    · exact (off (pos (non i)) (pos (non j)) (by simpa [Ne.symm e] using le i j) (t i j) (l i j)).imp fun _ h _ => h
  choose c o using o
  have form Z : P Z i = a • Z i + (b * (Z i).trace + ∑ j ∈ Finset.univ.erase i, c j * (Z j).trace) • 1 := by
    rw [sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), d, add_smul, Finset.sum_smul, add_assoc,
      Finset.sum_congr rfl fun j hj => o j (Finset.ne_of_mem_erase hj) _]
  obtain rfl : a = 1 := by
    by_contra ne
    have k := form (X i)
    rw [fix _ (x i)] at k
    refine non i ⟨(1 - a)⁻¹ * (b * (X i i).trace + ∑ j ∈ Finset.univ.erase i, c j * (X i j).trace), ?_⟩
    rw [mul_smul, eq_inv_smul_iff₀ (sub_ne_zero.2 (Ne.symm ne)), sub_smul, one_smul]
    exact sub_eq_of_eq_add' k
  simp [form, tr]

end GeneralLinearForms.Link.ST
