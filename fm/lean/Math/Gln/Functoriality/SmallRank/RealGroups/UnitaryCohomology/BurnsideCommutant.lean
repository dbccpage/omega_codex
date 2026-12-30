import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.ForMathlib.Compatibility.ShortNames
section
open Module
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Sw
section alg
theorem span_fin {E : Type} [Ring E] [Algebra ℂ E] (A : Subalgebra ℂ E) [FiniteDimensional ℂ A] :
    ∃ S : Finset E, Submodule.span ℂ (S : Set E) = Subalgebra.toSubmodule A ∧ S.card ≤ finrank ℂ A := by
  classical
  let b := Module.finBasis ℂ A
  refine ⟨Finset.univ.image fun i => (b i : E), ?_, Finset.card_image_le.trans (by simp)⟩
  have : ((Finset.univ.image fun i => (b i : E) : Finset E) : Set E) = (Subalgebra.toSubmodule A).subtype '' Set.range b := by
    ext x; simp [Set.mem_image]
    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
  rw [this, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem sup_comm {E : Type} [Ring E] [Algebra ℂ E] (A B : Subalgebra ℂ E) [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    ∃ R : Subalgebra ℂ E, A ≤ R ∧ B ≤ R ∧
      (∀ r ∈ R, ∀ z : E, (∀ a ∈ A, a * z = z * a) → (∀ b ∈ B, b * z = z * b) → r * z = z * r) ∧
      FiniteDimensional ℂ R ∧ finrank ℂ R ≤ finrank ℂ A * finrank ℂ B := by
  classical
  set M := Subalgebra.toSubmodule A * Subalgebra.toSubmodule B with hM
  have mem : ∀ a ∈ A, ∀ b ∈ B, a * b ∈ M := fun a ha b hb => Submodule.mul_mem_mul ha hb
  have hmul : ∀ x y, x ∈ M → y ∈ M → x * y ∈ M := fun x y hx hy => by
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun u v hu hv => by rw [add_mul]; exact M.add_mem hu hv)
    refine Submodule.mul_induction_on hy (fun a' ha' b' hb' => ?_) (fun u v hu hv => by rw [mul_add]; exact M.add_mem hu hv)
    have : a * b * (a' * b') = (a * a') * (b * b') := by
      rw [mul_assoc, ← mul_assoc b, ← h a' ha' b hb, mul_assoc, mul_assoc]
    rw [this]; exact mem _ (A.mul_mem ha ha') _ (B.mul_mem hb hb')
  have h1 : (1 : E) ∈ M := by simpa using mem 1 A.one_mem 1 B.one_mem
  obtain ⟨SA, eA, cA⟩ := span_fin A
  obtain ⟨SB, eB, cB⟩ := span_fin B
  have hsp : M = Submodule.span ℂ ((SA * SB : Finset E) : Set E) := by
    rw [hM, ← eA, ← eB, Submodule.span_mul_span, Finset.coe_mul]
  have fdM : FiniteDimensional ℂ M := by
    rw [hsp]; exact FiniteDimensional.span_finset ℂ _
  refine ⟨Submodule.toSubalgebra M h1 hmul, fun a ha => ?_, fun b hb => ?_, fun r hr z h1 h2 => ?_, fdM, ?_⟩
  · simpa using mem a ha 1 B.one_mem
  · simpa using mem 1 A.one_mem b hb
  · refine Submodule.mul_induction_on (show r ∈ M from hr) (fun a ha b hb => ?_) (fun u v hu hv => ?_)
    · rw [mul_assoc, h2 b hb, ← mul_assoc, h1 a ha, mul_assoc]
    · rw [add_mul, mul_add, hu, hv]
  · have : finrank ℂ (Submodule.toSubalgebra M h1 hmul) = finrank ℂ M := rfl
    rw [this]
    have e : finrank ℂ M ≤ (SA * SB).card := by
      rw [hsp]; exact finrank_span_finset_le_card _
    exact e.trans (Finset.card_mul_le.trans (Nat.mul_le_mul cA cB))

theorem sup_fin {I E : Type} [Fintype I] [Ring E] [Algebra ℂ E] (D : I → Subalgebra ℂ E) [∀ i, FiniteDimensional ℂ (D i)]
    (h : ∀ i j, i ≠ j → ∀ a ∈ D i, ∀ b ∈ D j, a * b = b * a) :
    ∃ R : Subalgebra ℂ E, (∀ i, D i ≤ R) ∧ FiniteDimensional ℂ R ∧ finrank ℂ R ≤ ∏ i, finrank ℂ (D i) := by
  classical
  suffices H : ∀ s : Finset I, ∃ R : Subalgebra ℂ E, (∀ i ∈ s, D i ≤ R) ∧ (∀ j ∉ s, ∀ r ∈ R, ∀ b ∈ D j, r * b = b * r) ∧
      FiniteDimensional ℂ R ∧ finrank ℂ R ≤ ∏ i ∈ s, finrank ℂ (D i) by
    obtain ⟨R, a, -, c, d⟩ := H Finset.univ
    exact ⟨R, fun i => a i (Finset.mem_univ _), c, d⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥, by simp, fun j _ r hr b hb => ?_, inferInstance, by
      rw [Finset.prod_empty]
      show finrank ℂ (Subalgebra.toSubmodule (⊥ : Subalgebra ℂ E)) ≤ 1
      rw [Algebra.toSubmodule_bot, Submodule.one_eq_span]
      classical
      have := finrank_span_finset_le_card (R := ℂ) ({1} : Finset E)
      simp only [Finset.coe_singleton, Finset.card_singleton] at this
      exact this⟩
    obtain ⟨z, rfl⟩ := Algebra.mem_bot.1 hr
    exact Algebra.commutes z b
  | insert i s hi ih =>
    obtain ⟨R, a, b, c, d⟩ := ih
    obtain ⟨R', r1, r2, r3, r4, r5⟩ := sup_comm R (D i) fun x hx y hy => b i hi x hx y hy
    refine ⟨R', fun j hj => ?_, fun j hj r hr y hy => ?_, r4, ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact r2
      · exact (a j hj).trans r1
    · have hji : i ≠ j := fun e => hj (e ▸ Finset.mem_insert_self _ _)
      exact r3 r hr y (fun x hx => b j (fun e => hj (Finset.mem_insert_of_mem e)) x hx y hy)
        fun x hx => h i j hji x hx y hy
    · rw [Finset.prod_insert hi, mul_comm]
      exact r5.trans (Nat.mul_le_mul_right _ d)

variable {C : Type} [AddCommGroup C] [Module ℂ C]
theorem burnside_finrank_sq_le (core : InnerProductSpace.Core ℂ C) (R : Subalgebra ℂ (End ℂ C)) [FiniteDimensional ℂ R]
    (h : ∀ c c' : C, c ≠ 0 → c' ≠ 0 → ∃ r ∈ R, core.inner c' (r c) ≠ 0) :
    FiniteDimensional ℂ C ∧ finrank ℂ C ^ 2 ≤ finrank ℂ R := by
  let _ : NormedAddCommGroup C := @InnerProductSpace.Core.toNormedAddCommGroup ℂ C _ _ _ core
  let _ : InnerProductSpace ℂ C := InnerProductSpace.ofCore core.toCore
  have orb : ∀ c : C, c ≠ 0 → ∀ x, ∃ r ∈ R, r c = x := fun c c0 x => by
    let f : R →ₗ[ℂ] C := { toFun := fun r => r.1 c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have : LinearMap.range f = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff]
      by_contra hn
      obtain ⟨c', hc', c0'⟩ := (Submodule.ne_bot_iff _).1 hn
      obtain ⟨r, hr, ne⟩ := h c c' c0 c0'
      exact ne (Submodule.inner_left_of_mem_orthogonal (K := LinearMap.range f) ⟨⟨r, hr⟩, rfl⟩ hc')
    obtain ⟨⟨r, hr⟩, e⟩ := (LinearMap.range_eq_top.1 this) x
    exact ⟨r, hr, e⟩
  rcases subsingleton_or_nontrivial C with hs | hn
  · exact ⟨inferInstance, by simp [finrank_zero_of_subsingleton]⟩
  obtain ⟨c, c0⟩ := exists_ne (0 : C)
  have fd : FiniteDimensional ℂ C := by
    let f : R →ₗ[ℂ] C := { toFun := fun r => r.1 c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_surjective f fun x => by
      obtain ⟨r, hr, e⟩ := orb c c0 x
      exact ⟨⟨r, hr⟩, e⟩
  refine ⟨fd, ?_⟩
  haveI : IsSimpleModule R C := by
    refine (isSimpleModule_iff _ _).2 { toNontrivial := (Submodule.nontrivial_iff R).2 hn, eq_bot_or_eq_top := fun N => ?_ }
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 hN
      refine Or.inr (eq_top_iff.2 fun y _ => ?_)
      obtain ⟨r, hr, e⟩ := orb x x0 y
      rw [← e]; exact N.smul_mem (⟨r, hr⟩ : R) hx
  have top : ∀ L : End ℂ C, L ∈ R := fun L => by
    have hb := IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (k := ℂ) (A := R) (V := C)
    let f : End (End R C) C :=
      { toFun := L, map_add' := L.map_add, map_smul' := fun T x => by
          obtain ⟨z, rfl⟩ := hb.2 T
          exact L.map_smul z x }
    let b := Module.finBasis ℂ C
    classical
    obtain ⟨r, hr⟩ := jacobson_density f (Finset.univ.image b)
    have : L = r.1 := b.ext fun i => hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [this]; exact r.2
  have : finrank ℂ R = finrank ℂ (End ℂ C) := by
    have : R = ⊤ := eq_top_iff.2 fun L _ => top L
    rw [this]; exact (Subalgebra.topEquiv (R := ℂ) (A := End ℂ C)).toLinearEquiv.finrank_eq
  rw [this]; show _ ≤ finrank ℂ (C →ₗ[ℂ] C); rw [Module.finrank_linearMap, sq]
end alg
end UnitaryBaseChange.Sw
end
end
section
open Module Matrix
open LocalHarmonicAnalysis
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.Sw
open UnitaryBaseChange.SmoothVectorEstimates
section proj
variable {L E L' E' : Type} [Fintype L] [DecidableEq L] [DecidableEq L'] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype L'] [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
def IsOrthogonalProjectionOnto (W : Submodule ℂ (L → E)) (P : (L → E) →ₗ[ℂ] (L → E)) : Prop := (∀ y, P y ∈ W) ∧ ∀ z ∈ W, ∀ y, ip z (P y) = ip z y
theorem ex_proj (W : Submodule ℂ (L → E)) (hW : IsClosed (W : Set (L → E))) : ∃ P, IsOrthogonalProjectionOnto W P := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : L => E)
  let W' : Submodule ℂ (PiLp 2 fun _ : L => E) := W.comap e.toLinearEquiv.toLinearMap
  have hc : IsClosed (W' : Set (PiLp 2 fun _ : L => E)) := hW.preimage e.continuous
  have := hc.completeSpace_coe
  refine ⟨e.toLinearEquiv.toLinearMap ∘ₗ W'.starProjection.toLinearMap ∘ₗ e.symm.toLinearEquiv.toLinearMap, fun y => ?_, fun z hz y => ?_⟩
  · exact Submodule.starProjection_apply_mem (U := W') _
  · have h0 := Submodule.starProjection_inner_eq_zero (K := W') (e.symm y) (e.symm z) hz
    have ipe : ∀ a b : PiLp 2 fun _ : L => E, ip (e a) (e b) = ⟪a, b⟫_ℂ := fun a b => by
      rw [ip_eq_sum_inner, PiLp.inner_apply]; rfl
    rw [inner_sub_left, sub_eq_zero] at h0
    have h1 : ip z y = ⟪e.symm z, e.symm y⟫_ℂ := by rw [← ipe]; simp
    have h2 : ip z (e (W'.starProjection (e.symm y))) = ⟪e.symm z, W'.starProjection (e.symm y)⟫_ℂ := by
      rw [← ipe]; simp
    have c := congrArg (starRingEnd ℂ) h0
    rw [inner_conj_symm, inner_conj_symm] at c
    exact h2.trans (c.symm.trans h1.symm)
theorem IsOrthogonalProjectionOnto.uniq {W : Submodule ℂ (L → E)} {P} (h : IsOrthogonalProjectionOnto W P) {u y} (hu : u ∈ W) (e : ∀ z ∈ W, ip z u = ip z y) : u = P y := by
  have m := W.sub_mem hu (h.1 y)
  have : ip (u - P y) (u - P y) = 0 := by
    rw [map_sub (ip (u - P y)), e _ m, h.2 _ m, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_ip_self_eq_zero this)
theorem IsOrthogonalProjectionOnto.self {W : Submodule ℂ (L → E)} {P} (h : IsOrthogonalProjectionOnto W P) {u} (hu : u ∈ W) : P u = u :=
  (h.uniq hu fun _ _ => rfl).symm
theorem IsOrthogonalProjectionOnto.comm {W : Submodule ℂ (L → E)} {W' : Submodule ℂ (L' → E')} {P P'} (h : IsOrthogonalProjectionOnto W P) (h' : IsOrthogonalProjectionOnto W' P')
    (a : (L → E) → (L' → E')) (b : (L' → E') → (L → E)) (ab : ∀ z y, ip z (a y) = ip (b z) y)
    (ha : ∀ y ∈ W, a y ∈ W') (hb : ∀ z ∈ W', b z ∈ W) (y) : a (P y) = P' (a y) :=
  h'.uniq (ha _ (h.1 y)) fun z hz => by rw [ab, ab, h.2 _ (hb z hz)]
theorem IsOrthogonalProjectionOnto.adj {W : Submodule ℂ (L → E)} {P} (h : IsOrthogonalProjectionOnto W P) (z y : L → E) : ip z (P y) = ip (P z) y := by
  calc ip z (P y) = starRingEnd ℂ (ip (P y) z) := ip_conj_symm₂ (P y) z
    _ = starRingEnd ℂ (ip (P y) (P z)) := by rw [h.2 _ (h.1 y) z]
    _ = ip (P z) (P y) := (ip_conj_symm₂ _ _).symm
    _ = ip (P z) y := h.2 _ (h.1 z) y
end proj
section idx
variable {I : Type} [Fintype I] [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
theorem update_eq_iff_forall_ne (e e' : ∀ i, J i) (i : I) : Function.update e i (e' i) = e' ↔ ∀ j, j ≠ i → e j = e' j := by
  constructor
  · intro h j hj; rw [← h, Function.update_of_ne hj]
  · intro h; funext j; rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Function.update_of_ne hj, h j hj]
theorem update_eq_iff_update_eq_symm (e e' : ∀ i, J i) (i : I) : Function.update e i (e' i) = e' ↔ Function.update e' i (e i) = e := by
  rw [update_eq_iff_forall_ne, update_eq_iff_forall_ne]; exact forall_congr' fun j => imp_congr_right fun _ => eq_comm
theorem sum_fiber {M : Type} [AddCommMonoid M] (e : ∀ i, J i) (i : I) (f : (∀ i, J i) → M) :
    ∑ e', (if Function.update e i (e' i) = e' then f e' else 0) = ∑ q, f (Function.update e i q) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun e' => e' i) (Function.update e i) (by simp) (by simp) (fun e' h => by simpa using h) (by simp) ?_
  intro e' h
  rw [(Finset.mem_filter.1 h).2]
def FactorMatrix₂ (i : I) (M : Matrix (J i) (J i) ℂ) : Matrix (∀ i, J i) (∀ i, J i) ℂ :=
  of fun e e' => if Function.update e i (e' i) = e' then M (e i) (e' i) else 0
theorem conjTranspose_Bm (i : I) (M : Matrix (J i) (J i) ℂ) : (FactorMatrix₂ i M)ᴴ = FactorMatrix₂ i Mᴴ := Matrix.ext fun e e' => by
  simp only [FactorMatrix₂, conjTranspose_apply, of_apply, update_eq_iff_update_eq_symm e' e i]
  split_ifs <;> simp
theorem tenC_Bm_apply {E : Type} [AddCommGroup E] [Module ℂ E] (i : I) (M : Matrix (J i) (J i) ℂ) (N : E →ₗ[ℂ] E) (c : (∀ i, J i) → E) (e) :
    matrixTensorOperator (FactorMatrix₂ i M) N c e = ∑ q, M (e i) q • N (c (Function.update e i q)) := by
  rw [matrixTensorOperator_apply]
  simp only [FactorMatrix₂, of_apply, ite_smul, zero_smul]
  rw [sum_fiber e i fun e' => M (e i) (e' i) • N (c e')]
  simp
end idx
end UnitaryBaseChange.Sw
end
end
section
open Module Matrix
open LocalHarmonicAnalysis
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.Sw
open UnitaryBaseChange.SmoothVectorEstimates
abbrev rL {H : Type} [Group H] [TopologicalSpace H] (π : UnitaryContinuousRep H) (g : H) : π.E →ₗ[ℂ] π.E := (π.ρ g).toLinearEquiv.toLinearMap
theorem r_adj {H : Type} [Group H] [TopologicalSpace H] (π : UnitaryContinuousRep H) (g : H) (u v : π.E) :
    ⟪u, π.ρ g v⟫_ℂ = ⟪π.ρ g⁻¹ u, v⟫_ℂ := by
  rw [← (π.ρ g⁻¹).inner_map_map u (π.ρ g v), ← π.mul, inv_mul_cancel, π.one]
variable {I : Type} [Fintype I] [DecidableEq I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable (G J) in
structure FactorSubgroupMatrixData where
  K : ∀ i, Subgroup (G i)
  τ : ∀ i, G i → Matrix (J i) (J i) ℂ
  hτ : ∀ i, ∀ k ∈ K i, (τ i k)ᴴ = τ i k⁻¹
def U (π : UnitaryContinuousRep (∀ i, G i)) (i : I) (g : G i) (M : Matrix (J i) (J i) ℂ) : Module.End ℂ ((∀ i, J i) → π.E) :=
  matrixTensorOperator (FactorMatrix₂ i M) (rL π (Pi.mulSingle i g))
variable {π : UnitaryContinuousRep (∀ i, G i)}
theorem U_ap (i : I) (g : G i) (M : Matrix (J i) (J i) ℂ) (c : (∀ i, J i) → π.E) (e) :
    U π i g M c e = ∑ q, M (e i) q • π.ρ (Pi.mulSingle i g) (c (Function.update e i q)) := tenC_Bm_apply _ _ _ _ _
theorem U_adj (i : I) (g : G i) (M : Matrix (J i) (J i) ℂ) (z y : (∀ i, J i) → π.E) :
    ip z (U π i g M y) = ip (U π i g⁻¹ Mᴴ z) y := by
  have := ip_tenC_adjoint (FactorMatrix₂ i M) (M := rL π (Pi.mulSingle i g)) (M' := rL π (Pi.mulSingle i g⁻¹))
    (fun u v => by rw [show rL π (Pi.mulSingle i g⁻¹) u = π.ρ (Pi.mulSingle i g)⁻¹ u by rw [Pi.mulSingle_inv]; rfl]; exact r_adj π _ u v) z y
  rw [conjTranspose_Bm] at this
  exact this
theorem ρ_comm {i j : I} (h : i ≠ j) (g : G i) (g' : G j) (v : π.E) :
    π.ρ (Pi.mulSingle i g) (π.ρ (Pi.mulSingle j g') v) = π.ρ (Pi.mulSingle j g') (π.ρ (Pi.mulSingle i g) v) := by
  rw [← π.mul, ← π.mul, (Pi.mulSingle_commute h g g').eq]
theorem U_comm {i j : I} (h : i ≠ j) (g : G i) (g' : G j) (M : Matrix (J i) (J i) ℂ) (M' : Matrix (J j) (J j) ℂ)
    (c : (∀ i, J i) → π.E) : U π i g M (U π j g' M' c) = U π j g' M' (U π i g M c) := by
  funext e
  simp only [U_ap, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Function.update_of_ne h.symm, Function.update_of_ne h, ρ_comm h, smul_comm, Function.update_comm h]
theorem U_cont (i : I) (g : G i) (M : Matrix (J i) (J i) ℂ) : Continuous (U (J := J) π i g M) := by
  refine continuous_pi fun e => ?_
  simp only [U_ap]
  exact continuous_finsetSum _ fun q _ => Continuous.const_smul ((π.ρ _).continuous.comp (continuous_apply (Function.update e i q))) _
variable (D : FactorSubgroupMatrixData G J)
variable (π) in
def FactorSubgroupMatrixData.W (i : I) : Submodule ℂ ((∀ i, J i) → π.E) := ⨅ k ∈ D.K i, LinearMap.ker (U π i k (D.τ i k) - 1)
theorem mem_W {i : I} {c : (∀ i, J i) → π.E} : c ∈ D.W π i ↔ ∀ k ∈ D.K i, U π i k (D.τ i k) c = c := by
  simp [FactorSubgroupMatrixData.W, Submodule.mem_iInf, sub_eq_zero]
theorem W_closed (i : I) : IsClosed (D.W π i : Set ((∀ i, J i) → π.E)) := by
  have : (D.W π i : Set ((∀ i, J i) → π.E)) = ⋂ k ∈ D.K i, {c | U π i k (D.τ i k) c = c} := by
    ext c; simp [mem_W]
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_eq (U_cont _ _ _) continuous_id
def FactorSubgroupMatrixData.FactorInvariantCochains₂ (i : I) (σ : UnitaryContinuousRep (G i)) : Submodule ℂ (J i → σ.E) := ⨅ k ∈ D.K i, LinearMap.ker (matrixTensorOperator (D.τ i k) (rL σ k) - 1)
theorem mem_Ci {i : I} {σ : UnitaryContinuousRep (G i)} {c : J i → σ.E} : c ∈ D.FactorInvariantCochains₂ i σ ↔ ∀ k ∈ D.K i, matrixTensorOperator (D.τ i k) (rL σ k) c = c := by
  simp [FactorSubgroupMatrixData.FactorInvariantCochains₂, Submodule.mem_iInf, sub_eq_zero]
theorem Ci_closed (i : I) (σ : UnitaryContinuousRep (G i)) : IsClosed (D.FactorInvariantCochains₂ i σ : Set (J i → σ.E)) := by
  have : (D.FactorInvariantCochains₂ i σ : Set (J i → σ.E)) = ⋂ k ∈ D.K i, {c | matrixTensorOperator (D.τ i k) (rL σ k) c = c} := by
    ext c; simp [mem_Ci]
  rw [this]
  refine isClosed_biInter fun k _ => isClosed_eq (continuous_pi fun p => ?_) continuous_id
  simp only [matrixTensorOperator_apply]
  exact continuous_finsetSum _ fun q _ => Continuous.const_smul ((σ.ρ k).continuous.comp (continuous_apply q)) _
variable (π) in
def FactorSubgroupMatrixData.P (i : I) := Classical.choose (ex_proj (D.W π i) (W_closed D i))
theorem isP (i : I) : IsOrthogonalProjectionOnto (D.W π i) (D.P π i) := Classical.choose_spec (ex_proj (D.W π i) (W_closed D i))
def FactorSubgroupMatrixData.Q (i : I) (σ : UnitaryContinuousRep (G i)) := Classical.choose (ex_proj (D.FactorInvariantCochains₂ i σ) (Ci_closed D i σ))
theorem isQ (i : I) (σ : UnitaryContinuousRep (G i)) : IsOrthogonalProjectionOnto (D.FactorInvariantCochains₂ i σ) (D.Q i σ) := Classical.choose_spec (ex_proj (D.FactorInvariantCochains₂ i σ) (Ci_closed D i σ))
theorem U_W {i j : I} (h : i ≠ j) (g : G i) (M : Matrix (J i) (J i) ℂ) {c : (∀ i, J i) → π.E} (hc : c ∈ D.W π j) :
    U π i g M c ∈ D.W π j := (mem_W D).2 fun k hk => by rw [← U_comm h, (mem_W D).1 hc k hk]
theorem U_P {i j : I} (h : i ≠ j) (g : G i) (M : Matrix (J i) (J i) ℂ) (y : (∀ i, J i) → π.E) :
    U π i g M (D.P π j y) = D.P π j (U π i g M y) :=
  (isP D j).comm (isP D j) (U π i g M) (U π i g⁻¹ Mᴴ) (U_adj i g M) (fun _ => U_W D h _ _) (fun _ => U_W D h _ _) y
theorem P_W {i j : I} (h : i ≠ j) {c : (∀ i, J i) → π.E} (hc : c ∈ D.W π j) : D.P π i c ∈ D.W π j :=
  (mem_W D).2 fun k hk => by rw [U_P D h.symm, (mem_W D).1 hc k hk]
theorem P_P {i j : I} (h : i ≠ j) (y : (∀ i, J i) → π.E) : D.P π i (D.P π j y) = D.P π j (D.P π i y) :=
  (isP D j).comm (isP D j) (D.P π i) (D.P π i) (isP D i).adj (fun _ => P_W D h) (fun _ => P_W D h) y
variable (π) in
def FactorSubgroupMatrixData.JointInvariantCochains : Submodule ℂ ((∀ i, J i) → π.E) := ⨅ i, D.W π i
theorem mem_Cc {c : (∀ i, J i) → π.E} : c ∈ D.JointInvariantCochains π ↔ ∀ i, c ∈ D.W π i := by simp [FactorSubgroupMatrixData.JointInvariantCochains, Submodule.mem_iInf]
variable (π) in
def FactorSubgroupMatrixData.FactorCompression (i : I) (g : G i) (M : Matrix (J i) (J i) ℂ) : Module.End ℂ ((∀ i, J i) → π.E) := D.P π i ∘ₗ U π i g M
theorem Bo_apply (i : I) (g : G i) (M : Matrix (J i) (J i) ℂ) (c) : D.FactorCompression π i g M c = D.P π i (U π i g M c) := rfl
theorem Bo_mem_Cc (i : I) (g : G i) (M : Matrix (J i) (J i) ℂ) {c : (∀ i, J i) → π.E} (hc : c ∈ D.JointInvariantCochains π) : D.FactorCompression π i g M c ∈ D.JointInvariantCochains π :=
  (mem_Cc D).2 fun j => by
    rcases eq_or_ne i j with rfl | h
    · exact (isP D i).1 _
    · exact P_W D h (U_W D h _ _ ((mem_Cc D).1 hc j))
theorem Bo_Bo_comm {i j : I} (h : i ≠ j) (g : G i) (g' : G j) (M : Matrix (J i) (J i) ℂ) (M' : Matrix (J j) (J j) ℂ) (c) :
    D.FactorCompression π i g M (D.FactorCompression π j g' M' c) = D.FactorCompression π j g' M' (D.FactorCompression π i g M c) := by
  simp only [Bo_apply]
  rw [U_P D h, U_P D h.symm, P_P D h, U_comm h]
section R
variable {i : I} {Y : SymplecticTransfer.URep (G i)} (T : Y.E →L[ℂ] π.E)
def SliceAdjoint (e : ∀ i, J i) : ((∀ i, J i) → π.E) →ₗ[ℂ] (J i → Y.E) where
  toFun c q := ContinuousLinearMap.adjoint T (c (Function.update e i q))
  map_add' c c' := by ext q; simp
  map_smul' z c := by ext q; simp
theorem Rr_apply₂ (e : ∀ i, J i) (c : (∀ i, J i) → π.E) (q) : SliceAdjoint T e c q = ContinuousLinearMap.adjoint T (c (Function.update e i q)) := rfl
def SliceInsertion (e : ∀ i, J i) (z : J i → Y.E) : (∀ i, J i) → π.E := fun e' => if Function.update e i (e' i) = e' then T (z (e' i)) else 0
theorem inner_sliceAdjoint_eq (e : ∀ i, J i) (z : J i → Y.E) (y : (∀ i, J i) → π.E) : ip z (SliceAdjoint T e y) = ip (SliceInsertion T e z) y := by
  simp only [ip_eq_sum_inner, Rr_apply₂, SliceInsertion, ContinuousLinearMap.adjoint_inner_right]
  have : ∀ e', ⟪(if Function.update e i (e' i) = e' then T (z (e' i)) else 0), y e'⟫_ℂ =
      if Function.update e i (e' i) = e' then ⟪T (z (e' i)), y e'⟫_ℂ else 0 := fun e' => by split_ifs <;> simp
  simp only [this]
  rw [sum_fiber e i fun e' => ⟪T (z (e' i)), y e'⟫_ℂ]
  simp
variable {T} (hT : T ∈ BoundedIntertwiners Y π (MonoidHom.mulSingle G i))
include hT
theorem Tt_int (g : G i) (x : π.E) :
    ContinuousLinearMap.adjoint T (π.ρ (Pi.mulSingle i g) x) = Y.ρ g (ContinuousLinearMap.adjoint T x) := by
  refine ext_inner_left ℂ fun u => ?_
  have h := hT g⁻¹ u
  rw [ContinuousLinearMap.adjoint_inner_right, r_adj π, r_adj (ur Y) g u, ContinuousLinearMap.adjoint_inner_right]
  show _ = ⟪T (Y.ρ g⁻¹ u), x⟫_ℂ
  rw [h, MonoidHom.mulSingle_apply, Pi.mulSingle_inv]
theorem Rr_U_eq_tenC (e : ∀ i, J i) (g : G i) (M : Matrix (J i) (J i) ℂ) (y : (∀ i, J i) → π.E) :
    SliceAdjoint T e (U π i g M y) = matrixTensorOperator M (rL (ur Y) g) (SliceAdjoint T e y) := by
  funext q
  simp only [Rr_apply₂, U_ap, matrixTensorOperator_apply, map_sum, map_smul, Function.update_self, Function.update_idem]
  exact Finset.sum_congr rfl fun q' _ => by rw [Tt_int hT]; rfl
theorem Rr_mem_Ci (e : ∀ i, J i) {c : (∀ i, J i) → π.E} (hc : c ∈ D.W π i) : SliceAdjoint T e c ∈ D.FactorInvariantCochains₂ i (ur Y) :=
  (mem_Ci D).2 fun k hk => by rw [← Rr_U_eq_tenC hT, (mem_W D).1 hc k hk]
omit hT in
theorem update_update_eq_iff (e e' : ∀ i, J i) (i : I) (q : J i) :
    Function.update e i ((Function.update e' i q) i) = Function.update e' i q ↔ Function.update e i (e' i) = e' := by
  rw [update_eq_iff_forall_ne, update_eq_iff_forall_ne]
  exact forall_congr' fun j => imp_congr_right fun h => by rw [Function.update_of_ne h]
theorem Ins_mem (e : ∀ i, J i) {z : J i → Y.E} (hz : z ∈ D.FactorInvariantCochains₂ i (ur Y)) : SliceInsertion T e z ∈ D.W π i :=
  (mem_W D).2 fun k hk => funext fun e' => by
    rw [U_ap]
    by_cases h : Function.update e i (e' i) = e'
    · have h1 : ∀ q, SliceInsertion T e z (Function.update e' i q) = T (z q) := fun q => by
        have c := (update_update_eq_iff e e' i q).2 h
        rw [Function.update_self] at c
        unfold SliceInsertion; rw [Function.update_self, if_pos c]
      have h2 : SliceInsertion T e z e' = T (z (e' i)) := by simp only [SliceInsertion, h, if_true]
      have h3 := congrFun ((mem_Ci D).1 hz k hk) (e' i)
      rw [matrixTensorOperator_apply] at h3
      simp only [h1, h2]
      conv_rhs => rw [← h3]
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun q _ => by
        congr 1
        exact (hT k (z q)).symm
    · have h1 : ∀ q, SliceInsertion T e z (Function.update e' i q) = 0 := fun q => by
        have c := (update_update_eq_iff e e' i q).not.2 h
        rw [Function.update_self] at c
        unfold SliceInsertion; rw [Function.update_self, if_neg c]
      have h2 : SliceInsertion T e z e' = 0 := by simp only [SliceInsertion, h, if_false]
      simp [h1, h2]
theorem Rr_P_eq_Q_Rr (e : ∀ i, J i) (y : (∀ i, J i) → π.E) : SliceAdjoint T e (D.P π i y) = D.Q i (ur Y) (SliceAdjoint T e y) :=
  (isP D i).comm (isQ D i (ur Y)) (fun c => SliceAdjoint T e c) (SliceInsertion T e) (inner_sliceAdjoint_eq T e) (fun _ h => Rr_mem_Ci D hT e h) (fun _ h => Ins_mem D hT e h) y
end R
end UnitaryBaseChange.Sw
end
end
section
open Module Matrix
open LocalHarmonicAnalysis
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.Sw
open UnitaryBaseChange.SmoothVectorEstimates
variable {I : Type} [Fintype I] [DecidableEq I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (D : FactorSubgroupMatrixData G J) (X : SymplecticTransfer.URep (∀ i, G i))
abbrev FactorIntertwiners {i : I} (Y : SymplecticTransfer.URep (G i)) : Submodule ℂ (Y.E →L[ℂ] X.E) := BoundedIntertwiners Y (ur X) (MonoidHom.mulSingle G i)
theorem sep {i : I} {Y : SymplecticTransfer.URep (G i)} {T₀} (h₀ : T₀ ∈ FactorIntertwiners X Y) (n₀ : T₀ ≠ 0) {x : X.E}
    (h : ∀ T ∈ FactorIntertwiners X Y, ContinuousLinearMap.adjoint T x = 0) : x = 0 := by
  let Q : Submodule ℂ X.E :=
    { carrier := {x | ∀ T ∈ FactorIntertwiners X Y, ContinuousLinearMap.adjoint T x = 0}
      add_mem' := fun a b T hT => by rw [map_add, a T hT, b T hT, add_zero]
      zero_mem' := fun T _ => map_zero _
      smul_mem' := fun z x a T hT => by rw [map_smul, a T hT, smul_zero] }
  have cl : IsClosed (Q : Set X.E) := by
    have : (Q : Set X.E) = ⋂ T ∈ FactorIntertwiners X Y, {x | ContinuousLinearMap.adjoint T x = 0} := by
      ext x; simp [Q]
    rw [this]
    exact isClosed_biInter fun T _ => isClosed_eq (ContinuousLinearMap.continuous _) continuous_const
  have inv : ∀ g, ∀ x ∈ Q, X.ρ g x ∈ Q := fun g x hx T hT => by
    let g' : ∀ i, G i := Function.update g i 1
    have eg : g = Pi.mulSingle i (g i) * g' := by
      funext j; rcases eq_or_ne j i with rfl | hj
      · simp [g']
      · simp [g', hj]
    have cm : ∀ h : G i, g'⁻¹ * Pi.mulSingle i h = Pi.mulSingle i h * g'⁻¹ := fun h => by
      funext j; rcases eq_or_ne j i with rfl | hj
      · simp [g']
      · simp [hj]
    let T' : Y.E →L[ℂ] X.E := ((X.ρ g'⁻¹).toContinuousLinearEquiv : X.E →L[ℂ] X.E).comp T
    have hT' : T' ∈ FactorIntertwiners X Y := fun h u => by
      show X.ρ g'⁻¹ (T (Y.ρ h u)) = X.ρ (Pi.mulSingle i h) (X.ρ g'⁻¹ (T u))
      rw [hT h u]
      exact ((ur X).mul _ _ _).symm.trans ((congrArg (fun z => X.ρ z (T u)) (cm h)).trans ((ur X).mul _ _ _))
    have h1 : ContinuousLinearMap.adjoint T (X.ρ g' x) = 0 := by
      refine ext_inner_left ℂ fun u => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, r_adj (ur X), inner_zero_right]
      show ⟪T' u, x⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, hx T' hT', inner_zero_right]
    rw [eg, show X.ρ (Pi.mulSingle i (g i) * g') x = X.ρ (Pi.mulSingle i (g i)) (X.ρ g' x) from (ur X).mul _ _ _]
    have := Tt_int (π := ur X) hT (g i) (X.ρ g' x)
    rw [show (ur X).ρ = X.ρ from rfl] at this
    rw [this, h1, map_zero]
  rcases X.irr Q cl inv with e | e
  · have : x ∈ Q := h
    rw [e] at this
    exact (Submodule.mem_bot ℂ).1 this
  · exfalso; apply n₀
    refine ContinuousLinearMap.ext fun u => ?_
    refine ext_inner_right ℂ fun v => ?_
    have : v ∈ Q := e ▸ Submodule.mem_top
    have hv : ContinuousLinearMap.adjoint T₀ v = 0 := this T₀ h₀
    rw [_root_.zero_apply, inner_zero_left, ← ContinuousLinearMap.adjoint_inner_right, hv, inner_zero_right]
theorem link {u v : X.E} (hu : u ≠ 0) (hv : v ≠ 0) : ∃ g, ⟪u, X.ρ g v⟫_ℂ ≠ 0 := by
  by_contra hn
  push Not at hn
  let Q : Submodule ℂ X.E :=
    { carrier := {x | ∀ g, ⟪x, X.ρ g v⟫_ℂ = 0}
      add_mem' := fun a b g => by rw [inner_add_left, a g, b g, add_zero]
      zero_mem' := fun g => inner_zero_left _
      smul_mem' := fun z x a g => by rw [inner_smul_left, a g, mul_zero] }
  have cl : IsClosed (Q : Set X.E) := by
    have : (Q : Set X.E) = ⋂ g, {x | ⟪x, X.ρ g v⟫_ℂ = 0} := by ext x; simp [Q]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (by fun_prop) continuous_const
  have inv : ∀ g, ∀ x ∈ Q, X.ρ g x ∈ Q := fun g x hx g' => by
    have := r_adj (ur X) g⁻¹ x (X.ρ g' v)
    rw [inv_inv] at this
    have e2 : (ur X).ρ g⁻¹ (X.ρ g' v) = X.ρ (g⁻¹ * g') v := ((ur X).mul _ _ _).symm
    rw [e2] at this
    exact this.symm.trans (hx _)
  rcases X.irr Q cl inv with e | e
  · have : u ∈ Q := hn
    rw [e] at this
    exact hu ((Submodule.mem_bot ℂ).1 this)
  · have : v ∈ Q := e ▸ Submodule.mem_top
    have := this 1
    rw [show X.ρ 1 v = v from (ur X).one v, inner_self_eq_zero] at this
    exact hv this
end UnitaryBaseChange.Sw
end
end
section
open Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Sw
variable {C Y : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup Y] [Module ℂ Y] (F : Set (C →ₗ[ℂ] Y))
def RelatedOperatorPairs : Submodule ℂ (End ℂ C × End ℂ Y) where
  carrier := {p | ∀ f ∈ F, ∀ c, f (p.1 c) = p.2 (f c)}
  add_mem' a b f hf c := by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add, a f hf c, b f hf c]
  zero_mem' f hf c := by simp
  smul_mem' z p a f hf c := by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, a f hf c]
def Dal : Subalgebra ℂ (End ℂ C) where
  carrier := {B | ∃ B', (B, B') ∈ RelatedOperatorPairs F}
  mul_mem' := by
    rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    exact ⟨a' * b', fun f hf c => by
      show f (a (b c)) = a' (b' (f c))
      rw [ha f hf, hb f hf]⟩
  add_mem' := by
    rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    exact ⟨a' + b', (RelatedOperatorPairs F).add_mem ha hb⟩
  algebraMap_mem' z := ⟨algebraMap ℂ _ z, fun f hf c => by simp [Module.algebraMap_end_apply]⟩
theorem Dal_dim (hF : ∀ c, (∀ f ∈ F, f c = 0) → c = 0) [FiniteDimensional ℂ Y] :
    FiniteDimensional ℂ (Dal F) ∧ finrank ℂ (Dal F) ≤ finrank ℂ Y ^ 2 := by
  let s : RelatedOperatorPairs F →ₗ[ℂ] End ℂ Y := (LinearMap.snd ℂ _ _).comp (RelatedOperatorPairs F).subtype
  have inj : Function.Injective s := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨B, B'⟩, hp⟩ h
    have h' : B' = 0 := h
    subst h'
    refine Subtype.ext (Prod.ext (LinearMap.ext fun c => hF _ fun f hf => ?_) rfl)
    simpa using hp f hf c
  have f1 : FiniteDimensional ℂ (RelatedOperatorPairs F) := Module.Finite.of_injective s inj
  let f : RelatedOperatorPairs F →ₗ[ℂ] Dal F :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have sj : Function.Surjective f := fun ⟨B, B', hp⟩ => ⟨⟨(B, B'), hp⟩, rfl⟩
  refine ⟨Module.Finite.of_surjective f sj, ?_⟩
  calc finrank ℂ (Dal F) ≤ finrank ℂ (RelatedOperatorPairs F) := LinearMap.finrank_le_finrank_of_surjective sj 
    _ ≤ finrank ℂ (Y →ₗ[ℂ] Y) := LinearMap.finrank_le_finrank_of_injective inj
    _ = _ := by rw [Module.finrank_linearMap, sq]
theorem burnside_finrank_le_prod_finrank_of_commuting {I : Type} [Fintype I] {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    [∀ i, FiniteDimensional ℂ (Y i)] (F : ∀ i, Set (C →ₗ[ℂ] Y i)) (hF : ∀ i c, (∀ f ∈ F i, f c = 0) → c = 0)
    (core : InnerProductSpace.Core ℂ C) (S : I → Set (End ℂ C)) (hS : ∀ i, S i ⊆ Dal (F i))
    (hc : ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ b ∈ S j, a * b = b * a)
    (h : ∀ R : Subalgebra ℂ (End ℂ C), (∀ i, S i ⊆ R) → ∀ c c' : C, c ≠ 0 → c' ≠ 0 → ∃ r ∈ R, core.inner c' (r c) ≠ 0) :
    FiniteDimensional ℂ C ∧ finrank ℂ C ≤ ∏ i, finrank ℂ (Y i) := by
  let A : I → Subalgebra ℂ (End ℂ C) := fun i => Algebra.adjoin ℂ (S i)
  have AD : ∀ i, A i ≤ Dal (F i) := fun i => Algebra.adjoin_le (hS i)
  have dA : ∀ i, FiniteDimensional ℂ (A i) ∧ finrank ℂ (A i) ≤ finrank ℂ (Y i) ^ 2 := fun i => by
    obtain ⟨a, b⟩ := Dal_dim (F i) (hF i)
    have inj := Subalgebra.inclusion_injective (AD i)
    exact ⟨Module.Finite.of_injective (Subalgebra.inclusion (AD i)).toLinearMap inj,
      (LinearMap.finrank_le_finrank_of_injective (f := (Subalgebra.inclusion (AD i)).toLinearMap) inj).trans b⟩
  haveI := fun i => (dA i).1
  have comm : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, a * b = b * a := fun i j ne a ha b hb => by
    have s1 : S i ⊆ Subalgebra.centralizer ℂ (S j) := fun x hx => (Subalgebra.mem_centralizer_iff ℂ).2 fun y hy =>
      (hc i j ne x hx y hy).symm
    have s2 : A i ≤ Subalgebra.centralizer ℂ (S j) := Algebra.adjoin_le s1
    have s3 : S j ⊆ Subalgebra.centralizer ℂ (A i : Set (End ℂ C)) := fun y hy => (Subalgebra.mem_centralizer_iff ℂ).2 fun x hx =>
      ((Subalgebra.mem_centralizer_iff ℂ).1 (s2 hx) y hy).symm
    have s4 : A j ≤ Subalgebra.centralizer ℂ (A i : Set (End ℂ C)) := Algebra.adjoin_le s3
    exact (Subalgebra.mem_centralizer_iff ℂ).1 (s4 hb) a ha
  obtain ⟨R, r1, r2, r3⟩ := sup_fin A comm
  obtain ⟨b1, b2⟩ := burnside_finrank_sq_le core R (h R fun i x hx => r1 i (Algebra.subset_adjoin hx))
  refine ⟨b1, ?_⟩
  have : finrank ℂ C ^ 2 ≤ (∏ i, finrank ℂ (Y i)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact b2.trans (r3.trans (Finset.prod_le_prod' fun i _ => (dA i).2))
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
end UnitaryBaseChange.Sw
end
end
section
open Module Matrix
open LocalHarmonicAnalysis
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.Sw
open UnitaryBaseChange.SmoothVectorEstimates
def coreS {L E : Type} [Fintype L] [DecidableEq L] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (W : Submodule ℂ (L → E)) :
    InnerProductSpace.Core ℂ W where
  inner x y := ip x.1 y.1
  conj_inner_symm x y := (ip_conj_symm₂ y.1 x.1).symm
  re_inner_nonneg x := by
    show 0 ≤ RCLike.re (ip x.1 x.1)
    rw [ip_self_eq_sum_norm_sq]
    exact (RCLike.ofReal_re (K := ℂ) _).symm ▸ Finset.sum_nonneg fun _ _ => by positivity
  add_left x y z := by show ip (x.1 + y.1) z.1 = _; simp
  smul_left x y r := by show ip (r • x.1) y.1 = _; simp
  definite x h := Subtype.ext (eq_zero_of_ip_self_eq_zero h)
variable {I : Type} [Fintype I] [DecidableEq I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (D : FactorSubgroupMatrixData G J) (π : UnitaryContinuousRep (∀ i, G i))
abbrev InvariantCochainSpace := D.JointInvariantCochains π
abbrev Hπ {i : I} (Y : SymplecticTransfer.URep (G i)) : Submodule ℂ (Y.E →L[ℂ] π.E) := BoundedIntertwiners Y π (MonoidHom.mulSingle G i)
abbrev FactorRepCochains {i : I} (Y : SymplecticTransfer.URep (G i)) := D.FactorInvariantCochains₂ i (ur Y)
variable {π D}
def SliceAdjointOnCochains {i : I} {Y : SymplecticTransfer.URep (G i)} {T : Y.E →L[ℂ] π.E} (hT : T ∈ Hπ π Y) (e : ∀ i, J i) : InvariantCochainSpace D π →ₗ[ℂ] FactorRepCochains D Y where
  toFun c := ⟨SliceAdjoint T e c.1, Rr_mem_Ci D hT e ((mem_Cc D).1 c.2 i)⟩
  map_add' c c' := Subtype.ext (map_add (SliceAdjoint T e) c.1 c'.1)
  map_smul' z c := Subtype.ext (map_smul (SliceAdjoint T e) z c.1)
theorem coe_Rm_eq_Rr {i : I} {Y : SymplecticTransfer.URep (G i)} {T : Y.E →L[ℂ] π.E} (hT : T ∈ Hπ π Y) (e : ∀ i, J i) (c : InvariantCochainSpace D π) : (SliceAdjointOnCochains hT e c).1 = SliceAdjoint T e c.1 := rfl
variable (D π) in
def JointCochainCompression (i : I) (g : G i) (M : Matrix (J i) (J i) ℂ) : Module.End ℂ (InvariantCochainSpace D π) :=
  (D.FactorCompression π i g M).restrict fun c hc => Bo_mem_Cc D i g M hc
theorem coe_Bc_eq_Bo (i : I) (g : G i) (M : Matrix (J i) (J i) ℂ) (c : InvariantCochainSpace D π) : (JointCochainCompression D π i g M c).1 = D.FactorCompression π i g M c.1 := rfl
variable (D) in
def FactorCochainCompression {i : I} (Y : SymplecticTransfer.URep (G i)) (g : G i) (M : Matrix (J i) (J i) ℂ) : Module.End ℂ (FactorRepCochains D Y) :=
  (D.Q i (ur Y) ∘ₗ matrixTensorOperator M (rL (ur Y) g)).restrict fun c _ => (isQ D i _).1 _
variable (D π) in
def SliceAdjointMaps {i : I} (Y : SymplecticTransfer.URep (G i)) : Set (InvariantCochainSpace D π →ₗ[ℂ] FactorRepCochains D Y) := {f | ∃ T, ∃ hT : T ∈ Hπ π Y, ∃ e, f = SliceAdjointOnCochains hT e}
theorem Bc_mem_Dal_Fm {i : I} (Y : SymplecticTransfer.URep (G i)) (g : G i) (M : Matrix (J i) (J i) ℂ) : JointCochainCompression D π i g M ∈ Dal (SliceAdjointMaps D π Y) :=
  ⟨FactorCochainCompression D Y g M, by
    rintro _ ⟨T, hT, e, rfl⟩ c
    refine Subtype.ext ?_
    show SliceAdjoint T e (D.P π i (U π i g M c.1)) = D.Q i (ur Y) (matrixTensorOperator M (rL (ur Y) g) (SliceAdjoint T e c.1))
    rw [Rr_P_eq_Q_Rr D hT, Rr_U_eq_tenC hT]⟩
theorem eq_zero_of_forall_mem_Fm {i : I} {Y : SymplecticTransfer.URep (G i)} (hs : ∀ x : π.E, (∀ T ∈ Hπ π Y, ContinuousLinearMap.adjoint T x = 0) → x = 0)
    (c : InvariantCochainSpace D π) (h : ∀ f ∈ SliceAdjointMaps D π Y, f c = 0) : c = 0 := Subtype.ext <| funext fun e =>
  hs _ fun T hT => by
    have := congrFun (congrArg Subtype.val (h _ ⟨T, hT, e, rfl⟩)) (e i)
    simpa [coe_Rm_eq_Rr, Rr_apply₂] using this
section lists
variable (g : ∀ i, G i) (M : ∀ i, Matrix (J i) (J i) ℂ)
variable (D π) in
def pB (l : List I) : Module.End ℂ (InvariantCochainSpace D π) := (l.map fun i => JointCochainCompression D π i (g i) (M i)).prod
variable (π) in
def factorOperatorListProduct (l : List I) : Module.End ℂ ((∀ i, J i) → π.E) := (l.map fun i => U π i (g i) (M i)).prod
theorem ip_pB_eq_ip_pU (l : List I) (nd : l.Nodup) (z : (∀ i, J i) → π.E) (hz : ∀ j ∈ l, z ∈ D.W π j) (c : InvariantCochainSpace D π) :
    ip z (pB D π g M l c).1 = ip z (factorOperatorListProduct π g M l c.1) := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    have e1 : (pB D π g M (i :: l) c).1 = D.P π i (U π i (g i) (M i) (pB D π g M l c).1) := by
      simp only [pB, List.map_cons, List.prod_cons]; rfl
    have e2 : factorOperatorListProduct π g M (i :: l) c.1 = U π i (g i) (M i) (factorOperatorListProduct π g M l c.1) := by
      simp only [factorOperatorListProduct, List.map_cons, List.prod_cons]; rfl
    rw [e1, e2, (isP D i).2 z (hz i List.mem_cons_self), U_adj, U_adj, ih nd _ fun j hj =>
      U_W D (fun e => ni (by rw [e]; exact hj)) _ _ (hz j (List.mem_cons_of_mem _ hj))]
def hl (l : List I) : ∀ i, G i := fun j => if j ∈ l then g j else 1
def mx (e0 : ∀ i, J i) (l : List I) (e : ∀ i, J i) : ∀ i, J i := fun j => if j ∈ l then e0 j else e j
theorem pU_single_apply (e0 e1 : ∀ i, J i) (l : List I) (nd : l.Nodup) (c : (∀ i, J i) → π.E) (e) :
    factorOperatorListProduct π g (fun i => single (e1 i) (e0 i) (1 : ℂ)) l c e =
      if ∀ i ∈ l, e i = e1 i then π.ρ (hl g l) (c (mx e0 l e)) else 0 := by
  induction l generalizing e with
  | nil =>
    have h1 : hl g ([] : List I) = 1 := by funext j; simp [hl]
    have h2 : mx e0 [] e = e := by funext j; simp [mx]
    simp only [h1, h2, List.not_mem_nil, false_imp_iff, implies_true, if_true]
    exact (π.one _).symm
  | cons i l ih =>
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    have e2 : factorOperatorListProduct π g (fun i => single (e1 i) (e0 i) (1 : ℂ)) (i :: l) c =
        U π i (g i) (single (e1 i) (e0 i) 1) (factorOperatorListProduct π g (fun i => single (e1 i) (e0 i) (1 : ℂ)) l c) := by
      simp only [factorOperatorListProduct, List.map_cons, List.prod_cons]; rfl
    rw [e2, U_ap]
    have hne : ∀ j ∈ l, j ≠ i := fun j hj e => ni (e ▸ hj)
    by_cases h : e i = e1 i
    · rw [Finset.sum_eq_single (e0 i) (fun b _ hb => by simp [single_apply, hb.symm]) (by simp)]
      have a1 : (single (e1 i) (e0 i) (1 : ℂ)) (e i) (e0 i) = 1 := by simp [single_apply, h]
      rw [a1, one_smul, ih nd]
      have a2 : (∀ j ∈ l, Function.update e i (e0 i) j = e1 j) ↔ ∀ j ∈ i :: l, e j = e1 j := by
        rw [List.forall_mem_cons]
        exact ⟨fun a => ⟨h, fun j hj => by simpa [hne j hj] using a j hj⟩, fun a j hj => by simpa [hne j hj] using a.2 j hj⟩
      have a3 : mx e0 l (Function.update e i (e0 i)) = mx e0 (i :: l) e := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [mx, ni]
        · simp [mx, hj]
      have a4 : hl g (i :: l) = Pi.mulSingle i (g i) * hl g l := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [hl, ni]
        · simp [hl, hj]
      by_cases hc : ∀ j ∈ i :: l, e j = e1 j
      · rw [if_pos (a2.2 hc), if_pos hc, a3, a4]
        exact (π.mul _ _ _).symm
      · rw [if_neg (fun x => hc (a2.1 x)), if_neg hc, map_zero]
    · rw [if_neg fun x => h (x i List.mem_cons_self)]
      exact Finset.sum_eq_zero fun q _ => by simp [single_apply, Ne.symm h]
end lists
theorem bound (X : SymplecticTransfer.URep (∀ i, G i)) (Y : ∀ i, SymplecticTransfer.URep (G i)) (hT : ∀ i, ∃ T ∈ FactorIntertwiners X (Y i), T ≠ 0)
    [∀ i, FiniteDimensional ℂ (FactorRepCochains D (Y i))] :
    FiniteDimensional ℂ (InvariantCochainSpace D (ur X)) ∧ finrank ℂ (InvariantCochainSpace D (ur X)) ≤ ∏ i, finrank ℂ (FactorRepCochains D (Y i)) := by
  refine burnside_finrank_le_prod_finrank_of_commuting (fun i => SliceAdjointMaps D (ur X) (Y i)) (fun i => eq_zero_of_forall_mem_Fm fun x h => ?_) (coreS _)
    (fun i => Set.range fun p : G i × Matrix (J i) (J i) ℂ => JointCochainCompression D (ur X) i p.1 p.2) ?_ ?_ ?_
  · obtain ⟨T₀, h₀, n₀⟩ := hT i
    exact sep X h₀ n₀ h
  · rintro i _ ⟨p, rfl⟩
    exact Bc_mem_Dal_Fm (Y i) _ _
  · rintro i j ne _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
    exact LinearMap.ext fun c => Subtype.ext (Bo_Bo_comm D ne _ _ _ _ _)
  · intro R hR c c' c0 c0'
    have ex : ∀ c : InvariantCochainSpace D (ur X), c ≠ 0 → ∃ e, c.1 e ≠ 0 := fun c h => by
      by_contra hn
      push Not at hn
      exact h (Subtype.ext (funext hn))
    obtain ⟨e0, h0⟩ := ex c c0
    obtain ⟨e1, h1⟩ := ex c' c0'
    obtain ⟨g, hg⟩ := link X h1 h0
    let M : ∀ i, Matrix (J i) (J i) ℂ := fun i => single (e1 i) (e0 i) 1
    let l : List I := Finset.univ.toList
    have nd : l.Nodup := Finset.nodup_toList _
    have ml : ∀ i, i ∈ l := fun i => Finset.mem_toList.2 (Finset.mem_univ i)
    refine ⟨pB D (ur X) g M l, ?_, ?_⟩
    · refine Subalgebra.list_prod_mem _ fun x hx => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact hR i ⟨(g i, M i), rfl⟩
    · show ip c'.1 (pB D (ur X) g M l c).1 ≠ 0
      rw [ip_pB_eq_ip_pU g M l nd _ (fun j _ => (mem_Cc D).1 c'.2 j), ip_eq_sum_inner, Finset.sum_eq_single e1]
      · rw [pU_single_apply g e0 e1 l nd]
        have a1 : hl g l = g := by funext j; simp [hl, ml j]
        have a2 : mx e0 l e1 = e0 := by funext j; simp [mx, ml j]
        rw [if_pos fun _ _ => rfl, a1, a2]
        exact hg
      · intro e _ he
        rw [pU_single_apply g e0 e1 l nd, if_neg fun a => he (funext fun i => a i (ml i)), inner_zero_right]
      · simp
end UnitaryBaseChange.Sw
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem kuga_gen {x} (hx : x ∈ SmoothInvariantCochains π w) :
    dd π w (ds π w x) + ds π w (dd π w x) = (w.cas : ℂ) • x - PP _ _ (CasimirOnSmoothVectors S π) x := by
  have ba : ∀ Z Z', bb π w Z * aa π w Z' = WW _ _ (w.dW Z * w.dW Z') - PP _ _ (D S π Z * D S π Z') +
      (WW _ _ (w.dW Z) * PP _ _ (D S π Z') - WW _ _ (w.dW Z') * PP _ _ (D S π Z)) := fun Z Z' => by
    simp only [aa, bb, mul_add, sub_mul, diagonalOperator_comm_rightKronecker, rightKroneckerOperator_mul, diagonalOperator_mul]; abel
  have := kuga_ring (fun i => LeftKroneckerOperator δ (SmoothVectors₄ S π) (eps ℂ i)) (fun i => LeftKroneckerOperator δ _ (eps ℂ i)ᵀ) (fun i => aa π w (S.Y i))
    (fun i => bb π w (S.Y i)) (fun a => bb π w (S.X a)) (fun a i j => S.c a i j) (fun _ _ => aE w _ _) (fun _ _ => bE w _ _)
    (fun i j => by rw [leftKroneckerOperator_mul, leftKroneckerOperator_mul, ← map_add, eps_iota]; split_ifs <;> simp [leftKroneckerOperator_one]) (fun i j => by
      simp only [bb, smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, ← dW_Y_commutator, ← D_Y_commutator]
      simp only [aa, mul_add, sub_mul, add_mul, mul_sub, diagonalOperator_comm_rightKronecker, rightKroneckerOperator_mul, diagonalOperator_mul, map_sub]; abel)
    fun _ _ _ => by rw [leftKroneckerOperator_mul, bE]
  have e : ∀ a, ∑ i, ∑ j, (S.c a i j : ℂ) • (LeftKroneckerOperator δ (SmoothVectors₄ S π) (eps ℂ i) * LeftKroneckerOperator δ _ (eps ℂ j)ᵀ) =
      LeftKroneckerOperator _ _ (dLam ((S.c a).map Complex.ofReal)) := fun a => by simp only [dLam, leftKroneckerOperator_mul, map_sum, map_smul, map_apply]
  have h := congrArg (fun T => T x) (show dd π w * ds π w + ds π w * dd π w = _ from this)
  simp only [e, LinearMap.add_apply, LinearMap.sum_apply _ _ x, Module.End.mul_apply _ _ x, X_id w hx, map_neg] at h
  refine h.trans ?_
  have : ∑ i, bb π w (S.Y i) * aa π w (S.Y i) - ∑ a, bb π w (S.X a) * aa π w (S.X a) = (w.cas : ℂ) • 1 - PP _ _ (CasimirOnSmoothVectors S π) := by
    simp only [ba, sub_self, add_zero, Finset.sum_sub_distrib, ← map_sum]
    rw [sub_sub_sub_comm, ← map_sub, ← map_sub, w.casimirEq, ← CasimirOnSmoothVectors]
    simp only [map_smul, WW_map_one₂]
  simpa [sub_eq_add_neg] using congrArg (fun T => T x) this
theorem lap {x} (hx : x ∈ SmoothInvariantCochains π w) :
    ip x ((w.cas : ℂ) • x - PP _ _ (CasimirOnSmoothVectors S π) x) = ip (ds π w x) (ds π w x) + ip (dd π w x) (dd π w x) := by
  rw [← kuga_gen w hx, map_add, ip_dd_eq_ip_ds]
  congr 1
  calc ip x (ds π w (dd π w x)) = starRingEnd ℂ (ip (ds π w (dd π w x)) x) := ip_conj_symm₂ _ _
    _ = starRingEnd ℂ (ip (dd π w x) (dd π w x)) := by rw [← ip_dd_eq_ip_ds]
    _ = ip (dd π w x) (dd π w x) := (ip_conj_symm₂ _ _).symm
theorem eq_zero_of_inner_self_add_eq_zero {J E : Type} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a b : J → E}
    (h : ip a a + ip b b = 0) : a = 0 ∧ b = 0 := by
  rw [ip_self_eq_sum_norm_sq, ip_self_eq_sum_norm_sq, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h
  have ha : 0 ≤ ∑ p, ‖a p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hb : 0 ≤ ∑ p, ‖b p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have a0 : ∑ p, ‖a p‖ ^ 2 = 0 := by linarith
  have b0 : ∑ p, ‖b p‖ ^ 2 = 0 := by linarith
  exact ⟨eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, a0]; simp), eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, b0]; simp)⟩
theorem dd_eq_zero_of_casimirActsByScalar (hc : S.CasimirActsByScalar π w.cas) {x} (hx : x ∈ SmoothInvariantCochains π w) : dd π w x = 0 := by
  have h := lap w hx
  have hC : CasimirOnSmoothVectors S π = (w.cas : ℂ) • 1 := LinearMap.ext fun v => Subtype.ext ((Cas_coe v).trans (hc v v.2))
  have e : (w.cas : ℂ) • x - PP _ _ (CasimirOnSmoothVectors S π) x = 0 := by
    rw [hC, map_smul, diagonalOperator_one]; simp
  rw [e, map_zero] at h
  exact (eq_zero_of_inner_self_add_eq_zero h.symm).2
end UnitaryBaseChange.SmoothVectorEstimates
end
end
