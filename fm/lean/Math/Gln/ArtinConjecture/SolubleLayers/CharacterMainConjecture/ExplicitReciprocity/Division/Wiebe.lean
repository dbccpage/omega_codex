import Mathlib
namespace ArtinSoluble.C.Rec.Div
open Matrix
variable {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι]

theorem exists_sub_smul {V σ : Type} [AddCommGroup V] [Module S V] [Fintype σ] (b : Module.Basis σ S V) {y : S}
    {J : Ideal S} {v : V} (h : ∀ φ : V →ₗ[S] S, φ v ∈ Ideal.span {y} ⊔ J) :
    ∃ θ, ∀ φ : V →ₗ[S] S, φ (v - y • θ) ∈ J := by
  choose c w hw e using fun s => Ideal.mem_span_singleton_sup.1 (h (b.coord s))
  refine ⟨∑ s, c s • b s, fun φ => ?_⟩
  have : v - y • ∑ s, c s • b s = ∑ s, w s • b s := by
    conv_lhs => rw [← b.sum_repr v]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← b.coord_apply, ← e]; module
  rw [this, map_sum]
  exact sum_mem fun s _ => by rw [map_smul]; exact J.mul_mem_right _ (hw s)

theorem link (x : ι → S) (A : Matrix ι ι S) (J : Set ι → Ideal S)
    (hJ : ∀ j s, J (insert j s) = Ideal.span {A.mulVec x j} ⊔ J s)
    (reg : ∀ j s, j ∉ s → ∀ z, A.mulVec x j * z ∈ J s → z ∈ J s) {g : S} (h : g * A.det ∈ J .univ) :
    ∃ z ∈ Ideal.span (Set.range x), g - z ∈ J ∅ := by
  let V := ExteriorAlgebra S (ι → S)
  let ξ : Module.Dual S (ι → S) := Fintype.linearCombination S x
  let d : V →ₗ[S] V := CliffordAlgebra.contractLeft ξ
  let a (j : ι) : V →ₗ[S] V := LinearMap.mulLeft S (ExteriorAlgebra.ι S (A j))
  let w (l : List ι) : V := g • (l.map fun j => ExteriorAlgebra.ι S (A j)).prod
  have hw (j l) : w (j :: l) = a j (w l) := by simp [w, a]
  have hd (j v) : d (a j v) = A.mulVec x j • v - a j (d v) := CliffordAlgebra.contractLeft_ι_mul ξ _ _
  have dd (v) : d (d v) = 0 := CliffordAlgebra.contractLeft_contractLeft ξ v
  have hs (j) (l : List ι) : {i | i ∈ j :: l} = insert j {i | i ∈ l} := by ext; simp
  have cl (l : List ι) : ∀ φ : V →ₗ[S] S, φ (d (w l)) ∈ J {i | i ∈ l} := by
    induction l with
    | nil =>
      have : d 1 = 0 := CliffordAlgebra.contractLeft_one _ ξ
      simp [w, this]
    | cons j l ih =>
      intro φ
      rw [hs, hJ, hw, hd, map_sub, map_smul]
      exact Submodule.sub_mem_sup (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) (ih (φ ∘ₗ a j))
  let e := (Fintype.equivFin ι).symm
  suffices H : ∀ l : List ι, l.Nodup → ∀ η, (∀ φ : V →ₗ[S] S, φ (w l - d η) ∈ J {i | i ∈ l}) →
      ∃ z ∈ Ideal.span (Set.range x), g - z ∈ J ∅ by
    refine H (List.ofFn e) (List.nodup_ofFn.2 e.injective) 0 fun φ => ?_
    have h1 : {i | i ∈ List.ofFn e} = Set.univ := by ext i; simpa using e.surjective i
    let F : (ι → S) [⋀^ι]→ₗ[S] S := φ.compAlternatingMap ((ExteriorAlgebra.ιMulti S _).domDomCongr e)
    have h2 : φ (w (List.ofFn e)) = g * F (fun i => A i) := by
      simp only [w, map_smul, List.map_ofFn]; rfl
    rw [h1, map_zero, sub_zero, h2, F.eq_smul_basis_det (Pi.basisFun S ι), AlternatingMap.smul_apply,
      Pi.basisFun_det, smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ h
  intro l
  induction l with
  | nil =>
    intro _ η hη
    let ε : V →ₐ[S] S := ExteriorAlgebra.algebraMapInv
    refine ⟨ε (d η), ?_, by simpa [w] using hη ε.toLinearMap⟩
    clear hη
    induction η using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [show d (algebraMap _ _ r) = 0 from CliffordAlgebra.contractLeft_algebraMap _ ξ r]; simp
    | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv
    | ι_mul v m hv =>
      rw [show d (CliffordAlgebra.ι _ m * v) = _ from CliffordAlgebra.contractLeft_ι_mul ξ m v, map_sub, map_mul, map_smul]
      exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_range_iff_exists_fun.2 ⟨m, rfl⟩)) (Ideal.mul_mem_left _ _ hv)
  | cons j l ih =>
    intro hl η hη
    rw [List.nodup_cons] at hl
    rw [hs, hJ] at hη
    obtain ⟨θ, hθ⟩ := exists_sub_smul (V := V) ((Pi.basisFun S ι).reindex e.symm).ExteriorAlgebra hη
    refine ih hl.2 θ fun φ => reg j _ hl.1 _ ?_
    convert add_mem (hθ (φ ∘ₗ d)) (cl l (φ ∘ₗ a j)) using 1
    simp only [LinearMap.comp_apply, hw, map_sub, hd, dd, map_smul, map_zero, smul_eq_mul]
    ring

theorem det_mul_mem (A : Matrix ι ι S) (x : ι → S) {I : Ideal S} (h : ∀ i, A.mulVec x i ∈ I) {z : S}
    (hz : z ∈ Ideal.span (Set.range x)) : A.det * z ∈ I := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  rw [Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  have : A.det * x i = A.adjugate.mulVec (A.mulVec x) i := by simp [adjugate_mul, smul_mulVec]
  rw [mul_left_comm, this]
  exact I.mul_mem_left _ (I.sum_mem fun j _ => I.mul_mem_left _ (h j))

def ann (y : ι → S) : Ideal S := Submodule.comap (LinearMap.mulRight S (∏ i, y i)) (Ideal.span (Set.range fun i => y i ^ 2))

omit [DecidableEq ι] in
theorem mem_ann {y : ι → S} {z : S} : z ∈ ann y ↔ z * ∏ i, y i ∈ Ideal.span (Set.range fun i => y i ^ 2) := Iff.rfl

omit [Fintype ι] in
theorem mul_prod_mem (y : ι → S) {s : Finset ι} {i : ι} (h : i ∈ s) :
    y i * ∏ j ∈ s, y j ∈ Ideal.span (Set.range fun i => y i ^ 2) := by
  rw [← Finset.mul_prod_erase _ _ h, ← mul_assoc, ← sq]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem wiebe {x y : ι → S} {A B : Matrix ι ι S} (hA : A.mulVec x = y) (hB : B.mulVec x = y) : A.det - B.det ∈ ann y := by
  suffices H : ∀ s : Finset ι, ∀ A : Matrix ι ι S, A.mulVec x = y → (∀ i ∉ s, A i = B i) → A.det - B.det ∈ ann y from
    H .univ A hA (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => intro A _ h; rw [show A = B from funext fun i => h i (by simp)]; simp
  | insert j s _ ih =>
    intro A hA h
    have hA' (i) : A i ⬝ᵥ x = y i := congrFun hA i
    have hB' (i) : B i ⬝ᵥ x = y i := congrFun hB i
    have h1 := ih (A.updateRow j (B j)) (by
      ext i; show A.updateRow j (B j) i ⬝ᵥ x = _
      by_cases e : i = j <;> simp [e, hA', hB']) (fun i hi => by by_cases e : i = j <;> simp [e, h, hi])
    have h2 : A.det = (A.updateRow j (A j - B j)).det + (A.updateRow j (B j)).det := by
      rw [← det_updateRow_add]; simp
    rw [h2, add_sub_assoc]
    refine add_mem ?_ h1
    rw [mem_ann, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc]
    refine det_mul_mem _ x (I := Submodule.comap (LinearMap.mulRight S (∏ i ∈ Finset.univ.erase j, y i))
      (Ideal.span (Set.range fun i => y i ^ 2))) (fun i => ?_) (Ideal.mem_span_range_iff_exists_fun.2 ⟨A j, hA' j⟩)
    show A.updateRow j (A j - B j) i ⬝ᵥ x ∈ _
    by_cases e : i = j
    · simp [e, hA', hB']
    · rw [updateRow_ne e, hA']; exact mul_prod_mem y (by simp [e])

theorem res_unique {Q f : ι → S} {A A' : Matrix ι ι S} {g h h' : S} (hA : A.mulVec f = h • Q) (hA' : A'.mulVec f = h' • Q)
    (hg : g * (h - 1) ∈ Ideal.span (Set.range f)) (hg' : g * (h' - 1) ∈ Ideal.span (Set.range f)) :
    g * A.det - g * A'.det ∈ ann Q := by
  have h1 := wiebe (x := f) (y := (h * h') • Q) (A := h' • A) (B := h • A')
    (by rw [smul_mulVec, hA, smul_smul, mul_comm]) (by rw [smul_mulVec, hA', smul_smul])
  have h2 : ((h' • A).det - (h • A').det) * (h * h') ^ Fintype.card ι ∈ ann Q := by
    rw [mem_ann] at h1 ⊢
    rw [mul_assoc, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Ideal.span_le.2 ?_ h1
    rintro _ ⟨i, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  let π := Ideal.Quotient.mk (ann Q)
  have key {A : Matrix ι ι S} {h k : S} (hA : A.mulVec f = h • Q) (hk : g * (k - 1) ∈ Ideal.span (Set.range f)) (n : ℕ) :
      π (g * A.det) * π k ^ n = π (g * A.det) := by
    have : π (A.det * (g * (k - 1))) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 <| det_mul_mem A f
      (fun i => by rw [hA]; exact (ann Q).mul_mem_left _ (mul_prod_mem Q (Finset.mem_univ i))) hk
    simp only [map_mul, map_sub, map_one] at this ⊢
    induction n with
    | zero => simp
    | succ n ih => linear_combination π k * ih + this
  have h3 : π _ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h2
  refine Ideal.Quotient.eq.1 (show π _ = π _ from ?_)
  rw [← key hA hg (Fintype.card ι), ← key hA hg' (2 * Fintype.card ι), ← key hA' hg' (Fintype.card ι),
    ← key hA' hg (2 * Fintype.card ι)]
  simp only [det_smul, map_mul, map_sub, map_pow] at h3 ⊢
  linear_combination π g * h3

end ArtinSoluble.C.Rec.Div
