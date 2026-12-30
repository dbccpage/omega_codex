import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open PowerSeries Matrix
section
variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
def abc (j : ℕ) : Matrix n n K⟦X⟧ →ₗ[K] Matrix n n K := (coeff (R := K) j).mapMatrix
omit [DecidableEq n] in
theorem abc_0 (x y : Matrix n n K⟦X⟧) : abc 0 (x * y) = abc 0 x * abc 0 y := by
  ext s t
  simp [abc, Matrix.mul_apply]
omit [DecidableEq n] in
theorem abc_1 (x y : Matrix n n K⟦X⟧) : abc 1 (x * y) = abc 0 x * abc 1 y + abc 1 x * abc 0 y := by
  ext s t
  simp [abc, Matrix.mul_apply, coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_add_distrib]
omit [Fintype n] [DecidableEq n] in
theorem ab_div (x : Matrix n n K⟦X⟧) (h : abc 0 x = 0) : ∃ y, x = (X : K⟦X⟧) • y ∧ abc 0 y = abc 1 x := by
  choose y hy using fun s t => (X_dvd_iff (φ := x s t)).2 (by simpa [abc] using congrFun₂ h s t)
  refine ⟨Matrix.of y, Matrix.ext hy, Matrix.ext fun s t => ?_⟩
  simp [abc, hy, coeff_succ_X_mul]
theorem ab_red (V : Submodule (FractionRing K⟦X⟧) (Matrix n n (FractionRing K⟦X⟧))) (hV : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V) :
    ∃ (N : Submodule K⟦X⟧ (Matrix n n K⟦X⟧)) (A : Submodule K (Matrix n n K)), (∀ x, x ∈ N ↔ x.map (algebraMap _ _) ∈ V) ∧ (∀ x ∈ N, ∀ y ∈ N, x * y ∈ N) ∧
      (∀ z, z ∈ A ↔ ∃ x ∈ N, abc 0 x = z) ∧ (∀ x ∈ N, abc 0 x = 0 → abc 1 x ∈ A) ∧ ((∀ s t, single s t 1 ∈ A) → V = ⊤) := by
  let N : Submodule K⟦X⟧ (Matrix n n K⟦X⟧) := (V.restrictScalars K⟦X⟧).comap (Algebra.linearMap K⟦X⟧ (FractionRing K⟦X⟧)).mapMatrix
  have hN x : x ∈ N ↔ x.map (algebraMap _ _) ∈ V := Iff.rfl
  refine ⟨N, (N.restrictScalars K).map (abc 0), hN, fun x a y b => ?_, fun _ => Iff.rfl, fun x a b => ?_, fun h => ?_⟩
  · rw [hN, Matrix.map_mul]
    exact hV _ a _ b
  · obtain ⟨y, rfl, e⟩ := ab_div x b
    refine ⟨y, (hN y).2 ?_, e⟩
    have : (algebraMap K⟦X⟧ (FractionRing K⟦X⟧) X) ≠ 0 := by simp [X_ne_zero]
    rw [← V.smul_mem_iff this]
    convert (hN _).1 a using 1
    ext s t
    simp
  · have h1 : (N.restrictScalars K).map (abc 0) = ⊤ := by
      refine top_unique fun z _ => ?_
      rw [matrix_eq_sum_single z]
      refine sum_mem fun s _ => sum_mem fun t _ => ?_
      simpa using Submodule.smul_mem _ (z s t) (h s t)
    have h2 : ⊤ ≤ N := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson ⊥) fun z _ => ?_
      obtain ⟨x, a, b⟩ := h1.ge (Submodule.mem_top (x := abc 0 z))
      obtain ⟨y, e, -⟩ := ab_div (z - x) (by rw [map_sub, b, sub_self])
      rw [← add_sub_cancel x z, e]
      exact Submodule.add_mem_sup a (Submodule.smul_mem_smul (by simp [isUnit_iff_constantCoeff]) trivial)
    refine top_unique fun z _ => ?_
    rw [matrix_eq_sum_single z]
    refine sum_mem fun s _ => sum_mem fun t _ => ?_
    have := V.smul_mem (z s t) ((hN (single s t 1)).1 (h2 trivial))
    rwa [map_single, map_one, smul_single, smul_eq_mul, mul_one] at this
end
theorem ab_main {K M D I : Type} [Field K] [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] (ρ : M → Matrix (D × I) (D × I) K⟦X⟧) (r : M → D → Matrix I I K)
    (h0 : ∀ u s t, (ρ u s t).coeff 0 = if s.1 = t.1 then r u s.1 s.2 t.2 else 0) (hr : Submodule.span K (Set.range r) = ⊤)
    (hS : ∀ S : Set D, S.Nonempty → Sᶜ.Nonempty → ∃ i ∈ S, ∃ k ∉ S, ¬ ∃ s : Matrix I I K, ∀ u, (Matrix.of fun a b => (ρ u (k, a) (i, b)).coeff 1) = s * r u i - r u k * s)
    (N : Submodule K⟦X⟧ (Matrix (D × I) (D × I) K⟦X⟧)) (A : Submodule K (Matrix (D × I) (D × I) K)) (hρ : ∀ u, ρ u ∈ N) (n2 : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (a1 : ∀ z, z ∈ A ↔ ∃ x ∈ N, abc 0 x = z) (a2 : ∀ x ∈ N, abc 0 x = 0 → abc 1 x ∈ A) (l j : D) (a₀ b₀ : I) : single (l, a₀) (j, b₀) 1 ∈ A := by
  have am : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A := fun x a y b => by
    obtain ⟨x, a', rfl⟩ := (a1 x).1 a
    obtain ⟨y, b', rfl⟩ := (a1 y).1 b
    exact (a1 _).2 ⟨_, n2 _ a' _ b', abc_0 x y⟩
  let L : (D → Matrix I I K) →ₗ[K] Matrix (D × I) (D × I) K :=
    { toFun y := Matrix.of fun s t => if s.1 = t.1 then y s.1 s.2 t.2 else 0
      map_add' y z := by ext s t; simp only [of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
      map_smul' c y := by ext s t; simp }
  have hL y s t : L y s t = if s.1 = t.1 then y s.1 s.2 t.2 else 0 := rfl
  clear_value L
  have e0 u : abc 0 (ρ u) = L (r u) := Matrix.ext fun s t => (h0 u s t).trans (hL _ s t).symm
  have LA y : L y ∈ A := by
    have : Submodule.span K (Set.range r) ≤ A.comap L := Submodule.span_le.2 (by rintro _ ⟨u, rfl⟩; exact (a1 _).2 ⟨_, hρ u, e0 u⟩)
    exact this (hr.ge trivial)
  have d k a b : single (k, a) (k, b) 1 ∈ A := by
    convert LA (Pi.single k (single a b 1)) using 1
    ext ⟨s, s'⟩ ⟨t, t'⟩
    obtain rfl | h := eq_or_ne s k
    · by_cases h' : s = t <;> simp [hL, single_apply, h']
    · simp [hL, h, h.symm]
  by_contra hc
  obtain ⟨i, hi, k, hk, h⟩ := hS {k | ∀ a, single (k, a) (j, b₀) (1 : K) ∈ A} ⟨j, fun a => d j a b₀⟩ ⟨l, fun h => hc (h a₀)⟩
  have ki : k ≠ i := fun e => hk (e ▸ hi)
  obtain ⟨e, he, e1⟩ := (a1 _).1 (LA (Pi.single i 1))
  have e2 : abc 0 e = diagonal fun s => if s.1 = i then 1 else 0 := by
    rw [e1]
    ext ⟨s, s'⟩ ⟨t, t'⟩
    obtain rfl | h := eq_or_ne s i
    · by_cases h' : s = t <;> simp [hL, diagonal_apply, Matrix.one_apply, h']
    · simp [hL, diagonal_apply, h]
  refine h ⟨Matrix.of fun a b => abc 1 e (k, a) (i, b), fun u => Matrix.ext fun a b => ?_⟩
  by_contra hn
  have hW := a2 _ (sub_mem (n2 _ (hρ u) _ he) (n2 _ he _ (hρ u))) (by
    rw [map_sub, abc_0, abc_0, e0, e2]
    ext s t
    simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, hL, Matrix.zero_apply]
    by_cases o : s.1 = t.1 <;> simp [o])
  have hw : abc 1 (ρ u * e - e * ρ u) (k, a) (i, b) ≠ 0 := fun o => hn (by
    rw [map_sub, abc_1, abc_1, e0, e2] at o
    simp only [Matrix.sub_apply, Matrix.add_apply, mul_diagonal, diagonal_mul, ki, if_true, if_false] at o
    simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, hL, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at o
    simp only [Matrix.sub_apply, Matrix.mul_apply, of_apply]
    change abc 1 (ρ u) (k, a) (i, b) = _
    linear_combination o)
  refine hk fun a' => ?_
  have := am _ (am _ (d k a' a) _ hW) _ (hi b)
  rw [single_mul_mul_single] at this
  have := A.smul_mem (abc 1 (ρ u * e - e * ρ u) (k, a) (i, b))⁻¹ this
  rwa [smul_single, smul_eq_mul, one_mul, mul_one, inv_mul_cancel₀ hw] at this
theorem ab_holds : FirstOrderTermsJoinBlocks := by
  intro K M D I _ _ _ _ _ _ ρ r h0 hr hS
  obtain ⟨N, A, n1, n2, a1, a2, a3⟩ := ab_red (Submodule.span (FractionRing K⟦X⟧) (Set.range fun u => (ρ u).map (algebraMap _ (FractionRing K⟦X⟧)))) fun x a y b => by
    have := Submodule.mul_mem_mul a b
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨u * v, by simp [Matrix.map_mul]⟩
  exact a3 fun s t => ab_main ρ r h0 hr hS N A (fun u => (n1 _).2 (Submodule.subset_span ⟨u, rfl⟩)) n2 a1 a2 _ _ _ _
theorem ab_of (bu : ProPGrothendieck.MarkedExtensions₂.B.BU) : ProPGrothendieck.MarkedExtensions₂.B.FirstOrderTermsJoinBlocks := (fun _ => ab_holds) bu
end ProPGrothendieck.MarkedExtensions₂.B
