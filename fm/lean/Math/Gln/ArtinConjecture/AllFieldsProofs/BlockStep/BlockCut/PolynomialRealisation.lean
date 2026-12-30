import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.PolynomialIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

section Span
variable {k O : Type*} [Field k] [CommRing O] [Algebra k O] {h : ℕ}

def scalarSpanOfSubalgebra (O : Type*) [CommRing O] [Algebra k O] (𝒜 : Subalgebra k (Matrix (Fin h) (Fin h) k)) :
    Submodule O (Matrix (Fin h) (Fin h) O) :=
  Submodule.span O ((algebraMap k O).mapMatrix '' (𝒜 : Set (Matrix (Fin h) (Fin h) k)))

variable {𝒜 : Subalgebra k (Matrix (Fin h) (Fin h) k)}

theorem scalarSpanOfSubalgebra_map {a : Matrix (Fin h) (Fin h) k} (ha : a ∈ 𝒜) : (algebraMap k O).mapMatrix a ∈ scalarSpanOfSubalgebra O 𝒜 :=
  Submodule.subset_span ⟨a, ha, rfl⟩

theorem scalarSpanOfSubalgebra_mul {x y : Matrix (Fin h) (Fin h) O} (hx : x ∈ scalarSpanOfSubalgebra O 𝒜) (hy : y ∈ scalarSpanOfSubalgebra O 𝒜) : x * y ∈ scalarSpanOfSubalgebra O 𝒜 := by
  have h1 := Submodule.mul_mem_mul hx hy
  rw [scalarSpanOfSubalgebra, Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, 𝒜.mul_mem ha hb, map_mul _ _ _⟩

theorem scalarSpanOfSubalgebra_one : (1 : Matrix (Fin h) (Fin h) O) ∈ scalarSpanOfSubalgebra O 𝒜 := by
  simpa using scalarSpanOfSubalgebra_map (O := O) 𝒜.one_mem

theorem scalarSpanOfSubalgebra_cancel [IsDomain O] {d : O} (hd : d ≠ 0) {x : Matrix (Fin h) (Fin h) O} (hx : d • x ∈ scalarSpanOfSubalgebra O 𝒜) :
    x ∈ scalarSpanOfSubalgebra O 𝒜 := by
  classical
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (Subalgebra.toSubmodule 𝒜)
  let P : Matrix (Fin h) (Fin h) k →ₗ[k] Matrix (Fin h) (Fin h) k :=
    (Subalgebra.toSubmodule 𝒜).subtype ∘ₗ (Subalgebra.toSubmodule 𝒜).projectionOnto q hq
  have hP : ∀ a, P a ∈ 𝒜 := fun a => ((Subalgebra.toSubmodule 𝒜).projectionOnto q hq a).2
  have hPa : ∀ a ∈ 𝒜, P a = a := fun a ha => by
    simp only [P, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [Submodule.projectionOnto_apply_left hq ⟨a, ha⟩]
  let φ := (algebraMap k O).mapMatrix (m := Fin h)
  have hφs : ∀ (c : k) (M : Matrix (Fin h) (Fin h) k), φ (c • M) = algebraMap k O c • φ M := by
    intro c M; ext i j
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  let PO : Matrix (Fin h) (Fin h) O → Matrix (Fin h) (Fin h) O := fun y =>
    ∑ i, ∑ j, y i j • φ (P (Matrix.single i j 1))
  have hmem : ∀ y, PO y ∈ scalarSpanOfSubalgebra O 𝒜 := fun y =>
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (scalarSpanOfSubalgebra_map (hP _))
  have hφ : ∀ a, PO (φ a) = φ (P a) := by
    intro a
    have ha : a = ∑ i, ∑ j, a i j • Matrix.single i j (1 : k) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single a]
      simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    conv_rhs => rw [ha]
    simp only [map_sum, LinearMap.map_smul, hφs, PO]
    rfl
  have hadd : ∀ y z, PO (y + z) = PO y + PO z := by
    intro y z; simp only [PO, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  have hsmul : ∀ (c : O) y, PO (c • y) = c • PO y := by
    intro c y; simp only [PO, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hfix : ∀ y ∈ scalarSpanOfSubalgebra O 𝒜, PO y = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      rw [hφ, hPa a ha]
    | zero => simp [PO]
    | add y z _ _ hy hz => rw [hadd, hy, hz]
    | smul c y _ hy => rw [hsmul, hy]
  have h1 := hfix _ hx
  rw [hsmul] at h1
  have h2 : PO x = x := by
    ext i j
    have := congrFun (congrFun h1 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hd this
  rw [← h2]
  exact hmem x

end Span

theorem qr_word_mem (t : Table p ι₀ ι k O) (w : List ι₀) : (w.map t.v₀).prod ∈ Algebra.adjoin k (Set.range t.v₀) :=
  Subalgebra.list_prod_mem _ fun x hx => by
    obtain ⟨ν, -, rfl⟩ := List.mem_map.1 hx
    exact Algebra.subset_adjoin ⟨ν, rfl⟩

theorem scalarSpanOfSubalgebra_real (t : Table p ι₀ ι k O) {π : A →+* O} (su : Function.Surjective π) {x : Matrix (Fin t.h) (Fin t.h) O}
    (hx : x ∈ scalarSpanOfSubalgebra O (Algebra.adjoin k (Set.range t.v₀))) : ∃ Q : List ι →₀ A, evalWords π t.v Q = x := by
  suffices H : ∃ y : A, IsPolynomiallyRealised π t.v (fun _ : ι => (0 : A)) x y by
    obtain ⟨y, Q, hQ, -⟩ := H
    exact ⟨Q, hQ⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨ν, rfl⟩ := ha
      refine ⟨0, ?_⟩
      rw [show (algebraMap k O).mapMatrix (t.v₀ ν) = t.v (t.lift ν) from (t.const ν).1.symm]
      exact IsPolynomiallyRealised.gen _
    | algebraMap c =>
      obtain ⟨c', hc'⟩ := su (algebraMap k O c)
      have h1 := IsPolynomiallyRealised.smul (π := π) (v := t.v) (E := fun _ : ι => (0 : A)) c' IsPolynomiallyRealised.one
      have h2 : (algebraMap k O).mapMatrix (algebraMap k (Matrix (Fin t.h) (Fin t.h) k) c) = π c' • 1 := by
        rw [hc']
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
      exact ⟨_, h2 ▸ h1⟩
    | add a b _ _ ha hb =>
      obtain ⟨y, hy⟩ := ha
      obtain ⟨z, hz⟩ := hb
      exact ⟨y + z, by rw [map_add]; exact hy.add hz⟩
    | mul a b _ _ ha hb =>
      obtain ⟨y, hy⟩ := ha
      obtain ⟨z, hz⟩ := hb
      exact ⟨y * z, by rw [map_mul]; exact hy.mul hz⟩
  | zero => exact ⟨0, IsPolynomiallyRealised.zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, ha.add hb⟩
  | smul c x _ hx =>
    obtain ⟨y, hy⟩ := hx
    obtain ⟨c', rfl⟩ := su c
    exact ⟨_, hy.smul c'⟩

theorem q_real (t : Table p ι₀ ι k O) {π : A →+* O} (su : Function.Surjective π) [IsDomain O] {s γ : A}
    (h : t.Zero (π s) (π γ)) (ne : π s ≠ 0) :
    ∃ Q : List ι →₀ A, evalWords id (t.v ∘ t.lift) t.e * t.v t.Z =
      evalWords id (t.v ∘ t.lift) t.e * t.v t.Z * evalWords id (t.v ∘ t.lift) t.e * evalWords π t.v Q := by
  classical
  set Ev := evalWords id (t.v ∘ t.lift) t.e with hEv
  set V := t.v t.Z with hV
  set 𝒜 := Algebra.adjoin k (Set.range t.v₀) with h𝒜
  have hvc : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  have hE : Ev ∈ scalarSpanOfSubalgebra O 𝒜 := by
    rw [hEv, wordPolyEval_map_algebraMap hvc]
    refine scalarSpanOfSubalgebra_map ?_
    exact Subalgebra.sum_mem _ fun w _ => Subalgebra.smul_mem _ (qr_word_mem t w) _
  have hVm : V ∈ scalarSpanOfSubalgebra O 𝒜 := by
    have key : ∀ x ∈ Submodule.span O ((fun a => (t.v (t.lift a), t.θ (t.lift a))) '' t.𝒯₀), x.1 ∈ scalarSpanOfSubalgebra O 𝒜 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, -, rfl⟩ := hx
        show t.v (t.lift a) ∈ _
        rw [(t.const a).1]
        exact scalarSpanOfSubalgebra_map (Algebra.subset_adjoin ⟨a, rfl⟩)
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul c x _ hx => exact Submodule.smul_mem _ c hx
    exact key _ (t.span t.Z t.Z.2)
  have hidem : Ev * Ev = Ev := idem_mat t
  obtain ⟨C, hC⟩ := h.reg
  obtain ⟨X, hX, hXe⟩ : ∃ X ∈ scalarSpanOfSubalgebra O 𝒜, Ev * V * Ev * X = Ev * V := by
    rcases Nat.lt_or_ge p 2 with hp | hp
    ·
      have he0 : ∀ w ∈ t.e.support, w = [] := fun w hw => by
        have h1 := (t.idem.even w hw).1
        rw [show p - 1 = 0 by omega, Nat.zero_dvd] at h1
        exact List.eq_nil_of_length_eq_zero h1
      have hEv1 : Ev = (∑ w ∈ t.e.support, t.e w) • (1 : Matrix (Fin t.h) (Fin t.h) O) := by
        rw [hEv, evalWords, Finsupp.sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [he0 w hw]
        simp
      have hθ1 : (∑ w ∈ t.e.support, t.e w) = 1 := by
        have h1 := t.idem.one
        rw [evalWords, Finsupp.sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [he0 w hw]
        simp
      have hE1 : Ev = 1 := by rw [hEv1, hθ1, one_smul]
      exact ⟨1, scalarSpanOfSubalgebra_one, by rw [hE1]; simp⟩
    · obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := t.idem.tri
      set a' := a.map (algebraMap k O) with ha'
      set b' := b.map (algebraMap k O) with hb'
      have hab' : a' * b' = Ev := by rw [← Matrix.map_mul, hab]; exact (wordPolyEval_map_algebraMap hvc _).symm
      have hba' : b' * a' = 1 := by rw [← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
      set U := b' * V * a' with hU
      have hθc : ∀ ν, (t.θ ∘ t.lift) ν = algebraMap k O (t.θ₀ ν) := fun ν => (t.const ν).2
      have hx := mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯 (fun a ha => (t.le ha).1) t.Z t.Z.2
      have key := tensorSpan_key hvc hθc htri hx
      have hdet : U.det ≠ 0 := by
        rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
          rw [hU, key i j hij.le, if_neg (show j ≠ i from ne_of_lt hij)])]
        rw [Finset.prod_ne_zero_iff]
        intro i _
        rw [hU, key i i le_rfl, if_pos rfl]
        refine mul_ne_zero ?_ (by rw [h.Z]; exact ne)
        rw [pow_one]
        intro h0
        have h3 : ζ i = 0 := (algebraMap k O).injective (by rw [h0, map_zero])
        have h2 := congrFun hζ i
        rw [Pi.pow_apply, h3, zero_pow (by omega), Pi.one_apply] at h2
        exact zero_ne_one h2
      set d := U.charpoly.coeff 0 with hd
      have hd0 : d ≠ 0 := by
        intro h0
        apply hdet
        rw [U.det_eq_sign_charpoly_coeff, ← hd, h0, mul_zero]
      set R := Polynomial.aeval U (-U.charpoly.divX) with hR
      have hRU : R * U = d • (1 : Matrix (Fin m) (Fin m) O) := by
        have h2 : Polynomial.aeval U U.charpoly.divX * U + algebraMap O _ (U.charpoly.coeff 0) = 0 := by
          have h3 := congrArg (Polynomial.aeval U) (Polynomial.divX_mul_X_add U.charpoly)
          simpa [U.aeval_self_charpoly] using h3
        rw [hR, map_neg, Matrix.neg_mul, neg_eq_of_add_eq_zero_right h2, ← hd, Algebra.algebraMap_eq_smul_one]
      have hpow : ∀ n : ℕ, a' * U ^ n * b' ∈ scalarSpanOfSubalgebra O 𝒜 := by
        intro n
        induction n with
        | zero => rw [pow_zero, Matrix.mul_one, hab']; exact hE
        | succ n ih =>
          have h3 : a' * U ^ (n + 1) * b' = a' * U ^ n * b' * V * Ev := by
            rw [pow_succ, ← hab', hU]; simp only [Matrix.mul_assoc]
          rw [h3]
          exact scalarSpanOfSubalgebra_mul (scalarSpanOfSubalgebra_mul ih hVm) hE
      have hpoly : ∀ q : Polynomial O, a' * Polynomial.aeval U q * b' ∈ scalarSpanOfSubalgebra O 𝒜 := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q q' hq hq' => rw [map_add, Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hq hq'
        | monomial n c =>
          rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
            Matrix.mul_smul, Matrix.smul_mul]
          exact Submodule.smul_mem _ c (hpow n)
      have hb : b' * Ev = b' := by rw [← hab', ← Matrix.mul_assoc, hba', Matrix.one_mul]
      have e1 : a' * R * b' * V = d • (Ev * C) := by
        calc a' * R * b' * V = a' * R * (b' * Ev) * V := by rw [hb]
          _ = a' * R * b' * (Ev * V) := by simp only [Matrix.mul_assoc]
          _ = a' * R * b' * (Ev * V * Ev * C) := by rw [← hC]
          _ = a' * R * (b' * a') * U * b' * C := by rw [← hab', hU]; simp only [Matrix.mul_assoc]
          _ = a' * (R * U) * b' * C := by rw [hba']; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = d • (Ev * C) := by
            rw [hRU, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, hab']
      refine ⟨Ev + Ev * C * (1 - Ev), ?_, ?_⟩
      · refine scalarSpanOfSubalgebra_cancel hd0 ?_
        have e2 : d • (Ev + Ev * C * (1 - Ev)) = d • Ev + a' * R * b' * V * (1 - Ev) := by
          rw [e1, smul_add, Matrix.smul_mul]
        rw [e2]
        refine Submodule.add_mem _ (Submodule.smul_mem _ d hE) ?_
        refine scalarSpanOfSubalgebra_mul (scalarSpanOfSubalgebra_mul ?_ hVm) (Submodule.sub_mem _ scalarSpanOfSubalgebra_one hE)
        rw [hR]
        exact hpoly _
      · calc Ev * V * Ev * (Ev + Ev * C * (1 - Ev)) = Ev * V * (Ev * Ev) + Ev * V * (Ev * Ev) * C * (1 - Ev) := by
              simp only [Matrix.mul_add, Matrix.mul_assoc]
          _ = Ev * V * Ev + Ev * V * Ev * C * (1 - Ev) := by rw [hidem]
          _ = Ev * V * Ev + Ev * V * (1 - Ev) := by rw [← hC]
          _ = Ev * V := by rw [Matrix.mul_sub, Matrix.mul_one]; abel
  obtain ⟨Q, hQ⟩ := scalarSpanOfSubalgebra_real t su hX
  exact ⟨Q, by rw [hQ, hXe]⟩

end ArtinAllFieldsProofs.PolynomialRealisedMatrices
