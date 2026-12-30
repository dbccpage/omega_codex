import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.CyclesModuloBoundaries
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.PolynomialMatrices
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂

theorem strict_pow {R : Type*} [CommRing R] {m : ℕ} (N : Matrix (Fin m) (Fin m) R) (h : ∀ i j, j ≤ i → N i j = 0) : N ^ m = 0 := by
  have key : ∀ n : ℕ, ∀ i j : Fin m, j.1 < i.1 + n → (N ^ n) i j = 0 := by
    intro n
    induction n with
    | zero => intro i j hij; rw [pow_zero, Matrix.one_apply_ne]; intro e; subst e; omega
    | succ n ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l.1 < i.1 + n
      · rw [ih i l hl, zero_mul]
      · rw [h l j (by rw [Fin.le_iff_val_le_val]; omega), mul_zero]
  ext i j
  rw [key m i j (by have := j.2; omega), Matrix.zero_apply]

section Tri
variable {k O ι₀ : Type*} [Field k] [CommRing O] [Algebra k O] {h m : ℕ}
variable {v : ι₀ → Matrix (Fin h) (Fin h) O} {θ : ι₀ → O} {ζ : Fin m → k} {𝒯 : Set ι₀}
variable {v₀ : ι₀ → Matrix (Fin h) (Fin h) k} {θ₀ : ι₀ → k} {a : Matrix (Fin h) (Fin m) k} {b : Matrix (Fin m) (Fin h) k}

theorem tensorSpan_key (hv : ∀ ν, v ν = (v₀ ν).map (algebraMap k O)) (hθ : ∀ ν, θ ν = algebraMap k O (θ₀ ν))
    (tri : ∀ w : List ι₀, (∀ ν ∈ w, ν ∈ 𝒯) → ∀ i, ∀ j ≤ i, (b * (w.map v₀).prod * a) i j = if j = i then ζ i ^ w.length * (w.map θ₀).prod else 0)
    {d : ℕ} {x : Matrix (Fin h) (Fin h) O × O} (hx : x ∈ WordSpanOfDegree v θ ζ 𝒯 d) :
    ∀ i, ∀ j ≤ i, (b.map (algebraMap k O) * x.1 * a.map (algebraMap k O)) i j = if j = i then algebraMap k O (ζ i ^ d) * x.2 else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, hl, rfl⟩ := hx
    intro i j hij
    have h1 : (w.map v).prod = ((w.map v₀).prod).map (algebraMap k O) := by
      show _ = (algebraMap k O).mapMatrix _
      rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun ν _ => hv ν)
    have h2 : (w.map θ).prod = algebraMap k O (w.map θ₀).prod := by
      rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun ν _ => hθ ν)
    simp only
    rw [h1, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, tri w hw i j hij, hl, h2]
    split_ifs <;> simp
  | zero => intro i j _; simp
  | add x y _ _ hx hy =>
    intro i j hij
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hx i j hij, hy i j hij]
    split_ifs <;> ring
  | smul c x _ hx =>
    intro i j hij
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hx i j hij, smul_eq_mul]
    split_ifs <;> ring

end Tri

variable {p : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]
variable (t : Table p ι₀ ι k O) {π : A →+* O} {𝔟 : Ideal A} {f : k → A} {E : Cx A} {opE : ι → End E}

theorem faith_rel (faith : ∀ P, evalWords π t.v P = 0 → Null 𝔟 0 (mat (evalWords id opE P : End E)))
    {M : Matrix (Fin t.h) (Fin t.h) O} {x y : End E} (hx : IsPolynomiallyRealised π t.v opE M x) (hy : IsPolynomiallyRealised π t.v opE M y) {i : ℤ} {v : E.X i}
    (hv : v ∈ cyc E 𝔟 i) : app x i v - app y i v ∈ boundary₂ E 𝔟 i := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨Q, hQ, rfl⟩ := hy
  have h1 := wordPolyEval_add π t.v opE (P - Q) Q
  rw [sub_add_cancel] at h1
  have h0 : evalWords π t.v (P - Q) = 0 := by rw [← add_eq_right, ← h1.1, hP, hQ]
  have h2 := null_app (faith _ h0) (add_zero i) hv
  rw [mat_same] at h2
  rw [h1.2, app_add, add_sub_cancel_right]
  exact h2

theorem faith_zero (faith : ∀ P, evalWords π t.v P = 0 → Null 𝔟 0 (mat (evalWords id opE P : End E)))
    {x : End E} (hx : IsPolynomiallyRealised π t.v opE 0 x) {i : ℤ} {v : E.X i} (hv : v ∈ cyc E 𝔟 i) : app x i v ∈ boundary₂ E 𝔟 i := by
  simpa [app_zero] using faith_rel t faith hx IsPolynomiallyRealised.zero hv

theorem mem_wordSpanOfDegree_one_of_mem_own {m : ℕ} (ζ : Fin m → k) (𝒮 : Set ι₀) (h𝒮 : t.𝒯₀ ⊆ 𝒮) : ∀ ν ∈ t.own,
    (t.v ν, t.θ ν) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ 𝒮 1 := by
  intro ν hν
  refine Submodule.span_le.2 ?_ (t.span ν hν)
  rintro _ ⟨a, ha, rfl⟩
  exact Submodule.subset_span ⟨[a], by simpa using h𝒮 ha, by simp, by simp⟩

theorem wordPolyEval_eq_algebraMap {θ : ι₀ → O} {θ₀ : ι₀ → k} (hθ : ∀ ν, θ ν = algebraMap k O (θ₀ ν)) (e : List ι₀ →₀ k) :
    evalWords id θ e = algebraMap k O (evalWords id θ₀ e) := by
  simp only [evalWords, Finsupp.sum, map_sum, id]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Algebra.smul_def, smul_eq_mul, map_mul, map_list_prod, List.map_map]
  congr 2
  exact List.map_congr_left fun ν _ => hθ ν

theorem idem_mat : evalWords id (t.v ∘ t.lift) t.e * evalWords id (t.v ∘ t.lift) t.e = evalWords id (t.v ∘ t.lift) t.e := by
  obtain ⟨m, a, b, ζ, hab, hba, -, -⟩ := t.idem.tri
  have hv : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  rw [wordPolyEval_map_algebraMap hv, ← hab, ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc b, hba, Matrix.one_mul]

theorem re_z (sec : ∀ c, π (f c) = algebraMap k O c) : IsPolynomiallyRealised π t.v opE (t.z id t.v) (t.z f opE) :=
  (((IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e).mul (IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e₀)).mul ((IsPolynomiallyRealised.evalLinear_realised sec t.ℓ).pow _)).mul (IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e)

theorem unip_mat {u : A} (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1) :
    ∃ m : ℕ, evalWords id (t.v ∘ t.lift) t.e * (π u • t.z id t.v - 1) ^ m = 0 := by
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := t.idem.tri
  have hv : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  have hθ : ∀ ν, (t.θ ∘ t.lift) ν = algebraMap k O (t.θ₀ ν) := fun ν => (t.const ν).2
  set a' := a.map (algebraMap k O)
  set b' := b.map (algebraMap k O)
  have hab' : a' * b' = evalWords id (t.v ∘ t.lift) t.e := by rw [← Matrix.map_mul, hab]; exact (wordPolyEval_map_algebraMap hv _).symm
  have hba' : b' * a' = 1 := by rw [← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
  set X := evalWords id (t.v ∘ t.lift) t.e₀ * evalLetters id t.v t.ℓ ^ (p - 1)
  have hl : (evalLetters id t.v t.ℓ, evalLetters id t.θ t.ℓ) ∈ WordSpanOfDegree (t.v ∘ t.lift) (t.θ ∘ t.lift) ζ t.𝒯 1 := by
    have h1 : (evalLetters id t.v t.ℓ, evalLetters id t.θ t.ℓ) = ∑ ν ∈ t.ℓ.support, algebraMap k O (t.ℓ ν) • (t.v ν, t.θ ν) := by
      ext <;> simp [evalLetters, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, algebraMap_smul, Matrix.sum_apply]
    rw [h1]
    exact Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ (mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯 (fun a ha => (t.le ha).1) ν (t.support_subset₂ hν))
  have h0 := tensorSpan_evp (v := t.v ∘ t.lift) (θ := t.θ ∘ t.lift) hζ (e := t.e₀) (𝒯 := t.𝒯) fun w hw =>
    ⟨(t.idem₀.even w hw).1, fun ν hν => (t.le ((t.idem₀.even w hw).2 ν hν)).1⟩
  have hx := tensorSpan_mul h0 (tensorSpan_pow hl (p - 1))
  have key := tensorSpan_key hv hθ htri hx
  set U := b' * X * a'
  have hN : ∀ i j, j ≤ i → (π u • U - 1) i j = 0 := by
    intro i j hij
    have k1 := key i j hij
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.pow_fst, Prod.pow_snd] at k1
    rw [Matrix.sub_apply, Matrix.smul_apply]
    change π u • (b' * X * a') i j - _ = 0
    rw [k1]
    rcases eq_or_ne j i with rfl | hne
    · rw [if_pos rfl, Matrix.one_apply_eq, zero_add, one_mul, show ζ j ^ (p - 1) = 1 from congrFun hζ j, map_one, one_mul,
        wordPolyEval_eq_algebraMap hθ, t.idem₀.one, map_one, one_mul, smul_eq_mul, hu, sub_self]
    · rw [if_neg hne, Matrix.one_apply_ne (Ne.symm hne), smul_zero, sub_zero]
  have hz : t.z id t.v = a' * b' * X * (a' * b') := by
    rw [hab']; simp only [Table.z, X, Matrix.mul_assoc]
  have ind : ∀ n : ℕ, a' * b' * (π u • t.z id t.v - 1) ^ n = a' * (π u • U - 1) ^ n * b' := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ, hz]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, U,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc b' a', hba', Matrix.one_mul]
  refine ⟨m, ?_⟩
  rw [← hab', ind, strict_pow _ hN, Matrix.mul_zero, Matrix.zero_mul]

theorem idem_E (sec : ∀ c, π (f c) = algebraMap k O c) (faith : ∀ P, evalWords π t.v P = 0 → Null 𝔟 0 (mat (evalWords id opE P : End E)))
    {i : ℤ} {v : E.X i} (hv : v ∈ cyc E 𝔟 i) :
    app (evalWords f (opE ∘ t.lift) t.e * evalWords f (opE ∘ t.lift) t.e) i v - app (evalWords f (opE ∘ t.lift) t.e) i v ∈ boundary₂ E 𝔟 i := by
  have r1 := (IsPolynomiallyRealised.evalWordPoly_realised (π := π) (v := t.v) (E := opE) sec t.lift t.e)
  have r2 := r1.mul r1
  rw [idem_mat] at r2
  exact faith_rel t faith r2 r1 hv

theorem isPolynomiallyRealised_smul_sub_one (sec : ∀ c, π (f c) = algebraMap k O c) (u : A) :
    IsPolynomiallyRealised π t.v opE (π u • t.z id t.v - 1) (u • t.z f opE - 1) := by
  have h := (IsPolynomiallyRealised.smul u (re_z t (opE := opE) sec)).add (IsPolynomiallyRealised.smul (-1) (IsPolynomiallyRealised.one (π := π) (v := t.v) (E := opE)))
  simpa [map_neg, map_one, neg_smul, one_smul, ← sub_eq_add_neg] using h

theorem unip_E (sec : ∀ c, π (f c) = algebraMap k O c) (faith : ∀ P, evalWords π t.v P = 0 → Null 𝔟 0 (mat (evalWords id opE P : End E)))
    {u : A} (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1) :
    ∃ m : ℕ, ∀ i, ∀ v ∈ cyc E 𝔟 i, app (evalWords f (opE ∘ t.lift) t.e * (u • t.z f opE - 1) ^ m) i v ∈ boundary₂ E 𝔟 i := by
  obtain ⟨m, hm⟩ := unip_mat t hu
  refine ⟨m, fun i v hv => faith_zero t faith ?_ hv⟩
  have h := (IsPolynomiallyRealised.evalWordPoly_realised (π := π) (v := t.v) (E := opE) sec t.lift t.e).mul ((isPolynomiallyRealised_smul_sub_one t sec u).pow m)
  rwa [hm] at h

end ArtinAllFieldsProofs.PolynomialRealisedMatrices
