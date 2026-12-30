import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.MatrixHomotopy
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LimitComplexComparison
open ArtinGalois.Fam

theorem contract {R : Type} [CommRing R] (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Projective R (M i)] (D : ∀ i, M i →ₗ[R] M (i + 1)) (DD : ∀ i x, D (i + 1) (D i x) = 0)
    (n : ℕ) (bd : ∀ i, n ≤ i → ∀ x : M i, x = 0) (P : ∀ i, M i →ₗ[R] M i) (hP : ∀ i x, D i (P i x) = P (i + 1) (D i x))
    (hPP : ∀ i x, P i (P i x) = P i x) (h0 : ∀ x, D 0 x = 0 → P 0 x = x → x = 0)
    (hac : ∀ i (x : M (i + 1)), D (i + 1) x = 0 → P (i + 1) x = x → ∃ y, D i y = x) :
    ∃ s : ∀ i, M (i + 1) →ₗ[R] M i, (∀ x, s 0 (D 0 x) = P 0 x) ∧
      ∀ i x, D i (s i x) + s (i + 1) (D (i + 1) x) = P (i + 1) x := by
  have key : ∀ k i, n ≤ i + k → ∃ s : ∀ l, M (l + 1) →ₗ[R] M l, ∀ l, i ≤ l →
      (∀ x, D l (s l x) + s (l + 1) (D (l + 1) x) = P (l + 1) x) ∧ ∀ x, P l (s l x) = s l x := by
    intro k
    induction k with
    | zero =>
      intro i hi
      exact ⟨fun _ => 0, fun l hl => ⟨fun x => by rw [bd (l + 1) (by omega) x]; simp, fun x => by simp⟩⟩
    | succ k ih =>
      intro i hi
      obtain ⟨s, hs⟩ := ih (i + 1) (by omega)
      obtain ⟨e1, e2⟩ := hs (i + 1) le_rfl
      let φ : M (i + 1) →ₗ[R] M (i + 1) := P (i + 1) - s (i + 1) ∘ₗ D (i + 1)
      have hφP : ∀ x, P (i + 1) (φ x) = φ x := fun x => by simp [φ, hPP, e2]
      have hφD : ∀ x, D (i + 1) (φ x) = 0 := fun x => by
        have := e1 (D (i + 1) x)
        rw [DD, map_zero, add_zero] at this
        simp [φ, this, hP]
      have hmem : ∀ x, φ x ∈ LinearMap.range (D i) := fun x => hac i _ (hφD x) (hφP x)
      obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (D i).rangeRestrict (φ.codRestrict _ hmem)
        (D i).surjective_rangeRestrict
      have hσ' : ∀ x, D i (σ x) = φ x := fun x => congrArg Subtype.val (LinearMap.congr_fun hσ x)
      refine ⟨Function.update s i (P i ∘ₗ σ), fun l hl => ?_⟩
      rcases Nat.eq_or_lt_of_le hl with rfl | hlt
      · rw [Function.update_self, Function.update_of_ne (by omega)]
        refine ⟨fun x => ?_, fun x => hPP _ _⟩
        rw [LinearMap.comp_apply, hP, hσ', hφP]
        simp [φ]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hs l hlt
  obtain ⟨s, hs⟩ := key n 0 (by omega)
  refine ⟨s, fun x => ?_, fun i => (hs i (Nat.zero_le _)).1⟩
  obtain ⟨e1, e2⟩ := hs 0 le_rfl
  refine (sub_eq_zero.1 (h0 (P 0 x - s 0 (D 0 x)) ?_ ?_)).symm
  · have := e1 (D 0 x)
    rw [DD, map_zero, add_zero] at this
    simp [this, hP]
  · simp [hPP, e2]

section cone
variable {R : Type} [CommRing R] {a b : ℕ → ℕ}

abbrev sh (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => b i
def shiftedDifferential₂ (db : DifferentialFamily R b) : ∀ i, Matrix (Fin (b i)) (Fin (sh b i)) R
  | 0 => 0
  | i + 1 => db i
def esh (E : EndomorphismFamily R b) : EndomorphismFamily R (sh b)
  | 0 => 1
  | i + 1 => E i
abbrev MatrixComplexCone (R : Type) (a b : ℕ → ℕ) (i : ℕ) : Type := (Fin (a i) → R) × (Fin (sh b i) → R)
def coD (da : DifferentialFamily R a) (db : DifferentialFamily R b) (F : MatrixFamily R a b) (i : ℕ) : MatrixComplexCone R a b i →ₗ[R] MatrixComplexCone R a b (i + 1) :=
  LinearMap.prod (-((da i).mulVecLin ∘ₗ LinearMap.fst R _ _))
    ((F i).mulVecLin ∘ₗ LinearMap.fst R _ _ + (shiftedDifferential₂ db i).mulVecLin ∘ₗ LinearMap.snd R _ _)
def coP (E : EndomorphismFamily R b) (i : ℕ) : MatrixComplexCone R a b i →ₗ[R] MatrixComplexCone R a b i :=
  LinearMap.prod (LinearMap.fst R _ _) ((esh E i).mulVecLin ∘ₗ LinearMap.snd R _ _)

theorem coneDifferential_fst (da : DifferentialFamily R a) (db : DifferentialFamily R b) (F : MatrixFamily R a b) (i : ℕ) (x : MatrixComplexCone R a b i) :
    (coD da db F i x).1 = -(da i *ᵥ x.1) := rfl
theorem coneDifferential_snd (da : DifferentialFamily R a) (db : DifferentialFamily R b) (F : MatrixFamily R a b) (i : ℕ) (x : MatrixComplexCone R a b i) :
    (coD da db F i x).2 = (F i *ᵥ x.1 + shiftedDifferential₂ db i *ᵥ x.2 : Fin (b i) → R) := rfl
theorem shiftedDifferential_zero (db : DifferentialFamily R b) (v : Fin (sh b 0) → R) : shiftedDifferential₂ db 0 *ᵥ v = 0 := Matrix.zero_mulVec v
theorem shiftedDifferential_succ (db : DifferentialFamily R b) (i : ℕ) (v : Fin (b i) → R) : shiftedDifferential₂ db (i + 1) *ᵥ v = db i *ᵥ v := rfl
theorem coneProjection_fst (E : EndomorphismFamily R b) (i : ℕ) (x : MatrixComplexCone R a b i) : (coP E i x).1 = x.1 := rfl
theorem coneProjection_snd (E : EndomorphismFamily R b) (i : ℕ) (x : MatrixComplexCone R a b (i + 1)) :
    (coP E (i + 1) x).2 = (E i *ᵥ (x.2 : Fin (b i) → R) : Fin (b i) → R) := rfl

set_option maxHeartbeats 800000 in
theorem hinv {m0 : ℕ} (hb : ∀ i, m0 < i → a i = 0 ∧ b i = 0) {da : DifferentialFamily R a} {db : DifferentialFamily R b}
    (dda : ∀ i, da (i + 1) * da i = 0) (ddb : ∀ i, db (i + 1) * db i = 0) {F : MatrixFamily R a b} (hF : IsCM da db F)
    {E : EndomorphismFamily R b} (hE : IsCM db db E) (hEE : E * E = E) (hEF : cmp E F = F)
    (hinj : ∀ i, ∀ y ∈ Cy da i, F i *ᵥ y ∈ Bd db i → y ∈ Bd da i)
    (hsur : ∀ i, ∀ z ∈ Cy db i, E i *ᵥ z = z → ∃ y ∈ Cy da i, z - F i *ᵥ y ∈ Bd db i) :
    ∃ G : MatrixFamily R b a, IsCM db da G ∧ MatrixFamiliesHomotopic da da (cmp G F) (fun _ => 1) ∧ MatrixFamiliesHomotopic db db (cmp F G) E := by
  have DD : ∀ i (x : MatrixComplexCone R a b i), coD da db F (i + 1) (coD da db F i x) = 0 := by
    intro i x
    refine Prod.ext ?_ ?_
    · rw [coneDifferential_fst, coneDifferential_fst, Matrix.mulVec_neg, Matrix.mulVec_mulVec, dda i, Matrix.zero_mulVec, neg_zero, neg_zero]; rfl
    · rw [coneDifferential_snd, coneDifferential_fst, shiftedDifferential_succ, coneDifferential_snd, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hF i]
      cases i with
      | zero => rw [shiftedDifferential_zero, Matrix.mulVec_zero, add_zero, neg_add_cancel]; rfl
      | succ i => rw [shiftedDifferential_succ, Matrix.mulVec_mulVec _ _ (db i), ddb i, Matrix.zero_mulVec, add_zero, neg_add_cancel]; rfl
  have hP : ∀ i (x : MatrixComplexCone R a b i), coD da db F i (coP E i x) = coP E (i + 1) (coD da db F i x) := by
    intro i x
    refine Prod.ext ?_ ?_
    · rw [coneDifferential_fst, coneProjection_fst, coneProjection_fst, coneDifferential_fst]
    · rw [coneDifferential_snd, coneProjection_fst, coneProjection_snd, coneDifferential_snd, Matrix.mulVec_add, Matrix.mulVec_mulVec, show E i * F i = F i from congrFun hEF i]
      cases i with
      | zero => rw [shiftedDifferential_zero, shiftedDifferential_zero, Matrix.mulVec_zero]
      | succ i => rw [shiftedDifferential_succ, shiftedDifferential_succ, coneProjection_snd, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE i]
  have hPP : ∀ i (x : MatrixComplexCone R a b i), coP E i (coP E i x) = coP E i x := by
    intro i x
    refine Prod.ext rfl ?_
    cases i with
    | zero => exact funext fun r => r.elim0
    | succ i => rw [coneProjection_snd, coneProjection_snd, Matrix.mulVec_mulVec, show E i * E i = E i from congrFun hEE i]
  obtain ⟨s, s0, hs⟩ := contract (MatrixComplexCone R a b) (coD da db F) DD (m0 + 2) (fun i hi x => by
      obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
      · exact (Fin.cast (hb (i + 1) (by omega)).1 r).elim0
      · exact (Fin.cast (hb i (by omega)).2 r).elim0)
    (coP E) hP hPP
    (fun x hx _ => by
      have h1 : da 0 *ᵥ x.1 = 0 := by simpa [coD] using congrArg Prod.fst hx
      have h2 : F 0 *ᵥ x.1 = 0 := by simpa [coD, shiftedDifferential₂] using congrArg Prod.snd hx
      refine Prod.ext ?_ (funext fun r => r.elim0)
      exact (Submodule.mem_bot R).1 (hinj 0 x.1 h1 (by rw [h2]; exact zero_mem _)))
    (fun i x hx hx' => by
      obtain ⟨y, z⟩ := x
      have h1 : da (i + 1) *ᵥ y = 0 := by simpa [coD] using congrArg Prod.fst hx
      have h2 : F (i + 1) *ᵥ y + db i *ᵥ z = 0 := by simpa [coD, shiftedDifferential₂] using congrArg Prod.snd hx
      have h3 : E i *ᵥ z = z := by simpa [coP, esh] using congrArg Prod.snd hx'
      obtain ⟨y', hy'⟩ : y ∈ Bd da (i + 1) := hinj (i + 1) y h1
        ⟨-z, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg]; exact (eq_neg_of_add_eq_zero_left h2).symm⟩
      rw [Matrix.mulVecLin_apply] at hy'
      obtain ⟨y'', hy'', hw⟩ := hsur i (z + F i *ᵥ y')
        (by
          show db i *ᵥ (z + F i *ᵥ y') = 0
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hF i, ← Matrix.mulVec_mulVec, hy']
          exact (add_comm _ _).trans h2)
        (by rw [Matrix.mulVec_add, h3, Matrix.mulVec_mulVec, show E i * F i = F i from congrFun hEF i])
      have hcy : da i *ᵥ y'' = 0 := hy''
      have hfst : ∀ w, (coD da db F i (-y' + y'', w)).1 = y := fun w => by
        rw [coneDifferential_fst, Matrix.mulVec_add, Matrix.mulVec_neg, hcy, hy', add_zero, neg_neg]
      cases i with
      | zero =>
        refine ⟨(-y' + y'', 0), Prod.ext (hfst 0) ?_⟩
        have hw' := (Submodule.mem_bot R).1 hw
        rw [coneDifferential_snd, shiftedDifferential_zero, add_zero, Matrix.mulVec_add, Matrix.mulVec_neg, ← sub_eq_zero.1 hw']
        abel
      | succ i =>
        obtain ⟨w, hw⟩ := hw
        rw [Matrix.mulVecLin_apply] at hw
        refine ⟨(-y' + y'', w), Prod.ext (hfst w) ?_⟩
        rw [coneDifferential_snd, shiftedDifferential_succ, hw, Matrix.mulVec_add, Matrix.mulVec_neg]
        abel)
  let G : MatrixFamily R b a := fun i => LinearMap.toMatrix' (LinearMap.fst R _ _ ∘ₗ s i ∘ₗ LinearMap.inr R _ _)
  let ha : ∀ i, Matrix (Fin (a i)) (Fin (a (i + 1))) R := fun i =>
    LinearMap.toMatrix' (LinearMap.fst R _ _ ∘ₗ s i ∘ₗ LinearMap.inl R _ _)
  let hbb : ∀ i, Matrix (Fin (b i)) (Fin (b (i + 1))) R := fun i =>
    LinearMap.toMatrix' (LinearMap.snd R _ _ ∘ₗ s (i + 1) ∘ₗ LinearMap.inr R _ _)
  have gv : ∀ i v, G i *ᵥ v = (s i (0, v)).1 := fun i v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have av : ∀ i v, ha i *ᵥ v = (s i (v, 0)).1 := fun i v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have bv : ∀ i v, hbb i *ᵥ v = (s (i + 1) (0, v)).2 := fun i v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have sp : ∀ i p q, s i (p, q) = s i (p, 0) + s i (0, q) := fun i p q => by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨G, fun i => Matrix.ext_iff_mulVec.2 fun v => ?_, ⟨ha, Matrix.ext_iff_mulVec.2 fun v => ?_, fun i => Matrix.ext_iff_mulVec.2 fun v => ?_⟩,
    ⟨fun i => -hbb i, Matrix.ext_iff_mulVec.2 fun v => ?_, fun i => Matrix.ext_iff_mulVec.2 fun v => ?_⟩⟩
  · have h := congrArg Prod.fst (hs i (0, v))
    simp [coD, coP, shiftedDifferential₂, esh] at h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gv, gv]
    exact (neg_add_eq_zero.1 h)
  · have h := congrArg Prod.fst (s0 (v, 0))
    simp [coD, coP, shiftedDifferential₂] at h
    rw [sp, Prod.fst_add, ← av, ← gv, Matrix.mulVec_neg] at h
    simp only [cmp, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    conv_lhs => arg 2; rw [← h]
    abel
  · have h := congrArg Prod.fst (hs i (v, 0))
    simp [coD, coP, shiftedDifferential₂] at h
    rw [sp (i + 1), Prod.fst_add, ← av, ← av, ← gv, Matrix.mulVec_neg] at h
    simp only [cmp, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    conv_lhs => arg 2; rw [← h]
    abel
  · have h := congrArg Prod.snd (hs 0 (0, v))
    simp [coD, coP, shiftedDifferential₂, esh] at h
    rw [← bv, ← gv] at h
    simp only [cmp, Matrix.sub_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    conv_lhs => arg 2; rw [← h]
    abel
  · have h := congrArg Prod.snd (hs (i + 1) (0, v))
    simp [coD, coP, shiftedDifferential₂, esh] at h
    rw [← bv, ← bv, ← gv] at h
    simp only [cmp, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec]
    conv_lhs => arg 2; rw [← h]
    abel
end cone
end ArtinGaloisProofs.LimitComplexComparison
