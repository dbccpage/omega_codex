import Gln.ArtinConjecture.GaloisFields.Families.RankConstancy.Statement
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankAlongLimit
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}
variable {K K' : Type} [Field K] [Field K'] (e : K ≃+* K')

theorem rankAtPoint_comp (ι : K →+* K') (y : bT D c →+* K) (rk : ℕ → ℕ) : rankAtPoint (ι.comp y) rk = rankAtPoint y rk := by
  have h : ∀ r, (ι.comp y) (ind {n | rk n = r}) = 1 ↔ y (ind {n | rk n = r}) = 1 := fun r =>
    map_eq_one_iff ι ι.injective
  unfold rankAtPoint
  by_cases hx : ∃ r, y (ind {n | rk n = r}) = 1
  · have hx' : ∃ r, (ι.comp y) (ind {n | rk n = r}) = 1 := let ⟨r, hr⟩ := hx; ⟨r, (h r).2 hr⟩
    rw [dif_pos hx, dif_pos hx']
    exact le_antisymm (Nat.find_min' _ ((h _).2 (Nat.find_spec hx))) (Nat.find_min' _ ((h _).1 (Nat.find_spec hx')))
  · have hx' : ¬ ∃ r, (ι.comp y) (ind {n | rk n = r}) = 1 := fun ⟨r, hr⟩ => hx ⟨r, (h r).1 hr⟩
    rw [dif_neg hx, dif_neg hx']

def cv {a a' : ℕ} (h : a' = a) (x : Fin a → K) : Fin a' → K' := fun i => e (x (Fin.cast h i))

def cm {a a' b b' : ℕ} (ha : a' = a) (hb : b' = b) (N : Matrix (Fin a) (Fin b) K) : Matrix (Fin a') (Fin b') K' :=
  fun i j => e (N (Fin.cast ha i) (Fin.cast hb j))

theorem cm_mulVec {a a' b b' : ℕ} (ha : a' = a) (hb : b' = b) (N : Matrix (Fin a) (Fin b) K) (x : Fin b → K) :
    cm e ha hb N *ᵥ cv e hb x = cv e ha (N *ᵥ x) := by
  funext i
  simp only [cm, cv, mulVec, dotProduct, map_sum, map_mul]
  exact Fintype.sum_equiv (finCongr hb) _ _ (fun j => rfl)

theorem transportVector_add₂ {a a' : ℕ} (h : a' = a) (x x' : Fin a → K) : cv e h (x + x') = cv e h x + cv e h x' := by
  funext i; simp [cv]

theorem transportVector_sub {a a' : ℕ} (h : a' = a) (x x' : Fin a → K) : cv e h (x - x') = cv e h x - cv e h x' := by
  funext i; simp [cv]

theorem transportVector_smul₂ {a a' : ℕ} (h : a' = a) (k : K) (x : Fin a → K) : cv e h (k • x) = e k • cv e h x := by
  funext i; simp [cv]

theorem transportVector_zero {a a' : ℕ} (h : a' = a) : cv e h (0 : Fin a → K) = 0 := by
  funext i; simp [cv]

theorem cv_symm_apply_apply {a a' : ℕ} (h : a' = a) (x : Fin a → K) : cv e.symm h.symm (cv e h x) = x := by
  funext i; simp [cv]

theorem cv_apply_symm_apply {a a' : ℕ} (h : a' = a) (v : Fin a' → K') : cv e h (cv e.symm h.symm v) = v := by
  funext i; simp [cv]

theorem transportVector_inj {a a' : ℕ} (h : a' = a) {x x' : Fin a → K} : cv e h x = cv e h x' ↔ x = x' :=
  ⟨fun hx => by rw [← cv_symm_apply_apply e h x, hx, cv_symm_apply_apply], fun hx => hx ▸ rfl⟩

theorem cv_eq_zero_iff {a a' : ℕ} (h : a' = a) {x : Fin a → K} : cv e h x = 0 ↔ x = 0 := by
  rw [← transportVector_zero e h, transportVector_inj]

theorem cm_symm_cm {a a' b b' : ℕ} (ha : a' = a) (hb : b' = b) (N : Matrix (Fin a) (Fin b) K) :
    cm e.symm ha.symm hb.symm (cm e ha hb N) = N := by
  funext i j; simp [cm]

theorem cm_cm_symm {a a' b b' : ℕ} (ha : a' = a) (hb : b' = b) (N : Matrix (Fin a') (Fin b') K') :
    cm e ha hb (cm e.symm ha.symm hb.symm N) = N := by
  funext i j; simp [cm]

theorem cm_pow_mulVec {a a' : ℕ} (h : a' = a) (N : Matrix (Fin a) (Fin a) K) (k : ℕ) (x : Fin a → K) :
    (cm e h h N) ^ k *ᵥ cv e h x = cv e h (N ^ k *ᵥ x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ih, cm_mulVec, mulVec_mulVec]

section pt
variable (y : bT D c →+* K)

theorem hr (rk : ℕ → ℕ) : rankAtPoint ((e : K →+* K').comp y) rk = rankAtPoint y rk := rankAtPoint_comp _ y rk

theorem matY_comp {R R' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (R' n)) (Fin (R n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint ((e : K →+* K').comp y) M = cm e (hr e y R') (hr e y R) (matrixFamilyAtPoint y M) := rfl

variable (rk : ℕ → ℕ → ℕ) (d : ∀ n i, Matrix (Fin (rk n (i + 1))) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n))

theorem cv_mem_Zy_iff (i : ℕ) (x : Fin (rankAtPoint y fun n => rk n i) → K) :
    cv e (hr e y _) x ∈ CyclesAtPoint₂ ((e : K →+* K').comp y) rk d i ↔ x ∈ CyclesAtPoint₂ y rk d i := by
  simp only [CyclesAtPoint₂, LinearMap.mem_ker, mulVecLin_apply, matY_comp, cm_mulVec, cv_eq_zero_iff]

theorem mem_By (i : ℕ) (x : Fin (rankAtPoint y fun n => rk n i) → K) :
    cv e (hr e y _) x ∈ BoundariesAtPoint₂ ((e : K →+* K').comp y) rk d i ↔ x ∈ BoundariesAtPoint₂ y rk d i := by
  cases i with
  | zero => simp only [BoundariesAtPoint₂, Submodule.mem_bot, cv_eq_zero_iff]
  | succ i =>
    simp only [BoundariesAtPoint₂, LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨cv e.symm (hr e y (fun n => rk n i)).symm z, ?_⟩
      rw [← transportVector_inj e (hr e y (fun n => rk n (i + 1))), ← cm_mulVec e _ (hr e y (fun n => rk n i)), ← matY_comp,
        cv_apply_symm_apply, hz]
    · rintro ⟨z, hz⟩
      exact ⟨cv e (hr e y _) z, by rw [matY_comp e y, cm_mulVec, hz]⟩

theorem sub_comp (i : ℕ) (M : ∀ n, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n)) (t : bT D c) :
    (matrixFamilyAtPoint ((e : K →+* K').comp y) M - ((e : K →+* K').comp y) t • (1 : Matrix _ _ K')) =
      cm e (hr e y _) (hr e y _) (matrixFamilyAtPoint y M - y t • (1 : Matrix _ _ K)) := by
  funext a b
  by_cases hab : a = b
  · subst hab; simp [matY_comp, cm]
  · have : Fin.cast (hr e y (fun n => rk n i)) a ≠ Fin.cast (hr e y (fun n => rk n i)) b :=
      fun h => hab (Fin.cast_injective _ h)
    simp [matY_comp, cm, hab, this]

variable (op : ∀ n, AbstractLevelHeckeAlgebra D c n → ∀ i, Matrix (Fin (rk n i)) (Fin (rk n i)) (LevelWeightDiamondAlgebra D c n))

theorem cv_mem_GEy_iff (i : ℕ) (x : Fin (rankAtPoint y fun n => rk n i) → K) :
    cv e (hr e y _) x ∈ GEy ((e : K →+* K').comp y) rk d op i ↔ x ∈ GEy y rk d op i := by
  simp only [GEy, Set.mem_ofPred_eq, cv_mem_Zy_iff, sub_comp, cm_pow_mulVec, mem_By]

theorem mem_iff {i : ℕ} (P : Set (Fin (rankAtPoint y fun n => rk n i) → K))
    (P' : Set (Fin (rankAtPoint ((e : K →+* K').comp y) fun n => rk n i) → K'))
    (hP : ∀ x, cv e (hr e y _) x ∈ P' ↔ x ∈ P) (v : Fin (rankAtPoint ((e : K →+* K').comp y) fun n => rk n i) → K') :
    v ∈ P' ↔ cv e.symm (hr e y _).symm v ∈ P := by
  rw [← hP, cv_apply_symm_apply]

end pt

variable (C : Cx D c H) (y : bT D c →+* K)

theorem occ_comp_equiv_iff (i : ℕ) : C.OccursInDegree i ((e : K →+* K').comp y) ↔ C.OccursInDegree i y := by
  constructor
  · rintro ⟨x, hx, hb⟩
    refine ⟨cv e.symm (hr e y _).symm x, ?_, ?_⟩
    · exact (mem_iff e y C.rk _ _ (cv_mem_GEy_iff e y C.rk C.d C.opT i) x).1 hx
    · exact fun h => hb ((mem_iff e y C.rk _ _ (mem_By e y C.rk C.d i) x).2 h)
  · rintro ⟨x, hx, hb⟩
    exact ⟨cv e (hr e y _) x, (cv_mem_GEy_iff e y C.rk C.d C.opT i x).2 hx, fun h => hb ((mem_By e y C.rk C.d i x).1 h)⟩

theorem simple_comp (β : ℕ) (hs : C.Simple β ((e : K →+* K').comp y)) : C.Simple β y := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨fun i hi => (occ_comp_equiv_iff e C y i).not.1 (h1 i hi), (occ_comp_equiv_iff e C y β).1 h2, fun f hfG hfB => ?_⟩
  have hq := hr e y (fun n => C.rk n β)
  let f' : Module.End K' (Fin (rankAtPoint ((e : K →+* K').comp y) fun n => C.rk n β) → K') :=
    { toFun := fun v => cv e hq (f (cv e.symm hq.symm v))
      map_add' := fun v w => by simp only [transportVector_add₂, map_add]
      map_smul' := fun a v => by
        simp only [transportVector_smul₂, map_smul, RingHom.id_apply, RingEquiv.apply_symm_apply] }
  have hf' : ∀ x, f' (cv e hq x) = cv e hq (f x) := fun x => by
    show cv e hq (f (cv e.symm hq.symm (cv e hq x))) = _
    rw [cv_symm_apply_apply]
  have key : ∀ v, f' v = cv e hq (f (cv e.symm hq.symm v)) := fun v => rfl
  obtain ⟨m', hm', hmx⟩ := h3 f'
    (fun v hv => by
      rw [key]
      exact (cv_mem_GEy_iff e y C.rk C.d C.opT β _).2 (hfG _ ((cv_mem_GEy_iff e y C.rk C.d C.opT β _).1 (by rwa [cv_apply_symm_apply]))))
    (fun v hv => by
      rw [key]
      exact (mem_By e y C.rk C.d β _).2 (hfB _ ((mem_By e y C.rk C.d β _).1 (by rwa [cv_apply_symm_apply]))))
  have hspan : ∀ z ∈ Submodule.span K' (Set.range fun h => C.hY ((e : K →+* K').comp y) h β),
      cm e.symm hq.symm hq.symm z ∈ Submodule.span K (Set.range fun h => C.hY y h β) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨h, rfl⟩ := hz
      apply Submodule.subset_span
      refine ⟨h, ?_⟩
      show C.hY y h β = cm e.symm hq.symm hq.symm (cm e hq hq (C.hY y h β))
      rw [cm_symm_cm]
    | zero =>
      have : cm e.symm hq.symm hq.symm (0 : Matrix (Fin (rankAtPoint ((e : K →+* K').comp y) fun n => C.rk n β))
          (Fin (rankAtPoint ((e : K →+* K').comp y) fun n => C.rk n β)) K') = 0 := by funext a b; simp [cm]
      rw [this]; exact Submodule.zero_mem _
    | add z w _ _ hz hw =>
      have : cm e.symm hq.symm hq.symm (z + w) = cm e.symm hq.symm hq.symm z + cm e.symm hq.symm hq.symm w := by
        funext a b; simp [cm]
      rw [this]; exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      have : cm e.symm hq.symm hq.symm (a • z) = e.symm a • cm e.symm hq.symm hq.symm z := by
        funext a b; simp [cm]
      rw [this]; exact Submodule.smul_mem _ _ hz
  refine ⟨cm e.symm hq.symm hq.symm m', hspan m' hm', fun x hx => ?_⟩
  have := hmx (cv e hq x) ((cv_mem_GEy_iff e y C.rk C.d C.opT β x).2 hx)
  rw [hf', ← cm_cm_symm e hq hq m', cm_mulVec, ← transportVector_sub, mem_By] at this
  exact this

end ArtinGaloisProofs.RankAlongLimit
