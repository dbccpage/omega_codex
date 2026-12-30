import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Subobjects.SumIntersectionRanks

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits RamanujanBound ZeroObject Filter Topology

section

variable {D D' : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] [Category D'] [Preadditive D'] [HasZeroObject D']
  [HasBinaryBiproducts D'] {X Y A B A' B' : D}

def pow (X : D) : ℕ → D
  | 0 => 0
  | n + 1 => pow X n ⊞ X

def powAdd (X : D) (m : ℕ) : ∀ n, pow X m ⊞ pow X n ≅ pow X (m + n)
  | 0 => (isoBiprodZero (isZero_zero D)).symm
  | n + 1 => (biprod.associator ..).symm ≪≫ biprod.mapIso (powAdd X m n) (.refl _)

def powMul {m : ℕ} (e : Y ≅ pow X m) : ∀ n, pow Y n ≅ pow X (m * n)
  | 0 => .refl _
  | n + 1 => biprod.mapIso (powMul e n) e ≪≫ powAdd ..

def powMap (T : D ⥤ D') [T.Additive] (X : D) : ∀ n, T.obj (pow X n) ≅ pow (T.obj X) n
  | 0 => T.mapZeroObject
  | n + 1 => have := preservesBinaryBiproducts_of_preservesBiproducts T; T.mapBiprod .. ≪≫ biprod.mapIso (powMap T X n) (.refl _)

abbrev block (x : A ⟶ B) (y : A ⟶ B') (x' : A' ⟶ B') : A ⊞ A' ⟶ B ⊞ B' := biprod.desc (biprod.lift x y) (x' ≫ biprod.inr)

end

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {X Y A B A' B' N N' : D} {μ : D → ℝ} {F : RankFn D} {e s : ℝ} {K K' : ℕ}

theorem pow_le (z : μ 0 = 0) (h : ∀ A B, μ (A ⊞ B) ≤ μ A + μ B) (X : D) : ∀ n, μ (pow X n) ≤ n * μ X
  | 0 => by simp [pow, z]
  | n + 1 => (h ..).trans (by push_cast; linarith [pow_le z h X n])

theorem norm_pow (h : IsNorm μ) (X : D) (n) : μ (pow X n) ≤ n * μ X := pow_le (h.zero (isZero_zero D)) (fun A B => h.le_add (.biprod A B)) X n

theorem dim_pow (F : RankFn D) (X : D) : ∀ n, F.dim (pow X n) = n * F.dim X
  | 0 => by simpa [pow] using F.dim_zero (isZero_zero D)
  | n + 1 => by rw [pow, F.dim_biprod, dim_pow F X n]; push_cast; ring

theorem exists_component (F : RankFn D) : ∀ n (f : N ⟶ pow X n), ∃ p : _ ⟶ X, F.r f ≤ n * F.r (f ≫ p)
  | 0, f => ⟨0, by simpa [dim_pow] using F.le_tgt f⟩
  | n + 1, (f : N ⟶ pow X n ⊞ X) => show ∃ p : pow X n ⊞ X ⟶ X, F.r f ≤ (n + 1 : ℕ) * F.r (f ≫ p) by
    obtain ⟨p, h⟩ := exists_component F n (f ≫ biprod.fst)
    have l := (F.add_le ((f ≫ biprod.fst) ≫ biprod.inl) ((f ≫ biprod.snd) ≫ biprod.inr)).trans (add_le_add (F.left ..) (F.left ..))
    simp only [Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id] at l h
    push_cast
    obtain k | k := le_total (F.r (f ≫ biprod.snd)) (F.r (f ≫ biprod.fst ≫ p))
    exacts [⟨biprod.fst ≫ p, by linarith⟩, ⟨biprod.snd, by linarith [mul_le_mul_of_nonneg_left k n.cast_nonneg]⟩]

variable (F e) in
structure Tight where
  P {A B : D} : (A ⟶ B) → ℕ → Prop
  zero : P (0 : (0 : D) ⟶ 0) 0
  block {A B A' B' : D} {x : A ⟶ B} {x' : A' ⟶ B'} {K K' : ℕ} (y : A ⟶ B') : P x K → P x' K' → P (block x y x') (K + K') ∧ F.r (block x y x') ≤ F.r x + F.r x' + (K + K') * e

def Tight.FactorsThroughTightKernel (t : Tight F e) (μ : D → ℝ) (s : ℝ) (K : ℕ) (v : N ⟶ Y) : Prop :=
  μ N ≤ K * s ∧ ∃ (A B : D) (x : A ⟶ B) (k : N ⟶ A) (p : _), t.P x K ∧ k ≫ x = 0 ∧ k ≫ p = v

namespace Tight.FactorsThroughTightKernel

variable {t : Tight F e} {v : N ⟶ Y} (norm : IsNorm μ)

theorem comp (h : t.FactorsThroughTightKernel μ s K v) (f : Y ⟶ X) : t.FactorsThroughTightKernel μ s K (v ≫ f) :=
  let ⟨l, _, _, x, k, p, a, b, c⟩ := h; ⟨l, _, _, x, k, p ≫ f, a, b, by simp [← c]⟩

include norm

theorem zero : t.FactorsThroughTightKernel μ s 0 (0 : 0 ⟶ Y) := ⟨by simp [norm.zero (isZero_zero D)], _, _, _, 0, 0, t.zero, by simp, by simp⟩

theorem desc {v' : N' ⟶ Y} : t.FactorsThroughTightKernel μ s K v → t.FactorsThroughTightKernel μ s K' v' → t.FactorsThroughTightKernel μ s (K + K') (biprod.desc v v')
  | ⟨l, _, _, _, k, p, a, b, c⟩, ⟨l', _, _, _, k', p', a', b', c'⟩ => ⟨by push_cast; linarith [norm.le_add (.biprod N N')], _, _, _, biprod.map k k',
    biprod.desc p p', (t.block 0 a a').1, by ext <;> simp [b, b'], by ext <;> simpa⟩

theorem span (h : t.FactorsThroughTightKernel μ s K v) : ∀ k (y : Fin k → (Y ⟶ X)), ∃ (M : D) (w : M ⟶ X), t.FactorsThroughTightKernel μ s (K * k) w ∧ ∀ i, ∃ u, u ≫ w = v ≫ y i
  | 0, _ => ⟨_, _, zero norm, by simp⟩
  | k + 1, y => let ⟨_, _, c, e⟩ := span h k (y ·.succ)
    ⟨_, _, c.desc norm (h.comp (y 0)), Fin.cases ⟨biprod.inr, by simp⟩ fun i => let ⟨u, e⟩ := e i; ⟨u ≫ biprod.inl, by simpa⟩⟩

theorem power (h : t.FactorsThroughTightKernel μ s K v) : ∀ b, ∃ (M : D) (w : M ⟶ pow Y b), t.FactorsThroughTightKernel μ s (K * b) w ∧ b * F.r v ≤ F.r w
  | 0 => ⟨_, _, zero norm, by simp⟩
  | b + 1 => show ∃ (M : D) (w : M ⟶ pow Y b ⊞ Y), t.FactorsThroughTightKernel μ s (K * b + K) w ∧ (b + 1 : ℕ) * F.r v ≤ F.r w by
    obtain ⟨_, w, c, l⟩ := power h b
    refine ⟨_, _, (c.comp biprod.inl).desc norm (h.comp biprod.inr), ?_⟩
    have := F.frobenius biprod.inl (biprod.desc (w ≫ biprod.inl) (v ≫ biprod.inr)) biprod.snd
    have x : F.r w ≤ F.r (w ≫ (biprod.inl : _ ⟶ _ ⊞ Y)) := F.le_of_left biprod.fst
    have y : F.r v ≤ F.r (biprod.desc (w ≫ biprod.inl) (v ≫ biprod.inr) ≫ biprod.snd) := F.le_of_right biprod.inr
    simp at this; push_cast; linarith

theorem pull (h : t.FactorsThroughTightKernel μ s K v) {x : X ⟶ Y} (tight : t.P x 1) (size : μ X + μ Y ≤ s) :
    ∃ (M : D) (w : M ⟶ X), t.FactorsThroughTightKernel μ s (K + 1) w ∧ F.dim X - F.r x + F.r v - (K + 1) * e ≤ F.r w := by
  obtain ⟨l, A, B, y, k, p, a, b, rfl⟩ := h
  obtain ⟨M, m, T⟩ := IsTri.cocone (biprod.desc (k ≫ p) x)
  obtain ⟨P, le⟩ := t.block p a tight
  have e : biprod.map k (𝟙 X) ≫ Regular.block y p x = biprod.desc (k ≫ p) x ≫ biprod.inr := by ext <;> simp [b]
  refine ⟨M, m ≫ biprod.snd, ⟨by push_cast; linarith [norm.le₁ T.isExt, norm.le_add (.biprod N X)], _, _, _, m ≫ biprod.map k (𝟙 X), biprod.snd, P,
    by rw [Category.assoc, e, T.zero_assoc, zero_comp], by simp⟩, ?_⟩
  have h₁ := F.frobenius (biprod.map k (𝟙 X)) (Regular.block y p x) biprod.fst
  rw [reassoc_of% e, e, biprod.inr_fst, comp_zero, F.zero] at h₁
  have h₂ : F.r y ≤ F.r (Regular.block y p x ≫ biprod.fst) := F.le_of_right biprod.inl
  have h₃ : F.r (biprod.desc (k ≫ p) x) ≤ F.r (biprod.desc (k ≫ p) x ≫ (biprod.inr : _ ⟶ B ⊞ Y)) := F.le_of_left biprod.snd
  have h₄ := F.frobenius biprod.inl (biprod.lift (biprod.desc (k ≫ p) x) biprod.snd) biprod.snd
  have h₅ : F.r (k ≫ p) ≤ F.r (biprod.inl ≫ biprod.lift (biprod.desc (k ≫ p) x) biprod.snd) := F.le_of_left biprod.fst
  have h₆ : F.r (𝟙 X) ≤ F.r (biprod.snd : N ⊞ X ⟶ X) := F.le_of_right biprod.inr
  rw [F.lift T] at h₄; simp at h₄ h₆ le; linarith

end Tight.FactorsThroughTightKernel

theorem exists_tight {ι : Type*} [Fintype ι] (F : ι → RankFn D) (X Y : D) (pos : 0 < e) : ∃ n > 0, ∀ {A B} (_ : A ≅ pow X n) (_ : B ≅ pow Y n),
    ∃ x : A ⟶ B, ∀ i, ∃ t : Tight (F i) (n * e), t.P x 1 := by
  let S := {ρ : ℝ | 0 ≤ ρ ∧ ∀ n (x : pow X n ⟶ pow Y n), ∑ i, (F i).r x ≤ n * ρ}
  have bdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  have mem : sInf S ∈ S := IsClosed.csInf_mem (by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)))
    ⟨∑ i, (F i).dim X, Finset.sum_nonneg (by simp), fun n x => by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => dim_pow (F i) X n ▸ (F i).le_src x⟩ bdd
  obtain ⟨n, n0, x, big⟩ : ∃ n > 0, ∃ x : pow X n ⟶ pow Y n, n * (sInf S - e) ≤ ∑ i, (F i).r x := by
    by_contra! h
    refine (sub_lt_self _ pos).not_ge (csInf_le bdd ⟨by simpa using (h 1 one_pos 0).le, fun n x => ?_⟩)
    obtain rfl | p := n.eq_zero_or_pos
    exacts [by simpa using mem.2 0 x, (h n p x).le]
  refine ⟨n, n0, fun a b => ⟨a.hom ≫ x ≫ b.inv, fun i => ⟨⟨fun {A B} x K => ∃ (m : ℕ) (_ : A ≅ pow X m) (_ : B ≅ pow Y m),
    m * sInf S - K * (n * e) ≤ ∑ i, (F i).r x, ⟨0, .refl _, .refl _, by simp⟩, ?_⟩, n, a, b, by simp; linarith⟩⟩⟩
  rintro A B A' B' x x' K K' y ⟨m, a, b, l⟩ ⟨m', a', b', l'⟩
  have le (i) : 0 ≤ (F i).r (block x y x') - ((F i).r x + (F i).r x') := by
    have := (F i).frobenius biprod.inr (block x y x') biprod.fst
    have u : (F i).r x' ≤ (F i).r (x' ≫ (biprod.inr : _ ⟶ B ⊞ B')) := (F i).le_of_left biprod.snd
    have v : (F i).r x ≤ (F i).r (block x y x' ≫ biprod.fst) := (F i).le_of_right biprod.inl
    simp at this; linarith
  have h := Finset.single_le_sum (fun i _ => le i) (Finset.mem_univ i)
  have u := biprod.mapIso a a' ≪≫ powAdd X m m'; have v := biprod.mapIso b b' ≪≫ powAdd Y m m'
  have top := mem.2 _ (u.inv ≫ block x y x' ≫ v.hom)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, RankFn.iso_comp, RankFn.comp_iso, Nat.cast_add] at h top
  exact ⟨⟨_, u, v, by push_cast; linarith [le i]⟩, by linarith⟩

def Grows (F : RankFn D) (μ : D → ℝ) (T : D ⥤ D) : Prop :=
  ∀ δ > 0, ∃ k, ∀ ⦃N X⦄ (g : N ⟶ X), ∃ (y : Fin k → (X ⟶ T.obj X)) (M : D) (f : M ⟶ X),
    F.r g ≤ F.r f + δ * μ N ∧ F.r (T.map f) ≤ F.r (biproduct.desc (g ≫ y ·))

theorem exists_generic {ι : Type*} [Fintype ι] {F : ι → RankFn D} (norm : IsNorm μ) {T : D ⥤ D} [T.Additive] (grows : ∀ i, Grows (F i) μ T) (X : D)
    (a b : ℕ) {ε : ℝ} (pos : 0 < ε) : ∃ n > 0, ∃ x : pow (pow X n) a ⟶ pow (T.obj (pow X n)) b, ∀ i v,
      (∀ ⦃N⦄ (g : N ⟶ pow X n), a * (F i).r g ≤ b * (F i).r (T.map g) + v) → a * (F i).dim (pow X n) - (F i).r x ≤ v + n * ε := by
  let s := a * μ X + b * μ (T.obj X)
  have wong (i) (j : ℕ) : ∃ (K : ℕ) (c : ℝ), ∀ e (t : Tight (F i) e) n (x : pow (pow X n) a ⟶ pow (T.obj (pow X n)) b) v, t.P x 1 →
      (∀ ⦃N⦄ (g : N ⟶ pow X n), a * (F i).r g ≤ b * (F i).r (T.map g) + v) → ∃ (N : D) (g : N ⟶ pow X n), t.FactorsThroughTightKernel μ (n * s) K g ∧
        j * (a * (F i).dim (pow X n) - (F i).r x - v - n * (ε / 2)) - c * e ≤ a * (F i).r g := by
    induction j with
    | zero => exact ⟨0, 0, fun _ _ _ _ _ _ _ => ⟨_, _, .zero norm, by simp⟩⟩
    | succ j ih =>
      obtain ⟨K, c, ih⟩ := ih
      obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos pos) (a * K * s)
      obtain ⟨k, grow⟩ := grows i δ δ0
      refine ⟨K * k * b + 1, c + (K * k * b + 1), fun e t n x v P H => ?_⟩
      obtain ⟨N, g, c₀, l₀⟩ := ih e t n x v P H
      obtain ⟨y, _, g', near, l₁⟩ := grow g
      grw [c₀.1] at near
      obtain ⟨_, w, c₁, f⟩ := c₀.span norm k y
      choose u f using f
      grw [(F i).le_of_right (f := w) (g := biproduct.desc (g ≫ y ·)) (biproduct.desc u) (by ext; simp [f])] at l₁
      obtain ⟨_, _, c₂, l₂⟩ := c₁.power norm b
      obtain ⟨_, z, c₃, l₃⟩ := c₂.pull norm P (by
        rw [norm.iso (powMul (.refl _) a), norm.iso (powMul (powMap T X n) b)]; grw [norm_pow norm, norm_pow norm]; push_cast; simp only [s]; linarith)
      obtain ⟨p, l₄⟩ := exists_component (F i) a z
      refine ⟨_, _, c₃.comp p, ?_⟩
      rw [dim_pow] at l₃; push_cast at l₃ ⊢
      linarith [H g', mul_le_mul_of_nonneg_left near a.cast_nonneg,
        mul_le_mul_of_nonneg_left l₁ b.cast_nonneg, mul_le_mul_of_nonneg_left small.le n.cast_nonneg]
  choose K c wong using wong
  choose j big using fun i => exists_nat_gt ((a * (F i).dim X + 1) / (ε / 2))
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt one_pos (⨆ i, c i (j i))
  obtain ⟨n, n0, h⟩ := exists_tight F (pow X a) (pow (T.obj X) b) e0
  obtain ⟨x, h⟩ := h (powMul (.refl _) a ≪≫ eqToIso (congrArg _ (mul_comm n a)) ≪≫ (powMul (.refl _) n).symm)
    (powMul (powMap T X n) b ≪≫ eqToIso (congrArg _ (mul_comm n b)) ≪≫ (powMul (.refl _) n).symm)
  refine ⟨n, n0, x, fun i v H => ?_⟩
  obtain ⟨t, P⟩ := h i
  obtain ⟨N, g, -, l⟩ := wong i (j i) _ t n x v P H
  have h₁ := mul_le_mul_of_nonneg_left (((F i).le_tgt g).trans_eq (dim_pow ..)) a.cast_nonneg
  have h₂ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_ciSup (f := fun i => c i (j i)) (Set.finite_range _).bddAbove i) e0.le).trans small.le) n.cast_nonneg
  have h₃ := mul_le_mul_of_nonneg_left ((div_lt_iff₀ (half_pos pos)).1 (big i)).le n.cast_nonneg
  have := (F i).dim_nonneg X
  exact le_of_mul_le_mul_left (a := (j i : ℝ)) (by linarith) (lt_trans (by positivity) (big i))

end FormsAsCovers.Hall.Angles.Regular
