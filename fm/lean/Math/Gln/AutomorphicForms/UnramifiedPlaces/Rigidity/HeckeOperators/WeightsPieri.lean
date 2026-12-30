import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.ElementaryStatements

open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.SphericalWhittakerWeights
variable {r : ℕ}

abbrev Lr (r : ℕ) : Type := AddMonoidAlgebra ℂ (Fin r → ℤ)
def sh (v : Fin r → ℤ) : Module.End ℂ (WeightFunction₂ r) where
  toFun f := fun l => f (l + v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def shM : Multiplicative (Fin r → ℤ) →* Module.End ℂ (WeightFunction₂ r) where
  toFun v := sh v.toAdd
  map_one' := by ext f l; simp [sh]
  map_mul' v w := by ext f l; simp [sh, add_assoc]
def φ : Lr r →ₐ[ℂ] Module.End ℂ (WeightFunction₂ r) := AddMonoidAlgebra.lift ℂ _ _ shM
def t (v : Fin r → ℤ) : Lr r := AddMonoidAlgebra.single v 1
lemma φ_t (v : Fin r → ℤ) (F : WeightFunction₂ r) (l) : φ (t v) F l = F (l + v) := by
  simp [φ, t, shM, sh]
lemma t_add (v w : Fin r → ℤ) : t (v + w) = t v * t w := by simp [t, AddMonoidAlgebra.single_mul_single]
lemma t_zero : t (0 : Fin r → ℤ) = 1 := rfl
lemma t_pow (v : Fin r → ℤ) (m : ℕ) : t v ^ m = t (m • v) := by
  induction m with
  | zero => simp [t_zero]
  | succ m ih => rw [pow_succ, ih, succ_nsmul, t_add]
lemma t_prod (ε : ℤ) (I : Finset (Fin r)) : ∏ i ∈ I, t (Pi.single i ε) = t (fun j => if j ∈ I then ε else 0) := by
  induction I using Finset.induction_on with
  | empty => simp [← t_zero]; rfl
  | insert a I ha ih =>
    rw [Finset.prod_insert ha, ih, ← t_add]
    congr 1; funext j
    by_cases h : j = a
    · subst h; simp [ha]
    · simp [h]

def Alt (F : WeightFunction₂ r) : Prop := ∀ i j, i ≠ j → ∀ ν, F (ν ∘ Equiv.swap i j) = -F ν
def Dom (s : WeightFunction₂ r) : Prop := ∀ l, ¬Antitone l → s l = 0
def del (r : ℕ) : Fin r → ℤ := fun i => -(i : ℤ)
def R : WeightFunction₂ r →ₗ[ℂ] WeightFunction₂ r where
  toFun F := fun l => if Antitone l then F (l + del r) else 0
  map_add' F G := by funext l; by_cases h : Antitone l <;> simp [h]
  map_smul' c F := by funext l; by_cases h : Antitone l <;> simp [h]
lemma R_pos (F : WeightFunction₂ r) {l} (h : Antitone l) : R F l = F (l + del r) := by simp [R, h]
lemma R_neg (F : WeightFunction₂ r) {l} (h : ¬Antitone l) : R F l = 0 := by simp [R, h]
lemma dom_R (F : WeightFunction₂ r) : Dom (R F) := fun _ h => R_neg F h

lemma Alt.zero {F : WeightFunction₂ r} (hF : Alt F) {ν : Fin r → ℤ} {i j} (hij : i ≠ j) (h : ν i = ν j) : F ν = 0 := by
  have h1 := hF i j hij ν
  have : ν ∘ Equiv.swap i j = ν := by
    funext k; simp only [Function.comp, Equiv.swap_apply_def]; split_ifs with a b
    · rw [a, h]
    · rw [b, h]
    · rfl
  rw [this] at h1
  linear_combination h1 / 2

lemma strict_of_anti {l : Fin r → ℤ} (h : Antitone l) : StrictAnti (l + del r) := by
  intro i j hij
  have := h hij.le
  have h2 : (i : ℕ) < j := hij
  simp only [Pi.add_apply, del]; omega
lemma anti_of_strict {μ : Fin r → ℤ} (h : StrictAnti μ) : Antitone (μ - del r) := by
  cases r with
  | zero => intro i; exact i.elim0
  | succ n =>
    rw [Fin.antitone_iff_succ_le]
    intro i
    have := h (Fin.castSucc_lt_succ (i := i))
    simp only [Pi.sub_apply, del, Fin.val_succ, Fin.val_castSucc]; omega

lemma Alt.perm {F : WeightFunction₂ r} (hF : Alt F) (w : Equiv.Perm (Fin r)) : ∀ ν, F (ν ∘ w) = 0 → F ν = 0 := by
  induction w using Equiv.Perm.swap_induction_on with
  | one => intro ν h; simpa using h
  | swap_mul f x y hxy ih =>
    intro ν h
    have := ih (ν ∘ Equiv.swap x y) h
    rw [hF x y hxy] at this
    exact neg_eq_zero.1 this

lemma Alt.eq_zero {F : WeightFunction₂ r} (hF : Alt F) (h : R F = 0) : F = 0 := by
  funext ν
  by_cases hi : Function.Injective ν
  · set w := Tuple.sort (-ν)
    have hm : Monotone ((-ν) ∘ w) := Tuple.monotone_sort _
    have hs : StrictAnti (ν ∘ w) := by
      refine Antitone.strictAnti_of_injective (fun i j hij => ?_) (hi.comp w.injective)
      have := hm hij
      simpa using this
    have := congrFun h (ν ∘ w - del r)
    rw [R_pos _ (anti_of_strict hs), sub_add_cancel] at this
    exact hF.perm w ν this
  · obtain ⟨i, j, h1, h2⟩ := Function.not_injective_iff.1 hi
    exact hF.zero h2 h1

lemma Dom.ext {s : WeightFunction₂ r} (hs : Dom s) : ∃ F, Alt F ∧ R F = s := by
  refine ⟨fun ν => ∑ w : Equiv.Perm (Fin r), ((Equiv.Perm.sign w : ℤ) : ℂ) * s (ν ∘ w - del r), ?_, ?_⟩
  · intro i j hij ν
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ fun w => ?_
    simp [Equiv.Perm.sign_swap hij, Function.comp_assoc]
  · funext l
    by_cases h : Antitone l
    · rw [R_pos _ h, Finset.sum_eq_single 1]
      · simp
      · intro w _ hw
        rw [hs, mul_zero]
        intro ha
        have h1 := strict_of_anti ha
        rw [sub_add_cancel] at h1
        have h2 := strict_of_anti h
        have h3 : StrictMono w := fun a b hab => h2.lt_iff_gt.1 (h1 hab)
        apply hw
        ext x
        have := (h3.range_inj strictMono_id).1 (by simp)
        simp [this]
      · simp
    · rw [R_neg _ h, hs l h]

def Rep (op : WeightFunction₂ r → WeightFunction₂ r) (a : Lr r) : Prop := ∀ F, Alt F → Alt (φ a F) ∧ op (R F) = R (φ a F)

lemma Rep.comp {f g : WeightFunction₂ r → WeightFunction₂ r} {a b} (hf : Rep f a) (hg : Rep g b) : Rep (fun s => f (g s)) (a * b) := by
  intro F hF
  obtain ⟨h1, h2⟩ := hg F hF
  obtain ⟨h3, h4⟩ := hf _ h1
  simp only [map_mul, Module.End.mul_apply]
  exact ⟨h3, by rw [h2, h4]⟩
lemma Rep.id : Rep (fun s : WeightFunction₂ r => s) 1 := fun F hF => by simpa using hF
lemma Rep.zero : Rep (fun _ : WeightFunction₂ r => 0) 0 := fun F hF => by simp [Alt]
lemma Rep.sum {ι : Type} (S : Finset ι) (c : ι → ℂ) {f : ι → WeightFunction₂ r → WeightFunction₂ r} {a : ι → Lr r} (h : ∀ i, Rep (f i) (a i)) :
    Rep (fun s => ∑ i ∈ S, c i • f i s) (∑ i ∈ S, c i • a i) := by
  intro F hF
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine ⟨fun i j hij ν => ?_, Finset.sum_congr rfl fun i _ => by rw [(h i F hF).2]⟩
  simp only [Finset.sum_apply, Pi.smul_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [(h k F hF).1 i j hij, smul_neg]
lemma Rep.comm {f g : WeightFunction₂ r → WeightFunction₂ r} {a b} (hf : Rep f a) (hg : Rep g b) {s : WeightFunction₂ r} (hs : Dom s) : f (g s) = g (f s) := by
  obtain ⟨F, hF, rfl⟩ := hs.ext
  have h1 := ((hf.comp hg) F hF).2
  have h2 := ((hg.comp hf) F hF).2
  rw [mul_comm] at h2
  exact h1.trans h2.symm
lemma Rep.dom {f : WeightFunction₂ r → WeightFunction₂ r} {a} (hf : Rep f a) {s : WeightFunction₂ r} (hs : Dom s) : Dom (f s) := by
  obtain ⟨F, hF, rfl⟩ := hs.ext
  rw [(hf F hF).2]; exact dom_R _

def E (ε : ℤ) (i : ℕ) : Lr r := ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin r)), t fun j => if j ∈ I then ε else 0
def H (ε : ℤ) (j : ℕ) : Lr r := ∑ δ ∈ Finset.Nat.antidiagonalTuple r j, t fun i => ε * (δ i : ℤ)

lemma φ_sum_t {ι : Type} (S : Finset ι) (v : ι → Fin r → ℤ) (F : WeightFunction₂ r) (l) : φ (∑ i ∈ S, t (v i)) F l = ∑ i ∈ S, F (l + v i) := by
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, φ_t]

lemma rep_E {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : ℕ) : Rep (eOp (r := r) ε i) (E ε i) := by
  intro F hF
  constructor
  · intro a b hab ν
    simp only [E, φ_sum_t, ← Finset.sum_neg_distrib]
    refine Finset.sum_equiv ((Equiv.swap a b).finsetCongr) (by simp) fun I _ => ?_
    rw [← hF a b hab]
    congr 1; funext k; simp
  · funext l
    by_cases h : Antitone l
    · simp only [eOp, ite_eq_left h, R_pos _ h, E, φ_sum_t]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases h2 : Antitone (l + fun j => if j ∈ I then ε else 0)
      · rw [R_pos _ h2, add_right_comm]
      · rw [R_neg _ h2]
        cases r with
        | zero => exact absurd (fun i => i.elim0) h2
        | succ n =>
          rw [Fin.antitone_iff_succ_le] at h h2
          obtain ⟨k, hk⟩ := not_forall.1 h2
          refine (hF.zero (Fin.castSucc_lt_succ (i := k)).ne ?_).symm
          have := h k
          simp only [Pi.add_apply, del, Fin.val_succ, Fin.val_castSucc] at hk ⊢
          split_ifs at hk ⊢ <;> omega
    · simp only [eOp, ite_eq_right h, R_neg _ h]

lemma alt_H (ε : ℤ) (j : ℕ) {F : WeightFunction₂ r} (hF : Alt F) : Alt (φ (H ε j) F) := by
  intro a b hab ν
  simp only [H, φ_sum_t, ← Finset.sum_neg_distrib]
  refine Finset.sum_equiv (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl ℕ)) (fun δ => ?_) fun I _ => ?_
  · simp only [Finset.Nat.mem_antidiagonalTuple, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp, id]
    rw [Equiv.sum_comp (Equiv.swap a b).symm δ]
  · rw [← hF a b hab]
    congr 1; funext k; simp

lemma bad_sum {ε : ℤ} {F : WeightFunction₂ r} (hF : Alt F) (μ : Fin r → ℤ) (j : ℕ) (hε : ε ≠ 0) {p q : Fin r} (hpq : p ≠ q) (D : ℕ) (hD : μ p = μ q + ε * D)
    (P : (Fin r → ℕ) → Prop) (hP : ∀ δ δ', (∀ k, k ≠ p → k ≠ q → δ' k = δ k) → P δ → P δ') :
    ∑ δ ∈ Finset.Nat.antidiagonalTuple r j, (if P δ ∧ D ≤ δ q then F (μ + fun i => ε * (δ i : ℤ)) else 0) = 0 := by
  rw [← Finset.sum_filter]
  let g : (Fin r → ℕ) → Fin r → ℕ := fun δ i => if i = p then δ q - D else if i = q then δ p + D else δ i
  have key : ∀ δ : Fin r → ℕ, D ≤ δ q → (μ + fun i => ε * (g δ i : ℤ)) = (μ + fun i => ε * (δ i : ℤ)) ∘ Equiv.swap p q := by
    intro δ h
    funext k
    simp only [g, Function.comp, Equiv.swap_apply_def, Pi.add_apply]
    split_ifs with a b
    · rw [a, hD, Nat.cast_sub h]; ring
    · rw [b, hD]; push_cast; ring
    · rfl
  refine Finset.sum_involution (fun δ _ => g δ) ?_ ?_ ?_ ?_
  · intro δ h
    rw [key δ (Finset.mem_filter.1 h).2.2, hF p q hpq, add_neg_cancel]
  · intro δ h h0 e
    apply h0
    have h1 := key δ (Finset.mem_filter.1 h).2.2
    rw [e] at h1
    have h2 := hF p q hpq (μ + fun i => ε * (δ i : ℤ))
    rw [← h1] at h2
    linear_combination h2 / 2
  · intro δ h
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 h
    refine Finset.mem_filter.2 ⟨?_, hP δ _ (fun k a b => by simp [g, a, b]) h2, by simp [g, hpq.symm]⟩
    rw [Finset.Nat.mem_antidiagonalTuple] at h1 ⊢
    have h4 := Equiv.sum_comp (Equiv.swap p q) (μ + fun i => ε * (δ i : ℤ))
    have h5 : ∑ i, (μ + fun i => ε * (g δ i : ℤ)) i = _ := (by rw [key δ h3]; rfl : _ = _).trans h4
    simp only [Pi.add_apply, Finset.sum_add_distrib, ← Finset.mul_sum, add_right_inj, mul_eq_mul_left_iff, hε, or_false] at h5
    rw [← h1]; exact_mod_cast h5
  · intro δ h
    obtain ⟨-, -, h3⟩ := Finset.mem_filter.1 h
    funext k
    simp only [g, ite_eq_right hpq.symm, ite_true]
    split_ifs with a b
    · rw [a]; omega
    · rw [b]; omega
    · rfl

lemma good_sum {ε : ℤ} {F : WeightFunction₂ r} (hF : Alt F) (μ : Fin r → ℤ) (j : ℕ) (hε : ε ≠ 0) {n : ℕ} (p q : Fin n → Fin r) (D : Fin n → ℕ)
    (hpq : ∀ k, p k ≠ q k) (hD : ∀ k, μ (p k) = μ (q k) + ε * D k) (ho : ∀ k' k, k' < k → q k' ≠ p k ∧ q k' ≠ q k) (m : ℕ) :
    ∑ δ ∈ Finset.Nat.antidiagonalTuple r j, (if ∀ k : Fin n, k.val < m → δ (q k) < D k then F (μ + fun i => ε * (δ i : ℤ)) else 0) = φ (H ε j) F μ := by
  induction m with
  | zero => simp [H, φ_t]
  | succ m ih =>
    rw [← ih]
    by_cases hm : m < n
    · have hb := bad_sum hF μ j hε (hpq ⟨m, hm⟩) _ (hD ⟨m, hm⟩) (fun δ => ∀ k : Fin n, k.val < m → δ (q k) < D k)
        (fun δ δ' h h1 k hk => by rw [h _ (ho k ⟨m, hm⟩ hk).1 (ho k ⟨m, hm⟩ hk).2]; exact h1 k hk)
      refine (add_zero _).symm.trans ((congrArg _ hb.symm).trans ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun δ _ => ?_
      have e : (∀ k : Fin n, k.val < m + 1 → δ (q k) < D k) ↔ (∀ k : Fin n, k.val < m → δ (q k) < D k) ∧ ¬D ⟨m, hm⟩ ≤ δ (q ⟨m, hm⟩) := by
        constructor
        · intro h; exact ⟨fun k hk => h k (by omega), not_le.2 (h _ (by simp))⟩
        · rintro ⟨h1, h2⟩ k hk
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
          · exact h1 k h
          · obtain rfl : k = ⟨m, hm⟩ := Fin.ext h
            exact not_le.1 h2
      by_cases h1 : ∀ k : Fin n, k.val < m → δ (q k) < D k
      · by_cases h2 : D ⟨m, hm⟩ ≤ δ (q ⟨m, hm⟩)
        · rw [ite_eq_right (fun h => (e.1 h).2 h2), ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, zero_add]
        · rw [ite_eq_left (e.2 ⟨h1, h2⟩), ite_eq_right (fun h => h2 h.2), ite_eq_left h1, add_zero]
      · rw [ite_eq_right (fun h => h1 (e.1 h).1), ite_eq_right (fun h => h1 h.1), ite_eq_right h1, add_zero]
    · refine Finset.sum_congr rfl fun δ _ => if_congr ⟨fun h k _ => h k (by omega), fun h k _ => h k (by omega)⟩ rfl rfl

lemma strip_left {l m : Fin r → ℤ} (h : Strip l m) : Antitone l := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h1
  · exact le_rfl
  · exact (h.1 j).trans (h.2 i j h1)
lemma strip_right {l m : Fin r → ℤ} (h : Strip l m) : Antitone m := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h1
  · exact le_rfl
  · exact (h.2 i j h1).trans (h.1 i)
lemma strip_iff {n} {l m : Fin (n + 1) → ℤ} (h : l ≤ m) : Strip l m ↔ ∀ k : Fin n, m k.succ ≤ l k.castSucc := by
  refine ⟨fun h k => h.2 _ _ Fin.castSucc_lt_succ, fun h1 => ⟨h, fun i j hij => ?_⟩⟩
  have hl : Antitone l := Fin.antitone_iff_succ_le.2 fun k => (h _).trans (h1 k)
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le i) hij))
  exact (h1 k).trans (hl (Fin.le_castSucc_iff.2 hij))

lemma rep_up {n} (j : ℕ) : Rep (hUp (r := n + 1) j) (H 1 j) := by
  intro F hF
  refine ⟨alt_H _ _ hF, funext fun l => ?_⟩
  by_cases h : Antitone l
  · have hl := Fin.antitone_iff_succ_le.1 h
    rw [R_pos _ h, ← good_sum hF (l + del _) j one_ne_zero (fun k : Fin n => k.rev.castSucc) (fun k => k.rev.succ)
      (fun k => (l k.rev.castSucc - l k.rev.succ + 1).toNat) (fun k => Fin.castSucc_lt_succ.ne) ?_ ?_ n]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      have e : Strip l (l + fun i => (δ i : ℤ)) ↔ ∀ k : Fin n, k.val < n → δ k.rev.succ < (l k.rev.castSucc - l k.rev.succ + 1).toNat := by
        rw [strip_iff (fun i => by simp)]
        constructor
        · intro h1 k _
          have := h1 k.rev
          simp only [Pi.add_apply] at this; omega
        · intro h1 k
          have := h1 k.rev k.rev.2
          simp only [Pi.add_apply, Fin.rev_rev] at this ⊢; omega
      by_cases h1 : Strip l (l + fun i => (δ i : ℤ))
      · rw [ite_eq_left h1, ite_eq_left (e.1 h1), R_pos _ (strip_right h1), add_right_comm]; simp
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (e.2 h))]
    · intro k
      have := hl k.rev
      simp only [Pi.add_apply, del, Fin.val_succ, Fin.val_castSucc]; omega
    · intro k' k hk
      have h1 : k'.val < k.val := hk
      have := k.2
      simp only [Ne, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_rev]; omega
  · rw [R_neg _ h]
    exact Finset.sum_eq_zero fun δ _ => ite_eq_right fun h1 => h (strip_left h1)

lemma rep_dn {n} (j : ℕ) : Rep (hDn (r := n + 1) j) (H (-1) j) := by
  intro F hF
  refine ⟨alt_H _ _ hF, funext fun l => ?_⟩
  by_cases h : Antitone l
  · have hl := Fin.antitone_iff_succ_le.1 h
    rw [R_pos _ h, ← good_sum hF (l + del _) j (by norm_num) (fun k : Fin n => k.succ) (fun k => k.castSucc)
      (fun k => (l k.castSucc - l k.succ + 1).toNat) (fun k => Fin.castSucc_lt_succ.ne') ?_ ?_ n]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      have e : Strip (l - fun i => (δ i : ℤ)) l ↔ ∀ k : Fin n, k.val < n → δ k.castSucc < (l k.castSucc - l k.succ + 1).toNat := by
        rw [strip_iff (fun i => by simp)]
        constructor
        · intro h1 k _
          have := h1 k
          simp only [Pi.sub_apply] at this; omega
        · intro h1 k
          have := h1 k k.2
          simp only [Pi.sub_apply] at this ⊢; omega
      by_cases h1 : Strip (l - fun i => (δ i : ℤ)) l
      · rw [ite_eq_left h1, ite_eq_left (e.1 h1), R_pos _ (strip_left h1)]
        congr 1; funext i; simp; ring
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (e.2 h))]
    · intro k
      have := hl k
      simp only [Pi.add_apply, del, Fin.val_succ, Fin.val_castSucc]; omega
    · intro k' k hk
      have h1 : k'.val < k.val := hk
      simp only [Ne, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  · rw [R_neg _ h]
    exact Finset.sum_eq_zero fun δ _ => ite_eq_right fun h1 => h (strip_right h1)

lemma rep_chain {n} (c : ℕ → ℂ) (i : ℕ) : ∀ e, ∃ a, Rep (chain (r := n + 1) c i e) a := by
  induction i with
  | zero =>
    intro e
    by_cases h : e = 0
    · exact ⟨1, by convert Rep.id using 2; simp [chain, h]⟩
    · exact ⟨0, by convert Rep.zero using 2; simp [chain, h]⟩
  | succ i ih =>
    intro e
    choose a ha using ih
    exact ⟨_, Rep.sum (Finset.range (e + 1)) (fun j => c i ^ j) fun j => (rep_up j).comp (ha (e - j))⟩

lemma prod_expand {A ι : Type} [CommRing A] (S : Finset ι) (x : A) (f : ι → A) :
    ∏ i ∈ S, (1 - x * f i) = ∑ m ∈ Finset.range (S.card + 1), (-x) ^ m * ∑ I ∈ Finset.powersetCard m S, ∏ i ∈ I, f i := by
  simp only [sub_eq_add_neg, ← neg_mul]
  rw [Finset.prod_one_add, Finset.sum_powerset]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hI).2]

lemma E_expand (ε : ℤ) (x : Lr r) : ∏ i : Fin r, (1 - x * t (Pi.single i ε)) = ∑ m ∈ Finset.range (r + 1), (-x) ^ m * E ε m := by
  rw [prod_expand]; simp only [t_prod, E, Finset.card_univ, Fintype.card_fin]

lemma list_expand (a : List ℂ) (x : Lr r) :
    (a.map fun z => 1 - z • x).prod = ∑ m ∈ Finset.range (a.length + 1), (a : Multiset ℂ).esymm m • (-x) ^ m := by
  obtain ⟨n, f, rfl⟩ : ∃ n, ∃ f : Fin n → ℂ, a = List.ofFn f := ⟨_, a.get, (List.ofFn_get a).symm⟩
  rw [List.map_ofFn, List.prod_ofFn, ← Fin.univ_val_map]
  have := prod_expand Finset.univ x fun i => algebraMap ℂ (Lr r) (f i)
  simp only [← map_prod, ← map_sum, Finset.card_univ, Fintype.card_fin] at this
  simp only [Finset.esymm_map_val, Function.comp, List.length_ofFn, Algebra.smul_def, mul_comm (algebraMap ℂ (Lr r) _)]
  exact this

def Q (ε : ℤ) (L : List ℂ) (i : Fin r) : Lr r := (L.map fun z => 1 - z • t (Pi.single i ε)).prod

lemma rep_ePol {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (L : List ℂ) : Rep (ePol (r := r) ε L) (∏ i, Q ε L i) := by
  induction L with
  | nil => simp only [Q, List.map_nil, List.prod_nil, Finset.prod_const_one]; exact Rep.id
  | cons x L ih =>
    have h := (Rep.sum (Finset.range (r + 1)) (fun i => (-x) ^ i) (rep_E (r := r) hε)).comp ih
    have e : ∑ i ∈ Finset.range (r + 1), (-x) ^ i • E (r := r) ε i = ∏ i : Fin r, (1 - x • t (Pi.single i ε)) := by
      simp only [Algebra.smul_def, E_expand, map_pow, map_neg]
    rw [e, ← Finset.prod_mul_distrib] at h
    simp only [Q, List.map_cons, List.prod_cons] at h ⊢; exact h

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.SphericalWhittakerWeights
