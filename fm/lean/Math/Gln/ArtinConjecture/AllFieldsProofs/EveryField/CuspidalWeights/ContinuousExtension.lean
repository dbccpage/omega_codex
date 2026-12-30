import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassicalPointWeights.Ext
variable {Λ O : Type} [CommRing Λ] [CommRing O] (V : Subring Λ) (Z : AddSubgroup Λ) (I : Ideal Λ) (J : Ideal O)

def near (n : ℕ) : AddSubgroup Λ := Z ⊔ (I ^ n).toAddSubgroup

theorem mem_near {n : ℕ} {x : Λ} : x ∈ near Z I n ↔ ∃ z ∈ Z, ∃ u ∈ I ^ n, z + u = x := AddSubgroup.mem_sup

theorem near_mono {a b : ℕ} (h : a ≤ b) : near Z I b ≤ near Z I a :=
  sup_le_sup le_rfl fun _ hx => Ideal.pow_le_pow_right h hx

structure Stable : Prop where
  smul : ∀ z ∈ Z, ∀ v ∈ V, z * v ∈ Z
  mul : ∀ z ∈ Z, ∀ z' ∈ Z, z * z' ∈ Z

variable {V Z I}

theorem Stable.near_mul_V (h : Stable V Z) {n : ℕ} {x v : Λ} (hx : x ∈ near Z I n) (hv : v ∈ V) : x * v ∈ near Z I n := by
  obtain ⟨z, hz, u, hu, rfl⟩ := (mem_near Z I).1 hx
  exact (mem_near Z I).2 ⟨z * v, h.smul z hz v hv, u * v, Ideal.mul_mem_right _ _ hu, by ring⟩

theorem Stable.near_mul (h : Stable V Z) {n : ℕ} {x y : Λ} (hx : x ∈ near Z I n) (hy : y ∈ near Z I n) : x * y ∈ near Z I n := by
  obtain ⟨z, hz, u, hu, rfl⟩ := (mem_near Z I).1 hx
  obtain ⟨z', hz', u', hu', rfl⟩ := (mem_near Z I).1 hy
  exact (mem_near Z I).2 ⟨z * z', h.mul z hz z' hz', z * u' + u * (z' + u'),
    add_mem (Ideal.mul_mem_left _ _ hu') (Ideal.mul_mem_right _ _ hu), by ring⟩

variable (V Z I)

def carrier : Set Λ := {a | ∀ n, ∃ x ∈ V, a - x ∈ near Z I n}

variable {V Z I}

def approximableSubring₂ (h : Stable V Z) : Subring Λ where
  carrier := carrier V Z I
  zero_mem' n := ⟨0, zero_mem _, by simp⟩
  one_mem' n := ⟨1, one_mem _, by simp⟩
  add_mem' {a b} ha hb n := by
    obtain ⟨x, hx, hax⟩ := ha n
    obtain ⟨y, hy, hby⟩ := hb n
    exact ⟨x + y, add_mem hx hy, by rw [show a + b - (x + y) = (a - x) + (b - y) by ring]; exact add_mem hax hby⟩
  neg_mem' {a} ha n := by
    obtain ⟨x, hx, hax⟩ := ha n
    exact ⟨-x, neg_mem hx, by rw [show -a - -x = -(a - x) by ring]; exact neg_mem hax⟩
  mul_mem' {a b} ha hb n := by
    obtain ⟨x, hx, hax⟩ := ha n
    obtain ⟨y, hy, hby⟩ := hb n
    refine ⟨x * y, mul_mem hx hy, ?_⟩
    rw [show a * b - x * y = (a - x) * (b - y) + (a - x) * y + (b - y) * x by ring]
    exact add_mem (add_mem (h.near_mul hax hby) (h.near_mul_V hax hy)) (h.near_mul_V hby hx)

theorem le_clos_of_stable (h : Stable V Z) : V ≤ approximableSubring₂ (I := I) h := fun x hx _ => ⟨x, hx, by simp⟩

variable (χ : V →+* O)

def Cont (χ : V →+* O) (Z : AddSubgroup Λ) (I : Ideal Λ) (J : Ideal O) : Prop := ∀ m, ∃ n, ∀ x : V, (x : Λ) ∈ near Z I n → χ x ∈ J ^ m

variable {χ J}

def IsVal (χ : V →+* O) (Z : AddSubgroup Λ) (I : Ideal Λ) (J : Ideal O) (a : Λ) (o : O) : Prop :=
  ∀ m, ∃ n, ∀ x : V, a - x ∈ near Z I n → χ x - o ∈ J ^ m

theorem exists_val [IsAdicComplete J O] (hχ : Cont χ Z I J) {a : Λ} (ha : a ∈ carrier V Z I) : ∃ o, IsVal χ Z I J a o := by
  classical
  choose N hN using hχ
  let M : ℕ → ℕ := fun m => ∑ i ∈ Finset.range (m + 1), N i
  have hM : ∀ {a b}, a ≤ b → M a ≤ M b := fun h => Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have hNM : ∀ m, N m ≤ M m := fun m => Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) (by simp)
  choose x hx hax using fun m => ha (M m)
  have key : ∀ {i l}, i ≤ l → χ ⟨x i, hx i⟩ - χ ⟨x l, hx l⟩ ∈ J ^ i := fun {i l} hil => by
    rw [← map_sub]
    refine hN i _ (near_mono Z I (hNM i) ?_)
    show x i - x l ∈ _
    rw [show x i - x l = (a - x l) - (a - x i) by ring]
    exact sub_mem (near_mono Z I (hM hil) (hax l)) (hax i)
  obtain ⟨o, ho⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete J O) (f := fun i => χ ⟨x i, hx i⟩) fun {i l} hil => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact key hil
  refine ⟨o, fun m => ⟨M m, fun y hy => ?_⟩⟩
  have h1 := ho m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
  have h2 : χ y - χ ⟨x m, hx m⟩ ∈ J ^ m := by
    rw [← map_sub]
    refine hN m _ (near_mono Z I (hNM m) ?_)
    show (y : Λ) - x m ∈ _
    rw [show (y : Λ) - x m = (a - x m) - (a - y) by ring]
    exact sub_mem (hax m) hy
  rw [show χ y - o = (χ y - χ ⟨x m, hx m⟩) + (χ ⟨x m, hx m⟩ - o) by ring]
  exact add_mem h2 h1

theorem val_unique [IsAdicComplete J O] {a : Λ} (ha : a ∈ carrier V Z I) {o o' : O} (h : IsVal χ Z I J a o) (h' : IsVal χ Z I J a o') :
    o = o' := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (inferInstance : IsHausdorff J O) _ fun m => ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero]
  obtain ⟨n, hn⟩ := h m
  obtain ⟨n', hn'⟩ := h' m
  obtain ⟨x, hx, hax⟩ := ha (max n n')
  rw [show o - o' = (χ ⟨x, hx⟩ - o') - (χ ⟨x, hx⟩ - o) by ring]
  exact sub_mem (hn' _ (near_mono Z I (le_max_right _ _) hax)) (hn _ (near_mono Z I (le_max_left _ _) hax))

theorem exists_ext [IsAdicComplete J O] (h : Stable V Z) (hχ : Cont χ Z I J) :
    ∃ X : approximableSubring₂ (I := I) h →+* O, (∀ x : V, X ⟨x, le_clos_of_stable h x.2⟩ = χ x) ∧
      ∀ m, ∃ n, ∀ a : approximableSubring₂ (I := I) h, (a : Λ) ∈ near Z I n → X a ∈ J ^ m := by
  choose v hv using fun a : approximableSubring₂ (I := I) h => exists_val (J := J) hχ a.2
  have eq : ∀ (a : approximableSubring₂ (I := I) h) o, IsVal χ Z I J a o → v a = o := fun a o ho => val_unique a.2 (hv a) ho
  have hV : ∀ x : V, v ⟨x, le_clos_of_stable h x.2⟩ = χ x := fun x => eq _ _ fun m => by
    obtain ⟨n, hn⟩ := hχ m
    exact ⟨n, fun y hy => by rw [← map_sub]; exact hn _ (by simpa using neg_mem hy)⟩
  have hadd : ∀ a b, v (a + b) = v a + v b := fun a b => eq _ _ fun m => by
    obtain ⟨n₁, h₁⟩ := hv a m
    obtain ⟨n₂, h₂⟩ := hv b m
    obtain ⟨n₀, h₀⟩ := hχ m
    refine ⟨max n₀ (max n₁ n₂), fun y hy => ?_⟩
    obtain ⟨p, hp, hap⟩ := a.2 (max n₀ (max n₁ n₂))
    obtain ⟨q, hq, hbq⟩ := b.2 (max n₀ (max n₁ n₂))
    have e : χ (y - (⟨p, hp⟩ + ⟨q, hq⟩)) ∈ J ^ m := h₀ _ (near_mono Z I (le_max_left _ _) (by
      show (y : Λ) - (p + q) ∈ _
      rw [show (y : Λ) - (p + q) = ((a : Λ) - p) + ((b : Λ) - q) - ((a : Λ) + b - y) by ring]
      exact sub_mem (add_mem hap hbq) hy))
    have ea := h₁ ⟨p, hp⟩ (near_mono Z I (le_max_of_le_right (le_max_left _ _)) hap)
    have eb := h₂ ⟨q, hq⟩ (near_mono Z I (le_max_of_le_right (le_max_right _ _)) hbq)
    rw [map_sub, map_add] at e
    rw [show χ y - (v a + v b) = (χ y - (χ ⟨p, hp⟩ + χ ⟨q, hq⟩)) + (χ ⟨p, hp⟩ - v a) + (χ ⟨q, hq⟩ - v b) by ring]
    exact add_mem (add_mem e ea) eb
  have hmul : ∀ a b, v (a * b) = v a * v b := fun a b => eq _ _ fun m => by
    obtain ⟨n₁, h₁⟩ := hv a m
    obtain ⟨n₂, h₂⟩ := hv b m
    obtain ⟨n₀, h₀⟩ := hχ m
    refine ⟨max n₀ (max n₁ n₂), fun y hy => ?_⟩
    obtain ⟨p, hp, hap⟩ := a.2 (max n₀ (max n₁ n₂))
    obtain ⟨q, hq, hbq⟩ := b.2 (max n₀ (max n₁ n₂))
    have e : χ (y - ⟨p, hp⟩ * ⟨q, hq⟩) ∈ J ^ m := h₀ _ (near_mono Z I (le_max_left _ _) (by
      show (y : Λ) - p * q ∈ _
      rw [show (y : Λ) - p * q = ((a : Λ) - p) * ((b : Λ) - q) + ((a : Λ) - p) * q + ((b : Λ) - q) * p - ((a : Λ) * b - y) by ring]
      exact sub_mem (add_mem (add_mem (h.near_mul hap hbq) (h.near_mul_V hap hq)) (h.near_mul_V hbq hp)) hy))
    have ea := h₁ ⟨p, hp⟩ (near_mono Z I (le_max_of_le_right (le_max_left _ _)) hap)
    have eb := h₂ ⟨q, hq⟩ (near_mono Z I (le_max_of_le_right (le_max_right _ _)) hbq)
    rw [map_sub, map_mul] at e
    rw [show χ y - v a * v b = (χ y - χ ⟨p, hp⟩ * χ ⟨q, hq⟩) + (χ ⟨p, hp⟩ - v a) * χ ⟨q, hq⟩ + v a * (χ ⟨q, hq⟩ - v b) by ring]
    exact add_mem (add_mem e (Ideal.mul_mem_right _ _ ea)) (Ideal.mul_mem_left _ _ eb)
  refine ⟨{ toFun := v, map_one' := ?_, map_mul' := hmul, map_zero' := ?_, map_add' := hadd }, hV, fun m => ?_⟩
  · exact (hV 1).trans χ.map_one
  · exact (hV 0).trans χ.map_zero
  · obtain ⟨n₀, h₀⟩ := hχ m
    refine ⟨n₀, fun a ha => ?_⟩
    show v a ∈ J ^ m
    obtain ⟨n₁, h₁⟩ := hv a m
    obtain ⟨x, hx, hax⟩ := a.2 (max n₀ n₁)
    rw [show v a = χ ⟨x, hx⟩ - (χ ⟨x, hx⟩ - v a) by ring]
    refine sub_mem (h₀ _ ?_) (h₁ _ (near_mono Z I (le_max_right _ _) hax))
    show x ∈ _
    rw [show x = (a : Λ) - ((a : Λ) - x) by ring]
    exact sub_mem ha (near_mono Z I (le_max_left _ _) hax)

end ArtinAllFieldsProofs.ClassicalPointWeights.Ext
