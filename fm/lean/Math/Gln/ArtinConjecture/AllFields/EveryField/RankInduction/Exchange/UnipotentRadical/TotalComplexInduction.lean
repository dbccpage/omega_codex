import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.CapProducts
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh CochainComplex HomComplex Finset
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Φ : RepCochainComplex R G ⥤ ArtinAllFields.OperatorCalculus.Cx R} {U V W : RepCochainComplex R G}
  {Z Z' : ArtinAllFields.OperatorCalculus.Cx R} {K k : ℕ}

variable (V W) in
abbrev Total := ∀ (k : ℕ) (n : ℤ), Cochain V (standardResolutionTerm W (k + 1)) n

def up (x : Total V W) : Total V W | 0 => 0 | k + 1 => fun n => x k n ▹ dC W _

def dT : Total V W →ₗ[R] Total V W where
  toFun x k n := up x k n + (-1 : R) ^ k • δ (n - 1) n (x k _)
  map_add' x y := by funext k n; cases k <;> simp [up] <;> abel
  map_smul' r x := by funext k n; cases k <;> simp [up, smul_comm r]

theorem dT_apply_degree (x : Total V W) (k) {n} (m) (e : m + 1 = n := by omega) : dT x k n = up x k n + (-1 : R) ^ k • δ m n (x k m) := by
  obtain rfl : m = n - 1 := by omega
  rfl

theorem totalDifferential_apply (x : Total V W) (k n) : dT x k n = up x k n + (-1 : R) ^ k • δ (n - 1) n (x k _) := rfl

theorem totalDifferential_totalDifferential (x : Total V W) : dT (dT x) = 0 := by
  funext k n
  obtain _ | _ | k := k <;> simp [totalDifferential_apply, up, δ_δ, ← Cochain.ofHom_comp, dC_comp_dC, pow_succ]

def totalPrecompose (f : U ⟶ V) : Total V W →ₗ[R] Total U W := ⟨⟨fun x k n => f ◃ x k n, fun _ _ => by funext k n; simp⟩, fun _ _ => by funext k n; simp⟩

def totalPostcompose (f : V ⟶ W) : Total U V →ₗ[R] Total U W :=
  ⟨⟨fun x k n => x k n ▹ (onComplexes (std _)).map f, fun _ _ => by funext k n; simp⟩, fun _ _ => by funext k n; simp⟩

theorem dT_preT (f : U ⟶ V) (x : Total V W) : dT (totalPrecompose f x) = totalPrecompose f (dT x) := by funext k n; cases k <;> simp [totalDifferential_apply, totalPrecompose, up]

theorem dT_postT (f : V ⟶ W) (x : Total U V) : dT (totalPostcompose f x) = totalPostcompose f (dT x) := by
  funext k n; cases k <;> simp [totalDifferential_apply, totalPostcompose, up, ← Cochain.ofHom_comp, dC_naturality]

def strict (k : ℕ) : (V ⟶ standardResolutionTerm W (k + 1)) →ₗ[R] Total V W :=
  LinearMap.single R (fun k => ∀ n, Cochain V (standardResolutionTerm W (k + 1)) n) k ∘ₗ LinearMap.single R (fun n => Cochain V (standardResolutionTerm W (k + 1)) n) 0 ∘ₗ
    ⟨⟨Cochain.ofHom, Cochain.ofHom_add⟩, ofHom_smul⟩

@[simp] theorem strict_same (φ : V ⟶ standardResolutionTerm W (k + 1)) : strict k φ k 0 = .ofHom φ := by simp [strict]

theorem strict_ne (φ : V ⟶ standardResolutionTerm W (k + 1)) {j n} (h : ¬ (j = k ∧ n = 0)) : strict k φ j n = 0 := by
  obtain rfl | ne := eq_or_ne j k
  · simp [strict, show n ≠ 0 by omega]
  · simp [strict, ne]

theorem eq_strict {x : Total V W} {φ} (a : x k 0 = .ofHom φ) (b : ∀ j n, ¬ (j = k ∧ n = 0) → x j n = 0) : x = strict k φ := by
  funext j n
  obtain ⟨rfl, rfl⟩ | h := em (j = k ∧ n = 0)
  · rw [a, strict_same]
  · rw [b _ _ h, strict_ne _ h]

theorem pre_strict (f : U ⟶ V) (φ : V ⟶ standardResolutionTerm W (k + 1)) : totalPrecompose f (strict k φ) = strict k (f ≫ φ) :=
  eq_strict (by simp [totalPrecompose]) fun _ _ h => by simp [totalPrecompose, strict_ne _ h]

theorem post_strict (f : V ⟶ W) (φ : U ⟶ standardResolutionTerm V (k + 1)) : totalPostcompose f (strict k φ) = strict k (φ ≫ (onComplexes (std _)).map f) :=
  eq_strict (by simp [totalPostcompose]) fun _ _ h => by simp [totalPostcompose, strict_ne _ h]

theorem dT_strict_eq_strict_succ (φ : V ⟶ standardResolutionTerm W (k + 1)) : dT (strict k φ) = strict (k + 1) (φ ≫ dC W _) := by
  have : ∀ j n m, δ n m (strict k φ j n) = 0 := fun j n m => by
    obtain ⟨rfl, rfl⟩ | h := em (j = k ∧ n = 0)
    · simp
    · simp [strict_ne _ h]
  refine eq_strict ?_ fun j n h => ?_ <;> rw [totalDifferential_apply, this]
  · simp [up]
  · obtain _ | j := j
    · simp [up]
    · simp [up, strict_ne φ (j := j) (n := n) (by omega)]

namespace Nice
variable (h : Nice Φ) {e : ℕ → ℤ} (c : ∀ k, Cochain (Φ.obj (standardResolutionTerm W (k + 1))) Z (e k)) {x : Total V W} {n : ℤ}

variable (K n) in
def cap : Total V W →ₗ[R] Cochain (Φ.obj V) Z n :=
  ⟨⟨fun x => ∑ k ∈ range (K + 1), (h.map (x k (n - e k))).comp (c k) (by omega), by simp [sum_add_distrib]⟩, by simp [smul_sum]⟩

theorem cap_at (a : ℕ → ℤ) (q : ∀ k, a k + e k = n) : h.cap K c n x = ∑ k ∈ range (K + 1), (h.map (x k (a k))).comp (c k) (q k) := by
  obtain rfl : a = (n - e ·) := funext fun k => eq_sub_of_add_eq (q k)
  rfl

theorem cap_δ (he : ∀ k, e k = e 0 + k) (z : x K = 0) : δ (n - 1) n (h.cap K c _ x) = h.cap K (fun k => δ _ (e (k + 1)) (c k)) n x +
    ((e 0).negOnePow : ℤ) • (h.cap K c n (dT x) - h.cap K (fun k => Φ.map (dC W (k + 1)) ◃ c (k + 1)) n x) := by
  have s : ∀ k, e k + 1 = e (k + 1) := fun k => by rw [he k, he (k + 1)]; omega
  have : h.cap K (fun k => Φ.map (dC W (k + 1)) ◃ c (k + 1)) n x = h.cap K c n (up x) := by
    simp only [cap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [sum_range_succ, sum_range_succ']; simp [up, z, h.post]
  rw [this, ← map_sub, h.cap_at c (fun k => n - e (k + 1)) fun k => by have := s k; omega, ← δ_hom_apply R, map_sum]
  simp only [cap, LinearMap.coe_mk, AddHom.coe_mk, smul_sum, ← sum_add_distrib, Pi.sub_apply]
  refine sum_congr rfl fun k _ => ?_
  have := s k
  rw [dT_apply_degree x k (n - e (k + 1)), add_sub_cancel_left, δ_hom_apply, δ_comp _ _ _ (n - e k) _ n (by omega) (by omega) this, map_smul,
    h.map_δ _ (by omega), Cochain.smul_comp, congrArg Int.negOnePow (he k), Int.negOnePow_add, Units.smul_def, Units.val_mul, Int.coe_negOnePow_natCast]
  module

theorem delta_cap_eq_cap_dT (C : Caps Φ W) (z : x K = 0) {m} (q : m + 1 = n) : δ m n (h.cap K C.c m x) = h.cap K C.c n (dT x) := by
  obtain rfl : m = n - 1 := by omega
  rw [h.cap_δ _ (by simp) z, funext C.succ, show (((0 : ℕ) : ℤ).negOnePow : ℤ) = 1 from rfl, one_smul, add_sub_cancel]

theorem cap_natural (C : Caps Φ W) (C' : Caps Φ U) {a b} (l : Lifts (Φ := Φ) (V := W) (W := U) a b) (z : x K = 0) (cl : dT x = 0) :
    CochainHomotopic (h.cap K (fun k => b (k + 1) ◃ C'.c k) n x) (h.cap K C.c n x ▹ a) := by
  obtain ⟨H, -, e⟩ := h.compare C C' l
  refine ⟨h.cap K H _ x, ?_⟩
  rw [h.cap_δ _ (fun k => by cases k <;> simp [lower]) z, cl, map_zero, show ((lower Nat.cast 0).negOnePow : ℤ) = -1 from rfl, zero_sub, neg_one_smul, neg_neg]
  simp only [cap, LinearMap.coe_mk, AddHom.coe_mk, fun k => sub_eq_iff_eq_add.1 (e k), Cochain.comp_add, sum_add_distrib]
  rw [add_sub_assoc]
  refine (add_zero _).symm.trans (congrArg _ (sub_eq_zero.2 ?_).symm)
  induction K + 1 <;> simp [sum_range_succ, *]

theorem cap_op (C : Caps Φ W) {T : Φ ⟶ Φ} (nat : h.Nat T.app) (z : x K = 0) (cl : dT x = 0) :
    CochainHomotopic (T.app V ◃ h.cap K C.c n x) (h.cap K C.c n x ▹ T.app W) := by
  convert h.cap_natural C C (.op T) z cl using 1
  unfold Dg.Nat at nat
  simp only [cap, LinearMap.coe_mk, AddHom.coe_mk, ← Cochain.comp_assoc_of_second_is_zero_cochain, ← nat]
  clear nat
  induction K + 1 <;> simp [sum_range_succ, *]

theorem cap_post (C : Caps Φ W) (C' : Caps Φ U) (f : W ⟶ U) (z : x K = 0) (cl : dT x = 0) :
    CochainHomotopic (h.cap K C'.c n (totalPostcompose f x)) (h.cap K C.c n x ▹ Φ.map f) := by
  convert h.cap_natural C C' (.map f) z cl using 1
  simp [cap, totalPostcompose, h.post]

theorem cap_pre (f : U ⟶ V) : h.cap K c n (totalPrecompose f x) = Φ.map f ◃ h.cap K c n x := by
  simp only [cap, totalPrecompose, LinearMap.coe_mk, AddHom.coe_mk, h.pre, Cochain.comp_assoc_of_first_is_zero_cochain]
  induction K + 1 <;> simp [sum_range_succ, *]

theorem cap_strict (C : Caps Φ W) (le : k ≤ K) (φ : V ⟶ standardResolutionTerm W (k + 1)) : h.cap K C.c k (strict k φ) = Φ.map φ ◃ C.c k := by
  refine (sum_eq_single_of_mem k (mem_range.2 (by omega)) fun j _ ne => by rw [strict_ne _ (by omega)]; simp).trans ?_
  suffices ∀ (a : ℤ) (q : a + k = k), (h.map (strict k φ k a)).comp (C.c k) q = Φ.map φ ◃ C.c k from this _ _
  intro a q
  obtain rfl : a = 0 := by omega
  rw [strict_same, h.ofHom]
end Nice

variable (B : ∀ k a b, Submodule R (V.X a ⟶ (standardResolutionTerm W k).X b)) (u : R)

def inside : Submodule R (Total V W) where
  carrier := {x | ∀ k n a b q, (x k n).v a b q ∈ B _ a b}
  zero_mem' _ _ _ _ _ := zero_mem _
  add_mem' x y k n a b q := add_mem (x k n a b q) (y k n a b q)
  smul_mem' r _ x k n a b q := Submodule.smul_mem _ r (x k n a b q)

variable (K) in
structure Kills : Prop where
  left : ∀ k a' a b, ∀ φ ∈ B k a b, V.d a' a ≫ φ ∈ B k a' b
  right : ∀ k a b b', ∀ φ ∈ B k a b, φ ≫ (standardResolutionTerm W k).d b b' ∈ B k a b'
  cob : ∀ k a b, ∀ φ ∈ B k a b, φ ≫ (dC W k).f b ∈ B _ a b
  kill : ∀ k ≤ K, ∀ a b, ∀ φ ∈ B (k + 1) a b, φ ≫ (dC W _).f b = 0 → ∃ ψ ∈ B k a b, u • φ = ψ ≫ (dC W k).f b ∧ (k = 0 → ψ = 0)

structure Extends (φ : V ⟶ standardResolutionTerm W (k + 1)) (x : Total V W) : Prop where
  closed : dT x = 0
  supp : ∀ j > k, x j = 0
  mem : x - strict k φ ∈ inside B

variable {B u} {φ ψ : V ⟶ standardResolutionTerm W (k + 1)} {x y : Total V W}

theorem strict_mem (h : ∀ a, φ.f a ∈ B _ a a) : strict k φ ∈ inside B := fun j n a b q => by
  obtain ⟨rfl, rfl⟩ | ne := em (j = k ∧ n = 0)
  · obtain rfl : a = b := by omega
    rw [strict_same, Cochain.ofHom_v]; exact h a
  · rw [strict_ne _ ne]; exact zero_mem _

theorem Kills.stair (h : Kills K B u) (le : k ≤ K) (mem : x ∈ inside B) (cl : dT x = 0) (z : ∀ j > k, x j = 0) :
    ∃ y ∈ inside B, (∀ j ≥ k, y j = 0) ∧ dT y = u ^ (k + 1) • x := by
  have top : ∀ {k} {x : Total V W}, dT x = 0 → (∀ j > k, x j = 0) → ∀ n a b q, (x k n).v a b q ≫ (dC W _).f b = 0 := fun {k x} cl z n a b q => by
    have := congr(($cl (k + 1) n).v a b q)
    simpa only [totalDifferential_apply, z _ k.lt_add_one, up, Pi.zero_apply, δ_zero, smul_zero, add_zero, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.zero_v] using this
  induction k generalizing x with
  | zero =>
    refine ⟨0, zero_mem _, fun _ _ => rfl, (map_zero _).trans (Eq.symm (funext fun j => ?_))⟩
    obtain _ | j := j
    · refine funext fun n => Cochain.ext _ _ fun a b q => ?_
      obtain ⟨ψ, -, e, o⟩ := h.kill 0 le a b _ (mem 0 n a b q) (top cl z n a b q)
      rw [o rfl, Limits.zero_comp] at e
      rw [show u ^ (0 + 1) = u from pow_one u]; exact e
    · simp [z]
  | succ k ih =>
    choose ψ m e _ using fun n a b q => h.kill _ le a b _ (mem _ n a b q) (top cl z n a b q)
    obtain ⟨y, same, ne⟩ : ∃ y : Total V W, (y k = fun n => .mk (ψ n)) ∧ ∀ j ≠ k, y j = 0 :=
      ⟨Pi.single k _, Pi.single_eq_same _ _, fun j n => Pi.single_eq_of_ne n _⟩
    have my : y ∈ inside B := fun j n a b q => by
      obtain rfl | l := eq_or_ne j k
      · rw [same]; exact m n a b q
      · rw [ne j l]; exact zero_mem _
    have md : dT y ∈ inside B := fun j n a b q => by
      rw [totalDifferential_apply, Cochain.add_v, Cochain.smul_v, δ_v _ _ (by omega) _ a b q _ _ rfl rfl, Units.smul_def]
      refine add_mem ?_ (Submodule.smul_mem _ _ (add_mem (h.right _ _ _ _ _ (my _ _ _ _ _)) (zsmul_mem (h.left _ _ _ _ _ (my _ _ _ _ _)) _)))
      obtain _ | j := j
      · exact zero_mem _
      · simp only [up, Cochain.comp_zero_cochain_v, Cochain.ofHom_v]; exact h.cob _ _ _ _ (my _ _ _ _ _)
    obtain ⟨y', m', z', e'⟩ := ih (x := u • x - dT y) (by omega) (Submodule.sub_mem _ (Submodule.smul_mem _ _ mem) md) (by simp [cl, totalDifferential_totalDifferential]) fun j l => by
      obtain _ | j := j
      · omega
      funext n
      simp only [Pi.sub_apply, Pi.smul_apply, totalDifferential_apply, ne _ l.ne', Pi.zero_apply, δ_zero, smul_zero, add_zero, up, sub_eq_zero]
      obtain rfl | l' := eq_or_ne j k
      · exact Cochain.ext _ _ fun a b q => by rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, same]; exact e n a b q
      · simp [ne j l', z (j + 1) (by omega)]
    refine ⟨y' + u ^ (k + 1) • y, add_mem m' (Submodule.smul_mem _ _ my), fun j l => by simp [z' j (by omega), ne j (by omega)], ?_⟩
    rw [map_add, e', map_smul]; module

theorem Kills.exists_extends (h : Kills (k + 1) B u) (m : ∀ a, (φ ≫ dC W _).f a ∈ B _ a a) : ∃ x, Extends B (u ^ (k + 2) • φ) x := by
  obtain ⟨y, my, z, e⟩ := h.stair le_rfl (strict_mem m) (by rw [← dT_strict_eq_strict_succ, totalDifferential_totalDifferential]) fun j l => funext fun n => strict_ne _ (by omega)
  exact ⟨strict k (u ^ (k + 2) • φ) - y, by rw [map_sub, e, map_smul, map_smul, dT_strict_eq_strict_succ, sub_self],
    fun j l => by rw [Pi.sub_apply, z j l, sub_zero]; exact funext fun n => strict_ne _ (by omega), by rw [sub_sub_cancel_left]; exact Submodule.neg_mem _ my⟩

theorem Kills.hm (h : Kills (k + 1) B u) (n : Nice Φ) (C : Caps Φ W) (a : Extends B φ x) (b : Extends B φ y) :
    CochainHomotopic (u ^ (k + 1) • n.cap (k + 1) C.c k x) (u ^ (k + 1) • n.cap (k + 1) C.c k y) := by
  obtain ⟨w, -, z, e⟩ := h.stair (x := x - y) k.le_succ (by simpa using Submodule.sub_mem _ a.mem b.mem) (by simp [a.closed, b.closed])
    fun j l => by simp [a.supp j l, b.supp j l]
  exact ⟨n.cap (k + 1) C.c _ w, by rw [n.delta_cap_eq_cap_dT C (z _ k.le_succ) (by omega), e, map_smul, map_sub, smul_sub]⟩
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
