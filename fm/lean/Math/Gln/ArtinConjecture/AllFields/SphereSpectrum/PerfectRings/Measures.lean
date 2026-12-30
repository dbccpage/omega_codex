import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.LocallyConstantFunctions
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Topology Function Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
variable {U U' U'' X k : Type} [TopologicalSpace U] [TopologicalSpace U'] [TopologicalSpace U''] [TopologicalSpace X] [Field k] [TopologicalSpace k] [DiscreteTopology k]

variable (U k) in
theorem exists_retr : ∃ r : (U → k) →ₗ[k] U → k, (∀ ψ, Continuous (r ψ)) ∧ ∀ ψ, Continuous ψ → r ψ = ψ := by
  obtain ⟨g, h⟩ := (ContinuousMap.coeFnLinearMap k : C(U, k) →ₗ[k] _).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)
  exact ⟨ContinuousMap.coeFnLinearMap k ∘ₗ g, fun ψ => (g ψ).2, fun ψ c => congrArg DFunLike.coe (LinearMap.congr_fun h ⟨ψ, c⟩)⟩

def IsSupportedOnSet (C : Set U) (I : (U → k) → k) : Prop := ∀ ψ, Continuous ψ → (∀ y ∈ C, ψ y = 0) → I ψ = 0

theorem IsSupportedOnSet.mono {C C' : Set U} {I : (U → k) → k} (h : IsSupportedOnSet C I) (s : C ⊆ C') : IsSupportedOnSet C' I := fun ψ c z => h ψ c fun y m => z y (s m)

variable (U k) in
def measSub : Submodule k (Module.Dual k (U → k)) where
  carrier := {m | (∀ ψ, m ((exists_retr U k).choose ψ) = m ψ) ∧ ∃ C, IsCompact C ∧ IsSupportedOnSet C m}
  zero_mem' := ⟨fun _ => rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩
  add_mem' := fun ⟨a, C, c, h⟩ ⟨b, C', c', h'⟩ => ⟨by simp [a, b], _, c.union c', fun ψ c z => by
    simp [h ψ c fun y m => z y (.inl m), h' ψ c fun y m => z y (.inr m)]⟩
  smul_mem' _ _ := fun ⟨a, C, c, h⟩ => ⟨by simp [a], C, c, fun ψ c z => by simp [h ψ c z]⟩

variable (U k) in
def Meas : Type := measSub U k

structure IsMeas (I : (U → k) → k) : Prop where
  lin : ∀ (c : k) φ ψ, Continuous φ → Continuous ψ → (I fun y => c * φ y + ψ y) = c * I φ + I ψ
  supp : ∃ C, IsCompact C ∧ IsSupportedOnSet C I

section
variable {Y F ι : Type} [FunLike F (Y → k) k] [LinearMapClass F k (Y → k) k] (m : F) (φ ψ : Y → k) (c : k)
theorem int_zero : (m fun _ => 0) = 0 := map_zero m
theorem int_add : (m fun y => φ y + ψ y) = m φ + m ψ := map_add m φ ψ
theorem int_sub : (m fun y => φ y - ψ y) = m φ - m ψ := map_sub m φ ψ
theorem int_mul : (m fun y => c * φ y) = c * m φ := map_smul m c φ
theorem int_mul' : (m fun y => φ y * c) = m φ * c := by simp only [mul_comm _ c, int_mul]
theorem int_sum (s : Finset ι) (f : ι → Y → k) : (m fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, m (f i) := by rw [← map_sum, Finset.sum_fn]
end

namespace Meas

instance grp : AddCommGroup (Meas U k) := inferInstanceAs (AddCommGroup (measSub U k))
instance instModule : Module k (Meas U k) := inferInstanceAs (Module k (measSub U k))
instance : FunLike (Meas U k) (U → k) k := ⟨fun m => m.1, fun _ _ h => Subtype.ext (DFunLike.coe_injective h)⟩
instance : LinearMapClass (Meas U k) k (U → k) k where
  map_add m := m.1.map_add
  map_smulₛₗ m := m.1.map_smul

variable {m n d : Meas U k} {φ ψ η : U → k} {C : Set U} {c : k}

@[ext] theorem ext (h : ∀ ψ, Continuous ψ → m ψ = n ψ) : m = n :=
  DFunLike.ext _ _ fun ψ => (m.2.1 ψ).symm.trans ((h _ ((exists_retr U k).choose_spec.1 ψ)).trans (n.2.1 ψ))

@[simp] theorem zero_apply : (0 : Meas U k) ψ = 0 := rfl
@[simp] theorem add_apply : (m + n) ψ = m ψ + n ψ := rfl
@[simp] theorem sub_apply : (m - n) ψ = m ψ - n ψ := rfl
@[simp] theorem neg_apply : (-m) ψ = -m ψ := rfl
@[simp] theorem smul_apply : (c • m) ψ = c * m ψ := rfl
@[simp] theorem sum_apply {ι : Type} (s : Finset ι) (m : ι → Meas U k) : (∑ i ∈ s, m i) ψ = ∑ i ∈ s, m i ψ :=
  map_sum (AddMonoidHom.mk' (fun m : Meas U k => m ψ) fun _ _ => rfl) m s

theorem supp (m : Meas U k) : ∃ C, IsCompact C ∧ IsSupportedOnSet C m := m.2.2

theorem _root_.ArtinAllFields.SphereSpectrum.PerfectRings.IsSupportedOnSet.congr (h : IsSupportedOnSet C m) (e : ∀ y ∈ C, φ y = ψ y) (a : Continuous φ := by fun_prop) (b : Continuous ψ := by fun_prop) : m φ = m ψ := by
  rw [← sub_eq_zero, ← int_sub]; exact h _ (a.sub b) fun y m => sub_eq_zero.2 (e y m)

irreducible_def of (I : (U → k) → k) : Meas U k := Classical.epsilon fun m => ∀ ψ, Continuous ψ → m ψ = I ψ

theorem of_apply {I : (U → k) → k} (h : IsMeas I) (hψ : Continuous ψ) : of I ψ = I ψ := by
  rw [of_def]
  obtain ⟨a, b⟩ := (exists_retr U k).choose_spec
  obtain ⟨C, c, o⟩ := h.supp
  refine Classical.epsilon_spec (p := fun m : Meas U k => ∀ ψ, Continuous ψ → m ψ = I ψ) ⟨⟨⟨⟨fun ψ => I ((exists_retr U k).choose ψ), fun φ ψ => ?_⟩, fun r ψ => ?_⟩,
    fun ψ => congrArg I (b _ (a ψ)), C, c, fun ψ c z => (congrArg I (b ψ c)).trans (o ψ c z)⟩, fun ψ c => congrArg I (b ψ c)⟩ ψ hψ
  · rw [map_add]; simpa [Pi.add_def] using h.lin 1 _ _ (a φ) (a ψ)
  · simp only [map_smul]; simpa [o (fun _ => 0) continuous_const, Pi.smul_def] using h.lin r _ (fun _ => 0) (a ψ) continuous_const

theorem continuous_fam {m : X → Meas U k} (c : IsCompact C) (o : ∀ x, IsSupportedOnSet C (m x)) (w : ∀ ψ, Continuous ψ → Continuous (m · ψ)) {ψ : X → U → k}
    (h : Continuous fun y : X × U => ψ y.1 y.2) : Continuous fun x => m x (ψ x) :=
  have a (x) : Continuous (ψ x) := h.comp (Continuous.prodMk_right x)
  continuous_iff_continuousAt.2 fun x => (w _ (a x)).continuousAt.congr ((eventually_eq_on h c x).mono fun t e => ((o t).congr e (a t) (a x)).symm)

theorem continuous_param (m : Meas U k) {ψ : X → U → k} (h : Continuous fun y : X × U => ψ y.1 y.2) : Continuous fun x => m (ψ x) :=
  let ⟨_, c, o⟩ := m.supp
  continuous_fam c (fun _ => o) (fun _ _ => continuous_const) h

syntax "cts" : tactic
macro_rules | `(tactic| cts) => `(tactic| first
  | assumption
  | fun_prop
  | ((with_reducible refine Meas.continuous_param _ ?_); cts)
  | ((with_reducible refine Continuous.fun_mul ?_ ?_) <;> cts)
  | ((with_reducible refine Continuous.fun_sub ?_ ?_) <;> cts)
  | ((with_reducible refine Continuous.fun_add ?_ ?_) <;> cts))

variable (k) in
def δ (u : U) : Meas U k := of (· u)

@[simp] theorem δ_apply {u : U} (h : Continuous ψ) : δ k u ψ = ψ u := of_apply ⟨fun _ _ _ _ _ => rfl, {u}, isCompact_singleton, fun _ _ z => z u rfl⟩ h

def push (f : U → U') (η : U → k) (m : Meas U k) : Meas U' k := of fun ψ => m fun y => ψ (f y) * η y

@[simp] theorem push_apply {f : U → U'} {ψ : U' → k} (a : Continuous f) (b : Continuous η) (h : Continuous ψ) : push f η m ψ = m fun y => ψ (f y) * η y :=
  let ⟨C, c, o⟩ := m.supp
  of_apply ⟨by simp [add_mul, mul_assoc, int_add, int_mul], _, c.image a, fun ψ c z => o _ (by fun_prop) fun y h => by simp [z _ ⟨y, h, rfl⟩]⟩ h

variable [AddCommGroup U] [Tate U] [AddCommGroup U'] [Tate U'] [AddCommGroup U''] [Tate U''] {u v : U}

theorem supp_grp (m : Meas U k) (c : IsCompact C) : ∃ K : OpenAddSubgroup U, IsCompact (K : Set U) ∧ C ⊆ K ∧ IsSupportedOnSet K m :=
  let ⟨_, d, o⟩ := m.supp
  (Tate.large _ (c.union d)).imp fun _ h => ⟨h.1, fun _ m => h.2 (.inl m), o.mono fun _ m => h.2 (.inr m)⟩

theorem measure_ext_schwartz (h : ∀ ψ, IsSch ψ → m ψ = n ψ) : m = n := by
  obtain ⟨K, c, -, o⟩ := (m - n).supp_grp isCompact_empty
  refine sub_eq_zero.1 (ext fun ψ a => ?_)
  exact (o.congr (ψ := fun y => cs k K 0 y * ψ y) fun y h => by rw [cs_zero h, one_mul]).trans (sub_eq_zero.2 (h _ ((isSch_cs c 0).mul a)))

theorem fubini (m : Meas U k) (n : Meas X k) {ψ : U → X → k} (h : Continuous fun y : U × X => ψ y.1 y.2) : (m fun y => n (ψ y)) = n fun z => m (ψ · z) := by
  obtain ⟨C, c, o⟩ := m.supp
  obtain ⟨C', c', o'⟩ := n.supp
  obtain ⟨L, s, e⟩ := exists_sep h c c'
  have a (x) : Continuous (ψ x) := h.comp (Continuous.prodMk_right x)
  have g : Continuous fun y : U × X => ∑ a ∈ s, ψ a y.2 * cs k L a y.1 := continuous_finset_sum _ fun i _ => (a i).snd'.mul continuous_cs.fst'
  rw [o.congr (fun y m => o'.congr (e y m) (a y) (g.comp (.prodMk_right y))) (n.continuous_param h) (n.continuous_param g),
    o'.congr (fun z n => o.congr (e · · z n) (h.comp (.prodMk_left z))) (m.continuous_param (h.comp continuous_swap)) (m.continuous_param (g.comp continuous_swap))]
  simp only [int_sum, int_mul, int_mul']

instance instOne : One (Meas U k) := ⟨δ k 0⟩
instance instMul : Mul (Meas U k) := ⟨fun m n => of fun ψ => m fun y => n fun z => ψ (z + y)⟩

@[simp] theorem one_apply (h : Continuous ψ) : (1 : Meas U k) ψ = ψ 0 := δ_apply h

open Pointwise in
@[simp] theorem mul_apply (h : Continuous ψ) : (m * n) ψ = m fun y => n fun z => ψ (z + y) := by
  obtain ⟨C, c, o⟩ := m.supp
  obtain ⟨C', c', o'⟩ := n.supp
  exact of_apply ⟨by simp [int_add, int_mul], _, c'.add c, fun ψ c z => o _ (by cts) fun y a => o' _ (by fun_prop) fun x b => z _ (Set.add_mem_add b a)⟩ h

macro "meas" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp (disch := cts) [int_zero, int_add, int_sub, int_mul, int_mul', int_sum, $l,*])

instance instCommRing : CommRing (Meas U k) where
  __ := grp
  mul_assoc _ _ _ := by ext; meas [add_assoc]
  one_mul _ := by ext; meas []
  mul_one _ := by ext; meas []
  zero_mul _ := by ext; meas []
  mul_zero _ := by ext; meas []
  left_distrib _ _ _ := by ext; meas []
  right_distrib _ _ _ := by ext; meas []
  mul_comm m n := by ext ψ h; rw [mul_apply h, mul_apply h, fubini m n (by fun_prop)]; simp only [add_comm]

instance instAlgebra : Algebra k (Meas U k) := .ofModule (fun _ _ _ => by ext; meas []) fun _ _ _ => by ext; meas []

@[simp] theorem algebraMap_apply (h : Continuous ψ) : algebraMap k (Meas U k) c ψ = c * ψ 0 := by meas [Algebra.algebraMap_eq_smul_one]
@[simp] theorem δ_zero : δ k (0 : U) = 1 := rfl
theorem δ_add : δ k (u + v) = δ k u * δ k v := by ext; meas [add_comm]
theorem δ_nsmul (n : ℕ) : δ k (n • u) = δ k u ^ n := by induction n <;> simp [succ_nsmul, δ_add, pow_succ, *]
theorem dif_apply (h : Continuous ψ) : ((δ k u - 1) * m) ψ = m (dif u ψ) := by unfold dif; meas []

def mass : Meas U k →ₐ[k] k := .ofLinearMap ⟨⟨fun m => m fun _ => 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (one_apply continuous_const) fun m n =>
  (mul_apply continuous_const).trans (.trans (by simp) (int_mul' m (fun _ => (1 : k)) (n fun _ => 1)))

theorem mass_apply : mass m = m fun _ => 1 := rfl

instance instNontrivial : Nontrivial (Meas U k) := (mass : Meas U k →ₐ[k] k).toRingHom.domain_nontrivial
instance (p : ℕ) [CharP k p] : CharP (Meas U k) p := charP_of_injective_algebraMap (algebraMap k _).injective p

def map (f : U →ₜ+ U') : Meas U k →ₐ[k] Meas U' k :=
  .ofLinearMap ⟨⟨push f fun _ => 1, fun _ _ => by ext; meas []⟩, fun _ _ => by ext; meas []⟩ (by ext; meas []) fun _ _ => by ext; meas []

@[simp] theorem map_apply {f : U →ₜ+ U'} {ψ : U' → k} (h : Continuous ψ) : map f m ψ = m fun y => ψ (f y) := by meas [map]
@[simp] theorem map_δ (f : U →ₜ+ U') : map f (δ k u) = δ k (f u) := by ext; meas []

def twist (χ : AddChar U k) (h : Continuous χ) : Meas U k →ₐ[k] Meas U k :=
  .ofLinearMap ⟨⟨push (fun y => y) χ, fun _ _ => by ext; meas []⟩, fun _ _ => by ext; meas []⟩ (by ext; meas []) fun _ _ => by ext; meas [χ.map_add_eq_mul, ← mul_assoc]

@[simp] theorem twist_apply {χ : AddChar U k} {c} (h : Continuous ψ) : twist χ c m ψ = m fun y => ψ y * χ y := by meas [twist]
@[simp] theorem twist_δ {χ : AddChar U k} {c} : twist χ c (δ k u) = χ u • δ k u := by ext; meas [mul_comm]

variable (k) in
def onGrp (K : AddSubgroup U) : Subalgebra k (Meas U k) where
  carrier := {m | IsSupportedOnSet K m}
  mul_mem' a b ψ c z := (mul_apply c).trans (a _ (by cts) fun _ h => b _ (by fun_prop) fun _ g => z _ (K.add_mem g h))
  add_mem' a b ψ c z := by simp [a ψ c z, b ψ c z]
  algebraMap_mem' _ ψ c z := by meas [z 0 K.zero_mem]

theorem δ_mem {K : AddSubgroup U} (h : u ∈ K) : δ k u ∈ onGrp k K := fun _ c z => (δ_apply c).trans (z u h)

variable (k) in
def aug (L : Set U) : Ideal (Meas U k) where
  carrier := {m | ∀ ψ, Continuous ψ → (∀ t ∈ L, Periodic ψ t) → m ψ = 0}
  zero_mem' _ _ _ := rfl
  add_mem' a b ψ c z := by simp [a ψ c z, b ψ c z]
  smul_mem' _ m a ψ c z := by
    have (y : _) : (m fun x => ψ (x + y)) = 0 := a _ (by fun_prop) fun t h => (z t h).add_const y
    meas [this]

theorem aug_mono {L L' : Set U} (h : L ⊆ L') : aug k L ≤ aug k L' := fun _ a ψ c z => a ψ c fun t m => z t (h m)

variable (k) in
theorem exists_fin (L : OpenAddSubgroup U) (c : IsCompact C) : ∃ s : Finset U, ∀ m : Meas U k, IsSupportedOnSet C m → m - ∑ a ∈ s, m (cs k L a) • δ k a ∈ aug k L :=
  (exists_part k L c).imp fun s e m o ψ c z => by rw [sub_apply, o.congr fun y h => e y h ψ fun t m => z t m y]; meas [mul_comm]

theorem aug_le_span (s : Finset U) : aug k (s : Set U) ≤ .span ((δ k · - 1) '' s) := fun m h => by
  obtain ⟨K, c, le, o⟩ := m.supp_grp s.finite_toSet.isCompact
  let T : C(U, k) →ₗ[k] s × U → k := ⟨⟨fun ψ y => cs k K 0 y.2 * dif y.1.1 ψ y.2, fun _ _ => by ext; simp [dif]; ring⟩, fun _ _ => by ext; simp [dif]; ring⟩
  obtain ⟨l, e⟩ : m.1 ∘ₗ ContinuousMap.coeFnLinearMap k ∈ LinearMap.range T.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    refine fun ψ z => (o.congr (φ := ψ) (ψ := fun y => cs k K 0 y * ψ y) fun y h => by rw [cs_zero h, one_mul]).trans (h _ (by fun_prop) fun t m y => ?_)
    rw [cs_per (le m) y, ← sub_eq_zero, ← mul_sub]; exact congrFun z (⟨t, m⟩, y)
  have I (t : s) : IsMeas fun ψ : U → k => l fun y => ψ y.2 * if y.1 = t then cs k K 0 y.2 else 0 :=
    ⟨fun _ _ _ _ _ => by simp only [add_mul, mul_assoc, int_add, int_mul], K, c, fun ψ _ z => (congrArg l (funext fun y => by simp +contextual [cs, z])).trans (int_zero l)⟩
  have : m = ∑ t : s, (δ k t.1 - 1) * of fun ψ : U → k => l fun y => ψ y.2 * if y.1 = t then cs k K 0 y.2 else 0 := ext fun ψ c => by
    have (t : _) : Continuous (dif t ψ) := by unfold dif; fun_prop
    simp only [sum_apply, dif_apply c, of_apply (I _) (this _), ← int_sum l]
    exact (LinearMap.congr_fun e ⟨ψ, c⟩).symm.trans (congrArg l (funext fun y => by simp [T, mul_comm]))
  rw [this]; exact sum_mem fun t _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨t, t.2, rfl⟩)

theorem dvd_iff : δ k u - 1 ∣ m ↔ ∀ ψ, Continuous ψ → Periodic ψ u → m ψ = 0 :=
  ⟨fun ⟨n, e⟩ ψ c z => by rw [e, dif_apply c, dif_eq_zero.2 z, map_zero], fun h => by
    simpa [Ideal.mem_span_singleton] using aug_le_span {u} (x := m) fun ψ c z => h ψ c (z u (by simp))⟩

theorem dirac_sub_one_dvd_of_periodic_schwartz (h : ∀ ψ, IsSch ψ → Periodic ψ u → m ψ = 0) : δ k u - 1 ∣ m := dvd_iff.2 fun ψ a z => by
  obtain ⟨K, c, s, o⟩ := m.supp_grp (isCompact_singleton (x := u))
  exact (o.congr (ψ := fun y => cs k K 0 y * ψ y) fun y h => by rw [cs_zero h, one_mul]).trans (h _ ((isSch_cs c 0).mul a) ((cs_per (s rfl)).mul z))

theorem _root_.ArtinAllFields.SphereSpectrum.PerfectRings.Wild.regular (w : Wild k u) : δ k u - 1 ∈ (Meas U k)⁰ := mem_nonZeroDivisors_iff_left.2 fun m z => measure_ext_schwartz fun φ h => by
  obtain ⟨ψ, a, rfl⟩ := h.exists_dif w
  rw [← dif_apply a.1, z]; rfl

theorem coprime (ξ : U →ₜ+ U') (w : Wild k (ξ u)) (z : ξ v = 0) (h : δ k v - 1 ∣ (δ k u - 1) * m) : δ k v - 1 ∣ m := dirac_sub_one_dvd_of_periodic_schwartz fun φ s q => by
  obtain ⟨ψ, a, rfl, b⟩ := s.exists_dif' ξ w
  rw [← dif_apply a.1]; exact dvd_iff.1 h ψ a.1 (b v z q)

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem pow_apply_per (h : IsPer ψ) : (m ^ p) (fun y => ψ y ^ p) = (m fun y => ψ (p • y)) ^ p := by
  have := h.const.continuous
  obtain ⟨L, -, z⟩ := exists_small h
  obtain ⟨C, c, o⟩ := m.supp
  obtain ⟨s, e⟩ := exists_fin k L c
  have a := Ideal.pow_mem_of_mem _ (e m o) p hp.1.pos
  rw [sub_pow_char, sum_pow_char] at a
  refine (sub_eq_zero.1 (a (ψ · ^ p) (by fun_prop) fun t m => (z t m).comp (· ^ p))).trans (.trans ?_ (congrArg (· ^ p) (sub_eq_zero.1
    (e m o (fun y => ψ (p • y)) (by fun_prop) fun t m y => by simpa using z _ (nsmul_mem m p) _)).symm))
  change (_ : Meas U k) _ = (_ : Meas U k) _ ^ p
  meas [sum_pow_char, smul_pow, ← δ_nsmul, mul_pow]

variable [PerfectRing k p] (E : Type) [Field E] [CharZero E] [Module E U] [ContinuousConstSMul E U]

def root (m : Meas U k) : Meas U k := of fun ψ => (frobeniusEquiv k p).symm (m fun y => ψ ((p : E)⁻¹ • y) ^ p)

theorem root_apply (h : Continuous ψ) : root p E m ψ = (frobeniusEquiv k p).symm (m fun y => ψ ((p : E)⁻¹ • y) ^ p) := by
  obtain ⟨C, c, o⟩ := m.supp
  refine of_apply ⟨by simp [add_pow_char, mul_pow, int_add, int_mul], _, c.image (continuous_const_smul (p : E)⁻¹), fun ψ c z => ?_⟩ h
  exact (map_eq_zero _).2 (o _ (by fun_prop) fun y h => by rw [z _ ⟨y, h, rfl⟩, zero_pow hp.1.ne_zero])

theorem root_pow (m : Meas U k) : root p E m ^ p = m := measure_ext_schwartz fun ψ h => by
  have := pow_apply_per p (m := root p E m) (ψ := fun y => (frobeniusEquiv k p).symm (ψ y)) (Eventually.mono h.per fun _ h => h.comp _)
  rw [root_apply p E (continuous_of_discreteTopology.comp' (h.1.comp' (continuous_nsmul p)))] at this
  simpa [← Nat.cast_smul_eq_nsmul E, hp.1.ne_zero] using this

theorem pow_root (m : Meas U k) : root p E (m ^ p) = m := measure_ext_schwartz fun ψ h => by
  rw [root_apply p E h.1, pow_apply_per p (h.comp ((p : E)⁻¹ • ·) ((p : E) • ·) (by simp [hp.1.ne_zero])).per]
  simp [← Nat.cast_smul_eq_nsmul E, hp.1.ne_zero]

include E in
variable (U k) in
theorem perfect : PerfectRing (Meas U k) p := ⟨bijective_iff_has_inverse.2 ⟨root p E, pow_root p E, root_pow p E⟩⟩

theorem on_root (o : IsSupportedOnSet C (m ^ p : Meas U k)) : IsSupportedOnSet (((p : E)⁻¹ • ·) '' C) m := fun ψ c z => by
  rw [← pow_root p E m, root_apply p E c]
  exact (map_eq_zero _).2 (o _ (by fun_prop) fun y h => by rw [z _ ⟨y, h, rfl⟩, zero_pow hp.1.ne_zero])

variable (X U k) in
def fam : Subalgebra k (X → Meas U k) where
  carrier := {m | (∀ ψ, Continuous ψ → Continuous (m · ψ)) ∧ ∃ C, IsCompact C ∧ ∀ x, IsSupportedOnSet C (m x)}
  mul_mem' {m n} := fun ⟨a, C, c, o⟩ ⟨b, C', c', o'⟩ => by
    obtain ⟨K, d, s⟩ := Tate.large _ (c.union c')
    refine ⟨fun ψ h => ?_, K, d, fun x => (onGrp k K.1).mul_mem ((o x).mono fun _ m => s (.inl m)) ((o' x).mono fun _ m => s (.inr m))⟩
    simp only [Pi.mul_apply, mul_apply h]
    exact continuous_fam c o a (continuous_fam c' (fun _ => o' _) (fun ψ h => (b ψ h).fst') (by fun_prop))
  add_mem' := fun ⟨a, C, c, o⟩ ⟨b, C', c', o'⟩ => ⟨fun ψ h => (a ψ h).add (b ψ h), _, c.union c', fun x ψ c z => by
    simp [o x ψ c fun y m => z y (.inl m), o' x ψ c fun y m => z y (.inr m)]⟩
  algebraMap_mem' c := ⟨fun ψ _ => continuous_const (y := algebraMap k (Meas U k) c ψ), (algebraMap k (Meas U k) c).supp.imp fun _ h => ⟨h.1, fun _ => h.2⟩⟩

include E in
theorem fam_perfect {m : X → Meas U k} : m ^ p ∈ fam U X k → m ∈ fam U X k := fun ⟨a, C, c, o⟩ =>
  ⟨fun ψ h => ((continuous_of_discreteTopology (f := (frobeniusEquiv k p).symm)).comp (a (fun y => ψ ((p : E)⁻¹ • y) ^ p) (by fun_prop))).congr fun x =>
    (root_apply p E h).symm.trans (congrArg (· ψ) (pow_root p E (m x))), _, c.image (continuous_const_smul _), fun x => on_root p E (o x)⟩

end Meas
end ArtinAllFields.SphereSpectrum.PerfectRings
