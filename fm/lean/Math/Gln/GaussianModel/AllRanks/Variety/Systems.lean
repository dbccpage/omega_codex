import Gln.GaussianModel.QuaternionForms.Length.Rank.Field
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers
import Gln.GaussianModel.Foundations.ChargedBits.Covariances

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

class Consts (K F : Type) [OpField K] [OpField F] where
  hom : K →ₒ F

variable {K F : Type} [OpField K] [OpField F] [Consts K F]

variable (K F) in
def emb : K →ₒ F := Consts.hom

instance (priority := 80) Consts.module : Module Kᵐᵒᵖ F := .compHom F (emb K F).toRingHom.op

@[simp] theorem smul_eq (c : Kᵐᵒᵖ) (z : F) : c • z = z * emb K F c.unop := rfl

instance (priority := 80) Consts.comm : SMulCommClass F Kᵐᵒᵖ F := ⟨fun _ _ _ => (mul_assoc ..).symm⟩

variable (K F) in
class Serves : Prop where
  out : (emb K F).toNHom.Serves

structure IsPoints {Ω : Type} (U : Ultrafilter Ω) (p : Ω → F → K) : Prop where
  const (a) : Tendsto (fun ω => p ω (emb K F a) - a) U (𝓝 0)
  add (s t) : Tendsto (fun ω => p ω (s + t) - (p ω s + p ω t)) U (𝓝 0)
  mul (s t) : Tendsto (fun ω => p ω (s * t) - p ω s * p ω t) U (𝓝 0)
  smul (g : 𝔖) (s) : Tendsto (fun ω => p ω (g • s) - g • p ω s) U (𝓝 0)
  lies (s) : Lies univ (p · s)

variable (K F) in
class HasPoints : Prop extends Serves K F where
  points : ∃ (Ω : Type) (U : Ultrafilter Ω) (p : Ω → F → K), IsPoints U p

def ev : F →+* F := moveHom GaussianFoundations.TestsBoundedBy.even

def od : F →+* F := moveHom GaussianFoundations.TestsBoundedBy.odd

def tens (S T : Set F) : Set F := ev '' S * od '' T

variable (K) in
def ideal (y : F) : Submodule Kᵐᵒᵖ F := ⟨⟨⟨{z | y ∣ z}, dvd_add⟩, dvd_zero y⟩, fun _ _ h => Dvd.dvd.mul_right h _⟩

@[simp] theorem mem_ideal {y z : F} : z ∈ ideal K y ↔ y ∣ z := .rfl

variable (K) in
def excess (Λ : ℝ) (S T : Set F) : ℝ :=
  sInf {c | ∃ (y : F) (r : ℝ), 0 ≤ r ∧ Rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ T ⊔ ideal K y) ≤ .ofReal (Λ * r) ∧ r + ‖y‖ = c}

variable (K F) in
structure Ray (e : ℕ) (μ δ : ℝ) where
  V : ℕ × ℕ → Set F
  one_mem (k) : 1 ∈ V k
  finite (k) : (V k).Finite
  trivial : {k | V k ≠ 1}.Finite
  apart : Pairwise fun k k' => ∀ a ∈ V k, ∀ b ∈ V k', a ⫫ b
  rich {l k} : k < 2 ^ l → 1 - δ / 2 ^ l ≤ excess K (μ / 2 ^ (e * l)) (V (l, k)) ∅

def Ray.prod {e μ δ} (R : Ray K F e μ δ) : Set F := {z | ∃ L : List (ℕ × ℕ), L.Nodup ∧ z ∈ (L.map R.V).prod}

variable {y y' s : F} {S S' T T' : Set F} {Λ Λ' r c : ℝ}

theorem ideal_mono (h : y' ∣ y) : ideal K y ≤ ideal K y' := fun _ => h.trans

@[simp] theorem ideal_zero : ideal K (0 : F) = ⊥ := by ext; simp

@[simp] theorem ideal_one : ideal K (1 : F) = ⊤ := by ext; simp

theorem exists_gcd (a b : F) : ∃ y : F, y * a = a ∧ y * b = b ∧ ‖y‖ ≤ ‖a‖ + ‖b‖ := by
  obtain ⟨u, h⟩ := OpField.regular a
  obtain ⟨v, k⟩ := OpField.regular ((1 - a * u) * b)
  refine ⟨a * u + (1 - a * u) * b * (v * (1 - a * u)), ?_, ?_, norm_add_le_of_le (rank_mul_le_left ..) (rank_mul_le_mid ..)⟩
  · linear_combination (norm := noncomm_ring) (1 - (1 - a * u) * b * v) * h
  · linear_combination (norm := noncomm_ring) k

theorem exists_gcd_left (a b : F) : ∃ y : F, a * y = a ∧ b * y = b ∧ ‖y‖ ≤ ‖a‖ + ‖b‖ := by
  obtain ⟨u, h⟩ := OpField.regular a
  obtain ⟨v, k⟩ := OpField.regular (b * (1 - u * a))
  refine ⟨u * a + (1 - u * a) * v * b * (1 - u * a), ?_, ?_, norm_add_le_of_le (rank_mul_le_right ..) (rank_mul_le_mid ..)⟩
  · linear_combination (norm := noncomm_ring) h * (1 - v * b * (1 - u * a))
  · linear_combination (norm := noncomm_ring) k

variable (K) in
theorem exists_ideal_sup (a b : F) : ∃ y : F, ideal K a ≤ ideal K y ∧ ideal K b ≤ ideal K y ∧ ‖y‖ ≤ ‖a‖ + ‖b‖ :=
  (exists_gcd a b).imp fun _ ⟨h, k, l⟩ => ⟨ideal_mono ⟨_, h.symm⟩, ideal_mono ⟨_, k.symm⟩, l⟩

theorem excess_le (p : 0 ≤ r) (h : Rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ T ⊔ ideal K y) ≤ .ofReal (Λ * r)) : excess K Λ S T ≤ r + ‖y‖ :=
  csInf_le ⟨0, by rintro _ ⟨y, r, p, -, rfl⟩; positivity⟩ ⟨y, r, p, h, rfl⟩

theorem le_excess (h : ∀ (y : F) (r : ℝ), 0 ≤ r → Rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ T ⊔ ideal K y) ≤ .ofReal (Λ * r) → c ≤ r + ‖y‖) :
    c ≤ excess K Λ S T :=
  le_csInf ⟨_, 1, 0, le_rfl, by simp, rfl⟩ (by rintro _ ⟨y, r, p, k, rfl⟩; exact h y r p k)

theorem exists_of_excess_lt (h : excess K Λ S T < c) :
    ∃ (y : F) (r : ℝ), 0 ≤ r ∧ Rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ T ⊔ ideal K y) ≤ .ofReal (Λ * r) ∧ r + ‖y‖ < c := by
  contrapose! h; exact le_excess h

@[simp] theorem excess_nonneg : 0 ≤ excess K Λ S T := le_excess fun _ _ _ _ => by positivity

theorem excess_le_norm (h : S ⊆ ↑(span Kᵐᵒᵖ T ⊔ ideal K y)) : excess K Λ S T ≤ ‖y‖ := by
  simpa using excess_le (Λ := Λ) le_rfl ((Rk.eq_zero (span_le.2 h)).trans_le bot_le)

@[simp] theorem excess_le_one : excess K Λ S T ≤ 1 := by simpa using excess_le_norm (K := K) (Λ := Λ) (S := S) (T := T) (y := 1) (by simp)

theorem excess_eq_zero (h : S ⊆ span Kᵐᵒᵖ T) : excess K Λ S T = 0 :=
  le_antisymm (by simpa using excess_le_norm (K := K) (Λ := Λ) (S := S) (T := T) (y := 0) (by simpa)) excess_nonneg

theorem excess_le_of_span (h : S ⊆ span Kᵐᵒᵖ S') (k : T' ⊆ span Kᵐᵒᵖ T) (l : Λ' ≤ Λ := by exact le_rfl) :
    excess K Λ S T ≤ excess K Λ' S' T' :=
  le_excess fun _ _ p e => excess_le p <| (Rk.mono (span_le.2 h) (sup_le_sup_right (span_le.2 k) _)).trans (e.trans (by gcongr))

@[gcongr] theorem excess_mono (l : Λ' ≤ Λ) (h : S ⊆ S') (k : T' ⊆ T) : excess K Λ S T ≤ excess K Λ' S' T' :=
  excess_le_of_span (h.trans subset_span) (k.trans subset_span) l

theorem excess_le_mul (l : 1 ≤ c) : excess K Λ S T ≤ c * excess K (Λ * c) S T := by
  rw [← div_le_iff₀' (by positivity)]
  refine le_excess fun y r p e => (div_le_iff₀' (by positivity)).2 ((excess_le (by positivity) (mul_assoc Λ c r ▸ e)).trans ?_)
  nlinarith [norm_nonneg y]

theorem excess_le_add {A B : Set F} (h : ∀ Y : Submodule Kᵐᵒᵖ F, Rk (span Kᵐᵒᵖ A) (span Kᵐᵒᵖ B ⊔ Y) ≤
    Rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ T ⊔ Y) + Rk (span Kᵐᵒᵖ S') (span Kᵐᵒᵖ T' ⊔ Y)) : excess K Λ A B ≤ excess K Λ S T + excess K Λ S' T' := by
  refine sub_le_iff_le_add.1 (le_excess fun y r p e => sub_le_comm.1 (le_excess fun y' r' p' e' => ?_))
  obtain ⟨z, a, b, n⟩ := exists_ideal_sup K y y'
  have : excess K Λ A B ≤ r + r' + ‖z‖ := excess_le (by positivity) <| (h _).trans <| by
    grw [← ENNReal.ofReal_mul' (add_nonneg p p') |>.symm.le, ENNReal.ofReal_add p p', mul_add, ← ENNReal.ofReal_mul' p, ← ENNReal.ofReal_mul' p', ← e, ← e']
    gcongr
  linarith

theorem excess_triangle (S S' T : Set F) : excess K Λ S T ≤ excess K Λ S S' + excess K Λ S' T :=
  excess_le_add fun Y => (Rk.triangle _ (span Kᵐᵒᵖ S' ⊔ Y) _).trans <| add_le_add le_rfl <|
    (Rk.sup_le_add ..).trans (by simp [Rk.eq_zero (le_sup_right (b := Y))])

theorem excess_union_le (S S' T : Set F) : excess K Λ (S ∪ S') T ≤ excess K Λ S T + excess K Λ S' (S ∪ T) :=
  excess_le_add fun Y => by simp [Submodule.span_union, Rk.sup_left, sup_assoc]

theorem excess_union (S S' T : Set F) : excess K Λ (S ∪ S') T ≤ excess K Λ S T + excess K Λ S' T :=
  (excess_union_le ..).trans (by gcongr; simp)

theorem excess_biUnion {ι : Type*} (s : Finset ι) (S : ι → Set F) (T : Set F) : excess K Λ (⋃ i ∈ s, S i) T ≤ ∑ i ∈ s, excess K Λ (S i) T := by
  classical
  induction s using Finset.induction with
  | empty => simp [excess_eq_zero]
  | insert a s n h => grw [Finset.set_biUnion_insert, Finset.sum_insert n, excess_union, h]

theorem excess_iUnion {ι : Type*} [Fintype ι] (S : ι → Set F) (T : Set F) : excess K Λ (⋃ i, S i) T ≤ ∑ i, excess K Λ (S i) T := by
  simpa using excess_biUnion (K := K) (Λ := Λ) .univ S T

variable (K) in
@[simps] def lmul (s : F) : F →ₗ[Kᵐᵒᵖ] F := ⟨⟨(s * ·), mul_add s⟩, fun _ _ => (mul_assoc ..).symm⟩

theorem excess_lmul (s : F) (S T : Set F) : excess K Λ ((s * ·) '' S) ((s * ·) '' T) ≤ excess K Λ S T := by
  refine le_excess fun y r p e => (excess_le (y := s * y) p (le_trans ?_ ((Rk.map_le (lmul K s) _ _).trans e))).trans ?_
  · rw [Submodule.map_sup, Submodule.map_span, Submodule.map_span]
    exact Rk.mono le_rfl (sup_le_sup_left (Submodule.map_le_iff_le_comap.2 fun _ => mul_dvd_mul_left s) _)
  · grw [rank_mul_le_right]

section
variable {A B M N : Type} [Ring A] [Ring B] [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N] {G : Gauge A} {G' : Gauge B}

theorem gauge_compare {ι : Type*} {Φ : ι → Submodule A M} {Ψ : ι → Submodule B N} {Y Y'} {a b : ℝ≥0∞}
    (h : ∀ i (t : Finset ι), a * G (Φ i) (t.sup Φ ⊔ Y) ≤ b * G' (Ψ i) (t.sup Ψ ⊔ Y')) : a * G (⨆ i, Φ i) Y ≤ b * G' (⨆ i, Ψ i) Y' := by
  classical
  have k (t : Finset ι) : a * G (t.sup Φ) Y ≤ b * G' (t.sup Ψ) Y' := by
    induction t using Finset.induction with
    | empty => simp
    | insert i t _ k => simp only [Finset.sup_insert, sup_comm (Φ i), sup_comm (Ψ i), Gauge.sup_left, mul_add]; exact add_le_add k (h ..)
  simp only [iSup_eq_iSup_finset Φ, ← Finset.sup_eq_iSup]
  rw [G.iSup_left (Monotone.directed_le fun _ _ => Finset.sup_mono), ENNReal.mul_iSup]
  exact iSup_le fun t => (k t).trans (by gcongr; exact Finset.sup_le fun i _ => le_iSup Ψ i)

end

variable {K' F' M N : Type} [OpField K'] [OpField F'] [Consts K' F'] [AddCommGroup M] [AddCommGroup N] [Module Kᵐᵒᵖ M] [Module K'ᵐᵒᵖ N]

omit [Consts K F] in
theorem map_mem_span (ψ : K →+* K') (f : M →+ N) (h : ∀ (a : K) x, f (op a • x) = op (ψ a) • f x) {T : Set M} {x} (m : x ∈ span Kᵐᵒᵖ T) :
    f x ∈ span K'ᵐᵒᵖ (f '' T) := by
  induction m using Submodule.span_induction with
  | mem x m => exact subset_span ⟨x, m, rfl⟩
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | smul a x _ m => exact h a.unop x ▸ Submodule.smul_mem _ _ m

theorem Rk_image_le (ψ : K →+* K') (f : M →+ N) (h : ∀ (a : K) x, f (op a • x) = op (ψ a) • f x) (S : Set M) {Y : Submodule Kᵐᵒᵖ M}
    {Y' : Submodule K'ᵐᵒᵖ N} (k : ∀ x ∈ Y, f x ∈ Y') : Rk (span K'ᵐᵒᵖ (f '' S)) Y' ≤ Rk (span Kᵐᵒᵖ S) Y := by
  let g : M →ₛₗ[ψ.op] N := ⟨f.toAddHom, fun a => h a.unop⟩
  have := gauge_compare (G := Rk) (G' := Rk) (Φ := fun x : S => K'ᵐᵒᵖ ∙ f x) (Ψ := fun x : S => Kᵐᵒᵖ ∙ x.1) (Y := Y') (Y' := Y) (a := 1) (b := 1) fun x t => by
    have l : (t.sup fun x => Kᵐᵒᵖ ∙ x.1) ⊔ Y ≤ ((t.sup fun x => K'ᵐᵒᵖ ∙ f x) ⊔ Y').comap g := sup_le
      (Finset.sup_le fun x m => (Submodule.span_singleton_le_iff_mem ..).2 <| Submodule.mem_sup_left <|
        Finset.le_sup (f := fun x : S => K'ᵐᵒᵖ ∙ f x) m (Submodule.mem_span_singleton_self _)) fun x m => Submodule.mem_sup_right (k x m)
    rw [one_mul, one_mul, Rk_span x.1]
    exact le_iInf₂ fun a m => (Bezout.Rk_span_le (a := ψ a) (by rw [← h]; exact l m)).trans (by rw [Bezout.rkOf_hom]; rfl)
  simpa [← Submodule.span_range_eq_iSup, image_eq_range] using this

theorem excess_image_le (ψ : K →+* K') (φ : F →+* F') (h : ∀ a, φ (emb K F a) = emb K' F' (ψ a)) (S T : Set F) :
    excess K' Λ (φ '' S) (φ '' T) ≤ excess K Λ S T := by
  have k (a : K) (x : F) : φ.toAddMonoidHom (op a • x) = op (ψ a) • φ.toAddMonoidHom x := by simp [h]
  refine le_excess fun y r p e => (excess_le (y := φ y) p (le_trans (Rk_image_le ψ _ k S fun x m => ?_) e)).trans_eq
    (congrArg _ (Bezout.rkOf_hom φ y))
  obtain ⟨a, l, b, n, rfl⟩ := Submodule.mem_sup.1 m
  exact map_add φ.toAddMonoidHom a b ▸ Submodule.add_mem_sup (map_mem_span ψ _ k l) (map_dvd φ n)

@[simp] theorem excess_copy (g : 𝔖) (S T : Set F) : excess K Λ ((g • ·) '' S) ((g • ·) '' T) = excess K Λ S T := by
  have h (g : 𝔖) (S T : Set F) : excess K Λ ((g • ·) '' S) ((g • ·) '' T) ≤ excess K Λ S T :=
    excess_image_le (MulSemiringAction.toRingHom 𝔖 K g) (MulSemiringAction.toRingHom 𝔖 F g) (by simp) S T
  exact (h ..).antisymm (le_trans (by simp [-image_smul, image_image]) (h g⁻¹ _ _))

end Grand.Variety
