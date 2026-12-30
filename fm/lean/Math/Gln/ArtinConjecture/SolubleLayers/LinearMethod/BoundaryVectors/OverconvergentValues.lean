import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Integration
noncomputable section
open Filter Topology Function IsLocalRing
namespace ArtinSoluble.L.Vec.CoefficientExtension₂
open Bdry

section
variable {α R S : Type} [CommRing R] [CommRing S] [Algebra S R] {I : Ideal R} {T : R} {c c' m : ℕ} {x y : α → Bdry I T} {a b : Bdry I T}

theorem smul_eq (s : S) (a : Bdry I T) : s • a = algebraMap R _ (algebraMap S R s) * a := by
  rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def]
theorem over_smul (s : S) (h : a.Over c m) : (s • a).Over c m := smul_eq s a ▸ h.smul _
theorem null_mono (h : Bdry.Null c x) (k : c ≤ c') : Bdry.Null c' x :=
  ⟨h.1.imp fun _ h i => (h i).mono k le_rfl, fun j => (h.2 j).mono fun _ h => h.mono k le_rfl⟩
theorem null_add (h : Bdry.Null c x) (k : Bdry.Null c y) : Bdry.Null c (x + y) := by
  obtain ⟨⟨m, a⟩, n, b⟩ := And.intro h.1 k.1
  exact ⟨⟨m ⊔ n, fun i => ((a i).mono le_rfl le_sup_left).add ((b i).mono le_rfl le_sup_right)⟩,
    fun j => ((h.2 j).and (k.2 j)).mono fun i h => by simpa [mul_add] using h.1.add h.2⟩

theorem exists_mat [IsNoetherianRing R] [IsAdicComplete (Ideal.span {T}) R] (h : Bdry.Null c x) {M : α → α → R}
    (hM : ∀ a k, ∀ᶠ b in cofinite, M a b ∈ I ^ k) : ∃ y, Bdry.Null (c + 1) y ∧
      ∀ b, Tends (c + 1) (fun s : Finset α => ∑ a ∈ s, algebraMap R _ (M a b) * x a) atTop (y b) := by
  replace h := null_mono h c.le_succ
  obtain ⟨m, hm⟩ := h.1
  choose y _ l using fun b => (h.mul_left (m := 0) fun a => over_algebraMap (M a b)).exists_sum
  refine ⟨y, ⟨⟨m, fun b => (l b).over (.of_forall fun s => .sum _ fun a _ => (hm a).smul _)⟩, fun j => ?_⟩, l⟩
  filter_upwards [(eventually_cofinite.1 (h.2 j)).eventually_all.2 fun a _ => hM a (j + m)] with b hb
  have this (a) : Bdry.Over (c + 1) 0 (inv I T ^ j * (algebraMap R _ (M a b) * x a)) := by
    by_cases k : Bdry.Over (c + 1) 0 (inv I T ^ j * x a)
    · rw [mul_left_comm]; exact k.smul _
    obtain ⟨z, hz, e⟩ := (hm a).exists_eq
    convert (over_term (c := c + 1) (m := 0) (j := j + m) (hb a k) (by nlinarith)).mul hz using 1
    rw [e]; ring
  obtain ⟨s, hs⟩ := (l b j).exists
  simpa [← Finset.mul_sum, mul_sub] using (Bdry.Over.sum s fun a _ => this a).sub hs

theorem norm_of_mem [Regular I T] {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] {e : R → C} {t : C} {ρ : ℝ}
    (h : Conv I T c e t) (hρ : ∀ r ∈ I, ‖e r‖ ≤ ρ) (ha : a.Over c m) (k : a ∈ ideal I T) : ‖val e t a‖ ≤ ρ / ‖t‖ ^ (c + m) := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨f, rfl⟩ := h.hom
  have t0 := h.pos
  rw [← (h.hasSum hb).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_
  rw [smul_eq_mul, inv_mul_eq_div, norm_div, norm_pow]
  cases n with
  | zero =>
    have : b 0 ∈ I ^ 1 := (term_mem_iff (T := T) (j := m)).1 (by simpa [Submodule.sub_mem_iff_right _ k] using hb.sub_mem 1)
    replace := hρ _ (pow_one I ▸ this)
    exact div_le_div₀ ((norm_nonneg _).trans this) this (by positivity) (pow_le_pow_of_le_one t0.le h.norm_lt.le (by omega))
  | succ n =>
    have : ‖f (b (n + 1))‖ ≤ ρ * ‖t‖ ^ (c * n) := by
      refine Submodule.mul_induction_on (C := fun r => ‖f r‖ ≤ ρ * ‖t‖ ^ (c * n)) (pow_succ' I n ▸ hb.mem (n + 1)) (fun x hx y hy => ?_) fun x y a b => Pow.add_le a b (map_add ..)
      rw [map_mul]; exact norm_mul_le_of_le (hρ x hx) (h.norm_e_le hy)
    grw [this]; exact le_of_eq (by field_simp; ring)

end

variable {p : ℕ} [Fact p.Prime] {α G Λ C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]
  [CompleteSpace C] {E : Edge p G} {ι : Λ →+* C} {x y : α → E.𝔸 Λ}

variable (E Λ α) in
def nulls : Submodule Λ (α → E.𝔸 Λ) where
  carrier := {x | ∃ c, Bdry.Null c x}
  zero_mem' := ⟨0, ⟨0, fun _ => over_zero⟩, by simp [over_zero]⟩
  add_mem' := fun ⟨c, h⟩ ⟨d, k⟩ => ⟨c ⊔ d, null_add (null_mono h le_sup_left) (null_mono k le_sup_right)⟩
  smul_mem' s x := fun ⟨c, h⟩ => ⟨c, by
    simpa only [← smul_eq, Pi.smul_def] using h.mul_left (m := 0) fun _ => over_algebraMap (algebraMap Λ _ s)⟩

variable (hι : IsPoint ι)
include hι

variable (E) in
theorem val_zero : ∀ᶠ χ in E.near C, E.val ι 0 χ = 0 := (E.eventually_conv hι 0).mono fun _ h => h.val_zero

theorem val_add (h : x ∈ nulls α Λ E) (k : y ∈ nulls α Λ E) :
    ∀ᶠ χ in E.near C, ∀ a, E.val ι (x a + y a) χ = E.val ι (x a) χ + E.val ι (y a) χ := by
  obtain ⟨⟨c, ⟨_, h⟩, -⟩, d, ⟨_, k⟩, -⟩ := And.intro h k
  exact (E.eventually_conv hι (c ⊔ d)).mono fun _ o a => o.val_add ((h a).mono le_sup_left le_rfl) ((k a).mono le_sup_right le_rfl)

theorem val_mul (h : x ∈ nulls α Λ E) :
    ∀ᶠ χ in E.near C, ∀ (r : Iwasawa Λ G) a, E.val ι (algebraMap _ _ r * x a) χ = ev ι r χ * E.val ι (x a) χ := by
  obtain ⟨c, ⟨_, h⟩, -⟩ := h
  exact (E.eventually_conv hι c).mono fun _ o r a =>
    (o.val_mul (m := 0) (over_algebraMap r) (h a)).trans (congrArg (· * _) (o.val_algebraMap r))

theorem val_smul (h : x ∈ nulls α Λ E) : ∀ᶠ χ in E.near C, ∀ (r : Λ) a, E.val ι (r • x a) χ = ι r * E.val ι (x a) χ :=
  (val_mul hι h).mono fun _ h r a => by rw [smul_eq, h, ev_algebraMap]

theorem val_lin {σ : Type} (s : Finset σ) (r : σ → Λ) {x : σ → α → E.𝔸 Λ} (h : ∀ i, x i ∈ nulls α Λ E) :
    ∀ᶠ χ in E.near C, ∀ a, E.val ι ((∑ i ∈ s, r i • x i) a) χ = ∑ i ∈ s, ι (r i) * E.val ι (x i a) χ := by
  induction s using Finset.cons_induction with
  | empty => exact (val_zero E hι).mono fun _ h _ => h
  | cons i s _ ih =>
    filter_upwards [ih, val_smul hι (h i), val_add hι (Submodule.smul_mem _ (r i) (h i))
      (Submodule.sum_smul_mem _ (t := s) r fun i _ => h i)] with χ h1 h2 h3 a
    rw [Finset.sum_cons, Finset.sum_cons, Pi.add_apply, h3, h1, Pi.smul_apply, h2]

theorem val_field {C' : Type} [NormedField C'] (f : C →+* C') (hf) (x : E.𝔸 Λ) (χ : Chars G C) :
    E.val (f.comp ι) x (Chars.map f hf χ) = f (E.val ι x χ) := by
  have c := (AddMonoidHomClass.isometry_of_norm f hf).isClosedEmbedding
  have e (a) : ev (f.comp ι) a (Chars.map f hf χ) = f (ev ι a χ) := by
    obtain ⟨M, _, _, _, h⟩ := hι
    refine Tendsto.limUnder_eq (((c.continuous.tendsto _).comp
      (Integ.tendsto_riemannSum_integral (ι := ι) (M := M) (by simpa using h 0) (Chars.continuous_val χ) a)).congr fun U => ?_)
    simp only [comp, Integ.riemannSum₃, Integ.S_mapDomain]
    simp [Integ.S, map_finsuppSum]; rfl
  unfold Edge.val Bdry.val
  split_ifs
  · rw [c.map_tsum _]; simp [e]
  · simp

theorem norm_ev {ρ : ℝ} {χ : Chars G C} (h1 : ∀ a, ‖ι a‖ ≤ 1) (h : ∀ a ∈ maximalIdeal Λ, ‖ι a‖ ≤ ρ)
    (k : ∀ d ∈ E.D, E.ℓ d = 1 → ‖(χ d : C) - 1‖ ≤ ρ) : ∀ r ∈ E.I Λ, ‖ev ι r χ‖ ≤ ρ := by
  let J : Ideal (Iwasawa Λ G) := {
    carrier := {r | ‖hι.evHom χ r‖ ≤ ρ}
    zero_mem' := by simpa only [Set.mem_setOf_eq, map_zero] using h 0 (zero_mem _)
    add_mem' a b := Pow.add_le a b (map_add ..)
    smul_mem' a r h := by
      rw [Set.mem_setOf_eq, smul_eq_mul, map_mul, ← one_mul ρ]; exact norm_mul_le_of_le (norm_ev_le h1 a χ) h }
  refine fun r hr => E.I_le (J := J) (fun a ha => ?_) (fun d a b => ?_) hr <;> show ‖hι.evHom χ _‖ ≤ ρ
  · simpa [ev_algebraMap ι a χ] using h a ha
  · rw [map_sub, map_one]; simpa [ev_of ι d χ] using k d a b

end ArtinSoluble.L.Vec.CoefficientExtension₂
