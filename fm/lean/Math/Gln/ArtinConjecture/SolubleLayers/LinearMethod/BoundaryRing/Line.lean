import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LocalHolomorphy
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Laurent
open Filter Topology
noncomputable section
namespace ArtinSoluble.L
open Chars Laurent
variable {p : ℕ} [hp : Fact p.Prime] {G C : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] {r ρ M : ℝ} {x : C}

namespace Laurent
variable {F : C → C}

def Ann (ρ : ℝ) (F : C → C) : Prop := ∀ r < 1, UnifLim (laurentMonomials C) {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ r} F

theorem Ann.mono (h : Ann ρ F) (k : ρ ≤ r) : Ann r F := fun s hs => (h s hs).mono fun _ h => ⟨k.trans h.1, h.2⟩

variable (C) in
theorem eventually_rim_lt_norm (h : ρ < 1) : ∀ᶠ x in normFromBelowFilter C 1, ρ < ‖x‖ ∧ ‖x‖ < 1 := (rim_hasBasis_annuli 1).mem_of_mem h

theorem eventually_rim_forall_norm_le {P : C → Prop} (h : ∀ᶠ x in normFromBelowFilter C 1, P x) : ∀ᶠ x in normFromBelowFilter C 1, ∀ y, ‖x‖ ≤ ‖y‖ → ‖y‖ < 1 → P y :=
  let ⟨_, h, k⟩ := (rim_hasBasis_annuli 1).eventually_iff.1 h
  (eventually_rim_lt_norm C h).mono fun _ h _ a b => k ⟨h.1.trans_le a, b⟩

theorem padicInt_continuousMonoidHom_ext {H : Type} [Monoid H] [TopologicalSpace H] [T2Space H] (f g : Multiplicative ℤ_[p] →ₜ* H)
    (h : f (.ofAdd 1) = g (.ofAdd 1)) (a : ℤ_[p]) : f (.ofAdd a) = g (.ofAdd a) :=
  PadicInt.denseRange_natCast.induction_on a (isClosed_eq (f.continuous.comp continuous_ofAdd) (g.continuous.comp continuous_ofAdd))
    fun n => by rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, h]

variable [IsUltrametricDist C] [IsAlgClosed C]

theorem glue {P : (ℤ → C) → Prop} (h0 : x ≠ 0) (hρ : ρ ≤ ‖x‖) (h1 : ‖x‖ < 1)
    (h : ∀ r < 1, ‖x‖ ≤ r → ∃ a, P a ∧ ∀ y : C, ρ ≤ ‖y‖ ∧ ‖y‖ ≤ r → HasSum (fun m => a m * y ^ m) (F y)) :
    ∃ a, P a ∧ ∀ y : C, ρ ≤ ‖y‖ → ‖y‖ < 1 → HasSum (fun m => a m * y ^ m) (F y) := by
  obtain ⟨a, hP, ha⟩ := h _ h1 le_rfl
  refine ⟨a, hP, fun y y0 y1 => ?_⟩
  obtain ⟨b, -, hb⟩ := h _ (max_lt h1 y1) (le_max_left _ _)
  rw [(round fun s => ρ ≤ s ∧ s ≤ ‖x‖).rot.unique (fun m => ⟨x, ⟨hρ, le_rfl⟩, zpow_ne_zero _ h0⟩) ha
    fun z h => hb z ⟨h.1, le_max_of_le_left h.2⟩]
  exact hb y ⟨y0, le_max_right _ _⟩

theorem Ann.exists_series [CompleteSpace C] (h : Ann ‖x‖ F) (h0 : x ≠ 0) (h1 : ‖x‖ < 1) :
    ∃ a : ℤ → C, ∀ y : C, ‖x‖ ≤ ‖y‖ → ‖y‖ < 1 → HasSum (fun m => a m * y ^ m) (F y) :=
  (glue (P := fun _ => True) h0 le_rfl h1 fun r hr _ =>
    ((round fun s => ‖x‖ ≤ s ∧ s ≤ r).exists_laurent (by simp [h0]) (h r hr)).imp fun _ h => ⟨trivial, h⟩).imp fun _ h => h.2

end Laurent

namespace Edge
variable (E : Edge p G) {χ δ : Chars G C} {f : Chars G C → C} {c : ℕ}

def line (x : C) : Chars G C := Classical.epsilon fun χ => E.t χ = x ∧ ∀ g, E.ℓ g = 1 → χ g = 1

def centre (χ : Chars G C) : Chars G C := χ / E.line (E.t χ)

theorem centre_mul_line (χ : Chars G C) : E.centre χ * E.line (E.t χ) = χ := div_mul_cancel _ _

variable [IsFiniteZpModule p G]

theorem exists_γ_pow : ∃ s : Multiplicative ℤ_[p] →ₜ* G, s (.ofAdd 1) = E.γ ∧
    ∀ a : ℤ_[p], (E.ℓ (s (.ofAdd a))).toAdd = a * (E.ℓ E.γ).toAdd := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_zpow (p := p) E.γ
  exact ⟨s, hs, padicInt_continuousMonoidHom_ext (E.ℓ.comp s) ⟨.mk' (fun a => .ofAdd ((a.toAdd : ℚ_[p]) * (E.ℓ E.γ).toAdd)) fun a b => by simp [add_mul],
    continuous_ofAdd.comp ((continuous_subtype_val.comp continuous_toAdd).mul continuous_const)⟩
    ((congrArg E.ℓ hs).trans (one_mul (E.ℓ E.γ).toAdd).symm)⟩

variable [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]

theorem line_spec (h : ‖x‖ < 1) : E.t (E.line x) = x ∧ ∀ g, E.ℓ g = 1 → E.line x g = 1 := by
  refine Classical.epsilon_spec (p := fun χ : Chars G C => E.t χ = x ∧ ∀ g, E.ℓ g = 1 → χ g = 1) ?_
  obtain ⟨s, s1, hs⟩ := E.exists_γ_pow
  obtain ⟨ν, hν, -⟩ := exists_of_free (p := p) (g := fun _ : Unit => Multiplicative.ofAdd (1 : ℤ_[p]))
    (fun _ => ⟨.id _, rfl, by simp⟩) (fun _ => x + 1) (by simpa)
  have : IsClosed (E.ℓ.toMonoidHom.ker : Set G) := (isClosed_singleton (x := (0 : ℚ_[p]))).preimage (continuous_toAdd.comp E.ℓ.continuous)
  let q : G →ₜ* G ⧸ E.ℓ.toMonoidHom.ker := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
  have hq (g) : q g = 1 ↔ E.ℓ g = 1 := QuotientGroup.eq_one_iff g
  obtain ⟨ψ, rfl, -⟩ := exists_extend (q.comp s) ν fun a ha => by
    obtain rfl : a = 1 := by simpa [(hq (s a)).1 ha, E.ℓ_γ] using hs a.toAdd
    exact map_one _
  exact ⟨ψ.comp q, sub_eq_of_eq_add (s1 ▸ hν ()), fun g k => (congrArg ψ ((hq g).2 k)).trans (map_one _)⟩

theorem t_line (h : ‖x‖ < 1) : E.t (E.line x) = x := (E.line_spec h).1

theorem line_ker (h : ‖x‖ < 1) {g : G} (k : E.ℓ g = 1) : E.line x g = 1 := (E.line_spec h).2 g k

theorem centre_ker (χ : Chars G C) {g : G} (k : E.ℓ g = 1) : E.centre χ g = χ g := by
  simp [centre, E.line_ker (E.norm_t_lt χ) k]

theorem centre_γ (χ : Chars G C) : E.centre χ E.γ = 1 := by
  rw [centre, Chars.div_apply, div_eq_one]
  exact Units.ext (sub_left_injective (E.t_line (E.norm_t_lt χ)).symm)

@[simp] theorem t_centre_mul (χ δ : Chars G C) : E.t (E.centre χ * δ) = E.t δ := by simp [t, centre_γ]

@[simp] theorem along_centre (χ : Chars G C) : E.along (E.centre χ) = E.along χ := by simp +contextual [along, centre_ker]

theorem centre_mul_mem {c' : ℕ} (h : χ ∈ E.nearSet C c') (hδ : ∀ g, E.ℓ g = 1 → δ g = 1) (k : ‖E.t χ‖ ^ c' ≤ ‖E.t δ‖ ^ c) :
    E.centre χ * δ ∈ E.nearSet C c :=
  ⟨by simpa using h.1.trans k, fun d hd e => by simpa [E.centre_ker χ e, hδ d e] using (h.2 d hd e).trans k⟩

theorem centre_line_mem (h : χ ∈ E.nearSet C c) (h0 : ‖E.t χ‖ ≤ ‖x‖) (h1 : ‖x‖ < 1) : E.centre χ * E.line x ∈ E.nearSet C c :=
  E.centre_mul_mem h (E.line_spec h1).2 (by rw [E.t_line h1]; gcongr)

variable (C) in
theorem tendsto_line : Tendsto E.line (normFromBelowFilter C 1) (E.near C) := E.tendsto_near.2 fun c => by
  filter_upwards [eventually_rim_lt_norm C one_pos, ((tendsto_norm_rim (C := C) 1).pow c).eventually_const_le
    ((Pow.inv_p_lt p).trans_eq (one_pow c).symm)] with x h k
  exact ⟨by rwa [E.t_line h.2], fun d _ e => by simp [E.line_ker h.2 e]⟩

variable (C) in
omit [IsFiniteZpModule p G] [CompleteSpace C] [IsAlgClosed C] in
theorem tendsto_t_near_rim : Tendsto E.t (E.near C) (normFromBelowFilter C 1) :=
  tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨E.tendsto_norm_t C, .of_forall E.norm_t_lt⟩)

variable {E} (hD : E.D = ⊤)
include hD

theorem dense_γ_ker : Dense (Subgroup.closure (insert E.γ {g | E.ℓ g = 1}) : Set G) := fun g =>
  have hg : g ∈ E.D := hD ▸ Subgroup.mem_top g
  E.mem_of_norm_le (U := (Subgroup.closure _).topologicalClosure) E.γ_mem hg (E.norm_le g hg) isClosed_closure
    (subset_closure (Subgroup.subset_closure (.inl rfl))) fun _ _ h => subset_closure (Subgroup.subset_closure (.inr h))

omit [CompleteSpace C] [IsAlgClosed C] in
theorem mem_ball_top (h1 : r < 1) (h : ‖E.t χ‖ ≤ r) (k : ∀ g, E.ℓ g = 1 → ‖(χ g : C) - 1‖ ≤ r) : χ ∈ ball C .univ r := by
  rw [← ball_of_dense ((norm_nonneg _).trans h) h1 (dense_γ_ker hD)]
  exact Set.forall_mem_insert.2 ⟨h, k⟩

theorem line_mem_ball (h1 : r < 1) (h : ‖x‖ ≤ r) : E.line x ∈ ball C .univ r :=
  mem_ball_top hD h1 (by rwa [E.t_line (h.trans_lt h1)]) fun g e => by simpa [E.line_ker (h.trans_lt h1) e] using (norm_nonneg _).trans h

theorem line_t (h : ∀ g, E.ℓ g = 1 → χ g = 1) : E.line (E.t χ) = χ :=
  (eq_of_div_eq_one (show E.centre χ = 1 from ext_val fun g => sub_eq_zero.1 (norm_le_zero_iff.1
    (mem_ball_top (χ := E.centre χ) hD one_pos (by simp [t, centre_γ]) (fun g e => by simp [E.centre_ker χ e, h g e]) g trivial)))).symm

theorem eventually_along {P : Chars G C → Prop} : (∀ᶠ χ in E.along δ, P χ) ↔ ∀ᶠ x in normFromBelowFilter C 1, P (δ * E.line x) := by
  rw [along, eventually_inf_principal]
  constructor <;> intro h
  · filter_upwards [((E.tendsto_mul δ).comp (E.tendsto_line C)).eventually h, eventually_rim_lt_norm C one_pos] with x h k
    exact h fun g e => by simp [E.line_ker k.2 e]
  · filter_upwards [((E.tendsto_t_near_rim C).comp (E.tendsto_mul δ⁻¹)).eventually h] with χ h k
    rwa [Function.comp, line_t hD fun g e => by simp [k g e], mul_inv_cancel_left] at h

theorem hol_centre (g : G) : Hol fun χ : Chars G C => (E.centre χ g : C) := by
  obtain ⟨s, s1, hs⟩ := E.exists_γ_pow
  let a : ℤ_[p] := ⟨(E.ℓ g).toAdd / (E.ℓ E.γ).toAdd, by
    rw [norm_div]; exact div_le_one_of_le₀ (E.norm_le g (hD ▸ Subgroup.mem_top g)) (norm_nonneg _)⟩
  have e : E.ℓ (s (.ofAdd a)) = E.ℓ g := Multiplicative.toAdd.injective ((hs a).trans (div_mul_cancel₀ _ (by simpa using E.ℓ_γ)))
  have key (χ : Chars G C) : E.centre χ g = χ (g / s (.ofAdd a)) := by
    rw [← E.centre_ker χ (by simp [e]), map_div, show E.centre χ (s (.ofAdd a)) = 1 from
      padicInt_continuousMonoidHom_ext ((E.centre χ).comp s) 1 (by simp [s1, centre_γ]) a, div_one]
  simp only [key]; exact .apply _

theorem unif_line {N : Submonoid (C → C)} {S : Set C} (hB : UnifLim.Bdd N S) (hN : UnifLim N S fun x => x) (h1 : r < 1)
    (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hf : Hol f) : UnifLim N S fun x => f (E.line x) := by
  refine (hf _ (affinoid_ball h1)).unif.comp hB _ (fun x h => line_mem_ball hD h1 (hS x h)) ?_
  rintro _ ⟨g, rfl⟩
  refine .of_approx 1 fun ε hε => ?_
  obtain ⟨y, hy, k⟩ := (dense_submonoidClosure_iff_subgroupClosure.2 (dense_γ_ker hD)).inter_nhds_nonempty
    (((continuous_const (y := g)).div' continuous_id).tendsto' g 1 (by simp) ((affinoid_ball (C := C) h1).equi ε hε))
  refine ⟨fun x => E.line x y, ?_, fun x h => ?_⟩
  swap
  · simpa [div_sub_one, norm_eq_one] using k _ (line_mem_ball hD h1 (hS x h))
  clear k
  induction hy using Submonoid.closure_induction with
  | one => simpa using UnifLim.const 1
  | mul _ _ _ _ a b => simpa using a.mul hB b
  | mem _ h =>
    obtain rfl | h := h
    · exact (hN.add (.const 1)).congr fun x h => add_eq_of_eq_sub (E.t_line ((hS x h).trans_lt h1)).symm
    · exact (UnifLim.const 1).congr fun x k => by simp [E.line_ker ((hS x k).trans_lt h1) h]

theorem ann_line (h0 : 0 < ρ) (hf : Hol f) : Ann ρ fun x => f (E.line x) := fun _ h1 =>
  unif_line hD (bdd_laurentMonomials h0 fun _ h => h) (by simpa using unif_zpow (C := C) 1) h1 (fun _ h => h.2) hf

theorem exists_taylor (hf : Hol f) : ∃ a : ℤ → C, (∀ m < 0, a m = 0) ∧ ∀ x : C, ‖x‖ < 1 → HasSum (fun m => a m * x ^ m) (f (E.line x)) := by
  obtain ⟨x, x0, -, x1⟩ := exists_norm_btwn p C one_pos one_pos
  simpa using glue x0 (norm_nonneg x) x1 fun r h1 h => (round fun s => 0 ≤ s ∧ s ≤ r).exists_taylor ⟨norm_nonneg x, h⟩ x0
    (unif_line hD (bdd_pows fun _ h => h.2) unif_id h1 (fun _ h => h.2) hf)

theorem HolAt.ann' [NeZero c] {E' : Edge p G} (hf : E'.HolAt c f) (h0 : 0 < ρ)
    (h : ∀ x : C, ρ ≤ ‖x‖ → ‖x‖ < 1 → δ * E.line x ∈ E'.nearSet C c) (k : Ann ρ fun x => (E'.t (δ * E.line x))⁻¹) :
    Ann ρ fun x => f (δ * E.line x) := fun r h1 => by
  have hB : UnifLim.Bdd (laurentMonomials C) {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ r} := bdd_laurentMonomials h0 fun _ h => h
  refine (hf.unif ((Affinoid.singleton δ).mul (affinoid_ball h1))).comp hB _
    (fun x hx => ⟨⟨δ, rfl, _, line_mem_ball hD h1 hx.2, rfl⟩, h x hx.1 (hx.2.trans_lt h1)⟩) ?_
  rintro _ ⟨g, n, rfl⟩
  simpa only [inv_pow] using ((k r h1).pow hB n).mul hB (ann_line hD h0 ((Hol.apply g).translate δ) r h1)

theorem HolAt.ann [NeZero c] (hf : E.HolAt c f) (h : χ ∈ E.nearSet C c) : Ann ‖E.t χ‖ fun x => f (E.centre χ * E.line x) :=
  hf.ann' hD (norm_pos_iff.2 (E.t_ne_zero h)) (fun _ => E.centre_line_mem h) fun r h1 =>
    (unif_zpow (-1)).congr fun x h => by simp [E.t_line (h.2.trans_lt h1)]

omit hD in
theorem HolNear.ann (hf : E.HolNear f) : ∀ᶠ χ in E.near C, Ann ‖E.t χ‖ fun x => f (E.centre χ * E.top.line x) := by
  obtain ⟨c, hf⟩ := hf
  obtain ⟨d, hd⟩ := (HolNear.t_inv (C := C)).comp E.isHom_top
  obtain ⟨m, hm⟩ := E.top.exists_pow_le C (d := E.γ) trivial E.ℓ_γ
  filter_upwards [E.eventually_nearSet C 1, E.eventually_nearSet C (m * (c + 1)), (E.tendsto_t_near_rim C).eventually
    (eventually_rim_forall_norm_le ((E.top.tendsto_line C).eventually (hm.and (E.top.eventually_nearSet C (d + 1)))))] with χ h0 h k
  refine hf.ann' E.top_D (norm_pos_iff.2 (E.t_ne_zero h0)) (fun x x0 x1 => E.centre_mul_mem h (E.top.line_spec x1).2 ?_) ?_
  · rw [pow_mul]; gcongr
    refine le_trans ?_ (k x x0 x1).1
    rw [E.top.t_line x1]; gcongr
  · have := hd.ann E.top_D (k _ le_rfl (E.norm_t_lt χ)).2
    simp only [centre, E.top.t_line (E.norm_t_lt χ), div_self', one_mul] at this
    simp only [t_centre_mul]
    exact this

end Edge
end ArtinSoluble.L
