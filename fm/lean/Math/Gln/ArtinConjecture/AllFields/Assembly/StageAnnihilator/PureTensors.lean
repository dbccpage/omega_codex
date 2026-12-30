import Mathlib
noncomputable section
set_option linter.unusedSectionVars false
open Function Topology
open scoped Classical Pointwise
namespace ArtinAllFields.Top.StageAnnihilator
variable {Λ J G V V' V'' : Type} [CommRing Λ] [Fintype J] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [AddCommGroup V''] [Module Λ V'']

theorem exists_cod {ι : V' →ₗ[Λ] V''} (inj : Injective ι) (l : V →ₗ[Λ] V'') (h : ∀ x, ∃ y, ι y = l x) :
    ∃ m : V →ₗ[Λ] V', ∀ x, ι (m x) = l x := by
  choose m hm using h
  exact ⟨⟨⟨m, fun _ _ => inj (by simp [hm])⟩, fun _ _ => inj (by simp [hm])⟩, hm⟩

theorem exists_factor {a : V →ₗ[Λ] V'} (ha : Surjective a) (b : V →ₗ[Λ] V'') (h : ∀ x, a x = 0 → b x = 0) :
    ∃ l : V' →ₗ[Λ] V'', ∀ x, l (a x) = b x :=
  ⟨(LinearMap.ker a).liftQ b h ∘ₗ (a.quotKerEquivOfSurjective ha).symm.toLinearMap, fun x => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply]; rfl⟩

theorem eq_of_update {Y : J → Type} {β : Type} (Φ : (∀ j, Y j) → β) (r : ∀ j, Y j → Y j)
    (h : ∀ y j x, Φ (update y j (r j x)) = Φ (update y j x)) (y : ∀ j, Y j) : Φ (fun j => r j (y j)) = Φ y := by
  suffices ∀ s : Finset J, Φ (s.piecewise (fun j => r j (y j)) y) = Φ y by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih => rw [Finset.piecewise_insert, h, update_eq_self_iff.2 (by simp [hj]), ih]

structure IsSch {M : Type} [Zero M] (H : Set G) (φ : G → M) : Prop where
  lc : IsLocallyConstant φ
  right : ∀ h ∈ H, ∀ g, φ (g * h) = φ g
  supp : ∃ C, IsCompact C ∧ ∀ g, φ g ≠ 0 → ∃ h ∈ H, g * h ∈ C

theorem finite_image {M : Type} {φ : G → M} (h : IsLocallyConstant φ) {C : Set G} (hC : IsCompact C) : (φ '' C).Finite := by
  let _ : TopologicalSpace M := ⊥
  have := discreteTopology_bot M
  exact (hC.image h.continuous).finite_of_discrete

theorem IsSch.finite {M : Type} [Zero M] {H : Set G} {φ : G → M} (h : IsSch H φ) : (Set.range φ).Finite := by
  obtain ⟨C, hC, d⟩ := h.supp
  refine ((finite_image h.lc hC).insert 0).subset (Set.range_subset_iff.2 fun g => or_iff_not_imp_left.2 fun e => ?_)
  obtain ⟨x, hx, m⟩ := d g e
  exact ⟨_, m, h.right x hx g⟩

structure IsModel (H : Set G) (k : V →ₗ[Λ] G → Λ) : Prop where
  one : 1 ∈ H
  inj : Injective k
  isSchwartzLocal : ∀ v, IsSch H (k v)
  surj : ∀ φ, IsSch H φ → ∃ v, k v = φ

variable (G) in
structure Factors (Y : J → Type) [∀ j, Group (Y j)] [∀ j, TopologicalSpace (Y j)] where
  cmp : G →* ∀ j, Y j
  loc : (∀ j, Y j) →* G
  cmp_loc : ∀ y, cmp (loc y) = y
  comm : ∀ g y, cmp g = 1 → g * loc y = loc y * g
  cont_cmp : Continuous cmp
  cont_loc : Continuous loc

variable {Y M M' M'' : J → Type} [∀ j, Group (Y j)] [∀ j, TopologicalSpace (Y j)] [∀ j, AddCommGroup (M j)] [∀ j, Module Λ (M j)]
  [∀ j, AddCommGroup (M' j)] [∀ j, Module Λ (M' j)] [∀ j, AddCommGroup (M'' j)] [∀ j, Module Λ (M'' j)] (D : Factors G Y)
namespace Factors
attribute [simp] cmp_loc
def off : G →* G := .mk' (fun g => g * (D.loc (D.cmp g))⁻¹) fun a b => by
  have := D.comm (b * (D.loc (D.cmp b))⁻¹) (D.cmp a)⁻¹ (by simp)
  simpa [mul_assoc] using this
@[simp] theorem cmp_off (g : G) : D.cmp (D.off g) = 1 := by simp [off]
@[simp] theorem off_loc (y) : D.off (D.loc y) = 1 := by simp [off]
@[simp] theorem off_mul_loc (g : G) : D.off g * D.loc (D.cmp g) = g := by simp [off]
@[simp] theorem off_off (g : G) : D.off (D.off g) = D.off g := by simpa using D.off_mul_loc (D.off g)
theorem ext' {a b : G} (h : D.cmp a = D.cmp b) (h' : D.off a = D.off b) : a = b := by rw [← D.off_mul_loc a, h, h', off_mul_loc]
theorem cont_off [IsTopologicalGroup G] : Continuous D.off := continuous_id.mul (D.cont_loc.comp D.cont_cmp).inv
def pure (φ : ∀ j, Y j → Λ) (F : G → Λ) (g : G) : Λ := (∏ j, φ j (D.cmp g j)) * F (D.off g)
end Factors

structure IsTens (k : ∀ j, M j →ₗ[Λ] Y j → Λ) (O : Set (G → Λ)) (ι : V →ₗ[Λ] G → Λ) : Prop where
  loc : ∀ j, Injective (k j)
  inj : Injective ι
  mem : ∀ F ∈ O, ∀ φ : ∀ j, M j, ∃ v, ι v = D.pure (fun j => k j (φ j)) F
  span : ∀ P : Submodule Λ V, (∀ v (φ : ∀ j, M j), ∀ F ∈ O, ι v = D.pure (fun j => k j (φ j)) F → v ∈ P) → ∀ v, v ∈ P

structure Good (H : ∀ j, Set (Y j)) (O : Set (G → Λ)) (f : G → Λ) : Prop where
  smooth : ∀ᶠ x in 𝓝 1, ∀ g, f (x * g) = f g
  right : ∀ y : ∀ j, Y j, (∀ j, y j ∈ H j) → ∀ g, f (g * D.loc y) = f g
  supp : ∀ j, ∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ h ∈ H j, D.cmp g j * h ∈ C
  slice : ∀ y, (fun g => f (g * D.loc y)) ∈ O

def IsInd (R : G → Λ → Prop) (f : G → Λ) : Prop := IsLocallyConstant f ∧ (∀ h a, R h a → ∀ g, a * f (g * h) = f g) ∧
  ∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ h a, R h a ∧ g * h ∈ C

def Factors.other (R : G → Λ → Prop) : Set (G → Λ) := {f | IsLocallyConstant f ∧ (∀ h a, R (D.off h) a → ∀ g, a * f (g * D.off h) = f g) ∧
  ∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ h a, R (D.off h) a ∧ D.off (g * h) ∈ C}

variable {D} {k : ∀ j, M j →ₗ[Λ] Y j → Λ} {k' : ∀ j, M' j →ₗ[Λ] Y j → Λ} {k'' : ∀ j, M'' j →ₗ[Λ] Y j → Λ} {O : Set (G → Λ)}
  {ι : V →ₗ[Λ] G → Λ} {ι' : V' →ₗ[Λ] G → Λ} {ι'' : V'' →ₗ[Λ] G → Λ} {H : ∀ j, Set (Y j)}

theorem Good.isSch [∀ j, IsTopologicalGroup (Y j)] {f : G → Λ} (h : Good D H O f) (one : ∀ j, 1 ∈ H j) (j : J) :
    IsSch (H j) fun x y g => f (D.off g * D.loc (update y j x)) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, fun a ha x => ?_, ?_⟩
  · have c : Continuous fun z : Y j => D.loc (Pi.mulSingle j (z * x⁻¹)) :=
      D.cont_loc.comp ((continuous_mulSingle j).comp (continuous_mul_const _))
    filter_upwards [(c.tendsto' x 1 (by simp)).eventually h.smooth] with z hz
    ext y g
    refine Eq.trans (congrArg f (D.ext' (funext fun i => ?_) (by simp))) (hz _)
    rcases eq_or_ne i j with rfl | e <;> simp [*]
  · ext y g
    refine Eq.trans (congrArg f (D.ext' (funext fun i => ?_) (by simp))) (h.right (Pi.mulSingle j a) (fun i => ?_) _) <;>
      rcases eq_or_ne i j with rfl | e <;> simp [*]
  · obtain ⟨C, hC, d⟩ := h.supp j
    refine ⟨C, hC, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hx
    obtain ⟨g, hg⟩ := Function.ne_iff.1 hy
    simpa using d _ hg

theorem IsTens.of_good [∀ j, IsTopologicalGroup (Y j)] (hk : ∀ j, IsModel (H j) (k j)) (inj : Injective ι)
    (mem : ∀ F ∈ O, ∀ φ : ∀ j, M j, ∃ v, ι v = D.pure (fun j => k j (φ j)) F) (good : ∀ v, Good D H O (ι v)) : IsTens D k O ι := by
  refine ⟨fun j => (hk j).inj, inj, mem, fun P hP v => ?_⟩
  suffices ι v ∈ P.map ι by obtain ⟨x, hx, e⟩ := this; exact inj e ▸ hx
  let Ψ j (x : Y j) y g := ι v (D.off g * D.loc (update y j x))
  have hΨ j : IsSch (H j) (Ψ j) := (good v).isSch (fun j => (hk j).one) j
  have : ι v = ∑ a ∈ Fintype.piFinset fun j => (hΨ j).finite.toFinset, fun g => if (fun j => Ψ j (D.cmp g j)) = a then ι v g else 0 := by
    ext g; simp
  rw [this]
  refine sum_mem fun a _ => ?_
  by_cases z : ∃ j, a j = 0
  · obtain ⟨j, z⟩ := z
    refine ⟨0, P.zero_mem, (map_zero ι).trans (funext fun g => (ite_eq_right_iff.2 ?_).symm)⟩
    rintro rfl
    simpa [Ψ] using congrFun₂ z (D.cmp g) g
  have this (j) : IsSch (H j) fun x => if Ψ j x = a j then (1 : Λ) else 0 := by
    obtain ⟨p, q, C, hC, d⟩ := hΨ j
    exact ⟨p.comp fun b => if b = a j then (1 : Λ) else 0, fun h m g => by simp only [q h m], C, hC,
      fun g hg => d g fun e => hg (if_neg fun e' => z ⟨j, e'.symm.trans e⟩)⟩
  choose φ hφ using fun j => (hk j).surj _ (this j)
  have hF := (good v).slice fun j => invFun (Ψ j) (a j)
  obtain ⟨x, hx⟩ := mem _ hF φ
  refine ⟨x, hP x φ _ hF hx, hx.trans (funext fun g => ?_)⟩
  simp only [Factors.pure, hφ]
  split_ifs with e
  · subst e
    simpa using eq_of_update (fun y => ι v (D.off g * D.loc y)) (fun j x => invFun (Ψ j) (Ψ j x))
      (fun y j x => congrFun₂ (invFun_eq (f := Ψ j) ⟨x, rfl⟩) y g) (D.cmp g)
  · obtain ⟨j, e⟩ := Function.ne_iff.1 e
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg e), zero_mul]

theorem IsInd.smooth [IsTopologicalGroup G] {R : G → Λ → Prop} {f : G → Λ} (h : IsInd R f) : ∀ᶠ x in 𝓝 1, ∀ g, f (x * g) = f g := by
  obtain ⟨a, b, C, hC, d⟩ := h
  have h1 : ∀ᶠ x in 𝓝 (1 : G), ∀ g ∈ C, f (x * g) = f g := hC.eventually_forall_of_forall_eventually fun g _ => by
    filter_upwards [(a.comp_continuous continuous_mul).eventually_eq (1, g), (a.comp_continuous continuous_snd).eventually_eq ((1 : G), g)]
    simp +contextual
  have h2 : ∀ᶠ x in 𝓝 (1 : G), ∀ g, f g ≠ 0 → f (x * g) = f g := h1.mono fun x hx g hg => by
    obtain ⟨h, c, r, m⟩ := d g hg
    rw [← b h c r, mul_assoc, hx _ m, b h c r]
  filter_upwards [h2, (continuous_inv.tendsto' (1 : G) 1 inv_one).eventually h2] with x p q g
  by_cases e : f g = 0
  · by_cases e' : f (x * g) = 0
    · rw [e, e']
    · simpa using (q _ e').symm
  · exact p g e

theorem IsTens.of_ind [IsTopologicalGroup G] [∀ j, IsTopologicalGroup (Y j)] (hk : ∀ j, IsModel (H j) (k j)) (inj : Injective ι)
    {R R₀ : G → Λ → Prop} (one : R₀ 1 1) (hR : ∀ h a, R h a ↔ (∀ j, D.cmp h j ∈ H j) ∧ R₀ (D.off h) a)
    (range : ∀ f, (∃ v, ι v = f) ↔ IsInd R f) : IsTens D k (D.other R₀) ι ∧ ∀ v, Good D H (D.other R₀) (ι v) := by
  have good (v) : Good D H (D.other R₀) (ι v) := by
    have hv := (range _).1 ⟨v, rfl⟩
    obtain ⟨a, b, C, hC, d⟩ := id hv
    refine ⟨hv.smooth, fun y hy g => by simpa using b (D.loc y) 1 (by simp [hR, hy, one]) g,
      fun j => ⟨_, hC.image ((continuous_apply j).comp D.cont_cmp), fun g hg => ?_⟩,
      fun y => ⟨a.comp_continuous (continuous_mul_const _), fun h c r g => ?_, _, hC.image D.cont_off, fun g hg => ?_⟩⟩
    · obtain ⟨h, c, r, m⟩ := d g hg
      exact ⟨_, ((hR _ _).1 r).1 j, _, m, by simp⟩
    · simpa only [mul_assoc, D.comm _ y (D.cmp_off h)] using b (D.off h) c (by simp [hR, r, (hk _).one]) (g * D.loc y)
    · obtain ⟨h, c, r, m⟩ := d _ hg
      exact ⟨h, c, ((hR _ _).1 r).2, _, m, by simp⟩
  refine ⟨.of_good hk inj ?_ good, good⟩
  rintro F ⟨a, b, C, hC, d⟩ φ
  have s j := (hk j).isSchwartzLocal (φ j)
  choose C' hC' d' using fun j => (s j).supp
  refine (range _).2 ⟨?_, fun h c r g => ?_, _, hC.mul ((isCompact_univ_pi hC').image D.cont_loc), fun g hg => ?_⟩
  · let _ : TopologicalSpace Λ := ⊥
    have := discreteTopology_bot Λ
    exact (IsLocallyConstant.iff_continuous _).2 ((continuous_finset_prod _ fun j _ =>
      (s j).lc.continuous.comp ((continuous_apply j).comp D.cont_cmp)).mul (a.continuous.comp D.cont_off))
  · obtain ⟨p, q⟩ := (hR _ _).1 r
    simp only [Factors.pure, map_mul, Pi.mul_apply, (s _).right _ (p _)]
    rw [mul_left_comm, b h c q]
  · obtain ⟨h, c, r, m⟩ := d _ (right_ne_zero_of_mul hg)
    choose y hy m' using fun j => d' j (D.cmp g j) fun e => left_ne_zero_of_mul hg (Finset.prod_eq_zero (Finset.mem_univ j) e)
    exact ⟨D.off h * D.loc y, c, by simp [hR, r, hy], _, m, _, ⟨D.cmp g * y, fun j _ => m' j, rfl⟩, D.ext' (by simp) (by simp)⟩

theorem sum_prod_eq_zero (hk : ∀ j, Injective (k j)) {α : Type} (s : Finset α) (φ : α → ∀ j, M j) (l : ∀ j, M j →ₗ[Λ] Λ) (t : Finset J)
    (c : α → Λ) (h : ∀ y : ∀ j, Y j, ∑ a ∈ s, c a * ∏ j ∈ t, k j (φ a j) (y j) = 0) : ∑ a ∈ s, c a * ∏ j ∈ t, l j (φ a j) = 0 := by
  induction t using Finset.induction generalizing c with
  | empty => simpa using h 1
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi, ← mul_assoc] at h ⊢
    refine ih _ fun y => ?_
    have : ∑ a ∈ s, (c a * ∏ j ∈ t, k j (φ a j) (y j)) • φ a i = 0 := hk i (funext fun x => by
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h (update y i x))
      rw [update_self, mul_right_comm]
      exact congrArg _ (Finset.prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]))
    simpa [mul_right_comm] using congrArg (l i) this

namespace IsTens
variable (h : IsTens D k O ι) (h' : IsTens D k' O ι') (h'' : IsTens D k'' O ι'') (L : ∀ j, M j →ₗ[Λ] M' j)

include h in
theorem ext {A B : V →ₗ[Λ] V'} (e : ∀ v (φ : ∀ j, M j) F, ι v = D.pure (fun j => k j (φ j)) F → A v = B v) (v : V) : A v = B v :=
  h.span (LinearMap.eqLocus A B) (fun v φ F _ => e v φ F) v

include h h' in
theorem exists_map : ∃ m : V →ₗ[Λ] V', ∀ v (φ : ∀ j, M j) F, ι v = D.pure (fun j => k j (φ j)) F →
    ι' (m v) = D.pure (fun j => k' j (L j (φ j))) F := by
  let α := {x : V × (∀ j, M j) × (G → Λ) // ι x.1 = D.pure (fun j => k j (x.2.1 j)) x.2.2}
  let a := Finsupp.linearCombination Λ fun x : α => x.1.1
  obtain ⟨l, hl⟩ := exists_factor (a := a) (h.span (LinearMap.range a) fun v φ F _ e => ⟨.single ⟨(v, φ, F), e⟩ 1, by simp [a]⟩)
    (Finsupp.linearCombination Λ fun x : α => D.pure (fun j => k' j (L j (x.1.2.1 j))) x.1.2.2) fun c hc => funext fun g => by
      have e (x : α) := x.2
      have := sum_prod_eq_zero h.loc c.support (fun x => x.1.2.1) (fun j => LinearMap.proj (D.cmp g j) ∘ₗ k' j ∘ₗ L j) .univ
        (fun x => c x * x.1.2.2 (D.off g)) fun y => by
          have := congrFun (congrArg ι hc) (D.off g * D.loc y)
          simpa [a, Finsupp.linearCombination_apply, Finsupp.sum, e, Factors.pure, ← mul_assoc, mul_right_comm] using this
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, Factors.pure, ← mul_assoc, mul_right_comm] using this
  have (v) (φ : ∀ j, M j) (F) (e : ι v = D.pure (fun j => k j (φ j)) F) : l v = D.pure (fun j => k' j (L j (φ j))) F := by
    simpa [a] using hl (.single ⟨(v, φ, F), e⟩ 1)
  obtain ⟨m, hm⟩ := exists_cod h'.inj l (h.span ((LinearMap.range ι').comap l) fun v φ F hF e => by
    rw [Submodule.mem_comap, this v φ F e]; exact h'.mem F hF _)
  exact ⟨m, by simpa only [hm]⟩

def map : V →ₗ[Λ] V' := (h.exists_map h' L).choose

theorem map_pure {v : V} {φ : ∀ j, M j} {F} (e : ι v = D.pure (fun j => k j (φ j)) F) :
    ι' (h.map h' L v) = D.pure (fun j => k' j (L j (φ j))) F := (h.exists_map h' L).choose_spec v φ F e

attribute [irreducible] map

theorem map_id {L : ∀ j, M j →ₗ[Λ] M j} (e : ∀ j x, L j x = x) (v : V) : h.map h L v = v :=
  h.ext (B := .id) (fun v φ F hv => h.inj (by simp [h.map_pure h L hv, e, hv])) v

theorem map_map (L' : ∀ j, M' j →ₗ[Λ] M'' j) (v : V) : h'.map h'' L' (h.map h' L v) = h.map h'' (fun j => L' j ∘ₗ L j) v :=
  h.ext (A := h'.map h'' L' ∘ₗ h.map h' L)
    (fun _ _ _ hv => h''.inj ((h'.map_pure h'' L' (h.map_pure h' L hv)).trans (h.map_pure h'' (fun j => L' j ∘ₗ L j) hv).symm)) v

theorem map_sum' {W : Type} [Fintype W] (L : ∀ j, W → M j →ₗ[Λ] M' j) (v : V) :
    h.map h' (fun j => ∑ w, L j w) v = ∑ w : J → W, h.map h' (fun j => L j (w j)) v := by
  rw [← LinearMap.sum_apply]
  refine h.ext (fun v φ F hv => h'.inj (funext fun g => ?_)) v
  simp [h.map_pure h' _ hv, Factors.pure, Finset.prod_univ_sum, Finset.sum_mul]

variable {T : V →ₗ[Λ] V} {T' : V' →ₗ[Λ] V'}

theorem map_comm (e : ∀ (φ : ∀ j, M j) F, ∃ (ψ : ∀ j, M j) (F' : G → Λ),
    (∀ v, ι v = D.pure (fun j => k j (φ j)) F → ι (T v) = D.pure (fun j => k j (ψ j)) F') ∧
    ∀ v, ι' v = D.pure (fun j => k' j (L j (φ j))) F → ι' (T' v) = D.pure (fun j => k' j (L j (ψ j))) F') (v : V) :
    h.map h' L (T v) = T' (h.map h' L v) := by
  refine h.ext (A := h.map h' L ∘ₗ T) (B := T' ∘ₗ h.map h' L) (fun v φ F hv => h'.inj ?_) v
  obtain ⟨ψ, F', a, b⟩ := e φ F
  exact (h.map_pure h' L (a v hv)).trans (b _ (h.map_pure h' L hv)).symm

theorem map_left (e : ∀ j (x : Y j) φ, ∃ ψ, (∀ g, k j ψ g = k j φ (x⁻¹ * g)) ∧ ∀ g, k' j (L j ψ) g = k' j (L j φ) (x⁻¹ * g)) (x : G)
    (hT : ∀ v g, ι (T v) g = ι v (x⁻¹ * g)) (hT' : ∀ v g, ι' (T' v) g = ι' v (x⁻¹ * g)) (v : V) :
    h.map h' L (T v) = T' (h.map h' L v) := by
  choose ψ a b using e
  refine h.map_comm h' L (fun φ F => ⟨fun j => ψ j (D.cmp x j) (φ j), fun g => F ((D.off x)⁻¹ * g), ?_, ?_⟩) v <;>
    (intro v hv; ext g; simp [hT, hT', hv, Factors.pure, a, b])

theorem map_away {α : Type} (s : Finset α) (x : α → G) (hx : ∀ a, D.cmp (x a) = 1) (hT : ∀ v g, ι (T v) g = ∑ a ∈ s, ι v (g * x a))
    (hT' : ∀ v g, ι' (T' v) g = ∑ a ∈ s, ι' v (g * x a)) (v : V) : h.map h' L (T v) = T' (h.map h' L v) := by
  refine h.map_comm h' L (fun φ F => ⟨φ, fun g => ∑ a ∈ s, F (g * D.off (x a)), ?_, ?_⟩) v <;>
    (intro v hv; ext g; simp [hT, hT', hv, Factors.pure, hx, Finset.mul_sum])

theorem apply_map (q : V →ₗ[Λ] V') {W : Type} [One W] (a : ∀ j, W → Module.End Λ (M j)) (one : ∀ j, a j 1 = 1)
    (hq : ∀ (w : J → W) v, q (h.map h (fun j => a j (w j)) v) = q v) (L : ∀ j, M j →ₗ[Λ] M j)
    (hL : ∀ j x, L j x - x ∈ ⨆ w, LinearMap.range (a j w - 1)) (v : V) : q (h.map h L v) = q v := by
  refine h.span (LinearMap.eqLocus (q ∘ₗ h.map h L) q) (fun v φ F hF hv => ?_) v
  choose t ht using h.mem F hF
  obtain rfl := h.inj (hv.trans (ht φ).symm)
  have mt (L : ∀ j, M j →ₗ[Λ] M j) (φ) : h.map h L (t φ) = t fun j => L j (φ j) := h.inj ((h.map_pure h L (ht φ)).trans (ht _).symm)
  change q (h.map h L _) = _
  rw [mt]
  refine eq_of_update (fun φ => q (t φ)) (fun j => L j) (fun y j x => ?_) φ
  have e (x g) : ι (t (update y j x)) g = k j x (D.cmp g j) * ((∏ i ∈ {j}ᶜ, k i (y i) (D.cmp g i)) * F (D.off g)) := by
    rw [ht, Factors.pure, Fintype.prod_eq_mul_prod_compl j, update_self, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (by simpa using hi)]
  let l : M j →ₗ[Λ] V := ⟨⟨fun x => t (update y j x), fun _ _ => h.inj (by ext; simp [e, add_mul])⟩,
    fun _ _ => h.inj (by ext; simp [e, mul_assoc])⟩
  refine (LinearMap.sub_mem_ker_iff (f := q ∘ₗ l)).1 ((iSup_le fun w => ?_ : _ ≤ LinearMap.ker (q ∘ₗ l)) (hL j x))
  rintro _ ⟨z, rfl⟩
  refine LinearMap.sub_mem_ker_iff.2 (Eq.trans ?_ (hq (Pi.mulSingle j w) (t (update y j z))))
  rw [mt]
  refine congrArg (fun φ => q (t φ)) (funext fun i => ?_)
  rcases eq_or_ne i j with rfl | e
  · simp
  · simp [e, one]
end IsTens
end ArtinAllFields.Top.StageAnnihilator
