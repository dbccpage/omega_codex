import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Families
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Atlas

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Filter MeasureTheory OrderDual
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {𝒞 : Profinite.{0}} {M : Submodule Qbar F}

def FamilyFiniteHeight (Λ : LocallyConstant 𝒞 M →ₗ[Qbar] Qbar) : Prop :=
  ∀ u : Set F, u.Finite → u ⊆ M → ∃ h : Place → ℝ, Integrable h ∧ ∀ᵐ w : Place,
    ∀ (f : LocallyConstant 𝒞 M), ∀ c > 0, (∀ a, Dominated w.abs u c (f a).1) → w.abs (Λ f) ≤ Real.exp (h w) * c

open scoped Classical in
def onClass (Q : DiscreteQuotient 𝒞) (q : Q) : M →ₗ[Qbar] LocallyConstant 𝒞 M where
  toFun f := ⟨fun a => if q = Q.proj a then f else 0, Q.proj_isLocallyConstant.comp (if q = · then f else 0)⟩
  map_add' _ _ := LocallyConstant.ext fun a => by by_cases h : q = Q.proj a <;> simp [h]
  map_smul' _ _ := LocallyConstant.ext fun a => by simp

open scoped Classical in
@[simp] theorem onClass_apply (Q : DiscreteQuotient 𝒞) (q : Q) (f : M) (a : 𝒞) :
    onClass Q q f a = if q = Q.proj a then f else 0 := rfl

theorem FamilyFiniteHeight.finiteHeight {Λ : LocallyConstant 𝒞 M →ₗ[Qbar] Qbar} (hΛ : FamilyFiniteHeight Λ)
    (Q : DiscreteQuotient 𝒞) (q : Q) (u : Set F) (hu : u.Finite) (hM : u ⊆ M) :
    FiniteHeight u (Λ ∘ₗ onClass Q q) := by
  obtain ⟨h, hi, hae⟩ := hΛ u hu hM
  refine ⟨h, hi, hae.mono fun w hw f c hf => (div_le_iff₀' (Real.exp_pos _)).1 <|
    le_of_forall_gt_imp_ge_of_dense fun c' hc => (div_le_iff₀' (Real.exp_pos _)).2 <|
      hw _ c' (hf.nonneg.trans_lt hc) fun a => .mono ?_ hc.le⟩
  rw [onClass_apply]
  split_ifs
  exacts [hf, .zero hf.nonempty hf.nonneg]

namespace Tower
variable (T : Tower p F)

def familiesOfLevel (i : (DiscreteQuotient 𝒞)ᵒᵈ × Finset F) : Submodule Qbar (LocallyConstant 𝒞 M) where
  carrier := {f | (∀ a b, (ofDual i.1).proj a = (ofDual i.1).proj b → f a = f b) ∧ ∀ a, (f a).1 ∈ T.towerOver i.2}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ => zero_mem _⟩
  add_mem' hf hg := ⟨fun a b h => by simp [hf.1 a b h, hg.1 a b h], fun a => add_mem (hf.2 a) (hg.2 a)⟩
  smul_mem' _ _ hf := ⟨fun a b h => by simp [hf.1 a b h], fun a => IntermediateField.smul_mem _ (hf.2 a)⟩

theorem familiesOfLevel_mono : Monotone (T.familiesOfLevel (𝒞 := 𝒞) (M := M)) := fun _ _ h _ hf =>
  ⟨fun a b e => hf.1 a b (congrArg (DiscreteQuotient.ofLE h.1) e), fun a => T.towerOver_mono h.2 (hf.2 a)⟩

theorem exists_mem_familiesOfLevel (f : LocallyConstant 𝒞 M) : ∃ i, f ∈ T.familiesOfLevel i :=
  ⟨(toDual f.discreteQuotient, (f.range_finite.image Subtype.val).toFinset), fun _ _ h => congrArg f.lift h,
    fun a => T.mem_towerOver ((Set.Finite.mem_toFinset _).2 ⟨_, ⟨a, rfl⟩, rfl⟩)⟩

variable (M) in
structure Atlas where
  forms : Finset F
  γ : Point F → F
  cutoff : ∀ G ∈ forms, ∃ u, (∀ h₀ : Place → ℝ, Integrable h₀ → ∃ h, h₀ ≤ h ∧ T.Separating u h) ∧ T.IsCutoff M u G
  spec : ∀ z ∈ T.interior, γ z ∈ forms ∧ T.GeneratesOnFibre M z (γ z)
  γ_congr : ∀ z z', Point.SameCentre T.X T.t z z' → γ z = γ z'

variable {T}

theorem Extensions.nonempty_atlas (E : T.Extensions) {d : ℕ} {C : Coordinates F d} (hC : ∀ i, C.x i ∈ T.X) :
    ∀ᶠ j in atTop, ∀ e, IsFree T.X T.t e → Nonempty (T.Atlas (C.topForms (e * T.t ^ j))) := by
  filter_upwards [T.exists_atlas hC fun _ => E.exists_separating] with j hj e he
  obtain ⟨𝒢, h1, h2⟩ := hj e he
  refine ⟨𝒢, fun z => Classical.epsilon fun G => G ∈ 𝒢 ∧ T.GeneratesOnFibre (C.topForms (e * T.t ^ j)) z G, h1,
    fun z hz => Classical.epsilon_spec (h2 z hz), fun z z' h => ?_⟩
  have (x : Point F) : Point.SameCentre T.X T.t z x ↔ Point.SameCentre T.X T.t z' x :=
    ⟨h.symm.trans T.isLinearSystem, h.trans T.isLinearSystem⟩
  simp only [GeneratesOnFibre, this]

omit [Algebra Qbar F] in
theorem subset_cube {u : Set F} (h : 1 ∈ u) : u ⊆ u * u * u :=
  (Set.subset_mul_left _ h).trans (Set.subset_mul_left _ h)

namespace Atlas
variable (A : T.Atlas M) {z z' : Point F} {f G : F} {u : Set F}

theorem mem (hG : G ∈ A.forms) : G ∈ M ∧ G ∈ T.X := by
  obtain ⟨u, hu, hc⟩ := A.cutoff G hG
  obtain ⟨h, -, H⟩ := hu 0 (integrable_zero _ _ _)
  exact ⟨mul_one G ▸ hc.mul_mem 1 (mem_sections_of_mem (subset_cube H.one_mem H.one_mem) trivial), hc.mem⟩

theorem isGenerator (hz : z ∈ T.interior) : z.IsGenerator M (A.γ z) :=
  have h := (A.spec z hz).2 z (.refl T.isLinearSystem z)
  ⟨(A.mem (A.spec z hz).1).1, h.1, fun f hf => Point.mem_ring_of_mem_stalk (h.2 f hf)⟩

theorem value_congr {K : IntermediateField Qbar F} (hK : T.X ≤ K) (hz : z ∈ T.interior)
    (h : Point.SameCentre K T.t z z') (hf : f ∈ M) (hfK : f ∈ K) : z (f / A.γ z) = z' (f / A.γ z') := by
  have ht := T.isLinearSystem.mono hK
  rw [← A.γ_congr z z' (h.mono hK)]
  exact h.value_eq ht (Point.mem_stalk_of_mem ht (((A.spec z hz).2 z (.refl ht z)).2 f hf)
    (div_mem hfK (hK (A.mem (A.spec z hz).1).2)))

theorem mem_domain (hc : T.IsCutoff M u G) (h1 : 1 ∈ u) (hz : z ∈ T.interior) (h : z (G / A.γ z) ≠ 0) :
    z ∈ T.domain u := by_contra fun hn =>
  h (mul_one G ▸ hc.value_eq 1 (mem_sections_of_mem (subset_cube h1 h1) trivial) z hn _ (A.isGenerator hz))

theorem value_mul (hG : G ∈ A.forms) (hc : T.IsCutoff M u G) (h1 : 1 ∈ u) (hz : z ∈ T.interior)
    {v : AbsoluteValue Qbar ℝ} {c : ℝ} (hf : Dominated v (u * u * u) c f) {a : Qbar}
    (ha : z ∈ T.domain u → a = z f) : z (G * f / A.γ z) = z (G / A.γ z) * a := by
  by_cases h : z ∈ T.domain u
  · rw [ha h, mul_div_right_comm, z.value_mul ((A.isGenerator hz).2.2 _ (A.mem hG).1) (hf.mem_ring ?_)]
    have hr : u ⊆ z.ring := fun _ hf => Point.mem_ring_of_mem_stalk (h hf)
    rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, k, hk, rfl⟩
    exact mul_mem (mul_mem (hr hf) (hr hg)) (hr hk)
  · rw [hc.value_eq f (hf.mem_sections trivial) z h _ (A.isGenerator hz),
      not_not.1 (mt (A.mem_domain hc h1 hz) h), zero_mul]

def values : LocallyConstant 𝒞 M →ₗ[Qbar] 𝒞 × T.interior → Qbar where
  toFun f x := x.2.1 ((f x.1).1 / A.γ x.2)
  map_add' f g := funext fun x => by
    simpa [add_div] using
      x.2.1.value_add ((A.isGenerator x.2.2).2.2 _ (f x.1).2) ((A.isGenerator x.2.2).2.2 _ (g x.1).2)
  map_smul' c f := funext fun x => by simp [smul_div_assoc]

theorem values_apply (f : LocallyConstant 𝒞 M) (x : 𝒞 × T.interior) :
    A.values f x = x.2.1 ((f x.1).1 / A.γ x.2) := rfl

theorem invariant_values (i) (f : LocallyConstant 𝒞 M) (hf : f ∈ T.familiesOfLevel i) :
    Invariant (T.levelSetoid i) (A.values f) := fun x y h => by
  rw [values_apply, values_apply, hf.1 _ _ h.1]
  exact A.value_congr (T.le_towerOver _) x.2.2 h.2 (f _).2 (hf.2 _)

theorem separate (i) (x : 𝒞 × T.interior) (S : Finset (𝒞 × T.interior)) (hS : ∀ y ∈ S, ¬ T.levelSetoid i x y) :
    ∃ f ∈ T.familiesOfLevel i, A.values f x = 1 ∧ ∀ y ∈ S, A.values f y = 0 := by
  have hG := (A.spec _ x.2.2).1
  obtain ⟨u, hu, hc⟩ := A.cutoff _ hG
  obtain ⟨h, -, H⟩ := hu 0 (integrable_zero _ _ _)
  have hx : x.2.1 (A.γ x.2 / A.γ x.2) = 1 := by rw [div_self (A.isGenerator x.2.2).2.1, Point.value_one]
  obtain ⟨w, hw, -⟩ := Place.exists_of_ae (eventually_true _) (some ⟨p, Fact.out⟩)
  obtain ⟨f, hf, hd, h1, h0⟩ := H.atP _ (T.generated_fg i.2) le_sup_left w hw _
    (A.mem_domain hc H.one_mem x.2.2 (ne_zero_of_eq_one hx))
    {z ∈ (fun x : 𝒞 × T.interior => x.2.1) '' S | z ∈ T.domain u ∧ ¬ Point.SameCentre (T.towerOver i.2) T.t x.2 z}
    (fun _ h => h.2.1) ((S.finite_toSet.image _).sep _) fun _ h => h.2.2
  replace hd := hd.mono_set (subset_cube H.one_mem)
  refine ⟨onClass _ ((ofDual i.1).proj x.1) ⟨_, hc.mul_mem f (hd.mem_sections trivial)⟩,
    ⟨fun a b h => by rw [onClass_apply, onClass_apply, h], fun a => ?_⟩, ?_, fun y hy => ?_⟩
  · rw [onClass_apply]
    split_ifs
    exacts [mul_mem (T.le_towerOver _ hc.mem) hf, zero_mem _]
  · rw [values_apply, onClass_apply, ite_eq_left rfl]
    exact (A.value_mul hG hc H.one_mem x.2.2 hd fun _ => h1.symm).trans (by rw [hx, one_mul])
  rw [values_apply, onClass_apply]
  split_ifs with hq
  · exact (A.value_mul hG hc H.one_mem y.2.2 hd fun h =>
      (h0 _ ⟨⟨y, hy, rfl⟩, h, fun h => hS y hy ⟨hq, h⟩⟩).symm).trans (mul_zero _)
  · simp

theorem separate_top (x : 𝒞 × T.interior) (S : Finset (𝒞 × T.interior))
    (hS : ∀ y ∈ S, x.1 = y.1 → ¬ Point.SameCentre ⊤ T.t x.2.1 y.2.1) :
    ∃ f, A.values f x = 1 ∧ ∀ y ∈ S, A.values f y = 0 := by
  obtain ⟨Z, -, hZ⟩ := T.exists_generated_ne le_top x.2.1 (S.finite_toSet.image (·.2.1))
  have (c : 𝒞) : ∃ Q : DiscreteQuotient 𝒞, Q.proj x.1 = Q.proj c → x.1 = c := by
    by_contra! h
    exact (h ⊤).2 (DiscreteQuotient.eq_of_forall_proj_eq fun Q => (h Q).1)
  choose Q hQ using this
  exact (A.separate (toDual (S.inf (Q ·.1)), Z) x S fun y hy h =>
    hS y hy (hQ _ (Quotient.sound (Finset.inf_le (f := (Q ·.1)) hy (Quotient.exact h.1))))
      (hZ _ ⟨y, hy, rfl⟩ (Point.SameCentre.mono h.2 le_sup_left))).imp fun _ => And.right

variable {Λ : LocallyConstant 𝒞 M →ₗ[Qbar] Qbar}

theorem exists_support_of_levels (hU : Siegel.Uniqueness p (Fin T.genus)) (hΛ : FamilyFiniteHeight Λ)
    (hfin : ∀ i, ∃ S : Finset _, ∀ f ∈ T.familiesOfLevel i, (∀ x ∈ S, A.values f x = 0) → Λ f = 0) :
    ∃ S : Finset _, ∀ f, (∀ x ∈ S, A.values f x = 0) → Λ f = 0 := by
  classical
  obtain ⟨L, hL, hat⟩ := exists_distribution T.familiesOfLevel_mono T.exists_mem_familiesOfLevel A.values
    A.invariant_values A.separate Λ hfin
  let ψ (G : F) (x : 𝒞 × T.interior) : Qbar := x.2.1 (G / A.γ x.2)
  have key (G) (hG : G ∈ A.forms) : ∃ S, ∀ᶠ i in atTop, IsSupport (withDensity L (ψ G)) (T.levelSetoid i) S := by
    have hψ (i) : Invariant (T.levelSetoid i) (ψ G) := fun x y h =>
      A.value_congr (T.le_towerOver _) x.2.2 h.2 (A.mem hG).1 (T.le_towerOver _ (A.mem hG).2)
    obtain ⟨u, hu, hc⟩ := A.cutoff _ hG
    have hf : u.Finite := (hu 0 (integrable_zero _ _ _)).choose_spec.2.finite
    obtain ⟨h₀, hi, hae⟩ := hΛ ({G} * (u * u * u)) ((Set.finite_singleton G).mul ((hf.mul hf).mul hf)) (by
      rintro _ ⟨_, rfl, f, hf, rfl⟩; exact hc.mul_mem f (mem_sections_of_mem hf trivial))
    obtain ⟨h, hle, H⟩ := hu h₀ hi
    refine H.exists_support hU (fun i => (hat i).withDensity (hψ i)) (fun i x hx => ?_)
      (hae.mono fun w hw c φ f hd he => ?_)
    · rw [mass_withDensity (hψ i)] at hx
      exact A.mem_domain hc H.one_mem x.2.2 (left_ne_zero_of_mul hx)
    let f' : LocallyConstant 𝒞 M := ⟨fun a => ⟨G * f a, hc.mul_mem _ ((hd a).mem_sections trivial)⟩,
      .desc _ Subtype.val (f.isLocallyConstant.comp (G * ·)) Subtype.val_injective⟩
    have : A.values f' = ψ G * φ := funext fun x => A.value_mul hG hc H.one_mem x.2.2 (hd x.1) (he x)
    rw [withDensity_apply, ← this, hL, Real.exp_add]
    refine (hw f' _ (Real.exp_pos c) fun a => ?_).trans (by gcongr; exact hle w)
    exact ((Dominated.of_mem (Set.mem_singleton G)).mul (hd a)).mono (one_mul _).le
  choose! S hS using key
  refine ⟨A.forms.biUnion S, fun f h0 => ?_⟩
  have : A.values f = ∑ G ∈ A.forms, ψ G * fun x => if A.γ x.2 = G then A.values f x else 0 :=
    funext fun x => by simp [ψ, (A.spec _ x.2.2).1, (A.isGenerator x.2.2).2.1]
  rw [← hL, this, map_sum]
  refine Finset.sum_eq_zero fun G hG => ?_
  obtain ⟨i, hi⟩ := T.exists_mem_familiesOfLevel f
  obtain ⟨j, hj, hij⟩ := ((hS G hG).and (eventually_ge_atTop i)).exists
  rw [← withDensity_apply, hj.eq_sum _ fun x y h => ?_]
  · exact Finset.sum_eq_zero fun x hx => by simp [h0 x (Finset.mem_biUnion.2 ⟨G, hG, hx⟩)]
  · simp only [A.invariant_values j f (T.familiesOfLevel_mono hij hi) h,
      A.γ_congr x.2 y.2 (Point.SameCentre.mono h.2 (T.le_towerOver _))]

def FiniteSupport (𝒞 : Profinite.{0}) : Prop := ∀ Λ : LocallyConstant 𝒞 M →ₗ[Qbar] Qbar, FamilyFiniteHeight Λ →
  ∃ S : Finset _, ∀ f, (∀ x ∈ S, A.values f x = 0) → Λ f = 0

end Atlas

theorem Extensions.finiteSupport (E : T.Extensions) (hU : Siegel.Uniqueness p (Fin T.genus)) {d : ℕ}
    {C : Coordinates F d} (hC : ∀ i, C.x i ∈ T.X) (hfin : T.FiniteOnLevels C) (𝒞 : Profinite.{0}) :
    ∀ᶠ j in atTop, ∀ e, IsFree T.X T.t e → ∃ A : T.Atlas (C.topForms (e * T.t ^ j)), A.FiniteSupport 𝒞 := by
  classical
  filter_upwards [E.nonempty_atlas hC, hfin] with j hA hfin e he
  obtain ⟨A⟩ := hA e he
  refine ⟨A, fun Λ hΛ => A.exists_support_of_levels hU hΛ fun i => ?_⟩
  let Q : DiscreteQuotient 𝒞 := ofDual i.1
  have := Fintype.ofFinite Q
  choose n z γ m hz hsum using fun q : Q => hfin e he _ (hΛ.finiteHeight Q q) _ (T.generated_fg i.2)
  choose a ha using Q.proj_surjective
  refine ⟨Finset.univ.image fun k : Σ q, Fin (n q) => ⟨a k.1, z k.1 k.2, (hz _ _).1⟩, fun f hf h0 => ?_⟩
  have : f = ∑ q, onClass Q q (f (a q)) := LocallyConstant.ext fun c => by
    refine Eq.trans ?_ (map_sum (LocallyConstant.evalₗ Qbar c) _ _).symm
    simpa using hf.1 c (a (Q.proj c)) (ha _).symm
  rw [this, map_sum]
  refine Finset.sum_eq_zero fun q _ => (hsum q _ (hf.2 _)).trans (Finset.sum_eq_zero fun k _ => ?_)
  rw [Finset.forall_mem_image] at h0
  exact mul_eq_zero_of_right _ ((A.isGenerator (hz q k).1).value_eq_zero (hz q k).2 (f (a q)).2
    (@h0 ⟨q, k⟩ (Finset.mem_univ _)))

end Tower
end MainClauses.AnabelianReciprocity.Forms.Transfer
