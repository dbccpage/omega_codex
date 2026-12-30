import Gln.AnabelianGeometry.TeichmullerForms.Theta.Span.Frames
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Span.MomentBound
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Continuity
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Immersion
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Sections
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Uniqueness

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Transfer Submodule Filter Topology Hecke.Markings Hecke.Periods
open scoped Pointwise InnerProductSpace

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] (A : PeriodMap p F)

namespace Span
variable {ι : Qbar →+* ℂ} {K : IntermediateField Qbar F} {f : F} {k l n : ℕ} {S T : Set F}

theorem apply_eq_of_reduce_eq (hf : f ∈ A.level n) {σ σ' : F ≃ₐ[A.X] F} (h : reduce n (A.ρ σ) = reduce n (A.ρ σ')) :
    σ f = σ' f := σ'.symm_apply_eq.1 <| A.mem_level.1 hf (σ'⁻¹ * σ) <| reduce_eq_iff.1 <| by
  rw [map_mul, map_mul, h, ← map_mul, ← map_mul, inv_mul_cancel, map_one]

theorem eventually_apply_eq_self (hf : f ∈ A.tower) {N : ℕ} (hN : 0 < N) :
    ∀ᶠ n in atTop, ∀ σ ∈ Set.univ, reduce n (A.ρ (σ ^ N)) = reduce n 1 → σ f = f := by
  refine eventually_forall_mem isCompact_univ fun σ _ => ?_
  have near (m) := (A.continuous.tendsto σ).eventually (eventually_reduce_eq m _)
  by_cases! h : ∀ m, reduce m (A.ρ (σ ^ N)) = reduce m 1
  · obtain ⟨m, hm⟩ := A.mem_tower.1 hf
    refine ((near m).prod_inr _).mono fun q hq _ => (apply_eq_of_reduce_eq A hm hq).trans
      (A.mem_tower_iff_fixed.1 hf σ (eq_one_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, ?_⟩) (reduce_rho A σ)))
    rw [← map_pow]
    exact Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun m => congrFun₂ (h m) i j
  obtain ⟨m, hm⟩ := h
  refine ((eventually_ge_atTop m).prod_mk (near m)).mono fun q hq e => (hm ?_).elim
  simpa only [map_pow, hq.2] using reduce_eq_iff.2 fun i j => (pow_dvd_pow _ hq.1).trans (reduce_eq_iff.1 e i j)

structure DeckGroup (n : ℕ) (G : Type) [Group G] where
  hom : (F ≃ₐ[A.X] F) →* G
  lift : G → F ≃ₐ[A.X] F
  hom_lift : ∀ g, hom (lift g) = g
  eq_iff : ∀ {σ σ'}, hom σ = hom σ' ↔ reduce n (A.ρ σ) = reduce n (A.ρ σ')

theorem exists_deckGroup (n : ℕ) : ∃ (G : Type) (_ : Group G) (_ : Fintype G), Nonempty (DeckGroup A n G) :=
  let φ := ((reduce n).toMonoidHom.comp A.ρ).toHomUnits
  ⟨φ.range, inferInstance, .ofFinite _, φ.rangeRestrict, _, Function.surjInv_eq φ.rangeRestrict_surjective,
    Subtype.ext_iff.trans Units.ext_iff⟩

theorem map_θ_characteristic (σ : F ≃ₐ[A.X] F) (b : _ → ZMod (p ^ (2 * k))) :
    σ (A.θ (characteristic b)) = A.θ (characteristic ((reduce (2 * k) (A.ρ σ)).mulVec b)) :=
  (A.map_θ σ _).trans <| IsQuasiperiodic.apply_act (fun y m h₁ h₂ => by
    rw [Siegel.Sections.θ_add_integral A y h₁, (Siegel.Sections.ψ_eq_one_iff A).2 h₂, one_smul]) _ b

theorem θ_mem_sections_one (y) : A.θ y ∈ sections A.tower (A.t ^ 1) :=
  (pow_one A.t).symm ▸ Siegel.Sections.θ_mem_sections A y

theorem θ_characteristic_mem (b : _ → ZMod (p ^ (2 * k))) : A.θ (characteristic b) ∈ A.level (2 * k) :=
  A.mem_level.2 fun σ h => by rw [map_θ_characteristic, reduce_eq_iff.2 h, map_one, Matrix.one_mulVec]

variable {A}

theorem mul_subset_sections (hS : S ⊆ sections K (A.t ^ k)) (hT : T ⊆ sections K (A.t ^ l)) :
    S * T ⊆ sections K (A.t ^ (k + l)) :=
  Set.mul_subset_iff.2 fun _ hf _ hg => pow_add A.t k l ▸ mul_mem_sections (hS hf) (hT hg)

theorem pow_subset_sections (hS : S ⊆ sections K (A.t ^ k)) : ∀ l, S ^ l ⊆ sections K (A.t ^ (k * l))
  | 0 => Set.one_subset.2 (mem_sections_of_mem Set.one_mem_one K.one_mem)
  | l + 1 => mul_subset_sections (pow_subset_sections hS l) hS

namespace DeckGroup
variable {G : Type} [Group G] (D : DeckGroup A n G)

theorem apply_eq (hf : f ∈ A.level n) {σ σ' : F ≃ₐ[A.X] F} (h : D.hom σ = D.hom σ') : σ f = σ' f :=
  apply_eq_of_reduce_eq A hf (D.eq_iff.1 h)

theorem lift_mul (hf : f ∈ A.level n) (g h : G) : D.lift (g * h) f = D.lift g (D.lift h f) :=
  D.apply_eq (σ' := D.lift g * D.lift h) hf (by simp only [map_mul, D.hom_lift])

variable (ι) in
def values (k : ℕ) (f : F) (x : Frame ι A) (g : G) : ℂ := x.value k (D.lift g f)

theorem values_of_mem (hf : f ∈ A.X) : D.values ι k f = fun x _ => x.value k f :=
  funext₂ fun x g => congrArg (x.value k) ((D.lift g).commutes ⟨f, hf⟩)

theorem span_mul_le (hS : S ⊆ sections K (A.t ^ k)) (hT : T ⊆ sections K (A.t ^ l)) :
    span ℂ (D.values ι k '' S) * span ℂ (D.values ι l '' T) ≤ span ℂ (D.values ι (k + l) '' (S * T)) := by
  rw [span_mul_span]
  refine span_mono ?_
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  refine ⟨_, Set.mul_mem_mul ha hb, funext₂ fun x g => ?_⟩
  simp only [values, Pi.mul_apply, ← Frame.value_conjugate, Frame.value_mul _ (hS ha) (hT hb)]

theorem span_pow_le (hS : S ⊆ sections K (A.t ^ k)) :
    ∀ l, span ℂ (D.values ι k '' S) ^ l ≤ span ℂ (D.values ι (k * l) '' (S ^ l))
  | 0 => Submodule.one_le.2 (subset_span ⟨1, Set.one_mem_one, by ext; simp [values, Frame.value]⟩)
  | l + 1 => (mul_le_mul' (span_pow_le hS l) le_rfl).trans (D.span_mul_le (pow_subset_sections hS l) hS)

theorem inner_mem_span {α : Type} [Fintype α] {f : α → F} (hf : ∀ a, f a ∈ S) (w : EuclideanSpace ℂ α) :
    (fun x g => ⟪w, .toLp 2 fun a => D.values ι k (f a) x g⟫_ℂ) ∈ span ℂ (D.values ι k '' S) := by
  convert (span ℂ (D.values ι k '' S)).sum_smul_mem (t := Finset.univ) (fun a => starRingEnd ℂ (w a))
    fun a _ => subset_span ⟨f a, hf a, rfl⟩ using 1
  ext; simp [PiLp.inner_apply, mul_comm]

theorem mem_span (hS : S ⊆ sections (A.level n) (A.t ^ k)) (hf : f ∈ sections (A.level n) (A.t ^ k))
    (h : D.values ι k f ∈ span ℂ (D.values ι k '' S)) : f ∈ span Qbar S := by
  let φ := (LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) 1).compLeft (Frame ι A)
  have e {f} (hf : f ∈ sections (A.level n) (A.t ^ k)) : φ (D.values ι k f) = fun x => x.value k f :=
    funext fun x => congrArg (x.value k) (D.apply_eq (σ' := 1) (mem_of_mem_sections hf) (by rw [D.hom_lift, map_one]))
  have := apply_mem_span_image_of_mem_span φ h
  rw [Set.image_image, e hf, Set.image_congr fun _ h => e (hS h)] at this
  exact Frame.mem_span_of_values ι hS hf this

theorem exists_values_mem {c : _ → Patch (Frame.base (ι := ι) (A := A))} (hc : ∀ x, IsSheet (c x)) :
    ∃ κ γ, ∀ k, ∀ f ∈ sections (A.level n) (A.t ^ k), D.values ι k f ∈ forms c κ γ k := by
  choose! κ σ e using Frame.exists_transition (ι := ι) (A := A)
  refine ⟨κ, fun x y => D.hom (σ x y), fun k f hf => ?_⟩
  have hn := mem_of_mem_sections hf
  refine ⟨fun x g => (hc x k _ (mem_sections_of_le (map_mem_sections _ hf)
    ((A.map_mem_tower _).2 (A.level_le_tower n hn)))).differentiableOn,
    (Frame.exists_bound ι hf).imp fun B h x g => ?_, fun x y h g => ?_⟩
  · rw [values, ← x.value_conjugate]; exact h _
  · rw [values, e x y h k _ (map_mem_sections _ hf), values, ← AlgEquiv.mul_apply]
    congr 2
    exact D.apply_eq hn (by simp only [map_mul, D.hom_lift])

end DeckGroup

variable (A ι) in
theorem exists_hasBoundedMoment : ∃ r ≠ 0, ∃ C ≥ 1, ∀ᶠ k in atTop, ∀ (G : Type) [Group G] [Fintype G]
    (D : DeckGroup A (2 * k) G), ∃ θ : Frame ι A → G → EuclideanSpace ℂ (Fin A.genus ⊕ Fin A.genus → ZMod (p ^ (2 * k))),
      HasBoundedMoment (span ℂ (D.values ι 1 '' (A.t ∪ Set.range fun b => A.θ (characteristic (k := k) b)))) θ r C := by
  obtain ⟨r, hr, C, hC, h⟩ := exists_theta_moment (Siegel.continuity p (Fin A.genus)) (ψ := ι ∘ A.ψ)
    (Frame.isCompact_range ι (θ_mem_sections_one A)) (Set.forall_mem_range.2 fun x => by
      simpa only [Frame.value, pow_one] using ⟨isThetaNull x.inChart, thetaNull_ne_zero x.inChart⟩)
  refine ⟨r, hr, C, hC, h.mono fun k ⟨t, h⟩ G _ _ D => ?_⟩
  replace h (x : Frame ι A) (g) := h (fun y => D.values ι 1 (A.θ y) x g)
    ⟨x.conjugate (D.lift g), funext fun _ => x.value_conjugate _⟩
  refine ⟨fun x g => thetaVector k t fun y => D.values ι 1 (A.θ y) x g, fun w => ?_, fun x y g g' b => ?_,
    fun x g => (h x g).1, fun x₀ g₀ x => ?_, fun x₀ => ?_⟩
  · simp only [thetaVector, inner_smul_right]
    exact smul_mem _ (t : ℂ) (D.inner_mem_span (f := fun b => A.θ (characteristic b)) (fun b => .inr ⟨b, rfl⟩) w)
  · simp only [inner_thetaVector, DeckGroup.values, D.lift_mul (θ_characteristic_mem A _), map_θ_characteristic A (D.lift b)]
    conv_rhs => rw [← sum_mulVec ((A.isSimilitude (D.lift b)).isUnit.map (reduce (2 * k)))]
  · simpa only [DeckGroup.values, A.map_θ, Function.comp_def] using (h x₀ g₀).2 _ ⟨x, rfl⟩ G (fun g => A.ρ (D.lift g))
      (fun _ => A.isSimilitude _) fun a b e => by simpa only [D.hom_lift] using D.eq_iff.2 e
  · have hs := x₀.inChart.1
    exact ⟨(·.value 1 x₀.unit), subset_span ⟨_, .inl hs, D.values_of_mem (A.isLinearSystem.subset hs)⟩,
      by simp [Frame.value, x₀.unit_ne_zero], fun x => by simpa only [Frame.value, pow_one] using x.le_two _ hs⟩

end Span

open Theta.Span in
theorem exists_sections_eq_mul_theta_pow (l₀ : ℕ) :
    ∃ (r l : ℕ) (s : Set F), l₀ ≤ l ∧ s.Finite ∧ s ⊆ sections A.X (A.t ^ l) ∧
      s ⊆ sections A.tower (A.t ^ l) ∧
      sections A.tower (A.t ^ (l + r)) = span Qbar s * span Qbar (Set.range A.θ) ^ r := by
  classical
  have ι := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom
  have := Hecke.ComplexPoint.compactSpace (ι := ι) A.isLinearSystem
  obtain ⟨a, ha, S, c, hS, hc, hv⟩ := exists_projectiveEmbedding ι A ⟨fun _ => Siegel.transformation p _,
    fun _ => Siegel.uniqueness p _, fun _ => Siegel.immersion p _, fun _ => Siegel.continuity p _⟩
  obtain ⟨r, hr, C, hC, hmoment⟩ := exists_hasBoundedMoment A ι
  obtain ⟨N, hN, R, h⟩ := hv.exists_mem_mul_pow hr hC a
  obtain ⟨l, hl, h⟩ := ((eventually_ge_atTop l₀).and h).exists
  have hSl := pow_subset_sections (hS.trans (sections_mono A.le_tower subset_rfl)) l
  refine ⟨R, a * l, S ^ l, hl.trans (Nat.le_mul_of_pos_left _ ha), by simpa using (S ^ l).finite_toSet,
    pow_subset_sections hS l, hSl, ?_⟩
  rw [span_pow, span_mul_span]
  refine le_antisymm (fun f hf => ?_) (span_le.2 (mul_subset_sections hSl
    (by simpa only [one_mul] using pow_subset_sections (Set.range_subset_iff.2 (θ_mem_sections_one A)) R)))
  obtain ⟨n, hn⟩ := A.mem_tower.1 (mem_of_mem_sections hf)
  obtain ⟨k, hk, hnk, hfix⟩ := (hmoment.and ((tendsto_id.const_mul_atTop' two_pos).eventually
    ((eventually_ge_atTop n).and (eventually_apply_eq_self A (mem_of_mem_sections hf) hN)))).exists
  replace hn : f ∈ A.level (2 * k) := A.level_mono hnk hn
  replace hf := mem_sections_of_le hf hn
  obtain ⟨G, _, _, ⟨D⟩⟩ := exists_deckGroup A (2 * k)
  obtain ⟨θ, hθ⟩ := hk G D
  obtain ⟨κ, γ, hforms⟩ := D.exists_values_mem hc
  set T := A.t ∪ Set.range fun b => A.θ (characteristic (k := k) b)
  have hTθ : T ⊆ Set.range A.θ := Set.union_subset A.subset_range (Set.range_comp_subset_range _ _)
  have hT : T ⊆ sections (A.level (2 * k)) (A.t ^ 1) := fun _ h =>
    mem_sections_of_le (Set.range_subset_iff.2 (θ_mem_sections_one A) (hTθ h))
      (h.elim (fun h => A.le_level _ (A.isLinearSystem.subset h)) fun ⟨b, e⟩ => e ▸ θ_characteristic_mem A b)
  have hS' : (S : Set F) ⊆ sections (A.level (2 * k)) (A.t ^ a) := hS.trans (sections_mono (A.le_level _) subset_rfl)
  have hTR := pow_subset_sections hT R
  have hle := D.span_pow_le (ι := ι) hT R
  rw [one_mul] at hTR hle
  refine span_mono (Set.mul_subset_mul_left (Set.pow_subset_pow_left hTθ)) <|
    D.mem_span (mul_subset_sections (pow_subset_sections hS' l) hTR) hf <|
    D.span_mul_le (pow_subset_sections hS' l) hTR <| mul_le_mul' (D.span_pow_le hS' l) hle <|
    h G _ κ γ _ _ θ (fg_span (S.finite_toSet.image _)) (fg_span ((A.isLinearSystem.finite.union (Set.finite_range _)).image _))
      (span_le.2 (Set.image_subset_iff.2 (hS'.trans (hforms a)))) (span_le.2 (Set.image_subset_iff.2 (hT.trans (hforms 1))))
      (fun w => ?_) hθ _ (hforms _ f hf) fun b hb x g => ?_
  · simpa only [fun f : S => D.values_of_mem (ι := ι) (k := a) (mem_of_mem_sections (hS f.2))] using
      D.inner_mem_span (ι := ι) (k := a) (S := S) (fun f : S => f.2) w
  · rw [DeckGroup.values, D.lift_mul hn, hfix _ trivial, DeckGroup.values]
    exact A.ρ.map_one ▸ D.eq_iff.1 (by rw [map_pow, D.hom_lift, hb, map_one])

end MainClauses.AnabelianReciprocity.Forms.Theta
