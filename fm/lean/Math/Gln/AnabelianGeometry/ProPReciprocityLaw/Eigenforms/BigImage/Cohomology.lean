import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.Commutators
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.Torelli
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Gram

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
open Filter Function Module Submodule ProP.Count Density
open scoped Matrix

variable {p g r : ℕ} [Fact p.Prime] {P G : Type} [Group P] [Group G] {α : G →* MulAut P} {t : Character p P}
  {ψ : P →* ℂ_[p]} {c : P → ℂ_[p]}

@[simps] def completedCharacter (t : Character p P) : P →* ℂ_[p] where
  toFun x := algebraMap (PadicAlgCl p) ℂ_[p] (t x)
  map_one' := by rw [map_one, Units.val_one, map_one]
  map_mul' x y := by rw [map_mul, Units.val_mul, map_mul]

theorem completedCharacter_apply_eq_one {y : P} : completedCharacter t y = 1 ↔ t y = 1 := by
  rw [completedCharacter_apply, FaithfulSMul.algebraMap_eq_one_iff, Units.val_eq_one]

theorem completedCharacter_ne_one : completedCharacter t ≠ 1 ↔ t ≠ 1 := by
  simp only [Ne, DFunLike.ext_iff, MonoidHom.one_apply, completedCharacter_apply_eq_one]

def completedRepresentation (ρ : G →* Mat r (PadicAlgCl p)) : G →* Mat r ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).mapMatrix.toMonoidHom.comp ρ

theorem trace_completedRepresentation (ρ : G →* Mat r (PadicAlgCl p)) (γ : G) :
    (completedRepresentation ρ γ).trace = algebraMap (PadicAlgCl p) ℂ_[p] (ρ γ).trace :=
  (AddMonoidHom.map_trace (algebraMap (PadicAlgCl p) ℂ_[p]) _).symm

theorem hasGram_completedRepresentation {ρ : G →* Mat r (PadicAlgCl p)} {d : ℕ} :
    HasGram (adjoint fun γ => (completedRepresentation ρ γ).trace) d .univ ↔
      HasGram (adjoint fun γ => (ρ γ).trace) d .univ := by
  refine exists_congr fun n => and_congr_right' ?_
  rw [← map_ne_zero (algebraMap (PadicAlgCl p) ℂ_[p]), RingHom.map_det]
  refine Iff.of_eq (congrArg (Matrix.det · ≠ (0 : ℂ_[p])) (Matrix.ext fun i j => ?_))
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, adjoint, trace_completedRepresentation]
  rw [map_sub, map_one, map_mul (algebraMap (PadicAlgCl p) ℂ_[p])]

@[simps] def contragredient {k : Type} [Field k] (ρ : G →* Mat r k) : G →* Mat r k where
  toFun γ := (ρ γ⁻¹)ᵀ
  map_one' := by simp
  map_mul' := by simp

variable [TopologicalSpace P]

theorem mem_cocycles : c ∈ cocycles ψ ↔ Continuous c ∧ ∀ x y, c (x * y) = c x + ψ x * c y := by
  refine ⟨fun h => ?_, fun h => subset_span h⟩
  induction h using span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp⟩
  | add _ _ _ _ h h' => exact ⟨h.1.add h'.1, fun x y => by simp [h.2, h'.2, mul_add, add_add_add_comm]⟩
  | smul z _ _ h => exact ⟨h.1.const_smul z, fun x y => by simp [h.2, mul_add, mul_left_comm]⟩

theorem algebraMap_mem_cocycles (d : crossedHoms t) :
    (fun y => algebraMap (PadicAlgCl p) ℂ_[p] (d.1 y)) ∈ cocycles (completedCharacter t) :=
  subset_span ⟨(continuous_algebraMap _ _).comp d.2.1, fun y z => by dsimp only; rw [d.2.2, map_add, map_mul]; rfl⟩

theorem mem_span_coboundary (ne : ψ ≠ 1) (hc : c ∈ cocycles ψ) (h : ∀ y, ψ y = 1 → c y = 0) :
    c ∈ span ℂ_[p] {fun x => ψ x - 1} := by
  obtain ⟨γ, hγ : ψ γ ≠ 1⟩ := DFunLike.ne_iff.1 ne
  have mul := (mem_cocycles.1 hc).2
  refine mem_span_singleton.2 ⟨c γ / (ψ γ - 1), funext fun x => ?_⟩
  have : c (x * γ) = c (γ * x) := by
    have := mul (γ * x) ((γ * x)⁻¹ * (x * γ))
    rwa [mul_inv_cancel_left, h ((γ * x)⁻¹ * (x * γ)) (by
      rw [map_mul, map_mul ψ x, mul_comm (ψ x), ← map_mul, ← map_mul, inv_mul_cancel, map_one]), mul_zero, add_zero] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.2 hγ)]
  linear_combination this - mul x γ + mul γ x

namespace IsActionOnTwistedCohomology
variable {N N' : Subgroup G} {ρ : N →* Mat r ℂ_[p]} (h : IsActionOnTwistedCohomology α ψ ρ)
include h

theorem restrict (le : N' ≤ N) : IsActionOnTwistedCohomology α ψ (ρ.comp (Subgroup.inclusion le)) :=
  h.imp fun _ h => ⟨h.1, fun c hc => ⟨(h.2 c hc).1, fun n => (h.2 c hc).2 ⟨n, le n.2⟩⟩⟩

theorem trace_eq {r' : ℕ} {ρ' : N →* Mat r' ℂ_[p]} (h' : IsActionOnTwistedCohomology α ψ ρ') {n : N}
    (keeps : ∀ c ∈ cocycles ψ, c ∘ α n.1⁻¹ ∈ cocycles ψ) : (ρ n).trace = (ρ' n).trace := by
  obtain ⟨θ, onto, h⟩ := h
  obtain ⟨θ', onto', h'⟩ := h'
  rw [← LinearMap.range_domRestrict, LinearMap.range_eq_top] at onto onto'
  obtain ⟨e, he⟩ : ∃ e : (Fin r → ℂ_[p]) ≃ₗ[ℂ_[p]] Fin r' → ℂ_[p], ∀ c ∈ cocycles ψ, e (θ c) = θ' c := by
    refine ⟨(LinearMap.quotKerEquivOfSurjective _ onto).symm ≪≫ₗ quotEquivOfEq _ _
      (Submodule.ext fun c => (h c c.2).1.trans (h' c c.2).1.symm) ≪≫ₗ LinearMap.quotKerEquivOfSurjective _ onto',
      fun c hc => ?_⟩
    rw [show θ c = θ.domRestrict (cocycles ψ) ⟨c, hc⟩ from rfl, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  have : e.conj (ρ n).toLin' = (ρ' n).toLin' := LinearMap.ext <| e.surjective.forall.2 <| onto.forall.2 fun c => by
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
      LinearMap.domRestrict_apply, ← (h c c.2).2, he _ (keeps c c.2), he c c.2, (h' c c.2).2]
  simpa using congrArg (LinearMap.trace _ _) this

end IsActionOnTwistedCohomology

variable [IsTopologicalGroup P] [CompactSpace P]

theorem exists_completedCharacter_eq (hψ : IsLocallyConstant ψ) :
    ∃ t : Character p P, IsOpen (t.ker : Set P) ∧ completedCharacter t = ψ := by
  obtain ⟨t, e⟩ := Gram.exists_character hψ
  obtain rfl : ψ = completedCharacter t := MonoidHom.ext e
  exact ⟨t, Subgroup.isOpen_mono (H₁ := (completedCharacter t).ker) (fun _ => completedCharacter_apply_eq_one.1)
    (hψ.isOpen_fiber 1), rfl⟩

omit [CompactSpace P] in
theorem isLocallyConstant_completedCharacter (ht : IsOpen (t.ker : Set P)) : IsLocallyConstant (completedCharacter t) :=
  (Character.isLocallyConstant ht).comp fun u => algebraMap (PadicAlgCl p) ℂ_[p] u.1

variable [TotallyDisconnectedSpace P]

theorem exists_linearMap_of_mem_cocycles (hP : IsProSurfaceGroup p g P) (ht : IsOpen (t.ker : Set P))
    (hc : c ∈ cocycles (completedCharacter t)) :
    ∃ L : Member t →ₗ[PadicAlgCl p] ℂ_[p], ∀ y, t y = 1 → c y = L (memberClass t y) := by
  classical
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  obtain ⟨I, B⟩ : Σ I : Type, Basis I (PadicAlgCl p) ℂ_[p] := ⟨_, .ofVectorSpace _ _⟩
  have coordinate (i) : ∃ d : crossedHoms t, ∀ j, d.1 (Sum.elim a b j) = B.coord i (c (Sum.elim a b j)) := by
    have crossed : IsCrossedHom t fun x => B.coord i (c x) := fun x y => by
      simp only [(mem_cocycles.1 hc).2, completedCharacter_apply, ← Algebra.smul_def, map_add, map_smul, smul_eq_mul]
    obtain ⟨d, hd, ha, hb⟩ :=
      exists_crossedHom hP.1 h ht ((crossed.apply_surfaceWord a b).symm.trans (h.1 ▸ crossed.apply_one))
    exact ⟨⟨d, hd⟩, Sum.forall.2 ⟨congrFun ha, congrFun hb⟩⟩
  choose d hd using coordinate
  obtain ⟨s, hs⟩ := Finite.exists_le fun j => (B.repr (c (Sum.elim a b j))).support
  obtain ⟨c', hc', eq⟩ : ∃ c' ∈ cocycles (completedCharacter t), ∀ y, c' y = c y - ∑ i ∈ s, (d i).1 y • B i :=
    ⟨_, sub_mem hc (sum_mem (t := s) fun i _ => smul_mem _ (B i) (algebraMap_mem_cocycles (d i))), fun y => by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Algebra.smul_def, mul_comm]⟩
  have generators (j) : c' (Sum.elim a b j) = 0 := by
    simp only [eq, hd, sub_eq_zero]
    exact (B.linearCombination_repr _).symm.trans (Finsupp.linearCombination_apply_of_mem_supported _ (hs j))
  obtain ⟨cont, mul⟩ := mem_cocycles.1 hc'
  have one : c' 1 = 0 := by simpa using mul 1 1
  have zero : ∀ y, c' y = 0 := mem_of_generators hP.1 h
    { carrier := {x | c' x = 0}
      one_mem' := one
      mul_mem' := by simp +contextual [mul]
      inv_mem' := fun {x} (hx : c' x = 0) => by simpa [one, hx] using (mul x⁻¹ x).symm }
    (isClosed_eq cont continuous_const) (fun j => generators (.inl j)) fun j => generators (.inr j)
  refine ⟨∑ i ∈ s, (Dual.eval _ _ (cohomologyClass ht (d i))).smulRight (B i), fun y hy => ?_⟩
  simpa [eq, sub_eq_zero, cohomologyClass_apply ht _ hy] using zero y

variable [TopologicalSpace G]

namespace IsSurfaceAction
variable (hα : IsSurfaceAction p g α)
include hα

theorem exists_isActionOnTwistedCohomology (ht : IsOpen (t.ker : Set P)) (ne : t ≠ 1) :
    ∃ b : Basis (Fin (2 * g - 2)) (PadicAlgCl p) (Member t),
      IsActionOnTwistedCohomology α (completedCharacter t) (contragredient (completedRepresentation (hα.magnus b ht))) := by
  have := hα.surface.finiteDimensional_cohomology ht
  obtain ⟨x, b, hb⟩ := Gram.exists_basis (span_memberClass t) (hα.surface.finrank_member ht ne)
  have hx (j) : t (x j) = 1 := by_contra fun n => b.ne_zero j <| (hb j).trans (LinearMap.ext fun f => f.2.1.2.1 _ n)
  refine ⟨b, .funLeft _ _ x, (eq_top_iff_forall_basis_mem (Pi.basisFun _ _)).2 fun j => ?_, fun c hc => ?_⟩
  · obtain ⟨d, hd⟩ := ((bijective_dual_eval (PadicAlgCl p) (cohomology t)).2.comp
      (cohomologyClass_surjective ht ne)) (b.coord j)
    refine ⟨_, algebraMap_mem_cocycles d, funext fun i => ?_⟩
    have : d.1 (x i) = b.coord j (b i) := by simp [← hd, hb, cohomologyClass_apply ht d (hx i)]
    rw [LinearMap.funLeft_apply, this, b.coord_apply, b.repr_self_apply, apply_ite (algebraMap _ _), map_one, map_zero,
      Pi.basisFun_apply, Pi.single_apply]
  obtain ⟨L, hL⟩ := exists_linearMap_of_mem_cocycles hα.surface ht hc
  have values (j) : c (x j) = L (b j) := by rw [hL _ (hx j), hb]
  refine ⟨⟨fun zero => ?_, fun h => ?_⟩, fun n => funext fun j => ?_⟩
  · obtain rfl : L = 0 := b.ext fun j => (values j).symm.trans (congrFun zero j)
    exact mem_span_coboundary (completedCharacter_ne_one.2 ne) hc fun y hy => hL y (completedCharacter_apply_eq_one.1 hy)
  · obtain ⟨z, rfl⟩ := mem_span_singleton.1 h
    exact funext fun j => by simp [hx]
  have fix : FixesCharacter t (α n.1⁻¹) := hα.fixesCharacter ht n⁻¹
  rw [LinearMap.funLeft_apply, comp_apply, hL _ ((fix.2 _).trans (hx j)), ← memberAction_memberClass fix, ← hb,
    ← b.sum_repr (memberAction _ _ _), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← values, Algebra.smul_def, ← LinearMap.toMatrix_apply]
  rfl

theorem trace_eq_memberTrace (ht : IsOpen (t.ker : Set P)) (ne : t ≠ 1) {N : Subgroup G} (le : N ≤ torelliPart p α)
    {ρ : N →* Mat r ℂ_[p]} (h : IsActionOnTwistedCohomology α (completedCharacter t) ρ) (n : N) :
    (ρ n).trace = algebraMap (PadicAlgCl p) ℂ_[p] (memberTrace t (α n.1⁻¹)) := by
  obtain ⟨b, hb⟩ := hα.exists_isActionOnTwistedCohomology ht ne
  have fix : FixesCharacter t (α n.1⁻¹) := hα.fixesCharacter ht ⟨_, le n⁻¹.2⟩
  have keeps (c) (hc : c ∈ cocycles (completedCharacter t)) : c ∘ α n.1⁻¹ ∈ cocycles (completedCharacter t) := by
    obtain ⟨cont, mul⟩ := mem_cocycles.1 hc
    refine mem_cocycles.2 ⟨cont.comp fix.1, fun x y => ?_⟩
    simp only [comp_apply, map_mul, mul, completedCharacter_apply, fix.2]
  rw [h.trace_eq (hb.restrict le) keeps, MonoidHom.comp_apply, contragredient_apply, Matrix.trace_transpose,
    trace_completedRepresentation, magnus_apply, trace_actionMatrix, Subgroup.coe_inv, Subgroup.coe_inclusion]

variable (big : HasBigImage p α)
include big

theorem eventually_hasGram : ∀ᶠ t in generic p P, IsOpen (t.ker : Set P) ∧ t ≠ 1 ∧
    HasGram (adjoint fun n : torelliPart p α => memberTrace t (α n)) ((2 * g - 2) ^ 2 - 1) .univ := by
  obtain ⟨S, hS, spans⟩ := big.spans
  have hg := hα.genus
  have : NeZero (2 * g - 2) := ⟨by omega⟩
  filter_upwards [eventually_isOpen_ker, hα.surface.eventually_ne_one (by omega),
    S.eventually_all.2 fun y hy => eventually_apply_ne_one (hS y hy)] with t ht ne h
  obtain ⟨b, hb⟩ := hα.exists_isActionOnTwistedCohomology ht ne
  suffices HasGram (adjoint fun n => (hα.magnus b ht n).trace) ((2 * g - 2) ^ 2 - 1) .univ from
    ⟨ht, ne, by simpa only [magnus_apply, trace_actionMatrix] using this⟩
  rw [← hasGram_completedRepresentation]
  generalize completedRepresentation (hα.magnus b ht) = ρ at hb
  have := spans _ (isLocallyConstant_completedCharacter ht) (fun y hy => mt completedCharacter_apply_eq_one.1 (h y hy))
    _ _ hb
  exact Gram.hasGram_adjoint ρ (S := Set.range (contragredient ρ))
    (Set.forall_mem_range.2 fun n => ⟨1, n⁻¹, trivial, by rw [one_smul, contragredient_apply]⟩) this

theorem eq_one_of_memberTrace_eq {l : P →* Multiplicative ℤ_[p]} (hl : Continuous l)
    (h : ∀ n ∈ commutator (torelliPart p α), ∀ s t : Character p P, IsOpen (s.ker : Set P) → IsOpen (t.ker : Set P) →
      s ≠ 1 → t ≠ 1 → (∀ y, l y = 1 → s y = t y) → memberTrace s (α n) = memberTrace t (α n)) : l = 1 := by
  have := hα.normal
  have hg := hα.genus
  have le := Subgroup.map_subtype_le (commutator (torelliPart p α))
  refine big.traces _ l inferInstance le hl ?_ fun η ψ hη hψ ker ne ne' r ρ ρ' hρ hρ' n => ?_
  · obtain ⟨t, ht, ne, gram⟩ := (hα.eventually_hasGram big).exists
    obtain ⟨b, hb⟩ := hα.exists_isActionOnTwistedCohomology ht ne
    refine ⟨_, isLocallyConstant_completedCharacter ht, completedCharacter_ne_one.2 ne, _, _, hb.restrict le,
      eq_top_mono (span_mono ?_)
        (span_commutator_eq_top (contragredient (completedRepresentation (hα.magnus b ht))) (by omega) ?_)⟩
    · exact Set.image_subset_iff.2 fun n hn => ⟨⟨n, n, hn, rfl⟩, rfl⟩
    convert (hasGram_completedRepresentation (ρ := hα.magnus b ht)).2
      (by simpa only [magnus_apply, trace_actionMatrix] using gram) using 1
    exact funext fun n => by simp only [adjoint, contragredient_apply, Matrix.trace_transpose, inv_inv, mul_comm]
  obtain ⟨s, hs, e⟩ := exists_completedCharacter_eq (ψ := η * ψ) (hη.mul hψ)
  obtain ⟨t, ht, rfl⟩ := exists_completedCharacter_eq hψ
  rw [← e] at ne' hρ'
  rw [completedCharacter_ne_one] at ne ne'
  rw [hα.trace_eq_memberTrace ht ne le hρ, hα.trace_eq_memberTrace hs ne' le hρ']
  obtain ⟨_, m, hm, rfl⟩ := n
  refine congrArg _ (h m⁻¹ (inv_mem hm) s t hs ht ne' ne fun y hy => ?_).symm
  have := DFunLike.congr_fun e y
  rw [MonoidHom.mul_apply, MonoidHom.mem_ker.1 (ker hy), one_mul] at this
  exact Units.ext ((algebraMap (PadicAlgCl p) ℂ_[p]).injective this)

end IsSurfaceAction
end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
