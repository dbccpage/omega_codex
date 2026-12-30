import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Members
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.MagnusInvariants.RelationModuleHomology
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.MagnusInvariants.MinorsAndSemilinearDeterminants
import Gln.AnabelianGeometry.CoveringTowers.Surface.Fox

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Invariants
open Function Module Set Density.Measures
open Tower (Iwasawa IsFree IsProP)

variable {p r : ℕ} [Fact p.Prime] {P T : Type} [Group P] [TopologicalSpace P] [CommGroup T] [TopologicalSpace T]
  {π : P →ₜ* T} {M : Set (MulAut P)}

variable (p π) in
def cocycles : Set (P → Iwasawa p T) := {c | Continuous c ∧ ∀ u v, c (u * v) = c u + Iwasawa.of p (π u) * c v}

variable (p π M) in
def movedCocycles : Set (P → Iwasawa p T) := image2 (fun (α : MulAut P) c => c ∘ α - c) M (cocycles p π)

variable (π M) in
def movedCycles : Set P := image2 (fun α w => α w * w⁻¹) M {w | π w = 1}

theorem cocycle_conj {c : P → Iwasawa p T} (hc : c ∈ cocycles p π) (u : P) {w : P} (hw : π w = 1) :
    c (u * w * u⁻¹) = Iwasawa.of p (π u) * c w := by
  have := hc.2 (u * w * u⁻¹) u
  rw [inv_mul_cancel_right, hc.2 u, show π (u * w * u⁻¹) = 1 by simp [hw], map_one] at this
  linear_combination -this

section
variable (hM : ∀ α ∈ M, Continuous α ∧ ∀ u, π (α u) = π u)
include hM

theorem movedCocycles_subset : movedCocycles p π M ⊆ cocycles p π :=
  image2_subset_iff.2 fun α hα c hc => ⟨(hc.1.comp (hM α hα).1).sub hc.1, fun u v => by
    simp only [Pi.sub_apply, comp_apply, map_mul, hc.2, (hM α hα).2]
    ring⟩

theorem movedCycles_subset : movedCycles π M ⊆ {w | π w = 1} :=
  image2_subset_iff.2 fun α hα w _ => by simp [(hM α hα).2]

theorem pullback_inflate_apply {χ : T →* PadicAlgCl p} {α} (hα : α ∈ M) (f : cohomology (inflate π χ)) (u : P) :
    (pullback _ (inflate π χ) α f).1 u = f.1 (α u) :=
  pullback_apply (hM α hα).1 (fun u => Units.ext (congrArg χ ((hM α hα).2 u))) f u

end

theorem map_mul_inv_of_mem {t : Character p P} (f : cohomology t) {u v : P} (hu : t u = 1) (hv : t v = 1) :
    f.1 (u * v⁻¹) = f.1 u - f.1 v := by
  rw [eq_sub_iff_add_eq, ← f.2.1.2.2 _ (by simp [hu, hv]) _ hv, inv_mul_cancel_right]

variable (π) in
theorem eq_iff_cycles {t : Character p P} (ne : t ≠ 1) {f f' : cohomology t} :
    f = f' ↔ ∀ w, π w = 1 → f.1 w = f'.1 w := by
  refine ⟨fun e _ _ => e ▸ rfl, fun e => Subtype.ext (funext fun u => ?_)⟩
  by_cases hu : t u = 1
  · obtain ⟨γ, hγ⟩ := Character.exists_sub_one_ne_zero ne
    have := e (γ * u * γ⁻¹ * u⁻¹) (by simp)
    rw [map_mul_inv_of_mem f (by simpa) hu, map_mul_inv_of_mem f' (by simpa) hu, f.2.2, f'.2.2] at this
    exact mul_left_cancel₀ hγ (by linear_combination this)
  · rw [f.2.1.2.1 u hu, f'.2.1.2.1 u hu]

variable [IsTopologicalGroup P] [IsTopologicalGroup T] [CompactSpace T] {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T))

def specialise (c : cocycles p π) : crossedHoms (inflate π χ) :=
  ⟨fun u => Iwasawa.eval p χ hχ (c.1 u), (Iwasawa.continuous_eval_character hχ).comp c.2.1, fun u v => by
    simp only [c.2.2, map_add, map_mul, Iwasawa.eval_of]
    rfl⟩

def classAt (c : cocycles p π) : cohomology (inflate π χ) := cohomologyClass (isOpen_ker_inflate hχ) (specialise hχ c)

theorem classAt_apply (c : cocycles p π) {w : P} (hw : π w = 1) : (classAt hχ c).1 w = Iwasawa.eval p χ hχ (c.1 w) :=
  cohomologyClass_apply _ _ (by simp [inflate_apply_eq_one, hw])

variable [CompactSpace P] [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace T] [IsProP p T] {y : Fin (r + 1) → P}
  (h : IsFreeBasis p y)
include h

variable (π) in
open Tower.Fox in
theorem exists_cocycle (v : Fin (r + 1) → Iwasawa p T) : ∃ c : cocycles p π, ∀ i, c.1 (y i) = v i := by
  obtain ⟨f, hf⟩ := h.exists_lift (P := MagnusGroup p Unit T) (Forms.Rigidity.isProPGroup_of_tendsto IsProP.tendsto_pow)
    fun i => ⟨fun _ => v i, π (y i)⟩
  simp only [funext_iff, comp_apply] at hf
  have base : ∀ u, (f u).base = π u := basis_induction h (isClosed_eq (by fun_prop) (by fun_prop))
    (by simp [MagnusGroup.one_def]) (by simp [hf]) (by simp +contextual [MagnusGroup.mul_def])
  exact ⟨⟨fun u => (f u).vector (), (continuous_apply ()).comp (MagnusGroup.continuous_vector.comp f.continuous),
    by simp [MagnusGroup.mul_def, base]⟩, by simp [hf]⟩

variable (ne : inflate π χ ≠ 1)
include ne

theorem span_classAt : Submodule.span (PadicAlgCl p) (range (classAt (π := π) hχ)) = ⊤ := by
  have ht := isOpen_ker_inflate (π := π) hχ
  choose c hc using fun i => exists_cocycle π h (Pi.single i 1)
  refine Submodule.eq_top_iff'.2 ((cohomologyClass_surjective ht ne).forall.2 fun f => ?_)
  rw [show f = ∑ i, f.1 (y i) • specialise hχ (c i) from
    (h.bijective_values ht).1 (funext fun j => by simp [specialise, hc, Pi.single_apply]), map_sum]
  exact sum_mem fun i _ => map_smul (cohomologyClass ht) (f.1 (y i)) _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c i, rfl⟩)

variable (hM : ∀ α ∈ M, Continuous α ∧ ∀ u, π (α u) = π u) (a : ℕ)
include hM

theorem hasMinor_movedCycles :
    HasMinor (fun (c : cocycles p π) (w : movedCycles π M) => Iwasawa.eval p χ hχ (c.1 w)) a ↔
      a + finrank (PadicAlgCl p) (fixedSpace (pullback (inflate π χ) (inflate π χ) '' M)) ≤ r := by
  have ht := isOpen_ker_inflate (π := π) hχ
  have := h.finiteDimensional_cohomology ht
  rw [← h.finrank_cohomology ht ne]
  refine hasMinor_iff (span_classAt hχ h ne) (fun w : movedCycles π M => memberClass (inflate π χ) w.1)
    (fun c w => by rw [memberClass_apply, classAt_apply hχ c (movedCycles_subset hM w.2)]) fun f => ?_
  simp only [fixedSpace, Submodule.mem_iInf, forall_mem_image, LinearMap.mem_eqLocus, eq_iff_cycles π ne, memberClass_apply,
    Subtype.forall, movedCycles, forall_mem_image2]
  refine forall₄_congr fun α hα w (hw : π w = 1) => ?_
  rw [map_mul_inv_of_mem f, sub_eq_zero, pullback_inflate_apply hM hα] <;> simp [inflate_apply_eq_one, (hM α hα).2, hw]

theorem hasMinor_movedCocycles :
    HasMinor (fun (c : movedCocycles p π M) (w : {w | π w = 1}) => Iwasawa.eval p χ hχ (c.1 w)) a ↔
      a + finrank (PadicAlgCl p) (fixedSpace (memberAction (inflate π χ) '' M)) ≤ r := by
  have ht := isOpen_ker_inflate (π := π) hχ
  have := h.finiteDimensional_cohomology ht
  have moved {α} (hα : α ∈ M) (c : cocycles p π) (mem) :
      classAt hχ ⟨c.1 ∘ α - c.1, mem⟩ = pullback _ (inflate π χ) α (classAt hχ c) - classAt hχ c :=
    (eq_iff_cycles π ne).2 fun w hw => by simp [pullback_inflate_apply hM hα, classAt_apply, (hM α hα).2, hw]
  rw [← h.finrank_member ht ne, hasMinor_swap]
  refine hasMinor_iff (v := fun w : {w | π w = 1} => memberClass (inflate π χ) w.1) ?_
    (fun c : movedCocycles p π M => Dual.eval _ _ (classAt hχ ⟨c.1, movedCocycles_subset hM c.2⟩))
    (fun w c => by rw [Dual.eval_apply, memberClass_apply, classAt_apply hχ _ w.2]) fun v => ?_
  · refine Submodule.span_eq_top_of_ne_zero fun f hf => ?_
    simpa using (eq_iff_cycles π ne).not.1 hf
  simp only [fixedSpace, Submodule.mem_iInf, forall_mem_image, LinearMap.mem_eqLocus, Dual.eval_apply]
  refine ⟨?_, fun e α hα => LinearMap.ext_on_range (span_classAt hχ h ne) fun c => ?_⟩
  · rintro e ⟨_, α, hα, c, hc, rfl⟩
    rw [moved hα ⟨c, hc⟩, map_sub, ← memberAction_apply, e hα, LinearMap.id_apply, sub_self]
  · simpa [moved hα, sub_eq_zero] using e ⟨_, α, hα, c, c.2, rfl⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Invariants
