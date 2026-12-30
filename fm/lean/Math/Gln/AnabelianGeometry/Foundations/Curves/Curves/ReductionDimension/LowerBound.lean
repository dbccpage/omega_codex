import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.UpperBound

noncomputable section

namespace PadicSections
namespace K

open B V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem residueOrZero_zero (O : ValuationSubring E) : ResidueOrZero₃ O 0 = 0 := by
  rw [residueOrZero_of_mem₂ O.zero_mem]
  exact map_zero _

theorem residueOrZero_one (O : ValuationSubring E) : ResidueOrZero₃ O 1 = 1 := by
  rw [residueOrZero_of_mem₂ O.one_mem]
  exact map_one _

theorem repr_red_eq_residueOrZero_repr (G : GoodRed E O F Fb) {ι : Type} {b : ι → F} (hb : RDimCut_Good G b)
    {x : F} (hx : x ∈ Submodule.span E (Set.range b)) (hxA : x ∈ G.A) :
    ∃ hm : G.red x ∈ Submodule.span (IsLocalRing.ResidueField O) (Set.range fun i => G.red (b i)),
      ∀ i, hb.2.repr ⟨G.red x, hm⟩ i = ResidueOrZero₃ O ((goodFamily_linearIndependent G hb).repr ⟨x, hx⟩ i) := by
  set l := (goodFamily_linearIndependent G hb).repr ⟨x, hx⟩ with hl
  have hxl : Finsupp.linearCombination E b l = x := by
    rw [hl, (goodFamily_linearIndependent G hb).linearCombination_repr]
  have hsum : x = ∑ i ∈ l.support, l i • b i := by
    rw [← hxl, Finsupp.linearCombination_apply, Finsupp.sum]
  have hO : ∀ i ∈ l.support, l i ∈ O := goodFamily_coeff_mem_of_sum_mem G hb l.support l (hsum ▸ hxA)
  obtain ⟨-, hred⟩ := reduction_sum_smul G hb.1 l.support l hO
  rw [← hsum] at hred
  set m := Finsupp.mapRange (ResidueOrZero₃ O) (residueOrZero_zero O) l with hmdef
  have hmx : Finsupp.linearCombination (IsLocalRing.ResidueField O) (fun i => G.red (b i)) m =
      G.red x := by
    rw [Finsupp.linearCombination_apply, hmdef, Finsupp.sum_mapRange_index (h := fun i a => a • G.red (b i)) (fun i => zero_smul _ _),
      hred, Finsupp.sum]
  have hm : G.red x ∈ Submodule.span (IsLocalRing.ResidueField O) (Set.range fun i => G.red (b i)) := by
    rw [← hmx]; exact Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨m, rfl⟩
  refine ⟨hm, fun i => ?_⟩
  rw [hb.2.repr_eq (l := m) (x := ⟨G.red x, hm⟩) hmx, hmdef, Finsupp.mapRange_apply]

theorem le_finrank_reductionSpan (G : GoodRed E O F Fb) : RDimCut_Lower G := by
  intro ι b hb
  have hli := goodFamily_linearIndependent G hb
  suffices H : ∀ n : ℕ, ∀ L : Submodule E F, L ≤ Submodule.span E (Set.range b) →
      FiniteDimensional E L → Module.finrank E L = n →
      n ≤ Module.finrank (IsLocalRing.ResidueField O) (ReductionSpan G L) from
    fun L hLe hfd => H _ L hLe hfd rfl
  intro n
  induction n with
  | zero => intros; exact Nat.zero_le _
  | succ n ih =>
    intro L hLe hfd hn
    have hne : L ≠ ⊥ := by
      rintro rfl; rw [finrank_bot] at hn; exact Nat.succ_ne_zero n hn.symm
    obtain ⟨f, hfL, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    set l := hli.repr ⟨f, hLe hfL⟩ with hl
    have hfl : Finsupp.linearCombination E b l = f := by
      rw [hl, hli.linearCombination_repr]
    have hsupp : l.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]; intro h0; apply hf0; rw [← hfl, h0, map_zero]
    obtain ⟨i0, hi0, -, hO⟩ := exists_coeff_of_largest_valuation O l.support hsupp l
    have hl0 : l i0 ≠ 0 := Finsupp.mem_support_iff.1 hi0
    have hf'L : (l i0)⁻¹ • f ∈ L := L.smul_mem _ hfL
    have hf'sum : (l i0)⁻¹ • f = ∑ i ∈ l.support, (l i * (l i0)⁻¹) • b i := by
      rw [← hfl, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    obtain ⟨hf'A, hf'r⟩ := RDimB_key G hb l.support (fun i => l i * (l i0)⁻¹) hO hi0
      (mul_inv_cancel₀ hl0)
    rw [← hf'sum] at hf'A hf'r
    have hrf' : hli.repr ⟨(l i0)⁻¹ • f, hLe hf'L⟩ i0 = 1 := by
      have : (⟨(l i0)⁻¹ • f, hLe hf'L⟩ : Submodule.span E (Set.range b)) =
          (l i0)⁻¹ • (⟨f, hLe hfL⟩ : Submodule.span E (Set.range b)) := rfl
      rw [this, map_smul, ← hl, Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hl0]
    let ψ : L →ₗ[E] E := (Finsupp.lapply i0) ∘ₗ hli.repr ∘ₗ Submodule.inclusion hLe
    have hψf' : ψ ⟨(l i0)⁻¹ • f, hf'L⟩ = 1 := hrf'
    have hrange : Module.finrank E (LinearMap.range ψ) = 1 := by
      apply le_antisymm
      · calc Module.finrank E (LinearMap.range ψ) ≤ Module.finrank E E := Submodule.finrank_le _
          _ = 1 := Module.finrank_self E
      · rw [Nat.one_le_iff_ne_zero]; intro h0
        rw [Submodule.finrank_eq_zero] at h0
        have : ψ ⟨(l i0)⁻¹ • f, hf'L⟩ ∈ LinearMap.range ψ := LinearMap.mem_range_self _ _
        rw [h0, Submodule.mem_bot, hψf'] at this; exact one_ne_zero this
    have hker : Module.finrank E (LinearMap.ker ψ) = n := by
      have := LinearMap.finrank_range_add_finrank_ker ψ; omega
    have hL''le : (LinearMap.ker ψ).map L.subtype ≤ L := by
      rintro _ ⟨x, _, rfl⟩; exact x.2
    have hL''rk : Module.finrank E ((LinearMap.ker ψ).map L.subtype) = n := by
      rw [Submodule.finrank_map_subtype_eq]; exact hker
    have hfd'' : FiniteDimensional E ((LinearMap.ker ψ).map L.subtype) :=
      Submodule.finiteDimensional_of_le hL''le
    have hih := ih _ (hL''le.trans hLe) hfd'' hL''rk
    have hfdR := (finrank_reductionSpan_le G L hfd).1
    have hsub : ReductionSpan G ((LinearMap.ker ψ).map L.subtype) ≤ ReductionSpan G L :=
      Submodule.span_mono (Set.image_mono fun x hx => ⟨hL''le hx.1, hx.2⟩)
    have hin : G.red ((l i0)⁻¹ • f) ∈ ReductionSpan G L :=
      Submodule.subset_span ⟨_, ⟨hf'L, hf'A⟩, rfl⟩
    have hred : LinearIndependent (IsLocalRing.ResidueField O) (fun i => G.red (b i)) := hb.2
    let W : Submodule (IsLocalRing.ResidueField O) Fb :=
      (LinearMap.ker ((Finsupp.lapply i0) ∘ₗ hred.repr)).map
        (Submodule.span (IsLocalRing.ResidueField O) (Set.range fun i => G.red (b i))).subtype
    have hW : ReductionSpan G ((LinearMap.ker ψ).map L.subtype) ≤ W := by
      unfold ReductionSpan
      rw [Submodule.span_le]
      rintro _ ⟨x, ⟨hxL, hxA⟩, rfl⟩
      obtain ⟨y, hyK, rfl⟩ := hxL
      obtain ⟨hm, hc⟩ := repr_red_eq_residueOrZero_repr G hb (hLe y.2) hxA
      refine ⟨⟨G.red y, hm⟩, ?_, rfl⟩
      have hy0 : hli.repr ⟨y, hLe y.2⟩ i0 = 0 := hyK
      have h1 : ResidueOrZero₃ O (hli.repr ⟨y, hLe y.2⟩ i0) = ResidueOrZero₃ O 0 := congrArg (ResidueOrZero₃ O) hy0
      have h2 : hred.repr ⟨G.red y, hm⟩ i0 = 0 := ((hc i0).trans h1).trans (residueOrZero_zero O)
      exact h2
    have hout : G.red ((l i0)⁻¹ • f) ∉ ReductionSpan G ((LinearMap.ker ψ).map L.subtype) := by
      intro hmem
      obtain ⟨z, hzK, hz⟩ := hW hmem
      obtain ⟨hm, hc⟩ := repr_red_eq_residueOrZero_repr G hb (hLe hf'L) hf'A
      have hzeq : z = ⟨G.red ((l i0)⁻¹ • f), hm⟩ := Subtype.ext hz
      have h1 : hred.repr z i0 = 0 := hzK
      rw [hzeq] at h1
      have h3 : ResidueOrZero₃ O (hli.repr ⟨(l i0)⁻¹ • f, hLe hf'L⟩ i0) = 0 := (hc i0).symm.trans h1
      rw [hrf', residueOrZero_one] at h3
      exact one_ne_zero h3
    have hlt : ReductionSpan G ((LinearMap.ker ψ).map L.subtype) < ReductionSpan G L :=
      lt_of_le_of_ne hsub fun h => hout (h ▸ hin)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

end K
end PadicSections
