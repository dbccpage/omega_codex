import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.GramMatrix.IntersectionForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.GramMatrix.Valuation
import Mathlib.LinearAlgebra.Dimension.Localization

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W V : Subgroup F} (L : SurfaceTowerFloor p ρ W)

def gr_T (N : Subgroup F) : Set L.P := {k | ∃ y : W, (y : F) ∈ N ∧ L.IsCrossedHomChain y k}

theorem noZeroSMulDivisors_chainsModRelation (A : Act L V) : NoZeroSMulDivisors (padicIntMvPowerSeries p L.h) (TT L) :=
  ⟨fun {a} {t} h => A.tf a t h⟩

theorem gr_tors (A : Act L V) (N : Subgroup F) (s : Set (gr_T L N))
    (hmax : ∀ i ∉ s, ∃ a : padicIntMvPowerSeries p L.h, a ≠ 0 ∧
      a • cl L (i : L.P) ∈ Submodule.span (padicIntMvPowerSeries p L.h) ((fun k : gr_T L N => cl L (k : L.P)) '' s)) :
    ∀ w ∈ L.ChainSpan N, ∃ a : padicIntMvPowerSeries p L.h, a ≠ 0 ∧ a • w ∈ Submodule.span (padicIntMvPowerSeries p L.h)
      (Set.range (Sum.elim (fun _ : Unit => L.rel) (fun x : s => ((x : gr_T L N) : L.P)))) := by
  haveI := gr_dom (p := p) L.h
  set Fs := Submodule.span (padicIntMvPowerSeries p L.h)
    (Set.range (Sum.elim (fun _ : Unit => L.rel) (fun x : s => ((x : gr_T L N) : L.P)))) with hFs
  have hrel : L.rel ∈ Fs := Submodule.subset_span ⟨Sum.inl (), rfl⟩
  have hgen : ∀ k ∈ gr_T L N, ∃ a : padicIntMvPowerSeries p L.h, a ≠ 0 ∧ a • k ∈ Fs := by
    intro k hk
    by_cases hks : (⟨k, hk⟩ : gr_T L N) ∈ s
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨Sum.inr ⟨_, hks⟩, rfl⟩⟩
    · obtain ⟨a, ha, hmem⟩ := hmax _ hks
      refine ⟨a, ha, ?_⟩
      have e1 : (fun k : gr_T L N => cl L (k : L.P)) '' s = cl L '' (Subtype.val '' s) := by
        rw [Set.image_image]
      rw [e1, ← Submodule.map_span] at hmem
      obtain ⟨y, hy, hyk⟩ := hmem
      have hyF : y ∈ Fs := by
        refine Submodule.span_mono ?_ hy
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
      have h2 : a • k - y ∈ Submodule.span (padicIntMvPowerSeries p L.h) {L.rel} := by
        refine (Submodule.Quotient.eq _).1 ?_
        rw [Submodule.Quotient.mk_smul]
        exact hyk.symm
      have h3 := Fs.add_mem ((Submodule.span_singleton_le_iff_mem _ _).2 hrel h2) hyF
      rwa [sub_add_cancel] at h3
  intro w hw
  change w ∈ Submodule.span (padicIntMvPowerSeries p L.h) (gr_T L N) at hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact Fs.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have e : (a * b) • (x + y) = b • (a • x) + a • (b • y) := by
      rw [smul_add, smul_smul, smul_smul, mul_comm b a]
    rw [e]
    exact Fs.add_mem (Fs.smul_mem _ hax) (Fs.smul_mem _ hby)
  | smul c x _ hx =>
    obtain ⟨a, ha, hax⟩ := hx
    refine ⟨a, ha, ?_⟩
    rw [smul_comm]
    exact Fs.smul_mem _ hax

theorem gr_indep (A : Act L V) (N : Subgroup F) (s : Set (gr_T L N))
    (hs : LinearIndependent (padicIntMvPowerSeries p L.h) (fun x : s => cl L ((x : gr_T L N) : L.P))) (hh : 1 ≤ L.h) :
    LinearIndependent (padicIntMvPowerSeries p L.h) (Sum.elim (fun _ : Unit => L.rel) (fun x : s => ((x : gr_T L N) : L.P))) := by
  haveI := gr_dom (p := p) L.h
  refine LinearIndependent.sum_type ?_ ?_ ?_
  · exact linearIndependent_unique_iff.2 (as_rel_ne L A hh)
  · exact LinearIndependent.of_comp (cl L) hs
  · rw [Submodule.disjoint_def]
    intro x hx1 hx2
    obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx2
    rw [Set.range_const] at hx1
    have hcl := (Submodule.Quotient.mk_eq_zero (Submodule.span (padicIntMvPowerSeries p L.h) {L.rel})).2 hx1
    rw [← Submodule.mkQ_apply, map_finsuppSum] at hcl
    have h0 : Finsupp.linearCombination (padicIntMvPowerSeries p L.h) (fun x : s => cl L ((x : gr_T L N) : L.P)) f = 0 := by
      rw [Finsupp.linearCombination_apply]
      simpa only [map_smul] using hcl
    rw [linearIndependent_iff.1 hs f h0, Finsupp.sum_zero_index]

theorem gr_gram (A : Act L V) (N : Subgroup F) (r : ℕ) (hN : ∀ y ∈ N, L.ab y = 0) (hS : L.Spl N r) :
    ∃ v : ℕ, Gram L N r v := by
  classical
  haveI := gr_dom (p := p) L.h
  haveI := noZeroSMulDivisors_chainsModRelation L A
  have hh : 1 ≤ L.h := le_trans (by norm_num) hS.1
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn (padicIntMvPowerSeries p L.h) (fun k : gr_T L N => cl L (k : L.P))
  have hs' : LinearIndependent (padicIntMvPowerSeries p L.h) (fun x : s => cl L ((x : gr_T L N) : L.P)) := hs
  have hind := gr_indep L A N s hs' hh
  have htor := gr_tors L A N s hmax
  set t := Sum.elim (fun _ : Unit => L.rel) (fun x : s => ((x : gr_T L N) : L.P)) with ht
  have hFle : Submodule.span (padicIntMvPowerSeries p L.h) (Set.range t) ≤ L.ChainSpan N := by
    rw [Submodule.span_le]
    rintro _ ⟨i | x, rfl⟩
    · exact relation_mem_chainSpan L A N
    · exact Submodule.subset_span x.1.2
  have hrk : Module.rank (padicIntMvPowerSeries p L.h) (L.ChainSpan N) = Cardinal.mk (Unit ⊕ s) := by
    have e1 := rank_quotient_add_rank_of_isDomain
      ((Submodule.span (padicIntMvPowerSeries p L.h) (Set.range t)).comap (L.ChainSpan N).subtype)
    have e2 : Module.rank (padicIntMvPowerSeries p L.h)
        ((L.ChainSpan N) ⧸ (Submodule.span (padicIntMvPowerSeries p L.h) (Set.range t)).comap (L.ChainSpan N).subtype) = 0 := by
      rw [rank_eq_zero_iff]
      intro x
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨a, ha, haw⟩ := htor w w.2
      refine ⟨a, ha, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact haw
    rw [e2, zero_add, (Submodule.comapSubtypeEquivOfLe hFle).rank_eq, rank_span hind,
      Cardinal.mk_range_eq _ hind.injective] at e1
    exact e1.symm
  have hfin := hS.2.1
  have hsfin : Finite s := by
    by_contra hinf
    haveI : Infinite s := not_finite_iff_infinite.1 hinf
    have : Module.finrank (padicIntMvPowerSeries p L.h) (L.ChainSpan N) = 0 := by
      unfold Module.finrank
      rw [hrk]
      exact Cardinal.toNat_eq_zero.2 (Or.inr (Cardinal.aleph0_le_mk _))
    omega
  haveI := Fintype.ofFinite s
  have hcard : Fintype.card s = r := by
    have : Module.finrank (padicIntMvPowerSeries p L.h) (L.ChainSpan N) = Fintype.card (Unit ⊕ s) := by
      unfold Module.finrank
      rw [hrk, Cardinal.mk_fintype, Cardinal.toNat_natCast]
    rw [Fintype.card_sum, Fintype.card_unit] at this
    omega
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let k : Fin r → L.P := fun i => ((e i : gr_T L N) : L.P)
  have hdet : (Matrix.of fun i j : Fin r => L.b (k i) (k j)).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hcG⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    set z := ∑ i, c i • k i with hz
    have hzJ : z ∈ L.ChainSpan N :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (e i).1.2)
    have hzk : ∀ j, L.b z (k j) = 0 := by
      intro j
      rw [hz, gr_b_sum_left]
      have := congrFun hcG j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      exact this
    have hzrel : L.b z L.rel = 0 := by rw [gr_b_rel L A, boundary_chainSpan_eq_zero L A N hN z hzJ, neg_zero]
    have hzF : ∀ w ∈ Submodule.span (padicIntMvPowerSeries p L.h) (Set.range t), L.b z w = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i | x, rfl⟩ := hx
        · exact hzrel
        · show L.b z ((x : gr_T L N) : L.P) = 0
          have := hzk (e.symm x)
          simpa [k] using this
      | zero =>
        have := gr_b_smul_right L A 0 z 0
        rwa [zero_smul, map_zero, zero_mul] at this
      | add x y _ _ hx hy => rw [gr_b_add_right L A, hx, hy, add_zero]
      | smul a x _ hx => rw [gr_b_smul_right L A, hx, mul_zero]
    have hzJJ : ∀ w ∈ L.ChainSpan N, L.b z w = 0 := by
      intro w hw
      obtain ⟨a, ha, haw⟩ := htor w hw
      have h1 := hzF _ haw
      rw [gr_b_smul_right L A] at h1
      have hia : A.ι a ≠ 0 := by
        intro h
        exact ha (A.ι.injective (h.trans (map_zero A.ι).symm))
      exact (mul_eq_zero.1 h1).resolve_left hia
    obtain ⟨c0, hc0⟩ := hS.2.2.1 z hzJ hzJJ
    have hclz : cl L z = 0 := by
      rw [hc0, map_smul]
      show c0 • (Submodule.span (padicIntMvPowerSeries p L.h) {L.rel}).mkQ L.rel = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _),
        smul_zero]
    rw [hz, map_sum] at hclz
    simp only [map_smul] at hclz
    have hind2 := hs'.comp e e.injective
    exact hc (funext (Fintype.linearIndependent_iff.1 hind2 c hclz))
  obtain ⟨v', u, hdu, hpu⟩ := gr_val _ hdet
  exact ⟨v', k, v', u, fun i => (e i).1.2, le_rfl, hpu, hdu⟩

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
