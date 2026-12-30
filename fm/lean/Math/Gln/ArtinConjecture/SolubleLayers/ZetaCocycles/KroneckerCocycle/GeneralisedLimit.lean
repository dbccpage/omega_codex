import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.HahnBanachIngleton
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Compactoid
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Join
open CompactoidLinearLimit
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {n I : Type} {l : Filter I}

variable (p l) in
structure Limit where
  L : (I → Witt p) →ₗ[Witt p] Witt p
  hL : ∀ a w, (∀ᶠ i in l, a i = w) → L a = w
  Λ : (I → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]
  eq : ∀ y z, Lim l L y z → Λ y = z

theorem nonempty_limit [l.NeBot] : Nonempty (Limit p l) :=
  let ⟨L, hL⟩ := Witt.exists_lim (p := p) l
  let ⟨Λ, h⟩ := exists_linear (F := ℂ_[p]) hL Witt.norm_le
  ⟨L, hL, Λ, h⟩

theorem tame {ν : I → AdelicDistribution k p n} (hν : ∀ i, IsDist (ν i)) {f} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tame (Witt p) l fun i => ν i f := fun ε hε => by
  classical
  let B := IsUltrametricDist.closedBall_openAddSubgroup ℂ_[p] hε
  have := QuotientAddGroup.discreteTopology (N := B.toAddSubgroup) B.isOpen
  let u (x) : ℂ_[p] ⧸ B.toAddSubgroup := f x
  have u1 : Continuous u := QuotientAddGroup.continuous_mk.comp hf
  have u2 : HasCompactSupport u := hs.comp_left (g := QuotientAddGroup.mk) rfl
  let s := (u2.isCompact_range u1).finite_of_discrete.toFinset.erase 0
  let χ (b : ℂ_[p] ⧸ B.toAddSubgroup) := (fun a => if a = b then (1 : ℂ_[p]) else 0) ∘ u
  let g := (fun a : ℂ_[p] ⧸ B.toAddSubgroup => if a = 0 then 0 else a.out) ∘ u
  have e : g = ∑ b ∈ s, b.out • χ b := by
    ext x; simp only [g, χ, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_ite, smul_zero, Finset.sum_ite_eq]; simp [s]
  refine ⟨_, Submodule.fg_span (s.finite_toSet.image Quotient.out), .of_forall fun i => ⟨ν i g, ?_, ?_⟩⟩
  · rw [e, map_sum]; refine sum_mem fun b hb => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    exact Submodule.smul_mem _ (⟨_, (hν i).witt (χ b) (continuous_of_discreteTopology.comp u1)
      (u2.comp_left (if_neg (Finset.ne_of_mem_erase hb).symm)) fun x => by
        simp only [χ, Function.comp_apply]; split_ifs <;> simp⟩ : Witt p) (Submodule.subset_span (mem_image_of_mem _ hb))
  · rw [← map_sub]
    refine (hν i).bound (f - g) (hf.sub (continuous_of_discreteTopology.comp u1)) (hs.sub (u2.comp_left (if_pos rfl))) _ fun x =>
      mem_closedBall_zero_iff.1 ((QuotientAddGroup.eq_iff_sub_mem (N := B.toAddSubgroup)).1 ?_)
    simp only [g, Function.comp_apply]; split_ifs with h; exacts [h, (QuotientAddGroup.out_eq' _).symm]

namespace Limit
variable (M : Limit p l)

theorem witt (a : I → Witt p) : Lim l M.L (fun i => (a i).1) (M.L a).1 := by
  simpa [Subring.smul_def] using (fin_smul (L := M.L) a (1 : ℂ_[p])).lim (l := l)

theorem const {y z} (h : ∀ᶠ i in l, y i = z) : M.Λ y = z := by
  simpa [M.hL 1 1 (by simp)] using M.eq y _ (((M.witt 1).mul z).congr (h.mono fun i e => by simp [e]))

theorem lim {y : I → ℂ_[p]} (h : Tame (Witt p) l y) : Lim l M.L y (M.Λ y) := by
  obtain ⟨z, hz⟩ := h.exists_lim M.hL Witt.norm_le; rwa [M.eq _ _ hz]

def dist (ν : I → AdelicDistribution k p n) : AdelicDistribution k p n := M.Λ ∘ₗ .pi ν

theorem dist_apply (ν : I → AdelicDistribution k p n) (f) : M.dist ν f = M.Λ fun i => ν i f := rfl

theorem isDist {ν : I → AdelicDistribution k p n} (hν : ∀ i, IsDist (ν i)) : IsDist (M.dist ν) where
  bound f hf hs r hr := (M.lim (tame hν hf hs)).norm_le M.hL Witt.norm_le ((norm_nonneg _).trans (hr 0))
    (.of_forall fun i => (hν i).bound f hf hs r hr)
  witt f hf hs h := by rw [dist_apply, M.eq _ _ (M.witt fun i => ⟨_, (hν i).witt f hf hs h⟩)]; exact Subtype.mem _

theorem tsum {C A : Type} [NormedField C] [CompleteSpace C] (c : ℂ_[p] →+* C) (hc : ∀ x, ‖c x‖ = ‖x‖) {t : A → C}
    (ht : Tendsto t cofinite (𝓝 0)) {ν : A → I → AdelicDistribution k p n} (hν : ∀ a i, IsDist (ν a i)) {f} (hf : Continuous f ∧ HasCompactSupport f)
    {u : C} {y} (h : ∀ᶠ i in l, u * ∑' a, t a * c (ν a i f) = c (y i)) : u * ∑' a, t a * c (M.dist (ν a) f) = c (M.Λ y) := by
  have : IsUltrametricDist C := .isUltrametricDist_of_forall_norm_natCast_le_one fun m => by
    rw [← map_natCast c, hc]; exact IsUltrametricDist.norm_natCast_le_one _ _
  let _ := (c.comp (Witt p).subtype).toAlgebra
  let e : ℂ_[p] →ₗ[Witt p] C := ⟨⟨c, c.map_add⟩, fun a => c.map_mul a⟩
  have hW (a : Witt p) : ‖algebraMap _ C a‖ ≤ 1 := (hc _).trans_le (Witt.norm_le a)
  obtain ⟨r, hr⟩ := hf.1.bounded_above_of_compact_support hf.2
  have lim {y} (h : Tame (Witt p) l y) : Lim l M.L (fun i => c (y i)) (c (M.Λ y)) :=
    (M.lim h).map e (AddMonoidHomClass.isometry_of_norm c hc).continuous
  have := ((Lim.tsum ht (fun a => lim (tame (hν a) hf.1 hf.2)) (fun i a => (hc _).trans_le ((hν a i).bound f hf.1 hf.2 r hr))
    fun a => (hc _).trans_le ((M.isDist (hν a)).bound f hf.1 hf.2 r hr)).mul u).congr h
  exact this.unique M.hL hW (lim (this.tame hW e hc))

end Limit
end ArtinSoluble.Z.K.Join
