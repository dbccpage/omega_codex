import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LevelSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LiftConstantModulo

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem s2_ext {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b)
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) {t t' : V →* P}
    (ht : IsLocallyConstant t) (ht' : IsLocallyConstant t') (ha : ∀ i, t (a i) = t' (a i))
    (hb : ∀ i, t (b i) = t' (b i)) : t = t' := by
  have h1 := congrArg t hS.2.1
  rw [map_list_prod, List.map_ofFn, map_one] at h1
  obtain ⟨t0, -, hu⟩ := hS.2.2 P hP (fun i => t (a i)) (fun i => t (b i))
    (by simpa [Function.comp_def, map_mul, map_inv] using h1)
  rw [hu t ⟨ht, fun i => rfl, fun i => rfl⟩, hu t' ⟨ht', fun i => (ha i).symm, fun i => (hb i).symm⟩]

variable {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]} {g : ℕ} {a b : Fin g → V}

theorem s2_red_lc (hc : isAbelianizationCoords p V h π) (N : ℕ) : IsLocallyConstant (levelClassHom p hc N) := by
  have hi : ∀ i, IsLocallyConstant (fun x : V => PadicInt.toZModPow N (π i x)) := fun i =>
    (isLocallyConstant_toZModPow₄ p N).comp_continuous (hc.1 i).1.domRestrict
  have hf : IsLocallyConstant (fun x : V => levelClass₂ p π N (x : F)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hx : ∀ i, Filter.Eventually (fun y : V => PadicInt.toZModPow N (π i (y : F)) =
        PadicInt.toZModPow N (π i (x : F))) (nhds x) := fun i =>
      (IsLocallyConstant.iff_eventually_eq _).1 (hi i) x
    filter_upwards [Filter.eventually_all.2 hx] with y hy
    exact funext hy
  exact hf.comp Multiplicative.ofAdd

theorem s2_nsmul_eq_zero (N : ℕ) (q : levelQuotientGroup₂ p h N) : (p ^ N) • q = 0 := by
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem s2_isP (N : ℕ) (H : AddSubgroup (levelQuotientGroup₂ p h N)) :
    IsPGroup p (Multiplicative (levelQuotientGroup₂ p h N ⧸ H)) := by
  intro x
  refine ⟨N, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  induction Multiplicative.toAdd x using QuotientAddGroup.induction_on with
  | H q =>
    rw [← QuotientAddGroup.mk_nsmul, s2_nsmul_eq_zero, QuotientAddGroup.mk_zero]

theorem s2_bar_mem (hc : isAbelianizationCoords p V h π) (hS : SurfSys p V g a b) (N : ℕ)
    (H : AddSubgroup (levelQuotientGroup₂ p h N)) (ha : ∀ k, levelClass₂ p π N (a k : F) ∈ H)
    (hb : ∀ k, levelClass₂ p π N (b k : F) ∈ H) (q : levelQuotientGroup₂ p h N) : q ∈ H := by
  let t : V →* Multiplicative (levelQuotientGroup₂ p h N ⧸ H) :=
    (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' H)).comp (levelClassHom p hc N)
  have ht : IsLocallyConstant t := (s2_red_lc p hc N).comp _
  have hmem : ∀ x : V, t x = 1 ↔ levelClass₂ p π N (x : F) ∈ H := by
    intro x
    simp only [t, MonoidHom.coe_comp, Function.comp_apply, levelClassHom, MonoidHom.coe_mk,
      OneHom.coe_mk, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
      QuotientAddGroup.mk'_apply]
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, QuotientAddGroup.eq_zero_iff]
  have e := s2_ext p hS (s2_isP p N H) (t' := 1) ht (IsLocallyConstant.const 1)
    (fun k => by rw [MonoidHom.one_apply, hmem]; exact ha k)
    (fun k => by rw [MonoidHom.one_apply, hmem]; exact hb k)
  obtain ⟨x, hx, rfl⟩ := lev_bar_surj p hc N q
  have e' := DFunLike.congr_fun e ⟨x, hx⟩
  rw [MonoidHom.one_apply] at e'
  exact (hmem ⟨x, hx⟩).1 e'

def subOneMemIdealSubgroup (N : ℕ) (J : Ideal (levelGroupRing p h N)) : AddSubgroup (levelQuotientGroup₂ p h N) where
  carrier := {q | groupRingOf p q - 1 ∈ J}
  zero_mem' := by
    show groupRingOf p 0 - 1 ∈ J
    rw [groupRingOf, ← AddMonoidAlgebra.one_def, sub_self]
    exact J.zero_mem
  add_mem' := by
    intro q q' hq hq'
    show groupRingOf p (q + q') - 1 ∈ J
    have e : groupRingOf p (q + q') - 1 = groupRingOf p q * (groupRingOf p q' - 1) + (groupRingOf p q - 1) := by
      have e1 : groupRingOf p (q + q') = groupRingOf p q * groupRingOf p q' := by
        rw [groupRingOf, groupRingOf, groupRingOf, AddMonoidAlgebra.single_mul_single, mul_one]
      rw [e1]
      ring
    rw [e]
    exact J.add_mem (J.mul_mem_left _ hq') hq
  neg_mem' := by
    intro q hq
    show groupRingOf p (-q) - 1 ∈ J
    have e : groupRingOf p (-q) - 1 = -(groupRingOf p (-q) * (groupRingOf p q - 1)) := by
      have e1 : groupRingOf p (-q) * groupRingOf p q = 1 := by
        rw [groupRingOf, groupRingOf, AddMonoidAlgebra.single_mul_single, mul_one, neg_add_cancel]
        exact AddMonoidAlgebra.one_def.symm
      rw [mul_sub, e1, mul_one]
      ring
    rw [e]
    exact J.neg_mem (J.mul_mem_left _ hq)

theorem s2_span (hc : isAbelianizationCoords p V h π) (hS : SurfSys p V g a b) (N : ℕ) (t : levelGroupRing p h N)
    (ht : groupRingAug p t = 0) : t ∈ Ideal.span (Set.range (surfaceRelatorRow p π N a b)) := by
  set J := Ideal.span (Set.range (surfaceRelatorRow p π N a b)) with hJ
  have hall : ∀ q, groupRingOf p q - 1 ∈ J := by
    intro q
    refine s2_bar_mem p hc hS N (subOneMemIdealSubgroup p N J) (fun k => ?_) (fun k => ?_) q
    · show groupRingOf p (levelClass₂ p π N (a k : F)) - 1 ∈ J
      have e : surfaceRelatorRow p π N a b (Fin.natAdd g k) = groupRingOf p (levelClass₂ p π N (a k : F)) - 1 := by
        simp only [surfaceRelatorRow, Fin.append_right]
      rw [← e]
      exact Ideal.subset_span ⟨_, rfl⟩
    · show groupRingOf p (levelClass₂ p π N (b k : F)) - 1 ∈ J
      have e : surfaceRelatorRow p π N a b (Fin.castAdd g k) = 1 - groupRingOf p (levelClass₂ p π N (b k : F)) := by
        simp only [surfaceRelatorRow, Fin.append_left]
      have e2 : groupRingOf p (levelClass₂ p π N (b k : F)) - 1 = -surfaceRelatorRow p π N a b (Fin.castAdd g k) := by
        rw [e]; ring
      rw [e2]
      exact J.neg_mem (Ideal.subset_span ⟨_, rfl⟩)
  have key : ∀ x : levelGroupRing p h N, x - groupRingAug p x • (1 : levelGroupRing p h N) ∈ J := by
    intro x
    induction x using AddMonoidAlgebra.induction_on with
    | of m =>
      simp only [AddMonoidAlgebra.of_apply]
      rw [s2_aug_single, one_smul]
      exact hall _
    | add x y hx hy =>
      have e := J.add_mem hx hy
      convert e using 1
      rw [s2_aug_add, add_smul]
      abel
    | smul c x hx =>
      have e := Submodule.smul_of_tower_mem J c hx
      convert e using 1
      rw [s2_aug_smul, smul_sub, mul_smul]
  have e := key t
  rwa [ht, zero_smul, sub_zero] at e

theorem s2_gen (hc : isAbelianizationCoords p V h π) (hS : SurfSys p V g a b) (N : ℕ) :
    ∀ t : levelGroupRing p h N, groupRingAug p t = 0 →
      ∃ u : Fin (g + g) → levelGroupRing p h N, groupRingDot₂ p u (surfaceRelatorRow p π N a b) = t := by
  intro t ht
  exact (Ideal.mem_span_range_iff_exists_fun).1 (s2_span p hc hS N t ht)

end Group

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
