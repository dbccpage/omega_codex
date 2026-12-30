import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Alg
variable {h N : ℕ}

theorem s2_aug_add (x y : levelGroupRing p h N) : groupRingAug p (x + y) = groupRingAug p x + groupRingAug p y := by
  simp only [groupRingAug, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem s2_aug_smul (c : ℤ_[p]) (x : levelGroupRing p h N) : groupRingAug p (c • x) = c * groupRingAug p x := by
  simp only [groupRingAug, AddMonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index (fun _ => rfl), Finsupp.mul_sum]

theorem s2_aug_single (q : levelQuotientGroup₂ p h N) (c : ℤ_[p]) :
    groupRingAug p (AddMonoidAlgebra.single q c) = c := by
  simp only [groupRingAug, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index rfl

theorem s2_aug_zero : groupRingAug p (0 : levelGroupRing p h N) = 0 := by
  have e := s2_aug_smul p (0 : ℤ_[p]) (0 : levelGroupRing p h N)
  rwa [zero_smul, zero_mul] at e

theorem s2_aug_sub (x y : levelGroupRing p h N) : groupRingAug p (x - y) = groupRingAug p x - groupRingAug p y := by
  rw [sub_eq_add_neg, s2_aug_add, ← neg_one_smul ℤ_[p] y, s2_aug_smul]
  ring

theorem s2_aug_one : groupRingAug p (1 : levelGroupRing p h N) = 1 := by
  rw [AddMonoidAlgebra.one_def, s2_aug_single]

def groupRingAugAddMonoidHom : levelGroupRing p h N →+ ℤ_[p] where
  toFun := groupRingAug p
  map_zero' := s2_aug_zero p
  map_add' := s2_aug_add p

theorem s2_aug_sum {ι : Type} (s : Finset ι) (f : ι → levelGroupRing p h N) :
    groupRingAug p (∑ i ∈ s, f i) = ∑ i ∈ s, groupRingAug p (f i) :=
  map_sum (groupRingAugAddMonoidHom p) f s

def groupRingFirstMoment (M : levelQuotientGroup₂ p h N →+ ZMod (p ^ N)) (r : levelGroupRing p h N) : ZMod (p ^ N) :=
  r.coeff.sum fun q a => PadicInt.toZModPow N a * M q

variable (M : levelQuotientGroup₂ p h N →+ ZMod (p ^ N))

theorem s2_del_add (x y : levelGroupRing p h N) :
    groupRingFirstMoment p M (x + y) = groupRingFirstMoment p M x + groupRingFirstMoment p M y := by
  simp only [groupRingFirstMoment, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])

theorem s2_del_smul (c : ℤ_[p]) (x : levelGroupRing p h N) :
    groupRingFirstMoment p M (c • x) = PadicInt.toZModPow N c * groupRingFirstMoment p M x := by
  simp only [groupRingFirstMoment, AddMonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [smul_eq_mul, map_mul, mul_assoc]

theorem s2_del_single (q : levelQuotientGroup₂ p h N) (c : ℤ_[p]) :
    groupRingFirstMoment p M (AddMonoidAlgebra.single q c) = PadicInt.toZModPow N c * M q := by
  simp only [groupRingFirstMoment, AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

theorem s2_del_sub (x y : levelGroupRing p h N) :
    groupRingFirstMoment p M (x - y) = groupRingFirstMoment p M x - groupRingFirstMoment p M y := by
  rw [sub_eq_add_neg, s2_del_add, ← neg_one_smul ℤ_[p] y, s2_del_smul, map_neg, map_one]
  ring

theorem s2_del_one : groupRingFirstMoment p M (1 : levelGroupRing p h N) = 0 := by
  rw [AddMonoidAlgebra.one_def, s2_del_single, map_zero, mul_zero]

theorem s2_del_of (q : levelQuotientGroup₂ p h N) : groupRingFirstMoment p M (groupRingOf p q) = M q := by
  rw [groupRingOf, s2_del_single, map_one, one_mul]

def groupRingFirstMomentHom : levelGroupRing p h N →+ ZMod (p ^ N) where
  toFun := groupRingFirstMoment p M
  map_zero' := by
    have e := s2_del_smul p M (0 : ℤ_[p]) 0
    rwa [zero_smul, map_zero, zero_mul] at e
  map_add' := s2_del_add p M

theorem s2_del_sum {ι : Type} (s : Finset ι) (f : ι → levelGroupRing p h N) :
    groupRingFirstMoment p M (∑ i ∈ s, f i) = ∑ i ∈ s, groupRingFirstMoment p M (f i) :=
  map_sum (groupRingFirstMomentHom p M) f s

theorem s2_del_single_mul (q q' : levelQuotientGroup₂ p h N) (c c' : ℤ_[p]) :
    groupRingFirstMoment p M (AddMonoidAlgebra.single q c * AddMonoidAlgebra.single q' c') =
      groupRingFirstMoment p M (AddMonoidAlgebra.single q c) *
          PadicInt.toZModPow N (groupRingAug p (AddMonoidAlgebra.single q' c')) +
        PadicInt.toZModPow N (groupRingAug p (AddMonoidAlgebra.single q c)) *
          groupRingFirstMoment p M (AddMonoidAlgebra.single q' c') := by
  rw [AddMonoidAlgebra.single_mul_single, s2_del_single, s2_del_single, s2_del_single,
    s2_aug_single, s2_aug_single, map_add, map_mul]
  ring

theorem s2_del_mul (x y : levelGroupRing p h N) :
    groupRingFirstMoment p M (x * y) = groupRingFirstMoment p M x * PadicInt.toZModPow N (groupRingAug p y) +
      PadicInt.toZModPow N (groupRingAug p x) * groupRingFirstMoment p M y := by
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    induction y using AddMonoidAlgebra.induction_on with
    | of m' =>
      simp only [AddMonoidAlgebra.of_apply]
      exact s2_del_single_mul p M _ _ _ _
    | add y z hy hz =>
      rw [mul_add, s2_del_add, hy, hz, s2_del_add, s2_aug_add, map_add]
      ring
    | smul c y hy =>
      rw [mul_smul_comm, s2_del_smul, hy, s2_del_smul, s2_aug_smul, map_mul]
      ring
  | add x z hx hz =>
    rw [add_mul, s2_del_add, hx, hz, s2_del_add, s2_aug_add, map_add]
    ring
  | smul c x hx =>
    rw [smul_mul_assoc, s2_del_smul, hx, s2_del_smul, s2_aug_smul, map_mul]
    ring

def groupRingMapDomainRingHom (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) : levelGroupRing p h N →+* levelGroupRing p h N :=
  AddMonoidAlgebra.mapDomainRingHom ℤ_[p] A.toAddMonoidHom

theorem s2_sigR_apply (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (r : levelGroupRing p h N) :
    groupRingMapDomainRingHom p A r = groupRingTwist₂ p A r := rfl

theorem s2_sig_smul (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (c : ℤ_[p]) (r : levelGroupRing p h N) :
    groupRingTwist₂ p A (c • r) = c • groupRingTwist₂ p A r := by
  simp only [groupRingTwist₂, AddMonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul]
  rfl

theorem s2_sig_single (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (q : levelQuotientGroup₂ p h N) (c : ℤ_[p]) :
    groupRingTwist₂ p A (AddMonoidAlgebra.single q c) = AddMonoidAlgebra.single (A q) c := by
  simp only [groupRingTwist₂, AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
  rfl

theorem s2_del_sig (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (r : levelGroupRing p h N) :
    groupRingFirstMoment p M (groupRingTwist₂ p A r) = groupRingFirstMoment p (M.comp A.toAddMonoidHom) r := by
  induction r using AddMonoidAlgebra.induction_on with
  | of m =>
    simp only [AddMonoidAlgebra.of_apply]
    rw [s2_sig_single, s2_del_single, s2_del_single]
    rfl
  | add x y hx hy =>
    rw [← s2_sigR_apply, map_add, s2_sigR_apply, s2_sigR_apply, s2_del_add,
      s2_del_add, hx, hy]
  | smul c x hx =>
    rw [s2_sig_smul, s2_del_smul, s2_del_smul, hx]

theorem s2_aug_sig (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (r : levelGroupRing p h N) :
    groupRingAug p (groupRingTwist₂ p A r) = groupRingAug p r := by
  induction r using AddMonoidAlgebra.induction_on with
  | of m =>
    simp only [AddMonoidAlgebra.of_apply]
    rw [s2_sig_single, s2_aug_single, s2_aug_single]
  | add x y hx hy =>
    rw [← s2_sigR_apply, map_add, s2_sigR_apply, s2_sigR_apply, s2_aug_add,
      s2_aug_add, hx, hy]
  | smul c x hx =>
    rw [s2_sig_smul, s2_aug_smul, s2_aug_smul, hx]

def groupRingNormElement : levelGroupRing p h N := ∑ q : levelQuotientGroup₂ p h N, groupRingOf p q

theorem of_mul_NQ (m : levelQuotientGroup₂ p h N) : groupRingOf p m * groupRingNormElement p = groupRingNormElement p := by
  unfold groupRingNormElement
  rw [Finset.mul_sum]
  simp only [groupRingOf, AddMonoidAlgebra.single_mul_single, one_mul]
  exact Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun q => rfl)

theorem mul_NQ_eq_aug_smul (r : levelGroupRing p h N) : r * groupRingNormElement p = groupRingAug p r • groupRingNormElement p := by
  induction r using AddMonoidAlgebra.induction_on with
  | of m =>
    simp only [AddMonoidAlgebra.of_apply]
    rw [s2_aug_single, one_smul]
    exact of_mul_NQ p _
  | add x y hx hy =>
    rw [add_mul, hx, hy, s2_aug_add, add_smul]
  | smul c x hx =>
    rw [smul_mul_assoc, hx, s2_aug_smul, mul_smul]

theorem aug_NQ_eq_card : groupRingAug p (groupRingNormElement p : levelGroupRing p h N) = (Fintype.card (levelQuotientGroup₂ p h N) : ℤ_[p]) := by
  unfold groupRingNormElement
  rw [s2_aug_sum]
  simp only [groupRingOf, s2_aug_single, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Alg

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem levelCrossedHom_smul_NQ (V : Subgroup F) {h : ℕ} (π : Fin h → F → ℤ_[p]) (N : ℕ) {l : F → ℤ_[p]}
    (hl : IsHom p V l) : isContinuousCrossedHom p V π N (fun x => l x • (groupRingNormElement p : levelGroupRing p h N)) := by
  refine ⟨fun q => ?_, fun x hx y hy => ?_⟩
  · have e : (fun x => (l x • (groupRingNormElement p : levelGroupRing p h N)).coeff q) =
        fun x => l x * (groupRingNormElement p : levelGroupRing p h N).coeff q := by
      funext x
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [e]
    exact hl.1.mul continuousOn_const
  · simp only
    rw [hl.2 x hx y hy, add_smul, mul_smul_comm, of_mul_NQ]

variable {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]} {g : ℕ} {a b : Fin g → V}

theorem s2_augU (T : F → F) (N : ℕ) (U : Fin (g + g) → Fin (g + g) → levelGroupRing p h N)
    (hU : ∀ c, isContinuousCrossedHom p V π N c → ∀ i,
      c (T (surfaceGenerators a b i)) = groupRingDot₂ p (U i) (crossedHomCoords p (surfaceGenerators a b) c))
    {l : F → ℤ_[p]} (hl : IsHom p V l) (i : Fin (g + g)) :
    l (T (surfaceGenerators a b i)) = ∑ j, groupRingAug p (U i j) * l (surfaceGenerators a b j) := by
  have h1 := hU _ (levelCrossedHom_smul_NQ p V π N hl) i
  simp only [groupRingDot₂, crossedHomCoords] at h1
  have h2 : ∑ j, U i j * (l (surfaceGenerators a b j) • (groupRingNormElement p : levelGroupRing p h N)) =
      (∑ j, groupRingAug p (U i j) * l (surfaceGenerators a b j)) • (groupRingNormElement p : levelGroupRing p h N) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, mul_NQ_eq_aug_smul, smul_smul, mul_comm (l (surfaceGenerators a b j))]
  rw [h2] at h1
  have h3 := congrArg (groupRingAug p) h1
  rw [s2_aug_smul, s2_aug_smul, aug_NQ_eq_card] at h3
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h3

theorem s2_del_rho (N : ℕ) (M : levelQuotientGroup₂ p h N →+ ZMod (p ^ N)) (f : F → ZMod (p ^ N)) :
    ∑ i, groupRingFirstMoment p M (surfaceRelatorRow p π N a b i) * f (surfaceGenerators a b i) =
      ∑ k, (M (levelClass₂ p π N (a k : F)) * f (b k) - M (levelClass₂ p π N (b k : F)) * f (a k)) := by
  rw [Fin.sum_univ_add]
  simp only [surfaceRelatorRow, surfaceGenerators, Fin.append_left, Fin.append_right]
  simp only [s2_del_sub, s2_del_one, s2_del_of, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem s2_aug_rho (N : ℕ) (i : Fin (g + g)) : groupRingAug p (surfaceRelatorRow p π N a b i) = 0 := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [surfaceRelatorRow, Fin.append_left]
    rw [s2_aug_sub, s2_aug_one, groupRingOf, s2_aug_single, sub_self]
  · simp only [surfaceRelatorRow, Fin.append_right]
    rw [s2_aug_sub, s2_aug_one, groupRingOf, s2_aug_single, sub_self]

theorem toZModPow_om_comp_eq_aug_mul (hc : isAbelianizationCoords p V h π) (T : F → F) (hTV : ∀ x ∈ V, T x ∈ V) (N : ℕ)
    (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (hA : ∀ x ∈ V, levelClass₂ p π N (T x) = A (levelClass₂ p π N x))
    (U : Fin (g + g) → Fin (g + g) → levelGroupRing p h N)
    (hU : ∀ c, isContinuousCrossedHom p V π N c → ∀ i,
      c (T (surfaceGenerators a b i)) = groupRingDot₂ p (U i) (crossedHomCoords p (surfaceGenerators a b) c))
    (y : levelGroupRing p h N)
    (hy : ∀ j, ∑ i, groupRingTwist₂ p A (surfaceRelatorRow p π N a b i) * U i j = y * surfaceRelatorRow p π N a b j)
    {l l' : F → ℤ_[p]} (hl : IsHom p V l) (hl' : IsHom p V l') :
    PadicInt.toZModPow N (om p a b (fun x => l (T x)) (fun x => l' (T x))) =
      PadicInt.toZModPow N (groupRingAug p y) * PadicInt.toZModPow N (om p a b l l') := by
  obtain ⟨cl, hcl⟩ := hc.2.2 l hl
  let M : levelQuotientGroup₂ p h N →+ ZMod (p ^ N) :=
    { toFun := fun q => ∑ k, PadicInt.toZModPow N (cl k) * q k
      map_zero' := by simp
      map_add' := fun q q' => by simp [mul_add, Finset.sum_add_distrib] }
  have hM : ∀ x ∈ V, M (levelClass₂ p π N x) = PadicInt.toZModPow N (l x) := by
    intro x hx
    rw [hcl x hx, map_sum]
    simp only [M, levelClass₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul]
  have hMA : ∀ x ∈ V, (M.comp A.toAddMonoidHom) (levelClass₂ p π N x) =
      PadicInt.toZModPow N (l (T x)) := by
    intro x hx
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, ← hA x hx, hM _ (hTV x hx)]
  have hj : ∀ j, ∑ i, groupRingFirstMoment p (M.comp A.toAddMonoidHom) (surfaceRelatorRow p π N a b i) *
      PadicInt.toZModPow N (groupRingAug p (U i j)) =
      PadicInt.toZModPow N (groupRingAug p y) * groupRingFirstMoment p M (surfaceRelatorRow p π N a b j) := by
    intro j
    have e := congrArg (groupRingFirstMoment p M) (hy j)
    rw [s2_del_sum, s2_del_mul, s2_aug_rho, map_zero, mul_zero, zero_add] at e
    rw [← e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [s2_del_mul, s2_aug_sig, s2_aug_rho, map_zero, zero_mul, add_zero, s2_del_sig]
  have key : ∑ j, (∑ i, groupRingFirstMoment p (M.comp A.toAddMonoidHom) (surfaceRelatorRow p π N a b i) *
      PadicInt.toZModPow N (groupRingAug p (U i j))) * PadicInt.toZModPow N (l' (surfaceGenerators a b j)) =
      ∑ j, (PadicInt.toZModPow N (groupRingAug p y) * groupRingFirstMoment p M (surfaceRelatorRow p π N a b j)) *
        PadicInt.toZModPow N (l' (surfaceGenerators a b j)) :=
    Finset.sum_congr rfl fun j _ => by rw [hj j]
  have hL : ∑ j, (∑ i, groupRingFirstMoment p (M.comp A.toAddMonoidHom) (surfaceRelatorRow p π N a b i) *
      PadicInt.toZModPow N (groupRingAug p (U i j))) * PadicInt.toZModPow N (l' (surfaceGenerators a b j)) =
      ∑ i, groupRingFirstMoment p (M.comp A.toAddMonoidHom) (surfaceRelatorRow p π N a b i) *
        PadicInt.toZModPow N (l' (T (surfaceGenerators a b i))) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [s2_augU p T N U hU hl' i, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  rw [hL, s2_del_rho p N _ (fun x => PadicInt.toZModPow N (l' (T x)))] at key
  simp_rw [mul_assoc] at key
  rw [← Finset.mul_sum, s2_del_rho p N M (fun x => PadicInt.toZModPow N (l' x))] at key
  simp only [hMA _ (a _).2, hMA _ (b _).2, hM _ (a _).2, hM _ (b _).2] at key
  simp only [om, map_sum, map_sub, map_mul]
  exact key

theorem groupRingAug_liftConstant_congr (hc : isAbelianizationCoords p V h π)
    (hS : SurfSys p V g a b) (T : F → F) (hTV : ∀ x ∈ V, T x ∈ V) (N : ℕ)
    (A : levelQuotientGroup₂ p h N ≃+ levelQuotientGroup₂ p h N) (hA : ∀ x ∈ V, levelClass₂ p π N (T x) = A (levelClass₂ p π N x))
    (U : Fin (g + g) → Fin (g + g) → levelGroupRing p h N)
    (hU : ∀ c, isContinuousCrossedHom p V π N c → ∀ i,
      c (T (surfaceGenerators a b i)) = groupRingDot₂ p (U i) (crossedHomCoords p (surfaceGenerators a b) c))
    (y : levelGroupRing p h N)
    (hy : ∀ j, ∑ i, groupRingTwist₂ p A (surfaceRelatorRow p π N a b i) * U i j = y * surfaceRelatorRow p π N a b j)
    (e : ℤ_[p])
    (hω : ∀ l l', IsHom p V l → IsHom p V l' →
      om p a b (fun x => l (T x)) (fun x => l' (T x)) = e * om p a b l l') :
    PadicInt.toZModPow N (groupRingAug p y) = PadicInt.toZModPow N e := by
  classical
  have hG := gen_of_surf p hS
  have g0 : 0 < g := by have := hS.1; omega
  let k0 : Fin g := ⟨0, g0⟩
  obtain ⟨l, hl, hle⟩ := exists_isHom_of_isAbelianPPowerBasis p hG
    (Sum.elim (fun k => if k = k0 then (1 : ℤ_[p]) else 0) (fun _ => 0))
  obtain ⟨l', hl', hle'⟩ := exists_isHom_of_isAbelianPPowerBasis p hG
    (Sum.elim (fun _ => (0 : ℤ_[p])) (fun k => if k = k0 then (1 : ℤ_[p]) else 0))
  have la : ∀ k, l (a k) = if k = k0 then 1 else 0 := fun k => by simpa using hle (.inl k)
  have lb : ∀ k, l (b k) = 0 := fun k => by simpa using hle (.inr k)
  have la' : ∀ k, l' (a k) = 0 := fun k => by simpa using hle' (.inl k)
  have lb' : ∀ k, l' (b k) = if k = k0 then 1 else 0 := fun k => by simpa using hle' (.inr k)
  have h1 : om p a b l l' = 1 := by
    simp only [om, la, lb, la', lb', mul_zero, sub_zero, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have key := toZModPow_om_comp_eq_aug_mul p hc T hTV N A hA U hU y hy hl hl'
  rw [hω l l' hl hl', h1, mul_one, map_one, mul_one] at key
  exact key.symm

end Group

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
