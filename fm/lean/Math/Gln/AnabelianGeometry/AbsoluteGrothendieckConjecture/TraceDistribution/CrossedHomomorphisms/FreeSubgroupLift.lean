import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LinearPowerOfLift
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.IdentityCoefficient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem f_core_open {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    IsOpen (V.normalCore : Set F) ∧ V.normalCore.Normal ∧ V.normalCore ≤ V := by
  haveI : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (V.normalCore_isClosed (Subgroup.isClosed_of_isOpen V hV)), V.normalCore_normal,
    V.normalCore_le⟩

theorem f_coeff_mul {h n : ℕ} (r w : levelGroupRing p h n) (t : levelQuotientGroup₂ p h n) :
    (r * w).coeff t = ∑ q, r.coeff q * w.coeff (-q + t) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  induction r using AddMonoidAlgebra.induction_on with
  | of m =>
      rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
      have := sh_coeff_of_mul p m w t
      simp only [groupRingOf] at this
      rw [this]
      simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  | add x y hx hy =>
      rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, ← Finset.sum_add_distrib]
      simp [add_mul]
  | smul c x hx =>
      rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx, smul_eq_mul,
        Finset.mul_sum]
      simp [AddMonoidAlgebra.coeff_smul, mul_assoc]

theorem f_aug_eq {h n : ℕ} (r : levelGroupRing p h n) : groupRingAug p r = ∑ t, r.coeff t := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem f_aug_of_mul {h n : ℕ} (q : levelQuotientGroup₂ p h n) (r : levelGroupRing p h n) :
    groupRingAug p (groupRingOf p q * r) = groupRingAug p r := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [f_aug_eq, f_aug_eq]
  simp only [sh_coeff_of_mul]
  exact Fintype.sum_equiv (Equiv.addLeft (-q)) _ _ (fun t => rfl)

theorem f_sig_coeff {h n : ℕ} (B : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (r : levelGroupRing p h n)
    (t : levelQuotientGroup₂ p h n) : (groupRingTwist₂ p B r).coeff t = r.coeff (B.symm t) := by
  simp only [groupRingTwist₂, AddMonoidAlgebra.coeff_ofCoeff]
  have : t = B (B.symm t) := (B.apply_symm_apply t).symm
  conv_lhs => rw [this]
  exact Finsupp.mapDomain_apply_of_injective B.injective _ _

section Free
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ}
  {π : Fin h → F → ℤ_[p]}

theorem levelCrossedHom_mul_add {n : ℕ} (r : levelGroupRing p h n) {c c' : F → levelGroupRing p h n}
    (hc : isContinuousCrossedHom p V π n c) (hc' : isContinuousCrossedHom p V π n c') :
    isContinuousCrossedHom p V π n (fun y => r * c y + c' y) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun t => ?_, fun x hx y hy => ?_⟩
  · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, f_coeff_mul]
    exact (continuousOn_finsetSum _ fun q _ => continuousOn_const.mul (hc.1 _)).add (hc'.1 t)
  · show r * c (x * y) + c' (x * y) =
      (r * c x + c' x) + groupRingOf p (levelClass₂ p π n x) * (r * c y + c' y)
    rw [hc.2 x hx y hy, hc'.2 x hx y hy]; ring

theorem levelCrossedHom_sum_mul {n : ℕ} {ι : Type} (s : Finset ι) (z : ι → levelGroupRing p h n)
    (cs : ι → F → levelGroupRing p h n) (hcs : ∀ j, isContinuousCrossedHom p V π n (cs j)) :
    isContinuousCrossedHom p V π n (fun y => ∑ j ∈ s, z j * cs j y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨fun t => ?_, fun x _ y _ => ?_⟩
      · simp only [Finset.sum_empty]; exact continuousOn_const
      · simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact levelCrossedHom_mul_add p (z i) (hcs i) ih

variable (T : MulAut F)

theorem f_keepsNN (hTc : Continuous T) (hTV : Keeps T V) (n : ℕ) (y : F) (hy : y ∈ NN p n V) : T y ∈ NN p n V :=
  ⟨(hTV y).2 hy.1, fun lam hl => hy.2 _ (isHom_funLeft p T hTc V hTV lam hl)⟩

theorem f_bar_eq (hTc : Continuous T) (hTV : Keeps T V) (hc : isAbelianizationCoords p V h π) (n : ℕ) (y y' : F) (hy : y ∈ V) (hy' : y' ∈ V)
    (he : levelClass₂ p π n y = levelClass₂ p π n y') : levelClass₂ p π n (T y) = levelClass₂ p π n (T y') := by
  have hm : y⁻¹ * y' ∈ NN p n V := (lev_mem_NN p hc n _).2
    ⟨V.mul_mem (V.inv_mem hy) hy', by
      rw [lev_bar_mul p hc.1 n _ (V.inv_mem hy) _ hy', lev_bar_inv p hc.1 n _ hy, he,
        neg_add_cancel]⟩
  have hT := f_keepsNN p T hTc hTV n _ hm
  rw [map_mul, map_inv] at hT
  have h2 := ((lev_mem_NN p hc n _).1 hT).2
  have hTy := (hTV y).2 hy
  have hTy' := (hTV y').2 hy'
  rw [lev_bar_mul p hc.1 n _ (V.inv_mem hTy) _ hTy', lev_bar_inv p hc.1 n _ hTy] at h2
  exact neg_add_eq_zero.1 h2

def inducedQuotientMap (hc : isAbelianizationCoords p V h π) (n : ℕ) (q : levelQuotientGroup₂ p h n) : levelQuotientGroup₂ p h n :=
  levelClass₂ p π n (T (Classical.choose (lev_bar_surj p hc n q)))

theorem inducedQuotientMap_spec (hTc : Continuous T) (hTV : Keeps T V) (hc : isAbelianizationCoords p V h π) (n : ℕ) (y : F) (hy : y ∈ V) :
    inducedQuotientMap p T hc n (levelClass₂ p π n y) = levelClass₂ p π n (T y) := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (lev_bar_surj p hc n (levelClass₂ p π n y))
  exact f_bar_eq p T hTc hTV hc n _ _ h1 hy h2

theorem inducedQuotientMap_add (hTc : Continuous T) (hTV : Keeps T V) (hc : isAbelianizationCoords p V h π) (n : ℕ) (a b : levelQuotientGroup₂ p h n) :
    inducedQuotientMap p T hc n (a + b) = inducedQuotientMap p T hc n a + inducedQuotientMap p T hc n b := by
  obtain ⟨ya, hya, rfl⟩ := lev_bar_surj p hc n a
  obtain ⟨yb, hyb, rfl⟩ := lev_bar_surj p hc n b
  rw [← lev_bar_mul p hc.1 n _ hya _ hyb, inducedQuotientMap_spec p T hTc hTV hc n _ (V.mul_mem hya hyb),
    inducedQuotientMap_spec p T hTc hTV hc n _ hya, inducedQuotientMap_spec p T hTc hTV hc n _ hyb, map_mul,
    lev_bar_mul p hc.1 n _ ((hTV ya).2 hya) _ ((hTV yb).2 hyb)]

theorem inducedQuotientMap_surj (hTc : Continuous T) (hTV : Keeps T V) (hc : isAbelianizationCoords p V h π) (n : ℕ) :
    Function.Surjective (inducedQuotientMap p T hc n) := by
  intro q
  obtain ⟨z, hz, rfl⟩ := lev_bar_surj p hc n q
  have hy : T.symm z ∈ V := (hTV (T.symm z)).1 (by rw [MulEquiv.apply_symm_apply]; exact hz)
  refine ⟨levelClass₂ p π n (T.symm z), ?_⟩
  rw [inducedQuotientMap_spec p T hTc hTV hc n _ hy, MulEquiv.apply_symm_apply]

def levelInducedAut (hTc : Continuous T) (hTV : Keeps T V) (hc : isAbelianizationCoords p V h π) (n : ℕ) : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n :=
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  AddEquiv.ofBijective (AddMonoidHom.mk' (inducedQuotientMap p T hc n) (inducedQuotientMap_add p T hTc hTV hc n))
    ⟨Finite.injective_iff_surjective.2 (inducedQuotientMap_surj p T hTc hTV hc n),
      inducedQuotientMap_surj p T hTc hTV hc n⟩

theorem f_A_spec (hTc : Continuous T) (hTV : Keeps T V) (hc : isAbelianizationCoords p V h π) (n : ℕ) (y : F) (hy : y ∈ V) :
    levelInducedAut p T hTc hTV hc n (levelClass₂ p π n y) = levelClass₂ p π n (T y) :=
  inducedQuotientMap_spec p T hTc hTV hc n y hy

theorem f_A_cong (hTc : Continuous T) (hTV : Keeps T V) (hc : isAbelianizationCoords p V h π) (hT1 : ∀ y ∈ V, y⁻¹ * T y ∈ NN p 1 V) (n : ℕ) :
    ∀ q, ∃ q', levelInducedAut p T hTc hTV hc n q - q = p • q' := by
  intro q
  obtain ⟨y, hy, rfl⟩ := lev_bar_surj p hc n q
  have hx := hT1 y hy
  have ht : ∀ i, ∃ t : ℤ_[p], t * (p : ℤ_[p]) ^ 1 = π i (y⁻¹ * T y) := by
    intro i
    have := hx.2 (π i) (hc.1 i)
    rw [PadicInt.norm_le_pow_iff_mem_span_pow] at this
    exact Ideal.mem_span_singleton'.1 this
  choose t ht using ht
  refine ⟨fun i => PadicInt.toZModPow n (t i), ?_⟩
  rw [f_A_spec p T hTc hTV hc n y hy]
  have e : levelClass₂ p π n (T y) - levelClass₂ p π n y = levelClass₂ p π n (y⁻¹ * T y) := by
    rw [lev_bar_mul p hc.1 n _ (V.inv_mem hy) _ ((hTV y).2 hy), lev_bar_inv p hc.1 n _ hy]
    abel
  rw [e]
  funext i
  simp only [levelClass₂, Pi.smul_apply, ← ht i, pow_one, map_mul, map_natCast, nsmul_eq_mul]
  ring

theorem sig_add' {n : ℕ} (B : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (x y : levelGroupRing p h n) :
    groupRingTwist₂ p B (x + y) = groupRingTwist₂ p B x + groupRingTwist₂ p B y := map_add (groupRingTwistRingHom p B) x y

theorem sig_mul' {n : ℕ} (B : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (x y : levelGroupRing p h n) :
    groupRingTwist₂ p B (x * y) = groupRingTwist₂ p B x * groupRingTwist₂ p B y := map_mul (groupRingTwistRingHom p B) x y

def crossedHomTwist {n : ℕ} (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) (c : F → levelGroupRing p h n) : F → levelGroupRing p h n :=
  fun y => groupRingTwist₂ p A.symm (c (T y))

theorem levelCrossedHom_G (hTc : Continuous T) (hTV : Keeps T V) (hc : isAbelianizationCoords p V h π) {n : ℕ}
    {c : F → levelGroupRing p h n} (hcr : isContinuousCrossedHom p V π n c) :
    isContinuousCrossedHom p V π n (crossedHomTwist p T (levelInducedAut p T hTc hTV hc n) c) := by
  refine ⟨fun t => ?_, fun x hx y hy => ?_⟩
  · simp only [crossedHomTwist, f_sig_coeff, AddEquiv.symm_symm]
    exact (hcr.1 _).comp hTc.continuousOn (fun y hy => (hTV y).2 hy)
  · simp only [crossedHomTwist]
    rw [map_mul, hcr.2 _ ((hTV x).2 hx) _ ((hTV y).2 hy), sig_add', sig_mul', groupRingTwist_apply_groupRingOf,
      ← f_A_spec p T hTc hTV hc n x hx, AddEquiv.symm_apply_apply]

theorem crossedHomCoords_G_eq_lift (hTc : Continuous T) (hTV : Keeps T V) (hc : isAbelianizationCoords p V h π) {n r : ℕ}
    (a : Fin r → V) (cs : Fin r → F → levelGroupRing p h n) (hcs : ∀ j, isContinuousCrossedHom p V π n (cs j))
    (hcs1 : ∀ j, crossedHomCoords p (fun i => (a i : F)) (cs j) = Pi.single j 1)
    (huniq : ∀ c c', isContinuousCrossedHom p V π n c → isContinuousCrossedHom p V π n c' →
      crossedHomCoords p (fun i => (a i : F)) c = crossedHomCoords p (fun i => (a i : F)) c' → ∀ y ∈ V, c y = c' y)
    {c : F → levelGroupRing p h n} (hcr : isContinuousCrossedHom p V π n c) :
    crossedHomCoords p (fun i => (a i : F)) (crossedHomTwist p T (levelInducedAut p T hTc hTV hc n) c) =
      semilinearLift p (levelInducedAut p T hTc hTV hc n) (fun i j => cs j (T (a i)))
        (crossedHomCoords p (fun i => (a i : F)) c) := by
  funext i
  simp only [crossedHomCoords, crossedHomTwist, semilinearLift]
  congr 1
  have hsum := levelCrossedHom_sum_mul p Finset.univ (fun j => c (a j)) cs hcs
  have hcrd : crossedHomCoords p (fun i => (a i : F)) c =
      crossedHomCoords p (fun i => (a i : F)) (fun y => ∑ j ∈ Finset.univ, c (a j) * cs j y) := by
    funext i'
    have e : ∀ j, cs j (a i') = (Pi.single j 1 : Fin r → levelGroupRing p h n) i' := fun j => by
      have := congrFun (hcs1 j) i'
      exact this
    simp only [crossedHomCoords, e, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [huniq c _ hcr hsum hcrd (T (a i)) ((hTV _).2 (a i).2)]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem f_G_iter (hTc : Continuous T) (hTV : Keeps T V) (hc : isAbelianizationCoords p V h π) {n r : ℕ}
    (a : Fin r → V) (cs : Fin r → F → levelGroupRing p h n) (hcs : ∀ j, isContinuousCrossedHom p V π n (cs j))
    (hcs1 : ∀ j, crossedHomCoords p (fun i => (a i : F)) (cs j) = Pi.single j 1)
    (huniq : ∀ c c', isContinuousCrossedHom p V π n c → isContinuousCrossedHom p V π n c' →
      crossedHomCoords p (fun i => (a i : F)) c = crossedHomCoords p (fun i => (a i : F)) c' → ∀ y ∈ V, c y = c' y) :
    ∀ (N : ℕ) (c : F → levelGroupRing p h n), isContinuousCrossedHom p V π n c →
      isContinuousCrossedHom p V π n ((crossedHomTwist p T (levelInducedAut p T hTc hTV hc n))^[N] c) ∧
      crossedHomCoords p (fun i => (a i : F)) ((crossedHomTwist p T (levelInducedAut p T hTc hTV hc n))^[N] c) =
        (semilinearLift p (levelInducedAut p T hTc hTV hc n) (fun i j => cs j (T (a i))))^[N]
          (crossedHomCoords p (fun i => (a i : F)) c)
  | 0, c, hcr => ⟨hcr, rfl⟩
  | N + 1, c, hcr => by
      obtain ⟨h1, h2⟩ := f_G_iter hTc hTV hc a cs hcs hcs1 huniq N c hcr
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h2]
      exact ⟨levelCrossedHom_G p T hTc hTV hc h1, crossedHomCoords_G_eq_lift p T hTc hTV hc a cs hcs hcs1 huniq h1⟩

theorem f_G_iter_apply {n : ℕ} (A : levelQuotientGroup₂ p h n ≃+ levelQuotientGroup₂ p h n) :
    ∀ (N : ℕ) (c : F → levelGroupRing p h n) (y : F),
      ((crossedHomTwist p T A)^[N] c) y = (groupRingTwist₂ p A.symm)^[N] (c ((T ^ N : MulAut F) y))
  | 0, c, y => by simp
  | N + 1, c, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [crossedHomTwist]
      rw [f_G_iter_apply A N c (T y), pow_succ, MulAut.mul_apply]

theorem f_bar_iter (hTc : Continuous T) (hTV : Keeps T V) (hc : isAbelianizationCoords p V h π) (n : ℕ) :
    ∀ (N : ℕ) (y : F), y ∈ V →
      levelClass₂ p π n ((T ^ N : MulAut F) y) = (⇑(levelInducedAut p T hTc hTV hc n))^[N] (levelClass₂ p π n y)
  | 0, y, _ => by simp
  | N + 1, y, hy => by
      rw [pow_succ, MulAut.mul_apply, f_bar_iter hTc hTV hc n N (T y) ((hTV y).2 hy),
        ← f_A_spec p T hTc hTV hc n y hy, Function.iterate_succ_apply]

theorem f_aug_sub {n : ℕ} (x y : levelGroupRing p h n) : groupRingAug p (x - y) = groupRingAug p x - groupRingAug p y := by
  have := groupRingAug_add p (x - y) y
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem f_aug_one {n : ℕ} : groupRingAug p (1 : levelGroupRing p h n) = 1 := groupRingAug_single p 0 1

theorem f_aug_hom {n : ℕ} {c : F → levelGroupRing p h n} (hcr : isContinuousCrossedHom p V π n c) :
    IsHom p V (fun y => groupRingAug p (c y)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨?_, fun x hx y hy => ?_⟩
  · simp only [f_aug_eq]
    exact continuousOn_finsetSum _ fun t _ => hcr.1 t
  · show groupRingAug p (c (x * y)) = groupRingAug p (c x) + groupRingAug p (c y)
    rw [hcr.2 x hx y hy, groupRingAug_add, f_aug_of_mul]

theorem f_U_cong (hTV : Keeps T V) (hT1 : ∀ y ∈ V, y⁻¹ * T y ∈ NN p 1 V) {n r : ℕ}
    (a : Fin r → V) (cs : Fin r → F → levelGroupRing p h n) (hcs : ∀ j, isContinuousCrossedHom p V π n (cs j))
    (hcs1 : ∀ j, crossedHomCoords p (fun i => (a i : F)) (cs j) = Pi.single j 1) (i j : Fin r) :
    ∃ s t : levelGroupRing p h n, cs j (T (a i)) - (if i = j then 1 else 0) = (p : ℤ_[p]) • s + t ∧
      groupRingAug p t = 0 := by
  have hl := f_aug_hom p (hcs j)
  have hai : cs j (a i) = (if i = j then 1 else 0) := by
    have := congrFun (hcs1 j) i
    simp only [crossedHomCoords, Pi.single_apply] at this
    exact this
  have hx := hT1 (a i) (a i).2
  have hn := hx.2 _ hl
  rw [PadicInt.norm_le_pow_iff_mem_span_pow] at hn
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hn
  have hTa : groupRingAug p (cs j (T (a i))) = groupRingAug p (cs j (a i)) + u * (p : ℤ_[p]) := by
    have h1 := hl.2 _ (a i).2 _ (hx.1)
    simp only at h1
    rw [mul_inv_cancel_left] at h1
    rw [h1, pow_one] at *
    rw [hu]
  refine ⟨u • 1, cs j (T (a i)) - (if i = j then 1 else 0) - (p : ℤ_[p]) • (u • 1), by abel, ?_⟩
  rw [f_aug_sub, f_aug_sub, hTa, hai, groupRingAug_smul, groupRingAug_smul, f_aug_one]
  ring

end Free

theorem modulePresentationFreeCase_of_freeCoordsBijective (hUN : liftPrimePowLinearCongrOne p) (hR1 : freeCoordsBijective p) : modulePresentationFreeCase p := by
  intro F _ _ _ _ _ _ φ E m hCA V hV hPicZeroTorsionFree
  obtain ⟨⟨hφc, -, -, hPro, hSS⟩, hAb⟩ := hCA
  obtain ⟨⟨h, π, hπ1, hπ2, hπ3⟩, -⟩ := hAb V hV
  have hc : isAbelianizationCoords p V h π := ⟨hπ1, hπ2, hπ3⟩
  obtain ⟨r, a, ha⟩ := hPicZeroTorsionFree
  have hNSo : IsOpen (LevelKernelClosure p 1 V : Set F) := by
    rw [coe_NS_eq_NN p hc]; exact lev_isOpen p hV hc 1
  obtain ⟨hCo, hCn, hCle⟩ := f_core_open (LevelKernelClosure p 1 V) hNSo
  obtain ⟨j0, hj0⟩ := hPro _ hCo hCn
  obtain ⟨j1, W, hK⟩ := hSS V hV
  set T : MulAut F := φ ^ p ^ (j0 + j1) with hTdef
  have hTV : Keeps T V := by
    have := keeps_mulAut_pow₂ (φ ^ p ^ j1) V hK.1 (p ^ j0)
    rwa [← pow_mul, ← pow_add, add_comm] at this
  have hTtriv : Triv T (LevelKernelClosure p 1 V).normalCore := by
    have := triv_mulAut_pow (φ ^ p ^ j0) _ hj0 (p ^ j1)
    rwa [← pow_mul, ← pow_add] at this
  have hTc : Continuous T := continuous_mulAut_pow₄ φ hφc _
  have hT1 : ∀ y ∈ V, y⁻¹ * T y ∈ NN p 1 V := fun y _ =>
    (mem_NS_iff_mem_NN p hc 1 _).1 (hCle (hTtriv y))
  obtain ⟨c', hc'⟩ := hUN h r
  refine ⟨h, π, r, fun i => (a i : F), hc, fun i => (a i).2, j0 + j1 + c', fun n => ?_⟩
  have hTn : (φ ^ p ^ (n + (j0 + j1 + c')) : MulAut F) = T ^ p ^ (n + c') := by
    rw [hTdef, ← pow_mul, ← pow_add]; congr 2; ring
  rw [hTn]
  set A := levelInducedAut p T hTc hTV hc n with hAdef
  have hAc := f_A_cong p T hTc hTV hc hT1 n
  obtain ⟨hex, huniq⟩ := hR1 F V h π r a hV hc ha n
  choose cs hcs hcs1 using fun j : Fin r => hex (Pi.single j 1)
  set U : Fin r → Fin r → levelGroupRing p h n := fun i j => cs j (T (a i)) with hUdef
  obtain ⟨hlin, hadd, hcong⟩ := hc' n A U hAc (f_U_cong p T hTV hT1 a cs hcs hcs1)
  set N := p ^ (n + c') with hNdef
  let Ψ : (Fin r → levelGroupRing p h n) →ₗ[levelGroupRing p h n] (Fin r → levelGroupRing p h n) :=
    { toFun := (semilinearLift p A U)^[N]
      map_add' := hadd
      map_smul' := fun b v => hlin b v }
  have hΨ : ∀ v, Ψ v = (semilinearLift p A U)^[N] v := fun v => rfl
  have hAN : ∀ q, (⇑A)^[N] q = q := by
    intro q
    rw [hNdef, pow_add, Function.iterate_mul]
    have : (⇑A)^[p ^ n] = id := funext (iterate_prime_pow_eq_self_of_congr_id p A hAc)
    rw [this, Function.iterate_id, id]
  have hbarT : ∀ y ∈ V, levelClass₂ p π n ((T ^ N : MulAut F) y) = levelClass₂ p π n y := by
    intro y hy
    rw [f_bar_iter p T hTc hTV hc n N y hy, hAN]
  have hKN : Keeps (T ^ N : MulAut F) V := keeps_mulAut_pow₂ T V hTV N
  have htriv : ∀ y ∈ V, y⁻¹ * (T ^ N : MulAut F) y ∈ NN p n V := by
    intro y hy
    refine (lev_mem_NN p hc n _).2 ⟨V.mul_mem (V.inv_mem hy) ((hKN y).2 hy), ?_⟩
    rw [lev_bar_mul p hc.1 n _ (V.inv_mem hy) _ ((hKN y).2 hy), lev_bar_inv p hc.1 n _ hy,
      hbarT y hy, neg_add_cancel]
  have hcrT : ∀ c, isContinuousCrossedHom p V π n c → isContinuousCrossedHom p V π n (fun y => c ((T ^ N : MulAut F) y)) := by
    intro c hcr
    refine ⟨fun t => (hcr.1 t).comp (continuous_mulAut_pow₄ T hTc N).continuousOn
      (fun y hy => (hKN y).2 hy), fun x hx y hy => ?_⟩
    show c ((T ^ N : MulAut F) (x * y)) =
      c ((T ^ N : MulAut F) x) + groupRingOf p (levelClass₂ p π n x) * c ((T ^ N : MulAut F) y)
    rw [map_mul, hcr.2 _ ((hKN x).2 hx) _ ((hKN y).2 hy), hbarT x hx]
  refine ⟨hKN, htriv, ⊤, Ψ, fun _ _ => Submodule.mem_top, fun z _ => hex z, huniq,
    fun _ _ => Submodule.mem_top, hcrT, ?_, fun _ => Submodule.mem_top, ?_⟩
  · intro c hcr
    obtain ⟨-, h2⟩ := f_G_iter p T hTc hTV hc a cs hcs hcs1 huniq N c hcr
    rw [hΨ, ← h2]
    funext i
    simp only [crossedHomCoords]
    rw [f_G_iter_apply p T A N c, hNdef, pow_add, sig_symm_pow p A hAc]
  · intro i v
    obtain ⟨w, hw⟩ := hcong i v
    refine ⟨w, ?_⟩
    rw [Module.End.pow_apply]
    have e : ∀ k (v : Fin r → levelGroupRing p h n), (⇑Ψ)^[k] v = (semilinearLift p A U)^[N * k] v := by
      intro k v
      rw [Function.iterate_mul]
      rfl
    rw [e, hNdef, ← pow_add]
    exact hw

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
