import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.AlmostKernels
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Statement
section

open CategoryTheory PadicHodge UnitarySimilitudeShimura
open scoped TensorProduct
universe u
namespace PerfectRingCohomology
noncomputable section
namespace AlmostKernels
variable {p : ℕ} [Fact p.Prime]

class IsKilledByPAndPFlat (p : ℕ) [Fact p.Prime] (Y : Type*) [AddCommGroup Y] [Module (Ainf p) Y] : Prop where
  kp : ∀ y : Y, (p : Ainf p) • y = 0
  kt : ∀ y : Y, tm (pb p) • y = 0

section
variable {Y : Type*} [AddCommGroup Y] [Module (Ainf p) Y] [IsKilledByPAndPFlat p Y]

theorem θ_eq {a a' : Ainf p} (h : θ p a = θ p a') (y : Y) : a • y = a' • y := by
  have h1 : a - a' ∈ RingHom.ker (θ p) := by rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [(ai (p := p)).ker] at h1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 h1
  rw [← sub_eq_zero, ← sub_smul, hb, mul_comm, mul_smul, xi, sub_smul, IsKilledByPAndPFlat.kp, IsKilledByPAndPFlat.kt (p := p), sub_zero,
    smul_zero]

variable (p) in
def sI (b : PadicComplexIntegers₃ p) : Ainf p := Function.surjInv (ai (p := p)).surj b
theorem theta_section_eq (b : PadicComplexIntegers₃ p) : θ p (sI p b) = b := Function.surjInv_eq (ai (p := p)).surj b
instance oMod : Module (PadicComplexIntegers₃ p) Y :=
  letI : SMul (PadicComplexIntegers₃ p) Y := ⟨fun b y => sI p b • y⟩
  Module.ofMinimalAxioms
  (fun b y y' => smul_add (sI p b) y y')
  (fun b b' y => by
    change sI p (b + b') • y = sI p b • y + sI p b' • y
    rw [← add_smul]
    exact θ_eq (by simp [theta_section_eq]) y)
  (fun b b' y => by
    change sI p (b * b') • y = sI p b • sI p b' • y
    rw [← mul_smul]
    exact θ_eq (by simp [theta_section_eq]) y)
  (fun y => by
    change sI p 1 • y = y
    conv_rhs => rw [← one_smul (Ainf p) y]
    exact θ_eq (by simp [theta_section_eq]) y)
theorem smul_eq_section_smul (b : PadicComplexIntegers₃ p) (y : Y) : b • y = sI p b • y := rfl

theorem θ_smul (a : Ainf p) (y : Y) : θ p a • y = a • y :=
  (smul_eq_section_smul _ y).trans (θ_eq (theta_section_eq _) y)

theorem p_smul (y : Y) : (p : PadicComplexIntegers₃ p) • y = 0 := by
  have : (p : PadicComplexIntegers₃ p) = θ p (p : Ainf p) := by simp
  rw [this, θ_smul, IsKilledByPAndPFlat.kp]

def toO {Y' : Type*} [AddCommGroup Y'] [Module (Ainf p) Y'] [IsKilledByPAndPFlat p Y'] (f : Y →ₗ[Ainf p] Y') :
    Y →ₗ[PadicComplexIntegers₃ p] Y' where
  toFun := f
  map_add' := map_add f
  map_smul' b y := by
    obtain ⟨a, rfl⟩ := (ai (p := p)).surj b
    simp only [RingHom.id_apply, θ_smul, map_smul]
end

section loc
open AlmostQuasiCoherent
variable {r : ℕ}

instance monomialSystem_killed_by_p (M : MonomialSystem.{u} p r) (J) : IsKilledByPAndPFlat p (M.G.obj J) := ⟨M.kp J, M.kt J⟩

@[reducible] def commutingOperatorsOf {Y : Type*} [AddCommGroup Y] [Module (Ainf p) Y] [IsKilledByPAndPFlat p Y] (j : Fin (r + 1))
    (mon : Multiplicative (M0 r {j}) →* Module.End (Ainf p) Y) : CommutingLinearOperators (Fin (r + 1)) (PadicComplexIntegers₃ p) Y where
  X k := toO (mon (mo (ek j k) (coordinateExponent_mem (Finset.mem_singleton_self j) k)))
  comm a b := by
    ext y
    change (mon _ * mon _) y = (mon _ * mon _) y
    rw [← map_mul, mul_comm, map_mul]

theorem exists_sum {A F B : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup F] [Module A F]
    (t : B ⊗[A] F) : ∃ (m : ℕ) (o : Fin m → B) (y : Fin m → F), t = ∑ i, o i ⊗ₜ[A] y i := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  refine ⟨S.card, fun i => (S.equivFin.symm i).1.1, fun i => (S.equivFin.symm i).1.2, ?_⟩
  rw [← Finset.sum_coe_sort, ← S.equivFin.symm.sum_comp]

variable (M : MonomialSystem.{u} p r) (x : Fl p) (j : Fin (r + 1))

theorem good_of_loc₂ (h : M.Loc x j) :
    letI := commutingOperatorsOf j (M.mon {j})
    ∃ (L : IntermediateField ℚ_[p] (Qp p)), FiniteDimensional ℚ_[p] L ∧
      IsAlmostBaseChangeOfFinite (Fin (r + 1)) (IntegerSubring p L) (M.G.obj {j}) (θ p (tm x)) := by
  let := commutingOperatorsOf j (M.mon {j})
  obtain ⟨L, hL, F, _, _, hfin, u, h1, h2, h3, h4⟩ := h
  letI hA : Module (IntegerSubring p L) F :=
    Module.compHom F (MvPolynomial.C : IntegerSubring p L →+* MvPolynomial (Fin (r + 1)) (IntegerSubring p L))
  haveI : IsScalarTower (IntegerSubring p L) (MvPolynomial (Fin (r + 1)) (IntegerSubring p L)) F :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hu : ∀ (d : MvPolynomial (Fin (r + 1)) (IntegerSubring p L)) y, u (d • y) = d • u y := by
    intro d
    induction d using MvPolynomial.induction_on with
    | C s =>
      intro y
      obtain ⟨b, hb⟩ := (ai (p := p)).surj (s : PadicComplexIntegers₃ p)
      rw [h2 s b y hb, C_smul (B := PadicComplexIntegers₃ p), ← θ_smul, hb]; rfl
    | add a b ha hb => intro y; rw [add_smul, map_add, ha, hb, add_smul]
    | mul_X a k ha =>
      intro y
      rw [mul_smul, ha, h1, mul_smul, X_smul (B := PadicComplexIntegers₃ p) k]; rfl
  let U : F →ₗ[MvPolynomial (Fin (r + 1)) (IntegerSubring p L)] M.G.obj {j} :=
    { toFun := u, map_add' := map_add u, map_smul' := hu }
  refine ⟨L, hL, F, inferInstance, hA, inferInstance, inferInstance, hfin, U, fun z => ?_, fun t ht => ?_⟩
  · have hs : ∀ w ∈ Submodule.span (Ainf p) (Set.range u),
        ∃ t : PadicComplexIntegers₃ p ⊗[IntegerSubring p L] F, (U.restrictScalars (IntegerSubring p L)).liftBaseChange (PadicComplexIntegers₃ p) t = w := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨y, rfl⟩ := h
        exact ⟨1 ⊗ₜ y, by simp [U]⟩
      | zero => exact ⟨0, map_zero _⟩
      | add _ _ _ _ h1 h2 =>
        obtain ⟨a, rfl⟩ := h1
        obtain ⟨b, rfl⟩ := h2
        exact ⟨a + b, map_add _ _ _⟩
      | smul a _ _ h =>
        obtain ⟨s, rfl⟩ := h
        exact ⟨θ p a • s, by rw [map_smul, θ_smul]⟩
    obtain ⟨t, ht⟩ := hs _ (h3 z)
    exact ⟨t, by rw [ht, θ_smul]⟩
  · obtain ⟨m, o, y, rfl⟩ := exists_sum t
    have hb := fun i => (ai (p := p)).surj (o i)
    choose b hb using hb
    have h5 : ∑ i, b i • u (y i) = 0 := by
      rw [map_sum] at ht
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
      simp [U, ← hb i, θ_smul]
    have h6 := h4 m y b h5
    have h7 := congrArg (TensorProduct.comm (IntegerSubring p L) F (PadicComplexIntegers₃ p)) h6
    rw [map_sum, map_zero] at h7
    rw [Finset.smul_sum, ← h7]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [← hb i, TensorProduct.smul_tmul']

theorem local_condition_of_finite_extension (L : IntermediateField ℚ_[p] (Qp p)) (hL : FiniteDimensional ℚ_[p] L)
    (h : letI := commutingOperatorsOf j (M.mon {j})
      IsAlmostBaseChangeOfFinite (Fin (r + 1)) (IntegerSubring p L) (M.G.obj {j}) (θ p (tm x))) : M.Loc x j := by
  letI := commutingOperatorsOf j (M.mon {j})
  obtain ⟨F, _, hA, hD, ht, hfin, u, hG⟩ := h
  have hEq : hA = Module.compHom F (MvPolynomial.C : IntegerSubring p L →+* MvPolynomial (Fin (r + 1)) (IntegerSubring p L)) :=
    Module.ext' _ _ fun a y => (algebraMap_smul (MvPolynomial (Fin (r + 1)) (IntegerSubring p L)) a y).symm
  subst hEq
  letI : Module (IntegerSubring p L) F := Module.compHom F (MvPolynomial.C : IntegerSubring p L →+* MvPolynomial (Fin (r + 1)) (IntegerSubring p L))
  have hsp : ∀ t : PadicComplexIntegers₃ p ⊗[IntegerSubring p L] F, (u.restrictScalars (IntegerSubring p L)).liftBaseChange (PadicComplexIntegers₃ p) t ∈
      Submodule.span (Ainf p) (Set.range u) := by
    intro t
    induction t with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul o y =>
      obtain ⟨b, rfl⟩ := (ai (p := p)).surj o
      have : (u.restrictScalars (IntegerSubring p L)).liftBaseChange (PadicComplexIntegers₃ p) (θ p b ⊗ₜ y) = b • u y := by
        simp [θ_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  refine ⟨L, hL, F, inferInstance, hD, hfin, u.toAddMonoidHom, fun k y => ?_, fun s b y hb => ?_,
    fun z => ?_, fun m y b hb => ?_⟩
  · change u _ = _
    rw [map_smul, X_smul (B := PadicComplexIntegers₃ p) k]; rfl
  · change u _ = _
    rw [map_smul, C_smul (B := PadicComplexIntegers₃ p), ← θ_smul, hb]; rfl
  · obtain ⟨t, ht⟩ := hG.1 z
    rw [← θ_smul, ← ht]
    exact hsp t
  · have h5 := hG.2 (∑ i, θ p (b i) ⊗ₜ[IntegerSubring p L] y i) (by
      rw [map_sum, ← hb]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [θ_smul])
    have h7 := congrArg (TensorProduct.comm (IntegerSubring p L) (PadicComplexIntegers₃ p) F) h5
    rw [map_zero, Finset.smul_sum, map_sum] at h7
    rw [← h7]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [TensorProduct.smul_tmul']
end loc
end AlmostKernels
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge UnitarySimilitudeShimura ProjSpaceCech
open scoped TensorProduct
namespace PerfectRingCohomology
noncomputable section
namespace AlmostKernels
open AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime] {r n : ℕ} {N : ℤ}

instance twist_sum_killed_by_p (J : Finset (Fin (r + 1))) : IsKilledByPAndPFlat p ((TwistedMonomialFunctor (p := p) r n N).obj J) :=
  ⟨fun y => twistModP_smul_eq_zero n N J _ (Ideal.subset_span (by simp)) y,
   fun y => twistModP_smul_eq_zero n N J _ (Ideal.subset_span (by simp)) y⟩

section el
variable {J : Finset (Fin (r + 1))}
def sg (a : Twist.Mon r N J) (v : Fin n → AinfModPTeichmuller p) : (TwistedMonomialFunctor (p := p) r n N).obj J :=
  (Finsupp.single a v : Twist.Mon r N J →₀ (Fin n → AinfModPTeichmuller p))
def co (a : Twist.Mon r N J) : (TwistedMonomialFunctor (p := p) r n N).obj J →+ (Fin n → AinfModPTeichmuller p) :=
  Finsupp.applyAddHom a
theorem coeff_single_monomial (a a' : Twist.Mon r N J) (v : Fin n → AinfModPTeichmuller p) :
    co a' (sg a v) = if a = a' then v else 0 := Finsupp.single_apply
theorem co_smul (a : Twist.Mon r N J) (α : Ainf p) (e : (TwistedMonomialFunctor (p := p) r n N).obj J) :
    co a (α • e) = α • co a e := rfl
theorem singleMonomial_add (a : Twist.Mon r N J) (v v' : Fin n → AinfModPTeichmuller p) : sg a (v + v') = sg a v + sg a v' :=
  Finsupp.single_add _ _ _
theorem smul_singleMonomial (a : Twist.Mon r N J) (α : Ainf p) (v : Fin n → AinfModPTeichmuller p) : α • sg a v = sg a (α • v) :=
  Finsupp.smul_single _ _ _
theorem shift_singleMonomial (b : Fin (r + 1) → ℤ) (hb : b ∈ M0 r J) (a : Twist.Mon r N J) (v : Fin n → AinfModPTeichmuller p) :
    sh n N b hb (sg a v) = sg (shM b hb a) v := Finsupp.mapDomain_single
theorem singleMonomial_eq_sum (a : Twist.Mon r N J) (v : Fin n → AinfModPTeichmuller p) :
    sg a v = ∑ i, sg a (Pi.single i (v i)) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  exact map_sum (Finsupp.singleAddHom a) _ _
theorem twistModP_induction {P : (TwistedMonomialFunctor (p := p) r n N).obj J → Prop} (e) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ a v, P (sg a v)) : P e :=
  Finsupp.induction_linear (motive := P) e h0 hadd hs
end el

section mon
variable (j : Fin (r + 1))
instance paE : CommutingLinearOperators (Fin (r + 1)) (PadicComplexIntegers₃ p) ((TwistedMonomialFunctor (p := p) r n N).obj {j}) := commutingOperatorsOf j (shMon n N {j})

variable (N) in
def a0 : Twist.Mon r N {j} :=
  ⟨Pi.single j N, by simp [Pi.single_apply, Finset.sum_ite_eq'], fun k hk => by
    rw [Twist.mem_negSupp] at hk
    rw [Finset.mem_singleton]; by_contra h; simp [h] at hk⟩

theorem mon_eq {a a' : Twist.Mon r N {j}} (h : ∀ l, l ≠ j → a.1 l = a'.1 l) : a = a' := by
  refine Subtype.ext (funext fun l => ?_)
  by_cases hl : l = j
  · subst hl
    have h1 := Finset.add_sum_erase Finset.univ a.1 (Finset.mem_univ l)
    have h2 := Finset.add_sum_erase Finset.univ a'.1 (Finset.mem_univ l)
    have h3 : ∑ k ∈ Finset.univ.erase l, a.1 k = ∑ k ∈ Finset.univ.erase l, a'.1 k :=
      Finset.sum_congr rfl fun k hk => h k (Finset.ne_of_mem_erase hk)
    have h4 := a.2.1
    have h5 := a'.2.1
    omega
  · exact h l hl

variable {A : Type} [CommRing A] [Algebra A (PadicComplexIntegers₃ p)]

def ActsAsMonomial (n : ℕ) (N : ℤ) (d : MvPolynomial (Fin (r + 1)) A) (b : Fin (r + 1) → ℤ) (hb : b ∈ M0 r {j}) : Prop :=
  ∀ e : (TwistedMonomialFunctor (p := p) r n N).obj {j}, d • e = sh n N b hb e

theorem actsAsMonomial_X (k : Fin (r + 1)) :
    ActsAsMonomial (p := p) j n N (MvPolynomial.X k : MvPolynomial (Fin (r + 1)) A) (ek j k)
      (coordinateExponent_mem (Finset.mem_singleton_self j) k) := fun e => by
  rw [X_smul (B := PadicComplexIntegers₃ p) k]; rfl

theorem actsAsMonomial_one : ActsAsMonomial (p := p) j n N (1 : MvPolynomial (Fin (r + 1)) A) 0 (zero_mem _) := fun e => by
  rw [one_smul]
  exact (LinearMap.congr_fun ((shMon (p := p) n N {j}).map_one) e).symm

theorem actsAsMonomial_mul {d d' : MvPolynomial (Fin (r + 1)) A} {b b' hb hb'} (h : ActsAsMonomial (p := p) j n N d b hb)
    (h' : ActsAsMonomial (p := p) j n N d' b' hb') : ActsAsMonomial (p := p) j n N (d * d') (b + b') (add_mem hb hb') := fun e => by
  rw [mul_smul, h', h]
  exact (LinearMap.congr_fun ((shMon (p := p) n N {j}).map_mul (mo b hb) (mo b' hb')) e).symm

theorem actsAsMonomial_congr {d : MvPolynomial (Fin (r + 1)) A} {b b' hb hb'} (h : ActsAsMonomial (p := p) j n N d b hb)
    (e : b = b') : ActsAsMonomial (p := p) j n N d b' hb' := by
  subst e; exact h

theorem actsAsMonomial_pow {d : MvPolynomial (Fin (r + 1)) A} {b hb} (h : ActsAsMonomial (p := p) j n N d b hb) (m : ℕ) :
    ∃ hb', ActsAsMonomial (p := p) j n N (d ^ m) (m • b) hb' := by
  induction m with
  | zero => exact ⟨by simp, by simpa using actsAsMonomial_one (A := A) (p := p) j⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [succ_nsmul]; exact add_mem h1 hb, ?_⟩
    rw [pow_succ]
    exact actsAsMonomial_congr j (actsAsMonomial_mul (p := p) j h2 h) (succ_nsmul b m).symm

theorem actsAsMonomial_prod (s : Finset (Fin (r + 1))) (c : Fin (r + 1) → ℕ) :
    ∃ hb, ActsAsMonomial (p := p) j n N (∏ k ∈ s, (MvPolynomial.X k : MvPolynomial (Fin (r + 1)) A) ^ c k)
      (∑ k ∈ s, c k • ek j k) hb := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simpa using actsAsMonomial_one (A := A) (p := p) j⟩
  | insert k s hk ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := actsAsMonomial_pow (p := p) j (actsAsMonomial_X (A := A) (p := p) (n := n) (N := N) j k) (c k)
    refine ⟨by rw [Finset.sum_insert hk]; exact add_mem h3 h1, ?_⟩
    simpa [Finset.prod_insert hk, Finset.sum_insert hk] using actsAsMonomial_mul (p := p) j h4 h2

theorem actsAsMonomial_monomial (c : Fin (r + 1) →₀ ℕ) :
    ∃ b hb, ActsAsMonomial (p := p) j n N (MvPolynomial.monomial c (1 : A)) b hb := by
  obtain ⟨h1, h2⟩ := actsAsMonomial_prod (A := A) (p := p) (n := n) (N := N) j c.support c
  refine ⟨_, h1, ?_⟩
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  exact h2

def cc (a : Twist.Mon r N {j}) (k : Fin (r + 1)) : ℕ := if k = j then 0 else (a.1 k).toNat
def wt (A : Type) [CommRing A] (a : Twist.Mon r N {j}) : MvPolynomial (Fin (r + 1)) A :=
  ∏ k, MvPolynomial.X k ^ cc j a k

theorem monomial_smul_singleMonomial (a : Twist.Mon r N {j}) (v : Fin n → AinfModPTeichmuller p) :
    wt j A a • sg (a0 N j) v = sg a v := by
  obtain ⟨h1, h2⟩ := actsAsMonomial_prod (A := A) (p := p) (n := n) (N := N) j Finset.univ (cc j a)
  rw [wt, h2, shift_singleMonomial]
  congr 1
  refine mon_eq j fun l hl => ?_
  have ha : 0 ≤ a.1 l := not_lt.1 fun h => hl (Finset.mem_singleton.1 (a.2.2 ((Twist.mem_negSupp r).2 h)))
  change (a0 N j).1 l + (∑ k, cc j a k • ek j k) l = a.1 l
  have h3 : (∑ k, cc j a k • ek j k) l = cc j a l := by
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp [ek, hl]
    · intro k _ hk
      simp [ek, hl, Ne.symm hk]
    · simp
  rw [h3]
  simp [a0, cc, hl, ha]

end mon
end AlmostKernels
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge UnitarySimilitudeShimura ProjSpaceCech
open scoped TensorProduct
namespace PerfectRingCohomology
noncomputable section
namespace AlmostKernels
open AlmostQuasiCoherent
variable {p : ℕ} [Fact p.Prime] {r n : ℕ} {N : ℤ} (j : Fin (r + 1))
variable {A : Type} [CommRing A] [Algebra A (PadicComplexIntegers₃ p)]

section rel
variable [Module A ((TwistedMonomialFunctor (p := p) r n N).obj {j})] [IsScalarTower A (PadicComplexIntegers₃ p) ((TwistedMonomialFunctor (p := p) r n N).obj {j})]

def gE (p) [Fact p.Prime] (n : ℕ) (N : ℤ) (j : Fin (r + 1)) (i : Fin n) : (TwistedMonomialFunctor (p := p) r n N).obj {j} :=
  sg (a0 N j) (Pi.single i 1)

abbrev ρE (A : Type) [CommRing A] [Algebra A (PadicComplexIntegers₃ p)] : (Fin n → MvPolynomial (Fin (r + 1)) A) →ₗ[MvPolynomial (Fin (r + 1)) A]
    (TwistedMonomialFunctor (p := p) r n N).obj {j} := lc (MvPolynomial (Fin (r + 1)) A) (gE p n N j)

omit [Module A ((TwistedMonomialFunctor (p := p) r n N).obj {j})] [IsScalarTower A (PadicComplexIntegers₃ p) ((TwistedMonomialFunctor (p := p) r n N).obj {j})] in
theorem ρE_single (i : Fin n) (d : MvPolynomial (Fin (r + 1)) A) :
    ρE j A (Pi.single i d) = d • gE p n N j i := by
  simp [ρE, lc, Fintype.linearCombination_apply_single]

omit [Module A ((TwistedMonomialFunctor (p := p) r n N).obj {j})] [IsScalarTower A (PadicComplexIntegers₃ p) ((TwistedMonomialFunctor (p := p) r n N).obj {j})] in
theorem ρE_wt (a : Twist.Mon r N {j}) (i : Fin n) :
    ρE (p := p) (n := n) j A (Pi.single i (wt j A a)) = sg a (Pi.single i 1) := by
  rw [ρE_single, gE, monomial_smul_singleMonomial]

theorem H1 : Function.Surjective (((ρE (p := p) (n := n) (N := N) j A).restrictScalars A).liftBaseChange (PadicComplexIntegers₃ p)) := by
  intro e
  change e ∈ LinearMap.range _
  have hs : ∀ a (i : Fin n) (κ : AinfModPTeichmuller p), sg (N := N) a (Pi.single i κ) ∈
      LinearMap.range (((ρE (p := p) (n := n) (N := N) j A).restrictScalars A).liftBaseChange (PadicComplexIntegers₃ p)) := by
    intro a i κ
    obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective κ
    refine ⟨θ p α ⊗ₜ Pi.single i (wt j A a), ?_⟩
    have e1 : ((ρE (p := p) (n := n) (N := N) j A).restrictScalars A).liftBaseChange (PadicComplexIntegers₃ p)
        (θ p α ⊗ₜ Pi.single i (wt j A a)) = θ p α • ρE j A (Pi.single i (wt j A a)) := by simp
    rw [e1, ρE_wt, θ_smul, smul_singleMonomial]
    congr 1
    funext l
    by_cases hl : l = i
    · subst hl; simp [Algebra.smul_def]
    · simp [hl]
  induction e using twistModP_induction with
  | h0 => exact zero_mem _
  | hadd x y hx hy => exact add_mem hx hy
  | hs a v =>
    rw [singleMonomial_eq_sum]
    exact sum_mem fun i _ => hs a i (v i)

theorem dvd_of_κ {o : PadicComplexIntegers₃ p} (h : (Ideal.Quotient.mk _ (sI p o) : AinfModPTeichmuller p) = 0) : (p : PadicComplexIntegers₃ p) ∣ o := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at h
  obtain ⟨x, y, e⟩ := h
  have := congrArg (θ p) e
  rw [theta_section_eq, map_add, map_mul, map_mul, theta_teichmuller_eq_untilt₂, untilt_pb_eq_p, map_natCast] at this
  rw [← this]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)

theorem H2 (t : PadicComplexIntegers₃ p ⊗[A] (Fin n → MvPolynomial (Fin (r + 1)) A))
    (ht : ((ρE (p := p) (n := n) (N := N) j A).restrictScalars A).liftBaseChange (PadicComplexIntegers₃ p) t = 0) :
    t ∈ LinearMap.range (LinearMap.lTensor (PadicComplexIntegers₃ p)
      ((LinearMap.ker (ρE (p := p) (n := n) (N := N) j A)).subtype.restrictScalars A)) := by
  set ρ := ρE (p := p) (n := n) (N := N) j A with hρ
  let Ns := (LinearMap.ker ρ).subtype.restrictScalars A
  let RB : Submodule (PadicComplexIntegers₃ p) (PadicComplexIntegers₃ p ⊗[A] (Fin n → MvPolynomial (Fin (r + 1)) A)) :=
    { carrier := LinearMap.range (Ns.lTensor (PadicComplexIntegers₃ p))
      add_mem' := add_mem
      zero_mem' := zero_mem _
      smul_mem' := by
        rintro c _ ⟨s, rfl⟩
        exact ⟨c • s, lTensor_smul_baseChange Ns c s⟩ }
  have hN : ∀ v, ρ v = 0 → ∀ b : PadicComplexIntegers₃ p, b ⊗ₜ[A] v ∈ RB := fun v hv b =>
    ⟨b ⊗ₜ ⟨v, hv⟩, by simp [Ns]⟩
  let G : Twist.Mon r N {j} × Fin n → PadicComplexIntegers₃ p ⊗[A] (Fin n → MvPolynomial (Fin (r + 1)) A) :=
    fun α => 1 ⊗ₜ Pi.single α.2 (wt j A α.1)
  let S := RB ⊔ Submodule.span (PadicComplexIntegers₃ p) (Set.range G)
  have hmono : ∀ (i : Fin n) (c : Fin (r + 1) →₀ ℕ),
      (1 : PadicComplexIntegers₃ p) ⊗ₜ[A] (Pi.single i (MvPolynomial.monomial c (1 : A)) : Fin n → _) ∈ S := by
    intro i c
    obtain ⟨b, hb, hml⟩ := actsAsMonomial_monomial (A := A) (p := p) (n := n) (N := N) j c
    let a₁ := shM b hb (a0 N j)
    have e1 : ρ (Pi.single i (MvPolynomial.monomial c (1 : A))) = sg a₁ (Pi.single i 1) := by
      rw [hρ, ρE_single, hml, gE, shift_singleMonomial]
    have e2 : ρ (Pi.single i (MvPolynomial.monomial c (1 : A)) - Pi.single i (wt j A a₁)) = 0 := by
      rw [map_sub, e1, hρ, ρE_wt, sub_self]
    have e3 := hN _ e2 1
    rw [TensorProduct.tmul_sub] at e3
    have h4 := add_mem (Submodule.mem_sup_left e3 : _ ∈ S)
      (Submodule.mem_sup_right (Submodule.subset_span ⟨(a₁, i), rfl⟩) : _ ∈ S)
    rwa [sub_add_cancel] at h4
  have hsingle : ∀ (i : Fin n) (d : MvPolynomial (Fin (r + 1)) A),
      (1 : PadicComplexIntegers₃ p) ⊗ₜ[A] (Pi.single i d : Fin n → _) ∈ S := by
    intro i d
    induction d using MvPolynomial.induction_on' with
    | monomial c a =>
      have e1 : (Pi.single i (MvPolynomial.monomial c a) : Fin n → MvPolynomial (Fin (r + 1)) A) =
          a • Pi.single i (MvPolynomial.monomial c 1) := by
        rw [← Pi.single_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [e1, TensorProduct.tmul_smul, ← algebraMap_smul (PadicComplexIntegers₃ p) a]
      exact S.smul_mem _ (hmono i c)
    | add x y hx hy =>
      rw [Pi.single_add, TensorProduct.tmul_add]
      exact add_mem hx hy
  have hall : ∀ t, t ∈ S := by
    intro t
    induction t with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul b v =>
      have e1 : b ⊗ₜ[A] v = b • ((1 : PadicComplexIntegers₃ p) ⊗ₜ[A] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e1]
      refine S.smul_mem _ ?_
      rw [← Finset.univ_sum_single v, TensorProduct.tmul_sum]
      exact sum_mem fun i _ => hsingle i _
  let ρB := (ρ.restrictScalars A).liftBaseChange (PadicComplexIntegers₃ p)
  have hz : ∀ t1 : PadicComplexIntegers₃ p ⊗[A] LinearMap.ker ρ,
      LinearMap.liftBaseChange (PadicComplexIntegers₃ p) (0 : LinearMap.ker ρ →ₗ[A] (TwistedMonomialFunctor (p := p) r n N).obj {j}) t1 = 0 := by
    intro t1
    induction t1 with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | tmul b v => simp
  obtain ⟨r₀, hr, s, hs, rfl⟩ := Submodule.mem_sup.1 (hall t)
  have hr0 : ρB r₀ = 0 := by
    obtain ⟨t1, rfl⟩ := hr
    change ρB (Ns.lTensor (PadicComplexIntegers₃ p) t1) = 0
    rw [liftBaseChange_lTensor]
    have : (ρ.restrictScalars A) ∘ₗ Ns = 0 := LinearMap.ext fun v => v.2
    rw [this]
    exact hz t1
  have hs0 : ρB s = 0 := by
    have h := ht
    rw [map_add] at h
    change ρB r₀ + ρB s = 0 at h
    rwa [hr0, zero_add] at h
  obtain ⟨cf, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hs
  have hterm : ∀ α, cf α • G α ∈ RB := by
    rintro ⟨a, i⟩
    by_cases h0 : cf (a, i) = 0
    · rw [h0, zero_smul]; exact zero_mem _
    have h1 : ρB (cf.sum fun α o => o • G α) =
        cf.sum fun α o => sg α.1 (sI p o • Pi.single α.2 (1 : AinfModPTeichmuller p)) := by
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun α _ => ?_
      rw [map_smul]
      have e1 : ρB (G α) = sg α.1 (Pi.single α.2 1) := by
        have e2 : ρB (G α) = (1 : PadicComplexIntegers₃ p) • ρ (Pi.single α.2 (wt j A α.1)) := by simp [ρB, G]
        rw [e2, one_smul, hρ, ρE_wt]
      rw [e1, smul_eq_section_smul, smul_singleMonomial]
    have h2 := congrFun (congrArg (co a) (h1.symm.trans hs0)) i
    rw [Finsupp.sum, map_sum, Finset.sum_apply, Finset.sum_eq_single (a, i)] at h2
    · rw [coeff_single_monomial, if_pos rfl] at h2
      have h3 : (Ideal.Quotient.mk _ (sI p (cf (a, i))) : AinfModPTeichmuller p) = 0 := by
        simpa [Algebra.smul_def] using h2
      obtain ⟨o', ho⟩ := dvd_of_κ h3
      have hp : ρ ((p : A) • (Pi.single i (wt j A a) : Fin n → MvPolynomial (Fin (r + 1)) A)) = 0 := by
        rw [LinearMap.map_smul_of_tower, ← algebraMap_smul (PadicComplexIntegers₃ p) (p : A), map_natCast, p_smul]
      have e4 : cf (a, i) • G (a, i) =
          o' ⊗ₜ[A] ((p : A) • (Pi.single i (wt j A a) : Fin n → MvPolynomial (Fin (r + 1)) A)) := by
        have e5 : (p : A) • o' = (p : PadicComplexIntegers₃ p) * o' := by
          rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
        change cf (a, i) • ((1 : PadicComplexIntegers₃ p) ⊗ₜ[A] (Pi.single i (wt j A a) : Fin n → MvPolynomial (Fin (r + 1)) A)) = _
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
          mul_one, ho, e5]
      rw [e4]
      exact hN _ hp o'
    · intro α _ hne
      rw [coeff_single_monomial]
      split_ifs with e5
      · have hi : α.2 ≠ i := fun e6 => hne (Prod.ext e5 e6)
        simp [hi]
      · rfl
    · intro h6
      exact absurd (Finsupp.mem_support_iff.2 h0) h6
  have hsum : (cf.sum fun α o => o • G α) ∈ RB := sum_mem fun α _ => hterm α
  exact add_mem hr hsum
end rel
end AlmostKernels
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge UnitarySimilitudeShimura ProjSpaceCech
open scoped TensorProduct
namespace PerfectRingCohomology
noncomputable section
namespace AlmostKernels
open AlmostQuasiCoherent
universe u
variable {p : ℕ} [Fact p.Prime] {r n : ℕ} {N : ℤ}

theorem restrict_singleMonomial {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') (a : Twist.Mon r N J) (v : Fin n → AinfModPTeichmuller p) :
    (TwistedMonomialFunctor (p := p) r n N).map (homOfLE h) (sg a v) = sg (Twist.Mon.incl r N h a) v :=
  Finsupp.mapDomain_single

theorem res_inj {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') :
    Function.Injective ((TwistedMonomialFunctor (p := p) r n N).map (homOfLE h)) :=
  Finsupp.mapDomain_injective (Twist.Mon.incl_injective r N h)

theorem sh_congr {J : Finset (Fin (r + 1))} {b b' : Fin (r + 1) → ℤ} (hb : b ∈ M0 r J) (hb' : b' ∈ M0 r J)
    (e : b = b') (x : (TwistedMonomialFunctor (p := p) r n N).obj J) : sh n N b hb x = sh n N b' hb' x := by
  subst e; rfl

theorem sh_add {J : Finset (Fin (r + 1))} {b b' : Fin (r + 1) → ℤ} (hb : b ∈ M0 r J) (hb' : b' ∈ M0 r J)
    (x : (TwistedMonomialFunctor (p := p) r n N).obj J) : sh n N b hb (sh n N b' hb' x) = sh n N (b + b') (add_mem hb hb') x :=
  (LinearMap.congr_fun ((shMon (p := p) n N J).map_mul (mo b hb) (mo b' hb')) x).symm

theorem transitionExponent_apply (j l : Fin (r + 1)) (J' : Finset (Fin (r + 1))) (hl : l ≠ j) :
    tv j J' l = if l ∈ J' then 1 else 0 := by
  classical
  have h1 : ∀ k, ek j k l = if k = l then 1 else 0 := by
    intro k
    by_cases e : k = l
    · subst e; simp [ek, hl]
    · simp [ek, hl, e, Ne.symm e]
  rw [tv, Finset.sum_apply]
  simp only [h1]
  exact Finset.sum_ite_eq' _ _ _

theorem extend {J J' : Finset (Fin (r + 1))} (h : J ⊆ J') {j} (hj : j ∈ J) (e : (TwistedMonomialFunctor (p := p) r n N).obj J') :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ e₀ : (TwistedMonomialFunctor (p := p) r n N).obj J, (TwistedMonomialFunctor r n N).map (homOfLE h) e₀ =
      sh n N (k • tv j J') (nsmul_mem (transitionExponent_mem (h hj) J') k) e := by
  induction e using twistModP_induction with
  | h0 => exact ⟨0, fun k _ => ⟨0, by simp⟩⟩
  | hadd x y hx hy =>
    obtain ⟨k₁, h₁⟩ := hx
    obtain ⟨k₂, h₂⟩ := hy
    refine ⟨max k₁ k₂, fun k hk => ?_⟩
    obtain ⟨e₁, he₁⟩ := h₁ k (le_of_max_le_left hk)
    obtain ⟨e₂, he₂⟩ := h₂ k (le_of_max_le_right hk)
    exact ⟨e₁ + e₂, by rw [map_add, map_add, he₁, he₂]⟩
  | hs a v =>
    refine ⟨∑ l, (a.1 l).natAbs, fun k hk => ?_⟩
    have hmem : a.1 + k • tv j J' ∈ {b : Fin (r + 1) → ℤ | ∑ l, b l = N ∧ Twist.negSupp r b ⊆ J} := by
      refine ⟨?_, fun l hl => ?_⟩
      · have := (shM (d := N) (k • tv j J') (nsmul_mem (transitionExponent_mem (h hj) J') k) a).2.1
        exact this
      · rw [Twist.mem_negSupp] at hl
        by_contra hJ
        have hlj : l ≠ j := fun e => hJ (e ▸ hj)
        have h1 : ((a.1 l).natAbs : ℤ) ≤ k := by
          have := Finset.single_le_sum (f := fun l => (a.1 l).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l)
          exact_mod_cast this.trans hk
        have h2 := transitionExponent_apply j l J' hlj
        simp only [Pi.add_apply, Pi.smul_apply, h2] at hl
        split_ifs at hl with h3
        · simp only [nsmul_eq_mul, mul_one] at hl
          omega
        · have h4 : 0 ≤ a.1 l := not_lt.1 fun h5 => h3 (a.2.2 ((Twist.mem_negSupp r).2 h5))
          simp at hl
          omega
    let a₂ : Twist.Mon r N J := ⟨_, hmem⟩
    refine ⟨sg a₂ v, (restrict_singleMonomial h a₂ v).trans ?_⟩
    rw [shift_singleMonomial]
    rfl

variable {M : MonomialSystem.{u} p r}

theorem kerLoc (φ : M.TwistModPHom n N) : KerLoc φ := by
  intro x hx J J' h j hj
  refine ⟨fun y' => ?_, fun y hy => ?_⟩
  · obtain ⟨k₀, hk₀⟩ := extend h hj y'.1
    obtain ⟨e₀, he₀⟩ := hk₀ k₀ le_rfl
    have h1 : M.G.map (homOfLE h) (φ.φ J e₀) = 0 := by
      rw [φ.nat, he₀, φ.mon, show φ.φ J' y'.1 = 0 from y'.2, map_zero]
    obtain ⟨m, hm⟩ := (M.loc x hx h hj).2 _ h1
    have hb := nsmul_mem (transitionExponent_mem hj J') m
    refine ⟨m + k₀, ⟨tm x • sh n N (m • tv j J') hb e₀, ?_⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, map_smul, φ.mon]; exact hm
    · change (TwistedMonomialFunctor r n N).map (homOfLE h) (tm x • sh n N (m • tv j J') hb e₀) =
        tm x • sh n N ((m + k₀) • tv j J') _ y'.1
      rw [map_smul, sh_map, he₀, sh_add]
      congr 1
      exact sh_congr _ _ (add_nsmul _ _ _).symm _
  · have h0 : y = 0 := Subtype.ext (res_inj h (by
      have := congrArg Subtype.val hy
      exact this.trans (map_zero _).symm))
    exact ⟨0, by rw [h0, map_zero, smul_zero]⟩
end AlmostKernels
end
end PerfectRingCohomology
end
section

open CategoryTheory PadicHodge UnitarySimilitudeShimura ProjSpaceCech
open scoped TensorProduct
namespace PerfectRingCohomology
noncomputable section
namespace AlmostKernels
open AlmostQuasiCoherent
universe u
variable {p : ℕ} [Fact p.Prime] {r n : ℕ} {N : ℤ}

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem OL_le_OL_of_le {L L' : IntermediateField ℚ_[p] (Qp p)} (h : L ≤ L') : IntegerSubring p L ≤ IntegerSubring p L' := by
  rintro x ⟨y, hy, e⟩
  exact ⟨y, h hy, e⟩

theorem approxAll (h : ∀ o : PadicComplexIntegers₃ p, ∃ L : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] L ∧
      ∃ y ∈ IntegerSubring p L, o - y ∈ Ideal.span {(p : PadicComplexIntegers₃ p)})
    {I : Type} [Finite I] {L₀ : IntermediateField ℚ_[p] (Qp p)} (h₀ : FiniteDimensional ℚ_[p] L₀)
    (o : I → PadicComplexIntegers₃ p) : ∃ L : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] L ∧ L₀ ≤ L ∧
      ∃ s : I → IntegerSubring p L, ∀ a, o a - (s a : PadicComplexIntegers₃ p) ∈ Ideal.span {(p : PadicComplexIntegers₃ p)} := by
  choose Ls hfd y hy hd using fun a => h (o a)
  have h1 : FiniteDimensional ℚ_[p] (⨆ a, Ls a : IntermediateField ℚ_[p] (Qp p)) :=
    IntermediateField.finiteDimensional_iSup_of_finite
  refine ⟨L₀ ⊔ ⨆ a, Ls a, IntermediateField.finiteDimensional_sup _ _, le_sup_left,
    fun a => ⟨y a, OL_le_OL_of_le (le_sup_of_le_right (le_iSup Ls a)) (hy a)⟩, hd⟩

variable {M : MonomialSystem.{u} p r}

theorem ker_step (hOL : T.IntegerRingApproximation p) (φ : M.TwistModPHom n N) (hL : KerLoc φ) (x : Fl p) (j : Fin (r + 1))
    (h : M.Loc x j) : (kernelMonomialSystem φ hL).Loc (x ^ 2) j := by
  obtain ⟨L₀, hfd₀, hga⟩ := good_of_loc₂ M x j h
  let pa : CommutingLinearOperators (Fin (r + 1)) (PadicComplexIntegers₃ p) (M.G.obj {j}) := commutingOperatorsOf j (M.mon {j})
  obtain ⟨F, _, hA, hD, htw, hfin, u, hG⟩ := hga
  let c := θ p (tm x)
  let φO : (TwistedMonomialFunctor (p := p) r n N).obj {j} →ₗ[PadicComplexIntegers₃ p] M.G.obj {j} := toO (φ.φ {j})
  have hφX : ∀ (k : Fin (r + 1)) e, φO (CommutingLinearOperators.X (B := PadicComplexIntegers₃ p) k e) = CommutingLinearOperators.X (B := PadicComplexIntegers₃ p) k (φO e) := fun k e =>
    φ.mon {j} _ _ e
  choose t ht using fun i => hG.1 (φO (gE p n N j i))
  choose m o y hsum using fun i => exists_sum (t i)
  obtain ⟨L, hfd, hle, s, hs⟩ := approxAll hOL.2.2 (I := Σ i, Fin (m i)) hfd₀ (fun a => o a.1 a.2)
  letI : Algebra (IntegerSubring p L₀) (IntegerSubring p L) := (Subring.inclusion (OL_le_OL_of_le hle)).toAlgebra
  haveI : IsScalarTower (IntegerSubring p L₀) (IntegerSubring p L) (PadicComplexIntegers₃ p) := .of_algebraMap_eq fun _ => rfl
  have hf : ∀ i, ∑ a, algebraMap (IntegerSubring p L) (PadicComplexIntegers₃ p) (s ⟨i, a⟩) • u (y i a) = c • φO (gE p n N j i) := by
    intro i
    have h1 : c • φO (gE p n N j i) = ∑ a, o i a • u (y i a) := by
      refine (ht i).symm.trans ?_
      rw [hsum i, map_sum]
      exact Finset.sum_congr rfl fun a _ => by simp
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (hs ⟨i, a⟩)
    have h3 : o i a = (s ⟨i, a⟩ : PadicComplexIntegers₃ p) + (p : PadicComplexIntegers₃ p) * w := by rw [← hw]; ring
    change (s ⟨i, a⟩ : PadicComplexIntegers₃ p) • _ = _
    rw [h3, add_smul, mul_comm, mul_smul, p_smul, smul_zero, add_zero]
  letI pa' : CommutingLinearOperators (Fin (r + 1)) (PadicComplexIntegers₃ p) ((kernelMonomialSystem φ hL).G.obj {j}) := commutingOperatorsOf j ((kernelMonomialSystem φ hL).mon {j})
  let sub : (kernelMonomialSystem φ hL).G.obj {j} →ₗ[Ainf p] (TwistedMonomialFunctor (p := p) r n N).obj {j} :=
    (LinearMap.ker (φ.φ {j})).subtype
  haveI : Module.Flat (IntegerSubring p L) (PadicComplexIntegers₃ p) := hOL.2.1 L hfd
  haveI : IsNoetherianRing (IntegerSubring p L) := hOL.1 L hfd
  have hcore := coreP (A₀ := IntegerSubring p L₀) (A := IntegerSubring p L) (Y' := (kernelMonomialSystem φ hL).G.obj {j}) u c hG φO hφX (toO sub)
    (fun _ _ => rfl) (LinearMap.ker (φ.φ {j})).injective_subtype
    (fun z hz => ⟨⟨z, hz⟩, rfl⟩) (fun y => y.2) (gE p n N j) m (fun i a => s ⟨i, a⟩) y hf (H1 j) (H2 j)
  refine local_condition_of_finite_extension (kernelMonomialSystem φ hL) (x ^ 2) j L hfd ?_
  have hc : θ p (tm (x ^ 2)) = c ^ 2 := by
    rw [show tm (x ^ 2) = tm x ^ 2 from map_pow (WittVector.teichmuller p) x 2, map_pow]
  rw [hc]
  exact hcore

theorem kernelAlmostFinite_holds : T.KernelAlmostFinite.{u} p := fun hOL _ _ _ _ φ =>
  ⟨kerLoc φ, 1, fun x _ h j => ker_step hOL φ (kerLoc φ) x j (h j)⟩
end AlmostKernels
end
end PerfectRingCohomology
end
