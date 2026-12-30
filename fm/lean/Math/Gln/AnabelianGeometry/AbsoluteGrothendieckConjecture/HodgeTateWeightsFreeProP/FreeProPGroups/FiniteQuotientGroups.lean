import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.PowerSeriesQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime] (d : ℕ)

instance truncatedSeriesRing_fin (k : ℕ) : Finite (truncatedSeriesRing p d k) := truncatedSeriesRing_finite p k

instance neZero_prime_pow_exponent (k : ℕ) : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

def exponentGroupModPow (k : ℕ) : Type := Multiplicative (Fin d → ZMod (p ^ k))

def truncatedModuleGroup (k : ℕ) : Type := Multiplicative (Fin d → truncatedSeriesRing p d k)

instance (k : ℕ) : CommGroup (exponentGroupModPow p d k) := inferInstanceAs (CommGroup (Multiplicative _))
instance (k : ℕ) : CommGroup (truncatedModuleGroup p d k) := inferInstanceAs (CommGroup (Multiplicative _))
instance (k : ℕ) : Finite (exponentGroupModPow p d k) := inferInstanceAs (Finite (Fin d → ZMod (p ^ k)))
instance (k : ℕ) : Finite (truncatedModuleGroup p d k) := inferInstanceAs (Finite (Fin d → truncatedSeriesRing p d k))

def truncatedBinomialMonomial (k : ℕ) (c : Fin d → ZMod (p ^ k)) : truncatedSeriesRing p d k :=
  ∏ j, (Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (1 + X j)) ^ (c j).val

variable {p d}

theorem mk_one_add_X_pow_prime_pow_eq_one (k : ℕ) (j : Fin d) :
    (Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (1 + X j)) ^ (p ^ k) = 1 := by
  rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k)), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact one_add_X_pow_sub_one_mem_maximalIdeal_pow p j k

theorem u_pow_mod (k : ℕ) (j : Fin d) (n : ℕ) :
    (Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (1 + X j)) ^ n =
      (Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (1 + X j)) ^ (n % p ^ k) :=
  pow_eq_pow_mod n (mk_one_add_X_pow_prime_pow_eq_one k j)

theorem truncatedBinomialMonomial_zero (k : ℕ) : truncatedBinomialMonomial p d k 0 = 1 := by
  simp [truncatedBinomialMonomial]

theorem truncatedBinomialMonomial_add (k : ℕ) (c c' : Fin d → ZMod (p ^ k)) :
    truncatedBinomialMonomial p d k (c + c') = truncatedBinomialMonomial p d k c * truncatedBinomialMonomial p d k c' := by
  unfold truncatedBinomialMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Pi.add_apply, ZMod.val_add, ← u_pow_mod, pow_add]

theorem truncatedBinomialMonomial_natCast (k : ℕ) (c : Fin d → ℕ) :
    truncatedBinomialMonomial p d k (fun j => (c j : ZMod (p ^ k))) =
      ∏ j, (Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (1 + X j)) ^ c j := by
  unfold truncatedBinomialMonomial
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ZMod.val_natCast, ← u_pow_mod]

instance exponentGroup_mulDistribMulAction_truncatedModule (k : ℕ) : MulDistribMulAction (exponentGroupModPow p d k) (truncatedModuleGroup p d k) where
  smul c n := Multiplicative.ofAdd
    (truncatedBinomialMonomial p d k (Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) c) •
      Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k) n)
  one_smul n := by
    show Multiplicative.ofAdd (truncatedBinomialMonomial p d k 0 • _) = n
    rw [truncatedBinomialMonomial_zero, one_smul]; rfl
  mul_smul c c' n := by
    change Multiplicative.ofAdd (truncatedBinomialMonomial p d k (Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) c +
        Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) c') •
        Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k) n) =
      Multiplicative.ofAdd (truncatedBinomialMonomial p d k (Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) c) •
        (truncatedBinomialMonomial p d k (Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) c') •
        Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k) n))
    rw [truncatedBinomialMonomial_add, mul_smul]
  smul_mul c n n' := by
    show Multiplicative.ofAdd (_ • (Multiplicative.toAdd n + Multiplicative.toAdd n')) = _
    rw [smul_add]; rfl
  smul_one c := by
    show Multiplicative.ofAdd (_ • (0 : Fin d → truncatedSeriesRing p d k)) = _
    rw [smul_zero]; rfl

variable (p d)

abbrev truncatedSemidirectProduct (k : ℕ) : Type :=
  truncatedModuleGroup p d k ⋊[MulDistribMulAction.toMulAut (exponentGroupModPow p d k) (truncatedModuleGroup p d k)] exponentGroupModPow p d k

variable {p d}

theorem truncatedSemidirectProduct_left_mul (k : ℕ) (a b : truncatedSemidirectProduct p d k) :
    Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k) (a * b).left =
      Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k) a.left +
        truncatedBinomialMonomial p d k (Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) a.right) •
          Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k) b.left := rfl

theorem truncatedSemidirectProduct_right_mul (k : ℕ) (a b : truncatedSemidirectProduct p d k) :
    Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) (a * b).right =
      Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) a.right +
        Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) b.right := rfl

instance truncatedSemidirectProduct_finite (k : ℕ) : Finite (truncatedSemidirectProduct p d k) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm


theorem truncatedSeriesRing_card (k : ℕ) : ∃ n : ℕ, Nat.card (truncatedSeriesRing p d k) = p ^ n := by
  have hpg : IsPGroup p (Multiplicative (truncatedSeriesRing p d k)) := fun x =>
    ⟨k, by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      exact truncatedSeriesRing_pow_smul p k _⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hpg
  exact ⟨n, hn⟩

theorem truncatedSemidirectProduct_pgroup (k : ℕ) : IsPGroup p (truncatedSemidirectProduct p d k) := by
  obtain ⟨n, hn⟩ := truncatedSeriesRing_card (p := p) (d := d) k
  refine IsPGroup.of_card (n := n * d + k * d) ?_
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
  show Nat.card (Fin d → truncatedSeriesRing p d k) * Nat.card (Fin d → ZMod (p ^ k)) = _
  rw [Nat.card_fun, Nat.card_fun, hn, Nat.card_zmod, Nat.card_fin, ← pow_mul, ← pow_mul, ← pow_add]

theorem truncatedModuleGroup_ext {k : ℕ} {a b : truncatedModuleGroup p d k}
    (h : ∀ i, Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k) a i =
      Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k) b i) : a = b := funext h

theorem exponentGroupModPow_ext {k : ℕ} {a b : exponentGroupModPow p d k}
    (h : ∀ i, Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) a i =
      Multiplicative.toAdd (α := Fin d → ZMod (p ^ k)) b i) : a = b := funext h

def truncatedRingReduction {k k' : ℕ} (h : k ≤ k') : truncatedSeriesRing p d k' →+* truncatedSeriesRing p d k :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

theorem truncatedRingReduction_mk {k k' : ℕ} (h : k ≤ k') (f : padicIntMvPowerSeries p d) :
    truncatedRingReduction h (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) f :=
  Ideal.Quotient.factor_mk _ _

def truncatedModuleReduction {k k' : ℕ} (h : k ≤ k') : truncatedModuleGroup p d k' →* truncatedModuleGroup p d k where
  toFun n := Multiplicative.ofAdd fun i =>
    truncatedRingReduction h (Multiplicative.toAdd (α := Fin d → truncatedSeriesRing p d k') n i)
  map_one' := truncatedModuleGroup_ext fun i => map_zero (truncatedRingReduction (p := p) (d := d) h)
  map_mul' a b := truncatedModuleGroup_ext fun i => map_add (truncatedRingReduction (p := p) (d := d) h) _ _

def exponentReduction {k k' : ℕ} (h : k ≤ k') : exponentGroupModPow p d k' →* exponentGroupModPow p d k where
  toFun c := Multiplicative.ofAdd fun i =>
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k)) (Multiplicative.toAdd (α := Fin d → ZMod (p ^ k')) c i)
  map_one' := exponentGroupModPow_ext fun i => map_zero (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k)))
  map_mul' a b := exponentGroupModPow_ext fun i => map_add (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k))) _ _

theorem truncatedBinomialMonomial_red {k k' : ℕ} (h : k ≤ k') (c : Fin d → ZMod (p ^ k')) :
    truncatedRingReduction h (truncatedBinomialMonomial p d k' c) =
      truncatedBinomialMonomial p d k (fun j => ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k)) (c j)) := by
  have e : (fun j => ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k)) (c j)) =
      fun j => (((c j).val : ℕ) : ZMod (p ^ k)) := by
    funext j; rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [e, truncatedBinomialMonomial_natCast]
  simp only [truncatedBinomialMonomial, map_prod, map_pow, truncatedRingReduction_mk]

def semidirectReduction {k k' : ℕ} (h : k ≤ k') : truncatedSemidirectProduct p d k' →* truncatedSemidirectProduct p d k :=
  SemidirectProduct.map (truncatedModuleReduction h) (exponentReduction h) fun c => MonoidHom.ext fun n =>
    truncatedModuleGroup_ext fun i => by
      show truncatedRingReduction h (truncatedBinomialMonomial p d k' _ * _) = truncatedBinomialMonomial p d k _ * truncatedRingReduction h _
      rw [map_mul, truncatedBinomialMonomial_red]
      rfl

variable (p d) in
def semidirectGenerator (k : ℕ) (i : Fin d) : truncatedSemidirectProduct p d k :=
  ⟨Multiplicative.ofAdd (Pi.single i 1), Multiplicative.ofAdd (Pi.single i 1)⟩

theorem semidirectReduction_gen {k k' : ℕ} (h : k ≤ k') (i : Fin d) :
    semidirectReduction h (semidirectGenerator p d k' i) = semidirectGenerator p d k i := by
  refine SemidirectProduct.ext (truncatedModuleGroup_ext fun j => ?_) (exponentGroupModPow_ext fun j => ?_)
  · show truncatedRingReduction h (Pi.single (M := fun _ : Fin d => truncatedSeriesRing p d k') i 1 j) = Pi.single (M := fun _ : Fin d => truncatedSeriesRing p d k) i 1 j
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, Pi.single_eq_same]; exact map_one _
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]; exact map_zero _
  · show ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ k)) (Pi.single (M := fun _ : Fin d => ZMod (p ^ k')) i 1 j) =
      Pi.single (M := fun _ : Fin d => ZMod (p ^ k)) i 1 j
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, Pi.single_eq_same]; exact map_one _
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]; exact map_zero _

variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {g : Fin d → V}

theorem locallyConstant_hom_ext_of_isPGroup (hg : IsFreeProPBasis p V d g) {P : Type} [Group P] [Finite P] (hP : IsPGroup p P)
    {f f' : V →* P} (hf : IsLocallyConstant f) (hf' : IsLocallyConstant f')
    (h : ∀ i, f (g i) = f' (g i)) : f = f' :=
  (hg P hP fun i => f (g i)).unique ⟨hf, fun _ => rfl⟩ ⟨hf', fun i => (h i).symm⟩

theorem freeBasisToSemidirect_ex (hg : IsFreeProPBasis p V d g) (k : ℕ) :
    ∃ f : V →* truncatedSemidirectProduct p d k, IsLocallyConstant f ∧ ∀ i, f (g i) = semidirectGenerator p d k i :=
  (hg _ (truncatedSemidirectProduct_pgroup k) _).exists

def freeBasisToSemidirect (hg : IsFreeProPBasis p V d g) (k : ℕ) : V →* truncatedSemidirectProduct p d k :=
  (freeBasisToSemidirect_ex hg k).choose

theorem freeBasisToSemidirect_lc (hg : IsFreeProPBasis p V d g) (k : ℕ) : IsLocallyConstant (freeBasisToSemidirect hg k) :=
  (freeBasisToSemidirect_ex hg k).choose_spec.1

theorem freeBasisToSemidirect_gen (hg : IsFreeProPBasis p V d g) (k : ℕ) (i : Fin d) :
    freeBasisToSemidirect hg k (g i) = semidirectGenerator p d k i :=
  (freeBasisToSemidirect_ex hg k).choose_spec.2 i

theorem freeBasisToSemidirect_red (hg : IsFreeProPBasis p V d g) {k k' : ℕ} (h : k ≤ k') (v : V) :
    semidirectReduction h (freeBasisToSemidirect hg k' v) = freeBasisToSemidirect hg k v := by
  have e : (semidirectReduction h).comp (freeBasisToSemidirect hg k') = freeBasisToSemidirect hg k := by
    refine locallyConstant_hom_ext_of_isPGroup hg (truncatedSemidirectProduct_pgroup k) ?_ (freeBasisToSemidirect_lc hg k) fun i => ?_
    · rw [MonoidHom.coe_comp]; exact (freeBasisToSemidirect_lc hg k').comp _
    · rw [MonoidHom.comp_apply, freeBasisToSemidirect_gen, freeBasisToSemidirect_gen, semidirectReduction_gen]
  exact DFunLike.congr_fun e v

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
