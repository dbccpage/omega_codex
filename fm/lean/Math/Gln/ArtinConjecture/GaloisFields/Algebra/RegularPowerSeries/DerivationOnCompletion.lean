import Gln.ArtinConjecture.GaloisFields.Algebra.RegularPowerSeries.CompletionQuotient
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open IsLocalRing TrivSqZeroExt
namespace ArtinGaloisProofs.F8A_setup

section DerPow
variable {T : Type} [CommRing T]

lemma der_pow (D : Derivation ℤ T T) (I : Ideal T) : ∀ n : ℕ, ∀ x ∈ I ^ (n + 1), D x ∈ I ^ n := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_succ']
        exact Ideal.mul_mem_mul ha (ih b hb)
      · exact Ideal.mul_mem_right _ _ hb
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy

lemma eq_zero_of_mem_pow [IsLocalRing T] [IsNoetherianRing T] (x : T)
    (h : ∀ n, x ∈ maximalIdeal T ^ n) : x = 0 := by
  have := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal T) (maximalIdeal.isMaximal T).ne_top
  have hx : x ∈ ⨅ n : ℕ, maximalIdeal T ^ n := Submodule.mem_iInf _ |>.2 h
  rw [this] at hx
  exact hx
end DerPow

section Cast
def derivationCastIntAlgebra {T : Type} [CommRing T] (i2 : Algebra ℤ T) {i1 : Algebra ℤ T}
    (D : @Derivation ℤ T T _ _ _ i1 _ _) : @Derivation ℤ T T _ _ _ i2 _ _ :=
  Eq.rec (motive := fun i _ => @Derivation ℤ T T _ _ _ i _ _) D (Subsingleton.elim i1 i2)

lemma derivationCastIntAlgebra_apply {T : Type} [CommRing T] (i2 : Algebra ℤ T) {i1 : Algebra ℤ T}
    (D : @Derivation ℤ T T _ _ _ i1 _ _) (x : T) : (derivationCastIntAlgebra i2 D) x = D x := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rfl
end Cast

section LocDer
variable {R : Type} [CommRing R] (M : Submonoid R) (S : Type) [CommRing S] [Algebra R S]
  [IsLocalization M S] (d : Derivation ℤ R R)

def lhom : R →+* TrivSqZeroExt S S where
  toFun r := inl (algebraMap R S r) + inr (algebraMap R S (d r))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, add_zero, zero_add,
        Derivation.leibniz, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_add,
        map_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, map_add]

def llift : S →+* TrivSqZeroExt S S :=
  IsLocalization.lift (M := M) (g := lhom S d) (fun y => by
    rw [isUnit_iff_isUnit_fst]
    simpa [lhom] using IsLocalization.map_units S y)

lemma llift_fst (x : S) : (llift M S d x).fst = x := by
  have : (TrivSqZeroExt.fstHom S S S).toRingHom.comp (llift M S d) = RingHom.id S := by
    apply IsLocalization.ringHom_ext M
    ext r
    simp [llift, lhom]
  exact congrArg (fun g => g x) this

def locDer : Derivation ℤ S S :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun x => (llift M S d x).snd
      map_zero' := by simp
      map_add' := fun x y => by simp }) (fun a b => by
      change (llift M S d (a * b)).snd = a • (llift M S d b).snd + b • (llift M S d a).snd
      rw [map_mul, snd_mul, llift_fst, llift_fst, MulOpposite.smul_eq_mul_unop]
      simp only [smul_eq_mul, MulOpposite.unop_op]
      ring)

lemma locDer_apply (r : R) : locDer M S d (algebraMap R S r) = algebraMap R S (d r) := by
  change (llift M S d (algebraMap R S r)).snd = _
  rw [llift, IsLocalization.lift_eq]
  simp only [lhom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl, snd_inr, zero_add]
end LocDer

section ComplDer
variable (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (d : Derivation ℤ R R)

lemma Qeq (k : ℕ) : ((maximalIdeal R ^ k • ⊤ : Ideal R)) = maximalIdeal R ^ k := by
  rw [smul_eq_mul, Ideal.mul_top]

def rep (k : ℕ) (x : MaximalAdicCompletion₂ R) : R := (Ideal.Quotient.mk_surjective (x.val k)).choose

lemma rep_spec (k : ℕ) (x : MaximalAdicCompletion₂ R) :
    Ideal.Quotient.mk (maximalIdeal R ^ k • ⊤ : Ideal R) (rep R k x) = x.val k :=
  (Ideal.Quotient.mk_surjective (x.val k)).choose_spec

lemma sub_rep_mem (k : ℕ) (x : MaximalAdicCompletion₂ R) (a : R)
    (ha : Ideal.Quotient.mk (maximalIdeal R ^ k • ⊤ : Ideal R) a = x.val k) :
    a - rep R k x ∈ maximalIdeal R ^ k := by
  rw [← Qeq, ← Ideal.Quotient.eq, ha, rep_spec]

lemma rep_low (m n : ℕ) (hmn : m ≤ n) (x : MaximalAdicCompletion₂ R) :
    Ideal.Quotient.mk (maximalIdeal R ^ m • ⊤ : Ideal R) (rep R n x) = x.val m := by
  rw [← x.2 hmn, ← rep_spec R n x, AdicCompletion.transitionMap_ideal_mk]

def dval (n : ℕ) (x : MaximalAdicCompletion₂ R) : R ⧸ (maximalIdeal R ^ n • ⊤ : Ideal R) :=
  Ideal.Quotient.mk _ (d (rep R (n + 1) x))

lemma derivationValue_eq_mk (n : ℕ) (x : MaximalAdicCompletion₂ R) (a : R)
    (ha : Ideal.Quotient.mk (maximalIdeal R ^ (n + 1) • ⊤ : Ideal R) a = x.val (n + 1)) :
    dval R d n x = Ideal.Quotient.mk _ (d a) := by
  rw [dval, Ideal.Quotient.eq, ← map_sub, Qeq]
  apply der_pow d _ n
  rw [← neg_sub, Ideal.neg_mem_iff]
  exact sub_rep_mem R (n + 1) x a ha

def cDerFun (x : MaximalAdicCompletion₂ R) : MaximalAdicCompletion₂ R :=
  ⟨fun n => dval R d n x, fun {m n} hmn => by
    show AdicCompletion.transitionMap (maximalIdeal R) R hmn
      (Ideal.Quotient.mk _ (d (rep R (n + 1) x))) = dval R d m x
    rw [AdicCompletion.transitionMap_ideal_mk]
    exact (derivationValue_eq_mk R d m x _ (rep_low R (m + 1) (n + 1) (by omega) x)).symm⟩

lemma cDerFun_val (n : ℕ) (x : MaximalAdicCompletion₂ R) (a : R)
    (ha : Ideal.Quotient.mk (maximalIdeal R ^ (n + 1) • ⊤ : Ideal R) a = x.val (n + 1)) :
    (cDerFun R d x).val n = Ideal.Quotient.mk _ (d a) := derivationValue_eq_mk R d n x a ha

def cDer : Derivation ℤ (MaximalAdicCompletion₂ R) (MaximalAdicCompletion₂ R) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := cDerFun R d
      map_zero' := by
        apply AdicCompletion.ext
        intro n
        rw [cDerFun_val R d n 0 0 (by simp), map_zero]
        simp
      map_add' := fun x y => by
        apply AdicCompletion.ext
        intro n
        rw [cDerFun_val R d n (x + y) (rep R (n + 1) x + rep R (n + 1) y)
          (by rw [map_add, rep_spec, rep_spec]; rfl)]
        show _ = (cDerFun R d x).val n + (cDerFun R d y).val n
        rw [map_add, map_add, cDerFun_val R d n x _ (rep_spec R _ x),
          cDerFun_val R d n y _ (rep_spec R _ y)] })
    (fun x y => by
      change cDerFun R d (x * y) = x * cDerFun R d y + y * cDerFun R d x
      apply AdicCompletion.ext
      intro n
      rw [cDerFun_val R d n (x * y) (rep R (n + 1) x * rep R (n + 1) y)
        (by rw [map_mul, rep_spec, rep_spec, AdicCompletion.val_mul])]
      show _ = (x * cDerFun R d y).val n + (y * cDerFun R d x).val n
      rw [AdicCompletion.val_mul, AdicCompletion.val_mul, cDerFun_val R d n x _ (rep_spec R _ x),
        cDerFun_val R d n y _ (rep_spec R _ y), ← rep_low R n (n + 1) (by omega) x,
        ← rep_low R n (n + 1) (by omega) y, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul])

lemma cDer_alg (a : R) : cDer R d (algebraMap R (MaximalAdicCompletion₂ R) a) = algebraMap R (MaximalAdicCompletion₂ R) (d a) := by
  apply AdicCompletion.ext
  intro n
  show (cDerFun R d (algebraMap R (MaximalAdicCompletion₂ R) a)).val n = _
  rw [cDerFun_val R d n _ a (by rw [AdicCompletion.algebraMap_apply, AdicCompletion.of_apply]; rfl),
    AdicCompletion.algebraMap_apply, AdicCompletion.of_apply]
  rfl
end ComplDer
end ArtinGaloisProofs.F8A_setup
