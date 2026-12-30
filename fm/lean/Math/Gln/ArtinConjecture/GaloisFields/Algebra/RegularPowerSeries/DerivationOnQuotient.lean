import Gln.ArtinConjecture.GaloisFields.Algebra.RegularPowerSeries.DerivationOnCompletion
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open IsLocalRing
namespace ArtinGaloisProofs.F8A_setup

section Uniq
variable (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

lemma dense (y : MaximalAdicCompletion₂ R) (n : ℕ) : ∃ a : R, algebraMap R (MaximalAdicCompletion₂ R) a - y ∈ maximalIdeal (MaximalAdicCompletion₂ R) ^ n := by
  refine ⟨rep R n y, ?_⟩
  have fg := (maximalIdeal R).fg_of_isNoetherianRing
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, ← Submodule.restrictScalars_mem R,
    ← Ideal.smul_top_eq_map]
  have hz := rep_spec R n y
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.pow_smul_top_eq_ker_eval fg]
  simpa [AdicCompletion.eval, sub_eq_zero] using hz

lemma map_pow_mem {T U : Type} [CommRing T] [CommRing U] (φ : T →+* U) (I : Ideal T) (K : Ideal U)
    (hφ : ∀ y ∈ I, φ y ∈ K) (n : ℕ) (x : T) (hx : x ∈ I ^ n) : φ x ∈ K ^ n := by
  have h1 : I.map φ ≤ K := Ideal.map_le_iff_le_comap.2 hφ
  have := Ideal.mem_map_of_mem φ hx
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono h1 n this

lemma hom_ext' (φ ψ : MaximalAdicCompletion₂ R →+* MaximalAdicCompletion₂ R) (hφ : ∀ y ∈ maximalIdeal (MaximalAdicCompletion₂ R), φ y ∈ maximalIdeal (MaximalAdicCompletion₂ R))
    (hψ : ∀ y ∈ maximalIdeal (MaximalAdicCompletion₂ R), ψ y ∈ maximalIdeal (MaximalAdicCompletion₂ R))
    (h : ∀ a : R, φ (algebraMap R (MaximalAdicCompletion₂ R) a) = ψ (algebraMap R (MaximalAdicCompletion₂ R) a)) : φ = ψ := by
  refine RingHom.ext fun y => ?_
  rw [← sub_eq_zero]
  apply eq_zero_of_mem_pow
  intro n
  obtain ⟨a, ha⟩ := dense R y n
  have e : φ y - ψ y = ψ (algebraMap R (MaximalAdicCompletion₂ R) a - y) - φ (algebraMap R (MaximalAdicCompletion₂ R) a - y) := by
    rw [map_sub, map_sub, h a]; ring
  rw [e]
  exact Ideal.sub_mem _ (map_pow_mem ψ _ _ hψ n _ ha) (map_pow_mem φ _ _ hφ n _ ha)

variable (J : Ideal R) [Fact (J ≤ maximalIdeal R)]

lemma der_ext (D1 D2 : Derivation ℤ (CompletionQuotientRing R J) (CompletionQuotientRing R J))
    (h : ∀ a : R, D1 (Ideal.Quotient.mk _ (algebraMap R (MaximalAdicCompletion₂ R) a)) =
      D2 (Ideal.Quotient.mk _ (algebraMap R (MaximalAdicCompletion₂ R) a))) : D1 = D2 := by
  refine Derivation.ext fun z => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← sub_eq_zero]
  apply eq_zero_of_mem_pow
  intro n
  obtain ⟨a, ha⟩ := dense R y (n + 1)
  have hw := map_pow_mem (Ideal.Quotient.mk (J.map (algebraMap R (MaximalAdicCompletion₂ R)))) _ (maximalIdeal (CompletionQuotientRing R J))
    (fun y hy => map_nonunit _ y hy) (n + 1) _ ha
  rw [map_sub] at hw
  have e : D1 (Ideal.Quotient.mk _ y) - D2 (Ideal.Quotient.mk _ y) =
      D2 (Ideal.Quotient.mk _ (algebraMap R (MaximalAdicCompletion₂ R) a) - Ideal.Quotient.mk _ y) -
        D1 (Ideal.Quotient.mk _ (algebraMap R (MaximalAdicCompletion₂ R) a) - Ideal.Quotient.mk _ y) := by
    rw [map_sub, map_sub, h a]; ring
  rw [e]
  exact Ideal.sub_mem _ (der_pow D2 _ n _ hw) (der_pow D1 _ n _ hw)
end Uniq

section GExt
variable (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (g : R →+* R)
  (hg : ∀ x ∈ maximalIdeal R, g x ∈ maximalIdeal R)

def truncatedValue (n : ℕ) (x : MaximalAdicCompletion₂ R) : R ⧸ (maximalIdeal R ^ n • ⊤ : Ideal R) :=
  Ideal.Quotient.mk _ (g (rep R n x))

include hg in
lemma gval_eq_mk (n : ℕ) (x : MaximalAdicCompletion₂ R) (a : R)
    (ha : Ideal.Quotient.mk (maximalIdeal R ^ n • ⊤ : Ideal R) a = x.val n) :
    truncatedValue R g n x = Ideal.Quotient.mk _ (g a) := by
  rw [truncatedValue, Ideal.Quotient.eq, ← map_sub, Qeq]
  apply map_pow_mem g _ _ hg n
  rw [← neg_sub, Ideal.neg_mem_iff]
  exact sub_rep_mem R n x a ha

def gExtFun (x : MaximalAdicCompletion₂ R) : MaximalAdicCompletion₂ R :=
  ⟨fun n => truncatedValue R g n x, fun {m n} hmn => by
    show AdicCompletion.transitionMap (maximalIdeal R) R hmn
      (Ideal.Quotient.mk _ (g (rep R n x))) = truncatedValue R g m x
    rw [AdicCompletion.transitionMap_ideal_mk]
    exact (gval_eq_mk R g hg m x _ (rep_low R m n hmn x)).symm⟩

def gExt : MaximalAdicCompletion₂ R →+* MaximalAdicCompletion₂ R where
  toFun := gExtFun R g hg
  map_one' := by
    apply AdicCompletion.ext
    intro n
    show truncatedValue R g n 1 = _
    rw [gval_eq_mk R g hg n 1 1 (by rw [map_one, AdicCompletion.val_one]), map_one, map_one,
      AdicCompletion.val_one]
  map_mul' x y := by
    apply AdicCompletion.ext
    intro n
    show truncatedValue R g n (x * y) = _
    rw [gval_eq_mk R g hg n (x * y) (rep R n x * rep R n y)
      (by rw [map_mul, rep_spec, rep_spec, AdicCompletion.val_mul]), AdicCompletion.val_mul]
    show _ = truncatedValue R g n x * truncatedValue R g n y
    rw [map_mul, map_mul]
    rfl
  map_zero' := by
    apply AdicCompletion.ext
    intro n
    show truncatedValue R g n 0 = _
    rw [gval_eq_mk R g hg n 0 0 (by simp), map_zero, map_zero]
    rfl
  map_add' x y := by
    apply AdicCompletion.ext
    intro n
    show truncatedValue R g n (x + y) = truncatedValue R g n x + truncatedValue R g n y
    rw [gval_eq_mk R g hg n (x + y) (rep R n x + rep R n y)
      (by rw [map_add, rep_spec, rep_spec]; rfl), map_add, map_add]
    rfl

lemma gExt_alg (a : R) : gExt R g hg (algebraMap R (MaximalAdicCompletion₂ R) a) = algebraMap R (MaximalAdicCompletion₂ R) (g a) := by
  apply AdicCompletion.ext
  intro n
  show truncatedValue R g n _ = _
  rw [gval_eq_mk R g hg n _ a (by rw [AdicCompletion.algebraMap_apply, AdicCompletion.of_apply]; rfl),
    AdicCompletion.algebraMap_apply, AdicCompletion.of_apply]
  rfl

lemma gExt_max (y : MaximalAdicCompletion₂ R) (hy : y ∈ maximalIdeal (MaximalAdicCompletion₂ R)) : gExt R g hg y ∈ maximalIdeal (MaximalAdicCompletion₂ R) := by
  rw [AdicCompletion.maximalIdeal_eq_map] at hy ⊢
  have h1 := Ideal.mem_map_of_mem (gExt R g hg) hy
  rw [Ideal.map_map] at h1
  have h2 : (gExt R g hg).comp (algebraMap R (MaximalAdicCompletion₂ R)) = (algebraMap R (MaximalAdicCompletion₂ R)).comp g :=
    RingHom.ext fun a => gExt_alg R g hg a
  rw [h2, ← Ideal.map_map] at h1
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.2 hg) h1
end GExt

section QDer
variable (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (d : Derivation ℤ R R)
  (J : Ideal R) (hd : ∀ j ∈ J, d j ∈ J)

include hd in
lemma cDer_mem (y : MaximalAdicCompletion₂ R) (hy : y ∈ J.map (algebraMap R (MaximalAdicCompletion₂ R))) :
    cDer R d y ∈ J.map (algebraMap R (MaximalAdicCompletion₂ R)) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [cDer_alg]
    exact Ideal.mem_map_of_mem _ (hd j hj)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hx)

def quotientDerivationFun (z : CompletionQuotientRing R J) : CompletionQuotientRing R J :=
  Ideal.Quotient.mk _ (cDer R d (Ideal.Quotient.mk_surjective z).choose)

include hd in
lemma qfun_mk_eq_mk_cDer (y : MaximalAdicCompletion₂ R) : quotientDerivationFun R d J (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (cDer R d y) := by
  rw [quotientDerivationFun, Ideal.Quotient.eq, ← map_sub]
  apply cDer_mem R d J hd
  rw [← Ideal.Quotient.eq, (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk _ y)).choose_spec]

def qDer : Derivation ℤ (CompletionQuotientRing R J) (CompletionQuotientRing R J) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := quotientDerivationFun R d J
      map_zero' := by
        rw [← map_zero (Ideal.Quotient.mk (J.map (algebraMap R (MaximalAdicCompletion₂ R)))), qfun_mk_eq_mk_cDer R d J hd, map_zero,
          map_zero]
      map_add' := fun z w => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
        rw [← map_add, qfun_mk_eq_mk_cDer R d J hd, qfun_mk_eq_mk_cDer R d J hd, qfun_mk_eq_mk_cDer R d J hd, map_add, map_add] })
    (fun z w => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
      change quotientDerivationFun R d J _ = _ • quotientDerivationFun R d J _ + _ • quotientDerivationFun R d J _
      rw [← map_mul, qfun_mk_eq_mk_cDer R d J hd, qfun_mk_eq_mk_cDer R d J hd, qfun_mk_eq_mk_cDer R d J hd, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul])

lemma qDer_mk (y : MaximalAdicCompletion₂ R) : qDer R d J hd (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (cDer R d y) :=
  qfun_mk_eq_mk_cDer R d J hd y
end QDer
end ArtinGaloisProofs.F8A_setup
