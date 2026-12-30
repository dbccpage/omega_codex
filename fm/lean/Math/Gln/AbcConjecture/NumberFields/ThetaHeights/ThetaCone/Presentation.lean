module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Degree
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Normalisation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g : ℕ}

abbrev thetaField (M : ℕ) (a : Characteristic g M) : BaseField g :=
  algebraMap (BaseRing g) (BaseField g) (thetaNull M a)

structure ThetaPresentation (g M : ℕ) where
  η : Type
  [fη : Fintype η]
  [dη : DecidableEq η]
  wt : η → ℕ
  gen : η → BaseField g
  root : η
  gen_root : gen root = algebraMap ℂ (BaseField g) (levelRoot M)
  wt_root : wt root = 0
  isFraction : ∀ y, IsFractionOfDegree (wt y) (gen y)
  mem_field : ∀ y, gen y ∈ modularField g M
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℤ), q.Monic ∧
    q.eval₂ (eval₂Hom (Int.castRingHom (BaseField g)) (thetaField M)) (gen y) = 0
  le_adjoin : modularSub g M ≤ Algebra.adjoin ℚ (Set.range (Sum.elim (thetaField M) gen))
  normal : IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (Sum.elim (thetaField M) gen)))

attribute [instance] ThetaPresentation.fη ThetaPresentation.dη

namespace ThetaPresentation

variable {M : ℕ} (P : ThetaPresentation g M)

abbrev Index : Type := Characteristic g M ⊕ P.η

def allGen : P.Index → BaseField g := Sum.elim (thetaField M) P.gen

def weight : P.Index → ℕ := Sum.elim (fun _ => 1) P.wt

def ideal : Ideal (MvPolynomial P.Index ℤ) :=
  RingHom.ker (aeval P.allGen : MvPolynomial P.Index ℤ →ₐ[ℤ] BaseField g)

def ring : Subalgebra ℚ (BaseField g) := Algebra.adjoin ℚ (Set.range P.allGen)

end ThetaPresentation



private theorem isFormOfDegree_one_aux : IsFormOfDegree 0 (1 : BaseRing g) := by
  simpa using isFormOfDegree_algebraMap (g := g) 1

private theorem isFormOfDegree_pow_aux {d : ℕ} {F : BaseRing g} (hF : IsFormOfDegree d F) (n : ℕ) :
    IsFormOfDegree (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using isFormOfDegree_one_aux (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem isFormOfDegree_aeval_monomial {σ : Type*} {w : σ → ℕ} {v : σ → BaseRing g}
    (hv : ∀ s, IsFormOfDegree (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    IsFormOfDegree (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : IsFormOfDegree (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using isFormOfDegree_one_aux (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (isFormOfDegree_pow_aux (hv a) (u a)).mul ih
  have h' := (isFormOfDegree_algebraMap (g := g) (algebraMap ℚ ℂ c)).mul h
  rwa [zero_add, ← IsScalarTower.algebraMap_apply ℚ ℂ (BaseRing g)] at h'

private theorem isFormOfDegree_aeval_rat {σ : Type*} {w : σ → ℕ} {v : σ → BaseRing g}
    (hv : ∀ s, IsFormOfDegree (w s) (v s)) {P : MvPolynomial σ ℚ} {m : ℕ}
    (hP : P.IsWeightedHomogeneous w m) : IsFormOfDegree m (aeval v P) := by
  classical
  rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (IsFormOfDegree m) (fun _ _ h₁ h₂ => h₁.add h₂)
    ⟨0, fun x => by simp⟩ ?_
  intro u hu
  rw [← hP (mem_support_iff.mp hu)]
  exact isFormOfDegree_aeval_monomial hv u _

private theorem sum_weightedHomogeneousComponent_image {τ : Type*} (w : τ → ℕ) (P : MvPolynomial τ ℚ) :
    ∑ k ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w k P = P := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k P) ⊆
      (P.support.image (Finsupp.weight w) : Set ℕ) := fun k hk => by
    by_contra hks
    refine hk (weightedHomogeneousComponent_eq_zero' k P fun d hd hdk => hks ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdk⟩)
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem aeval_weightedHomogeneousComponent_eq_zero {σ : Type*} {w : σ → ℕ}
    {v : σ → BaseRing g} (hv : ∀ s, IsFormOfDegree (w s) (v s)) {P : MvPolynomial σ ℚ}
    (hP : aeval v P = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m P) = 0 := by
  classical
  set s := P.support.image (Finsupp.weight w) with hs
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k P) = 0 := by
      rw [← map_sum, hs, sum_weightedHomogeneousComponent_image, hP]
    exact IsFormOfDegree.eq_zero_of_sum_eq_zero
      (fun k _ => isFormOfDegree_aeval_rat hv (weightedHomogeneousComponent_isWeightedHomogeneous k P))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

private theorem weightedHomogeneousComponent_X_mul {τ : Type*} (w : τ → ℕ) (i : τ) (n : ℕ)
    (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w (w i + n) (X i * p) = X i * weightedHomogeneousComponent w n p := by
  classical
  ext m
  simp only [coeff_weightedHomogeneousComponent, coeff_X_mul']
  by_cases hi : i ∈ m.support
  · have hw := Finsupp.weight_sub_single_add (w := w) (Finsupp.mem_support_iff.mp hi)
    simp only [hi, ite_true]
    have h : (Finsupp.weight w m = w i + n) ↔ (Finsupp.weight w (m - Finsupp.single i 1) = n) := by
      omega
    simp only [h]
  · simp only [hi, ite_false, ite_self]

private theorem weightedHomogeneousComponent_rename_inl {τ κ : Type*} (w : τ → ℕ) (w' : κ → ℕ)
    (n : ℕ) (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent (Sum.elim w w') n (rename Sum.inl p) =
      rename Sum.inl (weightedHomogeneousComponent w n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have hweight : Finsupp.weight (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) =
        Finsupp.weight w u := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
      rfl
    rw [rename_monomial,
      weightedHomogeneousComponent_of_mem (m := n) (n := Finsupp.weight w u)
        (isWeightedHomogeneous_monomial _ _ _ rfl),
      weightedHomogeneousComponent_of_mem (m := n)
        (isWeightedHomogeneous_monomial (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) c hweight)]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem exists_nat_mul_eq_map {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem exists_nat_mul_isIntegralElem {M : ℕ} {x : BaseField g}
    (hx : IsIntegral (Algebra.adjoin ℚ (Set.range (thetaField (g := g) M))) x) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (BaseField g)) (thetaField M)) ((n : BaseField g) * x) = 0 := by
  classical
  set Rθ := Algebra.adjoin ℚ (Set.range (thetaField (g := g) M))
  set φ := eval₂Hom (Int.castRingHom (BaseField g)) (thetaField (g := g) M)
  have hφ : ∀ w : MvPolynomial (Characteristic g M) ℤ,
      φ w = aeval (thetaField M) (map (Int.castRingHom ℚ) w) := fun w => by
    rw [aeval_def, MvPolynomial.eval₂_map, RingHom.ext_int ((algebraMap ℚ _).comp _) (Int.castRingHom _)]
    rfl
  obtain ⟨p, hpm, hp⟩ := hx
  have hcoef : ∀ i, ∃ r : MvPolynomial (Characteristic g M) ℚ,
      aeval (thetaField M) r = ((p.coeff i : Rθ) : BaseField g) := fun i => by
    simpa [Rθ, Algebra.adjoin_range_eq_range_aeval] using (p.coeff i).2
  choose r hr using hcoef
  choose Ni hNi zi hzi using fun i => exists_nat_mul_eq_map (r i)
  set N := ∏ i ∈ Finset.range p.natDegree, Ni i
  have hN : 0 < N := Finset.prod_pos fun i _ => hNi i
  set pB := p.map (algebraMap Rθ (BaseField g))
  have hpB : pB.Monic := hpm.map _
  have hpBdeg : pB.natDegree = p.natDegree := hpm.natDegree_map _
  have hroot : pB.eval₂ (RingHom.id _) x = 0 := by
    rw [Polynomial.eval₂_map]
    simpa using hp
  set q' := pB.scaleRoots (N : BaseField g)
  have hq'root : q'.eval₂ (RingHom.id _) ((N : BaseField g) * x) = 0 := by
    simpa using Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id _) (s := (N : BaseField g)) hroot
  have hq'm : q'.Monic := (Polynomial.monic_scaleRoots_iff _).mpr hpB
  have hlift : q' ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, hpBdeg]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨K, hK⟩ : Ni i ∣ N := Finset.dvd_prod_of_mem Ni (Finset.mem_range.mpr hi)
      obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      refine ⟨(N : MvPolynomial (Characteristic g M) ℤ) ^ k * ((K : MvPolynomial _ ℤ) * zi i), ?_⟩
      have hc : pB.coeff i = ((p.coeff i : Rθ) : BaseField g) := (Polynomial.coeff_map _ _).trans rfl
      simp only [hk, map_mul, map_pow, map_natCast, hφ, hzi, hr, pow_succ, hc, hK, Nat.cast_mul]
      ring
    · refine ⟨1, ?_⟩
      rw [map_one, Nat.sub_self, pow_zero, mul_one, ← hpBdeg]
      exact hpB.coeff_natDegree.symm
    · refine ⟨0, ?_⟩
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  obtain ⟨q, hqmap, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hq'm
  refine ⟨N, hN, q, hqm, ?_⟩
  rw [← hq'root, ← hqmap, Polynomial.eval₂_map, RingHom.id_comp]

private theorem adjoin_thetaField_le {M : ℕ} :
    Algebra.adjoin ℚ (Set.range (thetaField (g := g) M)) ≤ modularSub g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨thetaNull M a, thetaNull_mem_modularRing M a, rfl⟩)

private theorem algebraMap_mem_adjoin_thetaField {M : ℕ} {r : BaseRing g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M))) :
    algebraMap (BaseRing g) (BaseField g) r ∈ Algebra.adjoin ℚ (Set.range (thetaField (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (BaseRing g) (BaseField g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem modularSub_subset {M : ℕ} {s : Finset (BaseRing g)}
    (hs : (modularRing g M : Set (BaseRing g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M))) (s : Set (BaseRing g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (thetaField (g := g) M))) (BaseField g))
    (hN : ∀ F ∈ s, algebraMap (BaseRing g) (BaseField g) F ∈ N) {y : BaseField g}
    (hy : y ∈ modularSub g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, algebraMap_mem_adjoin_thetaField a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem isIntegral_of_mem_modularSub {M : ℕ} (hfin : ModularFinite g M) {x : BaseField g}
    (hx : x ∈ modularSub g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (thetaField (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set Rθ := Algebra.adjoin ℚ (Set.range (thetaField (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (BaseRing g) (BaseField g)
  set N : Submodule Rθ (BaseField g) := Submodule.span Rθ (f '' (s : Set (BaseRing g)))
  have hsub₁ : ∀ y ∈ modularSub g M, y ∈ N := fun y hy =>
    modularSub_subset hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have hsub₂ : ∀ y ∈ N, y ∈ modularSub g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (adjoin_thetaField_le a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (hsub₂ n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem isIntegral_of_isIntegralElem {M : ℕ} (hfin : ModularFinite g M) {R : Type*}
    [CommRing R] (f : R →+* BaseField g) (hf : ∀ r, f r ∈ modularSub g M) {x : BaseField g}
    (hx : f.IsIntegralElem x) :
    IsIntegral (Algebra.adjoin ℚ (Set.range (thetaField (g := g) M))) x := by
  set Rθ := Algebra.adjoin ℚ (Set.range (thetaField (g := g) M))
  set C := integralClosure Rθ (BaseField g)
  have hC : ∀ r, f r ∈ C := fun r => isIntegral_of_mem_modularSub hfin (hf r)
  let f' : R →+* C := f.codRestrict C hC
  obtain ⟨p, hpm, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f', hpm.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem ringHom_C_rat_eq {τ K : Type*} [Semiring K] (f₁ f₂ : MvPolynomial τ ℚ →+* K) (r : ℚ) :
    f₁ (C r) = f₂ (C r) :=
  RingHom.congr_fun (RingHom.ext_rat (f₁.comp C) (f₂.comp C)) r

private theorem exists_normalisation (hN : Ring.GradedNormalisation) {σ : Type} [Fintype σ]
    {w : σ → ℕ} {v : σ → BaseRing g} (hv : ∀ s, IsFormOfDegree (w s) (v s)) :
    ∃ (η : Type) (_ : Fintype η) (wt : η → ℕ) (Y : η → BaseField g),
      IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range
        (Sum.elim (fun s => algebraMap (BaseRing g) (BaseField g) (v s)) Y))) ∧
      (∀ y, IsFractionOfDegree (wt y) (Y y)) ∧
      (∀ y, ∃ P Q : MvPolynomial σ ℚ, aeval v Q ≠ 0 ∧
        Y y = algebraMap (BaseRing g) (BaseField g) (aeval v P) /
          algebraMap (BaseRing g) (BaseField g) (aeval v Q)) ∧
      (∀ y, ((algebraMap (BaseRing g) (BaseField g)).comp (aeval (R := ℚ) v).toRingHom).IsIntegralElem (Y y)) := by
  classical
  set π : MvPolynomial σ ℚ →ₐ[ℚ] BaseRing g := aeval v with hπdef
  set 𝔭 : Ideal (MvPolynomial σ ℚ) := RingHom.ker π with h𝔭def
  have h𝔭 : 𝔭.IsPrime := RingHom.ker_isPrime π
  have hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭 := fun P hP m =>
    RingHom.mem_ker.mpr (aeval_weightedHomogeneousComponent_eq_zero hv (RingHom.mem_ker.mp hP) m)
  obtain ⟨η, hη, wt, J, hJ, hcomap, hJhom, hint, hfrac, hclosed⟩ := hN σ w 𝔭 h𝔭 hhom
  choose P Q hQ hPQ using hfrac
  let ιR : BaseRing g →+* BaseField g := algebraMap (BaseRing g) (BaseField g)
  have hιR : Function.Injective ιR := IsFractionRing.injective (BaseRing g) (BaseField g)
  let πB : MvPolynomial σ ℚ ⧸ 𝔭 →+* BaseField g :=
    Ideal.Quotient.lift 𝔭 (ιR.comp π.toRingHom) fun a ha => by
      simp [RingHom.mem_ker.mp ha]
  have hπB : Function.Injective πB := RingHom.lift_injective_of_ker_le_ideal 𝔭 _ fun a ha =>
    RingHom.mem_ker.mpr ((map_eq_zero_iff ιR hιR).mp (RingHom.mem_ker.mp ha))
  let KB := FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)
  let KA := FractionRing (MvPolynomial (σ ⊕ η) ℚ ⧸ J)
  let lamB : KB →+* BaseField g := IsFractionRing.lift hπB
  have hle : 𝔭 ≤ J.comap (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom := hcomap.ge
  let iBA : MvPolynomial σ ℚ ⧸ 𝔭 →+* MvPolynomial (σ ⊕ η) ℚ ⧸ J :=
    Ideal.quotientMap J (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom hle
  have hiBA : Function.Injective iBA := Ideal.quotientMap_injective' hcomap.le
  let jA : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* KA := algebraMap _ KA
  have hjA : Function.Injective jA := IsFractionRing.injective _ _
  let ιBA : KB →+* KA := IsFractionRing.lift (g := jA.comp iBA) (hjA.comp hiBA)
  let jB : MvPolynomial σ ℚ ⧸ 𝔭 →+* KB := algebraMap _ KB
  let W : σ ⊕ η → KB := Sum.elim (fun s => jB (Ideal.Quotient.mk 𝔭 (X s)))
    (fun y => jB (Ideal.Quotient.mk 𝔭 (P y)) / jB (Ideal.Quotient.mk 𝔭 (Q y)))
  let ψ : MvPolynomial (σ ⊕ η) ℚ →+* KB := eval₂Hom (jB.comp (algebraMap ℚ _)) W
  have hQne : ∀ y, jA (Ideal.Quotient.mk J (rename Sum.inl (Q y))) ≠ 0 := fun y h => hQ y (by
    rw [← hcomap, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff jA hjA).mp h))
  have hψι : ιBA.comp ψ = jA.comp (Ideal.Quotient.mk J) := by
    refine MvPolynomial.ringHom_ext (fun r => ringHom_C_rat_eq _ _ r) (fun i => ?_)
    rcases i with s | y
    · simp [ψ, W, ιBA, jB, IsFractionRing.lift_algebraMap, iBA, Ideal.quotientMap_mk]
    · simp only [RingHom.comp_apply, ψ, coe_eval₂Hom, eval₂_X, W, Sum.elim_inr, map_div₀, ιBA, jB,
        IsFractionRing.lift_algebraMap, iBA, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [div_eq_iff (hQne y), ← map_mul, ← map_mul]
      congr 1
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_sub]
      exact J.neg_mem (hPQ y)
  have hψJ : ∀ G ∈ J, ψ G = 0 := fun G hG => ιBA.injective (by
    rw [map_zero, ← RingHom.comp_apply, hψι, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero])
  let ψ' : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* KB := Ideal.Quotient.lift J ψ hψJ
  have hψ'inj : Function.Injective ψ' := by
    have h : ιBA.comp ψ' = jA := Ideal.Quotient.ringHom_ext (RingHom.ext fun G => by
      simpa [ψ'] using RingHom.congr_fun hψι G)
    exact Function.Injective.of_comp (f := ιBA) (by rw [← RingHom.coe_comp, h]; exact hjA)
  let Φ : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* BaseField g := lamB.comp ψ'
  have hΦinj : Function.Injective Φ := lamB.injective.comp hψ'inj
  let V : σ ⊕ η → BaseField g := fun i => lamB (W i)
  have hΦmk : ∀ G, Φ (Ideal.Quotient.mk J G) = aeval V G := by
    intro G
    have h : lamB.comp ψ = (aeval V).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => ringHom_C_rat_eq _ _ r) (fun i => by simp [ψ, V])
    simpa [Φ, ψ'] using RingHom.congr_fun h G
  have hVJ : ∀ G ∈ J, aeval V G = 0 := fun G hG => by
    rw [← hΦmk, Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
  have hVl : ∀ s, V (Sum.inl s) = ιR (v s) := fun s => by
    simp [V, W, lamB, jB, IsFractionRing.lift_algebraMap, πB, π, ιR]
  have hVr : ∀ y, V (Sum.inr y) = ιR (π (P y)) / ιR (π (Q y)) := fun y => by
    simp [V, W, lamB, jB, map_div₀, IsFractionRing.lift_algebraMap, πB, ιR]
  have hVren : ∀ R : MvPolynomial σ ℚ, aeval V (rename Sum.inl R) = ιR (π R) := fun R => by
    rw [aeval_rename, show V ∘ Sum.inl = fun s => (IsScalarTower.toAlgHom ℚ (BaseRing g) (BaseField g))
      (v s) from funext hVl, ← comp_aeval, AlgHom.comp_apply]
    rfl
  refine ⟨η, hη, wt, fun y => V (Sum.inr y), ?_, ?_, ?_, ?_⟩
  ·
    have hV : Sum.elim (fun s => ιR (v s)) (fun y => V (Sum.inr y)) = V :=
      funext fun i => i.casesOn (fun s => (hVl s).symm) fun _ => rfl
    have hrange : Algebra.adjoin ℚ (Set.range V) = Φ.toRatAlgHom.range := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      ext z
      refine ⟨fun ⟨G, hG⟩ => ⟨Ideal.Quotient.mk J G, (hΦmk G).trans hG⟩, fun ⟨a, ha⟩ => ?_⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, (hΦmk G).symm.trans ha⟩
    rw [hV, hrange]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective Φ.toRatAlgHom hΦinj).toRingEquiv
  ·
    intro y
    obtain ⟨e, he⟩ : ∃ e, π (weightedHomogeneousComponent w e (Q y)) ≠ 0 := by
      by_contra! h
      apply hQ y
      rw [RingHom.mem_ker, ← sum_weightedHomogeneousComponent_image w (Q y), map_sum]
      exact Finset.sum_eq_zero fun k _ => h k
    have hcomp := hJhom _ (hPQ y) (wt y + e)
    rw [map_sub, show wt y + e = Sum.elim w wt (Sum.inr y) + e from rfl,
      weightedHomogeneousComponent_X_mul, weightedHomogeneousComponent_rename_inl,
      weightedHomogeneousComponent_rename_inl] at hcomp
    have h0 := hVJ _ hcomp
    rw [map_sub, map_mul, aeval_X, hVren, hVren, sub_eq_zero] at h0
    exact ⟨e, π (weightedHomogeneousComponent w (wt y + e) (P y)),
      π (weightedHomogeneousComponent w e (Q y)), he,
      isFormOfDegree_aeval_rat hv (weightedHomogeneousComponent_isWeightedHomogeneous _ _),
      isFormOfDegree_aeval_rat hv (weightedHomogeneousComponent_isWeightedHomogeneous _ _), h0⟩
  ·
    intro y
    exact ⟨P y, Q y, fun h => hQ y (RingHom.mem_ker.mpr h), hVr y⟩
  ·
    intro y
    obtain ⟨q, hqm, hq⟩ := hint y
    refine ⟨q, hqm, ?_⟩
    have h := hVJ _ hq
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
    have hcomp : ((aeval (R := ℚ) V : MvPolynomial (σ ⊕ η) ℚ →ₐ[ℚ] BaseField g) :
        MvPolynomial (σ ⊕ η) ℚ →+* BaseField g).comp
        (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom = ιR.comp π.toRingHom :=
      RingHom.ext fun R => by simpa using hVren R
    rw [hcomp, RingHom.coe_coe, aeval_X] at h
    exact h

private theorem mem_of_natCast_mul_mem {S : Subalgebra ℚ (BaseField g)} {x : BaseField g} {n : ℕ}
    (hn : 0 < n) (h : (n : BaseField g) * x ∈ S) : x ∈ S := by
  have hn' : (n : BaseField g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (BaseField g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem levelRoot_isIntegralElem (M : ℕ) :
    ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (BaseField g)) (thetaField M))
        (algebraMap ℂ (BaseField g) (levelRoot M)) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, ?_⟩
    simp [levelRoot]
  · have hk : 8 * M ^ 2 ≠ 0 := by positivity
    refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hk, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hk).pow_eq_one
    push_cast at h
    simp [levelRoot, ← map_pow, h]

theorem exists_thetaPresentation (hN : Ring.GradedNormalisation) {M : ℕ} (hfin : ModularFinite g M)
    (hgr : ModularGraded g M) : Nonempty (ThetaPresentation g M) := by
  classical
  obtain ⟨s, hs⟩ := id hfin
  have hpieces : ∀ f : s, ∃ (D : ℕ) (G : ℕ → BaseRing g),
      (∀ d, G d ∈ modularRing g M ∧ IsFormOfDegree d (G d)) ∧ (f : BaseRing g) = ∑ d ∈ Finset.range D, G d :=
    fun f => hgr f (by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span f.2)
  choose D G hG hfG using hpieces
  set ιR : BaseRing g →+* BaseField g := algebraMap (BaseRing g) (BaseField g)
  let v : Characteristic g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → BaseRing g :=
    Sum.elim (thetaNull M) (Sum.elim (fun p => G p.1 p.2) fun _ => algebraMap ℂ (BaseRing g) (levelRoot M))
  let w : Characteristic g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → ℕ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0)
  have hv : ∀ i, IsFormOfDegree (w i) (v i) := by
    rintro (a | p | _)
    exacts [isFormOfDegree_thetaNull M a, (hG p.1 p.2).2, isFormOfDegree_algebraMap _]
  have hvR : ∀ i, v i ∈ modularRing g M := by
    rintro (a | p | _)
    exacts [thetaNull_mem_modularRing M a, (hG p.1 p.2).1, levelRoot_mem_modularRing M]
  have haevalR : ∀ r : MvPolynomial _ ℚ, aeval v r ∈ modularRing g M := fun r =>
    Algebra.adjoin_le (Set.range_subset_iff.mpr hvR)
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨r, rfl⟩)
  have hsub : ∀ F ∈ modularRing g M, ιR F ∈ modularSub g M := fun F hF =>
    Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩
  obtain ⟨η', hη', wt', Y, hclosed, hYfrac, hYquot, hYint⟩ := exists_normalisation hN hv
  choose nE hnE0 hnEint using fun p : Σ f : s, Fin (D f) =>
    exists_nat_mul_isIntegralElem (isIntegral_of_mem_modularSub hfin (hsub _ (hG p.1 p.2).1))
  choose nY hnY0 hnYint using fun y => exists_nat_mul_isIntegralElem
    (isIntegral_of_isIntegralElem hfin (ιR.comp (aeval (R := ℚ) v).toRingHom)
      (fun r => hsub _ (haevalR r)) (hYint y))
  let gen : ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η' → BaseField g :=
    Sum.elim (Sum.elim (fun p => (nE p : BaseField g) * ιR (G p.1 p.2))
      fun _ => algebraMap ℂ (BaseField g) (levelRoot M)) fun y => (nY y : BaseField g) * Y y
  have hroot : algebraMap ℂ (BaseField g) (levelRoot M) = ιR (algebraMap ℂ (BaseRing g) (levelRoot M)) :=
    IsScalarTower.algebraMap_apply ℂ (BaseRing g) (BaseField g) _
  have hadjoin : Algebra.adjoin ℚ (Set.range (Sum.elim (thetaField M) gen)) =
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun i => ιR (v i)) Y)) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro (a | (p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inl a), rfl⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inr ())), hroot.symm⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr y, rfl⟩)
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro ((a | p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
      · exact mem_of_natCast_mul_mem (hnE0 p)
          (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inr ())), hroot⟩
      · exact mem_of_natCast_mul_mem (hnY0 y) (Algebra.subset_adjoin ⟨Sum.inr (Sum.inr y), rfl⟩)
  refine ⟨{
    η := ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η'
    fη := inferInstance
    dη := inferInstance
    wt := Sum.elim (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0) wt'
    gen := gen
    root := Sum.inl (Sum.inr ())
    gen_root := rfl
    wt_root := rfl
    isFraction := ?_
    mem_field := ?_
    integral := ?_
    le_adjoin := ?_
    normal := ?_ }⟩
  · rintro ((p | _) | y)
    · have h := (isFractionOfDegree_algebraMap (hG p.1 p.2).2).intCast_mul (nE p : ℤ)
      rwa [Int.cast_natCast] at h
    · show IsFractionOfDegree 0 (algebraMap ℂ (BaseField g) (levelRoot M))
      rw [hroot]
      exact isFractionOfDegree_algebraMap (isFormOfDegree_algebraMap _)
    · have h := (hYfrac y).intCast_mul (nY y : ℤ)
      rwa [Int.cast_natCast] at h
  · rintro ((p | _) | y)
    · exact mul_mem (natCast_mem _ _) (modularSub_le_modularField g M (hsub _ (hG p.1 p.2).1))
    · show algebraMap ℂ (BaseField g) (levelRoot M) ∈ modularField g M
      rw [hroot]
      exact modularSub_le_modularField g M (hsub _ (levelRoot_mem_modularRing M))
    · obtain ⟨P, Q, -, hPQ⟩ := hYquot y
      refine mul_mem (natCast_mem _ _) ?_
      rw [hPQ]
      exact div_mem (modularSub_le_modularField g M (hsub _ (haevalR P)))
        (modularSub_le_modularField g M (hsub _ (haevalR Q)))
  · rintro ((p | _) | y)
    exacts [hnEint p, levelRoot_isIntegralElem M, hnYint y]
  · intro y hy
    have hRT : Algebra.adjoin ℚ (Set.range (thetaField (g := g) M)) ≤
        Algebra.adjoin ℚ (Set.range (Sum.elim (thetaField M) gen)) :=
      Algebra.adjoin_mono (by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl b, rfl⟩)
    let N : Submodule (Algebra.adjoin ℚ (Set.range (thetaField (g := g) M))) (BaseField g) :=
      { carrier := Algebra.adjoin ℚ (Set.range (Sum.elim (thetaField M) gen))
        add_mem' := add_mem
        zero_mem' := zero_mem _
        smul_mem' := fun c _ hx => mul_mem (hRT c.2) hx }
    refine modularSub_subset hs N (fun f hf => ?_) hy
    show ιR f ∈ Algebra.adjoin ℚ _
    rw [show f = ((⟨f, hf⟩ : s) : BaseRing g) from rfl, hfG, map_sum, Finset.sum_range]
    exact sum_mem fun d _ => mem_of_natCast_mul_mem (hnE0 ⟨⟨f, hf⟩, d⟩)
      (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl ⟨⟨f, hf⟩, d⟩)), rfl⟩)
  · rw [hadjoin]
    exact hclosed

end AbcNumberFields.ThetaHeights
