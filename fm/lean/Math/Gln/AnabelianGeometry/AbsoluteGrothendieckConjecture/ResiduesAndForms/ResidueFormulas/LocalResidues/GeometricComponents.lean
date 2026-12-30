import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.GeometricComponentStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.RelativeAlgebraicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.GeometricComponentExistence

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

section Core

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (F : IntermediateField k Ω) {n : ℕ}

def r3_geo_co {ι : Type} (e : Module.Basis ι k F) (s : ι) (P : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) k :=
  ∑ m ∈ P.support, monomial m (e.repr (P.coeff m) s)

theorem r3_geo_co_coeff {ι : Type} (e : Module.Basis ι k F) (s : ι) (P : MvPolynomial (Fin n) F)
    (m : Fin n →₀ ℕ) : (r3_geo_co F e s P).coeff m = e.repr (P.coeff m) s := by
  classical
  rw [r3_geo_co, CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hm, map_zero, Finsupp.zero_apply]

open scoped Classical in
def r3_geo_idx {ι : Type} (e : Module.Basis ι k F) (P : MvPolynomial (Fin n) F) : Finset ι :=
  P.support.biUnion fun m => (e.repr (P.coeff m)).support

theorem r3_geo_decomp {ι : Type} (e : Module.Basis ι k F) (P : MvPolynomial (Fin n) F)
    (T : Finset ι) (hT : r3_geo_idx F e P ⊆ T) :
    P = ∑ s ∈ T, C (e s) * map (algebraMap k F) (r3_geo_co F e s P) := by
  classical
  ext m
  rw [CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_map, r3_geo_co_coeff]
  have h1 : (e.repr (P.coeff m)).support ⊆ T := by
    intro s hs
    by_cases hm : m ∈ P.support
    · exact hT (by rw [r3_geo_idx]; exact Finset.mem_biUnion.mpr ⟨m, hm, hs⟩)
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hm, map_zero] at hs
      simp at hs
  conv_lhs => rw [← e.linearCombination_repr (P.coeff m)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h1 _ (by simp)]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Algebra.smul_def, mul_comm]

end Core

section Core2

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (F : IntermediateField k Ω) {n : ℕ}

abbrev r3_geo_S (I : Ideal (MvPolynomial (Fin n) k)) : Ideal (MvPolynomial (Fin n) F) :=
  Ideal.map (map (algebraMap k F)) I

theorem r3_geo_eval_decomp {ι : Type} {B : Type} [CommRing B] (f : F →+* B) (x : Fin n → B)
    (e : Module.Basis ι k F) (R : MvPolynomial (Fin n) F) (T : Finset ι)
    (hT : r3_geo_idx F e R ⊆ T) :
    eval₂ f x R = ∑ s ∈ T, f (e s) * eval₂ (f.comp (algebraMap k F)) x (r3_geo_co F e s R) := by
  conv_lhs => rw [r3_geo_decomp F e R T hT]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map]

theorem r3_geo_coord_zero {ι : Type} (e : Module.Basis ι k F) (R : MvPolynomial (Fin n) F)
    (x : Fin n → k) (s : ι)
    (h : eval₂ (RingHom.id F) (fun i => algebraMap k F (x i)) R = 0) :
    eval x (r3_geo_co F e s R) = 0 := by
  classical
  set T := insert s (r3_geo_idx F e R)
  rw [r3_geo_eval_decomp F (RingHom.id F) _ e R T (Finset.subset_insert _ _)] at h
  have h' : ∑ t ∈ T, eval x (r3_geo_co F e t R) • e t = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [RingHom.id_apply, Algebra.smul_def, mul_comm, RingHom.id_comp]
    congr 1
    rw [MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
    rfl
  exact linearIndependent_iff'.mp e.linearIndependent T _ h' s (Finset.mem_insert_self _ _)

theorem r3_geo_prime [IsAlgClosed k] (I : Ideal (MvPolynomial (Fin n) k)) [hI : I.IsPrime]
    (hS : r3_geo_S F I ≠ ⊤) : (r3_geo_S F I).IsPrime := by
  classical
  refine ⟨hS, ?_⟩
  intro P Q hPQ
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hP, hQ⟩ := hcon
  let e := Module.Basis.ofVectorSpace k F
  have hco : ∀ R : MvPolynomial (Fin n) F, R ∉ r3_geo_S F I → ∃ s, r3_geo_co F e s R ∉ I := by
    intro R hR
    by_contra h'
    push Not at h'
    apply hR
    rw [r3_geo_decomp F e R _ le_rfl]
    exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h' s))
  obtain ⟨s, hs⟩ := hco P hP
  obtain ⟨t, ht⟩ := hco Q hQ
  have hst : r3_geo_co F e s P * r3_geo_co F e t Q ∉ I :=
    fun h => (hI.mem_or_mem h).elim hs ht
  rw [← hI.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := k) I] at hst
  simp only [mem_vanishingIdeal_iff, not_forall] at hst
  obtain ⟨z, hz, hne⟩ := hst
  rw [map_mul] at hne
  let ev : MvPolynomial (Fin n) F →+* F :=
    eval₂Hom (RingHom.id F) (fun i => algebraMap k F (z i))
  have hker : r3_geo_S F I ≤ RingHom.ker ev := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, RingHom.mem_ker]
    show eval₂ (RingHom.id F) _ (map (algebraMap k F) g) = 0
    rw [eval₂_map, RingHom.id_comp,
      show (fun i => algebraMap k F (z i)) = (algebraMap k F) ∘ z from rfl]
    rw [show eval₂ (algebraMap k F) ((algebraMap k F) ∘ z) g = algebraMap k F (eval z g) by
      rw [MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]]
    have := hz g hg
    rw [aeval_def, Algebra.algebraMap_self] at this
    rw [MvPolynomial.eval, coe_eval₂Hom, this, map_zero]
  have h0 : ev (P * Q) = 0 := hker hPQ
  rw [map_mul, mul_eq_zero] at h0
  have ha : aeval z (r3_geo_co F e s P) = 0 ∨ aeval z (r3_geo_co F e t Q) = 0 := by
    rcases h0 with h0 | h0
    · left
      have := r3_geo_coord_zero F e P z s h0
      rwa [aeval_def, Algebra.algebraMap_self]
    · right
      have := r3_geo_coord_zero F e Q z t h0
      rwa [aeval_def, Algebra.algebraMap_self]
  rcases ha with ha | ha <;> simp [ha] at hne

end Core2

section Core3

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (F : IntermediateField k Ω) {n : ℕ}

theorem r3_geo_evalX {A : Type} [CommRing A] (f : A →+* Ω) (v : Fin n → Ω) (b : Fin n) :
    (eval₂Hom f v).comp (Polynomial.eval₂RingHom C (X b)) = Polynomial.eval₂RingHom f (v b) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp
  · simp

theorem r3_geo_core [IsAlgClosed k] (v : Fin n → Ω) (b : Fin n)
    (halg : ∀ j, ∃ R : Polynomial (Polynomial k), R ≠ 0 ∧
      (R.map (Polynomial.eval₂RingHom (algebraMap k Ω) (v b))).eval (v j) = 0)
    (htr : Transcendental F (v b)) (P : MvPolynomial (Fin n) F)
    (hP : eval₂ (algebraMap F Ω) v P = 0) :
    P ∈ r3_geo_S F (RingHom.ker (eval₂Hom (algebraMap k Ω) v)) := by
  classical
  set I := RingHom.ker (eval₂Hom (algebraMap k Ω) v) with hIdef
  set S := r3_geo_S F I with hSdef
  have hSker : S ≤ RingHom.ker (eval₂Hom (algebraMap F Ω) v) := by
    rw [hSdef, Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map,
      ← IsScalarTower.algebraMap_eq]
    exact hg
  have hSne : S ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial (Fin n) F) ∈ RingHom.ker (eval₂Hom (algebraMap F Ω) v) :=
      hSker (h ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have : I.IsPrime := RingHom.ker_isPrime _
  have : S.IsPrime := r3_geo_prime F I hSne
  let _ : Algebra (Polynomial F) (MvPolynomial (Fin n) F ⧸ S) :=
    ((Ideal.Quotient.mk S).comp (Polynomial.eval₂RingHom C (X b))).toAlgebra
  have hAM : ∀ c : Polynomial F, algebraMap (Polynomial F) (MvPolynomial (Fin n) F ⧸ S) c =
      Ideal.Quotient.mk S (Polynomial.eval₂RingHom C (X b) c) := fun _ => rfl
  let ψ : (MvPolynomial (Fin n) F ⧸ S) →+* Ω :=
    Ideal.Quotient.lift S (eval₂Hom (algebraMap F Ω) v) (fun a ha => RingHom.mem_ker.mp (hSker ha))
  have hX : ∀ j, IsAlgebraic (Polynomial F) (Ideal.Quotient.mk S (X j)) := by
    intro j
    obtain ⟨R, hR0, hR⟩ := halg j
    refine ⟨R.map (Polynomial.mapRingHom (algebraMap k F)),
      (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (algebraMap k F).injective)).mpr hR0,
      ?_⟩
    set Ψ : MvPolynomial (Fin n) k := R.eval₂ (Polynomial.eval₂RingHom C (X b)) (X j) with hΨ
    have hΨI : Ψ ∈ I := by
      rw [RingHom.mem_ker, hΨ, Polynomial.hom_eval₂, r3_geo_evalX, coe_eval₂Hom, eval₂_X,
        ← Polynomial.eval_map]
      exact hR
    have hΨS : map (algebraMap k F) Ψ ∈ S := Ideal.mem_map_of_mem _ hΨI
    have key : (algebraMap (Polynomial F) (MvPolynomial (Fin n) F ⧸ S)).comp
        (Polynomial.mapRingHom (algebraMap k F)) =
        ((Ideal.Quotient.mk S).comp (map (algebraMap k F))).comp
          (Polynomial.eval₂RingHom C (X b)) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp [hAM]
      · simp [hAM]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, key]
    rw [show Ideal.Quotient.mk S (X j) =
      ((Ideal.Quotient.mk S).comp (map (algebraMap k F))) (X j) by simp]
    rw [← Polynomial.hom_eval₂, ← hΨ, RingHom.comp_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hΨS
  have hgen : ∀ R : MvPolynomial (Fin n) F, IsAlgebraic (Polynomial F) (Ideal.Quotient.mk S R) := by
    intro R
    change Ideal.Quotient.mk S R ∈ Subalgebra.algebraicClosure (Polynomial F) _
    induction R using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk S (C a) =
          algebraMap (Polynomial F) (MvPolynomial (Fin n) F ⧸ S) (Polynomial.C a) := by
        rw [hAM]; simp
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul]; exact mul_mem hp (hX j)
  by_contra hPS
  have hx0 : Ideal.Quotient.mk S P ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hxm : Ideal.Quotient.mk S P ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker]
    show Ideal.Quotient.lift S _ _ (Ideal.Quotient.mk S P) = 0
    rw [Ideal.Quotient.lift_mk]
    exact hP
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.comap_ne_bot_of_algebraic_mem hx0 hxm (hgen P))
  rw [Ideal.mem_comap, RingHom.mem_ker, hAM] at hc
  apply htr
  refine ⟨c, hc0, ?_⟩
  have e1 : ψ (Ideal.Quotient.mk S (Polynomial.eval₂RingHom C (X b) c)) =
      Polynomial.eval₂RingHom (algebraMap F Ω) (v b) c := by
    rw [← r3_geo_evalX]
    rfl
  rw [Polynomial.aeval_def, ← Polynomial.coe_eval₂RingHom, ← e1]
  exact hc

end Core3

section Core4

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (F : IntermediateField k Ω) {n : ℕ}

theorem r3_geo_S_le (I : Ideal (MvPolynomial (Fin n) k)) (w : Fin n → Ω)
    (hI : I ≤ RingHom.ker (eval₂Hom (algebraMap k Ω) w)) :
    r3_geo_S F I ≤ RingHom.ker (eval₂Hom (algebraMap F Ω) w) := by
  rw [Ideal.map_le_iff_le_comap]
  intro g hg
  rw [Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map, ← IsScalarTower.algebraMap_eq]
  exact hI hg

theorem r3_geo_same [IsAlgClosed k] (v v' : Fin n → Ω) (b b' : Fin n)
    (halg : ∀ j, ∃ R : Polynomial (Polynomial k), R ≠ 0 ∧
      (R.map (Polynomial.eval₂RingHom (algebraMap k Ω) (v b))).eval (v j) = 0)
    (htr : Transcendental F (v b))
    (halg' : ∀ j, ∃ R : Polynomial (Polynomial k), R ≠ 0 ∧
      (R.map (Polynomial.eval₂RingHom (algebraMap k Ω) (v' b'))).eval (v' j) = 0)
    (htr' : Transcendental F (v' b')) (hs : sameVanishingIdeal k v v') : sameVanishingIdeal F v v' := by
  have hker : RingHom.ker (eval₂Hom (algebraMap k Ω) v) =
      RingHom.ker (eval₂Hom (algebraMap k Ω) v') := by
    ext g
    rw [RingHom.mem_ker, RingHom.mem_ker, coe_eval₂Hom, coe_eval₂Hom]
    exact hs g
  intro P
  constructor
  · intro hP
    have h1 := r3_geo_core F v b halg htr P hP
    rw [hker] at h1
    exact RingHom.mem_ker.mp (r3_geo_S_le F _ v' le_rfl h1)
  · intro hP
    have h1 := r3_geo_core F v' b' halg' htr' P hP
    rw [← hker] at h1
    exact RingHom.mem_ker.mp (r3_geo_S_le F _ v le_rfl h1)

theorem r3_geo_transc (v θ : Fin n → Ω) (a b : Fin n)
    (halg : ∀ j, ∃ R : Polynomial (Polynomial k), R ≠ 0 ∧
      (R.map (Polynomial.eval₂RingHom (algebraMap k Ω) (v b))).eval (v j) = 0)
    (hbk : Transcendental k (v b)) (hθ : ∀ l, l ≠ a → θ l ∈ F) (hsum : ∑ j, θ j * v j = 0)
    (hva : v a ≠ 0) (hθa : Transcendental F (θ a)) : Transcendental F (v b) := by
  classical
  intro hb
  set E := algebraicClosure F Ω with hE
  have hbE : v b ∈ E := mem_algebraicClosure_iff.mpr hb
  have hkinj : Function.Injective (Polynomial.eval₂RingHom (algebraMap k Ω) (v b)) := by
    have := (transcendental_iff_injective).mp hbk
    intro p q hpq
    apply this
    simpa [Polynomial.aeval_def] using hpq
  have hvE : ∀ j, v j ∈ E := by
    intro j
    obtain ⟨R, hR0, hR⟩ := halg j
    let φ : Polynomial k →+* E := Polynomial.eval₂RingHom (algebraMap k E) ⟨v b, hbE⟩
    have hφ : (algebraMap E Ω).comp φ = Polynomial.eval₂RingHom (algebraMap k Ω) (v b) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp [φ]
        try rfl
      · simp [φ]
        try rfl
    have hφinj : Function.Injective φ := by
      intro p q hpq
      apply hkinj
      rw [← hφ, RingHom.comp_apply, RingHom.comp_apply, hpq]
    have halgE : IsAlgebraic E (v j) := by
      refine ⟨R.map φ, (Polynomial.map_ne_zero_iff hφinj).mpr hR0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ, ← Polynomial.eval_map]
      exact hR
    exact mem_algebraicClosure_iff.mpr (halgE.restrictScalars F)
  have hθE : ∀ l, l ≠ a → θ l ∈ E := by
    intro l hl
    have : IsAlgebraic F (algebraMap F Ω ⟨θ l, hθ l hl⟩) := isAlgebraic_algebraMap _
    exact mem_algebraicClosure_iff.mpr this
  have hprod : θ a * v a = -∑ j ∈ Finset.univ.erase a, θ j * v j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hpE : θ a * v a ∈ E := by
    rw [hprod]
    refine E.neg_mem (sum_mem fun j hj => E.mul_mem (hθE j (Finset.ne_of_mem_erase hj)) (hvE j))
  have hθaE : θ a ∈ E := by
    have : θ a = θ a * v a * (v a)⁻¹ := by field_simp
    rw [this]
    exact E.mul_mem hpE (E.inv_mem (hvE a))
  exact hθa (mem_algebraicClosure_iff.mp hθaE)

end Core4

theorem r3_geo_pt (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k) (a : Fin (d + 1)) (y : Y) :
    ∃ b, (∀ j, ∃ R : Polynomial (Polynomial k), R ≠ 0 ∧
      (R.map (Polynomial.eval₂RingHom (algebraMap k Ω) (algebraMap HH Ω (u y b)))).eval
        (algebraMap HH Ω (u y j)) = 0) ∧
      Transcendental (omitVarAlgClosure K d HH Ω k a) (algebraMap HH Ω (u y b)) := by
  classical
  have := hk
  obtain ⟨b, hb⟩ := D'0_ne h y
  have htrK := ge_transc h y b hb
  set v : Fin (d + 1) → Ω := fun j => algebraMap HH Ω (u y j) with hv
  have hcomp : (Polynomial.eval₂RingHom (algebraMap k Ω) (v b)).comp
      (Polynomial.mapRingHom (algebraMap K k)) =
      (algebraMap HH Ω).comp (Polynomial.eval₂RingHom (extensionConstHom K d HH) (u y b)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [hv, ← IsScalarTower.algebraMap_apply, hKΩ, hKH]
    · simp [hv]
  have halg : ∀ j, ∃ R : Polynomial (Polynomial k), R ≠ 0 ∧
      (R.map (Polynomial.eval₂RingHom (algebraMap k Ω) (v b))).eval (v j) = 0 := by
    intro j
    obtain ⟨R, hR0, hR⟩ := curveAndResidues_lemma4 hK h y (u y b) (u_mem_F y b) htrK (u y j)
      (u_mem_F y j)
    refine ⟨R.map (Polynomial.mapRingHom (algebraMap K k)),
      (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (algebraMap K k).injective)).mpr hR0,
      ?_⟩
    rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, Polynomial.eval_map,
      show v j = algebraMap HH Ω (u y j) from rfl, Polynomial.eval₂_hom, hR, map_zero]
  have hbk : Transcendental k (v b) := by
    have hK' : Transcendental K (v b) := by
      rintro ⟨p, hp, h0⟩
      have e : Polynomial.aeval (v b) p =
          algebraMap HH Ω (p.eval₂ (extensionConstHom K d HH) (u y b)) := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        ext c
        simp only [RingHom.coe_comp, Function.comp_apply, hKΩ, hKH]
      rw [e] at h0
      exact htrK p hp ((map_eq_zero_iff _ (algebraMap HH Ω).injective).mp h0)
    exact (Algebra.IsAlgebraic.transcendental_iff K k).mp hK'
  refine ⟨b, halg, ?_⟩
  refine r3_geo_transc (omitVarAlgClosure K d HH Ω k a) v (fun j => algebraMap HH Ω (extensionVar K d HH j)) a b
    halg hbk (fun l hl => var_mem_omitVarAlgClosure K d HH Ω k a l hl) ?_ ?_
    (transcendental_var_omitVarAlgClosure K d HH hKH Ω hKΩ k hk a)
  · have e := congrArg (algebraMap HH Ω) (h.2.2.2.2.2.2.2.2.2.2 y)
    simpa only [map_sum, map_mul, map_zero] using e
  · exact (map_ne_zero _).mpr (h.2.2.2.1 y a)

theorem r3_geo_thm : sameComponentBaseChange := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h _ hKH Ω _ _ _ _ hKΩ k _ _ _ _ _ hk a y y' hs
  obtain ⟨b, halg, htr⟩ := r3_geo_pt K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk a y
  obtain ⟨b', halg', htr'⟩ := r3_geo_pt K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk a y'
  exact r3_geo_same (omitVarAlgClosure K d HH Ω k a) _ _ b b' halg htr halg' htr' hs

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
