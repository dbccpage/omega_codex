import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ApproximationGalois
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
open Filter IntermediateField Module Polynomial

namespace Genus

section poles
variable (κ : Type) {F : Type} [Field κ] [Field F] [Algebra κ F]

def PolesAmong (u f : F) : Prop :=
  ∀ V : ValuationSubring F, (∀ c, algebraMap κ F c ∈ V) → u ∈ V → f ∈ V

def PoleBound (m : ℕ) (u f : F) : Prop := PolesAmong κ u f ∧ PolesAmong κ u⁻¹ (f / u ^ m)

variable {κ} {Ω : Type} [Field Ω] [Algebra κ Ω]

theorem polesAmong_map (e : F →ₐ[κ] Ω) (u f : F) : PolesAmong κ (e u) (e f) ↔ PolesAmong κ u f := by
  refine ⟨fun h V hV hu => ?_, fun h V hV => h (V.comap (e : F →+* Ω)) fun c => by simpa using hV c⟩
  obtain ⟨W, hW, hlocal⟩ := IsLocalRing.exists_factor_valuationRing ((e : F →+* Ω).comp V.subtype)
  have hf := h W (fun c => by simpa using hW ⟨_, hV c⟩) (hW ⟨u, hu⟩)
  by_contra hn
  have h0 : f ≠ 0 := fun h0 => hn (h0 ▸ V.zero_mem)
  obtain ⟨g, hg⟩ := (hlocal.1 ⟨f⁻¹, (V.mem_or_inv_mem f).resolve_left hn⟩ (.of_mul_eq_one ⟨_, hf⟩
    (Subtype.ext (show e f⁻¹ * e f = 1 by simp [h0])))).exists_right_inv
  exact hn ((inv_mul_eq_one₀ h0).1 (congrArg Subtype.val hg) ▸ g.2)

theorem poleBound_map (e : F →ₐ[κ] Ω) (m : ℕ) (u f : F) :
    PoleBound κ m (e u) (e f) ↔ PoleBound κ m u f := by
  simp only [PoleBound, ← polesAmong_map e, map_inv₀, map_div₀, map_pow]

end poles

section riemannRoch
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
variable {κ F : Type} [Field κ] [CharZero κ] [IsAlgClosed κ] [Field F] [Algebra (RatFunc κ) F]
  [FiniteDimensional (RatFunc κ) F] [Algebra κ F] [IsScalarTower κ (RatFunc κ) F]

theorem polesAmong_iff (u f : F) :
    PolesAmong κ u f ↔ ∀ V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ F, 0 ≤ ord V u → 0 ≤ ord V f := by
  simp only [← mem_iff_ord]
  exact ⟨fun h V => h V.1 V.2.1, fun h V hV => (eq_or_ne V ⊤).elim (fun e _ => e ▸ trivial)
    fun e => h ⟨V, hV, e⟩⟩

variable (κ F) in
theorem exists_divisor (m : ℕ) : ∃ D : Dv κ F, deg D = m * finrank (RatFunc κ) F ∧
    ∀ f, f ∈ RiemannRochSubspace₄ D ↔ PoleBound κ m (coordinate κ F) f := by
  have hx : Transcendental κ (coordinate κ F) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc κ) F).injective).2 RatFunc.transcendental_X
  refine ⟨(m : ℤ) • poleDivisor₆ κ (coordinate κ F), ?_, fun f => ?_⟩
  · let e := IsScalarTower.toAlgHom κ (RatFunc κ) F
    have he : e.fieldRange = κ⟮coordinate κ F⟯ := by
      rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, adjoin_map, Set.image_singleton]
      rfl
    rw [deg_smul, ← (finrank_eq_deg_poleDivisor hx).2, ← he]
    congr 2
    exact (Algebra.finrank_eq_of_equiv_equiv (R₁ := e.fieldRange)
      (algebraMap (RatFunc κ) F).rangeRestrictFieldEquiv (.refl F) rfl).symm
  obtain rfl | hf := eq_or_ne f 0
  · simp [PoleBound, PolesAmong]
  simp only [mem_riemannRochSpace_iff₆, hf, false_or, PoleBound, polesAmong_iff, ← forall_and]
  refine forall_congr' fun V => ?_
  rw [ord_inv, ord_div V hf (pow_ne_zero _ (ne_zero_of_transcendental₃ hx)), ord_pow, Finsupp.smul_apply, poleDivisor_apply₄]
  obtain h | h | h := lt_trichotomy (ord V (coordinate κ F)) 0
  · simp [h.le, h.not_ge]
  · simp [h]
  · simp [h.le, h.not_ge]

variable (κ F) in
theorem exists_independent (m : ℕ) : ∃ (r : ℕ) (f : Fin r → F), LinearIndependent κ f ∧
    (∀ j, PoleBound κ m (coordinate κ F) (f j)) ∧ m * finrank (RatFunc κ) F < r + gen κ F := by
  obtain ⟨D, hdeg, hD⟩ := exists_divisor κ F m
  have := riemannRochSpace_finiteDimensional D
  have h := (rr D).2.2.1
  refine ⟨_, _, (finBasis κ (RiemannRochSubspace₄ D)).linearIndependent.map' _ (RiemannRochSubspace₄ D).ker_subtype,
    fun j => (hD _).1 (Subtype.prop _), ?_⟩
  rw [dim_eq_finrank_riemannRochSpace, hdeg, ← Nat.cast_mul] at h
  omega

theorem add_genus_le {m r : ℕ} {f : Fin r → F} (hf : LinearIndependent κ f)
    (hm : ∀ j, PoleBound κ m (coordinate κ F) (f j)) (hr : m * finrank (RatFunc κ) F + 2 < 2 * r) :
    r + gen κ F ≤ m * finrank (RatFunc κ) F + 1 := by
  obtain ⟨D, hdeg, hD⟩ := exists_divisor κ F m
  have := riemannRochSpace_finiteDimensional D
  have h := (rr D).2.2.1
  have clifford := cliffordInequality_holds₃ D
  have hle := (LinearIndependent.of_comp (v := fun j => (⟨f j, (hD _).2 (hm j)⟩ : RiemannRochSubspace₄ D))
    (RiemannRochSubspace₄ D).subtype hf).fintype_card_le_finrank
  rw [Fintype.card_fin, ← dim_eq_finrank_riemannRochSpace] at hle
  rw [← Nat.cast_mul] at hdeg
  omega

end riemannRoch

variable {κ κ' Ω Ω' : Type} [Field κ] [Field κ'] [Field Ω] [Field Ω'] [Algebra κ Ω] [Algebra κ' Ω']
  [Algebra (RatFunc κ) Ω] [Algebra (RatFunc κ') Ω'] {ι : Ω →+* Ultrapower Ω'}
  {ψ : κ →+* Ultrapower κ'} (h : Extends ι ψ)
include h

theorem eventually_polesAmong {u f : Ω} {u' f' : ℕ → Ω'} (hu : ι u = germ u') (hf : ι f = germ f')
    (H : PolesAmong κ u f) : ∀ᶠ n in hyperfilter ℕ, PolesAmong κ' (u' n) (f' n) := by
  by_contra hn
  simp only [← Ultrafilter.eventually_not, PolesAmong, not_forall, exists_prop] at hn
  obtain ⟨V, hV⟩ := hn.choice
  obtain ⟨W, hW⟩ := exists_valuationSubring V
  specialize H (W.comap ι) fun c => by
    rw [ValuationSubring.mem_comap, h.map_const, ← germ_term (ψ c), ultraMap_germ, hW]
    exact hV.mono fun n hn => hn.1 _
  simp only [ValuationSubring.mem_comap, hu, hf, hW] at H
  obtain ⟨n, hn, hf⟩ := (hV.and (H (hV.mono fun n hn => hn.2.1))).exists
  exact hn.2.2 hf

theorem eventually_poleBound {m : ℕ} {f : Ω} (H : PoleBound κ m (coordinate κ Ω) f) :
    ∀ᶠ n in hyperfilter ℕ, PoleBound κ' m (coordinate κ' Ω') (term (ι f) n) := by
  refine (eventually_polesAmong h h.map_coordinate (germ_term _).symm H.1).and
    (eventually_polesAmong h ?_ ?_ H.2)
  · rw [map_inv₀, h.map_coordinate]
    rfl
  · rw [map_div₀, map_pow, h.map_coordinate]
    exact congrArg (· / _) (germ_term (ι f)).symm

variable [IsScalarTower κ (RatFunc κ) Ω] [IsScalarTower κ' (RatFunc κ') Ω']

theorem eventually_mem_adjoin {S : Set Ω} {f : Ω} (hf : f ∈ adjoin (RatFunc κ) S) :
    ∀ᶠ n in hyperfilter ℕ, term (ι f) n ∈ adjoin (RatFunc κ') ((fun y => term (ι y) n) '' S) := by
  suffices ∃ a, ι f = germ a ∧ ∀ n, a n ∈ adjoin (RatFunc κ') ((fun y => term (ι y) n) '' S) from
    let ⟨a, e, ha⟩ := this; (eq_germ_iff.1 e).mono fun n hn => hn ▸ ha n
  induction hf using adjoin_induction with
  | mem y hy => exact ⟨_, (germ_term _).symm, fun n => subset_adjoin _ _ ⟨y, hy, rfl⟩⟩
  | algebraMap c =>
    obtain ⟨a, e⟩ := h.exists_ratFunc c
    exact ⟨_, e, fun n => IntermediateField.algebraMap_mem _ _⟩
  | add y z _ _ hy hz =>
    obtain ⟨⟨a, e, ha⟩, b, e', hb⟩ := And.intro hy hz
    exact ⟨a + b, by rw [map_add, map_add, e, e'], fun n => add_mem (ha n) (hb n)⟩
  | inv y _ hy =>
    obtain ⟨a, e, ha⟩ := hy
    exact ⟨a⁻¹, by rw [map_inv₀, e]; rfl, fun n => inv_mem (ha n)⟩
  | mul y z _ _ hy hz =>
    obtain ⟨⟨a, e, ha⟩, b, e', hb⟩ := And.intro hy hz
    exact ⟨a * b, by rw [map_mul, map_mul, e, e'], fun n => mul_mem (ha n) (hb n)⟩

theorem eventually_natDegree_le {y : Ω} (hy : IsIntegral (RatFunc κ) y) : ∀ᶠ n in hyperfilter ℕ,
    (minpoly (RatFunc κ') (term (ι y) n)).natDegree ≤ (minpoly (RatFunc κ) y).natDegree := by
  let e := (algebraMap (RatFunc κ') Ω').compLeft ℕ
  obtain ⟨Q, hQ, hdeg, hmonic⟩ := lifts_and_natDegree_eq_and_monic (f := germ.comp e)
    ((lifts_iff_coeff_lifts _).2 fun i => by
      rw [coeff_map]
      exact (h.exists_ratFunc _).imp fun _ => Eq.symm)
    ((minpoly.monic hy).map (ι.comp (algebraMap _ Ω)))
  have hroot := eval_map_germ (Q.map e) (term (ι y))
  rw [Polynomial.map_map, hQ, germ_term, eval_map, ← hom_eval₂, ← aeval_def, minpoly.aeval,
    map_zero] at hroot
  filter_upwards [germ_eq_zero.1 hroot.symm] with n hn
  rw [natDegree_map] at hdeg
  rw [← hdeg, ← hmonic.natDegree_map (Pi.evalRingHom _ n)]
  refine natDegree_le_natDegree (minpoly.min _ _ (hmonic.map _) ?_)
  rw [eval_map, eval₂_map] at hn
  rwa [aeval_def, eval₂_map]

theorem sum_ratFunc_eq_zero {r : ℕ} (c : Fin r → Ultrapower κ') (f : Fin r → RatFunc κ)
    (ν : Ultrapower κ' →+ κ) (hν : ∀ a z, ν (ψ a * z) = a * ν z)
    (H : ∑ j, ultraMap (fun _ => algebraMap κ' Ω') (c j) * ι (algebraMap _ Ω (f j)) = 0) :
    ∑ j, ν (c j) • f j = 0 := by
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors κ[X]) f
  choose P hP using hq
  have he (Q : κ[X]) : (Q.map ψ).eval₂ (ultraMap fun _ => algebraMap κ' Ω')
      (germ fun _ => coordinate κ' Ω') = ι (algebraMap (RatFunc κ) Ω (algebraMap _ _ Q)) := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap, ← aeval_algebraMap_apply, aeval_def, hom_eval₂,
      eval₂_map, ← h.map_coordinate]
    congr 1
    exact RingHom.ext fun a => (h.map_const a).symm
  have h1 : ∑ j, (P j).map ψ * C (c j) = 0 := injective_eval_coordinate (Ω' := Ω') <| by
    rw [map_zero, map_sum, ← mul_zero (ι (algebraMap (RatFunc κ) Ω (algebraMap _ _ q.1))), ← H,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, coe_eval₂RingHom, eval₂_C, he, hP, Algebra.smul_def, map_mul, map_mul]
    ring
  have h2 : ∑ j, ν (c j) • P j = 0 := Polynomial.ext fun i => by
    simpa [hν, mul_comm (ν _)] using congrArg (fun Q => ν (Q.coeff i)) h1
  apply_fun IsScalarTower.toAlgHom κ κ[X] (RatFunc κ) at h2
  simp only [map_sum, map_smul, map_zero, IsScalarTower.coe_toAlgHom', hP, smul_comm (ν _) q.1,
    ← Finset.smul_sum] at h2
  exact (smul_eq_zero.1 h2).resolve_left (nonZeroDivisors.coe_ne_zero q)

variable [IsAlgClosure (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ') Ω'] [CharZero κ]

theorem eventually_finrank_le [DecidableEq Ω'] (J : Finset Ω) : ∀ᶠ n in hyperfilter ℕ,
    finrank (RatFunc κ') (adjoin (RatFunc κ') (J.image fun y => term (ι y) n : Set Ω')) ≤
      finrank (RatFunc κ) (adjoin (RatFunc κ) (J : Set Ω)) := by
  have hΩ := Algebra.IsIntegral.isIntegral (R := RatFunc κ) (A := Ω)
  have hΩ' := Algebra.IsIntegral.isIntegral (R := RatFunc κ') (A := Ω')
  have := finiteDimensional_adjoin (S := (J : Set Ω)) fun x _ => hΩ x
  obtain ⟨y, hy⟩ : ∃ y, adjoin (RatFunc κ) {y} = adjoin (RatFunc κ) (J : Set Ω) :=
    let ⟨y, hy⟩ := Field.exists_primitive_element (RatFunc κ) (adjoin (RatFunc κ) (J : Set Ω))
    ⟨y, by rw [← lift_adjoin_simple, hy, IntermediateField.lift_top]⟩
  filter_upwards [eventually_natDegree_le h (hΩ y), J.eventually_all.2 fun z hz =>
    eventually_mem_adjoin h (hy.ge (subset_adjoin _ _ hz))] with n hn hJ
  have := adjoin.finiteDimensional (hΩ' (term (ι y) n))
  rw [← adjoin.finrank (hΩ _), ← adjoin.finrank (hΩ' _), hy] at hn
  exact (finrank_le_of_le_right (adjoin_le_iff.2 (by simpa [Set.subset_def] using hJ))).trans hn

theorem eventually_linearIndependent [IsAlgClosed κ] [CharZero κ'] {F : Type} [Field F]
    [Algebra (RatFunc κ) F] [FiniteDimensional (RatFunc κ) F] [Algebra κ F]
    [IsScalarTower κ (RatFunc κ) F] [Algebra F Ω] [IsScalarTower (RatFunc κ) F Ω] {r : ℕ}
    {f : Fin r → F} (hf : LinearIndependent κ f) :
    ∀ᶠ n in hyperfilter ℕ, LinearIndependent κ' fun j => term (ι (algebraMap F Ω (f j))) n := by
  classical
  have := IsAlgClosure.isAlgClosed (RatFunc κ) (K := Ω)
  have : Algebra.IsAlgebraic F Ω := .tower_top (K := RatFunc κ) F
  by_contra hn
  simp only [← Ultrafilter.eventually_not, Fintype.not_linearIndependent_iff] at hn
  obtain ⟨a, ha⟩ := hn.choice
  let c (j : Fin r) := germ fun n => a n j
  have conj (σ : F →ₐ[RatFunc κ] Ω) :
      ∑ j, ultraMap (fun _ => algebraMap κ' Ω') (c j) * ι (σ (f j)) = 0 := by
    obtain ⟨s, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := Ω)
      (K := RatFunc κ) (L := F) (M := Ω) σ
    obtain ⟨t, ht⟩ := h.exists_automorphisms (.ofBijective s (Algebra.IsAlgebraic.algHom_bijective s))
      (Finset.univ.image fun j => algebraMap F Ω (f j))
    have e (j) : ι (s.domRestrict F (f j)) = germ fun n => t n (term (ι (algebraMap F Ω (f j))) n) :=
      (ht _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).symm.trans
        (congrArg _ (germ_term _).symm)
    simp only [e, c, ultraMap_germ, ← map_mul germ, ← map_sum germ, germ_eq_zero]
    filter_upwards [ha] with n hn
    have := congrArg ((t n).restrictScalars κ') hn.1
    simp only [map_sum, map_smul, map_zero] at this
    simpa [Algebra.smul_def] using this
  let := ψ.toAlgebra
  have hc (j) : c j = 0 := (forall_dual_apply_eq_zero_iff κ _).1 fun ν => by
    refine Fintype.linearIndependent_iff.1 hf (fun j => ν (c j))
      ((traceForm_nondegenerate (RatFunc κ) F).1 _ fun w => ?_) j
    simp only [Algebra.traceForm_apply, Finset.sum_mul, smul_mul_assoc]
    simp only [map_sum, LinearMap.map_smul_of_tower]
    refine sum_ratFunc_eq_zero h c _ ν.toAddMonoidHom ν.map_smul ?_
    simp only [trace_eq_sum_embeddings Ω, map_sum, map_mul, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, conj, zero_mul, Finset.sum_const_zero]
  obtain ⟨n, ⟨-, j, hj⟩, h0⟩ := (ha.and (eventually_all.2 fun j => germ_eq_zero.1 (hc j))).exists
  exact hj (h0 j)

end Genus
open Genus

variable {κ κ' Ω Ω' : Type} [Field κ] [Field κ'] [Field Ω] [Field Ω'] [Algebra κ Ω] [Algebra κ' Ω']
  [Algebra (RatFunc κ) Ω] [Algebra (RatFunc κ') Ω'] [IsScalarTower κ (RatFunc κ) Ω]
  [IsScalarTower κ' (RatFunc κ') Ω'] [IsAlgClosure (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ') Ω']
  [IsAlgClosed κ] [IsAlgClosed κ'] [CharZero κ] [CharZero κ']
  {ι : Ω →+* Ultrapower Ω'} {ψ : κ →+* Ultrapower κ'}

variable (κ) in
def genus (J : Finset Ω) : ℕ :=
  haveI : FiniteDimensional (RatFunc κ) (adjoin (RatFunc κ) (J : Set Ω)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen κ (adjoin (RatFunc κ) (J : Set Ω))

theorem Extends.eventually_genus_le [DecidableEq Ω'] (h : Extends ι ψ) (J : Finset Ω) :
    ∀ᶠ n in hyperfilter ℕ, genus κ' (J.image fun y => term (ι y) n) ≤ genus κ J := by
  let F := adjoin (RatFunc κ) (J : Set Ω)
  have : FiniteDimensional (RatFunc κ) F :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨m, hm⟩ := exists_gt (2 * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen κ F)
  obtain ⟨r, f, hf, hpoles, hr⟩ := exists_independent κ F m
  filter_upwards [eventually_finrank_le h J, eventually_linearIndependent h hf,
    eventually_all.2 fun j => eventually_mem_adjoin h (f j).2, eventually_all.2 fun j =>
      eventually_poleBound h ((poleBound_map (F.val.restrictScalars κ) ..).2 (hpoles j))]
    with n hdeg hf' hmem hpoles'
  let F' := adjoin (RatFunc κ') (J.image fun y => term (ι y) n : Set Ω')
  have : FiniteDimensional (RatFunc κ') F' :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  rw [← Finset.coe_image] at hmem
  have h1 := add_genus_le (κ := κ') (F := F') (m := m) (f := fun j => ⟨_, hmem j⟩)
    (.of_comp (F'.val.restrictScalars κ').toLinearMap hf')
    fun j => (poleBound_map (F'.val.restrictScalars κ') ..).1 (hpoles' j)
  have h2 : m * finrank (RatFunc κ') F' ≤ m * finrank (RatFunc κ) F := Nat.mul_le_mul_left m hdeg
  have h3 : m ≤ m * finrank (RatFunc κ) F := Nat.le_mul_of_pos_right m finrank_pos
  change AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen κ' F' ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen κ F
  omega

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Specialisation
