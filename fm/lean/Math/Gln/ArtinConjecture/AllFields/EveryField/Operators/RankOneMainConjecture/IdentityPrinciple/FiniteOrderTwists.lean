import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Positive
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneIdentityPrinciple
open ArtinSoluble ArtinSoluble.CA IsLocalRing Iwasawa Function
variable (p : ℕ) [hp : Fact p.Prime] {A R Λ G : Type} [CommRing A] [IsCNL A] [CommRing R] [IsCNL R] [CommRing Λ] [CommGroup G] [TopologicalSpace G]

section
variable [IsDomain R] [IsDomain A] [IsDiscreteValuationRing A]
theorem exists_coord [Algebra A R] [IsLocalHom (algebraMap A R)] (inj : Injective (algebraMap A R)) {π : A} (irr : Irreducible π) : ∃ (ι : Type) (φ : (ι →₀ A) →ₗ[A] R),
    ∀ k : ℕ, (∀ x, ∃ v, algebraMap A R π ^ k ∣ x - φ v) ∧ ∀ v, algebraMap A R π ^ k ∣ φ v → ∀ i, π ^ k ∣ v i := by
  let := Ideal.Quotient.field (maximalIdeal A)
  obtain ⟨ι, b⟩ := (Module.Free.of_divisionRing (A ⧸ maximalIdeal A) (R ⧸ (maximalIdeal A).map (algebraMap A R))).exists_basis
  choose s hs using fun i => Ideal.Quotient.mk_surjective (b i)
  have z (x) : algebraMap A R π ∣ x ↔ b.repr (Ideal.Quotient.mk _ x) = 0 := by
    rw [b.repr.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, irr.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  obtain ⟨φ, e⟩ : ∃ φ : (ι →₀ A) →ₗ[A] R, ∀ v, b.repr (Ideal.Quotient.mk _ (φ v)) = v.mapRange (Ideal.Quotient.mk _) (map_zero _) := by
    refine ⟨Finsupp.linearCombination A s, fun v => ?_⟩
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v a c => simp only [map_add, a, c, Finsupp.mapRange_add (map_add _)]
    | single i a => rw [Finsupp.linearCombination_single, Finsupp.mapRange_single, ← b.repr.eq_symm_apply, b.repr_symm_single, ← hs, Algebra.smul_def, Algebra.smul_def]; rfl
  refine ⟨ι, φ, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨fun x => ?_, fun v h i => ?_⟩
    · obtain ⟨v, y, h⟩ := ih.1 x
      obtain ⟨u, hu⟩ := Finsupp.mapRange_surjective _ (map_zero _) Ideal.Quotient.mk_surjective (b.repr (Ideal.Quotient.mk _ y))
      obtain ⟨c, hc⟩ := (z (y - φ u)).2 (by rw [map_sub, map_sub, e, hu, sub_self])
      exact ⟨v + π ^ k • u, c, by rw [map_add, map_smul, Algebra.smul_def, map_pow]; linear_combination h + algebraMap A R π ^ k * hc⟩
    have d (i : ι) : π ∣ v i := Ideal.mem_span_singleton.1 (irr.maximalIdeal_eq.le (Ideal.Quotient.eq_zero_iff_mem.1
      (DFunLike.congr_fun ((e v).symm.trans ((z _).1 ((dvd_pow_self _ k.succ_ne_zero).trans h))) i)))
    choose u d using d
    obtain ⟨u, rfl⟩ : ∃ u : ι →₀ A, v = π • u := ⟨.onFinset v.support u (by simp [d, irr.ne_zero]), Finsupp.ext d⟩
    rw [map_smul, Algebra.smul_def, pow_succ', mul_dvd_mul_iff_left ((map_ne_zero_iff _ inj).2 irr.ne_zero)] at h
    rw [pow_succ']; exact mul_dvd_mul_left _ (ih.2 _ h i)

theorem exists_retr (f : A →+* R) [l : IsLocalHom f] (inj : Injective f) : ∃ r : R →+ A, r 1 = 1 ∧ ∀ x a, r (x * f a) = r x * a := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra A R, algebraMap A R = f := ⟨f.toAlgebra, rfl⟩
  obtain ⟨π, irr⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨ι, φ, h⟩ := exists_coord inj irr
  choose v hv using fun k => (h k).1
  have md {k : ℕ} {a b : A} : a ≡ b [SMOD maximalIdeal A ^ k • (⊤ : Ideal A)] ↔ π ^ k ∣ a - b := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, irr.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨i, un⟩ : ∃ i, IsUnit (v 1 1 i) := by
    by_contra! no
    refine (Submodule.sub_mem_iff_left (maximalIdeal R) ?_).1 (Ideal.mem_of_dvd _ (hv 1 1) (by rw [pow_one]; exact map_nonunit _ _ irr.1)) isUnit_one
    rw [← (v 1 1).sum_single, Finsupp.sum, map_sum]
    exact sum_mem fun i _ => by rw [← Finsupp.smul_single_one, map_smul, Algebra.smul_def]; exact Ideal.mul_mem_right _ _ (map_nonunit _ _ (no i))
  have cl {k : ℕ} {x u} (d : algebraMap A R π ^ k ∣ x - φ u) : v k x i ≡ u i [SMOD maximalIdeal A ^ k • (⊤ : Ideal A)] :=
    md.2 ((h k).2 (v k x - u) (by simpa using dvd_sub d (hv k x)) i)
  choose r hr using fun x => IsPrecomplete.prec' (I := maximalIdeal A) (fun k => v k x i) fun {m n} le => cl ((pow_dvd_pow _ le).trans (hv n x))
  have eq {x y} (u : ℕ → _) (d : ∀ k : ℕ, algebraMap A R π ^ k ∣ x - φ (u k)) (e : ∀ k : ℕ, u k i ≡ y [SMOD maximalIdeal A ^ k • (⊤ : Ideal A)]) : r x = y :=
    (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).2 fun k => ((hr x k).symm.trans (cl (d k))).trans (e k)
  have add (x y) : r (x + y) = r x + r y := eq (fun k => v k x + v k y) (fun k => by rw [map_add, add_sub_add_comm]; exact dvd_add (hv ..) (hv ..)) fun k => (hr x k).add (hr y k)
  have mul (x a) : r (algebraMap A R a * x) = a * r x := eq (fun k => a • v k x) (fun k => by rw [map_smul, Algebra.smul_def, ← mul_sub]; exact (hv k x).mul_left _) fun k => (hr x k).smul a
  obtain ⟨c, e⟩ := IsUnit.exists_left_inv (a := r 1) (by_contra fun no =>
    (Submodule.sub_mem_iff_left (maximalIdeal A) no).1 (Ideal.mem_of_dvd _ (md.1 (hr 1 1)) (by rw [pow_one]; exact irr.1)) un)
  exact ⟨.mk' (c * r ·) (by simp [add, mul_add]), e, fun x a => by simp only [AddMonoidHom.mk'_apply, mul_comm x, mul]; ring⟩

variable [IsPrincipalIdealRing R] (f : A →+* R) [IsLocalHom f] (inj : Injective f)
include inj

theorem exists_additive_retraction : ∃ ρ : 𝕆 R →+ 𝕆 A, (∀ y, ρ (𝕆.map f y) = y) ∧ (∀ x y, ρ (x * 𝕆.map f y) = ρ x * y) ∧ ∀ x k, x.coeff k = 0 → (ρ x).coeff k = 0 := by
  obtain ⟨r, one, lin⟩ := exists_retr f inj
  obtain ⟨π, irr⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨ϖ, (hϖ : _ = Ideal.span _)⟩ := IsPrincipalIdealRing.principal (maximalIdeal R)
  have ct (e : ℕ) : ∃ n : ℕ, ∀ a ∈ maximalIdeal R ^ n, r a ∈ maximalIdeal A ^ e := by
    refine (Ints.dvd_pow ((map_ne_zero_iff f inj).2 (pow_ne_zero e irr.ne_zero)) (hϖ.ge (Ideal.subset_span rfl))).imp fun n d a m => ?_
    rw [hϖ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at m
    obtain ⟨c, rfl⟩ := d.trans m
    rw [mul_comm, lin]; exact Ideal.mul_mem_left _ _ ((maximalIdeal A).pow_mem_pow irr.1 e)
  choose n ct using ct
  have sm (z : 𝕆 R) (e) := 𝕆.exists_iff.1 ⟨z, fun _ => rfl⟩ (n e)
  choose ρ h using fun z : 𝕆 R => (𝕆.exists_iff (c := fun k => r (z.coeff k))).2 fun e => (sm z e).mono fun _ => ct e _
  refine ⟨.mk' ρ fun a b => by ext k; simp only [h, (BoundaryRing₂.lin k).1, map_add], fun y => ?_, fun x y => ?_, fun x k z => by simp [h, z]⟩ <;> ext k
  · simpa [h, one] using lin 1 (y.coeff k)
  refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).2 fun e => ?_
  obtain ⟨a, H⟩ := ((sm x e).and ((sm (𝕆.map f y) e).and (𝕆.exists_iff.1 ⟨y, fun _ => rfl⟩ e))).exists_forall_of_atBot
  have u := ct e _ (𝕆.coeff_mul (a := a) (b := a) (fun k l => (H k l.le).1) (fun k l => (H k l.le).2.1) k)
  have v := 𝕆.coeff_mul (x := ρ x) (J := maximalIdeal A ^ e) (a := a) (b := a) (fun k l => by rw [h]; exact ct e _ (H k l.le).1) (fun k l => (H k l.le).2.2) k
  simpa [SModEq.sub_mem, h, lin] using sub_mem u v

theorem descend_dvd [IsFiniteZpModule p G] {a b : 𝔸 A G} {c} (e : measureRingMap f a = inc _ _ c * measureRingMap f b) : ∃ u, a = inc _ _ u * b := by
  obtain ⟨ρ, one, lin, pos⟩ := exists_additive_retraction f inj
  refine ⟨BoundaryRing₂.pos (mapAdd G ρ (inc _ _ c)), ?_⟩
  rw [show inc A G (BoundaryRing₂.pos (mapAdd G ρ (inc _ _ c))) = mapAdd G ρ (inc _ _ c) from BoundaryRing₂.eq_of_forall_cf_eq fun U q k => by
    rw [BoundaryRing₂.cf_inc_eq_ite]; split_ifs with l
    · rw [BoundaryRing₂.coeff_pos, Int.toNat_of_nonneg l]
    · simpa [BoundaryRing₂.measureCoeff_apply] using (pos ((proj U (inc R G c)).coeff q) k ((BoundaryRing₂.cf_inc_eq_ite ..).trans (if_neg l))).symm]
  generalize inc R G c = x at e
  refine ext_coeff fun U q => ?_
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have mul {B : Type} [CommRing B] (x y : MonoidAlgebra B (G ⧸ U.toSubgroup)) : (x * y).coeff q = ∑ a, x.coeff a * y.coeff (a⁻¹ * q) := by
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
  simpa [mul, measureRingMap, coeff_proj_mapCoeff, one, lin] using congrArg (fun x => ρ ((proj U x).coeff q)) e

theorem descend [IsFiniteZpModule p G] [PComplete p A] {a b : 𝔸 A G} (c : (𝕀 R G)ˣ) (e : measureRingMap f a = inc _ _ c.1 * measureRingMap f b) : ∃ u, IsUnit u ∧ a = inc _ _ u * b := by
  obtain ⟨u, h⟩ := descend_dvd p f inj e
  obtain ⟨v, k⟩ := descend_dvd p f inj (a := b) (b := a) (c := c⁻¹.1) (by rw [e, ← mul_assoc, ← map_mul, c.inv_mul, map_one, one_mul])
  rcases isUnit_or_isUnit_one_sub_self (u * v) with un | un
  · exact ⟨u, isUnit_of_mul_isUnit_left un, h⟩
  have : b = 0 := (un.map (inc A G)).mul_right_eq_zero.1 (by rw [map_sub, map_one, map_mul]; linear_combination k + inc A G v * h)
  exact ⟨1, isUnit_one, by rw [h, this, mul_zero, mul_zero]⟩
end

def IsResiduallyOne (a : R) : Prop := residue R a = 1
theorem isPrincipalUnit_iff {a : R} : IsResiduallyOne a ↔ a - 1 ∈ maximalIdeal R := Ideal.Quotient.mk_eq_one_iff_sub_mem a
theorem IsResiduallyOne.map {a : A} (h : IsResiduallyOne a) (f : A →+* R) [IsLocalHom f] : IsResiduallyOne (f a) := (congrArg (ResidueField.map f) h).trans (map_one _)
theorem IsResiduallyOne.mul {a b : A} (h : IsResiduallyOne a) (k : IsResiduallyOne b) : IsResiduallyOne (a * b) := by rw [IsResiduallyOne, map_mul, h, k, mul_one]
theorem IsResiduallyOne.alg {a : A} (h : IsResiduallyOne a) : IsResiduallyOne (algebraMap A (𝕆 A) a) :=
  have : IsLocalHom (algebraMap A (𝕆 A)) := ((local_hom_TFAE (algebraMap A (𝕆 A))).out 1 3).2 𝕆.maximalIdeal_eq.ge
  h.map _

variable [hG : IsFiniteZpModule p G] [hR : PComplete p R] [PComplete p Λ]
include hG hR

theorem exists_pt (ι : Λ →+* R) (η : G →* R) (h : ∀ g, IsResiduallyOne (η g)) : ∃! y : Iwasawa Λ G →+* R, (∀ a, y (algebraMap Λ _ a) = ι a) ∧ ∀ g, y (of Λ g) = η g :=
  have s : Pt.Small p η.toHomUnits := ⟨maximalIdeal R, inferInstance, PComplete.mem_maximalIdeal p R, fun g => isPrincipalUnit_iff.1 (h g)⟩
  ⟨Pt.ofChr ι η.toHomUnits, ⟨Pt.ofChr_algebraMap ι, Pt.ofChr_of ι s⟩, fun _ h => Pt.ofChr_eq ι s h.1 h.2⟩

theorem pt_ext (y z : Iwasawa Λ G →+* R) (a : ∀ a, y (algebraMap Λ _ a) = z (algebraMap Λ _ a)) (h : ∀ g, y (of Λ g) = z (of Λ g) ∧ IsResiduallyOne (y (of Λ g))) (x) : y x = z x :=
  RingHom.congr_fun ((exists_pt p (z.comp (algebraMap Λ _)) (z.toMonoidHom.comp (of Λ)) fun g => (congrArg IsResiduallyOne (h g).1).mp (h g).2).unique
    ⟨a, fun g => (h g).1⟩ ⟨fun _ => rfl, fun _ => rfl⟩) x

theorem isPrincipalUnit_of (g : G) : IsResiduallyOne (of R g) := isPrincipalUnit_iff.2 fun u => by simpa using u.map (aug R G)

theorem isPrincipalUnit_finiteOrderCharacter {U : OpenSubgroup G} (η : G ⧸ U.toSubgroup →* Rˣ) (g : G) : IsResiduallyOne (η g).1 := by
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p R))
  exact (IsFiniteZpModule.exists_pow_mem U).elim fun e m => (iterateFrobenius (ResidueField R) p e).injective (by
    simpa [iterateFrobenius_def] using congrArg (fun q => residue R (η q).1) ((QuotientGroup.eq_one_iff _).2 (m g)))

theorem pt_local [PComplete p A] (y : Iwasawa A G →+* R) (l : ∀ a, IsUnit (y (algebraMap A _ a)) → IsUnit a) (h : ∀ g, IsResiduallyOne (y (of A g))) : IsLocalHom y := by
  refine ⟨fun x u => (Iwasawa.isUnit_iff (p := p) _).2 (l _ (.of_map (residue R) _ ?_))⟩
  have sm (K : Type) [CommRing K] (z : (p : K) = 0) : Pt.Small p (1 : G →* Kˣ) := ⟨⊥, inferInstance, z, by simp⟩
  have := Pt.ofChr_eq (p := p) (((residue R).comp y).comp (algebraMap A _)) (η := 1)
    (sm _ ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p R))) (y := (residue R).comp y) (fun _ => rfl) h
  exact (congrArg IsUnit ((RingHom.congr_fun this x).trans (Pt.ofChr_one _ x))).mp (u.map (residue R))

theorem separate (ψ : G →* R) (sm : ∀ g, IsResiduallyOne (ψ g)) {a b : Iwasawa R G}
    (h : ∀ U : OpenSubgroup G, ∃ (O R' : Type) (_ : CommRing O) (_ : CommRing R') (j : R →+* R') (f : O →+* R'), IsDomain R' ∧ Injective j ∧ Injective f ∧
      (∃ z : O, IsPrimitiveRoot z (Monoid.exponent (G ⧸ U.toSubgroup))) ∧ ∀ (η : G ⧸ U.toSubgroup →* Oˣ) (y : Iwasawa R G →+* R'),
        (∀ r, y (algebraMap R _ r) = j r) → (∀ g, y (of R g) = j (ψ g) * f (η g)) → y a = y b) : a = b := by
  have : IsLocalHom (algebraMap R (Iwasawa R G)) := ⟨fun a u => by simpa using u.map (aug R G)⟩
  have tw (ψ : G →* R) (sm : ∀ g, IsResiduallyOne (ψ g)) : ∃ y : Iwasawa R G →+* Iwasawa R G, (∀ a, y (algebraMap R _ a) = algebraMap R _ a) ∧ ∀ g, y (of R g) = algebraMap R _ (ψ g) * of R g :=
    (exists_pt p (algebraMap R (Iwasawa R G)) ((algebraMap R _).toMonoidHom.comp ψ * of R) fun g => ((sm g).map (algebraMap R _)).mul (isPrincipalUnit_of p g)).exists
  obtain ⟨t, ta, tg⟩ := tw ψ sm
  obtain ⟨s, sa, sg⟩ := tw (ψ.comp invMonoidHom) fun _ => sm _
  have inv := pt_ext p (.id _) (s.comp t) (by simp [ta, sa]) fun g => ⟨by rw [RingHom.comp_apply, tg, map_mul, sa, sg, ← mul_assoc, ← map_mul, MonoidHom.comp_apply, ← map_mul]; simp, isPrincipalUnit_of p g⟩
  refine LeftInverse.injective (g := s) (f := t) (fun x => (inv x).symm) (ext_coeff fun U => ?_)
  obtain ⟨O, R', _, _, j, f, _, ij, inj, z, h⟩ := h U
  have := inj.isDomain
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have : HasEnoughRootsOfUnity O (Monoid.exponent (G ⧸ U.toSubgroup)) := ⟨z, inferInstance⟩
  have li := (linearIndependent_monoidHom (G ⧸ U.toSubgroup →* Oˣ) R').comp (fun q : G ⧸ U.toSubgroup => (f.toMonoidHom.comp (Units.coeHom O)).comp (MonoidHom.eval q)) fun q r e =>
    by_contra fun ne => (CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ O (div_ne_one.2 ne)).elim fun η no =>
      no (by rw [map_div, div_eq_one]; exact Units.ext (inj (DFunLike.congr_fun e η)))
  refine fun q => ij (Fintype.linearIndependent_iffₛ.1 li (fun q => j ((proj U (t a)).coeff q)) (fun q => j ((proj U (t b)).coeff q)) (funext fun η => ?_) q)
  obtain ⟨L, e⟩ : ∃ L : MonoidAlgebra R (G ⧸ U.toSubgroup) →+* R', ∀ q r, L (.single q r) = j r * f (η q) :=
    ⟨MonoidAlgebra.liftNCRingHom j ((f.toMonoidHom.comp (Units.coeHom O)).comp η) fun _ _ => .all .., fun _ _ => MonoidAlgebra.liftNC_single ..⟩
  have sum (x : MonoidAlgebra R _) : L x = ∑ q, j (x.coeff q) * f (η q) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b => simp [a, b, add_mul, Finset.sum_add_distrib]
    | single q r => simp [e, Finsupp.single_apply, apply_ite j]
  simpa [sum] using h η ((L.comp (RingHomClass.toRingHom (proj U))).comp t) (fun r => by simp [ta, e]) fun g => by simp [tg, e]

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneIdentityPrinciple
