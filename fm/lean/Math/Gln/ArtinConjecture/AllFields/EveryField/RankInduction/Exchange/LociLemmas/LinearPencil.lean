import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.LociLemmas
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
set_option linter.unusedSectionVars false
open LocalRingUniversalProperty
variable {O R A B ι : Type} [CommRing O] [CommRing R] [CommRing A] [CommRing B] {I J 𝔮 : Ideal R}

open PowerSeries in
def pen (x y : ι → R) : Ideal R⟦X⟧ := .span (.range fun i => PowerSeries.C (x i) + PowerSeries.X * PowerSeries.C (y i))

theorem exists_polynomial_annihilator_of_mem_pencil [IsNoetherianRing R] {x y : ι → R} {r} (h : PowerSeries.C r ∈ pen x y) : ∃ u : Polynomial R,
    ∀ {A : Type} [CommRing A] (θ : R →+* A) (τ : A), (∀ i, θ (x i) + τ * θ (y i) = 0) → (1 - u * .X).eval₂ θ τ * θ r = 0 := by
  let K : Ideal (Polynomial R) := .span (.range fun i => .C (x i) + .X * .C (y i))
  have H (n : ℕ) {f} (h : f ∈ pen x y) : ∃ q ∈ K, PowerSeries.X ^ n ∣ f - (q : PowerSeries R) := by
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨_, Ideal.subset_span ⟨i, rfl⟩, by simp [mul_comm PowerSeries.X]⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ a b => exact let ⟨q, m, a⟩ := a; let ⟨q', m', b⟩ := b; ⟨q + q', add_mem m m', by rw [Polynomial.coe_add, add_sub_add_comm]; exact a.add b⟩
    | smul c f _ a =>
      obtain ⟨q, m, a, e⟩ := a
      obtain ⟨b, k⟩ : ∃ b : PowerSeries R, c = PowerSeries.X ^ n * b + (c.trunc n : PowerSeries R) := ⟨_, c.eq_X_pow_mul_shift_add_trunc n⟩
      exact ⟨c.trunc n * q, K.mul_mem_left _ m, c * a + b * q, by rw [smul_eq_mul, Polynomial.coe_mul]; linear_combination c * e + (q : PowerSeries R) * k⟩
  obtain ⟨⟨u, m⟩, e⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (.span {(.X : Polynomial R)}) (Ideal.Quotient.mk K (.C r))).1 <| (Submodule.mem_iInf _).2 fun n => by
    obtain ⟨q, m, d⟩ := H n h
    obtain ⟨c, e⟩ : Polynomial.X ^ n ∣ .C r - q := Polynomial.X_pow_dvd_iff.2 fun k l => by
      rw [← Polynomial.coeff_coe, Polynomial.coe_sub, Polynomial.coe_C]; exact PowerSeries.X_pow_dvd_iff.1 d k l
    rw [eq_add_of_sub_eq e, map_add, eq_zero_iff_mem.2 m, add_zero]
    exact Submodule.smul_mem_smul (n := Ideal.Quotient.mk K c) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) trivial
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 m
  refine ⟨u, fun θ τ z => ?_⟩
  have l : K ≤ RingHom.ker (Polynomial.eval₂RingHom θ τ) := Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa [mul_comm τ] using z i)
  simpa [sub_mul, Polynomial.eval₂_sub] using l (Ideal.Quotient.eq.1 e.symm : Polynomial.C r - u * .X * .C r ∈ K)

theorem ps_mem [IsLocalRing R] {f : PowerSeries R} : f ∈ maximalIdeal _ ↔ f.constantCoeff ∈ maximalIdeal R := PowerSeries.isUnit_iff_constantCoeff.not

theorem mem_pencil_swap [IsRegularLocalRing R] [Fintype ι] {x y : ι → R} (hx : ∀ i, x i ∈ maximalIdeal R) (hy : RegularLocalRings.Indep y) {r} (h : PowerSeries.C r ∈ pen x y) :
    PowerSeries.C r ∈ pen y x := by
  have : IsRegularLocalRing (_ ⧸ pen y x) := RegularLocalRings.Indep.quotient ⟨fun i => ps_mem.2 (by simpa using hy.mem i), fun c m i => ps_mem.2 <|
    hy.indep (fun i => (c i).constantCoeff) (by
      simpa using Ideal.le_comap_pow PowerSeries.constantCoeff (K := maximalIdeal R) 2 (Ideal.pow_right_mono (fun _ => ps_mem.1) 2 m)) i⟩
  have q : (pen y x).IsPrime := (isDomain_iff_prime _).1 (RegularLocalRings.isDomain _)
  obtain ⟨K, _, π, hπ⟩ : ∃ (K : Type) (_ : Field K) (π : PowerSeries R →+* K), ∀ f, π f = 0 ↔ f ∈ pen y x :=
    ⟨(pen y x).ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  have l : pen y x ≤ RingHom.ker (PowerSeries.map (residue R)) := Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by
    simp [(residue_eq_zero_iff _).2 (hx i), (residue_eq_zero_iff _).2 (hy.mem i)])
  have ne {f : PowerSeries R} (k) (e : f.coeff k = 1) : π f ≠ 0 := fun z => by
    simpa [e] using congrArg (PowerSeries.coeff k) (RingHom.mem_ker.1 (l ((hπ f).1 z)))
  have X : π .X ≠ 0 := ne 1 (by simp)
  obtain ⟨u, H⟩ := exists_polynomial_annihilator_of_mem_pencil h
  refine (hπ _).1 ((mul_eq_zero.1 (H (π.comp PowerSeries.C) (π .X)⁻¹ fun i => ?_)).resolve_left fun z => ?_)
  · have := (hπ _).2 (Ideal.subset_span ⟨i, rfl⟩)
    simp only [map_add, map_mul, RingHom.comp_apply] at this ⊢
    field_simp; linear_combination this
  · let _ := invertibleOfNonzero (inv_ne_zero X)
    rw [← Polynomial.eval₂_reverse_eq_zero_iff, invOf_eq_inv, inv_inv, ← Polynomial.hom_eval₂, Polynomial.eval₂_C_X_eq_coe] at z
    exact ne (1 - u * .X).natDegree (by simp [Polynomial.coeff_reverse]) z

theorem germ_lift {φ : R →+* A} (g : IsGerm J 𝔮 φ) (θ : R →+* B) (z : ∀ r ∈ J, θ r = 0) (u : ∀ r ∉ 𝔮, IsUnit (θ r)) : ∃ ψ : A →+* B, ∀ r, ψ (φ r) = θ r := by
  have := g.prime
  let a : Localization.AtPrime 𝔮 →+* A := IsLocalization.lift (M := 𝔮.primeCompl) (g := φ) fun r => g.unit.2 r.2
  let b : Localization.AtPrime 𝔮 →+* B := IsLocalization.lift (M := 𝔮.primeCompl) (g := θ) fun r => u _ r.2
  have s : Function.Surjective a := (IsLocalization.lift_surjective_iff _).2 fun x => let ⟨r, u, m, e⟩ := g.surj x; ⟨(r, ⟨u, m⟩), (mul_comm _ _).trans e⟩
  refine ⟨a.liftOfSurjective s ⟨b, fun x h => ?_⟩, fun r => ?_⟩
  · obtain ⟨r, v, rfl⟩ := IsLocalization.exists_mk'_eq 𝔮.primeCompl x
    simp only [RingHom.mem_ker, a, b, IsLocalization.lift_mk'_spec, mul_zero] at h ⊢
    obtain ⟨w, m, e⟩ := (mem_sat this).1 (g.ker.1 h)
    exact (u w m).mul_right_eq_zero.1 (by rw [← map_mul, z _ e])
  · rw [← show a (algebraMap _ _ r) = φ r from IsLocalization.lift_eq _ _, RingHom.liftOfSurjective_comp_apply]; exact IsLocalization.lift_eq _ _

section
variable [Algebra O R] [Algebra O B] {f : R →ₐ[O] B} {s : Set R} {d : R →ₗ[O] B} (h : d ∈ Tan f s)

def jet : Ideal R where
  carrier := {r | f r = 0 ∧ d r = 0}
  zero_mem' := by simp
  add_mem' a b := by simp [a.1, a.2, b.1, b.2]
  smul_mem' c _ a := by simp [h.1, a.1, a.2]

variable (k : ∀ r, f r = 0 ↔ r ∈ 𝔮)
include k
theorem sq_le_jet : 𝔮 ^ 2 ≤ jet h := (pow_two _).trans_le (Ideal.mul_le.2 fun a x b y => ⟨by simp [(k a).2 x], by simp [h.1, (k a).2 x, (k b).2 y]⟩)
theorem sat_le_jet [IsDomain B] (l : I ≤ jet h) : sat I 𝔮 ≤ jet h := Ideal.span_le.2 fun r ⟨u, n, m⟩ =>
  have z : f r = 0 := by simpa [mt (k u).1 n] using (l m).1
  ⟨z, by simpa [h.1, z, mt (k u).1 n] using (l m).2⟩

theorem indep_of_tan [IsDomain B] [IsLocalRing A] [Fintype ι] {φ : R →+* A} (g : IsGerm J 𝔮 φ) (x : ι → R) (m : ∀ i, x i ∈ 𝔮)
    (H : ∀ i, ∃ d ∈ Tan f J, ∀ l, d (x l) = 0 ↔ i ≠ l) : RegularLocalRings.Indep fun i => φ (x i) := by
  refine ⟨fun i u => g.unit.1 u (m i), fun c sq i => ?_⟩
  obtain ⟨d, h, e⟩ := H i
  obtain ⟨r, u, un, hc⟩ := g.assoc (c i)
  rw [← g.max, ← Ideal.map_pow] at sq
  have sq := Ideal.map_mono (sq_le_jet h k) sq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Ideal.add_mem_iff_left _ (sum_mem fun l n => Ideal.mul_mem_left _ _
    (Ideal.mem_map_of_mem (I := jet h) φ ⟨(k _).2 (m l), (e l).2 (Finset.ne_of_mem_erase n).symm⟩)), hc, mul_assoc, Ideal.unit_mul_mem_iff_mem _ un, ← map_mul,
    g.mem_map (K := jet h) fun r m => ⟨(k r).2 (g.le m), h.2 r m⟩] at sq
  exact hc ▸ Ideal.mul_mem_left _ _ fun u => g.unit.1 u (by simpa [h.1, (k _).2 (m i), e, k] using (sat_le_jet h k le_rfl sq).2)
end

theorem exists_form {M : Type} [AddCommGroup M] [Module B M] [Module.Finite B M] [IsDomain B] {x : M} (h : ∀ b : B, b • x = 0 → b = 0) : ∃ l : M →ₗ[B] B, l x ≠ 0 := by
  obtain ⟨l, n⟩ := Module.Projective.exists_dual_ne_zero (FractionRing B) (x := LocalizedModule.mkLinearMap (nonZeroDivisors B) M x) fun z =>
    let ⟨b, e⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors B) _).1 z; nonZeroDivisors.ne_zero b.2 (h b e)
  obtain ⟨l, n⟩ : ∃ l : M →ₗ[B] FractionRing B, l x ≠ 0 := ⟨l.restrictScalars B ∘ₗ LocalizedModule.mkLinearMap _ _, n⟩
  obtain ⟨a, a0, H⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors B) (Submodule.fg_range l)
  choose z hz using fun m => H (l m) ⟨m, rfl⟩
  have inj := IsFractionRing.injective B (FractionRing B)
  exact ⟨⟨⟨z, fun _ _ => inj (by simp [hz])⟩, fun _ _ => inj (by simp [hz, Algebra.smul_def, mul_left_comm])⟩, fun (e : z x = 0) => by
    simpa [e, n, nonZeroDivisors.ne_zero a0] using (hz x).symm⟩

theorem exists_normal [IsNoetherianRing (R ⧸ I)] [q : 𝔮.IsPrime] (l : I ≤ 𝔮) (x : 𝔮) (n : x.1 ∉ sat (I ⊔ 𝔮 ^ 2) 𝔮) :
    ∃ ν : 𝔮 →ₛₗ[Ideal.Quotient.mk 𝔮] R ⧸ 𝔮, ν x ≠ 0 ∧ ∀ y : 𝔮, y.1 ∈ I → ν y = 0 := by
  obtain ⟨A, _, _, φ, s, rfl⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A) (φ : R →+* A), Function.Surjective φ ∧ RingHom.ker φ = I := ⟨R ⧸ I, _, ‹_›, _, mk_surjective, Ideal.mk_ker⟩
  have := Ideal.map_isPrime_of_surjective s l
  have : Module.Finite A (𝔮.map φ).Cotangent := .of_surjective _ (Ideal.toCotangent_surjective _)
  have : Module.Finite (A ⧸ 𝔮.map φ) (𝔮.map φ).Cotangent := .of_restrictScalars_finite A _ _
  let c : 𝔮 →ₛₗ[φ] 𝔮.map φ := ⟨⟨fun y => ⟨φ y, Ideal.mem_map_of_mem _ y.2⟩, fun _ _ => Subtype.ext (φ.map_add _ _)⟩, fun _ _ => Subtype.ext (φ.map_mul _ _)⟩
  obtain ⟨ν, h⟩ := exists_form (B := A ⧸ 𝔮.map φ) (x := Ideal.toCotangent _ (c x)) <| mk_surjective.forall.2 <| s.forall.2 fun u z => by
    have : φ u * φ x ∈ 𝔮.map φ ^ 2 := (Ideal.toCotangent_eq_zero _ (φ u • c x)).1 z
    rw [← Ideal.map_pow, ← map_mul, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ s, sup_comm] at this
    exact eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (by_contra fun h => n ((mem_sat q).2 ⟨u, h, this⟩)))
  obtain ⟨e, he⟩ : ∃ e : R ⧸ 𝔮 ≃+* A ⧸ 𝔮.map φ, ∀ r, e (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (φ r) := ⟨.ofBijective (Ideal.quotientMap _ φ Ideal.le_comap_map)
    ⟨Ideal.quotientMap_injective' ((Ideal.comap_map_of_surjective' _ s _).trans_le (sup_le le_rfl l)), Ideal.quotientMap_surjective s⟩, fun _ => rfl⟩
  refine ⟨⟨⟨fun y => e.symm (ν (Ideal.toCotangent _ (c y))), fun _ _ => by simp only [map_add]⟩, fun r y => e.injective ?_⟩, by simpa using h, fun y m => ?_⟩
  · simp only [smul_eq_mul, map_mul, e.apply_symm_apply, he, c.map_smulₛₗ]
    exact ν.map_smul (Ideal.Quotient.mk _ (φ r)) (Ideal.toCotangent _ (c y))
  · simp [show c y = 0 from Subtype.ext m]

theorem nakayama [IsNoetherianRing (R ⧸ I)] [q : 𝔮.IsPrime] (l : I ≤ 𝔮) (h : 𝔮 ≤ sat (I ⊔ 𝔮 ^ 2) 𝔮) : sat I 𝔮 = 𝔮 := by
  have := Ideal.map_isPrime_of_surjective mk_surjective (Ideal.mk_ker.trans_le l)
  let M := (𝔮.map (Ideal.Quotient.mk I)).primeCompl
  let φ : R →+* Localization.AtPrime (𝔮.map (Ideal.Quotient.mk I)) := (algebraMap _ _).comp (Ideal.Quotient.mk I)
  have z : 𝔮.map φ ≤ I.map φ := Submodule.le_of_le_smul_of_le_jacobson_bot (I := 𝔮.map φ) (IsNoetherian.noetherian _)
    (by rw [← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal]; exact maximalIdeal_le_jacobson _) (Ideal.map_le_iff_le_comap.2 fun r m => by
      obtain ⟨u, n, m⟩ := (mem_sat q).1 (h m)
      have := Ideal.mem_map_of_mem φ m
      rw [map_mul, Ideal.map_sup, pow_two, Ideal.map_mul] at this
      exact Ideal.mem_comap.2 <| (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units (Localization M) (⟨_, mt (Ideal.mem_quotient_iff_mem l).1 n⟩ : M))).1 this)
  rw [← Ideal.map_map (I := I), Ideal.map_quotient_self, Ideal.map_bot] at z
  refine (sat_le q l le_rfl).antisymm fun r m => ?_
  obtain ⟨⟨u, n⟩, e⟩ := (IsLocalization.map_eq_zero_iff M (Localization M) (Ideal.Quotient.mk I r)).1 (z (Ideal.mem_map_of_mem φ m))
  obtain ⟨u, rfl⟩ := mk_surjective u
  exact (mem_sat q).2 ⟨u, mt (Ideal.mem_quotient_iff_mem l).2 n, eq_zero_iff_mem.1 e⟩

theorem exists_det [IsDomain B] {c : ℕ} (v : ι → Fin c → B) (h : ∀ a : Fin c → B, (∀ x, ∑ i, a i * v x i = 0) → ∀ i, a i = 0) :
    ∃ x : Fin c → ι, (Matrix.of fun k i => v (x k) i).det ≠ 0 := by
  induction c with
  | zero => exact ⟨![], by simp⟩
  | succ c ih =>
    obtain ⟨x, n⟩ := ih (fun x i => v x i.succ) fun a e i => h (Fin.cons 0 a) (by simpa [Fin.sum_univ_succ] using e) i.succ
    by_contra! z
    refine n ?_
    simpa using h (fun i => (-1) ^ i.1 * (Matrix.of fun k l => v (x k) (i.succAbove l)).det) (fun y => by
      rw [← z (Fin.cons y x), Matrix.det_succ_row_zero]; exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _) 0

variable {p : ℕ} [P : Fact p.Prime] [IsScal p O]

variable (O) in
theorem nat_notMem [Algebra O R] [q : 𝔮.IsPrime] (h : (p : R) ∉ 𝔮) {m : ℕ} (n : m ≠ 0) : (m : R) ∉ 𝔮 := fun k => by
  have : 𝔮.comap (algebraMap O R) = maximalIdeal O := eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance fun e => by
    exact n (Nat.cast_eq_zero.1 (e.le (show (m : O) ∈ _ by rwa [Ideal.mem_comap, map_natCast]))))
  exact h (by simpa using this.ge (IsScal.p_mem (O := O)))

theorem mem_sq {σ : Type} {I 𝔮 : Ideal (Ser O σ)} [IsNoetherianRing (_ ⧸ I)] [q : 𝔮.IsPrime] (l : I ≤ 𝔮) (h : (p : Ser O σ) ∉ 𝔮) {x} (m : x ∈ 𝔮)
    (H : ∀ d ∈ Tan (mkₐ O 𝔮) I, d x = 0) : x ∈ sat (I ⊔ 𝔮 ^ 2) 𝔮 := by_contra fun n => by
  obtain ⟨ν, a, b⟩ := exists_normal l ⟨x, m⟩ n
  have k : RingHom.ker (mkₐ O 𝔮) = 𝔮 := Ideal.mk_ker
  have N := isNoetherianRing_of_surjective _ _ _ (factor_surjective l)
  have := Ser.isCompleteNoetherianLocal_series_quotient q.ne_top
  have : IsNoetherianRing (_ ⧸ RingHom.ker (mkₐ O 𝔮)) := by rwa [k]
  have : CharZero (_ ⧸ 𝔮) := charZero_of_inj_zero fun m e => by_contra fun n => nat_notMem O h n (eq_zero_iff_mem.1 (by rwa [map_natCast]))
  have : IsLocalHom (mkₐ O 𝔮) := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔮) mk_surjective).1⟩
  obtain ⟨d, t, u, u0, e⟩ := exists_tan_of_normal (mkₐ O 𝔮) (show RingHom.ker (mkₐ O 𝔮) →ₛₗ[Ideal.Quotient.mk 𝔮] _ ⧸ 𝔮 from ν.comp (Submodule.inclusion k.le))
  exact mul_ne_zero u0 a ((e ⟨x, k.ge m⟩).symm.trans (H d ⟨t.1, fun y m => (e ⟨y, k.ge (l m)⟩).trans (mul_eq_zero_of_right _ (b ⟨y, l m⟩ m))⟩))

theorem distant_of {D : Setting p} {n} {J J' 𝔮 : Ideal (𝕋 O D.K n)} [IsNoetherianRing (_ ⧸ J')] [Algebra O B] [IsDomain B] [Fintype ι] {f : 𝕋 O D.K n →ₐ[O] B}
    (k : ∀ r, f r = 0 ↔ r ∈ 𝔮) (h : (p : B) ≠ 0) (l : J ≤ 𝔮) (l' : J' ≤ 𝔮) (d : ι → 𝕋 O D.K n →ₗ[O] B) (t : ∀ i, d i ∈ Tan f J')
    (H : ∀ a : ι → B, (∀ x ∈ J, ∑ i, a i * d i x = 0) → ∀ i, a i = 0) : Distant J J' 𝔮 (Fintype.card ι) := by
  have : 𝔮.IsPrime := (Ideal.ext k : RingHom.ker f = 𝔮) ▸ RingHom.ker_isPrime f
  let e := Fintype.equivFin ι
  obtain ⟨x, ne⟩ := exists_det (fun (x : J) i => d (e.symm i) x) fun a z => e.surjective.forall.2 <| H _ fun x m => by simpa [← e.sum_comp] using z ⟨x, m⟩
  refine ⟨x, exists_det (fun (d : Tan (mkₐ O 𝔮) J') i => d.1 (x i).1) <| mk_surjective.comp_left.forall.2 fun a z i => ?_⟩
  have m := mem_sq l' (by rwa [← k, map_natCast]) (sum_mem (t := .univ) fun i _ => 𝔮.mul_mem_left (a i) (l (x i).2)) fun d t => by
    simpa [t.1, fun i => eq_zero_iff_mem.2 (l (x i).2)] using z ⟨d, t⟩
  refine eq_zero_iff_mem.2 ((k _).1 (congrFun (Matrix.eq_zero_of_vecMul_eq_zero (v := fun i => f (a i)) ne (funext fun j => ?_)) i))
  have t := t (e.symm j)
  simpa [t.1, fun i => (k _).2 (l (x i).2), Matrix.vecMul, dotProduct] using (sat_le_jet t k (sup_le (fun r m => ⟨(k r).2 (l' m), t.2 r m⟩) (sq_le_jet t k)) m).2

end ArtinAllFields.EF.RankInduction₂.LociLemmas
