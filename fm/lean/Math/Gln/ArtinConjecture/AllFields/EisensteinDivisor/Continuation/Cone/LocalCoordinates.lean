import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.RegularityDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
namespace ArtinAllFields.EisensteinContinuation₃.ConeAux
open IsLocalRing Matrix
variable {Λ R U ι : Type} [CommRing Λ] [CommRing R] [Fintype ι] {𝔶 𝔤 I N : Ideal Λ} {x y p : Λ}

theorem mem_ideal {ι : Type} (τ : ι → Λ) (i : ι) : τ i ∈ ideal τ := Ideal.subset_span ⟨i, rfl⟩

theorem ideal_le {ι : Type} {τ : ι → Λ} : ideal τ ≤ I ↔ ∀ i, τ i ∈ I := Ideal.span_le.trans Set.range_subset_iff

theorem ideal_cons {k : ℕ} (τ : Fin k → Λ) : ideal (vecCons p τ) = Ideal.span {p} ⊔ ideal τ := by
  rw [ideal, range_cons, Ideal.span_union]

theorem ideal_nil : ideal (![] : Fin 0 → Λ) = ⊥ := by simp

theorem height_le [IsNoetherianRing Λ] {τ : ι → Λ} (h : I ∈ (ideal τ).minimalPrimes) : I.height ≤ Fintype.card ι := by
  classical
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := Finset.univ.image τ) (by simpa using h)).trans
    (Nat.cast_le.2 Finset.card_image_le)

theorem coord_regular {τ : ι → R} (h : IsCoord τ) : IsRegularLocalRing (R ⧸ ideal τ) :=
  let ⟨_, a, b⟩ := h; RegularLocalRings.Indep.quotient ⟨a, b⟩

theorem coord_prime {τ : ι → R} (h : IsCoord τ) : (ideal τ).IsPrime :=
  have := coord_regular h; (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain _)

theorem coord_height {τ : ι → R} (h : IsCoord τ) : (ideal τ).height = Fintype.card ι :=
  let ⟨_, a, b⟩ := h; RegularLocalRings.Indep.height ⟨a, b⟩

theorem map_ideal {ι : Type} (f : Λ →+* R) (τ : ι → Λ) : (ideal τ).map f = ideal fun i => f (τ i) := by
  rw [Ideal.map_span, ← Set.range_comp]; rfl

theorem coord_quot {k : ℕ} {τ : Fin (k + 1) → Λ} (h : IsCoord τ) [IsRegularLocalRing R] (f : Λ →+* R)
    (sur : Function.Surjective f) (ker : RingHom.ker f = Ideal.span {τ 0}) : IsCoord fun i : Fin k => f (τ i.succ) := by
  obtain ⟨_, mem, ind⟩ := h
  refine ⟨inferInstance, ?_⟩
  rw [← map_maximalIdeal_of_surjective f sur]
  refine ⟨fun i => Ideal.mem_map_of_mem _ (mem _), fun c hc i => ?_⟩
  obtain ⟨c, rfl⟩ := sur.comp_left c
  simp only [Function.comp_apply, ← map_mul, ← map_sum] at hc
  rw [← Ideal.map_pow, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' f sur, ker, sup_comm, Ideal.mem_span_singleton_sup] at hc
  obtain ⟨a, b, hb, e⟩ := hc
  exact Ideal.mem_map_of_mem _ (ind (vecCons (-a) c) (by simpa [Fin.sum_univ_succ, ← e]) i.succ)

theorem coordAt_le {τ : ι → Λ} (h : CoordAt 𝔶 τ) : ideal τ ≤ 𝔶 :=
  let ⟨_, _, a, _⟩ := h; ideal_le.2 fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔶 _).1 (a i)

def Ind (der : U → Derivation ℤ Λ Λ) (𝔶 : Ideal Λ) (τ : ι → Λ) : Prop :=
  (∀ i, τ i ∈ 𝔶) ∧ ∀ c : ι → Λ ⧸ 𝔶, (∀ a, ∑ i, c i * Ideal.Quotient.mk 𝔶 (der a (τ i)) = 0) → ∀ i, c i = 0

variable {der : U → Derivation ℤ Λ Λ}

theorem Ind.coeff {τ c : ι → Λ} (h : Ind der 𝔶 τ) {p : ℕ} (hp : (p : Λ) ∈ 𝔶)
    (e : ∀ a, der a (x * p + ∑ i, c i * τ i) ∈ 𝔶) (i : ι) : c i ∈ 𝔶 := by
  have m := h.1
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_natCast] at hp e m ⊢
  exact h.2 (fun i => Ideal.Quotient.mk 𝔶 (c i)) (by simpa [hp, m] using e) i

variable [pr : 𝔶.IsPrime]

variable (𝔶 I) in
def loc : Ideal Λ := (I.map (algebraMap Λ (Localization.AtPrime 𝔶))).comap (algebraMap Λ _)

theorem mem_loc : x ∈ loc 𝔶 I ↔ MemAt 𝔶 I x :=
  IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔶.primeCompl _ _ _

theorem le_loc : I ≤ loc 𝔶 I := Ideal.le_comap_map

theorem loc_le_loc (h : I ≤ loc 𝔶 N) : loc 𝔶 I ≤ loc 𝔶 N := Ideal.comap_mono (Ideal.map_le_of_le_comap h)

theorem loc_mono (h : I ≤ N) : loc 𝔶 I ≤ loc 𝔶 N := loc_le_loc (h.trans le_loc)

theorem loc_le [g : 𝔤.IsPrime] (le : 𝔤 ≤ 𝔶) (h : I ≤ 𝔤) : loc 𝔶 I ≤ 𝔤 := fun _ hx =>
  let ⟨_, hs, e⟩ := mem_loc.1 hx; (g.mem_or_mem (h e)).resolve_left fun m => hs (le m)

theorem loc_self : loc 𝔶 𝔶 = 𝔶 := le_antisymm (loc_le le_rfl le_rfl) le_loc

theorem loc_cancel (hy : y ∉ 𝔶) (h : y * x ∈ loc 𝔶 I) : x ∈ loc 𝔶 I :=
  let ⟨_, hs, e⟩ := mem_loc.1 h; mem_loc.2 ⟨_, pr.mul_notMem hs hy, by rwa [mul_assoc]⟩

theorem map_loc : (loc 𝔶 I).map (algebraMap Λ (Localization.AtPrime 𝔶)) = I.map (algebraMap Λ _) :=
  Ideal.map_comap_map _ _

theorem loc_eq_iff : loc 𝔶 I = loc 𝔶 N ↔ I.map (algebraMap Λ (Localization.AtPrime 𝔶)) = N.map (algebraMap Λ _) :=
  ⟨fun h => by rw [← map_loc, h, map_loc], fun h => by rw [loc, h, loc]⟩

theorem loc_sup (h : loc 𝔶 I = loc 𝔶 N) (J : Ideal Λ) : loc 𝔶 (J ⊔ I) = loc 𝔶 (J ⊔ N) := by
  rw [loc_eq_iff, Ideal.map_sup, Ideal.map_sup, loc_eq_iff.1 h]

theorem loc_le_self (h : (loc 𝔶 I).IsPrime) : loc 𝔶 I ≤ 𝔶 := fun x hx =>
  by_contra fun e => h.one_notMem (loc_cancel e (by rwa [mul_one]))

theorem primeAt_of_loc (h : (loc 𝔶 I).IsPrime) : PrimeAt 𝔶 I :=
  ⟨le_loc.trans (loc_le_self h), fun _ _ m => (h.mem_or_mem (le_loc m)).imp mem_loc.1 mem_loc.1⟩

theorem map_prime (h : (loc 𝔶 I).IsPrime) : (I.map (algebraMap Λ (Localization.AtPrime 𝔶))).IsPrime := by
  rw [← map_loc]
  exact IsLocalization.isPrime_of_isPrime_disjoint 𝔶.primeCompl _ _ h (Set.disjoint_left.2 fun _ a b => a (loc_le_self h b))

theorem loc_minimal (h : (loc 𝔶 I).IsPrime) : loc 𝔶 I ∈ I.minimalPrimes :=
  ⟨⟨h, le_loc⟩, fun _ ⟨_, a⟩ b => loc_le (b.trans (loc_le_self h)) a⟩

theorem der_loc (d : Derivation ℤ Λ Λ) (h : x ∈ loc 𝔶 (Ideal.span {y})) (h0 : y ∈ N) (h1 : d y ∈ N) : d x ∈ loc 𝔶 N := by
  obtain ⟨s, hs, e⟩ := mem_loc.1 h
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 e
  have e := congrArg d e
  simp only [d.leibniz, smul_eq_mul] at e
  refine loc_cancel hs ?_
  rw [eq_sub_of_add_eq e]
  exact sub_mem (le_loc (add_mem (N.mul_mem_right _ h0) (N.mul_mem_left _ h1)))
    (Ideal.mul_mem_right _ _ (loc_mono (by simpa) h))

open RingTheory.Sequence in
theorem regular_snoc {l : List Λ} (h : IsWeaklyRegular (Localization.AtPrime 𝔶) (l.map (algebraMap Λ (Localization.AtPrime 𝔶))))
    (e : Ideal.ofList l = I) (hI : (loc 𝔶 I).IsPrime) (hx : x ∉ loc 𝔶 I) :
    IsWeaklyRegular (Localization.AtPrime 𝔶) ((l ++ [x]).map (algebraMap Λ (Localization.AtPrime 𝔶))) := by
  rw [List.map_append, isWeaklyRegular_append_iff, List.map_singleton, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem, ← Ideal.map_ofList, e, smul_eq_mul, Ideal.mul_top]
  exact ⟨h, fun y m => ((map_prime hI).mem_or_mem m).resolve_left hx⟩

theorem coordAt_prime {τ : ι → Λ} (h : CoordAt 𝔶 τ) : (loc 𝔶 (ideal τ)).IsPrime := by
  rw [loc, map_ideal]; exact (coord_prime h.2).comap _

theorem coordAt_height {τ : ι → Λ} (h : CoordAt 𝔶 τ) : (loc 𝔶 (ideal τ)).height = Fintype.card ι := by
  rw [loc, map_ideal, ← coord_height h.2]; exact IsLocalization.height_under 𝔶.primeCompl _

theorem coordAt_card {τ : ι → Λ} (h : CoordAt 𝔶 τ) : Fintype.card ι ≤ 𝔶.height :=
  coordAt_height h ▸ Ideal.height_mono (loc_le_self (coordAt_prime h))

theorem smooth_prime (h : CoordAt 𝔶 ![p]) : Prime (algebraMap Λ (Localization.AtPrime 𝔶) p) := by
  refine (Ideal.span_singleton_prime fun e => ?_).1 (by simpa [ideal] using coord_prime h.2)
  simpa using h.2.2.2 1 (by simp [e]) 0

theorem smooth_regular (h : CoordAt 𝔶 ![p]) :
    IsRegularLocalRing (_ ⧸ Ideal.span {algebraMap Λ (Localization.AtPrime 𝔶) p}) := by
  have := coord_regular h.2
  rwa [show (ideal fun i => algebraMap Λ (Localization.AtPrime 𝔶) (![p] i)) = Ideal.span {algebraMap Λ _ p} by simp [ideal]] at this

theorem regular_of_isLocalization [IsRegularLocalRing Λ] [Algebra Λ R] [IsLocalRing R] (M : Submonoid Λ)
    [IsLocalization M R] : IsRegularLocalRing R := by
  have := RegularLocalRings.isRegularRing Λ
  let P := (maximalIdeal R).comap (algebraMap Λ R)
  have : IsLocalization P.primeCompl R := IsLocalization.of_le M _
    (fun x hx e => e (IsLocalization.map_units R ⟨x, hx⟩)) fun x hx => not_not.1 hx
  exact .of_ringEquiv (Localization.algEquiv P.primeCompl R).toRingEquiv

theorem smooth_mono (h : CoordAt 𝔶 ![p]) [g : 𝔤.IsPrime] (le : 𝔤 ≤ 𝔶) (hp : p ∈ 𝔤) : CoordAt 𝔤 ![p] := by
  have key (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing B] (M : Submonoid A) (_ : IsLocalization M B)
      (_ : IsRegularLocalRing A) (x : A) (x0 : x ≠ 0) (_ : IsRegularLocalRing (A ⧸ Ideal.span {x}))
      (y : B) (e : y = algebraMap A B x) (m : y ∈ maximalIdeal B) : IsCoord fun _ : Fin 1 => y := by
    have := RegularLocalRings.isDomain A
    have : IsRegularLocalRing B := regular_of_isLocalization M
    let I := (Ideal.span {x}).map (algebraMap A B)
    have hI : I = Ideal.span {y} := by simp [I, Ideal.map_span, e]
    have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (by simpa [hI] using m)
    have : IsLocalRing (B ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsRegularLocalRing (B ⧸ I) := regular_of_isLocalization (Algebra.algebraMapSubmonoid (A ⧸ Ideal.span {x}) M)
    obtain ⟨k, τ, ind, eτ⟩ := RegularLocalRings.exists_indep I
    refine ⟨inferInstance, fun _ => m, fun c hc i u => ?_⟩
    rw [Fintype.sum_subsingleton _ i, Ideal.unit_mul_mem_iff_mem _ u, ← Ideal.span_singleton_le_iff_mem, ← hI, eτ, ideal_le] at hc
    have : IsEmpty (Fin k) := ⟨fun j => by simpa using ind.indep (Pi.single j 1) (by simpa [Pi.single_apply] using hc j) j⟩
    rw [Set.range_eq_empty, Ideal.span_empty, hI, Ideal.span_singleton_eq_bot, e, IsLocalization.map_eq_zero_iff M] at eτ
    obtain ⟨s, hs⟩ := eτ
    simpa [(mul_eq_zero.1 hs).resolve_right x0] using IsLocalization.map_units B s
  have le' : 𝔶.primeCompl ≤ 𝔤.primeCompl := fun _ a b => a (le b)
  let := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime 𝔶) (Localization.AtPrime 𝔤) _ _ le'
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime 𝔶) (Localization.AtPrime 𝔤) _ _ le'
  refine ⟨g, ?_⟩
  simpa using key _ _ _ (IsLocalization.isLocalization_of_submonoid_le (Localization.AtPrime 𝔶) (Localization.AtPrime 𝔤) _ _ le')
    h.2.1 _ (smooth_prime h).ne_zero (smooth_regular h) _ (IsScalarTower.algebraMap_apply _ _ _ p)
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔤 _).2 hp)

theorem exists_fibre (h : CoordAt 𝔶 ![p]) : ∃ (R : Type) (_ : CommRing R) (π : Λ →+* R), (∀ s ∉ 𝔶, IsUnit (π s)) ∧
    (∀ I : Ideal Λ, (I.map π).comap π = loc 𝔶 (Ideal.span {p} ⊔ I)) ∧
    ∀ (k : ℕ) (τ : Fin k → Λ), CoordAt 𝔶 (vecCons p τ) → IsCoord fun i => π (τ i) := by
  have := smooth_regular h
  refine ⟨_ ⧸ Ideal.span {algebraMap Λ (Localization.AtPrime 𝔶) p}, inferInstance, (Ideal.Quotient.mk _).comp (algebraMap Λ _),
    fun s hs => ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔶) 𝔶 s).2 hs).map (Ideal.Quotient.mk _), fun I => ?_,
    fun k τ c => coord_quot c.2 _ Ideal.Quotient.mk_surjective Ideal.mk_ker⟩
  rw [← Ideal.map_map, ← Ideal.comap_comap, Ideal.comap_map_quotientMk, loc, Ideal.map_sup, Ideal.map_span, Set.image_singleton]

theorem Ind.coordAt {k p : ℕ} {τ : Fin k → Λ} (h : Ind der 𝔶 τ) (sm : CoordAt 𝔶 ![(p : Λ)]) : CoordAt 𝔶 (vecCons (p : Λ) τ) := by
  have hp : (p : Λ) ∈ 𝔶 := coordAt_le sm (mem_ideal ![(p : Λ)] 0)
  have mx {x : Λ} := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔶) 𝔶 x).2
  refine ⟨pr, sm.2.1, Fin.cases (mx hp) fun i => mx (h.1 i), fun c hc => ?_⟩
  have tail (i : Fin k) : c i.succ ∈ maximalIdeal _ := by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite 𝔶.primeCompl c
    choose a ha using hb
    obtain ⟨s, hs, e⟩ : MemAt 𝔶 (𝔶 ^ 2) (∑ i, a i * vecCons (p : Λ) τ i) := by
      rw [← mem_loc, loc, Ideal.mem_comap, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
      simp only [map_sum, map_mul, ha, Algebra.smul_def, mul_assoc, ← Finset.mul_sum]
      exact Ideal.mul_mem_left _ _ hc
    simp only [Finset.mul_sum, ← mul_assoc, sq] at e
    rw [Fin.sum_univ_succ] at e
    have d {x} (hx : x ∈ 𝔶 * 𝔶) (a) : der a x ∈ 𝔶 := Submodule.mul_induction_on hx
      (fun x hx y hy => by simpa using add_mem (𝔶.mul_mem_right (der a y) hx) (𝔶.mul_mem_right (der a x) hy))
      fun x y hx hy => by simpa using add_mem hx hy
    have := mx ((pr.mem_or_mem (h.coeff hp (d e) i)).resolve_left hs)
    rwa [ha, Algebra.smul_def, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ b)] at this
  refine Fin.cases (sm.2.2.2 (fun _ => c 0) ?_ 0) tail
  rw [Fin.sum_univ_succ] at hc
  rw [Fin.sum_univ_one]
  exact (Ideal.add_mem_iff_left _ (Ideal.sum_mem _ fun i _ => by rw [sq]; exact Ideal.mul_mem_mul (tail i) (mx (h.1 i)))).1 hc

theorem ind_pair (hx : x ∈ 𝔶) (hy : y ∈ 𝔶) :
    Ind der 𝔶 ![x, y] ↔ ∃ a b, der a x * der b y - der b x * der a y ∉ 𝔶 := by
  simp only [Ind, Fin.forall_fin_two, Fin.sum_univ_two, cons_val_zero, cons_val_one, hx, hy, true_and]
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
  constructor
  · intro h
    by_contra! no
    have z (a) : Ideal.Quotient.mk 𝔶 (der a x) = 0 :=
      (h ![-Ideal.Quotient.mk 𝔶 (der a y), Ideal.Quotient.mk 𝔶 (der a x)] fun b => by simp; linear_combination no a b).2
    simpa [z] using h ![1, 0]
  · rintro ⟨a, b, ne⟩ c h
    constructor <;> refine mul_left_cancel₀ ne ?_
    · linear_combination Ideal.Quotient.mk 𝔶 (der b y) * h a - Ideal.Quotient.mk 𝔶 (der a y) * h b
    · linear_combination Ideal.Quotient.mk 𝔶 (der a x) * h b - Ideal.Quotient.mk 𝔶 (der b x) * h a

theorem loc_single (h : ∃ s ∉ 𝔶, ∃ s' ∉ 𝔶, s * x = s' * y) : loc 𝔶 (Ideal.span {x}) = loc 𝔶 (Ideal.span {y}) := by
  obtain ⟨s, hs, s', hs', e⟩ := h
  apply le_antisymm <;> refine loc_le_loc ((Ideal.span_singleton_le_iff_mem _).2 (mem_loc.2 ?_))
  · exact ⟨s, hs, Ideal.mem_span_singleton'.2 ⟨_, e.symm⟩⟩
  · exact ⟨s', hs', Ideal.mem_span_singleton'.2 ⟨_, e⟩⟩

theorem loc_pair (sm : CoordAt 𝔶 ![p]) {x' y' : Λ} {e : ℕ} (h : loc 𝔶 (Ideal.span {x}) = loc 𝔶 (Ideal.span {y}))
    (h' : loc 𝔶 (Ideal.span {x + p ^ e * x'}) = loc 𝔶 (Ideal.span {y + p ^ e * y'}))
    (nd : x ∉ loc 𝔶 (Ideal.span {p})) : loc 𝔶 (Ideal.span {x, x'}) = loc 𝔶 (Ideal.span {y, y'}) := by
  have key {A : Type} [CommRing A] [IsDomain A] {p x y x' y' : A} (hp : Prime p) (nd : ¬ p ∣ x) (h : x ∣ y)
      (h' : x + p ^ e * x' ∣ y + p ^ e * y') : Ideal.span {y, y'} ≤ Ideal.span {x, x'} := by
    obtain ⟨u, rfl⟩ := h
    obtain ⟨v, hv⟩ := h'
    obtain ⟨w, hw⟩ : p ^ e ∣ v - u := hp.pow_dvd_of_dvd_mul_left e nd ⟨y' - x' * v, by linear_combination -hv⟩
    exact Ideal.span_le.2 (Set.pair_subset (Ideal.mem_span_pair.2 ⟨u, 0, by ring⟩) (Ideal.mem_span_pair.2
      ⟨w, v, mul_left_cancel₀ (pow_ne_zero e hp.ne_zero) (by linear_combination -hv - x * hw)⟩))
  have := sm.2.1
  have := RegularLocalRings.isDomain (Localization.AtPrime 𝔶)
  rw [loc_eq_iff, le_antisymm_iff] at h h' ⊢
  simp only [loc, Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Set.image_pair, Ideal.span_singleton_le_span_singleton,
    Ideal.mem_span_singleton, map_add, map_mul, map_pow] at h h' nd ⊢
  exact ⟨key (smooth_prime sm) (fun d => nd (d.trans h.1)) h.1 h'.1, key (smooth_prime sm) nd h.2 h'.2⟩

end ArtinAllFields.EisensteinContinuation₃.ConeAux
