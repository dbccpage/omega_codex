import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Germs
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DecompositionCharacterLifts
open IsLocalRing ArtinSoluble.CA ArtinAllFields ArtinAllFields.EF Function

theorem regular_quot {A : Type} [CommRing A] [IsRegularLocalRing A] {I : Ideal A} (le : I ≤ maximalIdeal A)
    (key : ∀ x ∈ I, x ∈ maximalIdeal A ^ 2 → x ∈ maximalIdeal A * I) : IsRegularLocalRing (A ⧸ I) := by
  classical
  obtain ⟨s, hs, min⟩ := exists_minimal_of_wellFoundedLT (fun s : Finset A => Ideal.span s = I) I.fg_of_isNoetherianRing
  have e : Ideal.span (Set.range (Subtype.val : s → A)) = I := by simpa using hs
  have m (i : s) : i.1 ∈ I := e.le (Ideal.subset_span ⟨i, rfl⟩)
  rw [← e]
  refine RegularLocalRings.Indep.quotient ⟨fun i => le (m i), fun c sq i => ?_⟩
  replace sq := key _ (sum_mem fun i _ => I.mul_mem_left _ (m i)) sq
  rw [← e] at sq
  obtain ⟨a, ha, q⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 sq
  rw [Finsupp.sum_fintype _ _ (by simp)] at q
  refine (Submodule.sub_mem_iff_left _ (ha i)).1 fun u => Finset.notMem_erase i.1 s (min ?_ (s.erase_subset i.1) i.2)
  have z : ∑ j, (c j - a j) * j.1 = 0 := by simp [sub_mul, ← q, -Finset.univ_eq_attach]
  rw [Fintype.sum_eq_add_sum_compl i, ← eq_neg_iff_add_eq_zero] at z
  have : i.1 ∈ Ideal.span (s.erase i.1 : Set A) := by
    rw [← Ideal.unit_mul_mem_iff_mem _ u, z]
    exact neg_mem (sum_mem fun j hj => Ideal.mul_mem_left _ _ (Ideal.subset_span (by simpa using hj)))
  refine (Submodule.span_insert_eq_span this).symm.trans ?_
  rwa [← Finset.coe_insert, Finset.insert_erase i.2]

variable {P : Type} [CommRing P] [IsRegularLocalRing P]

theorem regular_loc {K Q : Ideal P} [Q.IsPrime] (le : K ≤ Q) {u : P} (hu : u ∉ Q)
    (H : ∀ r ∈ K, r ∈ Q ^ 2 → u * r ∈ Q * K) :
    IsRegularLocalRing (Localization.AtPrime Q ⧸ K.map (algebraMap P (Localization.AtPrime Q))) := by
  have := RegularLocalRings.isRegularRing P
  have : IsRegularLocalRing (Localization.AtPrime Q) := IsRegularRing.isRegularLocalRing_localization Q
  have hmax : Q.map (algebraMap P (Localization.AtPrime Q)) = maximalIdeal _ := Localization.AtPrime.map_eq_maximalIdeal
  refine regular_quot (hmax ▸ Ideal.map_mono le) fun x xK xQ => ?_
  obtain ⟨⟨r, t⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl _).1 xK
  have rQ : algebraMap P (Localization.AtPrime Q) r ∈ (Q ^ 2).map (algebraMap P _) := by
    rw [Ideal.map_pow, hmax, ← hx]; exact Ideal.mul_mem_right _ _ xQ
  obtain ⟨v, hv, hv'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl _ _ _).1 rQ
  have m := Ideal.mem_map_of_mem (algebraMap P (Localization.AtPrime Q)) (H _ (K.mul_mem_left v r.2) hv')
  rw [Ideal.map_mul, hmax, map_mul, map_mul] at m
  rw [← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ t)]
  rw [← mul_assoc, ← hx, ← mul_assoc] at m
  refine (Ideal.unit_mul_mem_iff_mem _ ((((IsLocalization.AtPrime.isUnit_to_map_iff _ Q u).2 hu)).mul
    ((IsLocalization.AtPrime.isUnit_to_map_iff _ Q v).2 hv))).1 ?_
  convert m using 1
  ring

theorem regAt_of_pres {R : Type} [CommRing R] {J 𝔮 : Ideal R} (q : 𝔮.IsPrime) (le : J ≤ 𝔮) (π : P →+* R ⧸ J) (sπ : Surjective π)
    {u : R} (hu : u ∉ 𝔮) {u' : P} (eu : π u' = Ideal.Quotient.mk J u)
    (H : ∀ r ∈ RingHom.ker π, r ∈ ((𝔮.map (Ideal.Quotient.mk J)).comap π) ^ 2 →
      u' * r ∈ (𝔮.map (Ideal.Quotient.mk J)).comap π * RingHom.ker π) : RegAt J 𝔮 := by
  let Q := (𝔮.map (Ideal.Quotient.mk J)).comap π
  let K := RingHom.ker π
  have mem : ∀ {x r}, π x = Ideal.Quotient.mk J r → (x ∈ Q ↔ r ∈ 𝔮) := fun {x r} e => by
    change π x ∈ 𝔮.map _ ↔ _
    rw [e, Ideal.mem_quotient_iff_mem le]
  have : Q.IsPrime := by
    have : (𝔮.map (Ideal.Quotient.mk J)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    exact Ideal.comap_isPrime π _
  have KQ : K ≤ Q := fun x hx => by simp [Q, Ideal.mem_comap, show π x = 0 from hx]
  have reg := regular_loc KQ (fun h => hu ((mem eu).1 h)) H
  let A := Localization.AtPrime Q ⧸ K.map (algebraMap P (Localization.AtPrime Q))
  let α : P →+* A := (Ideal.Quotient.mk _).comp (algebraMap P (Localization.AtPrime Q))
  have αK : ∀ x ∈ K, α x = 0 := fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx)
  let ψ : R ⧸ J →+* A := RingHom.liftOfSurjective π sπ ⟨α, αK⟩
  have ψπ : ∀ x, ψ (π x) = α x := fun x => RingHom.liftOfRightInverse_comp_apply π _ _ ⟨α, αK⟩ x
  refine (LocalRingUniversalProperty.IsGerm.regAt (φ := ψ.comp (Ideal.Quotient.mk J)) ⟨q, fun {r} => ?_, fun y => ?_, fun {r} => ?_⟩).2 reg
  · obtain ⟨x, hx⟩ := sπ (Ideal.Quotient.mk J r)
    rw [RingHom.comp_apply, ← hx, ψπ, ← mem hx]
    have : IsLocalHom (Ideal.Quotient.mk (K.map (algebraMap P (Localization.AtPrime Q)))) :=
      .of_surjective _ Ideal.Quotient.mk_surjective
    exact (isUnit_map_iff (Ideal.Quotient.mk _) _).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ Q x)
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a, t⟩, e⟩ := IsLocalization.surj Q.primeCompl y
    obtain ⟨a', ha⟩ := Ideal.Quotient.mk_surjective (π a)
    obtain ⟨t', ht⟩ := Ideal.Quotient.mk_surjective (π t.1)
    refine ⟨a', t', fun h => t.2 ((mem ht.symm).2 h), ?_⟩
    simp only [RingHom.comp_apply, ha, ht, ψπ]
    rw [mul_comm]
    exact (map_mul _ _ _).symm.trans (congrArg _ e)
  · obtain ⟨x, hx⟩ := sπ (Ideal.Quotient.mk J r)
    rw [RingHom.comp_apply, ← hx, ψπ, LocalRingUniversalProperty.sat_iff q]
    refine Ideal.Quotient.eq_zero_iff_mem.trans ((IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl _ _ _).trans ⟨?_, ?_⟩)
    · rintro ⟨t, ht, m⟩
      obtain ⟨t', e⟩ := Ideal.Quotient.mk_surjective (π t)
      refine ⟨t', fun h => ht ((mem e.symm).2 h), Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
      rw [map_mul, e, ← hx, ← map_mul]; exact m
    · rintro ⟨t', ht, m⟩
      obtain ⟨t, e⟩ := sπ (Ideal.Quotient.mk J t')
      refine ⟨t, fun h => ht ((mem e).1 h), ?_⟩
      change π _ = 0
      rw [map_mul, e, hx, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact m

theorem of_derivations {K Q : Ideal P} (hQ : Q ≠ ⊤) (u : P)
    (H : ∀ N : Ideal P, Q * K ≤ N → N ≤ maximalIdeal P → (∃ m, maximalIdeal P ^ m ≤ N) →
      ∃ D : P →+ P ⧸ N, (∀ x, D x ∈ K.map (Ideal.Quotient.mk N)) ∧
        (∀ a b, D (a * b) = Ideal.Quotient.mk N a * D b + Ideal.Quotient.mk N b * D a) ∧
        ∀ k ∈ K, D k = Ideal.Quotient.mk N (u * k))
    (r : P) (rK : r ∈ K) (rQ : r ∈ Q ^ 2) : u * r ∈ Q * K := by
  let I := Q * K
  have IQ : I ≤ maximalIdeal P := Ideal.mul_le_left.trans (le_maximalIdeal hQ)
  have : Nontrivial (P ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun e => (maximalIdeal.isMaximal P).ne_top (top_le_iff.1 (e ▸ IQ))
  have : IsLocalRing (P ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot (R := P ⧸ I),
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (P ⧸ I)) (maximalIdeal.isMaximal _).ne_top, Submodule.mem_iInf]
  intro m
  let N := I ⊔ maximalIdeal P ^ (m + 1)
  obtain ⟨D, DV, Dmul, DK⟩ := H N le_sup_left (sup_le IQ (Ideal.pow_le_self m.succ_ne_zero)) ⟨m + 1, le_sup_right⟩
  have z : ∀ a ∈ Q, ∀ y ∈ K.map (Ideal.Quotient.mk N), Ideal.Quotient.mk N a * y = 0 := fun a ha y hy => by
    obtain ⟨k, hk, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact le_sup_left (a := I) (Ideal.mul_mem_mul ha hk)
  have D0 : D r = 0 := by
    rw [pow_two] at rQ
    refine Submodule.mul_induction_on rQ (fun a ha b hb => ?_) fun a b x y => by rw [map_add, x, y, add_zero]
    rw [Dmul, z a ha _ (DV b), z b hb _ (DV a), add_zero]
  rw [DK r rK, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup] at D0
  obtain ⟨a, ha, b, hb, e⟩ := D0
  rw [← e, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
  refine Ideal.pow_le_pow_right m.le_succ ?_
  rw [← IsLocalRing.map_maximalIdeal_of_surjective _ (Ideal.Quotient.mk_surjective (I := I)), ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hb

end ArtinAllFieldsProofs.DecompositionCharacterLifts
