import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerCone.LinearImages
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.PluckerVectors.Multilinearity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Polarisation.Conjugation
noncomputable section
namespace ArtinSoluble.L.Rep.PluckerCone
open Matrix Lines IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν] [Nonempty ν] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν R} {ℓ : ι → ν → R}

variable (K ν) in
abbrev PluckerIndex := Fin (half K ν) ↪o Fin (2 * half K ν)

section
variable [IsLocalRing R] (hS : Tame K S) (hQ : IsNew K S Q) (hW : W.IsRep A S) (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0)
include hS hQ hW hℓ

theorem isCone (hp : HasNoResidualInvariantsAboveP A W) (M : LModel A W S Q) {e} (he : Indep A W e) :
    IsCone (of fun I : PluckerIndex K ν => M.num Q ℓ (e ∘ I)) (forms A W S Q ℓ) := by
  have h := he.forms_eq hS hW hp hQ hℓ M
  rw [show M.delta ℓ e = (of fun I : PluckerIndex K ν => M.num Q ℓ (e ∘ I)).vecMulLinear from LinearMap.ext fun v => (vecMul_eq_sum v _).symm] at h
  exact ⟨h.1.trans (Set.range_comp _ _).symm, h.2⟩

theorem exists_cone (hp : HasNoResidualInvariantsAboveP A W) : ∃ N : Matrix (PluckerIndex K ν) (Finset ι) R,
    ∀ (A' R' : Type) [CommRing A'] [CA.IsCNL A'] [CommRing R'] [IsLocalRing R'] [Algebra A' R'] (j : A →+* A') [IsLocalHom j] (f : R →+* R'),
      (∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) → HasNoResidualInvariantsAboveP A' (W.map f) → IsCone (N.map f) (forms A' (W.map f) S Q fun i => f ∘ ℓ i) := by
  obtain ⟨M⟩ := nonempty_lModel hS hQ hW hℓ
  obtain ⟨e, he⟩ := exists_indep hS hW hp
  refine ⟨of fun I => M.num Q ℓ (e ∘ I), fun A' R' _ _ _ _ _ j _ f hf hp => ?_⟩
  obtain ⟨M', h⟩ := M.exists_map (hS.level.union (isPrimeSet_primes _ Q)) (Vec.stable_tame hS.level) (fun _ h => .inl h.1)
    (hW.mono Set.subset_union_left) j f hf
  convert isCone (ℓ := fun i => f ∘ ℓ i) hS hQ (Vec.isRep_map j hW f hf).1 (fun i => by simpa using (hℓ i).map f) hp M' (he.map j f hf) using 1
  exact Matrix.ext fun I J => (h _).symm.trans (congrArg _ (funext (Sum.rec (fun _ => rfl) fun i => by simp [Chain.map])))

theorem forms_level {P : κ → Marked p} (hP : IsNew K (S ∪ primes K Q) P) (u : ∀ i, IsUnit (1 - W (inK K (P i).φ)).det) :
    forms A W (S ∪ primes K P) Q ℓ = forms A W S Q ℓ := by
  refine subset_antisymm ?_ ?_ <;> rintro _ ⟨M, c, hc, rfl⟩
  · obtain ⟨M'⟩ := nonempty_lModel hS hQ hW hℓ
    obtain ⟨v, e⟩ := GModel.num_level hS hQ hW hℓ hP M' M
    exact e c hc ▸ Polar.smul_mem_forms hS.complex _ ⟨M', c, hc, rfl⟩
  obtain ⟨M'⟩ := nonempty_lModel (S := S ∪ primes K P) ⟨hS.odd, hS.complex, hS.level.union (isPrimeSet_primes _ P), hS.tame.mono fun _ => .imp_left .inl⟩
    ⟨hQ.deep, fun i => not_or_intro (hQ.not_mem i) (hP.disjoint (hS.level.union (isPrimeSet_primes _ Q)).stable · (.inr (hQ.isReps.mem i))), hQ.inj⟩
    (hW.mono Set.subset_union_left) hℓ
  obtain ⟨v, e⟩ := GModel.num_level hS hQ hW hℓ hP M M'
  obtain ⟨t, ht⟩ := (v.isUnit.mul (IsUnit.prod_univ_iff.2 u)).exists_left_inv
  have := Polar.smul_mem_forms (ℓ := ℓ) hS.complex t ⟨M', c, hc, rfl⟩
  rwa [e c hc, smul_smul, ht, one_smul] at this

theorem Near.shrink {d} (h : Near (forms A W S Q ℓ) d) (e : κ ↪ ι) {u : R} {d' : Finset κ → R} (k : ∀ J : Finset κ, d (J.map e) = u * d' J) (hu : IsUnit u) :
    Near (forms A W S (Q ∘ e) (ℓ ∘ e)) d' := by
  obtain ⟨u, rfl⟩ := hu
  obtain rfl : d' = (↑u⁻¹ : R) • (d ∘ Finset.map e) := by ext; simp [k]
  refine h.map _ _ ?_
  rintro _ ⟨M, c, hc, rfl⟩
  obtain ⟨M'⟩ := nonempty_lModel hS (hQ.comp e) hW fun i => hℓ (e i)
  obtain ⟨v, hv⟩ := GModel.num_comp hS hQ hW hℓ e M M'
  rw [show M.num Q ℓ c ∘ Finset.map e = (v : R) • M'.num (Q ∘ e) (ℓ ∘ e) c from funext (hv c hc), smul_smul]
  exact Polar.smul_mem_forms hS.complex _ ⟨M', c, hc, rfl⟩
end

theorem separates_of_big {W : MatRep K.toSubgroup ν k} {ℓ : ι → ν → k} (h : Regular A W S) (hQ : IsNew K S Q)
    (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) (big : Fintype.card (PluckerIndex K ν) ≤ (forms A W S Q ℓ).finrank k) : Separates A W S Q ℓ :=
  fun M _ he => vecMul_injective_iff.1 ((isCone h.toTame hQ h.rep hℓ h.hasNoResidualInvariants_of_regular M he).injective_iff.2 big)

theorem big_of_separates {W : MatRep K.toSubgroup ν k} {ℓ : ι → ν → k} (h : Regular A W S) (hQ : IsNew K S Q)
    (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) (s : Separates A W S Q ℓ) :
    Fintype.card (PluckerIndex K ν) ≤ (forms A W S Q ℓ).finrank k ∧ Nonempty ι := by
  obtain ⟨M⟩ := nonempty_lModel h.toTame hQ h.rep hℓ
  obtain ⟨e, he⟩ := exists_indep h.toTame h.rep h.hasNoResidualInvariants_of_regular
  refine ⟨(isCone h.toTame hQ h.rep hℓ h.hasNoResidualInvariants_of_regular M he).injective_iff.1 (vecMul_injective_iff.2 (s M e he)), not_isEmpty_iff.1 fun _ => ?_⟩
  have pos := Polar.half_pos (ν := ν) h.complex
  exact Nat.zero_ne_one <| congrArg (fun I : PluckerIndex K ν => (I ⟨0, pos⟩).1) <| Fintype.card_le_one_iff.1 ((s M e he).fintype_card_le_finrank.trans (by simp))
    (Fin.castLEOrderEmb (by omega)) ((Fin.succOrderEmb _).trans (Fin.castLEOrderEmb (by omega)))

end ArtinSoluble.L.Rep.PluckerCone
