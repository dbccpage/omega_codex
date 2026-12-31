import Gln.ArtinConjecture.AllFields.PatchedComplexes.OneModule.ExactPairs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
namespace ArtinAllFields.CyclicPatchedModules.LocalRingTheory
open Ideal IsLocalRing ArtinSoluble
variable {A B : Type} [CommRing A] [CommRing B] {I J T : Ideal A} {f : A →+* B} {x : A}

theorem loc_quot [IsLocalRing A] (h : I ≠ ⊤) : IsLocalRing (A ⧸ I) :=
  have := Quotient.nontrivial_iff.2 h
  .of_surjective' _ Ideal.Quotient.mk_surjective

theorem cm_sup : IsCM ((A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) ↔ IsCM (A ⧸ I ⊔ J) :=
  ⟨fun _ => .of_equiv (DoubleQuot.quotQuotEquivQuotSup I J), fun _ => .of_equiv (DoubleQuot.quotQuotEquivQuotSup I J).symm⟩

theorem reg_sup : Reg (J.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I x) ↔ Reg (I ⊔ J) x := by
  simp only [Reg, Ideal.Quotient.mk_surjective.forall, ← map_mul, mem_quotient_iff_mem_sup, sup_comm]

theorem ann_sup {y : A} : Ann (J.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I x) (Ideal.Quotient.mk I y) ↔ Ann (I ⊔ J) x y := by
  rw [Ann, ← Set.image_singleton, ← map_span, ← Ideal.map_sup, Ann, sup_assoc]
  simp only [Ideal.Quotient.mk_surjective.forall, ← map_mul, mem_quotient_iff_mem_sup, sup_comm I]

theorem min_sup (h : T ≤ I.radical) : (I ⊔ T).minimalPrimes = I.minimalPrimes := by
  rw [← radical_minimalPrimes, (radical_le_radical_iff.2 (sup_le le_radical h)).antisymm (radical_mono le_sup_left), radical_minimalPrimes]

theorem root_mem {p k : ℕ} (hp : p.Prime) (m : (p : A) ∈ I) (h : x ^ p ^ k = 1) : (x - 1) ^ p ^ k ∈ I := by
  obtain ⟨w, hw⟩ := exists_add_pow_prime_pow_eq hp 1 (x - 1) k
  rw [add_sub_cancel, h, one_pow] at hw
  exact mem_of_dvd _ ⟨-(x - 1) * w, by linear_combination -hw⟩ m

variable [IsNoetherianRing A]

theorem reg_of_radical (cm : IsCM (A ⧸ I)) (h : T ≤ I.radical) (r : Reg (I ⊔ T) x) : Reg I x := fun _ hy =>
  IsCM.mem_of_minimalPrimes I fun _ hP => ⟨x, fun hx =>
    let ⟨z, n, m⟩ := exists_mul_mem_of_mem_minimalPrimes ((min_sup h).ge hP) hx; n (r z m), hy⟩

variable [IsLocalRing A]

theorem height_of_dim [IsCM A] (hI : I ≠ ⊤) (hJ : J ≠ ⊤) (k : ℕ) (h : ringKrullDim (A ⧸ J) + k = ringKrullDim (A ⧸ I)) :
    J.height = I.height + k := by
  have := loc_quot hJ
  have e := (IsCM.height_add_dim hJ).trans (IsCM.height_add_dim hI).symm
  rw [← h, ← maximalIdeal_height_eq_ringKrullDim, add_comm _ (k : WithBot ℕ∞), ← add_assoc] at e
  exact ENat.add_left_injective_of_ne_top (maximalIdeal (A ⧸ J)).height_ne_top_of_isPrime (WithBot.coe_injective e)

theorem height_reg [IsCM A] (hI : I ≤ maximalIdeal A) (m : x ∈ maximalIdeal A) (r : Reg I x) : (I ⊔ span {x}).height = I.height + 1 := by
  have ne {J} : J ≤ maximalIdeal A → J ≠ ⊤ := ne_top_of_le_ne_top IsPrime.ne_top'
  have := loc_quot (ne hI)
  refine height_of_dim (ne hI) (ne (sup_le hI ((span_singleton_le_iff_mem _).2 m))) 1 ?_
  rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I _), map_span, Set.image_singleton]
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors (OneModule₂.reg_quot.1 r)
    ((map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).le (mem_map_of_mem _ m))

omit [IsNoetherianRing A] [IsLocalRing A] in
theorem height_min_zero (h : J ∈ I.minimalPrimes) : (J.map (Ideal.Quotient.mk I)).height = 0 := by
  obtain ⟨Q, hQ, rfl⟩ := minimalPrimes_eq_comap.le h
  have := hQ.1.1
  rwa [map_comap_of_surjective _ Ideal.Quotient.mk_surjective, height_eq_zero_iff]

theorem height_min [IsCM A] (cm : IsCM (A ⧸ I)) (h : J ∈ I.minimalPrimes) : J.height = I.height := by
  have ne := ne_top_of_le_ne_top h.1.1.ne_top h.1.2
  have := loc_quot ne
  have z := height_min_zero h
  have e := IsCM.height_add_dim (I := J.map (Ideal.Quotient.mk I)) fun e => by simp [e] at z
  rw [z, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE h.1.2)] at e
  simpa using height_of_dim ne h.1.1.ne_top 0 (by simpa using e)

variable [IsNoetherianRing B]

theorem height_map [IsCM A] (fl : f.Flat) (cm : IsCM (A ⧸ I)) (ne : I.map f ≠ ⊤) : (I.map f).height = I.height := by
  algebraize [f]
  have H : ∀ Q ∈ (I.map f).minimalPrimes, Q.height = I.height := fun Q h => by
    have := h.1.1
    have le : I ≤ Q.under A := le_comap_of_map_le h.1.2
    rw [height_eq_height_add_of_liesOver_of_hasGoingDown (Q.under A) Q, height_min_zero, add_zero]
    · refine height_min cm ⟨⟨inferInstance, le⟩, fun P hP l => ?_⟩
      have := hP.1
      obtain ⟨Q', l', pr, ⟨rfl⟩⟩ := exists_ideal_le_liesOver_of_le Q l
      exact comap_mono (h.2 ⟨pr, map_le_of_le_comap hP.2⟩ l')
    · exact ⟨⟨this, map_comap_le⟩, fun P hP => h.2 ⟨hP.1, (map_mono le).trans hP.2⟩⟩
  obtain ⟨Q, h⟩ := nonempty_minimalPrimes ne
  rw [height_eq_inf_minimalPrimes]
  exact le_antisymm (iInf₂_le_of_le Q h (H Q h).le) (le_iInf₂ fun Q h => (H Q h).ge)

variable [IsLocalRing B]

theorem cm_iff (fl : f.Flat) (l : IsLocalHom f) : IsCM B ↔ IsCM A ∧ IsCM (B ⧸ (maximalIdeal A).map f) := by
  algebraize [f]
  have : IsLocalHom (algebraMap A B) := l
  exact IsCM.iff_flat A B

theorem cm_map_local [h : IsCM B] (fl : f.Flat) (l : IsLocalHom f) (cm : IsCM (A ⧸ I)) (ne : I.map f ≠ ⊤) : IsCM (B ⧸ I.map f) := by
  have n : I ≠ ⊤ := fun e => ne (by rw [e, Ideal.map_top])
  have := loc_quot ne
  have := loc_quot n
  have e : (maximalIdeal (A ⧸ I)).map (quotientMap (I.map f) f le_comap_map) = ((maximalIdeal A).map f).map (Ideal.Quotient.mk _) := by
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, map_map, map_map]; rfl
  refine (cm_iff (Stalk.flat_quotient fl I) (((local_hom_TFAE (quotientMap (I.map f) f le_comap_map)).out 1 3).2 ?_)).2 ⟨cm, ?_⟩
  · rw [e, ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    exact map_mono (map_maximalIdeal_le f)
  · rw [e, cm_sup, sup_eq_right.2 (map_mono (le_maximalIdeal n))]
    exact ((cm_iff fl l).1 h).2

omit [IsLocalRing A] in
theorem cm_map [IsCM B] (fl : f.Flat) (cm : IsCM (A ⧸ I)) (ne : I.map f ≠ ⊤) : IsCM (B ⧸ I.map f) := by
  let P := (maximalIdeal B).comap f
  obtain ⟨g, e⟩ : ∃ g : Localization.AtPrime P →+* B, g.comp (algebraMap A _) = f :=
    ⟨IsLocalization.lift (M := P.primeCompl) (g := f) fun x => not_not.1 x.2, IsLocalization.lift_comp _⟩
  have k (I : Ideal A) : I.map f = (I.map (algebraMap A _)).map g := by rw [map_map, e]
  rw [k] at ne ⊢
  refine cm_map_local ?_ (((local_hom_TFAE g).out 1 3).2 ?_) (.of_isLocalization (Algebra.algebraMapSubmonoid (A ⧸ I) P.primeCompl)) ne
  · algebraize [f, g]
    have : IsScalarTower A (Localization.AtPrime P) B := .of_algebraMap_eq' e.symm
    exact (Module.flat_iff_of_isLocalization _ P.primeCompl B).2 fl
  · rw [← Localization.AtPrime.map_eq_maximalIdeal, ← k]
    exact map_comap_le

variable (f) in
structure Rel (𝔟 : Ideal B) : Prop where
  loc : IsLocalHom f
  ne : 𝔟 ≠ ⊤
  flat : ((Ideal.Quotient.mk 𝔟).comp f).Flat
  cm : IsCM (B ⧸ 𝔟)

namespace Rel
variable {𝔟 : Ideal B} (h : Rel f 𝔟) {L : B}
include h

theorem loc' : IsLocalHom ((Ideal.Quotient.mk 𝔟).comp f) := by
  have := loc_quot h.ne
  have := h.loc
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := 𝔟))
  infer_instance

theorem cm_sup (cm : IsCM (A ⧸ I)) (ne : I ≠ ⊤) : IsCM (B ⧸ I.map f ⊔ 𝔟) := by
  have := loc_quot h.ne
  have := h.loc'
  have := h.cm
  rw [sup_comm, ← LocalRingTheory.cm_sup, map_map]
  exact cm_map h.flat cm ((map_mono (le_maximalIdeal ne)).trans_lt (map_maximalIdeal_lt_top _)).ne

theorem reg (r : Reg I x) : Reg (I.map f ⊔ 𝔟) (f x) := by
  let _ := ((Ideal.Quotient.mk 𝔟).comp f).toAlgebra
  have : Module.Flat A (B ⧸ 𝔟) := h.flat
  rw [sup_comm, ← reg_sup, map_map]
  exact fun _ => FlatColon.mem r

theorem flat_sup (I : Ideal A) : ∃ g : A ⧸ I →+* B ⧸ I.map f ⊔ 𝔟, g.Flat ∧ ∀ a, g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := by
  rw [sup_comm]
  let e := (quotEquivOfEq (map_map f _).symm).trans (DoubleQuot.quotQuotEquivQuotSup 𝔟 (I.map f))
  exact ⟨_, (Stalk.flat_quotient h.flat I).comp (.of_bijective (f := e.toRingHom) e.bijective), fun _ => rfl⟩

theorem cut {T : Ideal B} (nil : T ≤ ((maximalIdeal A).map f).radical) (m : L ∈ maximalIdeal B) (r : Reg ((maximalIdeal A).map f ⊔ 𝔟 ⊔ T) L) :
    Rel f (𝔟 ⊔ span {L}) ∧ ∀ I : Ideal A, Reg (I.map f ⊔ 𝔟) L := by
  have := loc_quot h.ne
  let _ := ((Ideal.Quotient.mk 𝔟).comp f).toAlgebra
  have : Module.Flat A (B ⧸ 𝔟) := h.flat
  have : IsLocalHom (algebraMap A (B ⧸ 𝔟)) := h.loc'
  have k (I : Ideal A) : Reg (I.map f ⊔ 𝔟) L ↔ Reg (I.map (algebraMap A (B ⧸ 𝔟))) (Ideal.Quotient.mk 𝔟 L) := by
    rw [sup_comm, ← reg_sup, map_map]; rfl
  replace r := (k _).1 (reg_of_radical (h.cm_sup (inferInstanceAs (IsCM (IsLocalRing.ResidueField A))) IsPrime.ne_top')
    (nil.trans (radical_mono le_sup_left)) r)
  have H (I) := (k I).2 fun _ => FlatColon.regular (map_maximalIdeal_lt_top _).ne r
  refine ⟨⟨h.loc, ne_top_of_le_ne_top IsPrime.ne_top' (sup_le (le_maximalIdeal h.ne) ((span_singleton_le_iff_mem _).2 m)), ?_,
    OneModule₂.cm_down (by simpa using H ⊥) h.cm⟩, H⟩
  have fl := (IsCM.flat_quotient (A := A) (l := [Ideal.Quotient.mk 𝔟 L]) ((RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).2
    ((isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 r))).2
  let e := (quotEquivOfEq (I := ofList [Ideal.Quotient.mk 𝔟 L]) (by simp [map_span])).trans (DoubleQuot.quotQuotEquivQuotSup 𝔟 (span {L}))
  exact (RingHom.flat_algebraMap_iff.2 fl).comp (.of_bijective (f := e.toRingHom) e.bijective)

end Rel
end ArtinAllFields.CyclicPatchedModules.LocalRingTheory
