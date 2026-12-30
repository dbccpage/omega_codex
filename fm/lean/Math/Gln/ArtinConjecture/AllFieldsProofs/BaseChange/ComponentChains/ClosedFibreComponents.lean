import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.RegularSequences
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.RegularIwasawaAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ComponentChains.Height
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GoodComponentLevelChain
open ArtinSoluble Iwasawa IsLocalRing

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem mem_fib_of_eq_zero {A k G T : Type} [CommRing A] [CA.IsCNL A] [PComplete p A] [CommRing k] [CommGroup G] [TopologicalSpace G]
    [IsFiniteZpModule p G] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] {q : G →ₜ* T} {s : T →ₜ* G} (hs : ∀ x, q (s x) = x)
    (hq : ∀ g, IsOfFinOrder g ↔ q g = 1) (c : A →+* k) (hc : RingHom.ker c = maximalIdeal A) {x : Iwasawa A G}
    (hx : mapCoeff T c (push A q x) = 0) : x ∈ (maximalIdeal A).map (algebraMap A _) ⊔ augIdeal A (CommGroup.torsion G : Set G) := by
  have h2 : push A q x ∈ (maximalIdeal A).map (algebraMap A (Iwasawa A T)) := by
    rw [← hc, ← ker_mapCoeff _ (IsNoetherian.noetherian _)]
    exact hx
  have h3 : push A s (push A q x) ∈ (maximalIdeal A).map (algebraMap A (Iwasawa A G)) := by
    have := Ideal.mem_map_of_mem (push A s).toRingHom h2
    rwa [Ideal.map_map, show (push A s).toRingHom.comp (algebraMap A _) = algebraMap A _ from (push A s).comp_algebraMap] at this
  have h1 : x - push A s (push A q x) ∈ augIdeal A (CommGroup.torsion G : Set G) := by
    have : RingHom.ker (push A q) = augIdeal A (CommGroup.torsion G : Set G) := by
      rw [ker_push]; exact congrArg (augIdeal A) (Set.ext fun g => (hq g).symm)
    rw [← this, RingHom.mem_ker, map_sub, push_push, show q.comp s = ContinuousMonoidHom.id T from DFunLike.ext _ _ hs, push_id, sub_self]
  simpa using add_mem (Ideal.mem_sup_right (S := (maximalIdeal A).map (algebraMap A (Iwasawa A G))) h1) (Ideal.mem_sup_left h3)

variable {A G : Type} [CommRing A] [CA.IsCNL A] [PComplete p A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem notMem_fib_coef {x : Iwasawa ℤ_[p] G} (c : ℤ_[p] →+* A)
    (hx : x ∉ (maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] _) ⊔ augIdeal ℤ_[p] (CommGroup.torsion G : Set G)) :
    mapCoeff G c x ∉ (maximalIdeal A).map (algebraMap A _) ⊔ augIdeal A (CommGroup.torsion G : Set G) := fun h => by
  obtain ⟨m, q, s, hs, hq⟩ := IsFiniteZpModule.exists_torus (p := p) G
  have := charP_residueField (A := A) (p := p) Fact.out
  let π : Iwasawa A G →+* Iwasawa (ResidueField A) (Multiplicative (Fin m → ℤ_[p])) :=
    (mapCoeff (Multiplicative (Fin m → ℤ_[p])) (residue A)).comp (push A q).toRingHom
  have le : (maximalIdeal A).map (algebraMap A _) ⊔ augIdeal A (CommGroup.torsion G : Set G) ≤ RingHom.ker π := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => ?_) (augIdeal_le.2 fun g hg => ?_)
    · simp [π, RingHom.mem_ker, mapCoeff_algebraMap, (residue_eq_zero_iff a).2 ha]
    · simp [π, RingHom.mem_ker, (hq g).1 hg]
  have h0 : π (mapCoeff G c x) = 0 := le h
  simp only [π, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_mapCoeff, mapCoeff_mapCoeff] at h0
  rw [padic_hom_eq ((residue A).comp c) ((ZMod.castHom dvd_rfl (ResidueField A) : ZMod p →+* ResidueField A).comp PadicInt.toZMod),
    ← mapCoeff_mapCoeff] at h0
  have : CA.IsCNL ℤ_[p] := {}
  refine hx (mem_fib_of_eq_zero hs hq PadicInt.toZMod PadicInt.ker_toZMod ?_)
  exact (mapCoeff_injective (RingHom.injective _)) (h0.trans (map_zero _).symm)

include p in
theorem memAt_move {θ Θ z υ : Iwasawa A G} {m : ℕ} (hm : 0 < m)
    (hu : ∃ u : (Iwasawa A G)ˣ, θ - u * (z * υ) ^ m ∈ (maximalIdeal A).map (algebraMap A _) ⊔ augIdeal A (CommGroup.torsion G : Set G))
    {P : Ideal (Iwasawa A G)} [P.IsPrime] (hP : (maximalIdeal A).map (algebraMap A _) ⊔ augIdeal A (CommGroup.torsion G : Set G) ≤ P)
    (hυ : υ ∉ P) (hz : z ∉ (maximalIdeal A).map (algebraMap A _) ⊔ augIdeal A (CommGroup.torsion G : Set G))
    (H : ∀ Q ≤ P, Q ∈ ((maximalIdeal A).map (algebraMap A _) ⊔ augIdeal A (CommGroup.torsion G : Set G) ⊔ Ideal.span {z}).minimalPrimes →
      ArtinAllFields.BaseChange₃.MemAt Q (augIdeal A (CommGroup.torsion G : Set G) ⊔ Ideal.span {θ}) Θ) :
    ArtinAllFields.BaseChange₃.MemAt P (augIdeal A (CommGroup.torsion G : Set G) ⊔ Ideal.span {θ}) Θ := by
  obtain ⟨r, q, s, hs, hq⟩ := IsFiniteZpModule.exists_torus (p := p) G
  have := charP_residueField (A := A) (p := p) Fact.out
  let π₁ : Iwasawa A (Multiplicative (Fin r → ℤ_[p])) →+* Iwasawa (ResidueField A) (Multiplicative (Fin r → ℤ_[p])) := mapCoeff _ (residue A)
  let π : Iwasawa A G →+* Iwasawa (ResidueField A) (Multiplicative (Fin r → ℤ_[p])) := π₁.comp (push A q).toRingHom
  have sq : ∀ y, push A q (push A s y) = y := fun y => by
    rw [push_push, show q.comp s = ContinuousMonoidHom.id (Multiplicative (Fin r → ℤ_[p])) from DFunLike.ext _ _ hs, push_id]
  have hkq : RingHom.ker (push A q) = augIdeal A (CommGroup.torsion G : Set G) := by
    rw [ker_push]; exact congrArg (augIdeal A) (Set.ext fun g => (hq g).symm)
  have surj₁ : Function.Surjective π₁ := mapCoeff_surjective (p := p) residue_surjective
  have surj : Function.Surjective π := surj₁.comp fun y => ⟨_, sq y⟩
  have hk : ∀ x, π x = 0 ↔ x ∈ (maximalIdeal A).map (algebraMap A _) ⊔ augIdeal A (CommGroup.torsion G : Set G) := fun x => by
    refine ⟨mem_fib_of_eq_zero hs hq (residue A) (ker_residue (R := A)), fun h => ?_⟩
    refine (sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => ?_) (augIdeal_le.2 fun g hg => ?_) :
      _ ⊔ augIdeal A (CommGroup.torsion G : Set G) ≤ RingHom.ker π) h
    · simp [π, π₁, RingHom.mem_ker, mapCoeff_algebraMap, (residue_eq_zero_iff a).2 ha]
    · simp [π, π₁, RingHom.mem_ker, (hq g).1 hg]
  have le : RingHom.ker π ≤ P := fun x hx => hP ((hk x).1 hx)
  have hJ : (P.map π).IsPrime := Ideal.map_isPrime_of_surjective surj le
  have hPJ : (P.map π).comap π = P := (Ideal.comap_map_of_surjective _ surj _).trans (sup_eq_left.2 le)
  obtain ⟨u, hu⟩ := hu
  have hθ : π θ = π u * (π z * π υ) ^ m := by
    rw [← sub_eq_zero, ← map_mul, ← map_pow, ← map_mul, ← map_sub]
    exact (hk _).2 hu
  have hz0 : π z ≠ 0 := fun h => hz ((hk _).1 h)
  have hυ0 : π υ ≠ 0 := fun h => hυ (hP ((hk _).1 h))
  have hθ0 : π θ ≠ 0 := by
    rw [hθ]
    exact mul_ne_zero ((u.isUnit.map π).ne_zero) (pow_ne_zero _ (mul_ne_zero hz0 hυ0))
  have key : ArtinAllFields.BaseChange₃.MemAt ((P.map π).comap π₁) (Ideal.span (Set.range fun _ : Fin 1 => push A q θ)) (push A q Θ) := by
    refine ArtinAllFields.BaseChange₃.memAt_of_minimal (A := A) π₁ surj₁ ?_ _ _ (P.map π) (fun Q _ hQ hθQ => ?_) fun Q hle hQ hθQ hht => ?_
    · rw [show RingHom.ker π₁ = _ from ker_mapCoeff (residue A) (IsNoetherian.noetherian _), ker_residue]
    · rw [Nat.cast_one, Order.one_le_iff_ne_zero]
      intro e
      have := Ideal.eq_of_le_of_height_le ⊥ (bot_le : ⊥ ≤ Q) (by rw [e]; exact zero_le)
      exact hθ0 (by simpa [← this, π] using hθQ 0)
    · have hle' : Q.comap π ≤ P := (Ideal.comap_mono hle).trans hPJ.le
      have hzQ : π z ∈ Q := by
        have h1 : π u * (π z * π υ) ^ m ∈ Q := hθ ▸ hθQ 0
        have h2 := hQ.mem_of_pow_mem m ((hQ.mem_or_mem h1).resolve_left fun h => hQ.ne_top (Q.eq_top_of_isUnit_mem h (u.isUnit.map π)))
        exact (hQ.mem_or_mem h2).resolve_right fun h => hυ (hle' h)
      obtain ⟨t, ht, hmem⟩ := H (Q.comap π) hle' ⟨⟨inferInstance, sup_le (fun x hx => by
          rw [Ideal.mem_comap, (hk x).2 hx]; exact zero_mem _) ((Ideal.span_singleton_le_iff_mem _).2 hzQ)⟩, fun R hR hRQ => by
        have := hR.1
        have lR : RingHom.ker π ≤ R := fun x hx => hR.2 (Ideal.mem_sup_left ((hk x).1 hx))
        have hR' : (R.map π).IsPrime := Ideal.map_isPrime_of_surjective surj lR
        have hRR : (R.map π).comap π = R := (Ideal.comap_map_of_surjective _ surj _).trans (sup_eq_left.2 lR)
        have hRQ' : R.map π ≤ Q := Ideal.map_le_iff_le_comap.2 hRQ
        rcases hRQ'.lt_or_eq with hlt | heq
        · have h0 : (R.map π).height < (1 : ℕ∞) := (Ideal.height_strict_mono_of_isPrime hlt).trans_le (by rw [hht]; rfl)
          have h0 : (R.map π).height = 0 := Order.lt_one_iff.1 h0
          have hb := Ideal.eq_of_le_of_height_le ⊥ (bot_le : ⊥ ≤ R.map π) (by rw [h0]; exact zero_le)
          have : π z ∈ R.map π := Ideal.mem_map_of_mem π (hR.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self z)))
          exact (hz0 (by simpa [← hb] using this)).elim
        · rw [← hRR, heq]⟩
      refine ⟨push A q t, ht, ?_⟩
      have := Ideal.mem_map_of_mem (push A q).toRingHom hmem
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at this
      rw [show (augIdeal A (CommGroup.torsion G : Set G)).map (push A q).toRingHom = ⊥ from (Ideal.map_eq_bot_iff_le_ker _).2 hkq.ge,
        bot_sup_eq] at this
      rw [Set.range_const]
      simpa [map_mul] using this
  obtain ⟨t, ht, hmem⟩ := key
  rw [Set.range_const, Ideal.mem_span_singleton'] at hmem
  obtain ⟨a, ha⟩ := hmem
  refine ⟨push A s t, fun h => ht ?_, ?_⟩
  · have := Ideal.mem_map_of_mem π h
    simpa [π, sq] using this
  · have : push A s t * Θ - push A s a * θ ∈ augIdeal A (CommGroup.torsion G : Set G) := by
      rw [← hkq, RingHom.mem_ker, map_sub, map_mul, map_mul, sq, sq, ha, sub_self]
    simpa using add_mem (Ideal.mem_sup_left (T := Ideal.span {θ}) this)
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ (push A s a) (Ideal.mem_span_singleton_self θ)))

end ArtinAllFieldsProofs.GoodComponentLevelChain
