import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.IwasawaProductPrimes.PrimeBaseChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CompleteLocalDomainArc
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields

theorem prodEquiv_push_inr {p : ℕ} {A G H : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommGroup H]
    [TopologicalSpace H] [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] (x : Iwasawa A H) :
    prodEquiv A G H (push A (ContinuousMonoidHom.inr G H) x) = mapCoeff H (algebraMap A (Iwasawa A G)) x := by
  refine DFunLike.congr_fun (ringHom_ext' (p := p) (F := ((prodEquiv A G H).toAlgHom.comp
    (push A (ContinuousMonoidHom.inr G H))).toRingHom) (F' := mapCoeff H (algebraMap A (Iwasawa A G)))
    (pIdeal p (Iwasawa A G) H) (natCast_mem_adicIdeal H (Ideal.mem_span_singleton_self _)) (fun g => ?_) (fun a => ?_)
    fun g => ?_) x
  · change prodEquiv A G H (push A (ContinuousMonoidHom.inr G H) (of A g)) - 1 ∈ _
    rw [push_of, prodEquiv_of]
    simpa using of_sub_one_mem_adicIdeal (G := H) (Ideal.span {(p : Iwasawa A G)}) g
  · rw [mapCoeff_algebraMap]
    exact (AlgHom.commutes _ a).trans (IsScalarTower.algebraMap_apply A (Iwasawa A G) _ a)
  · simp

theorem isPrime_pair {p : ℕ} [Fact p.Prime] {O Γ Δ : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ]
    [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ]
    (P : Ideal (Iwasawa O Γ)) [P.IsPrime] (hP : (p : Iwasawa O Γ) ∈ P)
    (Q : Ideal (Iwasawa O Δ)) [Q.IsPrime] (hQ : (p : Iwasawa O Δ) ∈ Q) :
    (Ideal.span {(p : Iwasawa O (Γ × Δ))} ⊔ P.map (push O (ContinuousMonoidHom.inl Γ Δ)).toRingHom
      ⊔ Q.map (push O (ContinuousMonoidHom.inr Γ Δ)).toRingHom).IsPrime := by
  have hm : maximalIdeal O = Ideal.span {(p : O)} := IsCoef.maximalIdeal_eq
  have : IsAlgClosed (ResidueField O) := IsCoef.isAlgClosed (p := p)
  have hpk : (p : ResidueField O) = 0 := by
    rw [← map_natCast (residue O)]; exact (residue_eq_zero_iff _).2 (hm.ge (Ideal.mem_span_singleton_self _))
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hpk
  have : IsCNL (Iwasawa O Γ) := {}
  let R := Iwasawa O Γ
  let A := R ⧸ P
  have : IsCNL A := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  let φ : O →+* A := (Ideal.Quotient.mk P).comp (algebraMap O R)
  have hφ : ∀ a ∈ maximalIdeal O, φ a = 0 := fun a ha => by
    rw [hm, Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, map_natCast, ← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem.2 hP, zero_mul]
  let c : ResidueField O →+* A := Ideal.Quotient.lift _ φ hφ
  have hcφ : c.comp (residue O) = φ := RingHom.ext fun a => rfl
  have hc : Function.Surjective ((residue A).comp c) := fun z => by
    obtain ⟨w, rfl⟩ := residue_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
    refine ⟨residue O (aug O Γ x), Ideal.Quotient.eq.2 ?_⟩
    rw [show c (residue O (aug O Γ x)) = Ideal.Quotient.mk P (algebraMap O R (aug O Γ x)) from rfl, ← map_sub]
    have : IsLocalHom (Ideal.Quotient.mk P) := .of_surjective _ Ideal.Quotient.mk_surjective
    refine map_nonunit _ _ ?_
    rw [maximalIdeal_eq, mem_adicIdeal]
    simp [R]
  have : PComplete p (ResidueField O) := inferInstance
  have hsurj : Function.Surjective (mapCoeff Δ (residue O)) := mapCoeff_surjective residue_surjective
  have hker : RingHom.ker (mapCoeff Δ (residue O)) ≤ Q := by
    rw [ker_mapCoeff _ (IsNoetherian.noetherian _), ker_residue, hm, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.span_singleton_le_iff_mem]
    exact hQ
  let Q0 := Q.map (mapCoeff Δ (residue O))
  have : Q0.IsPrime := Ideal.map_isPrime_of_surjective hsurj hker
  have hcore : (Q0.map (mapCoeff Δ c)).IsPrime := isPrime_map (p := p) c hc Q0
  let T : Iwasawa O (Γ × Δ) →+* Iwasawa A Δ :=
    (mapCoeff Δ (Ideal.Quotient.mk P)).comp (prodEquiv O Γ Δ).toRingEquiv.toRingHom
  have hT : Function.Surjective T :=
    (mapCoeff_surjective Ideal.Quotient.mk_surjective).comp (prodEquiv O Γ Δ).surjective
  have hTP : RingHom.ker T ≤ P.map (push O (ContinuousMonoidHom.inl Γ Δ)).toRingHom := fun x hx => by
    have hx' : prodEquiv O Γ Δ x ∈ RingHom.ker (mapCoeff Δ (Ideal.Quotient.mk P)) := hx
    rw [ker_mapCoeff _ (IsNoetherian.noetherian _), Ideal.mk_ker] at hx'
    have := Ideal.mem_map_of_mem (prodEquiv O Γ Δ).symm.toRingEquiv.toRingHom hx'
    rw [Ideal.map_map] at this
    convert this using 2
    · refine RingHom.ext fun r => ?_
      simp [← prodEquiv_push_inl r]
    · simp
  have hTp : T (p : Iwasawa O (Γ × Δ)) = 0 := by
    rw [map_natCast, ← map_natCast (algebraMap A (Iwasawa A Δ)), ← map_natCast (Ideal.Quotient.mk P),
      Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]
  have h1 : (P.map (push O (ContinuousMonoidHom.inl Γ Δ)).toRingHom).map T = ⊥ := by
    rw [Ideal.map_map, Ideal.map_eq_bot_iff_le_ker]
    intro r hr
    simp [T, prodEquiv_push_inl, Ideal.Quotient.eq_zero_iff_mem.2 hr]
  have h2 : (Q.map (push O (ContinuousMonoidHom.inr Γ Δ)).toRingHom).map T = Q0.map (mapCoeff Δ c) := by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    refine RingHom.ext fun r => ?_
    simp [T, prodEquiv_push_inr, mapCoeff_mapCoeff, hcφ, φ, R, A]
  have hJ : Ideal.span {(p : Iwasawa O (Γ × Δ))} ⊔ P.map (push O (ContinuousMonoidHom.inl Γ Δ)).toRingHom
      ⊔ Q.map (push O (ContinuousMonoidHom.inr Γ Δ)).toRingHom = (Q0.map (mapCoeff Δ c)).comap T := by
    conv_rhs => rw [← h2]
    rw [Ideal.comap_map_of_surjective _ hT, ← RingHom.ker_eq_comap_bot]
    refine le_antisymm (sup_le (sup_le ?_ ?_) le_sup_left) (sup_le le_sup_right (hTP.trans (le_sup_right.trans le_sup_left)))
    · exact ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hTp)).trans le_sup_right
    · exact ((Ideal.map_eq_bot_iff_le_ker _).1 h1).trans le_sup_right
  rw [hJ]
  exact hcore.comap T

end ArtinAllFieldsProofs.CompleteLocalDomainArc
