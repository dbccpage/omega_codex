import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.Evaluation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.Tr.IwasawaLayers
open ArtinSoluble Iwasawa IsLocalRing Function RingTheory.Sequence TensorProduct

section
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {I : Ideal A}

theorem le_rad_quot [IsLocalRing (A ⧸ I)] {J : Ideal A} (h : maximalIdeal A ≤ (I ⊔ J).radical) :
    maximalIdeal (A ⧸ I) ≤ (J.map (Ideal.Quotient.mk I)).radical := by
  rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  simpa [Ideal.map_sup] using (Ideal.map_mono h).trans (Ideal.map_radical_le (Ideal.Quotient.mk I))

theorem seq_of_cm (cm : IsCM (A ⧸ I)) (ne : I ≠ ⊤) {l : List A} (dim : ringKrullDim (A ⧸ I) = l.length) (m : .ofList l ≤ maximalIdeal A)
    (h : maximalIdeal A ≤ (I ⊔ .ofList l).radical) : Seq I l := by
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have : IsLocalRing (A ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap A (A ⧸ I)) := .of_surjective _ Ideal.Quotient.mk_surjective
  refine seq_iff.1 ((isWeaklyRegular_map_algebraMap_iff (A ⧸ I) _ l).1
    (IsCM.isRegular (List.forall_mem_map.2 fun a ha => map_nonunit _ _ (m (Ideal.subset_span ha))) ?_).1)
  rw [← Ideal.map_ofList, Ideal.height_eq_inf_minimalPrimes, List.length_map]
  refine le_iInf₂ fun P hP => ?_
  rw [← (maximalIdeal.isMaximal _).eq_of_le hP.1.1.ne_top ((le_rad_quot h).trans (hP.1.1.radical_le_iff.2 hP.1.2))]
  exact WithBot.coe_le_coe.1 (maximalIdeal_height_eq_ringKrullDim.trans dim).ge

theorem rad_pow {a : A} (h : maximalIdeal A ≤ (I ⊔ .span {a}).radical) (j : ℕ) : maximalIdeal A ≤ (I ⊔ .span {a ^ j}).radical :=
  h.trans (Ideal.radical_le_radical_iff.2 (sup_le (le_sup_left.trans Ideal.le_radical)
    ((Ideal.span_singleton_le_iff_mem _).2 ⟨j, Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)⟩)))
end

variable {p j k : ℕ} [Fact p.Prime] {W W' R Λ Γ : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [PComplete p W]
  [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W'] [PComplete p W'] [CommRing R] {φ : W' →+* R} [CommGroup Λ]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (ι : W →+* W') (irr : Irreducible (p : W)) (hφ : IsTrunc φ p j) {I : Ideal (Iwasawa W Γ)}
include irr hφ

theorem map_max₀ : (maximalIdeal W).map ι = maximalIdeal W' := by simp [irr.maximalIdeal_eq, hφ.irreducible.maximalIdeal_eq, Ideal.map_span]
theorem map_max : (maximalIdeal _).map (mapCoeff Γ ι) = maximalIdeal _ := by
  rw [maximalIdeal_eq, maximalIdeal_eq, adicIdeal, adicIdeal, Ideal.map_sup, map_aug, ← map_max₀ ι irr hφ, Ideal.map_map, Ideal.map_map]
  congr 2; ext1; simp
theorem map_rad (h : maximalIdeal _ ≤ I.radical) : maximalIdeal _ ≤ (I.map (mapCoeff Γ ι)).radical :=
  (map_max ι irr hφ).ge.trans ((Ideal.map_mono h).trans (Ideal.map_radical_le _))

theorem Seq.regular {l} (h : Seq I l) (ne : I ≠ ⊤) (m : .ofList l ≤ maximalIdeal _) :
    IsRegular (_ ⧸ I.map (mapCoeff Γ ι)) (l.map (mapCoeff Γ ι)) := by
  let _ := ι.toAlgebra
  have : IsLocalHom (algebraMap W W') := ((local_hom_TFAE ι).out 1 3).2 (map_max₀ ι irr hφ).le
  have : FaithfulSMul W W' := (faithfulSMul_iff_algebraMap_injective ..).2 ((injective_iff_map_eq_zero ι).2 fun a e => by_contra fun ne => by
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ne irr
    simp [(u.isUnit.map ι).ne_zero, hφ.irreducible.ne_zero] at e)
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    ((Ideal.map_mono (le_maximalIdeal ne)).trans (map_max ι irr hφ).le))
  exact .of_isWeaklyRegular_of_mem_maximalIdeal _
    (List.forall_mem_map.2 fun a ha => (map_max ι irr hφ).le (Ideal.mem_map_of_mem _ (m (Ideal.subset_span ha)))) (seq_iff.2 (h.map (W' := W')))

theorem dvd_of_dvd (le : k ≤ j) {a : W} (h : (p : R) ^ k ∣ φ (ι a)) : (p : W) ^ k ∣ a := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c, rfl⟩ := hφ.surjective c
  have : (p : W') ^ k ∣ ι a - p ^ k * c := (pow_dvd_pow _ le).trans (Ideal.mem_span_singleton.1 (hφ.ker.le (by simp [h])))
  rcases eq_or_ne a 0 with rfl | ne; · simp
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ne irr
  rw [dvd_sub_left (dvd_mul_right ..), map_mul, (u.isUnit.map ι).dvd_mul_left, map_pow, map_natCast,
    pow_dvd_pow_iff hφ.irreducible.ne_zero hφ.irreducible.1] at this
  exact (pow_dvd_pow _ this).mul_left _

theorem exists_trace (ν : Λ →* Γ) (ne : I ≠ ⊤) (reg : Reg I p) (fin : maximalIdeal _ ≤ (I ⊔ .span {(p : Iwasawa W Γ)}).radical) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module (MonoidAlgebra R Λ) N) (_ : Module R N) (_ : IsScalarTower R (MonoidAlgebra R Λ) N),
      Same (MonoidAlgebra.mapRingHom Λ φ) (ev W' ν) (.of _ N) (.of _ (_ ⧸ I.map (mapCoeff Γ ι) ⊔ .span {(p : Iwasawa W' Γ) ^ j})) ∧
      ∀ h x, ev W' ν h = mapCoeff Γ ι x → LinearMap.trace R N (DistribSMul.toLinearMap R N (MonoidAlgebra.mapRingHom Λ φ h)) =
        φ (ι (Algebra.trace W _ (Ideal.Quotient.mk I x))) := by
  have : Module.Finite W (_ ⧸ I) := by
    have := Ideal.Quotient.nontrivial_iff.2 ne
    have : IsLocalRing (_ ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
    have := PComplete.out (p := p) (A := W)
    refine RingHom.finite_algebraMap.1 (CA.finite_of_radical (.span {(p : W)}) _ (le_antisymm ?_ (by simpa [Ideal.map_span] using le_rad_quot fin))
      (residue_surjective.forall.2 (Ideal.Quotient.mk_surjective.forall.2 fun x => ⟨aug W Γ x, Ideal.Quotient.eq.2
        (map_nonunit (Ideal.Quotient.mk I) (algebraMap _ _ (aug W Γ x) - x) (by simp [Iwasawa.isUnit_iff]))⟩)))
    rw [Ideal.IsPrime.radical_le_iff inferInstance]
    simpa [Ideal.map_span] using map_nonunit (Ideal.Quotient.mk I) _ (PComplete.mem_maximalIdeal p _)
  have : Module.IsTorsionFree W (_ ⧸ I) := ⟨fun a ha => by
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha.ne_zero irr
    exact (u.isSMulRegular _).mul (.pow n (by simpa only [IsSMulRegular, Nat.cast_smul_eq_nsmul] using reg_iff.2 reg))⟩
  let _ := ι.toAlgebra
  let _ := (φ.comp ι).toAlgebra
  obtain ⟨F, F1, F2, sur, ker⟩ := exists_tensor (I := I) (W' := W') ⟨φ, fun _ => rfl⟩ hφ.surjective (c := p ^ j) (by rw [Nat.cast_pow]; exact hφ.ker)
    (hasOpenTrivialSubgroup_of_le_radical (by rw [Nat.cast_pow]; exact rad_pow fin j))
  rw [Nat.cast_pow] at ker
  obtain ⟨N, _, _, F, F1, F2, sur, ker⟩ : ∃ (N : Type) (_ : CommRing N) (_ : Algebra R N) (F : Iwasawa W' Γ →+* N),
      (∀ x, Algebra.trace R N (F (mapCoeff Γ ι x)) = φ (ι (Algebra.trace W _ (Ideal.Quotient.mk I x)))) ∧
      (∀ w, F (algebraMap W' _ w) = algebraMap R _ (φ w)) ∧ Surjective F ∧ RingHom.ker F = I.map (mapCoeff Γ ι) ⊔ .span {(p : Iwasawa W' Γ) ^ j} :=
    ⟨R ⊗[W] (_ ⧸ I), inferInstance, inferInstance, F, fun x => (congrArg _ (F1 x)).trans (by
      rw [Algebra.trace_apply, ← Algebra.baseChange_lmul, LinearMap.trace_baseChange]; rfl), F2, sur, ker⟩
  let G := MonoidAlgebra.lift R N Λ (F.toMonoidHom.comp ((of W').comp ν))
  have hG : ∀ a, G (MonoidAlgebra.mapRingHom Λ φ a) = F (ev W' ν a) :=
    RingHom.congr_fun (f := G.toRingHom.comp _) (g := F.comp _) (MonoidAlgebra.ringHom_ext (by simp [G, F2, Algebra.smul_def]) (by simp [G]))
  let _ := G.toRingHom.toAlgebra
  refine ⟨N, inferInstance, inferInstance, inferInstance, .of_algHom G, ?_, fun h x e => by rw [← F1, ← e, ← hG]; rfl⟩
  rw [← ker]
  refine ⟨(F.quotientKerEquivOfSurjective sur).symm.toAddEquiv, fun a => sur.forall.2 fun x => ?_⟩
  show (F.quotientKerEquivOfSurjective sur).symm (G _ * F x) = _ • (F.quotientKerEquivOfSurjective sur).symm (F x)
  rw [hG, ← map_mul, RingHom.quotientKerEquivOfSurjective_symm_apply, RingHom.quotientKerEquivOfSurjective_symm_apply]; rfl

end ArtinAllFields.Tr.IwasawaLayers
