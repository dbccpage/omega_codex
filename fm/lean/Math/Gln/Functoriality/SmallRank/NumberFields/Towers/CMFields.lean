import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
section
open NumberField
open scoped Classical
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace kb

theorem conj_mem {K : Fld} {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) :=
  mem_Gal.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1
    (IntermediateField.mem_inf.1 hx).2 c (Subgroup.subset_closure hc)

theorem maximalReal_eq_maximalReal (K : Fld) [NumberField K] [IsCMField K] : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K = kp K := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    refine IntermediateField.mem_inf.2 ⟨y.2, (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_⟩
    have : Subgroup.closure {c : G | GreenbergWilesCohomology.Conj c} ≤ MulAction.stabilizer G ((y : K) : Qb) := by
      refine (Subgroup.closure_le _).2 fun c hc => ?_
      obtain ⟨φ, hφ⟩ := hc
      refine MulAction.mem_stabilizer_iff.2 (φ.injective ?_)
      show φ (c (y : Qb)) = φ y
      rw [hφ]
      exact (NumberField.mem_maximalRealSubfield_iff y).1 hy (φ.comp (algebraMap K Qb))
    exact MulAction.mem_stabilizer_iff.1 (this hf)
  · intro x hx
    obtain ⟨hK, hF⟩ := IntermediateField.mem_inf.1 hx
    refine ⟨⟨x, hK⟩, (NumberField.mem_maximalRealSubfield_iff _).2 fun ψ => ?_, rfl⟩
    obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb ψ
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
    have := (IntermediateField.mem_fixedField_iff _ _).1 hF c (Subgroup.subset_closure ⟨φ, hc⟩)
    rw [← hφ]
    exact (hc x).symm.trans (congrArg φ this)

end kb

theorem fd_cm (K : Fld) [NumberField K] (h : Fd K) : ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K := by
  obtain ⟨cm, ⟨E₀, hE, hle, -⟩, -⟩ := h
  obtain ⟨-, -, cmE, c1, ⟨c, hc⟩, -, -, -⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cmf (kp K) E₀ cm.tr hE
  have e : kp K ⊔ E₀ = K := le_antisymm (sup_le cm.le hle) fun a ha => mem_of_fixed fun g hg => by
    obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
    by_cases gk : g ∈ Gal K
    · exact mem_Gal.1 gk a ha
    · exfalso
      have := cm.two g g1 c (kb.conj_mem hc) gk (cm.cx c hc)
      exact (c1 c hc).2.1 (by simpa using mul_mem (inv_mem g2) (Gal_anti hle this))
  have cmK : IsCMField K := e ▸ cmE
  refine ⟨cmK, (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le K).2 fun P hP => ?_⟩
  rw [kb.maximalReal_eq_maximalReal K]
  exact cm.unr P hP

theorem cm_of (K : Fld) [NumberField K] [IsCMField K] (u : AutomorphicTensorProduct.IsUnramifiedCMField K) : CM (kp K) K where
  tr := kb.maximalReal_eq_maximalReal K ▸ ⟨inferInstance, inferInstance⟩
  le := kb.maximalReal_eq_maximalReal K ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ K
  fd := inferInstance
  two g hg h hh gn hn := by
    have i2 := kb.maximalReal_eq_maximalReal K ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two K
    have := (Subgroup.mul_mem_iff_of_index_two (H := (Gal K).subgroupOf (Gal (kp K))) i2
      (a := ⟨g, hg⟩) (b := ⟨h, hh⟩)).2 (iff_of_false gn hn)
    exact this
  cx c hc m := IsCMField.complexConj_ne_one K (AlgEquiv.ext fun a => Subtype.ext
    ((AutomorphicRepresentationsGL.La.cc_eq hc a).trans (mem_Gal.1 m a a.2)))
  unr P hP := kb.maximalReal_eq_maximalReal K ▸ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le K).1 u P hP

theorem fd_iff (K : Fld) [NumberField K] : Fd K ↔ (∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) ∧
    (∃ E₀, ImaginaryQuadratic E₀ ∧ E₀ ≤ K ∧ ∃ (d : ℕ) (δ : Qb), d % 8 = 7 ∧ δ ∈ E₀ ∧ δ ^ 2 = -(d : Qb)) ∧
    ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m :=
  ⟨fun h => ⟨fd_cm K h, h.2⟩, fun ⟨⟨_, u⟩, h⟩ => ⟨cm_of K u, h⟩⟩

theorem step_cyc {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] (h : Step d K K') :
    ((∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) ∧ ∃ _ : IsCMField K', AutomorphicTensorProduct.IsUnramifiedCMField K') ∧
      ∃ s σ η, AutomorphicRepresentationsGL.CycExt K K' d s σ η := by
  obtain ⟨f, f', hd, le, ⟨ξ, hξ, hk, s, hs, e⟩, -⟩ := h
  exact ⟨⟨fd_cm K f, fd_cm K' f'⟩, s, AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity K K' d ξ s hd le hξ hk hs e⟩

end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Pointwise

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem same_symm {k : Fld} {P P' : Ideal Zb} (h : Same k P P') : Same k P' P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, inv_mem hg, by rw [inv_smul_smul]⟩

theorem same_trans {k : Fld} {P P' P'' : Ideal Zb} (h : Same k P P') (h' : Same k P' P'') :
    Same k P P'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, mul_mem hg' hg, by rw [mul_smul]⟩

theorem exists_representatives_superset_subset (D : Set (Ideal Zb)) (F : Fld) (B : Finset ℕ) (T₀ : Finset (Ideal Zb))
    (hF : FiniteDimensional ℚ F) (hD : ∀ P ∈ D, P.IsMaximal ∧ ¬ Off B P) (hT₀ : GreenbergWilesCohomology.Reps F T₀)
    (hT₀D : ∀ P ∈ T₀, P ∈ D) :
    ∃ T, T₀ ⊆ T ∧ GreenbergWilesCohomology.Reps F T ∧ (∀ P ∈ T, P ∈ D) ∧ ∀ P ∈ D, ¬ GreenbergWilesCohomology.Out F T P := by
  classical
  obtain ⟨T₁, h1, h2, h3⟩ := AutomorphyLiftingStatement.reps hF (· ∈ D) B hD
  let T := T₀ ∪ T₁.filter fun P => GreenbergWilesCohomology.Out F T₀ P
  have mem : ∀ P, P ∈ T ↔ P ∈ T₀ ∨ (P ∈ T₁ ∧ GreenbergWilesCohomology.Out F T₀ P) := fun P => by
    simp [T, Finset.mem_union, Finset.mem_filter]
  refine ⟨T, Finset.subset_union_left, ⟨fun P hP => ?_, fun P hP P' hP' hs => ?_⟩, fun P hP => ?_,
    fun P hP hO => ?_⟩
  · rcases (mem P).1 hP with h | h
    · exact hT₀.1 P h
    · exact (hD P (h1 P h.1)).1
  · rcases (mem P).1 hP with h | h <;> rcases (mem P').1 hP' with h' | h'
    · exact hT₀.2 P h P' h' hs
    · exact absurd hs (h'.2 P h)
    · exact absurd (same_symm hs) (h.2 P' h')
    · exact h2 P h.1 P' h'.1 hs
  · rcases (mem P).1 hP with h | h
    · exact hT₀D P h
    · exact h1 P h.1
  · obtain ⟨P', hP', hs⟩ := h3 P hP
    by_cases hout : GreenbergWilesCohomology.Out F T₀ P'
    · exact hO P' ((mem P').2 (Or.inr ⟨hP', hout⟩)) hs
    · simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at hout
      obtain ⟨P₀, hP₀, hs₀⟩ := hout
      exact hO P₀ ((mem P₀).2 (Or.inl hP₀)) (same_trans hs₀ hs)

theorem isUnramifiedCMField_of_base (K : Fld) [NumberField K] [IsCMField K] (h : AutomorphicTensorProduct.Base K) : Fd K := by
  obtain ⟨u, E₀, hE, hle, hm, hd⟩ := h
  exact (fd_iff K).2 ⟨⟨inferInstance, u⟩, ⟨E₀, hE, hle, hd⟩, hm⟩

end ke
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem residueCard_le_of_decomposition_le_gal {K K' : Fld} {P : Ideal Zb} (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal)
    (h : loc K P ≤ Gal K') : GaloisComparison.qq K' P ≤ GaloisComparison.qq K P := by
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  have hφ' : φ ∈ Gal K' := h (WeilDeligneTheory.frob_loc hφ)
  have hq : 1 < GaloisComparison.qq K P := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  have key : ∀ x : 𝓞 K', x - x ^ GaloisComparison.qq K P ∈ P.under (𝓞 K') := fun x => by
    have := hφ.2 (algebraMap (𝓞 K') Zb x)
    rw [smul_alg hφ' x] at this
    simp only [Ideal.under, Ideal.mem_comap, map_sub, map_pow]
    exact this
  show Nat.card (𝓞 K' ⧸ P.under (𝓞 K')) ≤ _
  by_cases hf : Finite (𝓞 K' ⧸ P.under (𝓞 K'))
  · haveI : (P.under (𝓞 K')).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
    letI := Ideal.Quotient.field (P.under (𝓞 K'))
    haveI := Fintype.ofFinite (𝓞 K' ⧸ P.under (𝓞 K'))
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    calc _ ≤ (X ^ GaloisComparison.qq K P - X : (𝓞 K' ⧸ P.under (𝓞 K'))[X]).natDegree :=
          Polynomial.card_le_degree_of_subset_roots (fun y _ => ?_)
      _ = GaloisComparison.qq K P := FiniteField.X_pow_card_sub_X_natDegree_eq _ hq
    rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hq)]
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have := (Ideal.Quotient.eq_zero_iff_mem).2 (key x)
    simp only [map_sub, map_pow] at this
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← neg_eq_zero, neg_sub]
    exact this
  · rw [not_finite_iff_infinite] at hf
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

theorem residueCard_eq_of_decomposition_eq {K K' : Fld} {P : Ideal Zb} (fd : FiniteDimensional ℚ K)
    (fd' : FiniteDimensional ℚ K') (hP : P.IsMaximal) (h : loc K P = loc K' P) :
    GaloisComparison.qq K P = GaloisComparison.qq K' P :=
  le_antisymm (residueCard_le_of_decomposition_le_gal fd' hP fun g hg => (h.symm ▸ hg : g ∈ loc K P).2)
    (residueCard_le_of_decomposition_le_gal fd hP fun g hg => (h ▸ hg : g ∈ loc K' P).2)

end ke
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace mh1

lemma maximalReal_mono {K K' : Fld} (h : K ≤ K') : kp K ≤ kp K' := inf_le_inf_right _ h

lemma exists_conj : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  obtain ⟨j⟩ : Nonempty (Qb →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let _ := j.toRingHom.toAlgebra
  exact ⟨c.restrictNormal Qb, j.toRingHom, fun z => AlgEquiv.restrictNormal_commutes c Qb z⟩

lemma conj_mem_gal_of_cm_kp {K : Fld} (h : CM (kp K) K) {g x : G} (hg : g ∈ Gal (kp K)) (hx : x ∈ Gal K) :
    g * x * g⁻¹ ∈ Gal K := by
  by_cases a : g ∈ Gal K
  · exact mul_mem (mul_mem a hx) (inv_mem a)
  · have l := Gal_anti h.le
    refine h.two _ (mul_mem hg (l hx)) _ (inv_mem hg) (fun z => a ?_) (fun z => a (by simpa using inv_mem z))
    simpa using mul_mem z (inv_mem hx)

lemma not_gal {K L : Fld} (hK : CM (kp K) K) (hL : CM (kp L) L) (h : K ≤ L) {s : G}
    (hs : s ∈ Gal (kp L)) (hn : s ∉ Gal L) : s ∉ Gal K := fun z => by
  obtain ⟨c, hc⟩ := exists_conj
  have a := hL.two s hs c (kb.conj_mem hc) hn (hL.cx c hc)
  exact hK.cx c hc (by simpa using mul_mem (inv_mem z) (Gal_anti h a))

lemma spl_mono {K L : Fld} (hK : CM (kp K) K) (hL : CM (kp L) L) (h : K ≤ L) {P : Ideal Zb}
    (s : Spl K P) : Spl L P := fun g hg => by
  by_contra z
  exact not_gal hK hL h hg.2 z (s ⟨hg.1, Gal_anti (maximalReal_mono h) hg.2⟩)


attribute [local instance] Ideal.Quotient.field

section qq
variable {K K' : Fld} {P : Ideal Zb}
def rf (k : Fld) (P : Ideal Zb) : 𝓞 k →+* Zb ⧸ P := (Ideal.Quotient.mk P).comp (algebraMap (𝓞 k) Zb)

lemma ker_residueMap₃ (k : Fld) (P : Ideal Zb) : RingHom.ker (rf k P) = P.under (𝓞 k) := by
  ext x
  rw [RingHom.mem_ker]
  show Ideal.Quotient.mk P _ = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  rfl

lemma qq_eq_card_range_rf (k : Fld) (P : Ideal Zb) : GaloisComparison.qq k P = Nat.card (rf k P).range := by
  rw [GaloisComparison.qq, ← ker_residueMap₃]
  exact Nat.card_congr (RingHom.quotientKerEquivRange _).toEquiv

lemma residueMap_range_mono (h : K ≤ K') : (rf K P).range ≤ (rf K' P).range := by
  rintro _ ⟨x, rfl⟩
  have hx : ((x : K) : Qb) ∈ K' := h (x : K).2
  have i : IsIntegral ℤ (⟨_, hx⟩ : K') := by
    have := x.2
    exact (isIntegral_algebraMap_iff (A := K') (B := Qb)).1
      ((isIntegral_algebraMap_iff (A := K) (B := Qb)).2 this)
  refine ⟨⟨⟨_, hx⟩, i⟩, ?_⟩
  show Ideal.Quotient.mk P _ = Ideal.Quotient.mk P _
  congr 1

theorem residueCard_eq_of_split₂ [NumberField K] [NumberField K'] (h : K ≤ K') (hP : P.IsMaximal) (s : loc K P ≤ Gal K') :
    GaloisComparison.qq K' P = GaloisComparison.qq K P := by
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob K P
  have hD := frob_Dec hφ
  have h1 : φ ∈ Gal K' := s ⟨hD, hφ.1⟩
  have fin : Finite (𝓞 K' ⧸ P.under (𝓞 K')) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot K' P)
  have fin' : Finite (rf K' P).range := by
    rw [← ker_residueMap₃] at fin
    exact Finite.of_equiv _ (RingHom.quotientKerEquivRange _).toEquiv
  have q2 : 2 ≤ GaloisComparison.qq K P := TensorProductLifting.ST.two_le_residueCard_of_isMaximal inferInstance hP
  have ge : GaloisComparison.qq K P ≤ GaloisComparison.qq K' P := by
    rw [qq_eq_card_range_rf, qq_eq_card_range_rf]
    exact Nat.card_le_card_of_injective (fun x => (⟨x.1, residueMap_range_mono h x.2⟩ : (rf K' P).range))
      fun x y e => Subtype.ext (congrArg (fun z : (rf K' P).range => z.1) e)
  refine le_antisymm ?_ ge
  have root : ∀ z ∈ (rf K' P).range, z ^ GaloisComparison.qq K P = z := by
    rintro _ ⟨x, rfl⟩
    have a := hφ.2 (algebraMap (𝓞 K') Zb x)
    have b : φ • algebraMap (𝓞 K') Zb x = algebraMap (𝓞 K') Zb x := by
      apply Subtype.ext
      exact h1 ⟨_, x.1.2⟩
    rw [b] at a
    have c := Ideal.Quotient.eq.2 a
    exact c.symm
  have ne := FiniteField.X_pow_card_sub_X_ne_zero (Zb ⧸ P) (p := GaloisComparison.qq K P) (by omega)
  have nd := FiniteField.X_pow_card_sub_X_natDegree_eq (Zb ⧸ P) (p := GaloisComparison.qq K P) (by omega)
  rw [qq_eq_card_range_rf K']
  calc Nat.card (rf K' P).range ≤ Nat.card ((X ^ GaloisComparison.qq K P - X : (Zb ⧸ P)[X]).roots.toFinset) :=
        Nat.card_le_card_of_injective (fun x => ⟨x.1, by
          simp only [Multiset.mem_toFinset, mem_roots ne, IsRoot.def, eval_sub, eval_pow, eval_X]
          rw [root _ x.2, sub_self]⟩) fun x y e => Subtype.ext (Subtype.mk.inj e)
    _ ≤ (X ^ GaloisComparison.qq K P - X : (Zb ⧸ P)[X]).roots.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact Multiset.toFinset_card_le _
    _ ≤ _ := (card_roots' _).trans nd.le

end qq

section places
variable {K K' : Fld} {P P' : Ideal Zb}

lemma inertia_inf_gal_eq_of_decomposition_le (h : K ≤ K') (s : loc K P ≤ Gal K') : Ine P ⊓ Gal K' = Ine P ⊓ Gal K :=
  le_antisymm (inf_le_inf_left _ (Gal_anti h)) fun _ hg => ⟨hg.1, s ⟨Ine_le_Dec P hg.1, hg.2⟩⟩
lemma loc_eq (h : K ≤ K') (s : loc K P ≤ Gal K') : loc K' P = loc K P :=
  le_antisymm (loc_mono h) fun _ hg => ⟨hg.1, s hg⟩

lemma far_symm (h : Far P P') : Far P' P := fun p hp a b => h p hp b a

lemma smul_nat (s : G) (p : ℕ) : s • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb s) p
lemma nat_mem_smul {s : G} {p : ℕ} : (p : Zb) ∈ s • P ↔ (p : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_nat]

lemma far_smul (s : G) (h : Far P P') : Far (s • P) P' := fun p hp a => h p hp (nat_mem_smul.1 a)

lemma same_nat {F : Fld} {p : ℕ} (h : Same F P P') : (p : Zb) ∈ P ↔ (p : Zb) ∈ P' := by
  obtain ⟨g, -, rfl⟩ := h
  exact nat_mem_smul.symm

lemma two_far {D X : Set (Ideal Zb)} (hD : Two D X) (hP : P.IsMaximal) :
    ∃ P' ∈ D, P' ∉ X ∧ Far P P' := by
  obtain ⟨a, ha, b, hb, f, xa, xb⟩ := hD
  by_cases h : Far P a
  · exact ⟨a, ha, xa, h⟩
  · refine ⟨b, hb, xb, fun p hp x y => ?_⟩
    simp only [Far, not_forall, not_not] at h
    obtain ⟨q, hq, x', y'⟩ := h
    obtain rfl : p = q := prime_unique hP.ne_top hp hq x x'
    exact f p hp y' y

lemma two_same_of_not_same_smul {D : Set (Ideal Zb)} {F : Fld} {P₀ : Ideal Zb} {g : G} (hD : Two D ∅)
    (hm : ∀ P ∈ D, P.IsMaximal) (h0 : P₀ ∈ D) (hg : g • P₀ ∈ D) (n : ¬ Same F P₀ (g • P₀)) :
    Two D {P | Same F P₀ P} := by
  obtain ⟨Q, hQ, -, f⟩ := two_far hD (hm _ h0)
  have := hm _ h0
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P₀
  refine ⟨g • P₀, hg, Q, hQ, far_smul g f, n, fun z => f p hp hpP ((same_nat z).1 hpP)⟩

end places

section tm
variable {K K' : Fld} {P : Ideal Zb} {e d : ℕ} {ϑ : G → ℂˣ}

lemma hom_pow {H : Subgroup G} {M : Type} [Monoid M] {f : G → M} (h : IsHom H f) {g : G} (hg : g ∈ H)
    (h1 : f 1 = 1) (i : ℕ) : f (g ^ i) = f g ^ i := by
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ, pow_succ, h _ (pow_mem hg i) _ hg, ih]

lemma tameType_of_relIndex_lt (h : Tm K P e ϑ) (he : e.Prime) (le : Ine P ⊓ Gal K' ≤ Ine P ⊓ Gal K)
    (i0 : (Ine P ⊓ Gal K').relIndex (Ine P ⊓ Gal K) ≠ 0)
    (i1 : (Ine P ⊓ Gal K').relIndex (Ine P ⊓ Gal K) < e) : Tm K' P e ϑ := by
  obtain ⟨a, ⟨N, fN, b⟩, c, g, hg, o⟩ := h
  have h1 : ϑ 1 = 1 := by
    have := a 1 (one_mem _) 1 (one_mem _)
    simpa using this
  obtain ⟨i, p, q, r⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := (Ine P ⊓ Gal K').subgroupOf (Ine P ⊓ Gal K)) i0 ⟨g, hg⟩
  refine ⟨fun x hx y hy => a x (le hx) y (le hy), ⟨N, fN, fun x hx => b x (le hx)⟩, fun x hx => c x (le hx),
    g ^ i, ?_, ?_⟩
  · simpa [Subgroup.mem_subgroupOf] using r
  · rw [hom_pow a hg h1, orderOf_pow' _ p.ne', o]
    have := he.coprime_iff_not_dvd.2 (fun z => by
      have := Nat.le_of_dvd p z
      have : i ≤ (Ine P ⊓ Gal K').relIndex (Ine P ⊓ Gal K) := q
      omega)
    rw [this.gcd_eq_one, Nat.div_one]

end tm

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1

theorem core1 (hInd : H.Ind) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hShp : H.TensorShapeAtDivisionPlaces)
    {l n c e e' : ℕ} [Fact l.Prime] {L M Mt L₂ : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
    {ι : Ql l ≃+* ℂ} {w : Fin c → ℤ} {D : Set (Ideal Zb)} {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)}
    {χ : Cusp M (Fin 1)} {A : Cusp L (Fin n)} {ρ : Rep n (Ol l)}
    (har : HarrisFields c L M Mt L₂ σ) (fil : Fil L M Mt L₂ σ ι e' w D θ W χ) (on : Odd n) (n1 : 1 < n)
    (dv : IsSplitPlaceSetAwayFromEll l L D) (two : Two D ∅) (conjSelfDual₂ : IsUnitaryConjSelfDual A) (att : IsAttachedIntegerExponent A ι e ρ)
    (pol : IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen ρ)) (he : (e + e' : ℤ) = hf (n * c))
    (tile : ∀ φ, multisetSumset (A.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1)
    (sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph A P)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P)
    (ty : ∀ P ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType A P e₀ ϑ ∧ Tm Mt P e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt P : ZMod e₀) = n ∧ InT ι L P ρ (charPowerOrbit n (GaloisComparison.qq L P) ϑ)) :
    ∃ B : Cusp L (Fin (n * c)), W0 B ∧ Rg B ∧ IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) ∧ Cmp B ι (tn ρ W) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (P ∉ D → Sph B P) ∧ (P ∈ D → IsSupercuspidalAt₂ B P)) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box (n * c) (n * c - 1) L P (tn ρ W)) ∧
      (∀ P ∈ D, DivAt False L P (tn ρ W) (tn ρ W)) ∧
      (Irr (Gal L ⊓ Gal (cyc l)) (red (tn ρ W)) → Known L ι B (tn ρ W) D) := by
  have oc : Odd c := har.odd
  have sh : ∀ P ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType A P e₀ ϑ ∧ Tm Mt P e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt P : ZMod e₀) = n ∧ Irr (loc Mt P) (red ρ) ∧ Irr (loc L P) (red (tn ρ W)) ∧
      ∃ k', Shape L k' P (red (tn ρ W)) ∧ Ine P ⊓ Gal Mt = Ine P ⊓ Gal k' ∧
        TameTaylorWilesSystems.residueFieldCard₃ k' P = GaloisComparison.qq Mt P ^ n ∧ ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧
          ∀ g ∈ Ine P ⊓ Gal k', tn ρ W g ^ (e₀ * p) = 1 := fun P hP => by
    obtain ⟨e₀, ϑ, a, b, c', d, i⟩ := ty P hP
    obtain ⟨t, cp, od, pu⟩ := b
    exact ⟨e₀, ϑ, a, ⟨t, cp, od, pu⟩, c', d, hShp l n c e₀ L M Mt L₂ σ ι e' w D θ W χ ρ P ϑ har fil dv hP
      (att.1.mono loc_le) a t c' cp od d i⟩
  have oN : Odd (n * c) := on.mul oc
  have N1 : 1 < n * c := by
    have : 0 < c := oc.pos
    nlinarith
  obtain ⟨B, w0, aB, lB⟩ := hInd l n c e L M Mt L₂ σ ι e' w D θ W χ A ρ har fil on n1 dv two conjSelfDual₂ att pol he
    tile sph fun P hP => by
      obtain ⟨e₀, ϑ, a, b, c', d, i, j, -⟩ := sh P hP
      exact ⟨⟨e₀, ϑ, a, b, c', d⟩, TensorProductLifting.irr_gen i, TensorProductLifting.irr_gen j⟩
  obtain ⟨P₀, h0, -⟩ := id two
  have m0 := dv.max _ h0
  have lo := hLo (n * c) L B P₀ (by omega) har.fdL w0.1.1
  have ap1 := (lo.1.1 w0).2
  have rg : Rg B := ⟨oN, N1, har.fdL, w0.1, lo.2.1 1 one_pos oN ap1, fun P hP => by
    by_cases h : P ∈ D
    · exact .inl (dv.spl P h)
    · exact .inr ((lB P hP).1 h)⟩
  have cmp : Cmp B ι (tn ρ W) := by
    obtain ⟨e₀, ϑ, -, -, -, -, -, j, -⟩ := sh P₀ h0
    exact (hG l (n * c) L ι B P₀ rg (dv.spl _ h0) ((lB _ m0).2 h0) (dv.ne _ h0)).1 _ aB
      (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ ((TensorProductLifting.irr_gen j).mono loc_le))
  have oth : ∀ P : Ideal Zb, P.IsMaximal → HasOtherSupercuspidalPlace l B P := fun P hP => by
    obtain ⟨P', h', -, f⟩ := mh1.two_far two hP
    exact ⟨P', dv.spl _ h', (lB _ (dv.max _ h')).2 h', dv.ne _ h', f⟩
  have notD : ∀ P : Ideal Zb, (l : Zb) ∈ P → P ∉ D := fun P h z => dv.ne _ z h
  refine ⟨B, w0, rg, aB, cmp, lB, fun P hP hl => (cmp.2 P hP (oth P hP)).2 hl w0.2 ((lB P hP).1 (notD P hl)),
    fun P hP => ?_, fun ir => ⟨oN, N1, har.fdL, w0, aB, dv, ell, fun P hP h => (lB P hP).1 h,
      fun P hP => (lB P (dv.max _ hP)).2 hP, ir, cmp.1, fun P hP h hl =>
        (((cmp.2 P hP (oth P hP)).1 hl).1 ((lB P hP).1 h)).1⟩⟩
  obtain ⟨e₀, ϑ, a, -, -, -, -, -, k', s, -, -, p, hp, pP, x⟩ := sh P hP
  refine ⟨k', s, False.elim, e₀ * p, ?_, fun g hg => ⟨x g hg, x g hg⟩⟩
  have lp : l.Prime := Fact.out
  rw [lp.dvd_mul]
  rintro (z | z)
  · exact a z
  · rw [Nat.prime_dvd_prime_iff_eq lp hp] at z
    subst z
    exact dv.ne _ hP pP

end mh1
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem unrIn_of {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k}
    (H : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → Ine P ⊓ Gal k ≤ Gal k') :
    AutomorphicTensorProduct.UnrIn h v := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower k k' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine (BaseChangeAndInduction.Q.ramification_inertia_unramified_place h v).2 fun q hq => ?_
  obtain ⟨P, hP, rfl, e⟩ := BaseChangeAndInduction.Q.exists_max h hq
  exact (CharactersWithLocalConditions.dict k k' P).1.2 (by rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]; exact H P hP e)

theorem spl_iff (K : Fld) [NumberField K] [IsCMField K] (P : Ideal Zb) (hP : P.IsMaximal) :
    Spl K P ↔ AutomorphicTensorProduct.Split (k := K) (pt K P hP).v := by
  haveI := hP
  have e : (pt K P hP).v = CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K P := HeightOneSpectrum.ext rfl
  rw [e, AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.split_iff (k := K) P, kb.maximalReal_eq_maximalReal K]
  rfl

theorem splitIn_iff (K K' : Fld) [NumberField K] [NumberField K'] (P : Ideal Zb) (hP : P.IsMaximal)
    (h : K ≤ K') : AutomorphicTensorProduct.SplitIn h (pt K P hP).v ↔ ∀ g ∈ Gal K, loc K (g • P) ≤ Gal K' := by
  refine (BaseChangeAndInduction.Q.splitIn_iff h (pt K P hP).v).trans ?_
  constructor
  · intro H g hg
    haveI := WeilDeligneTheory.max_smul g hP
    exact H _ inferInstance (Same.under ⟨g, hg, rfl⟩).symm
  · intro H P' hP' e
    haveI := hP
    obtain ⟨g, hg, rfl⟩ := trans_primes K P P' e.symm
    exact H g hg

theorem under_place_point_of_le (K K' : Fld) [NumberField K] [NumberField K'] (P : Ideal Zb) (hP : P.IsMaximal)
    (h : K ≤ K') : AutomorphicTensorProduct.und h (pt K' P hP).v = (pt K P hP).v := by
  refine BaseChangeAndInduction.placeUnder_eq_iff_comap₂.2 ?_
  ext x
  show algebraMap (𝓞 K) Zb x ∈ P ↔ algebraMap (𝓞 K') Zb (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x) ∈ P
  have : algebraMap (𝓞 K') Zb (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x) = algebraMap (𝓞 K) Zb x :=
    NumberField.RingOfIntegers.ext rfl
  rw [this]

theorem split_iff_split_place (K : Fld) [NumberField K] [IsCMField K] (P : Ideal Zb) (hP : P.IsMaximal) (_ : Fd K) :
    (Spl K P ↔ AutomorphicTensorProduct.Split (k := K) (pt K P hP).v) ∧ ∀ (K' : Fld) [NumberField K'] (h : K ≤ K'),
      (AutomorphicTensorProduct.SplitIn h (pt K P hP).v ↔ ∀ g ∈ Gal K, loc K (g • P) ≤ Gal K') ∧
        AutomorphicTensorProduct.und h (pt K' P hP).v = (pt K P hP).v :=
  ⟨spl_iff K P hP, fun K' _ h => ⟨splitIn_iff K K' P hP h, under_place_point_of_le K K' P hP h⟩⟩

end ke
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical

noncomputable section
namespace PolarisedDeformation

theorem step_of_cyc {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] [IsCMField K] [IsCMField K']
    {s : G} {σ : K' ≃+* K'} {η : AutomorphicRepresentationsGL.Hecke K} (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hd : d.Prime)
    (ok : AutomorphicTensorProduct.Ok C.le) (hK : Fd K) : Step d K K' := by
  obtain ⟨-, ⟨E₀, hE, hle, hdd⟩, ⟨m, x, hm, hx, hx2⟩⟩ := (fd_iff K).1 hK
  have hK' : Fd K' := (fd_iff K').2 ⟨⟨inferInstance, ok.1⟩, ⟨E₀, hE, hle.trans C.le, hdd⟩,
    ⟨m, x, hm, C.le hx, hx2⟩⟩
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  refine ⟨hK, hK', hd, C.le, ⟨fun g => if h : g ∈ Gal K then ξ ⟨g, h⟩ else 1, fun a ha b hb => ?_,
    fun g hg => ?_, s, C.mem, ?_⟩, fun P hP => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]
    exact map_mul ξ ⟨a, ha⟩ ⟨b, hb⟩
  · simp only [dif_pos hg]
    exact hξ ⟨g, hg⟩
  · simp only [dif_pos C.mem]
    exact hs
  · haveI := hP
    rcases ok.2 (pt K P hP).v with h | h
    · exact Or.inl ((ke.spl_iff K P hP).2 h)
    · exact Or.inr (BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn C.le h rfl)

end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem maximalReal_le_of_le {K K' : Fld} (h : K ≤ K') : kp K ≤ kp K' := inf_le_inf_right _ h

theorem conj_ex : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  exact ⟨c, _, hc⟩

theorem spl_mono {K K' : Fld} {P : Ideal Zb} (hK : Fd K) (hK' : Fd K') (h : K ≤ K') (hs : Spl K P) :
    Spl K' P := by
  intro g hg
  obtain ⟨hD, hg'⟩ := Subgroup.mem_inf.1 hg
  have g1 : g ∈ Gal K := hs (Subgroup.mem_inf.2 ⟨hD, Gal_anti (maximalReal_le_of_le h) hg'⟩)
  by_contra gn
  obtain ⟨c, cc⟩ := conj_ex
  have := hK'.1.two g hg' c (kb.conj_mem cc) gn (hK'.1.cx c cc)
  exact hK.1.cx c cc (by simpa using mul_mem (inv_mem g1) (Gal_anti h this))

theorem fieldTower_isUnramifiedCMField_and_le {K K' : Fld} (h : FieldTower₃ K K') (hK : Fd K) : Fd K' ∧ K ≤ K' := by
  induction h with
  | refl => exact ⟨hK, le_rfl⟩
  | tail _ hs ih =>
    obtain ⟨d, s⟩ := hs
    exact ⟨s.2.1, ih.2.trans s.2.2.2.1⟩

theorem fieldTower_eq_or_isUnramifiedCMField {K K' : Fld} (h : FieldTower₃ K K') : K = K' ∨ Fd K := by
  rcases Relation.ReflTransGen.cases_head h with e | ⟨c, ⟨d, s⟩, -⟩
  · exact Or.inl e
  · exact Or.inr s.1

theorem spl_of_tower {K K' : Fld} {P : Ideal Zb} (h : FieldTower₃ K K') (hK' : Fd K') (hs : Spl K P) : Spl K' P := by
  rcases fieldTower_eq_or_isUnramifiedCMField h with e | hK
  · exact e ▸ hs
  · exact spl_mono hK hK' (fieldTower_isUnramifiedCMField_and_le h hK).2 hs

theorem unrIn_of_splitIn {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k}
    (hs : AutomorphicTensorProduct.SplitIn h v) : AutomorphicTensorProduct.UnrIn h v :=
  unrIn_of h fun P hP e g hg =>
    (BaseChangeAndInduction.Q.splitIn_iff h v).1 hs P hP e ⟨Ideal.inertia_le_stabilizer _ hg.1, hg.2⟩

theorem tower_of_tower (B : Set (Ideal Zb)) {K K' : Fld} (ht : AutomorphicTensorProduct.Tower B K K') (hK : Fd K) :
    FieldTower₃ K K' ∧ Fd K' := by
  induction ht with
  | refl => exact ⟨Relation.ReflTransGen.refl, hK⟩
  | @step k' k'' _ _ _ _ d s σ η C _ hd hu hc ih =>
    obtain ⟨t, f⟩ := ih
    have st : Step d k' k'' := step_of_cyc C hd ⟨hu, fun v => by
      rcases hc v with h | h | h
      · exact Or.inl h
      · exact Or.inr (unrIn_of_splitIn C.le h)
      · exact Or.inr h.1⟩ f
    exact ⟨t.tail ⟨d, st⟩, st.2.1⟩

theorem tower_of_twr_of_spl (B : Set (Ideal Zb)) {K K' : Fld} (ht : FieldTower₃ K K') (hB : ∀ P ∈ B, Spl K P) :
    AutomorphicTensorProduct.Tower B K K' := by
  induction ht with
  | refl => exact AutomorphicTensorProduct.Tower.refl K
  | @tail K₁ K₂ t hs ih =>
    obtain ⟨d, st⟩ := hs
    haveI := st.1.1.fd
    haveI := st.2.1.1.fd
    haveI := CharactersWithLocalConditions.nf K₁
    haveI := CharactersWithLocalConditions.nf K₂
    obtain ⟨cm1, -⟩ := fd_cm K₁ st.1
    obtain ⟨cm2, u2⟩ := fd_cm K₂ st.2.1
    obtain ⟨-, s, σ, η, C⟩ := step_cyc st
    refine AutomorphicTensorProduct.Tower.step K K₁ K₂ d s σ η C ih st.2.2.1 u2 fun v => ?_
    by_cases hv : AutomorphicTensorProduct.Split v
    · exact Or.inl hv
    refine Or.inr (Or.inr ⟨unrIn_of C.le fun P hP e => ?_, Set.disjoint_left.2 fun P hP hPB => ?_⟩)
    · have ev : (pt K₁ P hP).v = v := HeightOneSpectrum.ext e
      refine (st.2.2.2.2.2 P hP).resolve_left fun hs => hv ?_
      rw [← ev]
      exact (spl_iff K₁ P hP).1 hs
    · obtain ⟨hPm, v', hv', e⟩ := hP
      rw [Set.mem_singleton_iff] at hv'
      subst hv'
      have ev : (pt K₁ P hPm).v = v' := HeightOneSpectrum.ext e
      apply hv
      rw [← ev]
      exact (spl_iff K₁ P hPm).1 (spl_of_tower t st.1 (hB P hPB))

end ke
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open scoped Pointwise

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem frob_pow {K : Fld} {P : Ideal Zb} {φ : G} (hφ : IsFrob K P φ) (j : ℕ) (x : Zb) :
    φ ^ j • x - x ^ (GaloisComparison.qq K P ^ j) ∈ P := by
  rw [← Ideal.Quotient.eq]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (hφ.2 (φ ^ j • x)), map_pow, ih, ← map_pow, ← pow_mul]
    rfl

theorem qq_le_of_smul_sub_pow_mem {L : Fld} {P : Ideal Zb} [P.IsMaximal] {ψ : G} {Q : ℕ} (hψ : ψ ∈ Gal L)
    (hF : ∀ x : Zb, ψ • x - x ^ Q ∈ P) (hQ : 1 < Q) : GaloisComparison.qq L P ≤ Q := by
  have key : ∀ x : 𝓞 L, x - x ^ Q ∈ P.under (𝓞 L) := fun x => by
    have := hF (algebraMap (𝓞 L) Zb x)
    rw [smul_alg hψ x] at this
    simp only [Ideal.under, Ideal.mem_comap, map_sub, map_pow]
    exact this
  show Nat.card (𝓞 L ⧸ P.under (𝓞 L)) ≤ _
  by_cases hf : Finite (𝓞 L ⧸ P.under (𝓞 L))
  · haveI : (P.under (𝓞 L)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
    letI := Ideal.Quotient.field (P.under (𝓞 L))
    haveI := Fintype.ofFinite (𝓞 L ⧸ P.under (𝓞 L))
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    calc _ ≤ (X ^ Q - X : (𝓞 L ⧸ P.under (𝓞 L))[X]).natDegree :=
          Polynomial.card_le_degree_of_subset_roots (fun y _ => ?_)
      _ = Q := FiniteField.X_pow_card_sub_X_natDegree_eq _ hQ
    rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hQ)]
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have := (Ideal.Quotient.eq_zero_iff_mem).2 (key x)
    simp only [map_sub, map_pow] at this
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← neg_eq_zero, neg_sub]
    exact this
  · rw [not_finite_iff_infinite] at hf
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

theorem exists_unramified_residueCard_sup_eq_pow (K : Fld) (P : Ideal Zb) (f : ℕ) (fd : FiniteDimensional ℚ K) (hP : P.IsMaximal)
    (hf : 0 < f) : ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ Ine P ≤ Gal N ∧
      GaloisComparison.qq (K ⊔ N) P = GaloisComparison.qq K P ^ f := by
  haveI := hP
  have hq : 1 < GaloisComparison.qq K P := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  have hqf : 1 < GaloisComparison.qq K P ^ f := Nat.one_lt_pow hf.ne' hq
  haveI : NeZero (GaloisComparison.qq K P ^ f - 1) := ⟨by omega⟩
  have qin : (GaloisComparison.qq K P : Zb) ∈ P := WeilDeligneTheory.F.q_mem (WeilDeligneTheory.ptP K fd P hP)
  have out : ClassFieldsTheory.R.Out (GaloisComparison.qq K P ^ f - 1) P := by
    intro e
    have e2 : ((GaloisComparison.qq K P ^ f : ℕ) : Zb) ∈ P := by
      push_cast; exact Ideal.pow_mem_of_mem P qin f hf
    have : (1 : Zb) ∈ P := by
      have := sub_mem e2 e
      rwa [Nat.cast_sub hqf.le, Nat.cast_one, sub_sub_cancel] at this
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)
  have e1 : ((GaloisComparison.qq K P ^ f : ℕ) : ZMod (GaloisComparison.qq K P ^ f - 1)) = 1 := by
    have : GaloisComparison.qq K P ^ f = (GaloisComparison.qq K P ^ f - 1) + 1 := by omega
    rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  refine ⟨AutomorphyLiftingStatement.cyc (GaloisComparison.qq K P ^ f - 1), fd_cyc (NeZero.pos _), ⟨bot_le, fun g _ h hh => ?_⟩,
    fun g hg => ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 (ClassFieldsTheory.R.modCyclotomicChar_eq_one_of_mem_inertia out hg), le_antisymm ?_ ?_⟩
  · refine ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 ?_
    rw [map_mul, map_mul, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 hh, mul_one, map_inv, mul_inv_cancel]
  · obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
    refine qq_le_of_smul_sub_pow_mem (ψ := φ ^ f) ?_ (frob_pow hφ f) hqf
    rw [mem_Gal_sup]
    refine ⟨pow_mem hφ.1 f, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 (Units.ext ?_)⟩
    rw [map_pow, Units.val_pow_eq_pow_val, ClassFieldsTheory.R.modCyclotomicChar_frobenius out hφ, ← Nat.cast_pow, e1, Units.val_one]
  · obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob (K ⊔ AutomorphyLiftingStatement.cyc (GaloisComparison.qq K P ^ f - 1)) P
    have h1 := ClassFieldsTheory.R.modCyclotomicChar_frobenius out hψ
    rw [ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 ((mem_Gal_sup.1 hψ.1).2), Units.val_one] at h1
    have h1' : ((1 : ℕ) : ZMod (GaloisComparison.qq K P ^ f - 1)) =
        ((GaloisComparison.qq (K ⊔ AutomorphyLiftingStatement.cyc (GaloisComparison.qq K P ^ f - 1)) P : ℕ) : ZMod (GaloisComparison.qq K P ^ f - 1)) := by rw [Nat.cast_one]; exact h1
    have hL : 1 < GaloisComparison.qq (K ⊔ AutomorphyLiftingStatement.cyc (GaloisComparison.qq K P ^ f - 1)) P := WeilDeligneTheory.one_lt_residueCard₁₃ _ P
    have h2 := (Nat.modEq_iff_dvd' hL.le).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h1')
    have := Nat.le_of_dvd (by omega) h2
    omega

end ke
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem cm_eq {L E₀ : Fld} (cm : CM (kp L) L) (hE : ImaginaryQuadratic E₀) (hle : E₀ ≤ L) : kp L ⊔ E₀ = L := by
  obtain ⟨-, -, -, c1, ⟨c, hc⟩, -, -, -⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cmf (kp L) E₀ cm.tr hE
  exact le_antisymm (sup_le cm.le hle) fun a ha => mem_of_fixed fun g hg => by
    obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
    by_cases gk : g ∈ Gal L
    · exact mem_Gal.1 gk a ha
    · exfalso
      have := cm.two g g1 c (kb.conj_mem hc) gk (cm.cx c hc)
      exact (c1 c hc).2.1 (by simpa using mul_mem (inv_mem g2) (Gal_anti hle this))

theorem fd_sup {K L M : Fld} (hK : Fd K) (hL : Fd L) (hM : Fd M) (hKL : K ≤ L) (hKM : K ≤ M) :
    Fd (L ⊔ M) := by
  obtain ⟨-, ⟨E₀, hE, hle, hdd⟩, ⟨m, x, hm, hx, hx2⟩⟩ := hK
  have eL := cm_eq hL.1 hE (hle.trans hKL)
  have eM := cm_eq hM.1 hE (hle.trans hKM)
  have eN : L ⊔ M = (kp L ⊔ kp M) ⊔ E₀ := by
    conv_lhs => rw [← eL, ← eM]
    rw [sup_sup_sup_comm, sup_idem]
  obtain ⟨_, nfN, cmN, -⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cmf (kp L ⊔ kp M) E₀ (hL.1.tr.sup hM.1.tr) hE
  rw [eN]
  have unr : AutomorphicTensorProduct.IsUnramifiedCMField ((kp L ⊔ kp M) ⊔ E₀ : Fld) := by
    refine (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le (k := ((kp L ⊔ kp M) ⊔ E₀ : Fld))).2 fun P hP => ?_
    rw [kb.maximalReal_eq_maximalReal, ← eN]
    intro g hg
    obtain ⟨hI, hk⟩ := Subgroup.mem_inf.1 hg
    exact mem_Gal_sup.2 ⟨hL.1.unr P hP ⟨hI, Gal_anti (maximalReal_le_of_le le_sup_left) hk⟩,
      hM.1.unr P hP ⟨hI, Gal_anti (maximalReal_le_of_le le_sup_right) hk⟩⟩
  exact (fd_iff _).2 ⟨⟨cmN, unr⟩, ⟨E₀, hE, le_sup_right, hdd⟩,
    ⟨m, x, hm, eN ▸ (le_sup_left : L ≤ L ⊔ M) (hKL hx), hx2⟩⟩

end ke
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem hom_pow {M : Type} [Group M] {H : Subgroup G} {ξ : G → M} (h : IsHom H ξ) {g : G} (hg : g ∈ H)
    (n : ℕ) : ξ (g ^ n) = ξ g ^ n := by
  induction n with
  | zero =>
    have := h 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    rw [pow_zero, pow_zero]
    exact mul_left_cancel (a := ξ 1) (by rw [mul_one]; exact this.symm)
  | succ n ih => rw [pow_succ, h _ (pow_mem hg n) g hg, ih, pow_succ]

theorem fieldTower_sup_of_towers {K K' K₁ : Fld} (hK : Fd K) (h' : FieldTower₃ K K') (h₁ : FieldTower₃ K K₁) : FieldTower₃ K₁ (K₁ ⊔ K') := by
  obtain ⟨f1, le1⟩ := fieldTower_isUnramifiedCMField_and_le h₁ hK
  induction h' with
  | refl =>
    rw [sup_eq_left.2 le1]
    exact Relation.ReflTransGen.refl
  | @tail Ki Kj t hs ih =>
    obtain ⟨d, fi, fj, hd, lij, ⟨ξ, hξ, hk, -, -, -⟩, ram⟩ := hs
    have lKi := (fieldTower_isUnramifiedCMField_and_le t hK).2
    have fL : Fd (K₁ ⊔ Ki) := (fieldTower_isUnramifiedCMField_and_le ih f1).1
    have hGL : ∀ {x : G}, x ∈ Gal (K₁ ⊔ Ki) → x ∈ Gal Ki := fun hx => Gal_anti le_sup_right hx
    have eL : K₁ ⊔ Kj = K₁ ⊔ Ki ⊔ Kj := by rw [sup_assoc, sup_eq_right.2 lij]
    rw [eL]
    by_cases triv : ∀ g ∈ Gal (K₁ ⊔ Ki), ξ g = 1
    · have : Kj ≤ K₁ ⊔ Ki := fun x hx => mem_of_fixed fun g hg =>
        mem_Gal.1 ((hk g (hGL hg)).1 (triv g hg)) x hx
      rw [sup_eq_left.2 this]
      exact ih
    · push Not at triv
      obtain ⟨g, hg, hne⟩ := triv
      haveI : Fact d.Prime := ⟨hd⟩
      have ha : Multiplicative.toAdd (ξ g) ≠ 0 := fun h => hne (toAdd_eq_zero.1 h)
      refine ih.tail ⟨d, fL, fd_sup hK fL fj (lKi.trans le_sup_right) (lKi.trans lij), hd, le_sup_left,
        ⟨ξ, fun a ha b hb => hξ a (hGL ha) b (hGL hb), fun x hx => ?_,
          g ^ (Multiplicative.toAdd (ξ g))⁻¹.val, pow_mem hg _, ?_⟩, fun P hP => ?_⟩
      · rw [mem_Gal_sup]
        exact ⟨fun h => ⟨hx, (hk x (hGL hx)).1 h⟩, fun h => (hk x (hGL hx)).2 h.2⟩
      · rw [hom_pow hξ (hGL hg), ← ofAdd_toAdd (ξ g), ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
          ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
      · exact (ram P hP).imp (fun hs => spl_mono fi fL le_sup_right hs)
          (fun hI x hx => mem_Gal_sup.2 ⟨hx.2, hI ⟨hx.1, hGL hx.2⟩⟩)

end ke
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace hi

theorem xi_one {d : ℕ} {H : Subgroup G} {ξ : G → Multiplicative (ZMod d)} (hξ : IsHom H ξ) : ξ 1 = 1 := by
  simpa using ke.hom_pow hξ (one_mem H) 0

theorem step_normal {d : ℕ} {K M : Fld} (h : Step d K M) : ∀ g ∈ Gal K, ∀ x ∈ Gal M, g * x * g⁻¹ ∈ Gal M := by
  obtain ⟨-, -, -, hle, ⟨ξ, hξ, hk, -⟩, -⟩ := h
  intro g hg x hx
  have hxK : x ∈ Gal K := Gal_anti hle hx
  have hinv : ξ g⁻¹ * ξ g = 1 := by rw [← hξ _ ((Gal K).inv_mem hg) _ hg, inv_mul_cancel, xi_one hξ]
  rw [← hk _ ((Gal K).mul_mem ((Gal K).mul_mem hg hxK) ((Gal K).inv_mem hg)),
    hξ _ ((Gal K).mul_mem hg hxK) _ ((Gal K).inv_mem hg), hξ _ hg _ hxK, (hk x hxK).2 hx, mul_one, mul_comm, hinv]

theorem step_out {d : ℕ} {K M : Fld} (h : Step d K M) : ∃ g ∈ Gal K, g ∉ Gal M := by
  obtain ⟨-, -, hd, -, ⟨ξ, -, hk, s, hs, e⟩, -⟩ := h
  refine ⟨s, hs, fun hm => ?_⟩
  have h1 := (hk s hs).2 hm
  rw [e] at h1
  have : Fact d.Prime := ⟨hd⟩
  exact one_ne_zero (ofAdd_eq_one.1 h1)

theorem qq_eq_of_loc_le_gal {K K' : Fld} [FiniteDimensional ℚ K] [FiniteDimensional ℚ K'] (hle : K ≤ K') {P : Ideal Zb}
    [P.IsMaximal] (h : loc K P ≤ Gal K') : GaloisComparison.qq K' P = GaloisComparison.qq K P := by
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hle P
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
  have q1 := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  have hle' : GaloisComparison.qq K' P ≤ GaloisComparison.qq K P := ke.qq_le_of_smul_sub_pow_mem (h (WeilDeligneTheory.frob_loc hφ)) hφ.2 q1
  rw [hf] at hle' ⊢
  have : f = 1 := by
    by_contra hne
    have : GaloisComparison.qq K P ^ 2 ≤ GaloisComparison.qq K P ^ f := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  rw [this, pow_one]

theorem qq_eq_pow_of_inert {m : ℕ} {K M : Fld} (hs : Step m K M) [FiniteDimensional ℚ K] [FiniteDimensional ℚ M]
    {P : Ideal Zb} [P.IsMaximal] (hI : Ine P ⊓ Gal K ≤ Gal M) {φ : G} (hφ : IsFrob K P φ) (hφM : φ ∉ Gal M) :
    GaloisComparison.qq M P = GaloisComparison.qq K P ^ m := by
  obtain ⟨-, -, hm, hle, ⟨ξ, hξ, hk, -⟩, -⟩ := hs
  have : Fact m.Prime := ⟨hm⟩
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hle P
  have q1 := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  have hpm : φ ^ m ∈ Gal M := (hk _ (pow_mem hφ.1 m)).1 (by
    rw [ke.hom_pow hξ hφ.1 m, ← ofAdd_toAdd (ξ φ), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      ofAdd_zero])
  have up : GaloisComparison.qq M P ≤ GaloisComparison.qq K P ^ m := ke.qq_le_of_smul_sub_pow_mem hpm (ke.frob_pow hφ m) (Nat.one_lt_pow hm.ne_zero q1)
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob M P
  have hdeg : WeilDeligneTheory.IsDeg K P ψ f := ⟨Gal_anti hle hψ.1, f, 0, by simp, fun x => by
    have := hψ.2 x
    rw [show Nat.card (𝓞 M ⧸ P.under (𝓞 M)) = GaloisComparison.qq K P ^ f from hf] at this
    simpa using this⟩
  have hin := (WeilDeligneTheory.isDeg_iff hφ).1 hdeg
  have hfM : φ ^ f ∈ Gal M := by
    have h2 : (φ ^ (f : ℤ))⁻¹ * ψ ∈ Gal M := hI hin
    have := (Gal M).mul_mem hψ.1 ((Gal M).inv_mem h2)
    simpa [zpow_natCast] using this
  have hdvd : m ∣ f := by
    have e := (hk _ (pow_mem hφ.1 f)).2 hfM
    rw [ke.hom_pow hξ hφ.1 f, ← ofAdd_toAdd (ξ φ), ← ofAdd_nsmul, nsmul_eq_mul] at e
    have e' : (f : ZMod m) * Multiplicative.toAdd (ξ φ) = 0 := ofAdd_eq_one.1 e
    have ha : Multiplicative.toAdd (ξ φ) ≠ 0 := fun h0 =>
      hφM ((hk φ hφ.1).1 (by rw [← ofAdd_toAdd (ξ φ), h0, ofAdd_zero]))
    exact (ZMod.natCast_eq_zero_iff f m).1 ((mul_eq_zero.1 e').resolve_right ha)
  have hfm : f ≤ m := by
    rw [hf] at up
    exact (Nat.pow_le_pow_iff_right q1).1 up
  rw [hf, le_antisymm hfm (Nat.le_of_dvd f0 hdvd)]

end hi
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem tr_of_conj {L : Fld} (fd : FiniteDimensional ℚ L) (h : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal L) : TR L := by
  haveI := CharactersWithLocalConditions.nf L
  refine ⟨fd, ⟨fun w => ?_⟩⟩
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb w.embedding
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hcL := h c ⟨φ, hc⟩
  refine RingHom.ext fun x => ?_
  rw [ComplexEmbedding.conjugate_coe_eq, ← hφ]
  rw [← hc, mem_Gal.1 hcL _ x.2]

theorem fd_sup_real {L k : Fld} (hL : Fd L) (fk : FiniteDimensional ℚ k)
    (hk : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal k) : Fd (L ⊔ k) := by
  obtain ⟨cm, ⟨E₀, hE, hle, hdd⟩, ⟨m, x, hm, hx, hx2⟩⟩ := hL
  have eL := cm_eq cm hE hle
  have eN : L ⊔ k = (kp L ⊔ k) ⊔ E₀ := by
    conv_lhs => rw [← eL]
    rw [sup_right_comm]
  obtain ⟨_, nfN, cmN, -⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cmf (kp L ⊔ k) E₀ (cm.tr.sup (tr_of_conj fk hk)) hE
  have kle : k ≤ kp (L ⊔ k) := le_inf le_sup_right fun a ha =>
    (IntermediateField.mem_fixedField_iff _ _).2 fun g hg =>
      mem_Gal.1 ((Subgroup.closure_le _).2 (fun c hc => hk c hc) hg) a ha
  rw [eN]
  have unr : AutomorphicTensorProduct.IsUnramifiedCMField ((kp L ⊔ k) ⊔ E₀ : Fld) := by
    refine (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le (k := ((kp L ⊔ k) ⊔ E₀ : Fld))).2 fun P hP => ?_
    rw [kb.maximalReal_eq_maximalReal, ← eN]
    intro g hg
    obtain ⟨hI, hg'⟩ := Subgroup.mem_inf.1 hg
    exact mem_Gal_sup.2 ⟨cm.unr P hP ⟨hI, Gal_anti (maximalReal_le_of_le le_sup_left) hg'⟩, Gal_anti kle hg'⟩
  exact (fd_iff _).2 ⟨⟨cmN, unr⟩, ⟨E₀, hE, le_sup_right, hdd⟩,
    ⟨m, x, hm, eN ▸ (le_sup_left : L ≤ L ⊔ k) hx, hx2⟩⟩

end ke
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem fieldTower_sup_of_solvableStep {L₀ E : Fld} (h0 : Fd L₀) (hE : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal E)
    (ram : ∀ P : Ideal Zb, P.IsMaximal → Spl L₀ P ∨ Ine P ≤ Gal E) :
    ∀ (N : ℕ) (F L : Fld), ((Gal E).subgroupOf (Gal F)).index = N → SolStep F E → F ≤ L →
      FieldTower₃ L₀ L → FieldTower₃ L₀ (L ⊔ E) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro F L hN S hFL tL
  obtain ⟨le, fd, nm, sol⟩ := S
  haveI := fd
  haveI := nm
  haveI := sol
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional E
  have fL : Fd L := (fieldTower_isUnramifiedCMField_and_le tL h0).1
  by_cases c : Nontrivial (Gal F ⧸ (Gal E).subgroupOf (Gal F))
  swap
  · have : (Gal E).subgroupOf (Gal F) = ⊤ := by simpa [QuotientGroup.nontrivial_iff] using c
    have eF : E ≤ F := fun a ha => mem_of_fixed fun g hg =>
      mem_Gal.1 (Subgroup.subgroupOf_eq_top.1 this hg) a ha
    rw [sup_eq_left.2 (eF.trans hFL)]
    exact tL
  obtain ⟨d, f, s, hd, hs⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.ex_zmod (Γ := Gal F ⧸ (Gal E).subgroupOf (Gal F))
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
  let x := f.comp (QuotientGroup.mk' ((Gal E).subgroupOf (Gal F)))
  let H : Subgroup G := x.ker.map (Gal F).subtype
  have l1 : Gal E ≤ H := fun g hg => ⟨⟨g, Gal_anti le hg⟩, by
    show f _ = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (N := (Gal E).subgroupOf (Gal F)) _).2 hg,
      map_one], rfl⟩
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono l1 (isOpen_Gal E)
  let k : Fld := IntermediateField.fixedField H
  have e : Gal k = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have l2 : Gal k ≤ Gal F := e ▸ Subgroup.map_subtype_le _
  have a1 : F ≤ k := fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (l2 hg) a ha
  have a2 : k ≤ E := fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (e ▸ l1 hg) a ha
  have mk : ∀ g : Gal F, x g = 1 ↔ (g : G) ∈ Gal k := fun g => by
    rw [e]; exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨y, h, e⟩ => Subtype.ext e ▸ h⟩
  haveI : Fact d.Prime := ⟨hd⟩
  have fk : FiniteDimensional ℚ k := FiniteDimensional.of_injective
    (IntermediateField.inclusion a2).toLinearMap (IntermediateField.inclusion_injective a2)
  have tL' : FieldTower₃ L₀ (L ⊔ k) := by
    let ξ : G → Multiplicative (ZMod d) := WeilDeligneTheory.R.ext1 (H := Gal F) fun g => x g
    have hξ : ∀ g (hg : g ∈ Gal F), ξ g = x ⟨g, hg⟩ := fun g hg => WeilDeligneTheory.R.ext1_mem _ hg
    have hGL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti hFL hg
    by_cases triv : ∀ g ∈ Gal L, ξ g = 1
    · have : k ≤ L := fun a ha => mem_of_fixed fun g hg =>
        mem_Gal.1 ((mk ⟨g, hGL hg⟩).1 ((hξ g (hGL hg)).symm.trans (triv g hg))) a ha
      rw [sup_eq_left.2 this]
      exact tL
    push Not at triv
    obtain ⟨g, hg, hne⟩ := triv
    have ha : Multiplicative.toAdd (ξ g) ≠ 0 := fun h => hne (toAdd_eq_zero.1 h)
    have hom : IsHom (Gal L) ξ := fun a ha' b hb => by
      rw [hξ a (hGL ha'), hξ b (hGL hb), hξ _ (mul_mem (hGL ha') (hGL hb)), ← map_mul]
      rfl
    refine tL.tail ⟨d, fL, fd_sup_real fL fk (fun c hc => Gal_anti a2 (hE c hc)), hd, le_sup_left,
      ⟨ξ, hom, fun y hy => ?_, g ^ (Multiplicative.toAdd (ξ g))⁻¹.val, pow_mem hg _, ?_⟩,
      fun P hP => ?_⟩
    · rw [mem_Gal_sup, hξ y (hGL hy), mk]
      exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    · rw [hom_pow hom hg, ← ofAdd_toAdd (ξ g), ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
        ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
    · rcases ram P hP with h | h
      · exact Or.inl (spl_of_tower tL fL h)
      · exact Or.inr fun y hy => mem_Gal_sup.2 ⟨hy.2, Gal_anti a2 (h hy.1)⟩
  have lt : ((Gal E).subgroupOf (Gal k)).index < N := by
    rw [← hN]
    have m := Subgroup.relIndex_mul_relIndex (Gal E) (Gal k) (Gal F) (Gal_anti a2) l2
    have i0 : (Gal E).relIndex (Gal F) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have i1 : (Gal k).relIndex (Gal F) ≠ 1 := fun h => by
      have := (mk s).2 (Subgroup.relIndex_eq_one.1 h s.2)
      exact one_ne_zero (α := ZMod d) (hs.symm.trans this)
    show (Gal E).relIndex (Gal k) < (Gal E).relIndex (Gal F)
    rw [← m] at i0 ⊢
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul i0))
      (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨right_ne_zero_of_mul i0, i1⟩)
  have sk : SolStep k E := by
    obtain ⟨m, hm⟩ := sol
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk'] at hm
    exact WeilDeligneTheory.B.Sol.step ⟨fd, ⟨a2, fun g hg a ha => nm.conj_mem ⟨a, Gal_anti le ha⟩ ha ⟨g, l2 hg⟩⟩, m,
      fun g hg => hm (map_derivedSeries_le_derivedSeries (Subgroup.inclusion l2) m ⟨g, hg, rfl⟩)⟩
  have := ih _ lt k (L ⊔ k) rfl sk le_sup_right tL'
  rwa [sup_assoc, sup_eq_right.2 a2] at this

end ke
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Pointwise

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem gal_conj_mem_of_maximalReal {L : Fld} (cm : CM (kp L) L) :
    ∀ a ∈ Gal (kp L), ∀ h ∈ Gal L, a * h * a⁻¹ ∈ Gal L := by
  intro a ha h hh
  by_cases aL : a ∈ Gal L
  · exact mul_mem (mul_mem aL hh) (inv_mem aL)
  · have h1 : a * h ∉ Gal L := fun e => aL (by simpa using mul_mem e (inv_mem hh))
    have h2 : a⁻¹ ∉ Gal L := fun e => aL (by simpa using inv_mem e)
    exact cm.two _ (mul_mem ha (Gal_anti cm.le hh)) _ (inv_mem ha) h1 h2

theorem gal_norm_step {d : ℕ} {K K₂ : Fld} (st : Step d K K₂) :
    ∀ a ∈ Gal K, ∀ h ∈ Gal K₂, a * h * a⁻¹ ∈ Gal K₂ := by
  obtain ⟨-, -, -, le, ⟨ξ, hξ, hk, -⟩, -⟩ := st
  intro a ha h hh
  have hh' : h ∈ Gal K := Gal_anti le hh
  have one : ξ 1 = 1 := by
    have := hξ 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact mul_left_cancel (a := ξ 1) (by rw [mul_one]; exact this.symm)
  have inv : ξ a⁻¹ = (ξ a)⁻¹ := by
    have := hξ a ha a⁻¹ (inv_mem ha)
    rw [mul_inv_cancel, one] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  refine (hk _ (mul_mem (mul_mem ha hh') (inv_mem ha))).1 ?_
  rw [hξ _ (mul_mem ha hh') _ (inv_mem ha), hξ _ ha _ hh', (hk h hh').2 hh, inv, mul_one,
    mul_inv_cancel]

theorem gal_conj_mem_of_maximalReal_step {d : ℕ} {K K₂ : Fld} (hK : Fd K) (st : Step d K K₂) :
    ∀ g ∈ Gal (kp K), ∀ h ∈ Gal K₂, g * h * g⁻¹ ∈ Gal K₂ := by
  intro g hg h hh
  by_cases gK : g ∈ Gal K
  · exact gal_norm_step st g gK h hh
  obtain ⟨c, cc⟩ := conj_ex
  have c1 : c⁻¹ * g ∈ Gal K := hK.1.two _ (inv_mem (kb.conj_mem cc)) g hg
    (fun e => hK.1.cx c cc (by simpa using inv_mem e)) gK
  have e : g * h * g⁻¹ = c * ((c⁻¹ * g) * h * (c⁻¹ * g)⁻¹) * c⁻¹ := by group
  rw [e]
  exact gal_conj_mem_of_maximalReal st.2.1.1 c (kb.conj_mem cc) _ (gal_norm_step st _ c1 h hh)

theorem disjoint_maximalReal_of_disjoint {K K' X : Fld} (hK : Fd K) (hK' : Fd K') (d : LinearlyDisjointFromGalois K K' X) :
    LinearlyDisjointFromGalois (kp K) (kp K') X := by
  intro g hg
  by_cases gK : g ∈ Gal K
  · obtain ⟨h, hh, e⟩ := d g gK
    exact ⟨h, Gal_anti hK'.1.le hh, e⟩
  obtain ⟨c, cc⟩ := conj_ex
  have c1 : c * g ∈ Gal K := hK.1.two c (kb.conj_mem cc) g hg (hK.1.cx c cc) gK
  obtain ⟨h, hh, e⟩ := d _ c1
  refine ⟨c⁻¹ * h, mul_mem (inv_mem (kb.conj_mem cc)) (Gal_anti hK'.1.le hh), ?_⟩
  simpa [mul_assoc] using e

theorem dec_conj (g x : G) (P : Ideal Zb) : g * x * g⁻¹ ∈ Dec (g • P) ↔ x ∈ Dec P := by
  simp only [Dec, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_smul]
  exact smul_left_cancel_iff g

theorem prime_mem {K : Fld} (fd : FiniteDimensional ℚ K) {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  haveI := hP
  have q := WeilDeligneTheory.F.q_mem (WeilDeligneTheory.ptP K fd P hP)
  haveI := fd
  have q2 : 1 < GaloisComparison.qq K P := WeilDeligneTheory.one_lt_residueCard₁₃ K P
  obtain ⟨p, hp, hpP⟩ := exists_prime_mem (P := P) (n := GaloisComparison.qq K P) (by omega) q
  exact ⟨p, Nat.prime_of_mem_primeFactors hp, hpP⟩

end ke
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise Classical

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem ex_E (K X : Fld) (S : Finset (Ideal Zb)) (N : Ideal Zb → Fld) (hK : Fd K)
    (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X) (hS : GreenbergWilesCohomology.Reps (kp K) S)
    (hN : ∀ P ∈ S, FiniteDimensional ℚ (N P) ∧
      ∀ g ∈ loc (kp K) P, ∀ h ∈ loc K P ⊓ Gal (N P), g * h * g⁻¹ ∈ Gal (N P)) :
    ∃ E : Fld, SolStep (kp K) E ∧ LinearlyDisjointFromGalois (kp K) E (X ⊔ K) ∧ (∀ P ∈ S, loc E P = loc (K ⊔ N P) P) ∧
      ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal E := by
  haveI := hK.1.fd
  haveI := hK.1.tr.1
  haveI := CharactersWithLocalConditions.nf (kp K)
  have hFK : kp K ≤ K := hK.1.le
  have gA : GalOver (kp K) (X ⊔ K) := ⟨hFK.trans le_sup_right, fun g hg h hh => by
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨gX.2 g hg h h1, gal_conj_mem_of_maximalReal hK.1 g hg h h2⟩⟩
  let vF : ∀ P ∈ S, HeightOneSpectrum (𝓞 (kp K)) := fun P hP => (WeilDeligneTheory.ptP (kp K) hK.1.tr.1 P (hS.1 P hP)).v
  let SF : Finset (HeightOneSpectrum (𝓞 (kp K))) := S.attach.image fun P => vF P.1 P.2
  let Pc : HeightOneSpectrum (𝓞 (kp K)) → Ideal Zb := fun v =>
    if h : ∃ P ∈ S, P.under (𝓞 (kp K)) = v.asIdeal then h.choose else ⊥
  have hPc : ∀ P (hP : P ∈ S), Pc (vF P hP) = P := fun P hP => by
    have h : ∃ Q ∈ S, Q.under (𝓞 (kp K)) = (vF P hP).asIdeal := ⟨P, hP, rfl⟩
    simp only [Pc, dif_pos h]
    obtain ⟨hQ, e⟩ := h.choose_spec
    haveI := hS.1 P hP
    haveI := hS.1 _ hQ
    obtain ⟨g, hg, e'⟩ := trans_primes (kp K) P h.choose e.symm
    exact (hS.2 P hP _ hQ ⟨g, hg, e'⟩).symm
  obtain ⟨E, sE, dE, lE, rE⟩ := WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂ (kp K) (X ⊔ K) inferInstance gA SF
    Finset.univ Pc (fun v => K ⊔ N (Pc v)) (fun _ => True) (fun v hv => by
      obtain ⟨⟨P, hP⟩, -, rfl⟩ := Finset.mem_image.1 hv
      rw [hPc P hP]
      haveI := (hN P hP).1
      refine ⟨hS.1 P hP, rfl, hFK.trans le_sup_left, inferInstance, fun g hg h hh => ?_⟩
      obtain ⟨hD, hG⟩ := Subgroup.mem_inf.1 hh
      obtain ⟨hK', hN'⟩ := mem_Gal_sup.1 hG
      obtain ⟨gD, gF⟩ := Subgroup.mem_inf.1 hg
      refine Subgroup.mem_inf.2 ⟨mul_mem (mul_mem gD hD) (inv_mem gD), mem_Gal_sup.2 ⟨gal_conj_mem_of_maximalReal hK.1 g gF h hK', ?_⟩⟩
      exact (hN P hP).2 g hg h ⟨⟨hD, hK'⟩, hN'⟩)
  refine ⟨E, sE, dE, fun P hP => ?_, fun c ⟨φ, hc⟩ => ?_⟩
  · have := lE _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨P, hP⟩))
    rwa [hPc P hP] at this
  · have hr : (InfinitePlace.mk (φ.comp (algebraMap (kp K) Qb))).IsReal := hK.1.tr.2.isReal _
    exact (rE _ (Finset.mem_univ _) hr c ⟨φ, rfl, hc⟩).2 trivial

end ke
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise Classical

noncomputable section
namespace PolarisedDeformation
namespace ke

theorem exists_tower_disjoint_prescribed_decomposition (hq : AutomorphicTensorProduct.Quad) (K X : Fld) (S : Finset (Ideal Zb)) (N : Ideal Zb → Fld) (hK : Fd K)
    (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X) (hS : GreenbergWilesCohomology.Reps (kp K) S)
    (hN : ∀ P ∈ S, FiniteDimensional ℚ (N P) ∧
      ∀ g ∈ loc (kp K) P, ∀ h ∈ loc K P ⊓ Gal (N P), g * h * g⁻¹ ∈ Gal (N P)) :
    ∃ K', FieldTower₃ K K' ∧ Fd K' ∧ LinearlyDisjointFromGalois (kp K) (kp K') X ∧ LinearlyDisjointFromGalois K K' X ∧ ∀ P ∈ S, ∀ g ∈ Gal (kp K),
      Spl K' (g • P) ∧ ∀ x, g * x * g⁻¹ ∈ loc K' (g • P) ↔ x ∈ loc K P ⊓ Gal (N P) := by
  obtain ⟨E, sE, dE, lE, Ereal⟩ := ex_E K X S N hK fX gX hS hN
  haveI := hK.1.fd
  haveI := CharactersWithLocalConditions.nf K
  obtain ⟨cmK, uK⟩ := fd_cm K hK
  haveI := hK.1.tr.1
  haveI := CharactersWithLocalConditions.nf (kp K)
  haveI : FiniteDimensional ℚ E := sE.2.1
  have hFK : kp K ≤ K := hK.1.le
  have gE := WeilDeligneTheory.SolStep.galOver sE
  obtain ⟨n, hn⟩ := AutomorphyLiftingStatement.ram_bound sE.2.1
  obtain ⟨B₁, hB₁⟩ := CharactersWithLocalConditions.exists_places K ((Finset.range (n + 1)).filter Nat.Prime)
    (fun p hp => (Finset.mem_filter.1 hp).2)
  let vF : ∀ P ∈ S, HeightOneSpectrum (𝓞 (kp K)) := fun P hP =>
    (WeilDeligneTheory.ptP (kp K) hK.1.tr.1 P (hS.1 P hP)).v
  let B₂ : Finset (AutomorphicTensorProduct.Pl K) := S.attach.biUnion fun P => BaseChangeAndInduction.ov hFK (vF P.1 P.2)
  have gX₂ : GalOver K (X ⊔ E ⊔ K) := ⟨le_sup_right, fun g hg h hh => by
    obtain ⟨h12, h3⟩ := mem_Gal_sup.1 hh
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 h12
    have gF : g ∈ Gal (kp K) := Gal_anti hFK hg
    exact mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨gX.2 g gF h h1, gE.2 g gF h h2⟩,
      mul_mem (mul_mem hg h3) (inv_mem hg)⟩⟩
  obtain ⟨K₂, _, _, s, σ, ξ, C, ok, dq, hB, -⟩ := hq K (X ⊔ E ⊔ K) (B₁ ∪ B₂) ∅ uK inferInstance gX₂
  have st : Step 2 K K₂ := step_of_cyc C Nat.prime_two ok hK
  have f2 : Fd K₂ := st.2.1
  have spK₂ : ∀ P ∈ S, ∀ g ∈ Gal (kp K), Spl K₂ (g • P) ∧ loc K (g • P) ≤ Gal K₂ := by
    intro P hP g hg
    have hgP : (g • P).IsMaximal := WeilDeligneTheory.max_smul g (hS.1 P hP)
    have mem : (pt K (g • P) hgP).v ∈ B₁ ∪ B₂ := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨P, hP⟩, Finset.mem_attach _ _, ?_⟩)
      refine BaseChangeAndInduction.mem_placesOver₆.2 ((under_place_point_of_le (kp K) K (g • P) hgP hFK).trans (HeightOneSpectrum.ext ?_))
      exact (Same.under ⟨g, hg, rfl⟩).symm
    obtain ⟨h1, h2⟩ := hB _ mem
    refine ⟨(spl_iff K₂ (g • P) hgP).2 (h2 _ (under_place_point_of_le K K₂ (g • P) hgP st.2.2.2.1)), ?_⟩
    have := (splitIn_iff K K₂ (g • P) hgP st.2.2.2.1).1 h1 1 (one_mem _)
    rwa [one_smul] at this
  have ramK₂ : ∀ P : Ideal Zb, P.IsMaximal → Spl K₂ P ∨ Ine P ≤ Gal E := by
    intro P hP
    obtain ⟨p, hp, hpP⟩ := prime_mem hK.1.fd hP
    by_cases hpn : p ≤ n
    · left
      have mem : (pt K P hP).v ∈ B₁ ∪ B₂ := Finset.mem_union_left _ ((hB₁ _).2
        ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩, (nat_mem_under K P p).2 hpP⟩)
      exact (spl_iff K₂ P hP).2 ((hB _ mem).2 _ (under_place_point_of_le K K₂ P hP st.2.2.2.1))
    · exact Or.inr (hn p hp (by omega) P hP hpP)
  have t2 : FieldTower₃ K₂ (K₂ ⊔ E) := fieldTower_sup_of_solvableStep f2 Ereal ramK₂ _ (kp K) K₂ rfl sE
    (hFK.trans st.2.2.2.1) Relation.ReflTransGen.refl
  have fK' : Fd (K₂ ⊔ E) := (fieldTower_isUnramifiedCMField_and_le t2 f2).1
  have dK : LinearlyDisjointFromGalois K (K₂ ⊔ E) X := by
    intro g hg
    obtain ⟨h₁, h₁E, e1⟩ := dE g (Gal_anti hFK hg)
    obtain ⟨e1X, e1K⟩ := mem_Gal_sup.1 e1
    have h₁K : h₁ ∈ Gal K := by simpa using mul_mem hg (inv_mem e1K)
    obtain ⟨h₂, h₂K, e2⟩ := dq h₁ h₁K
    obtain ⟨obj68, -⟩ := mem_Gal_sup.1 e2
    obtain ⟨e2X, e2E⟩ := mem_Gal_sup.1 obj68
    have h₂E : h₂ ∈ Gal E := by simpa using mul_mem h₁E (inv_mem e2E)
    refine ⟨h₂, mem_Gal_sup.2 ⟨h₂K, h₂E⟩, ?_⟩
    have := mul_mem e2X e1X
    simpa [mul_assoc] using this
  have gK' : ∀ a ∈ Gal (kp K), ∀ h ∈ Gal (K₂ ⊔ E), a * h * a⁻¹ ∈ Gal (K₂ ⊔ E) := fun a ha h hh => by
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨gal_conj_mem_of_maximalReal_step hK st a ha h h1, gE.2 a ha h h2⟩
  refine ⟨K₂ ⊔ E, Relation.ReflTransGen.head ⟨2, st⟩ t2, fK', disjoint_maximalReal_of_disjoint hK fK' dK, dK,
    fun P hP g hg => ⟨spl_mono f2 fK' le_sup_left (spK₂ P hP g hg).1, fun x => ?_⟩⟩
  have key : x ∈ loc (K₂ ⊔ E) P ↔ x ∈ loc K P ⊓ Gal (N P) := by
    constructor
    · intro h
      obtain ⟨hD, hG⟩ := Subgroup.mem_inf.1 h
      obtain ⟨-, xE⟩ := mem_Gal_sup.1 hG
      have : x ∈ loc (K ⊔ N P) P := lE P hP ▸ Subgroup.mem_inf.2 ⟨hD, xE⟩
      obtain ⟨xK, xN⟩ := mem_Gal_sup.1 (Subgroup.mem_inf.1 this).2
      exact Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hD, xK⟩, xN⟩
    · intro h
      obtain ⟨h1, xN⟩ := Subgroup.mem_inf.1 h
      obtain ⟨hD, xK⟩ := Subgroup.mem_inf.1 h1
      have : x ∈ loc E P := (lE P hP).symm ▸ Subgroup.mem_inf.2 ⟨hD, mem_Gal_sup.2 ⟨xK, xN⟩⟩
      have x2 : x ∈ Gal K₂ := by
        have := (spK₂ P hP 1 (one_mem _)).2
        rw [one_smul] at this
        exact this h1
      exact Subgroup.mem_inf.2 ⟨hD, mem_Gal_sup.2 ⟨x2, (Subgroup.mem_inf.1 this).2⟩⟩
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ key
  · obtain ⟨hD, hG⟩ := Subgroup.mem_inf.1 h
    refine Subgroup.mem_inf.2 ⟨(dec_conj g x P).1 hD, ?_⟩
    have := gK' g⁻¹ (inv_mem hg) _ hG
    simpa [mul_assoc] using this
  · obtain ⟨hD, hG⟩ := Subgroup.mem_inf.1 h
    exact Subgroup.mem_inf.2 ⟨(dec_conj g x P).2 hD, gK' g hg x hG⟩

end ke
end PolarisedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace PolarisedDeformation

theorem K.fl (hq : AutomorphicTensorProduct.Quad) : K.Fl :=
  ⟨fun K X S N hK fX gX hS hN => ke.exists_tower_disjoint_prescribed_decomposition hq K X S N hK fX gX hS hN,
    fun K P f fd hP hf => ke.exists_unramified_residueCard_sup_eq_pow K P f fd hP hf,
    fun D F B T₀ fF hD hT₀ hT₀D => ke.exists_representatives_superset_subset D F B T₀ fF hD hT₀ hT₀D,
    fun _ _ _ hK h' h₁ => ke.fieldTower_sup_of_towers hK h' h₁,
    fun _ _ B ht hB => ke.tower_of_twr_of_spl B ht hB,
    fun _ _ B hK ht => (ke.tower_of_tower B ht hK).1,
    fun K _ _ h => ke.isUnramifiedCMField_of_base K h,
    fun K _ _ P hP hK => ke.split_iff_split_place K P hP hK⟩

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace hi

theorem step_sup {d : ℕ} {K K' M : Fld} (hs : Step d K M) (hK' : Fd K') (hle : K ≤ K') {g : G}
    (hg : g ∈ Gal K') (hgM : g ∉ Gal M) : Step d K' (K' ⊔ M) := by
  obtain ⟨fi, fj, hd, lij, ⟨ξ, hξ, hk, -⟩, ram⟩ := hs
  have hGL : ∀ {x : G}, x ∈ Gal K' → x ∈ Gal K := fun hx => Gal_anti hle hx
  have hne : ξ g ≠ 1 := fun h => hgM ((hk g (hGL hg)).1 h)
  have : Fact d.Prime := ⟨hd⟩
  have ha : Multiplicative.toAdd (ξ g) ≠ 0 := fun h => hne (toAdd_eq_zero.1 h)
  refine ⟨hK', ke.fd_sup fi hK' fj hle lij, hd, le_sup_left, ⟨ξ, fun a ha b hb => hξ a (hGL ha) b (hGL hb),
    fun x hx => ?_, g ^ (Multiplicative.toAdd (ξ g))⁻¹.val, pow_mem hg _, ?_⟩, fun P hP => ?_⟩
  · rw [mem_Gal_sup]
    exact ⟨fun h => ⟨hx, (hk x (hGL hx)).1 h⟩, fun h => (hk x (hGL hx)).2 h.2⟩
  · rw [ke.hom_pow hξ (hGL hg), ← ofAdd_toAdd (ξ g), ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
      ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
  · exact (ram P hP).imp (fun hsp => ke.spl_mono fi hK' hle hsp)
      (fun hI x hx => mem_Gal_sup.2 ⟨hx.2, hI ⟨hx.1, hGL hx.2⟩⟩)

theorem cos_loc {m : ℕ} {K M : Fld} {σ : Fin m → G} {P : Ideal Zb} (hmem : ∀ j, σ j ∈ Gal K)
    (hn : da.Nsp K M P) : ∃ σ' : Fin m → G, (∀ j, σ' j ∈ loc K P) ∧ ∀ j, (σ j)⁻¹ * σ' j ∈ Gal M := by
  choose σ' h1 h2 using fun j => hn (σ j) (hmem j)
  exact ⟨σ', h1, h2⟩

theorem cos_sup {m : ℕ} {K K' M : Fld} {σ σ' : Fin m → G} (hle : K ≤ K')
    (hcos : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) (h2 : ∀ j, (σ j)⁻¹ * σ' j ∈ Gal M)
    (h3 : ∀ j, σ' j ∈ Gal K') : ∀ g ∈ Gal K', ∃! j, (σ' j)⁻¹ * g ∈ Gal (K' ⊔ M) := by
  intro g hg
  have key : ∀ j, (σ' j)⁻¹ * g ∈ Gal (K' ⊔ M) ↔ (σ j)⁻¹ * g ∈ Gal M := fun j => by
    have e : (σ' j)⁻¹ * g = ((σ j)⁻¹ * σ' j)⁻¹ * ((σ j)⁻¹ * g) := by group
    have hK : (σ' j)⁻¹ * g ∈ Gal K' := (Gal K').mul_mem ((Gal K').inv_mem (h3 j)) hg
    rw [mem_Gal_sup]
    constructor
    · intro h
      have := h.2
      rwa [e, mul_mem_cancel_left ((Gal M).inv_mem (h2 j))] at this
    · intro h
      refine ⟨hK, ?_⟩
      rw [e, mul_mem_cancel_left ((Gal M).inv_mem (h2 j))]
      exact h
  obtain ⟨j, hj, hu⟩ := hcos g (Gal_anti hle hg)
  exact ⟨j, (key j).2 hj, fun j' hj' => hu j' ((key j').1 hj')⟩

end hi
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace hi
variable {l m : ℕ} [Fact l.Prime] {K M : Fld}

theorem c1_hom {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsRep H (c1 θ)) : IsHom H θ := fun a ha b hb =>
  Units.ext (by
    have := congrArg (fun x : GL (Fin 1) (Ol l) => x.val 0 0) (h.1 a ha b hb)
    simpa [c1, TensorProductLifting.dg, Matrix.diagonal_mul_diagonal] using this)

theorem perm_of {σ : Fin m → G} (hmem : ∀ j, σ j ∈ Gal K) (hcos : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) :
    ∀ g ∈ Gal K, ∀ i, ∃ j₀, ∀ j, (σ i)⁻¹ * g * σ j ∈ Gal M ↔ j = j₀ := by
  intro g hg i
  obtain ⟨j₀, h₀, hu⟩ := hcos (g⁻¹ * σ i) ((Gal K).mul_mem ((Gal K).inv_mem hg) (hmem i))
  refine ⟨j₀, fun j => ⟨fun h => hu j ?_, fun h => ?_⟩⟩
  · have := (Gal M).inv_mem h
    simpa [mul_assoc] using this
  · subst h
    have := (Gal M).inv_mem h₀
    simpa [mul_assoc] using this

theorem ind_ex [FiniteDimensional ℚ M] {σ : Fin m → G} {θ : G → (Ol l)ˣ} (hmem : ∀ j, σ j ∈ Gal K)
    (hcos : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) (hθr : IsRep (Gal M) (c1 θ)) :
    ∃ W : Rep m (Ol l), TensorProductLifting.IsInd K M σ θ W ∧ IsRep (Gal K) W := by
  have hperm := perm_of hmem hcos
  have hθ := c1_hom hθr
  have hθ1 : θ 1 = 1 := by simpa using ke.hom_pow hθ (one_mem _) 0
  have cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) (Gal M) := by
    have := continuousOn_pi.1 (continuousOn_pi.1 hθr.2 0) 0
    simpa [gen, c1, TensorProductLifting.dg] using this
  let A : G → Matrix (Fin m) (Fin m) (Ol l) := fun g => Matrix.of fun i j =>
    if (σ i)⁻¹ * g * σ j ∈ Gal M then (θ ((σ i)⁻¹ * g * σ j) : Ol l) else 0
  have mul : ∀ g ∈ Gal K, ∀ h, A (g * h) = A g * A h := fun g hg h => by
    ext i k : 2
    obtain ⟨j₀, hj₀⟩ := hperm g hg i
    have p := (hj₀ j₀).2 rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single j₀ (fun j _ hj => by
      simp only [A, Matrix.of_apply]; rw [if_neg (by rw [hj₀]; exact hj), zero_mul]) (by simp)]
    simp only [A, Matrix.of_apply, if_pos p]
    have e : (σ i)⁻¹ * (g * h) * σ k = ((σ i)⁻¹ * g * σ j₀) * ((σ j₀)⁻¹ * h * σ k) := by group
    rw [e]
    simp only [mul_mem_cancel_left p]
    split_ifs with x
    · rw [hθ _ p _ x, Units.val_mul]
    · simp
  have one : A 1 = 1 := by
    ext i j : 2
    obtain ⟨j₀, hj₀⟩ := hperm 1 (one_mem _) i
    have hi : i = j₀ := (hj₀ i).1 (by simp)
    simp only [A, Matrix.of_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [hθ1]
    · rw [if_neg (by rw [hj₀]; exact fun e => h (hi.trans e.symm)), if_neg h]
  let w : Rep m (Ol l) := fun g => if h : g ∈ Gal K then
    ⟨A g, A g⁻¹, by rw [← mul g h, mul_inv_cancel, one], by rw [← mul _ ((Gal K).inv_mem h), inv_mul_cancel, one]⟩
    else 1
  have wv : ∀ g ∈ Gal K, (w g).val = A g := fun g hg => by simp only [w, dif_pos hg]
  have gv : ∀ g ∈ Gal K, ∀ i j, (gen w g).val i j =
      if (σ i)⁻¹ * g * σ j ∈ Gal M then ((θ ((σ i)⁻¹ * g * σ j) : Ol l) : Ql l) else 0 := fun g hg i j => by
    show algebraMap (Ol l) (Ql l) ((w g).val i j) = _
    rw [wv g hg]; simp only [A, Matrix.of_apply]; split_ifs <;> simp
  refine ⟨w, fun g hg i j => by rw [wv g hg]; rfl, ⟨fun a ha b hb => Units.ext (by
    rw [Units.val_mul, wv _ ha, wv _ hb, wv _ ((Gal K).mul_mem ha hb), mul a ha]), ?_⟩⟩
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  refine ContinuousOn.congr (fun g₀ _ => ContinuousAt.continuousWithinAt ?_) fun g hg => gv g hg i j
  have cc : Continuous fun g : G => (σ i)⁻¹ * g * σ j := by fun_prop
  by_cases h : (σ i)⁻¹ * g₀ * σ j ∈ Gal M
  · have n := (isOpen_Gal M).mem_nhds h
    refine (ContinuousAt.comp (f := fun g : G => (σ i)⁻¹ * g * σ j) (cθ.continuousAt n)
      cc.continuousAt).congr ?_
    filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
    exact (if_pos hg).symm
  · have n := (isClosed_Gal M).isOpen_compl.mem_nhds h
    refine (continuousAt_const (y := (0 : Ql l))).congr ?_
    filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
    exact (if_neg hg).symm

end hi
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace hi
variable {l m : ℕ} [Fact l.Prime] {K M : Fld}

theorem hom_inv {H : Subgroup G} {θ : G → (Ol l)ˣ} (hθ : IsHom H θ) {k : G} (hk : k ∈ H) : θ k⁻¹ = (θ k)⁻¹ := by
  have h1 : θ 1 = 1 := by simpa using ke.hom_pow hθ (one_mem _) 0
  have := hθ k⁻¹ (H.inv_mem hk) k hk
  rw [inv_mul_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem ind_iso {σ σ' : Fin m → G} {θ : G → (Ol l)ˣ} {W W' : Rep m (Ol l)} (hθ : IsHom (Gal M) θ)
    (hW : TensorProductLifting.IsInd K M σ θ W) (hW' : TensorProductLifting.IsInd K M σ' θ W') (hk : ∀ j, (σ j)⁻¹ * σ' j ∈ Gal M)
    {H : Subgroup G} (hH : H ≤ Gal K) : Iso H (gen W) (gen W') := by
  let c : Fin m → Ql l := fun j => (((θ ((σ j)⁻¹ * σ' j)) : Ol l) : Ql l)
  let ci : Fin m → Ql l := fun j => ((((θ ((σ j)⁻¹ * σ' j))⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)
  have cc : ∀ j, ci j * c j = 1 := fun j => by
    simp only [ci, c]
    rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl
  have cc' : ∀ j, c j * ci j = 1 := fun j => by rw [mul_comm]; exact cc j
  let X : GL (Fin m) (Ql l) := ⟨Matrix.diagonal ci, Matrix.diagonal c,
    by rw [Matrix.diagonal_mul_diagonal]; simp [cc], by rw [Matrix.diagonal_mul_diagonal]; simp [cc']⟩
  refine ⟨X, fun h hh => Units.ext (Matrix.ext fun i j => ?_)⟩
  have hK := hH hh
  have g1 : ∀ R : Rep m (Ol l), (gen R h).val i j = algebraMap (Ol l) (Ql l) ((R h).val i j) := fun R => rfl
  have xv : (X * gen W h * X⁻¹).val i j = ci i * (gen W h).val i j * c j := by
    simp [X, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [xv, g1, g1, hW' h hK i j, hW h hK i j]
  have e : (σ' i)⁻¹ * h * σ' j = ((σ i)⁻¹ * σ' i)⁻¹ * ((σ i)⁻¹ * h * σ j) * ((σ j)⁻¹ * σ' j) := by group
  by_cases hm : (σ i)⁻¹ * h * σ j ∈ Gal M
  · have hm' : (σ' i)⁻¹ * h * σ' j ∈ Gal M := by
      rw [e]; exact (Gal M).mul_mem ((Gal M).mul_mem ((Gal M).inv_mem (hk i)) hm) (hk j)
    rw [if_pos hm', if_pos hm, e, hθ _ ((Gal M).mul_mem ((Gal M).inv_mem (hk i)) hm) _ (hk j),
      hθ _ ((Gal M).inv_mem (hk i)) _ hm, hom_inv hθ (hk i)]
    simp only [ci, c, Units.val_mul, map_mul]
    rfl
  · have hm' : (σ' i)⁻¹ * h * σ' j ∉ Gal M := fun h' => hm (by
      have := (Gal M).mul_mem ((Gal M).mul_mem (hk i) h') ((Gal M).inv_mem (hk j))
      rw [e] at this; simpa [mul_assoc] using this)
    rw [if_neg hm', if_neg hm]; simp

end hi
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1

lemma le_of_fieldTower₃ {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => obtain ⟨d, s⟩ := s; exact ih.trans s.2.2.2.1

lemma reps_of (hFl : K.Fl) {F : Fld} (fF : FiniteDimensional ℚ F) {S : Set (Ideal Zb)} {B : Finset ℕ}
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P) :
    ∃ T : Finset (Ideal Zb), GreenbergWilesCohomology.Reps F T ∧ (∀ P ∈ T, P ∈ S) ∧ ∀ P ∈ S, ¬ GreenbergWilesCohomology.Out F T P := by
  obtain ⟨T, -, a, b, c⟩ := hFl.2.2.1 S F B ∅ fF hS ⟨by simp, by simp⟩ (by simp)
  exact ⟨T, a, b, c⟩

lemma not_out {F : Fld} {T : Finset (Ideal Zb)} {P : Ideal Zb} (h : ¬ GreenbergWilesCohomology.Out F T P) :
    ∃ Q ∈ T, ∃ g ∈ Gal F, P = g • Q := by
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at h
  obtain ⟨Q, hQ, g, hg, e⟩ := h
  exact ⟨Q, hQ, g, hg, e⟩

lemma loc_smul {K : Fld} (hK : CM (kp K) K) {g x : G} {Q : Ideal Zb} (hg : g ∈ Gal (kp K)) :
    x ∈ loc K (g • Q) ↔ g⁻¹ * x * g ∈ loc K Q := by
  refine and_congr mem_Dec_smul ⟨fun h => ?_, fun h => ?_⟩
  · simpa using conj_mem_gal_of_cm_kp hK (inv_mem hg) h
  · simpa [mul_assoc] using conj_mem_gal_of_cm_kp hK hg h

theorem enlarge (hFl : K.Fl) {K X : Fld} (hK : Fd K) (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X)
    {S : Set (Ideal Zb)} {B : Finset ℕ} (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P)
    (inv : ∀ P ∈ S, ∀ g ∈ Gal (kp K), g • P ∈ S) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois (kp K) (kp K₁) X ∧ LinearlyDisjointFromGalois K K₁ X ∧
      ∀ P ∈ S, Spl K₁ P ∧ loc K₁ P = loc K P := by
  obtain ⟨T, r, t, c⟩ := reps_of hFl hK.1.tr.1 hS
  obtain ⟨K₁, h1, h2, h3, h4, h5⟩ := hFl.1 K X T (fun _ => ⊥) hK fX gX r
    (fun P _ => ⟨inferInstance, fun g _ h _ => Gal_bot _⟩)
  refine ⟨K₁, h1, h2, h3, h4, fun P hP => ?_⟩
  obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out (c P hP)
  obtain ⟨a, b⟩ := h5 Q hQ g hg
  refine ⟨a, Subgroup.ext fun x => ?_⟩
  rw [loc_smul hK.1 hg]
  have := b (g⁻¹ * x * g)
  simp only [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
  exact this.trans ⟨fun h => h.1, fun h => ⟨h, Gal_bot _⟩⟩

lemma rel_fin {A B : Type} (r : A → B → Prop) {n : ℕ} (f : Fin n → A) (Y : Multiset B)
    (h : Multiset.Rel r (Finset.univ.val.map f) Y) :
    ∃ f' : Fin n → B, Finset.univ.val.map f' = Y ∧ ∀ j, r (f j) (f' j) := by
  induction n generalizing Y with
  | zero => simp at h; subst h; exact ⟨Fin.elim0, by simp, fun j => j.elim0⟩
  | succ n ih =>
    rw [Fin.univ_succ] at h
    simp only [Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map] at h
    obtain ⟨b, Y', x, y, rfl⟩ := Multiset.rel_cons_left.1 h
    obtain ⟨f', a, c⟩ := ih _ _ y
    refine ⟨Fin.cons b f', ?_, Fin.cases x c⟩
    rw [Fin.univ_succ]
    simp [a.symm]

lemma fin_map {A : Type} (N : ℕ) (f : ℕ → A) :
    (Finset.univ.val.map fun i : Fin N => f i) = (Multiset.range N).map f := by
  have : (Finset.univ.val.map fun i : Fin N => (i : ℕ)) = Multiset.range N := by
    simp [Fin.univ_val_map, List.ofFn_eq_map, Multiset.range, List.map_coe_finRange_eq_range]
  rw [← this, Multiset.map_map]
  rfl

lemma range_perm {n k : ℕ} (h : k.Coprime n) (n0 : 0 < n) :
    (Multiset.range n).map (fun j => k * j % n) = Multiset.range n := by
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset ?_).2 fun x hx => ?_) (by simp)
  · refine (Multiset.nodup_map_iff_inj_on (Multiset.nodup_range n)).2 fun x hx y hy e => ?_
    have := Nat.ModEq.cancel_left_of_coprime (m := n) (c := k) h.symm e
    have hx' := Multiset.mem_range.1 hx
    have hy' := Multiset.mem_range.1 hy
    exact Nat.ModEq.eq_of_lt_of_lt this hx' hy'
  · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hx
    exact Multiset.mem_range.2 (Nat.mod_lt _ n0)

lemma orbitChars_rel_pow_of_coprime {H : Subgroup G} {ϑ : G → ℂˣ} {n e q k : ℕ} (he : ∀ g ∈ H, ϑ g ^ e = 1)
    (ho : orderOf (q : ZMod e) = n) (hk : k.Coprime n) (n0 : 0 < n) :
    Multiset.Rel (fun a b : G → ℂ => ∀ g ∈ H, a g = b g) (charPowerOrbit n q ϑ) (charPowerOrbit n (q ^ k) ϑ) := by
  rw [charPowerOrbit, ← range_perm hk n0, Multiset.map_map, charPowerOrbit, Multiset.rel_map]
  refine Multiset.rel_refl_of_refl_on fun j _ g hg => ?_
  simp only [Function.comp]
  congr 1
  rw [pow_eq_pow_iff_modEq]
  refine Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one (he g hg)) ?_
  rw [← ZMod.natCast_eq_natCast_iff, ← pow_mul]
  have : (q : ZMod e) ^ n = 1 := ho ▸ pow_orderOf_eq_one _
  push_cast
  conv_rhs => rw [← Nat.mod_add_div (k * j) n, pow_add, pow_mul, this, one_pow, mul_one]

lemma int_pow {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {K K' : Fld} {P : Ideal Zb} {n e q k : ℕ}
    {R : Rep n (Ol l)} {ϑ : G → ℂˣ} (h : InT ι K P R (charPowerOrbit n q ϑ)) (le : Ine P ⊓ Gal K' ≤ Ine P ⊓ Gal K)
    (he : ∀ g ∈ Ine P ⊓ Gal K', ϑ g ^ e = 1) (ho : orderOf (q : ZMod e) = n) (hk : k.Coprime n)
    (n0 : 0 < n) : InT ι K' P R (charPowerOrbit n (q ^ k) ϑ) := by
  obtain ⟨x, Y, e1, e2⟩ := h
  obtain ⟨x', a, b⟩ := rel_fin _ x _ (e1 ▸ orbitChars_rel_pow_of_coprime he ho hk n0)
  refine ⟨x', Y, a, fun g hg => ?_⟩
  rw [e2 g (le hg)]
  congr 1
  exact funext fun j => b j g hg

variable {l : ℕ} [Fact l.Prime]
lemma exists_eps (a : ℤ) : ∃ θ : G → (Ol l)ˣ, ∀ g, eps l g ^ a * ((θ g : Ol l) : Ql l) = 1 := by
  obtain ⟨c, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · obtain ⟨θ, h, -⟩ := exists_theta (l := l) c
    exact ⟨θ, fun g => by simpa using h g⟩
  · obtain ⟨θ, h, -⟩ := exists_theta (l := l) c
    refine ⟨fun g => (θ g)⁻¹, fun g => ?_⟩
    have u : (((θ g)⁻¹ : (Ol l)ˣ) : Ol l).1 * (θ g : Ol l).1 = 1 :=
      congrArg Subtype.val (θ g).inv_mul
    have e0 : eps l g ^ c ≠ 0 := left_ne_zero_of_mul_eq_one (h g)
    have x : (((θ g)⁻¹ : (Ol l)ˣ) : Ol l).1 = eps l g ^ c := by
      calc _ = (((θ g)⁻¹ : (Ol l)ˣ) : Ol l).1 * (eps l g ^ c * (θ g : Ol l).1) := by rw [h g, mul_one]
        _ = eps l g ^ c * ((((θ g)⁻¹ : (Ol l)ˣ) : Ol l).1 * (θ g : Ol l).1) := by ring
        _ = _ := by rw [u, mul_one]
    show _ * (((θ g)⁻¹ : (Ol l)ˣ) : Ol l).1 = 1
    rw [x, zpow_neg, zpow_natCast]
    exact inv_mul_cancel₀ e0

lemma hf2 {c : ℕ} (oc : Odd c) : 2 * hf c = (c : ℤ) - 1 := by
  obtain ⟨t, rfl⟩ := oc
  simp only [hf]
  omega

lemma w_sym {c e' : ℕ} (oc : Odd c) {w : Fin c → ℤ} (hw : ∀ j, w j = e' + j - hf c) :
    (Finset.univ.val.map fun j => 2 * (e' : ℤ) - w j) = Finset.univ.val.map w := by
  conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have h2 := hf2 oc
  have := j.2
  simp only [Function.comp, Fin.revPerm_apply, hw, Fin.val_rev]
  generalize hf c = h at *
  push_cast [Nat.cast_sub (show j.val + 1 ≤ c by omega)]
  linarith

lemma tile_ap {n c e' : ℕ} (oc : Odd c) {w : Fin c → ℤ} (hw : ∀ j, w j = e' + j - hf c) :
    multisetSumset (apM n c) (Finset.univ.val.map fun j => (((e' : ℤ) - w j : ℤ) : ℂ)) = apM (n * c) 1 := by
  have : (Finset.univ.val.map fun j => (((e' : ℤ) - w j : ℤ) : ℂ)) = apM c 1 := by
    rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map, apM, ← fin_map]
    refine Multiset.map_congr rfl fun j _ => ?_
    have h2 := hf2 oc
    have := j.2
    simp only [Function.comp, Fin.revPerm_apply, hw, Fin.val_rev]
    generalize hf c = h at *
    have h3 : (2 : ℂ) * h = (c : ℂ) - 1 := by exact_mod_cast h2
    push_cast [Nat.cast_sub (show j.val + 1 ≤ c by omega)]
    linear_combination (1 / 2 : ℂ) * h3
  rw [this, ke.multisetSumset_comm₃, mul_comm n c]
  have := ke.sumset_arithProgression_mul c n 1
  rwa [one_mul] at this

lemma ht_tile {n c e' : ℕ} (on : Odd n) (oc : Odd c) {w : Fin c → ℤ} (hw : ∀ j, w j = e' + j - hf c)
    (hE : hf n + e' = hf (n * c)) (τ : Qb →+* Ql l) :
    multisetSumset (hodgeTateArithProgression l n c τ) (Finset.univ.val.map w) = eta l (n * c) τ := by
  have e1 : Finset.univ.val.map w = (Multiset.range c).map fun i : ℕ => (e' : ℤ) + i - hf c := by
    rw [← fin_map]; exact Multiset.map_congr rfl fun j _ => hw j
  rw [ke.multisetSumset_comm₃, e1, eta, fin_map (n * c) (fun i : ℕ => (i : ℤ)), mul_comm n c,
    ← ke.range_grid c n, Multiset.map_bind]
  simp only [hodgeTateArithProgression, multisetSumset, Multiset.bind_map, Multiset.map_map]
  refine Multiset.bind_congr fun i _ => Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp]
  have a := hf2 on
  have b := hf2 oc
  have d := hf2 (on.mul oc)
  generalize hf c = h₁ at *
  generalize hf n = h₂ at *
  generalize hf (n * c) = h₃ at *
  subst hE
  push_cast at d ⊢
  nlinarith

end mh1
end PolarisedDeformation
end
end
