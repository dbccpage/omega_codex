import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.SpecializationPlacesBelow
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RingRelations
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RingCopies
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.Degree
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B MvPolynomial

variable {k F K₁ : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]
  [Algebra F K₁] [IsScalarTower k F K₁] {q N m n : ℕ} {b : Fin q → F}

theorem generic_specialization_at_place (hF : IsFunField k F) (hK : IsFunField k K₁)
    (PrescribedPlaces : Finset (HPlace k F)) (hpole : ∀ Q ∈ PrescribedPlaces, ∃ a ∈ GeneratedSubalgebra k b, a ∉ Q.1)
    (t : F) (hunifP : ∀ Q : HPlace k F, Q ∉ PrescribedPlaces → ∃ c : k, IsUnif Q (t - algebraMap k F c))
    (J : Fin n → (F →ₗ[k] F))
    (hJ : ∀ (Q : HPlace k F) (c : k), IsUnif Q (t - algebraMap k F c) → ∀ g : F, g ∈ Q.1 →
      (∀ i, J i g ∈ Q.1) ∧ ∃ a : Fin n → k,
        (∀ i, Q.1.valuation (J i g - algebraMap k F (a i)) < 1) ∧
        Q.1.valuation (g - ∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ)) ≤
          Q.1.valuation (t - algebraMap k F c) ^ n)
    (ph : Fin m → GeneratedSubalgebra k b) (jp : Fin n → Fin m → GeneratedSubalgebra k b) (hjp : ∀ i r, (jp i r : F) = J i (ph r))
    (y₀ : HPlace k F) (W₁ : HDiv k F) (hW : W₁.deg = N)
    (hli : LinearIndependent k (fun r => (ph r : F)))
    (hL : ∀ r, (ph r : F) ∈ LSp ((n : ℤ) • W₁ + Finsupp.single y₀ 1))
    (hG₀ : ∀ Q : HPlace k F, Q ∉ PrescribedPlaces → (((n : ℤ) • W₁ + Finsupp.single y₀ 1 : HDiv k F)) Q = 0)
    (r0 : Fin m) (σw : Fin N → Fin q) (σp : Fin N → Fin N → Fin q)
    (G : JetRelationRing k b ph jp r0 σw σp →+* K₁)
    (hG : ∀ a : GeneratedSubalgebra k b, G (algebraMap (GeneratedSubalgebra k b) _ a) = IsScalarTower.toAlgHom k F K₁ a)
    (zz : Fin N → (F →ₐ[k] K₁) ⊕ HPlace k F) (Qf : Fin N → HPlace k K₁ → HPlace k F)
    (hQf : ∀ j P, GeneralizedPointSubring (zz j) P = (Qf j P).1 ∧ GeneralizedPointDivisor (zz j) P = Finsupp.single (Qf j P) 1 ∧
      ((∀ a : GeneratedSubalgebra k b, CopyAlgHom G _ hG j a ∈ P.1) → ∀ a : GeneratedSubalgebra k b,
        (a : F) ∈ (Qf j P).1 ∧ ValueAtPlace₂ hF (Qf j P) a = ValueAtPlace₂ hK P (CopyAlgHom G _ hG j a)))
    (P : HPlace k K₁)
    (hX : ∀ v, G (Ideal.Quotient.mk _ (X v)) ∈ P.1)
    (hyb : ∀ s, IsScalarTower.toAlgHom k F K₁ (b s) ∈ P.1) :
    let y := IsScalarTower.toAlgHom k F K₁
    (∀ j, GeneralizedPointSubring (zz j) P ≠ VBs y P) ∧ (∀ i j, i ≠ j → GeneralizedPointSubring (zz i) P ≠ GeneralizedPointSubring (zz j) P) ∧
    (∀ j, GeneralizedPointSubring (zz j) P ≠ ⊤) ∧ VBs y P ≠ ⊤ ∧
    ∃ a : Fin m → k, (∀ r, VValAt P (G (Ideal.Quotient.mk _ (CoefficientVariable k b r))) (a r)) ∧
      IsDivOf k F (∑ r, a r • (ph r : F))
        ((n : ℤ) • ∑ j, GeneralizedPointDivisor (zz j) P + VPt y P - (n : ℤ) • W₁ - Finsupp.single y₀ 1) := by
  classical
  intro y
  set I := Ideal.span (JetRelationSet k b ph jp r0 σw σp)
  have hyA : ∀ a : GeneratedSubalgebra k b, y a ∈ P.1 :=
    map_mem_place_of_generators_mem P (y.comp (GeneratedSubalgebra k b).val) (fun s => hyb s)
  have hGC : ∀ a : GeneratedSubalgebra k b, G (Ideal.Quotient.mk I (C a)) = y a := fun a => hG a
  have hCr : ∀ a : GeneratedSubalgebra k b, G (Ideal.Quotient.mk I (C a)) ∈ P.1 := fun a => by
    rw [hGC]; exact hyA a
  have hψX : ∀ j s, CopyAlgHom G _ hG j ⟨b s, Algebra.subset_adjoin ⟨s, rfl⟩⟩ =
      G (Ideal.Quotient.mk I (X (Sum.inl (j, s)))) := by
    intro j s
    have e : (⟨b s, Algebra.subset_adjoin ⟨s, rfl⟩⟩ : GeneratedSubalgebra k b) = GeneratedSubalgebraPresentation k b (X s) := by simp [GeneratedSubalgebraPresentation]
    rw [e, copyAlgHom_pi]
    have : CopyEmbedding k b j (X s) = (X (Sum.inl (j, s)) : CopiesPolynomialRing k b N m) := by simp [CopyEmbedding]
    rw [this]
  have hψr : ∀ j (a : GeneratedSubalgebra k b), CopyAlgHom G _ hG j a ∈ P.1 := fun j =>
    map_mem_place_of_generators_mem P (CopyAlgHom G _ hG j) (fun s => by rw [hψX]; exact hX _)
  have hQ := fun j => (hQf j P).2.2 (hψr j)
  set w := VBelowMap.placeBelowAlongEmbedding hF hK y P with hwdef
  have hw := mem_placeBelow_and_valueAtPlace_eq hF hK y P hyA
  let ε : GeneratedSubalgebra k b →ₐ[k] k := ValueAtPlaceAlgHom hF w (GeneratedSubalgebra k b) (fun a ha => (hw ⟨a, ha⟩).1)
  let εj : Fin N → (GeneratedSubalgebra k b →ₐ[k] k) := fun j =>
    ValueAtPlaceAlgHom hF (Qf j P) (GeneratedSubalgebra k b) (fun a ha => (hQ j ⟨a, ha⟩).1)
  let α : Fin m → k := fun r => ValueAtPlace₂ hK P (G (Ideal.Quotient.mk I (CoefficientVariable k b r)))
  let β : k := ValueAtPlace₂ hK P (G (Ideal.Quotient.mk I (InverseVariable k b)))
  have hC : ∀ a, ValueAtPlace₂ hK P (G (Ideal.Quotient.mk I (C a))) = ε a := fun a => by
    change _ = ValueAtPlace₂ hF w a
    rw [(hw a).2, hGC]
  have hXv : ∀ v, ValueAtPlace₂ hK P (G (Ideal.Quotient.mk I (X v))) =
      Sum.elim (fun js => εj js.1 ⟨b js.2, Algebra.subset_adjoin ⟨js.2, rfl⟩⟩)
        (Sum.elim α fun _ => β) v := by
    rintro (⟨j, s⟩ | r | u)
    · change _ = ValueAtPlace₂ hF (Qf j P) (b s)
      rw [← hψX, (hQ j ⟨b s, Algebra.subset_adjoin ⟨s, rfl⟩⟩).2]
    · rfl
    · rfl
  have hchi := valueAtPlace_jetRelation_quotient_map hK P G hX hCr ε εj α β hC hXv
  have hk : ∀ x ∈ JetRelationSet k b ph jp r0 σw σp, CopiesEvaluationHom k b ε εj α β x = 0 := by
    intro x hx
    rw [← hchi x, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hx), map_zero]
    exact valueAtPlace₂_eq hK P (by simp)
  obtain ⟨R1, R2, R3, R4, R5⟩ := jet_relations_of_point ε εj α β ph jp r0 σw σp hk
  have hQw : ∀ j, Qf j P ≠ w := fun j h => R4 j (by
    change ValueAtPlace₂ hF (Qf j P) (b (σw j)) = ValueAtPlace₂ hF w (b (σw j)); rw [h])
  have hQQ : ∀ i j, i ≠ j → Qf i P ≠ Qf j P := by
    intro i j hij h
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact R5 i j hl (by change ValueAtPlace₂ hF (Qf i P) _ = ValueAtPlace₂ hF (Qf j P) _; rw [h])
    · exact R5 j i hl (by change ValueAtPlace₂ hF (Qf j P) _ = ValueAtPlace₂ hF (Qf i P) _; rw [h])
  have hQ0 : ∀ j, Qf j P ∉ PrescribedPlaces := fun j hin => by
    obtain ⟨a, ha, hna⟩ := hpole _ hin
    exact hna (hQ j ⟨a, ha⟩).1
  have hw0 : w ∉ PrescribedPlaces := fun hin => by
    obtain ⟨a, ha, hna⟩ := hpole _ hin
    exact hna (hw ⟨a, ha⟩).1
  set g : F := ∑ r, α r • (ph r : F) with hgdef
  have hJv : ∀ j i, ValueAtPlace₂ hF (Qf j P) (J i g) = 0 := by
    intro j i
    have e1 : ∑ r, α r * εj j (jp i r) = εj j (∑ r, α r • jp i r) := by
      rw [map_sum]; simp [map_smul]
    have e2 : ((∑ r, α r • jp i r : GeneratedSubalgebra k b) : F) = J i g := by
      simp only [g, map_sum, map_smul, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, hjp]
    have := R2 j i
    rw [e1] at this
    change ValueAtPlace₂ hF (Qf j P) ((∑ r, α r • jp i r : GeneratedSubalgebra k b) : F) = 0 at this
    rwa [e2] at this
  have hgm : ∀ Q : HPlace k F, (∀ r, (ph r : F) ∈ Q.1) → g ∈ Q.1 := fun Q h =>
    sum_mem fun r _ => by
      rw [Algebra.smul_def]; exact Q.1.mul_mem _ _ (Q.2.1 _) (h r)
  have hQv : ∀ j (u : F), IsUnif (Qf j P) u →
      (Qf j P).1.valuation g ≤ (Qf j P).1.valuation u ^ n := by
    intro j u hu
    obtain ⟨c, hc⟩ := hunifP _ (hQ0 j)
    obtain ⟨-, a', ha', hle⟩ := hJ _ c hc g (hgm _ fun r => (hQ j (ph r)).1)
    have ha0 : ∀ i, a' i = 0 := fun i => by rw [← valueAtPlace₂_eq hF _ (ha' i), hJv j i]
    simp only [ha0, map_zero, zero_mul, Finset.sum_const_zero, sub_zero] at hle
    have : (Qf j P).1.valuation u = (Qf j P).1.valuation (t - algebraMap k F c) :=
      le_antisymm (hc.2 u hu.1) (hu.2 _ hc.1)
    rw [this]; exact hle
  have hwv : w.1.valuation g < 1 := by
    have e1 : ∑ r, α r * ε (ph r) = ε (∑ r, α r • ph r) := by
      rw [map_sum]; simp [map_smul]
    have e2 : ((∑ r, α r • ph r : GeneratedSubalgebra k b) : F) = g := by
      simp only [g, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul]
    have h3 := R3
    rw [e1] at h3
    change ValueAtPlace₂ hF w ((∑ r, α r • ph r : GeneratedSubalgebra k b) : F) = 0 at h3
    rw [e2] at h3
    have := valueAtPlace₂_spec hF w (hgm w fun r => (hw (ph r)).1)
    rwa [h3, map_zero, sub_zero] at this
  have hg0 : g ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.1 hli α h0 r0
    rw [R1] at this
    exact one_ne_zero this
  have hgL : g ∈ LSp ((n : ℤ) • W₁ + Finsupp.single y₀ 1) :=
    Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hL r)
  have hdeg : HDiv.deg ((n : ℤ) • W₁ + Finsupp.single y₀ 1) = (n : ℤ) * N + 1 := by
    have h1 := (degHom k F).map_add ((n : ℤ) • W₁) (Finsupp.single y₀ 1)
    have h2 := (degHom k F).map_zsmul (n : ℤ) W₁
    change HDiv.deg _ = HDiv.deg _ + HDiv.deg _ at h1
    change HDiv.deg _ = (n : ℤ) • HDiv.deg _ at h2
    rw [h1, h2, deg_single_one_eq_one₂ hF, hW, smul_eq_mul]
  have hdiv := vanishingDegreeCount_holds k F hF N n _ (fun j => Qf j P) w g hg0 hgL hdeg
    (fun j => hG₀ _ (hQ0 j)) (hG₀ _ hw0) hQQ hQw hQv hwv
  refine ⟨fun j h => hQw j (Subtype.ext (by rw [← (hQf j P).1]; exact h)),
    fun i j hij h => hQQ i j hij (Subtype.ext (by rw [← (hQf i P).1, ← (hQf j P).1]; exact h)),
    fun j => by rw [(hQf j P).1]; exact (Qf j P).2.2, VBelowMap.ne_top hF hK y P, α,
    fun r => valueAtPlace₂_spec hK P (hX (Sum.inr (Sum.inl r))), ?_⟩
  have e : (n : ℤ) • ∑ j, GeneralizedPointDivisor (zz j) P + VPt y P - (n : ℤ) • W₁ - Finsupp.single y₀ 1 =
      (n : ℤ) • ∑ j, Finsupp.single (Qf j P) (1 : ℤ) + Finsupp.single w 1 -
        ((n : ℤ) • W₁ + Finsupp.single y₀ 1) := by
    rw [Finset.sum_congr rfl (fun j _ => (hQf j P).2.1), VBelowMap.VPt_eq_single_zP hF hK y P, sub_sub]
  rw [e]
  exact hdiv

end G
end PadicSections

end
