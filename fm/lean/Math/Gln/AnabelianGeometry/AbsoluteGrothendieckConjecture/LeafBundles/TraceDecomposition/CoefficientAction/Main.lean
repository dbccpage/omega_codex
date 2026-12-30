import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.CoefficientAction.CoefficientMap

namespace AbsoluteGrothendieck.LeafBundles.TraceDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
  MvPowerSeries Finset

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) {F0 F : Subfield Cp} {σ : Cp → Cp}

theorem OP_le_OP_of_le₂ (hF : F0 ≤ F) : S.PolydiscTateAlgebra F0 ≤ S.PolydiscTateAlgebra F := fun _ hg =>
  Subring.mem_inf.2 ⟨(Subring.mem_inf.1 hg).1, fun I => hF ((Subring.mem_inf.1 hg).2 I)⟩

theorem OP_le_OP_top₂ : S.PolydiscTateAlgebra F ≤ S.PolydiscTateAlgebra ⊤ := fun _ hg =>
  Subring.mem_inf.2 ⟨(Subring.mem_inf.1 hg).1, fun _ => Subfield.mem_top _⟩

theorem coeffwiseEmbeddingHom_sum_mul (hσ : isIsometricEmbeddingOver F0 F σ) (hF : F0 ≤ F) (g : padicRationalSpace p S.h → S.PolydiscTateAlgebra F)
    (E : padicRationalSpace p S.h → S.PS) (u : Finset (padicRationalSpace p S.h)) (hE : ∀ b ∈ u, E b ∈ S.PolydiscTateAlgebra F0)
    (x : S.PolydiscTateAlgebra F) (hx : (x : S.PS) = ∑ b ∈ u, (g b : S.PS) * E b) :
    coeffwiseEmbeddingHom S hσ x = ∑ b ∈ u, coeffwiseEmbeddingHom S hσ (g b) * E b := by
  classical
  induction u using Finset.induction_on generalizing x with
  | empty =>
    have : x = 0 := Subtype.ext (by rw [hx, sum_empty]; rfl)
    rw [this, map_zero, sum_empty]
  | insert j u hj ih =>
    have hEj : E j ∈ S.PolydiscTateAlgebra F := OP_le_OP_of_le₂ S hF (hE j (mem_insert_self j u))
    have hrest : ∑ b ∈ u, (g b : S.PS) * E b ∈ S.PolydiscTateAlgebra F :=
      sum_mem fun b hb => mul_mem (g b).2 (OP_le_OP_of_le₂ S hF (hE b (mem_insert_of_mem hb)))
    have hsplit : x = g j * ⟨E j, hEj⟩ + ⟨_, hrest⟩ :=
      Subtype.ext (by rw [hx, sum_insert hj]; rfl)
    rw [hsplit, map_add, map_mul, sum_insert hj,
      ih (fun b hb => hE b (mem_insert_of_mem hb)) ⟨_, hrest⟩ rfl,
      coeffwiseEmbeddingHom_fix S hσ ⟨E j, hEj⟩ (fun I => (Subring.mem_inf.1 (hE j (mem_insert_self j u))).2 I)]

theorem mk_mapRingHom_eq_sum_mono (φ : S.PolydiscTateAlgebra F →+* S.PS) (z : AddMonoidAlgebra (S.PolydiscTateAlgebra F) (padicRationalSpace p S.h)) :
    Ideal.Quotient.mk (Ideal.span S.rel) (AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) φ z) =
      ∑ v ∈ z.coeff.support, S.mono v (φ (z.coeff v)) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single z]
  rw [Finsupp.sum, map_sum, map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [AddMonoidAlgebra.mapRingHom_single]
  rfl

theorem qnorm_map_le (hσ : isIsometricEmbeddingOver F0 F σ) (hF : F0 ≤ F) (hC : S.C ≤ F0)
    (hta : ∀ j, S.ta j ∈ F0) (z : AddMonoidAlgebra (S.PolydiscTateAlgebra F) (padicRationalSpace p S.h)) :
    S.qnorm (Ideal.Quotient.mk (Ideal.span S.rel)
        (AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) (coeffwiseEmbeddingHom S hσ) z)) ≤
      S.qnorm (Ideal.Quotient.mk (Ideal.span S.rel)
        (AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) (S.PolydiscTateAlgebra F).subtype z)) := by
  rw [mk_mapRingHom_eq_sum_mono, mk_mapRingHom_eq_sum_mono]
  set U := z.coeff.support
  refine qnorm_sum_mono_le₂ S U (fun v => coeffwiseEmbeddingHom S hσ (z.coeff v))
    (fun v _ => coeffwiseEmbeddingHom_OP S hσ _) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.qnorm_nonneg S _) fun β hβ => ?_
  have hmem : finiteSumClassComponent S U (fun v => ((z.coeff v : S.PolydiscTateAlgebra F) : S.PS)) β ∈ S.PolydiscTateAlgebra F :=
    finiteSumClassComponent_mem S U _ (S.PolydiscTateAlgebra F) (fun v _ => (z.coeff v).2)
      (fun t ht => OP_le_OP_of_le₂ S hF (expLin_lin_mem_OP₂ S hC hta ht)) β
  have heq : finiteSumClassComponent S U (fun v => coeffwiseEmbeddingHom S hσ (z.coeff v)) β =
      coeffwiseEmbeddingHom S hσ ⟨_, hmem⟩ := by
    unfold finiteSumClassComponent
    refine (coeffwiseEmbeddingHom_sum_mul S hσ hF (fun v => z.coeff v) _ _ (fun b hb => ?_) ⟨_, hmem⟩ ?_).symm
    · have hb' := mem_filter.1 hb
      have hu := (classRepresentative_spec S hb'.1).2
      rw [hb'.2] at hu
      exact expLin_lin_mem_OP₂ S hC hta ((mem_smallExponents_iff S).2 hu)
    · rfl
  rw [heq, coeffwiseEmbeddingHom_gauss]
  exact finiteSumClassComponent_le S U (fun v => ((z.coeff v : S.PolydiscTateAlgebra F) : S.PS))
    (fun v _ => OP_le_OP_top₂ S (z.coeff v).2) hβ

theorem act_core (hC : S.C ≤ F0) (hta : ∀ j, S.ta j ∈ F0) (hF : F0 ≤ F) :
    embeddingActsOnSpectralNorm S F0 F := by
  classical
  intro σ hσ n _hT s f hf _hd
  set z : AddMonoidAlgebra (S.PolydiscTateAlgebra F) (padicRationalSpace p S.h) :=
    ∑ b ∈ s.attach, AddMonoidAlgebra.single (b : padicRationalSpace p S.h) ⟨f b, (hf b b.2).2⟩ with hz
  have hx : Ideal.Quotient.mk (Ideal.span S.rel)
      (AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) (S.PolydiscTateAlgebra F).subtype z) =
        ∑ b ∈ s, S.mono b (f b) := by
    rw [hz, map_sum, map_sum, ← sum_attach s (fun b => S.mono b (f b))]
    refine sum_congr rfl fun b _ => ?_
    rw [AddMonoidAlgebra.mapRingHom_single]
    rfl
  have hx' : Ideal.Quotient.mk (Ideal.span S.rel)
      (AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) (coeffwiseEmbeddingHom S hσ) z) =
        ∑ b ∈ s, S.mono b (seriesCoeffMap σ (f b)) := by
    rw [hz, map_sum, map_sum, ← sum_attach s (fun b => S.mono b (seriesCoeffMap σ (f b)))]
    refine sum_congr rfl fun b _ => ?_
    rw [AddMonoidAlgebra.mapRingHom_single]
    rfl
  have hk : ∀ k : ℕ, S.qnorm ((∑ b ∈ s, S.mono b (seriesCoeffMap σ (f b))) ^ (k + 1)) ≤
      S.qnorm ((∑ b ∈ s, S.mono b (f b)) ^ (k + 1)) := by
    intro k
    rw [← hx, ← hx', ← map_pow, ← map_pow, ← map_pow, ← map_pow]
    exact qnorm_map_le S hσ hF hC hta _
  unfold W4Base.snorm
  refine ciInf_mono ⟨0, ?_⟩ fun k => ?_
  · rintro _ ⟨k, rfl⟩
    exact Real.rpow_nonneg (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.qnorm_nonneg S _) _
  · exact Real.rpow_le_rpow (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.qnorm_nonneg S _) (hk k) (by positivity)

theorem embeddingActsOnSpectralNorm_of_le (F0 F : Subfield Cp) (_h1 : IsClosed (F0 : Set Cp)) (h2 : S.C ≤ F0)
    (h3 : ∀ j, S.ta j ∈ F0) (_h4 : IsClosed (F : Set Cp)) (_h5 : S.F' ≤ F) (h6 : F0 ≤ F) :
    embeddingActsOnSpectralNorm S F0 F :=
  act_core S h2 h3 h6

end

end AbsoluteGrothendieck.LeafBundles.TraceDecomposition
