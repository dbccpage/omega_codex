import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.FreeGroupOverImage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements

namespace AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {B B1 : BaseAtEveryPrime p} {c : CapAtEveryPrime p B} {c1 : CapAtEveryPrime p B1} {V : Subgroup c.F} {q : c1.F →* B.F}

structure freeGroupOverImageDataAtEveryPrime (c : CapAtEveryPrime p B) (c1 : CapAtEveryPrime p B1) (V : Subgroup c.F) (q : c1.F →* B.F) : Prop where
  opn : IsOpenNormalOverCuspsAtEveryPrime c V
  cont : Continuous q
  ker : ∀ y : c1.F, q y = 1 ↔ y ∈ (ClosedNormalSubgroupData.N : Subgroup c1.F)
  lft : ∀ v : V, ∃ y : c1.F, q y = c.pr v
  rgt : ∀ y : c1.F, ∃ v : V, c.pr v = q y
  le : B1.H0 ≤ B.H0
  eq : ∀ (τ : B1.H0) (y : c1.F), q (c1.ρ τ y) = B.ρ ⟨τ, le τ.2⟩ (q y)

theorem mv_hom_atEveryPrime (d : freeGroupOverImageDataAtEveryPrime c c1 V q) : ∀ φ ∈ HomsKillingCusps p V, ∃ φ1 ∈ HomsKillingCusps p (⊤ : Subgroup c1.F),
    ∀ (v : V) (y : (⊤ : Subgroup c1.F)), c.pr v = q y → φ v = φ1 y := by
  intro φ hφ
  have := compactSpace_of_isOpen_subgroup d.opn.2.1
  obtain ⟨φ1, h1, h2, h3, h4⟩ := exists_additive_transport_of_same_image (c.pr.comp V.subtype) (q.comp (⊤ : Subgroup c1.F).subtype)
    (c.pr_cont.comp continuous_subtype_val) (d.cont.comp continuous_subtype_val) (fun y => d.rgt y) φ hφ.1.1 hφ.1.2
    fun u hu => hφ.2 u ((c.pr_ker u).1 hu)
  exact ⟨φ1, ⟨⟨h1, h2⟩, fun u hu => h3 u ((d.ker u).2 hu)⟩, h4⟩

theorem mv_hom2_atEveryPrime (d : freeGroupOverImageDataAtEveryPrime c c1 V q) : ∀ φ1 ∈ HomsKillingCusps p (⊤ : Subgroup c1.F), ∃ φ ∈ HomsKillingCusps p V,
    ∀ (v : V) (y : (⊤ : Subgroup c1.F)), c.pr v = q y → φ v = φ1 y := by
  intro φ hφ
  have : CompactSpace (⊤ : Subgroup c1.F) := compactSpace_of_isOpen_subgroup (by simp)
  obtain ⟨φ1, h1, h2, h3, h4⟩ := exists_additive_transport_of_same_image (q.comp (⊤ : Subgroup c1.F).subtype) (c.pr.comp V.subtype)
    (d.cont.comp continuous_subtype_val) (c.pr_cont.comp continuous_subtype_val)
    (fun v => by obtain ⟨y, h⟩ := d.lft v; exact ⟨⟨y, trivial⟩, h⟩) φ hφ.1.1 hφ.1.2
    fun u hu => hφ.2 u ((d.ker u).1 hu)
  exact ⟨φ1, ⟨⟨h1, h2⟩, fun u hu => h3 u ((c.pr_ker u).2 hu)⟩, fun v y e => (h4 y v e.symm).symm⟩

theorem mv_wt_atEveryPrime (d : freeGroupOverImageDataAtEveryPrime c c1 V q) (k : ℤ) (φ : V → ℂ_[p]) (φ1 : (⊤ : Subgroup c1.F) → ℂ_[p])
    (h : ∀ (v : V) (y : (⊤ : Subgroup c1.F)), c.pr v = q y → φ v = φ1 y) :
    φ ∈ WeightHomSpan p c.ρ V k ↔ φ1 ∈ WeightHomSpan p c1.ρ ⊤ k := by
  constructor
  · intro hφ
    obtain ⟨ψ, h1, h2⟩ := exists_mem_span_rel_of_mem_span (fun (v : V) (y : (⊤ : Subgroup c1.F)) => c.pr v = q y) _ (FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p c1.ρ ⊤ k)
      (by
        rintro φ ⟨⟨H, hH, -, hE⟩, hK⟩
        obtain ⟨φ1, e1, e2⟩ := mv_hom_atEveryPrime d φ ⟨hE.1, hK⟩
        obtain ⟨K, hKo, -, hKK⟩ := DepthThreeHypothesesOverSubgroupAtEveryPrime.exists_open_inertia_subgroup_preserving c d.opn.2.1
        refine ⟨φ1, ⟨⟨(H ⊓ K) ⊓ B1.H0, FiniteFunctionAlgebra.alg_open_inf p (FiniteFunctionAlgebra.alg_open_inf p hH hKo) B1.hyp.1.2.1, inf_le_right,
          e1.1, fun σ hσ y hy => ?_⟩, e1.2⟩, e2⟩
        obtain ⟨v, hv⟩ := d.rgt y
        have hm := (hKK ⟨σ, d.le σ.2⟩ hσ.1.2 v).2 v.2
        rw [← e2 v y hv, ← e2 ⟨_, hm⟩ ⟨_, hy⟩ (by rw [c.pr_eq, d.eq, hv])]
        exact hE.2 ⟨σ, d.le σ.2⟩ hσ.1.1 v hm) φ hφ
    have : φ1 = ψ := funext fun y => by
      obtain ⟨v, hv⟩ := d.rgt y
      rw [← h v y hv, h2 v y hv]
    rw [this]; exact h1
  · intro hφ
    obtain ⟨ψ, h1, h2⟩ := exists_mem_span_rel_of_mem_span (fun (y : (⊤ : Subgroup c1.F)) (v : V) => c.pr v = q y) _ (FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p c.ρ V k)
      (by
        rintro φ1 ⟨⟨H, hH, hH0, hE⟩, hK⟩
        obtain ⟨φ, e1, e2⟩ := mv_hom2_atEveryPrime d φ1 ⟨hE.1, hK⟩
        refine ⟨φ, ⟨⟨H, hH, hH0.trans d.le, e1.1, fun σ hσ v hv => ?_⟩, e1.2⟩, fun y v e => (e2 v y e).symm⟩
        obtain ⟨y, hy⟩ := d.lft v
        rw [e2 v ⟨y, trivial⟩ hy.symm, e2 ⟨_, hv⟩ ⟨c1.ρ ⟨σ, hH0 hσ⟩ y, trivial⟩ (by rw [c.pr_eq, d.eq, hy])]
        exact hE.2 ⟨σ, hH0 hσ⟩ hσ ⟨y, trivial⟩ trivial) φ1 hφ
    have : φ = ψ := funext fun v => by
      obtain ⟨y, hy⟩ := d.lft v
      rw [h v ⟨y, trivial⟩ hy.symm, h2 ⟨y, trivial⟩ v hy.symm]
    rw [this]; exact h1

end

end AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
