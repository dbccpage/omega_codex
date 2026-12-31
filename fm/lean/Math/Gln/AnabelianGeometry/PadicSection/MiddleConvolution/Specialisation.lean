import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Gauss
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Diagonal
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Punctured
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.SpecialisationFields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

theorem exists_isUnr_singleton [CurveTheory] (k : Type) {F Ω : Type} [Field k] [CharZero k] [Field F]
    [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (W : IntermediateField F Ω) [Algebra k W]
    (x : ValuationSubring W) :
    ∃ (L : IntermediateField W Ω) (_ : Normal W L) (π : W.fixingSubgroup →* (L ≃ₐ[W] L)),
      IsUnr k W {x} L ∧ Function.Surjective π ∧
      (∀ σ, π σ = AlgEquiv.restrictNormalHom L (W.fixingSubgroupEquiv σ)) ∧
      (∀ σ, π σ = 1 ↔ σ.1 ∈ unramifiedKernel k W {x}) ∧
      ∀ τ, IsCuspidal x τ ↔ ∃ σ : W.fixingSubgroup,
        (∃ w : ValuationSubring Ω, w.comap (algebraMap W Ω) = x ∧ σ.1 • w = w) ∧ π σ = τ := by
  obtain ⟨L, π, hL, -, hs, hπ, hk⟩ := exists_isUnr k W {x}
  have := maximal_unramified_outside_properties.galois k W L _ hL
  have e (σ) : π σ = AlgEquiv.restrictNormalHom L (W.fixingSubgroupEquiv σ) :=
    AlgEquiv.ext fun y => Subtype.ext (by rw [hπ, AlgEquiv.restrictNormalHom_apply]; rfl)
  refine ⟨L, inferInstance, π, hL, hs, e, hk, fun τ => ?_⟩
  rw [isCuspidal_iff_exists, W.fixingSubgroupEquiv.surjective.exists]
  refine exists_congr fun σ => and_congr (exists_congr fun w => and_congr_right fun _ => ?_) (by rw [e])
  rw [eq_comm, ← inv_smul_eq_iff, SetLike.ext_iff]
  simp only [ValuationSubring.mem_inv_pointwise_smul_iff]
  rfl

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {η : ValuationSubring X.Ω}

theorem arch_of_isPlace (hη : IsPlace X.k η) : Arch η := by
  intro a ha b hb
  rcases eq_or_ne a 0 with rfl | ha0
  · exact ⟨1, by simp⟩
  obtain ⟨n, m, hn, hm⟩ := exists_hasOrder_pow hη ha0
  obtain ⟨n', m', hn', hm'⟩ := exists_hasOrder_pow hη hb
  have hpos : 0 < m := (hm.mem_nonunits_iff hη).1 <| by
    rw [ValuationSubring.mem_nonunits_iff] at ha ⊢
    simpa using pow_lt_one₀ zero_le ha hn
  refine ⟨n * m'.toNat, ?_⟩
  rw [← η.valuation_le_one_iff, ← pow_le_one_iff hn', ← map_pow, η.valuation_le_one_iff, div_pow, pow_mul,
    (((hm.pow _).pow n').div hm' hη).mem_iff hη, sub_nonneg]
  exact (Int.self_le_toNat m').trans ((le_mul_of_one_le_right (by positivity) hpos).trans
    (le_mul_of_one_le_left (by positivity) (by omega)))

namespace Square
variable (S : Square X)

def geometricToGenericFibre : X.geometric →+* S.genericFibre :=
  (S.right.comp (algebraMap X.geometric X.Ω)).codRestrict S.genericFibre fun a =>
    IntermediateField.adjoin_le_subfield X.F _ (K := S.genericFibre.toSubfield.comap S.right)
      (fun _ => S.right_mem_genericFibre)
      (fun a ha => (S.agree a ha ▸ S.left_mem_genericFibre a : S.right a ∈ S.genericFibre)) a.2

theorem isConstExt_geometricToGenericFibre :
    IsConstExt X.constants X.geometric X.Ω S.genericFibre S.geometricToGenericFibre where
  comm a := Subtype.ext (S.agree a (mem_algebraicClosure_iff.1 a.2)).symm
  free := S.isConstExt_genericFibre.free.elim fun t ht => ⟨algebraMap X.F _ t, ht⟩
  top := top_unique <| S.isConstExt_genericFibre.top.ge.trans <|
    IntermediateField.adjoin.mono _ _ _ (Set.range_subset_iff.2 fun t => ⟨algebraMap X.F _ t, rfl⟩)

variable {S}

theorem unramifiedKernel_genericFibre {ξ : ValuationSubring S.genericFibre}
    (h : ∀ w, S.IsDiagonal w ↔ w.comap (algebraMap S.genericFibre S.Ω) = ξ) :
    unramifiedKernel X.Ω S.genericFibre {ξ} = S.fibreKernel := by
  refine congrArg (fun s => (Subgroup.closure s).topologicalClosure) (Set.ext fun g => ?_)
  simp only [← isHorizontal_iff_isPlace, Set.mem_singleton_iff, ← h, mem_fixingSubgroup_genericFibre]
  exact and_iff_right_of_imp fun ⟨_, hw, _, hg⟩ => (hw.inertial_iff.1 hg).2

theorem IsDiagonal.eq_of_sub_mem {w : ValuationSubring S.Ω} (h : S.IsDiagonal w) {a b : X.Ω}
    (ha : a ∈ X.geometric) (hab : S.right a - S.left b ∈ w.nonunits) : a = b := by
  let φ := (IsLocalRing.residue w).comp (S.right.codRestrict w h.swap.left_mem)
  let ψ := (IsLocalRing.residue w).comp (S.left.codRestrict w h.left_mem)
  have key {a b : X.Ω} (hab : S.right a - S.left b ∈ w.nonunits) : φ a = ψ b :=
    Ideal.Quotient.eq.2 (ValuationSubring.coe_mem_nonunits_iff.1 hab)
  have : X.geometric.toSubfield ≤ φ.eqLocusField ψ :=
    IntermediateField.adjoin_le_subfield _ _ (fun a ha => key (h.sub_mem a ha))
      fun a ha => key (by rw [S.agree a ha, sub_self]; exact zero_mem _)
  exact ψ.injective ((this ha).symm.trans (key hab))

namespace IsGauss
variable {V : ValuationSubring S.Ω} {g d : S.Galois} (hV : S.IsGauss η V)
include hV

private theorem exists_reduction :
    ∃ R : Red S.Ω X.Ω, R.W = V ∧ ∀ y a, R.Sends y a ↔ y - S.right a ∈ V.nonunits :=
  letI : Algebra X.Ω S.Ω := S.right.toAlgebra
  MovingPointSpecialisation.ev ⟨V, fun h => hV.isPlace.ne (top_unique fun a _ => (hV.left_mem a).1 (h ▸ trivial)), hV.right_mem⟩
    fun _ => hV.exists_residue

variable [CurveTheory]

theorem exists_commonQuotient : ∃ (Γ : Type) (_ : Group Γ) (π : S.genericFibre.fixingSubgroup →* Γ)
    (π' : X.geometric.fixingSubgroup →* Γ), Function.Surjective π' ∧
    (∀ g, π g = 1 ↔ g.1 ∈ S.fibreKernel) ∧ (∀ γ, π' γ = 1 ↔ γ.1 ∈ puncturedKernel X η) ∧
    (∀ d γ, d.1 • V = V → S.snd d.1 = γ.1 → π d = π' γ) ∧
    ∀ τ, (∃ x, x.1 ∈ S.diagonalInertia ∧ π x = τ) ↔
      ∃ γ, (∃ w ∈ X.fibre X.geometric η, Inertial w γ.1) ∧ π' γ = τ := by
  have hη := (isPlace_comap_constants X.geometric).2 hV.isPlace
  obtain ⟨ξ, hξ⟩ := S.exists_isDiagonal_iff
  obtain ⟨R, hRV, hR⟩ := hV.exists_reduction
  obtain ⟨z, hzη, hz⟩ := MovingPointSpecialisation.ev (k := X.constants) ⟨η, (isPlace_comap_iff η).1 hη⟩ fun _ h =>
    (exists_value hV.isPlace h).elim fun a ha => ⟨⟨a, mem_algebraicClosure_iff.2 ha.1⟩, ha.2⟩
  obtain ⟨L, _, π, hL, -, hπ, hker, hcusp⟩ := exists_isUnr_singleton X.Ω S.genericFibre ξ.1
  obtain ⟨T, _, π', hT, hs, hπ', hker', hcusp'⟩ :=
    exists_isUnr_singleton X.constants X.geometric (η.comap (algebraMap _ _))
  obtain ⟨e, he, hact⟩ := exists_specialisation (card_le_continuum X) (isCurve_geometric X)
    S.isConstExt_geometricToGenericFibre z (hzη ▸ arch_of_isPlace hV.isPlace) (fun a => by simp [hz]) R
    (fun a b h => (hR (S.left a) b).2 <| by
      rw [← S.agree b (mem_algebraicClosure_iff.1 b.2), ← map_sub, ← MovingPointSpecialisation.nonunits_comap,
        show V.comap S.left = η from SetLike.ext hV.left_mem]
      exact (hz a b).1 h)
    (fun a => (hR (S.right a) a).2 (by simp))
    (fun σ h => by
      obtain ⟨h₁, h₂⟩ := (hV.inertial_iff (g := σ.restrictScalars S.F)).1 (hRV ▸ h)
      exact AlgEquiv.restrictScalars_injective S.F <| hV.eq_of_fst_snd (g' := 1) h₁ (one_smul _ _)
        (by rw [map_one, ← mem_fixingSubgroup_genericFibre]; exact σ.commutes) (by rw [h₂, map_one]))
    ξ ⟨_, hη⟩
    (fun a b b' h hb => by
      obtain ⟨w, hw⟩ := S.exists_isDiagonal
      rw [← (hξ w).1 hw, MovingPointSpecialisation.nonunits_comap] at h
      obtain rfl : a.1 = b := hw.eq_of_sub_mem a.2 h
      exact (MovingPointSpecialisation.nonunits_comap _ _ _).2 ((hz _ _).1 hb)) L T hL hT
  refine ⟨_, _, e.toMonoidHom.comp π, π', hs, fun g => ?_, fun γ => ?_, fun d γ hd hγ => ?_, fun τ => ?_⟩
  · exact e.map_eq_one_iff.trans (unramifiedKernel_genericFibre hξ ▸ hker g)
  · rw [hker', unramifiedKernel_geometric]
  · rw [MonoidHom.comp_apply, hπ, hπ']
    refine hact _ _ fun y a h => (hR (d.1 y) (γ.1 a)).2 ?_
    rw [← hγ, right_snd, ← map_sub, ValuationSubring.mem_nonunits_iff, valuation_apply hd]
    exact (hR y a).1 h
  · obtain ⟨τ, rfl⟩ := e.surjective τ
    refine Iff.trans ?_ (((hcusp τ).symm.trans (he τ).symm).trans ((hcusp' _).trans ?_))
    · refine exists_congr fun x => and_congr (exists_congr fun w => ?_) e.injective.eq_iff
      rw [← hξ]
      exact and_congr_right fun h => h.toIsHorizontal.inertial_iff.trans
        (and_iff_left (S.mem_fixingSubgroup_genericFibre.1 x.2))
    · refine exists_congr fun γ => and_congr_left fun _ => exists_congr fun w => ?_
      rw [← mem_fibre_iff_comap]
      exact and_congr_right fun h =>
        ((Curve.inertial_iff (isPlace_of_mem_fibre hV.isPlace h)).trans (and_iff_left γ.2)).symm

theorem exists_decomposition (hg : S.fst g = 1) :
    ∃ d : S.Galois, d • V = V ∧ S.fst d = 1 ∧ d⁻¹ * g ∈ S.fibreKernel := by
  obtain ⟨Γ, _, π, π', hs, hker, -, hπ, -⟩ := hV.exists_commonQuotient
  lift g to S.genericFibre.fixingSubgroup using S.mem_fixingSubgroup_genericFibre.2 hg
  obtain ⟨γ, hγ⟩ := hs (π g)
  obtain ⟨d, hd, h₁, h₂⟩ := hV.exists_lift (one_smul _ η) (mem_fixingSubgroup_geometric.1 γ.2)
  lift d to S.genericFibre.fixingSubgroup using S.mem_fixingSubgroup_genericFibre.2 h₁
  exact ⟨d, hd, h₁, (hker (d⁻¹ * g)).1 (by simp [hπ d γ hd h₂, hγ])⟩

theorem mem_fibreKernel_iff (hd : d • V = V) (h₁ : S.fst d = 1) :
    d ∈ S.fibreKernel ↔ S.snd d ∈ puncturedKernel X η := by
  obtain ⟨Γ, _, π, π', -, hker, hker', hπ, -⟩ := hV.exists_commonQuotient
  lift d to S.genericFibre.fixingSubgroup using S.mem_fixingSubgroup_genericFibre.2 h₁
  rw [← hker, hπ d ⟨_, S.snd_mem_geometric h₁⟩ hd rfl, hker']

theorem exists_diagonalInertia {w : ValuationSubring X.Ω} (hw : w ∈ X.fibre X.geometric η)
    (hd : d • V = V) (h₁ : S.fst d = 1) (h₂ : Inertial w (S.snd d)) :
    ∃ x ∈ S.diagonalInertia, d⁻¹ * x ∈ S.fibreKernel := by
  obtain ⟨Γ, _, π, π', -, hker, -, hπ, hcusp⟩ := hV.exists_commonQuotient
  lift d to S.genericFibre.fixingSubgroup using S.mem_fixingSubgroup_genericFibre.2 h₁
  obtain ⟨x, hx, e⟩ := (hcusp (π d)).2 ⟨⟨_, S.snd_mem_geometric h₁⟩, ⟨w, hw, h₂⟩, (hπ _ _ hd rfl).symm⟩
  exact ⟨x, hx, (hker (d⁻¹ * x)).1 (by simp [e])⟩

theorem exists_inertial (hg : g ∈ S.diagonalInertia) : ∃ w ∈ X.fibre X.geometric η, ∃ d : S.Galois,
    d • V = V ∧ S.fst d = 1 ∧ Inertial w (S.snd d) ∧ d⁻¹ * g ∈ S.fibreKernel := by
  obtain ⟨Γ, _, π, π', -, hker, -, hπ, hcusp⟩ := hV.exists_commonQuotient
  lift g to S.genericFibre.fixingSubgroup
    using S.mem_fixingSubgroup_genericFibre.2 (fst_of_mem_diagonalInertia hg)
  obtain ⟨γ, ⟨w, hw, hi⟩, hγ⟩ := (hcusp _).1 ⟨g, hg, rfl⟩
  obtain ⟨d, hd, h₁, h₂⟩ := hV.exists_lift (one_smul _ η) (mem_fixingSubgroup_geometric.1 γ.2)
  lift d to S.genericFibre.fixingSubgroup using S.mem_fixingSubgroup_genericFibre.2 h₁
  exact ⟨w, hw, d, hd, h₁, h₂ ▸ hi, (hker (d⁻¹ * g)).1 (by simp [hπ d γ hd h₂, hγ])⟩

end IsGauss
end Square

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
