import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MeasureConstantTerm
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.ReferenceFunctionExponents
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TwistedRow
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.DistributionProduct
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {b : ℤ} {M : ℕ} [NeZero M]
  [Algebra (EF.Op.Witt p) Λ] [EF.Op.Agree p Λ] {w : Fin N → ℤ} {w' : Fin M → ℤ}

omit [Algebra (EF.Op.Witt p) Λ] [EF.Op.Agree p Λ] in
variable (Λ) in
theorem referenceFunction_properties (w : Fin N → ℤ) (w' : Fin M → ℤ) :
    EF.Op.IsCont (IsLocalRing.maximalIdeal Λ) (ref (K := K) Λ w) ∧ (ref (K := K) Λ w).support ⊆ Vec.cpt K N ∧ ref (K := K) Λ w 1 = 1 ∧
    (∀ (z : (Z2 p)ˣ) (x : GL (Fin N) K), ref Λ w (Vec.cen N F z * x) = ref Λ w (Vec.cen N F z) * ref Λ w x) ∧
    EF.Op.RadInv (ref (K := K) Λ (Fin.append w w')) ∧
    ∀ l : GL (Fin N) K × GL (Fin M) K, EF.Op.cterm (ref Λ (Fin.append w w')) l = ref Λ w l.1 * ref Λ w' l.2 :=
  ⟨ReferenceFunctionExponents.isCont_referenceFunction Λ w, fun _ h => (mem_iwahori_iff₆.1 (ReferenceFunctionExponents.support_referenceFunction Λ w h)).1, ReferenceFunctionExponents.referenceFunction_one Λ w,
    ReferenceFunctionExponents.reference_cen Λ F w, ReferenceFunctionExponents.referenceFunction_radicalInvariant Λ _, ReferenceFunctionExponents.constantTerm_referenceFunction_append Λ w w'⟩

theorem mu_row {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p)
    {β : Pole p (F.Idx N) × Pole p (F.Idx M)} {D : Pole p (F.Idx (N + M)) → EF.Op.Witt p} (hD : EF.Op.IsRow F s β D) :
    HasAdicSumModPowers (fun α => algebraMap (EF.Op.Witt p) Λ (D α) • mu F s S Λ (algebraMap Λ _ ∘ ref Λ (Fin.append w w')) α)
      ((EF.Op.adic (E.𝕀 Λ) (EF.Op.kappa F s N M S Λ) fun z => algebraMap Λ _ (ref Λ w (Vec.cen N F z.1) * ref Λ w' (Vec.cen M F z.2))) * (mu F s S Λ (algebraMap Λ _ ∘ ref Λ w) β.1 * mu F s S Λ (algebraMap Λ _ ∘ ref Λ w') β.2)) := by
  set am := algebraMap Λ (E.𝔸 Λ) with ham
  obtain ⟨-, -, -, -, hR, hT⟩ := referenceFunction_properties (F := F) Λ w w'
  obtain ⟨hc, -, -, hm, -, -⟩ := referenceFunction_properties (F := F) Λ w w'
  obtain ⟨hc', -, -, hm', -, -⟩ := referenceFunction_properties (F := F) Λ w' w
  obtain ⟨hW, hS, -⟩ := referenceFunction_properties (F := F) Λ (Fin.append w w') w'
  have hcA := MeasureScalarRules.cont_algebraMap (E := E) hc
  have hcA' := MeasureScalarRules.cont_algebraMap (E := E) hc'
  have hWA := MeasureScalarRules.cont_algebraMap (E := E) hW
  have one (l : GL (Fin N) K × GL (Fin M) K) (m m' : Matrix (Fin N) (Fin M) K) (h : ref Λ (Fin.append w w') (EF.Op.rad m * EF.Op.levi l) ≠ 0)
      (h' : ref Λ (Fin.append w w') (EF.Op.rad m' * EF.Op.levi l) ≠ 0) : m - m' ∈ EF.Op.radInt K N M := by
    obtain ⟨U, e, -, -⟩ := Vec.exists_subgroup_cpt (K := K) (N := N + M)
    have a := hS h
    have a' := hS h'
    rw [← e] at a a'
    have q := U.mul_mem a (U.inv_mem a')
    have r : EF.Op.rad m * EF.Op.levi l * (EF.Op.rad m' * EF.Op.levi l)⁻¹ = EF.Op.rad (m - m') := by
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, mul_inv_eq_iff_eq_mul]
      exact Units.ext (by simp [EF.Op.rad, EF.Op.tri_mul])
    rw [r, ← SetLike.mem_coe, e] at q
    intro i j
    have := q.1 (Fin.castAdd M i) (Fin.natAdd N j)
    simpa [EF.Op.rad, EF.Op.tri, EF.Op.blk] using this
  have tower : IsScalarTower (Z2 p) Λ (E.𝔸 Λ) := .of_algebraMap_eq fun _ => rfl
  have hct (l : GL (Fin N) K × GL (Fin M) K) : EF.Op.cterm (am ∘ ref Λ (Fin.append w w')) l = am (ref Λ w l.1 * ref Λ w' l.2) := by
    rw [← hT l]
    unfold EF.Op.cterm EF.Op.cosetSum
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply (Z2 p) Λ (E.𝔸 Λ)]
    refine congrArg _ (AddMonoidHom.map_finsum am.toAddMonoidHom ?_).symm
    refine Set.Subsingleton.finite fun y hy y' hy' => ?_
    rw [← QuotientAddGroup.out_eq' y, ← QuotientAddGroup.out_eq' y', eq_comm, QuotientAddGroup.eq]
    simpa [sub_eq_neg_add] using AddSubgroup.subset_closure (one l y.out y'.out hy hy')
  have hκ := EF.Op.isKappa F s N M S Λ Q root
  set μ₁ := mu F s S Λ (am ∘ ref Λ w) β.1 with hμ₁
  set μ₂ := mu F s S Λ (am ∘ ref Λ w') β.2 with hμ₂
  have hin (z : (Z2 p)ˣ × (Z2 p)ˣ) :
      mu F s S Λ (fun l₁ => mu F s S Λ (fun l₂ => EF.Op.cterm (am ∘ ref Λ (Fin.append w w')) (Vec.cen N F z.1 * l₁, Vec.cen M F z.2 * l₂)) β.2) β.1 =
        am (ref Λ w (Vec.cen N F z.1) * ref Λ w' (Vec.cen M F z.2)) * (μ₁ * μ₂) := by
    have h₂ (l₁ : GL (Fin N) K) : mu F s S Λ (fun l₂ => EF.Op.cterm (am ∘ ref Λ (Fin.append w w')) (Vec.cen N F z.1 * l₁, Vec.cen M F z.2 * l₂)) β.2 =
        (am (ref Λ w (Vec.cen N F z.1) * ref Λ w' (Vec.cen M F z.2)) * μ₂) * am (ref Λ w l₁) := by
      rw [show (fun l₂ => EF.Op.cterm (am ∘ ref Λ (Fin.append w w')) (Vec.cen N F z.1 * l₁, Vec.cen M F z.2 * l₂)) =
          (am (ref Λ w (Vec.cen N F z.1) * ref Λ w' (Vec.cen M F z.2)) * am (ref Λ w l₁)) • (am ∘ ref Λ w') from funext fun l₂ => by
            simp only [hct, hm, hm', map_mul, Pi.smul_apply, smul_eq_mul, Function.comp_apply]; ring,
        mu_smul hcA', Pi.smul_apply, smul_eq_mul, ← hμ₂]
      ring
    rw [show (fun l₁ => mu F s S Λ (fun l₂ => EF.Op.cterm (am ∘ ref Λ (Fin.append w w')) (Vec.cen N F z.1 * l₁, Vec.cen M F z.2 * l₂)) β.2) =
        (am (ref Λ w (Vec.cen N F z.1) * ref Λ w' (Vec.cen M F z.2)) * μ₂) • (am ∘ ref Λ w) from funext h₂,
      mu_smul hcA, Pi.smul_apply, smul_eq_mul, ← hμ₁]
    ring
  have hA : EF.Op.IsCont (E.𝕀 Λ) fun z : (Z2 p)ˣ × (Z2 p)ˣ => am (ref Λ w (Vec.cen N F z.1) * ref Λ w' (Vec.cen M F z.2)) :=
    ⟨HasCompactSupport.of_compactSpace _, fun e => by
      convert ((hcA.2 e).comp_continuous ((Vec.CoefficientExtension₂.continuous_cen (N := N) F).comp continuous_fst)).mul
        ((hcA'.2 e).comp_continuous ((Vec.CoefficientExtension₂.continuous_cen (N := M) F).comp continuous_snd)) using 1
      ext z
      simp [am]⟩
  have key := hκ.eq β D hD _ hWA fun m hm g => congrArg am (hR m hm g)
  rw [funext hin, EF.Op.adic_mul_const hκ.dist hA] at key
  exact key

theorem tn_ref_append_row_eq_mul (hι : IsPt p ι) (anti : StrictAnti (Fin.append w w')) (hb : ∀ i, 1 ≤ w' i + b)
    {β : Pole p (F.Idx N) × Pole p (F.Idx M)} {D : Pole p (F.Idx (N + M)) → EF.Op.Witt p} (hD : EF.Op.IsRow F s β D) :
    ∀ᶠ y in farOn C 𝔈 S s b, ∑' α, algebraMap ℂ_[p] A (D α : ℂ_[p]) * tn F s (ι ∘ ref Λ (Fin.append w w')) y.1 α =
      tn F s (ι ∘ ref Λ w) y.1 β.1 * tn F s (ι ∘ ref Λ w') y.1 β.2 :=
  ReferenceLeadingMinors.tn_ref_append_row_eq_mul_of_twist hι anti hb hD

end ArtinAllFieldsProofs.DistributionProduct
