import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MeasureConstantTerm
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.CharacterIntegralUnit
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.JoinedWeightBound
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.WeightShift
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} {M : ℕ} [NeZero M]
  [Algebra (EF.Op.Witt p) Λ] [EF.Op.Agree p Λ] {w : Fin N → ℤ} {w' : Fin M → ℤ}

variable (F S s Λ w w') in
def kap : E.𝔸 Λ := EF.Op.adic (E.𝕀 Λ) (EF.Op.kappa F s N M S Λ) fun z => algebraMap Λ _ (ref Λ w (Vec.cen N F z.1) * ref Λ w' (Vec.cen M F z.2))

theorem isUnit_kap {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p) : IsUnit (kap F s Λ S w w') := by
  have h := (EF.Op.isKappa F s N M S Λ Q root).toIsUnitDist
  let χ : (Z2 p)ˣ × (Z2 p)ˣ →* E.𝔸 Λ := (algebraMap Λ (E.𝔸 Λ)).toMonoidHom.comp
    ((ArtinAllFieldsProofs.DistributionProduct.ProdKap.referenceCentreHom F Λ w).comp (MonoidHom.fst _ _) * (ArtinAllFieldsProofs.DistributionProduct.ProdKap.referenceCentreHom F Λ w').comp (MonoidHom.snd _ _))
  refine ArtinAllFieldsProofs.DistributionProduct.ProdKap.isUnit_adic h χ fun e => ?_
  have c : EF.Op.IsCont (IsLocalRing.maximalIdeal Λ) fun z : (Z2 p)ˣ × (Z2 p)ˣ =>
      ArtinAllFieldsProofs.DistributionProduct.ProdKap.referenceCentreHom F Λ w z.1 * ArtinAllFieldsProofs.DistributionProduct.ProdKap.referenceCentreHom F Λ w' z.2 := by
    refine ⟨HasCompactSupport.of_compactSpace _, fun e => ?_⟩
    have l := (((ArtinAllFieldsProofs.DistributionProduct.ProdKap.smooth_referenceCentreHom F (Λ := Λ) w e).comp_continuous continuous_fst).mul
      ((ArtinAllFieldsProofs.DistributionProduct.ProdKap.smooth_referenceCentreHom F (Λ := Λ) w' e).comp_continuous continuous_snd) :
        IsLocallyConstant (_ * _ : (Z2 p)ˣ × (Z2 p)ˣ → _))
    exact cast (congrArg IsLocallyConstant (funext fun z => (map_mul _ _ _).symm)) l
  exact (c.map (algebraMap Λ (E.𝔸 Λ)) (EF.Op.Weak.max_le Λ E)).smooth e

theorem IsScal.mul {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p)
    (hW : ∀ y : EF.Op.Witt p, ι (algebraMap _ Λ y) = algebraMap ℂ_[p] A (y : ℂ_[p]))
    {l' c'} (h : IsScal C F S s b ι l c (ref Λ w)) (h' : IsScal C F S s b ι l' c' (ref Λ w')) (hι : IsPt p ι)
    (anti : StrictAnti (Fin.append w w')) (hb : ∀ i, 1 ≤ w' i + b) :
    IsScal C F S s b ι (l * l' * Ring.inverse (kap F s Λ S w w')) (c * c') (ref Λ (Fin.append w w')) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  have hbW : ∀ i, 1 ≤ Fin.append w w' i + b := ArtinAllFieldsProofs.DistributionProduct.prodMul_append_bound anti hb
  obtain ⟨lW, cW, hsW⟩ := exists_isScal_reference F s Λ C A S anti hbW
  have hs := hsW ι hι
  obtain ⟨γ, hγ, -⟩ := EF.Op.exists_gamma F s N M Q
  have fw := ArtinAllFieldsProofs.DistributionProduct.referenceFunction_properties (F := F) Λ w w'
  have fw' := ArtinAllFieldsProofs.DistributionProduct.referenceFunction_properties (F := F) Λ w' w
  have fW := ArtinAllFieldsProofs.DistributionProduct.referenceFunction_properties (F := F) (M := M) Λ (Fin.append w w') w'
  obtain ⟨α₁, u₁⟩ := mu_unit (F := F) (s := s) (S := S) fw.1 fw.2.1 (x := 1) (by rw [fw.2.2.1]; exact isUnit_one)
  obtain ⟨α₂, u₂⟩ := mu_unit (F := F) (s := s) (S := S) fw'.1 fw'.2.1 (x := 1) (by rw [fw'.2.2.1]; exact isUnit_one)
  obtain ⟨αW, uW⟩ := mu_unit (F := F) (s := s) (S := S) fW.1 fW.2.1 (x := 1) (by rw [fW.2.2.1]; exact isUnit_one)
  have rw₀ := ArtinAllFieldsProofs.DistributionProduct.mu_row (F := F) (s := s) (S := S) (Λ := Λ) (w := w) (w' := w') Q root (hγ (α₁, α₂))
  have hkap : EF.Op.adic (E.𝕀 Λ) (EF.Op.kappa F s N M S Λ) (fun z => algebraMap Λ _ (ref Λ w (Vec.cen N F z.1) * ref Λ w' (Vec.cen M F z.2))) = kap F s Λ S w w' := by
    unfold kap; rfl
  rw [hkap] at rw₀
  have t := ArtinAllFieldsProofs.DistributionProduct.tn_ref_append_row_eq_mul (C := C) (S := S) (ι := ι) hι anti hb (hγ (α₁, α₂))
  have hk := isUnit_kap (F := F) (s := s) (Λ := Λ) (S := S) (w := w) (w' := w') Q root
  rw [IsScal.iff hs hι.point ⟨αW, uW⟩]
  set κ := kap F s Λ S w w' with hκ
  set D := γ (α₁, α₂) with hD
  set μW := mu F s S Λ (algebraMap Λ (E.𝔸 Λ) ∘ ref Λ (Fin.append w w')) with hμW
  set a := mu F s S Λ (algebraMap Λ (E.𝔸 Λ) ∘ ref Λ w) α₁ with ha
  set a' := mu F s S Λ (algebraMap Λ (E.𝔸 Λ) ∘ ref Λ w') α₂ with ha'
  set X := lW * (κ * (a * a')) with hX
  set u : Pole p (F.Idx (N + M)) → E.𝔸 Λ := fun α => lW * (algebraMap (EF.Op.Witt p) Λ (D α) • μW α) with hu
  have sumX : HasAdicSumModPowers u X := rw₀.mul_left lW
  have hterm : ∀ α, u α = algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (algebraMap Λ (Iwasawa Λ G) (algebraMap (EF.Op.Witt p) Λ (D α))) * (lW * μW α) := by
    intro α
    simp only [hu, Algebra.smul_def, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ)]
    ring
  obtain ⟨rW, oW⟩ := hs.isOver
  obtain ⟨r₁, o₁⟩ := h.isOver
  obtain ⟨r₂, o₂⟩ := h'.isOver
  have ou : ∀ α, (u α).Over rW rW := fun α => by
    rw [hterm α]
    simpa using (Bdry.over_algebraMap (c := rW) (m := 0) _).mul (oW α)
  have osum : ∀ s' : Finset (Pole p (F.Idx (N + M))), (∑ i ∈ s', u i).Over rW rW := fun s' =>
    Finset.sum_induction _ (fun x => Bdry.Over rW rW x) (fun _ _ => Bdry.Over.add) Bdry.over_zero (fun i _ => ou i)
  have limX : IsWeakAdicLimit atTop (fun s' : Finset (Pole p (F.Idx (N + M))) => ∑ i ∈ s', u i) X := sumX
  have oX : X.Over rW rW := limX.isOver (.of_forall osum)
  have uX : IsUnit X := hs.unit.mul (hk.mul (u₁.mul u₂))
  obtain ⟨Xi, hXi⟩ := uX.exists_right_inv
  obtain ⟨ci, mi, oXi⟩ := oX.isOver.of_mul_eq_one hXi
  set v := l * l' * Ring.inverse κ * Ring.inverse lW with hv
  have hvl : l * l' * Ring.inverse κ = v * lW := by
    rw [hv, mul_assoc _ (Ring.inverse lW), Ring.inverse_mul_cancel _ hs.unit, mul_one]
  have hv2 : v = (l * a) * (l' * a') * Xi := by
    have e1 := Ring.inverse_mul_cancel _ hs.unit
    have e2 := Ring.inverse_mul_cancel _ hk
    calc v = v * (X * Xi) := by rw [hXi, mul_one]
      _ = (l * a) * (l' * a') * Xi := by
        rw [hv, hX]
        linear_combination (l * l' * a * a' * Xi * (Ring.inverse κ * κ)) * e1 + (l * l' * a * a' * Xi) * e2
  have uv : IsUnit v := ((h.unit.mul h'.unit).mul hk.ringInverse).mul hs.unit.ringInverse
  set n := rW ⊔ r₁ ⊔ r₂ ⊔ ci with hn
  have l1 : rW ≤ n := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have l2 : r₁ ≤ n := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have l3 : r₂ ≤ n := le_sup_right.trans le_sup_left
  have l4 : ci ≤ n := le_sup_right
  have oa : (l * a).Over n n := (o₁ α₁).mono l2 l2
  have oa' : (l' * a').Over n n := (o₂ α₂).mono l3 l3
  have oXn : X.Over n n := oX.mono l1 l1
  have oXin : Xi.Over n mi := oXi.mono l4 le_rfl
  have ov : v.IsOver := by rw [hv2]; exact ((oa.mul oa').mul oXin).isOver
  refine ⟨v, uv, ov, hvl, ?_⟩
  filter_upwards [t, hs.value, h.value, h'.value, MeasureScalarRules.of_near ((E.eventually_conv hι.point n).and (tendsto_val_of_isWeakAdicLimit C E hι.point n))]
    with y ty sy sy₁ sy₂ ⟨hχ, hlim⟩
  have vs : ∀ s' : Finset (Pole p (F.Idx (N + M))), E.val ι (∑ i ∈ s', u i) y.2 =
      ∑ i ∈ s', algebraMap ℂ_[p] A (D i : ℂ_[p]) * E.val ι (lW * μW i) y.2 := by
    intro s'
    have e : E.val ι (∑ i ∈ s', u i) y.2 = ∑ i ∈ s', E.val ι (u i) y.2 :=
      hχ.val_sum s' fun i _ => (ou i).mono l1 l1
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 : E.val ι (u i) y.2 = E.val ι (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (algebraMap Λ (Iwasawa Λ G) (algebraMap (EF.Op.Witt p) Λ (D i)))) y.2 * E.val ι (lW * μW i) y.2 := by
      rw [hterm i]; exact hχ.val_mul (Bdry.over_algebraMap (m := 0) _) ((oW i).mono l1 l1)
    have e3 : E.val ι (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (algebraMap Λ (Iwasawa Λ G) (algebraMap (EF.Op.Witt p) Λ (D i)))) y.2 =
        ι (algebraMap (EF.Op.Witt p) Λ (D i)) := by
      rw [show E.val ι (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (algebraMap Λ (Iwasawa Λ G) (algebraMap (EF.Op.Witt p) Λ (D i)))) y.2 =
        ev ι (algebraMap Λ (Iwasawa Λ G) (algebraMap (EF.Op.Witt p) Λ (D i))) y.2 from hχ.val_algebraMap _, ev_algebraMap]
    rw [e2, e3, hW]
  have hsum : HasSum (fun i => algebraMap ℂ_[p] A (D i : ℂ_[p]) * E.val ι (lW * μW i) y.2) (E.val ι X y.2) := by
    have := hlim _ atTop (fun s' : Finset (Pole p (F.Idx (N + M))) => ∑ i ∈ s', u i) X limX
      (.of_forall fun s' => (osum s').mono l1 l1)
    simp only [vs] at this
    exact this
  have tsW : ∑' α, algebraMap ℂ_[p] A (D α : ℂ_[p]) * tn F s (ι ∘ ref Λ (Fin.append w w')) y.1 α =
      (algebraMap ℂ_[p] A ∘ cW) y.1 * E.val ι X y.2 := by
    have e : (fun α => algebraMap ℂ_[p] A (D α : ℂ_[p]) * tn F s (ι ∘ ref Λ (Fin.append w w')) y.1 α) =
        fun α => (algebraMap ℂ_[p] A ∘ cW) y.1 * (algebraMap ℂ_[p] A (D α : ℂ_[p]) * E.val ι (lW * μW α) y.2) := by
      funext α; rw [sy.2 α]; ring
    rw [e]; exact (hsum.mul_left _).tsum_eq
  rw [tsW, sy₁.2 α₁, sy₂.2 α₂] at ty
  have vXi : E.val ι X y.2 * E.val ι Xi y.2 = 1 := by
    have e : E.val ι (X * Xi) y.2 = E.val ι X y.2 * E.val ι Xi y.2 := hχ.val_mul oXn oXin
    have e1 : E.val ι (1 : E.𝔸 Λ) y.2 = 1 := hχ.val_one
    rw [← e, hXi, e1]
  have vv : E.val ι v y.2 = E.val ι (l * a) y.2 * E.val ι (l' * a') y.2 * E.val ι Xi y.2 := by
    have e : E.val ι ((l * a) * (l' * a') * Xi) y.2 = E.val ι ((l * a) * (l' * a')) y.2 * E.val ι Xi y.2 :=
      hχ.val_mul (oa.mul oa') oXin
    have e' : E.val ι ((l * a) * (l' * a')) y.2 = E.val ι (l * a) y.2 * E.val ι (l' * a') y.2 := hχ.val_mul oa oa'
    rw [hv2, e, e']
  rw [vv, Pi.mul_apply]
  linear_combination (-(algebraMap ℂ_[p] A ∘ cW) y.1) * vXi + E.val ι Xi y.2 * ty

omit [Algebra (EF.Op.Witt p) Λ] [EF.Op.Agree p Λ] in
theorem IsScal.twist (h : IsScal C F S s b ι l c (ref Λ w)) (hι : IsPt p ι) (anti : StrictAnti w) (hb : ∀ i, 1 ≤ w i + b)
    (η : G →* Λˣ) (hη) (χ₀ : Chars G C) (e : ∀ g, ι (η g) = algebraMap C A (χ₀ g)) {k : ℤ}
    (hk : ∀ z : Kˣ, ‖(z : K)‖ = 1 → (η (S.π z) : Λ) = algebraMap _ Λ (cycPow k (z : K))) : ∃ v, IsUnit v ∧
    (∀ α, E.twist η hη (mu F s S Λ (algebraMap Λ _ ∘ ref Λ w) α) = v * mu F s S Λ (algebraMap Λ _ ∘ ref Λ (w · + k)) α) ∧
    IsScal C F S s (b - k) ι (E.twist η hη l * v) (fun x => c ⟨x.n, x.η, algHom (fun _ => k) * x.χ⟩) (ref Λ (w · + k)) := by
  classical
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨hc, -, -, -, -, -⟩ := ArtinAllFieldsProofs.DistributionProduct.referenceFunction_properties (F := F) (M := 1) Λ w (fun _ => (0 : ℤ))
  obtain ⟨hc', -, h1', hcen', -, -⟩ := ArtinAllFieldsProofs.DistributionProduct.referenceFunction_properties (F := F) (M := 1) Λ (w · + k) (fun _ => (0 : ℤ))
  have key : ∀ x : GL (Fin N) K, ((η (S.π x.det))⁻¹ : Λˣ).val • algebraMap Λ (E.𝔸 Λ) (ref Λ w x) =
      algebraMap Λ (E.𝔸 Λ) (ref Λ (w · + k) x) := by
    intro x
    by_cases hx : x ∈ iwahoriSubgroup₈ K N
    · rw [ArtinAllFieldsProofs.DistributionProduct.ProdTwist.referenceFunction_eq_shift_mul_cycPow Λ w k x, ← hk _ (ArtinAllFieldsProofs.DistributionProduct.ProdTwist.norm_det_of_mem hx), Algebra.smul_def,
        ← map_mul]
      congr 1
      rw [mul_left_comm, Units.inv_mul, mul_one]
    · rw [ArtinAllFieldsProofs.DistributionProduct.ProdTwist.referenceFunction_eq_zero_of_not_mem Λ w hx, ArtinAllFieldsProofs.DistributionProduct.ProdTwist.referenceFunction_eq_zero_of_not_mem Λ _ hx, map_zero, smul_zero]
  have tc : ∀ a : Λ, E.twist η hη (algebraMap Λ _ a) = algebraMap Λ _ a := fun a => by
    rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), Edge.twist_algebraMap, AlgEquiv.commutes]
  have hf : EF.Op.IsCont (E.𝕀 Λ) (algebraMap Λ (E.𝔸 Λ) ∘ ref Λ w) := MeasureScalarRules.cont_algebraMap hc
  have hf' : EF.Op.IsCont (E.𝕀 Λ) (algebraMap Λ (E.𝔸 Λ) ∘ ref Λ (w · + k)) := MeasureScalarRules.cont_algebraMap hc'
  let a : (Z2 p)ˣ →* E.𝔸 Λ :=
    { toFun := fun z => algebraMap Λ _ (ref Λ (w · + k) (Vec.cen N F z))
      map_one' := by simp only [map_one, h1']
      map_mul' := fun z z' => by simp only [map_mul]; rw [hcen', map_mul] }
  have ha : EF.Op.IsCont (E.𝕀 Λ) a :=
    ⟨HasCompactSupport.of_compactSpace _, fun e => (hf'.2 e).comp_continuous (ArtinAllFieldsProofs.DistributionProduct.ProdTwist.continuous_cen F)⟩
  obtain ⟨v0, hv0, hv0'⟩ := EF.Op.exists_twist F s N S Λ η hη
  have conj1 : ∀ α, E.twist η hη (mu F s S Λ (algebraMap Λ _ ∘ ref Λ w) α) =
      EF.Op.adic (E.𝕀 Λ) v0 a * mu F s S Λ (algebraMap Λ _ ∘ ref Λ (w · + k)) α := by
    intro α
    rw [hv0' _ hf α]
    have e : ∀ z, mu F s S Λ (fun g => (η (S.π (Vec.cen N F z * g).det))⁻¹.val •
        E.twist η hη ((algebraMap Λ _ ∘ ref Λ w) (Vec.cen N F z * g))) α =
        a z * mu F s S Λ (algebraMap Λ _ ∘ ref Λ (w · + k)) α := by
      intro z
      have : (fun g => (η (S.π (Vec.cen N F z * g).det))⁻¹.val •
          E.twist η hη ((algebraMap Λ _ ∘ ref Λ w) (Vec.cen N F z * g))) = a z • (algebraMap Λ _ ∘ ref Λ (w · + k)) := by
        funext g
        simp only [Function.comp_apply, tc, key, Pi.smul_apply, smul_eq_mul]
        rw [hcen', map_mul]; rfl
      rw [this, mu_smul hf']; rfl
    simp only [e]
    exact EF.Op.adic_mul_const hv0.dist ha _
  refine ⟨EF.Op.adic (E.𝕀 Λ) v0 a, EF.Op.IsUnitDist.isUnit_adic hv0 ha, conj1, ?_⟩
  have conj1' : ∀ α, E.twist η hη l * EF.Op.adic (E.𝕀 Λ) v0 a * mu F s S Λ (algebraMap Λ _ ∘ ref Λ (w · + k)) α =
      E.twist η hη (l * mu F s S Λ (algebraMap Λ _ ∘ ref Λ w) α) := fun α => by rw [map_mul, conj1, mul_assoc]
  obtain ⟨r, hr⟩ := h.isOver
  obtain ⟨n, hn⟩ := (E.extends_twist η hη).exists_over
  refine ⟨(h.unit.map _).mul (EF.Op.IsUnitDist.isUnit_adic hv0 ha), ⟨n * (r + 1), fun α => ?_⟩, ?_⟩
  · rw [conj1']; exact (hn r r _ (hr α)).mono le_rfl (Nat.mul_le_mul_left _ (Nat.le_succ r))
  · rcases subsingleton_or_nontrivial A with hA | hA
    · exact .of_forall fun y => ⟨isUnit_of_subsingleton _, fun α => Subsingleton.elim _ _⟩
    have hpro : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖((algHom (fun _ => k) u : ℂ_[p]ˣ) : ℂ_[p]) - 1‖ < 1 := by
      intro u hu
      rw [← ArtinAllFieldsProofs.DistributionProduct.ProdTwist.inc_cycPow_algHom hu, ← map_one Vec.inc, ← map_sub, Vec.GroupRingFactorisation.norm_inc]
      by_contra hc
      have hz : IsUnit (cycPow k (u : K) - 1) := Vec.GroupRingFactorisation.isUnit_iff.2 (le_antisymm (cycPow k (u : K) - 1).2.2 (not_lt.1 hc))
      have hm := hη (S.π u)
      rw [hk u hu, ← map_one (algebraMap (Z2 p) Λ), ← map_sub] at hm
      exact (IsLocalRing.mem_maximalIdeal _).1 hm (hz.map _)
    have hlift : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (χ₀ (S.π u) : C) = algebraMap ℂ_[p] C (algHom (fun _ => k) u) := by
      intro u hu
      apply (algebraMap C A).injective
      rw [← e, hk u hu, hι.z2, ← IsScalarTower.algebraMap_apply]
      exact congrArg (algebraMap ℂ_[p] A) (ArtinAllFieldsProofs.DistributionProduct.ProdTwist.inc_cycPow_algHom hu k)
    have hT := ArtinAllFieldsProofs.DistributionProduct.ProdTwist.tendsto_shift (𝔈 := 𝔈) S s b k χ₀ hpro hlift
    filter_upwards [hT.eventually h.value, MeasureScalarRules.of_near (E.val_twist_uniform hι.point η hη χ₀ e r)] with y hy hv
    refine ⟨hy.1, fun α => ?_⟩
    rw [ArtinAllFieldsProofs.DistributionProduct.ProdTwist.twisted_value_weight_shift hι w k y.1 α, hy.2 α, conj1', hv r _ (hr α)]


end ArtinAllFields.EF.An
