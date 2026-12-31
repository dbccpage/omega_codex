import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.ReferenceFunction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.PowerSeriesUnits
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.ReferenceFunctionRows
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Topology
namespace ArtinAllFieldsProofs.DistributionProduct.ProdTwist
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
set_option linter.unusedSectionVars false

section
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N]

theorem norm_det_of_mem {x : GL (Fin N) K} (h : x ∈ iwahoriSubgroup₈ K N) : ‖(x.det : K)‖ = 1 := ((mem_iwahori_iff₆.1 h).1).2

theorem referenceFunction_eq_zero_of_not_mem (Λ : Type) [CommRing Λ] [Algebra (Z2 p) Λ] (w : Fin N → ℤ) {x : GL (Fin N) K} (h : x ∉ iwahoriSubgroup₈ K N) :
    ref Λ w x = 0 := by
  unfold ref; rw [if_neg h]

theorem fieldNorm_ne_zero_of_norm_eq_one {z : K} (h : ‖z‖ = 1) : ClassicalWeights.NormToPadicComplex z ≠ 0 := by
  intro e
  have : ‖ClassicalWeights.NormToPadicComplex z‖ = 1 := by
    rw [ClassicalWeights.Nm_eq_prod_embIn, norm_prod]; simp only [FarTwistSite.norm_embIn, h, Finset.prod_const_one]
  rw [e, norm_zero] at this; exact zero_ne_one this

theorem inc_cycPow_eq {z : K} (h : ‖z‖ = 1) (k : ℤ) : inc (cycPow k z) = ClassicalWeights.NormToPadicComplex z ^ k := by
  rw [ClassicalWeights.inc_cycPow h, map_zpow₀]

theorem minor_norm {x : GL (Fin N) K} (h : x ∈ iwahoriSubgroup₈ K N) (i : Fin N) :
    ‖(x⁻¹.val.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det‖ = 1 := by
  rw [ClassicalWeights.det_submatrix_eq_leadingMinor]; exact ClassicalWeights.norm_leadingMinor_of_mem_iwahori ((iwahoriSubgroup₈ K N).inv_mem h) _

theorem minor_last (x : GL (Fin N) K) (i : Fin N) (hi : ¬ i.1 + 1 < N) :
    (x⁻¹.val.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det = (x.det : K)⁻¹ := by
  rw [ClassicalWeights.det_submatrix_eq_leadingMinor, show (i : ℕ).succ = N by omega]
  have e1 : ClassicalWeights.mn N x⁻¹.val = x⁻¹.val.det := congrArg Matrix.det (Matrix.ext fun a b => if_pos b.2)
  rw [e1, ← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val]

theorem hasReferencePoint_shift {x : GL (Fin N) K} (h : x ∈ iwahoriSubgroup₈ K N) (w : Fin N → ℤ) (k : ℤ) :
    (∏ i : Fin N, cycPow (w i + i - if h : i.1 + 1 < N then w ⟨_, h⟩ + i + 1 else 0) (x⁻¹.val.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det) =
    (∏ i : Fin N, cycPow ((w i + k) + i - if h : i.1 + 1 < N then (w ⟨_, h⟩ + k) + i + 1 else 0) (x⁻¹.val.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det) *
      cycPow k (x.det : K) := by
  apply ClassicalWeights.inc_inj
  simp only [map_mul, map_prod, inc_cycPow_eq (minor_norm h _), inc_cycPow_eq (norm_det_of_mem h)]
  have fac : ∀ i : Fin N, ClassicalWeights.NormToPadicComplex (x⁻¹.val.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det ^
      ((w i + k) + i - if h : i.1 + 1 < N then (w ⟨_, h⟩ + k) + i + 1 else 0) =
      ClassicalWeights.NormToPadicComplex (x⁻¹.val.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det ^ (w i + i - if h : i.1 + 1 < N then w ⟨_, h⟩ + i + 1 else 0) *
      (if i.1 + 1 < N then 1 else ClassicalWeights.NormToPadicComplex (x.det : K) ^ (-k)) := by
    intro i
    by_cases hi : i.1 + 1 < N
    · simp only [dif_pos hi, if_pos hi, mul_one]; congr 1; ring
    · simp only [dif_neg hi, if_neg hi, sub_zero]
      rw [show w i + k + (i : ℤ) = (w i + i) + k by ring, zpow_add₀ (fieldNorm_ne_zero_of_norm_eq_one (minor_norm h i)), minor_last x i hi, map_inv₀]
      simp only [inv_zpow']
  rw [Finset.prod_congr rfl fun i _ => fac i, Finset.prod_mul_distrib, mul_assoc]
  have last : (∏ i : Fin N, if i.1 + 1 < N then (1 : ℂ_[p]) else ClassicalWeights.NormToPadicComplex (x.det : K) ^ (-k)) = ClassicalWeights.NormToPadicComplex (x.det : K) ^ (-k) := by
    have hN : N - 1 < N := Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) one_pos
    rw [Finset.prod_eq_single ⟨N - 1, hN⟩]
    · rw [if_neg (by simp; omega)]
    · intro i _ hi
      have h1 := i.2
      have h2 : i.1 ≠ N - 1 := fun hc => hi (Fin.ext hc)
      rw [if_pos (by omega)]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [last, ← zpow_add₀ (fieldNorm_ne_zero_of_norm_eq_one (norm_det_of_mem h)), neg_add_cancel, zpow_zero, mul_one]

theorem referenceFunction_eq_shift_mul_cycPow (Λ : Type) [CommRing Λ] [Algebra (Z2 p) Λ] (w : Fin N → ℤ) (k : ℤ) (x : GL (Fin N) K) :
    ref Λ w x = ref Λ (w · + k) x * algebraMap (Z2 p) Λ (cycPow k (x.det : K)) := by
  by_cases hx : x ∈ iwahoriSubgroup₈ K N
  · unfold ref; rw [if_pos hx, if_pos hx, ← map_mul, hasReferencePoint_shift hx w k]
  · rw [referenceFunction_eq_zero_of_not_mem Λ w hx, referenceFunction_eq_zero_of_not_mem Λ _ hx, zero_mul]

theorem inc_cycPow_algHom {u : Kˣ} (h : ‖(u : K)‖ = 1) (k : ℤ) : inc (cycPow k (u : K)) = ((algHom (fun _ => k) u : ℂ_[p]ˣ) : ℂ_[p]) := by
  rw [inc_cycPow_eq h, algHom_apply, ClassicalWeights.Nm_eq_prod_embIn, Finset.prod_zpow]

end

section
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N]

theorem continuous_cen (F : Model 𝔈 K) : Continuous (Vec.cen N F) := by
  have o : Continuous (ofUnramifiedQuadraticIntegers F) := continuous_induced_rng.2 continuous_subtype_val
  have c : Continuous fun z : (Z2 p)ˣ => ofUnramifiedQuadraticIntegers F z • (1 : Matrix (Fin N) (Fin N) K) :=
    (o.comp Units.continuous_val).smul continuous_const
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact c.congr fun z => (GroupRingFactorisation.coe_cen F z).symm
  · have c' := c.comp (continuous_inv : Continuous fun z : (Z2 p)ˣ => z⁻¹)
    exact c'.congr fun z => by simp only [Function.comp_apply, ← map_inv]; exact (GroupRingFactorisation.coe_cen F z⁻¹).symm

theorem embIn_ne_zero (σ : Emb p K) (u : Kˣ) : embIn ℂ_[p] σ (u : K) ≠ 0 :=
  (map_ne_zero_iff _ (embIn ℂ_[p] σ).injective).2 u.ne_zero

theorem algHom_add (k k' : Emb p K → ℤ) : algHom (k + k') = algHom k * algHom k' := by
  ext u
  simp only [ContinuousMonoidHom.mul_apply, Units.val_mul, algHom_apply, Pi.add_apply,
    zpow_add₀ (embIn_ne_zero _ u), Finset.prod_mul_distrib]

theorem wt_shift (k : ℤ) {χ : Kˣ →ₜ* ℂ_[p]ˣ} (hχ : IsAlg χ) :
    IsAlg (algHom (fun _ => k) * χ) ∧ ∀ σ, integerWeights (algHom (fun _ => k) * χ) σ = k + integerWeights χ σ := by
  have hw : ∀ σ, wt ⇑((algHom (fun _ => k) * χ : Kˣ →ₜ* ℂ_[p]ˣ)) σ = ((k + integerWeights χ σ : ℤ) : ℂ_[p]) := fun σ => by
    rw [wt_mul, (isAlg_algHom _).1 σ, (isAlg_algHom _).2, hχ σ]; push_cast; rfl
  have hs : ∀ σ, integerWeights (algHom (fun _ => k) * χ) σ = k + integerWeights χ σ := fun σ => by
    unfold integerWeights; rw [hw σ]; exact Function.leftInverse_invFun Int.cast_injective _
  exact ⟨fun σ => by rw [hw σ, hs σ], hs⟩

theorem sm_algHom_const_mul (k : ℤ) {χ : Kˣ →ₜ* ℂ_[p]ˣ} (hχ : IsAlg χ) : sm (algHom (fun _ => k) * χ) = sm χ := by
  unfold sm
  rw [show integerWeights (algHom (fun _ => k) * χ) = (fun _ => k) + integerWeights χ from funext (wt_shift k hχ).2, algHom_add, mul_div_mul_left_eq_div]

theorem norm_mul_sub_one_lt {a b : ℂ_[p]} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  have na : ‖a‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (a - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le ha.le le_rfl)
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ha)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) na).trans_lt hb

theorem isFar_shift {k : ℤ} (hpro : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖((algHom (fun _ => k) u : ℂ_[p]ˣ) : ℂ_[p]) - 1‖ < 1)
    {j : ℕ} {x : Vec.Pt K} (hx : IsFar 𝔈 j x) : IsFar 𝔈 j ⟨x.n, x.η, algHom (fun _ => k) * x.χ⟩ := by
  refine ⟨hx.even, (wt_shift k hx.isAlg).1, fun u hu => ?_, fun u hu => ?_⟩
  · show ((sm (algHom (fun _ => k) * x.χ) u : ℂ_[p]ˣ) : ℂ_[p]) = _
    rw [sm_algHom_const_mul k hx.isAlg]; exact hx.sm_eq u hu
  · show ‖((((algHom (fun _ => k) * x.χ : Kˣ →ₜ* ℂ_[p]ˣ)) u : ℂ_[p]ˣ) : ℂ_[p]) - 1‖ < 1
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul]
    exact norm_mul_sub_one_lt (hpro u hu) (hx.pro u hu)

theorem tendsto_far_shift {k : ℤ} (hpro : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖((algHom (fun _ => k) u : ℂ_[p]ˣ) : ℂ_[p]) - 1‖ < 1) :
    Tendsto (fun x : Vec.Pt K => (⟨x.n, x.η, algHom (fun _ => k) * x.χ⟩ : Vec.Pt K)) (Vec.far 𝔈 K) (Vec.far 𝔈 K) := by
  unfold Vec.far
  refine tendsto_iSup.2 fun j => Tendsto.mono_right ?_ (le_iSup (fun j => comap Vec.Pt.n atTop ⊓ 𝓟 {x | IsFar 𝔈 j x}) j)
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_comap.mono_left inf_le_left), tendsto_principal.2 ?_⟩
  exact (eventually_principal.2 fun x hx => isFar_shift hpro hx).filter_mono inf_le_right

variable {G C : Type} [CommGroup G] [TopologicalSpace G] {E : Edge p G} [NormedField C] [NormedAlgebra ℂ_[p] C]

theorem tendsto_shift (S : Vec.Site K E) (s : Bool) (b k : ℤ) (χ₀ : Chars G C)
    (hpro : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖((algHom (fun _ => k) u : ℂ_[p]ˣ) : ℂ_[p]) - 1‖ < 1)
    (hlift : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (χ₀ (S.π u) : C) = algebraMap ℂ_[p] C (algHom (fun _ => k) u)) :
    Tendsto (fun y : Vec.Pt K × Chars G C => ((⟨y.1.n, y.1.η, algHom (fun _ => k) * y.1.χ⟩ : Vec.Pt K), χ₀ * y.2))
      (farOn C 𝔈 S s (b - k)) (farOn C 𝔈 S s b) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  unfold farOn Vec.Site.far
  refine tendsto_inf.2 ⟨tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩, tendsto_principal.2 ?_⟩
  · exact (((tendsto_far_shift hpro).comp tendsto_fst).prodMk ((E.tendsto_mul χ₀).comp tendsto_snd)).mono_left
      (inf_le_left.trans inf_le_left)
  · rw [eventually_inf_principal, eventually_inf_principal]
    refine .of_forall fun y hy _ u hu => ?_
    have hy' : ((y.2 (S.π u) : Cˣ) : C) = algebraMap ℂ_[p] C ((y.1.χ u : ℂ_[p]ˣ) : ℂ_[p]) := hy u hu
    show (((χ₀ * y.2) (S.π u) : Cˣ) : C) = algebraMap ℂ_[p] C ((((algHom (fun _ => k) * y.1.χ : Kˣ →ₜ* ℂ_[p]ˣ)) u : ℂ_[p]ˣ) : ℂ_[p])
    rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.mul_apply, Units.val_mul, Units.val_mul, map_mul, hlift u hu, hy']
  · rw [eventually_inf_principal, eventually_inf_principal]
    filter_upwards [tendsto_fst.eventually (eventually_far.2 fun _ => ⟨0, fun _ _ hx => hx.isAlg⟩)] with y ha _ hy
    refine ⟨hy.1, fun σ hσ => ?_⟩
    show b ≤ integerWeights (algHom (fun _ => k) * y.1.χ) σ
    rw [(wt_shift k ha).2 σ]
    have := hy.2 σ hσ
    omega

end

section
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Z2 p) Λ] [NormedCommRing A] [NormedAlgebra ℂ_[p] A]

theorem twisted_value_weight_shift {ι : Λ →+* A} (hι : IsPt p ι) (w : Fin N → ℤ) (k : ℤ) (x : Vec.Pt K) (α : ArtinSoluble.C.Rec.Pole p (F.Idx N)) :
    tn F s (ι ∘ ref Λ (w · + k)) x α = tn F s (ι ∘ ref Λ w) ⟨x.n, x.η, algHom (fun _ => k) * x.χ⟩ α := by
  unfold tn
  congr 2
  funext g
  simp only [Function.comp_apply]
  by_cases hg : g ∈ iwahoriSubgroup₈ K N
  · have hu := inc_cycPow_algHom (norm_det_of_mem hg) k
    rw [referenceFunction_eq_shift_mul_cycPow Λ w k g, map_mul, hι.z2]
    show _ = ((((algHom (fun _ => k) * x.χ : Kˣ →ₜ* ℂ_[p]ˣ)) g.det : ℂ_[p]ˣ) : ℂ_[p])⁻¹ • (ι (ref Λ (w · + k) g) * algebraMap ℂ_[p] A (inc (cycPow k (g.det : K))))
    rw [hu, ContinuousMonoidHom.mul_apply, Units.val_mul, mul_comm (ι _), ← Algebra.smul_def, smul_smul]
    congr 1
    have h1 : ((algHom (fun _ => k) g.det : ℂ_[p]ˣ) : ℂ_[p]) ≠ 0 := Units.ne_zero _
    have h2 : ((x.χ g.det : ℂ_[p]ˣ) : ℂ_[p]) ≠ 0 := Units.ne_zero _
    field_simp
  · rw [referenceFunction_eq_zero_of_not_mem Λ w hg, referenceFunction_eq_zero_of_not_mem Λ _ hg, map_zero, smul_zero, smul_zero]

end

end ArtinAllFieldsProofs.DistributionProduct.ProdTwist
