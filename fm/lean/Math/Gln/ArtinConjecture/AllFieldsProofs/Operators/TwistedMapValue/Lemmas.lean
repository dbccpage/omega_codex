import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.IsotypicSum
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.LocallyConstantShift
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.EigenfunctionValue
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.TranslateIndicatorValues
open ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)

section

variable {p : ℕ} [Fact p.Prime]
theorem chi_pow_card (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (hZ' : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker) (z : (Z2 p)ˣ) :
    χ z ^ Nat.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) = 1 := by
  have h1 : ((z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) ^ Nat.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))) = 1 := pow_card_eq_one'
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
  rw [← map_pow]; exact hZ' h1
theorem card_pos (Z' : OpenSubgroup (Z2 p)ˣ) : 0 < Nat.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) := Nat.card_pos
theorem chi_inv_finOrder (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (hZ' : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker) : IsOfFinOrder (χ⁻¹) := by
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨_, card_pos Z', ?_⟩
  ext z
  simp [inv_pow, chi_pow_card Z' χ hZ' z]
theorem chi_val_pow (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (hZ' : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker) (z : (Z2 p)ˣ) :
    ∃ n, 0 < n ∧ ((χ z)⁻¹ : ℂ_[p]ˣ).val ^ n = 1 :=
  ⟨_, card_pos Z', by rw [← Units.val_pow_eq_pow_val, inv_pow, chi_pow_card Z' χ hZ' z]; simp⟩

end

section
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


theorem test_pre (V : Set (GL (Fin N) K)) (hV : IsTest .univ V) (g : GL (Fin N) K) : IsTest .univ {x | g * x ∈ V} := by
  have hh : IsOpenMap (fun x : GL (Fin N) K => g⁻¹ * x) := isOpenMap_mul_left g⁻¹
  have e : {x | g * x ∈ V} = (fun x => g⁻¹ * x) '' V := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro h; exact ⟨g * x, h, by group⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [e]
  exact ⟨hV.compact.image (continuous_mul_left _), hh _ hV.isOpen, Set.subset_univ _⟩
theorem over_mu (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
    [Algebra (Z2 p) O] (V : Set (GL (Fin N) K)) (hV : IsTest .univ V) (g : GL (Fin N) K) :
    ∃ c, ∀ α, ∃ m, ArtinSoluble.L.Bdry.Over c m (mu F s S O (fun x => if g * x ∈ V then (1 : E.𝔸 O) else 0) α) := by
  obtain ⟨c, hc⟩ := (isMeas F s N S O).null {x | g * x ∈ V}
  obtain ⟨m, hm⟩ := hc.bdd
  refine ⟨c, fun α => ⟨m, ?_⟩⟩
  have := adic_ite (I := E.𝕀 O) ((isMeas F s N S O).dist α) (test_pre V hV g) (1 : E.𝔸 O)
  rw [mu]
  simp only [Set.mem_setOf_eq] at this
  rw [this, mul_one]
  exact hm α

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)

theorem isCc_ind (O : Type) [CommRing O] (V : Set (GL (Fin N) K)) (hV : IsTest .univ V) (g : GL (Fin N) K) :
    IsCc (fun k : GL (Fin N) K => if g * k ∈ V then (1 : O) else 0) := by
  have hW := test_pre V hV g
  have hcl : IsClopen {x | g * x ∈ V} := ⟨hW.compact.isClosed, hW.isOpen⟩
  refine ⟨?_, ?_⟩
  · have := (LocallyConstant.ofIsClopen hcl).isLocallyConstant.comp (fun i : Fin 2 => if i = 0 then (1 : O) else 0)
    convert this using 1
    funext k
    simp only [Function.comp_apply, LocallyConstant.ofIsClopen]
    split_ifs <;> simp_all
  · exact HasCompactSupport.intro' hW.compact hW.compact.isClosed fun x hx => if_neg hx

theorem supp_ind (O : Type) [CommRing O] (V : Set (GL (Fin N) K)) (hVc : V ⊆ cpt K N) (z : (Z2 p)ˣ) :
    support (fun k : GL (Fin N) K => if cen N F z * k ∈ V then (1 : O) else 0) ⊆ cpt K N := by
  intro k hk
  by_cases h : cen N F z * k ∈ V
  · exact ArtinSoluble.L.Vec.GroupRingFactorisation.cen_mul_mem.1 (hVc h)
  · exact absurd (if_neg h) hk
theorem isCompactlySupported_isotypicSum (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (V : Set (GL (Fin N) K)) (hV : IsTest .univ V) :
    IsCc (isotypicSum F N Z' χ V) := by
  classical
  let _ : Fintype ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) := Fintype.ofFinite _
  have e : isotypicSum F N Z' χ V = (fun x : ℂ_[p] => x • (1 : (triv N).End K ℂ_[p])) ∘ (fun k => ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * k ∈ V then (1 : ℂ_[p]) else 0)) := by
    funext k; simp only [isotypicSum, Function.comp_apply, finsum_eq_sum_of_fintype]
  have key : ∀ t : Finset ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)), IsLocallyConstant (fun k => ∑ c ∈ t, ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * k ∈ V then (1 : ℂ_[p]) else 0)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact IsLocallyConstant.const _
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact IsLocallyConstant.add (((isCc_ind ℂ_[p] V hV (cen N F (Quotient.out a))).smooth).comp (fun x => ((χ (Quotient.out a))⁻¹ : ℂ_[p]ˣ).val * x)) ih
  refine ⟨e ▸ (key Finset.univ).comp _, ?_⟩
  have hc : IsCompact (⋃ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), {k | cen N F (Quotient.out c) * k ∈ V}) :=
    isCompact_iUnion fun c => (test_pre V hV _).compact
  refine HasCompactSupport.intro' hc (isClosed_iUnion_of_finite fun c => (test_pre V hV _).compact.isClosed) fun k hk => ?_
  simp only [Set.mem_iUnion, not_exists, Set.mem_setOf_eq] at hk
  rw [e]
  simp [hk]


theorem rep_triv (g : GL (Fin N) ℂ_[p]) : (triv N).rep g = 1 := by
  simp [Weight.rep, Weight.ρ, Weight.shift, triv]
  first | rfl | exact one_smul _ _ | (erw [MonoidHom.coe_mk, OneHom.coe_mk]; simp)
theorem trace_loc_triv (k : GL (Fin N) K) : ((triv N).loc (R := ℂ_[p]) 1 k).trace = 1 := by
  have h1 : (triv N).loc (R := ℂ_[p]) 1 k = 1 := by
    show ((1 : (K)ˣ →ₜ* ℂ_[p]ˣ) k.det : ℂ_[p]) • (triv N).tens (fun σ => (triv N).rep ((Matrix.GeneralLinearGroup.map (embIn ℂ_[p] σ)) k)) = 1
    simp only [rep_triv]
    have : (fun _ : Emb p K => (1 : Matrix (triv N).d (triv N).d ℂ_[p])) = 1 := rfl
    rw [this, map_one]
    simp
  rw [h1, Matrix.trace_one]
  exact_mod_cast Fintype.card_eq_one_iff.2 ⟨fun _ => (), fun x => funext fun _ => rfl⟩
theorem coefficient_isotypicSum (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (V : Set (GL (Fin N) K)) (O : Type) [CommRing O] [Nontrivial O] (ι : O →+* ℂ_[p])
    [Fintype ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))] (k : GL (Fin N) K) :
    ∑ d : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out d))⁻¹ : ℂ_[p]ˣ).val * ι (if cen N F (Quotient.out d) * k ∈ V then (1 : O) else 0) = coef (triv N) (isotypicSum F N Z' χ V) k := by
  rw [coef, isotypicSum, smul_mul_assoc, one_mul, Matrix.trace_smul]
  erw [trace_loc_triv]
  rw [smul_eq_mul, mul_one, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp


theorem isotypicSum_central_translate (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (hZ' : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker) (V : Set (GL (Fin N) K))
    (hVZ : ∀ z ∈ Z', ∀ x, cen N F z * x ∈ V ↔ x ∈ V) (z : (Z2 p)ˣ) (k : GL (Fin N) K) :
    (((χ⁻¹) z : ℂ_[p]ˣ) : ℂ_[p]) • isotypicSum F N Z' χ V (cen N F z * k) = isotypicSum F N Z' χ V k := by
  classical
  let _ : Fintype ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) := Fintype.ofFinite _
  have key : ∀ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * (cen N F z * k) ∈ V then (1:ℂ_[p]) else 0) =
      (χ z : ℂ_[p]) * (((χ (Quotient.out (c * (z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)))))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out (c * (z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)))) * k ∈ V then 1 else 0)) := by
    intro c
    obtain ⟨ζ, hζ, e⟩ : ∃ ζ ∈ (Z' : Subgroup (Z2 p)ˣ), Quotient.out (c * (z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))) = Quotient.out c * z * ζ := by
      refine ⟨(Quotient.out c * z)⁻¹ * Quotient.out (c * (z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))), ?_, by group⟩
      rw [← QuotientGroup.eq]
      simp
    have hχζ : χ ζ = 1 := hZ' hζ
    have hV' : (cen N F (Quotient.out c * z * ζ) * k ∈ V) ↔ (cen N F (Quotient.out c) * (cen N F z * k) ∈ V) := by
      rw [mul_comm (Quotient.out c * z) ζ, map_mul, mul_assoc, hVZ ζ hζ, map_mul, mul_assoc]
    rw [e, hV', map_mul, map_mul, hχζ, mul_one]
    split_ifs
    · simp only [mul_one]
      rw [_root_.mul_inv_rev, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
    · simp
  simp only [isotypicSum, smul_smul, finsum_eq_sum_of_fintype]
  congr 1
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.mul_sum, ← mul_assoc]
  rw [show (∑ i : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out (i * (z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)))))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out (i * (z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)))) * k ∈ V then (1:ℂ_[p]) else 0))
      = ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * k ∈ V then (1:ℂ_[p]) else 0) from
    Fintype.sum_equiv (Equiv.mulRight (z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))) _ _ (fun _ => rfl)]
  rw [MonoidHom.inv_apply, Units.inv_mul, one_mul]

end

end ArtinAllFieldsProofs.TranslateIndicatorValues
