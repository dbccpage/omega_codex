import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.CoefficientSystems.DeterminantTwist
set_option autoImplicit false
open Matrix MeasureTheory NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z4setup
open ArtinGalois.Z ArtinSoluble

lemma two_card {K : Type} [Field K] [NumberField K] (s : Finset (K →+* ℂ))
    (h : ∀ σ, σ ∈ s ↔ (starRingEnd ℂ).comp σ ∉ s) : s.card * 2 = Module.finrank ℚ K := by
  have inv : Function.Involutive fun σ : K →+* ℂ => (starRingEnd ℂ).comp σ := fun σ => by ext x; simp
  have hc : sᶜ = s.image fun σ : K →+* ℂ => (starRingEnd ℂ).comp σ := by
    ext σ
    simp only [Finset.mem_compl, Finset.mem_image]
    constructor
    · intro hs
      exact ⟨_, by_contra fun hn => hs ((h σ).mpr hn), inv σ⟩
    · rintro ⟨τ, ht, rfl⟩
      exact (h τ).mp ht
  rw [← NumberField.Embeddings.card K ℂ, ← Finset.card_add_card_compl s, hc, Finset.card_image_of_injective _ inv.injective]
  ring

lemma exists_match {K : Type} [Field K] [NumberField K] {N : ℕ} (hN : 0 < N) {E : Type} [Fintype E] [DecidableEq E]
    (e : E ≃ (K →+* ℂ)) (Φ : Finset E)
    (hΦ : ∀ σ, σ ∈ Φ ↔ e.symm (NumberField.ComplexEmbedding.conjugate (e σ)) ∉ Φ)
    (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ) (hk : ∀ σ i, 1 ≤ 𝒱.wt i + k σ ↔ σ ∈ Φ)
    (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : ArtinSoluble.L.Op.IsNeat U) :
    ∃ (X : Setup K N) (eq : X.δ ≃ (E → 𝒱.d)), ArtinGalois.FundamentalChainEigenclass.Match X e Φ 𝒱 k U eq ∧ X.q' + X.q + 1 = Fintype.card X.ι := by
  let S : Finset (K →+* ℂ) := Φ.map e.toEmbedding
  have mS : ∀ σ, σ ∈ S ↔ e.symm σ ∈ Φ := fun σ => Finset.mem_map_equiv
  have typ : ∀ σ, σ ∈ S ↔ (starRingEnd ℂ).comp σ ∉ S := fun σ => by
    rw [mS, mS, hΦ, e.apply_symm_apply]
    rfl
  have hS : S.card = Module.finrank ℚ K / 2 := by rw [← two_card S typ, Nat.mul_div_cancel _ (by norm_num)]
  have hpos : 0 < S.card := by
    by_contra h
    have := two_card S typ
    have := (Module.finrank_pos : 0 < Module.finrank ℚ K)
    omega
  let q : ℕ := N.choose 2 * (Module.finrank ℚ K / 2)
  have hι : Fintype.card (S × Fin N × Fin N) = S.card * (N * N) := by simp
  have hq : q < S.card * (N * N) := by
    have h2 : N.choose 2 < N * N := by
      rw [Nat.choose_two_right]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hN one_pos) hN)
    calc q = S.card * N.choose 2 := by simp [q, hS, mul_comm]
      _ < S.card * (N * N) := Nat.mul_lt_mul_of_pos_left h2 hpos
  let q' : ℕ := S.card * (N * N) - 1 - q
  have hqq : q' + q + 1 = Fintype.card (S × Fin N × Fin N) := by rw [hι]; omega
  let X : Setup K N :=
    { pos := hN
      Φ := S
      typ := typ
      k := fun σ i => 𝒱.wt i + k (e.symm σ)
      anti := fun σ => 𝒱.anti.add_const _
      crit := fun σ i => by rw [mS]; exact hk _ i
      d := fun _ => nd 𝒱
      ξ := fun σ => dual (twF 𝒱 (𝒱.shift + k (e.symm σ)))
      hw := fun σ => ⟨twF 𝒱 (𝒱.shift + k (e.symm σ)), fun g => by simp [dual], by
        have e1 : (fun i : Fin N => 𝒱.wt i + k (e.symm σ) + (i.val : ℤ)) =
            fun i => (𝒱.hw i : ℤ) + (𝒱.shift + k (e.symm σ)) := funext fun i => by
          have := 𝒱.highestWeightEq i
          simp only [ArtinSoluble.L.Loc.Weight.shift]
          omega
        rw [e1]
        exact isHW_determinant_twist 𝒱 _⟩
      U := U
      opn := hU.isOpen
      cptU := hU.compact
      neat := hU.free
      q := q
      q' := q'
      b₀ := Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega)
      b₂ := Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega) }
  let eq : X.δ ≃ (E → 𝒱.d) := Equiv.arrowCongr e.symm (num 𝒱)
  refine ⟨X, eq, ⟨rfl, fun σ => ?_, fun σ i => ?_, rfl, fun g a b => ?_⟩, hqq⟩
  · simp [X, mS]
  · simp [X]
  · simp only [Setup.ρ, Bool.false_eq_true, if_false, Setup.tensorRepMatrix, of_apply]
    rw [← Equiv.prod_comp e]
    simp only [ArtinSoluble.L.Op.complexTwistedRep, ArtinSoluble.L.Loc.Weight.twist, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply,
      ArtinSoluble.L.Loc.Weight.tens, of_apply, smul_eq_mul, MonoidHom.finsetProd_apply, Units.coe_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hd : (g.val.map (e s)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero (e s)).mpr ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
    rw [dif_pos hd]
    have hg : GeneralLinearGroup.mkOfDetNeZero _ hd = GeneralLinearGroup.map (e s) g := Units.ext rfl
    rw [hg]
    show twF 𝒱 (𝒱.shift + k (e.symm (e s))) (GeneralLinearGroup.map (e s) g)⁻¹ (b (e s)) (a (e s)) = _
    rw [← map_inv, e.symm_apply_apply, detTwist_apply]
    simp [ArtinSoluble.L.Loc.Weight.rep, eq, Equiv.arrowCongr, GeneralLinearGroup.map, Units.val_zpow_eq_zpow_val]
    have hi : ((g.val)⁻¹.map (e s)).det = (e s g.val.det)⁻¹ := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀]
    have h0 : e s g.val.det ≠ 0 := (map_ne_zero (e s)).mpr ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
    rw [hi, zpow_add₀ (inv_ne_zero h0), _root_.inv_zpow, _root_.inv_zpow]
    ring

end ArtinGaloisProofs.z4setup

theorem ArtinGalois.FundamentalChainEigenclass.setupEx_holds : ArtinGalois.FundamentalChainEigenclass.SetupEx := by
  unfold ArtinGalois.FundamentalChainEigenclass.SetupEx
  intro K _ _ N hN E _ _ e Φ hΦ 𝒱 k hk U hU _
  exact ArtinGaloisProofs.z4setup.exists_match hN e Φ hΦ 𝒱 k hk U hU
