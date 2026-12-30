import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.CharacterFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightSum.Main

namespace AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights Multiplicative
noncomputable section
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

def isUniversalCuspDistribution (ρ : H0 →* MulAut F) {n : ℕ} (e : Fin n → Multiplicative ℤ_[p] →* F) (κ : Fin n → Dist p ℤ_[p]) : Prop :=
  ∀ V M : Subgroup F, IsOpen (V : Set F) → IsOpen (M : Set F) → M.Normal → M ≤ V →
      ∀ ψ : V →* ℂ_[p]ˣ, (∀ m : V, (m : F) ∈ M → ψ m = 1) → ∀ Th, ThSpec p ρ M Th →
      ∀ h : Fin n → LocallyConstant ℤ_[p] ℂ_[p],
        (∀ c a, h c a = ∑ᶠ q : F ⧸ V,
          if hv : (Quotient.out q)⁻¹ * e c (ofAdd a) * Quotient.out q ∈ V then
            (((ψ ⟨_, hv⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1 else 0) →
        pj p M V ψ Th 1 = pj p M V 1 Th 1 + ∑ c, κ c (h c)

theorem exists_hasCohomologyWeights {ρ : H0 →* MulAut F} {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hyp : MarkedGaloisHypotheses p H0 F ρ α β x)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ) :
    ∃ (r : ℕ) (ks : Fin r → ℤ), HasCohomologyWeights p ρ V ψ r ks := by
  obtain ⟨-, -, -, -, -, H, h1, h2, h3, -⟩ := exists_open_preservesSubgroupChar₂ ρ hyp V hV ψ hψ
  exact AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix.exists_hasCohomologyWeights₂ p H0 F ρ hyp.1 V hV ψ hψ ⟨H, h1, h2, h3⟩

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem isPPowerOrderChar_one₃ (V : Subgroup F) : IsPPowerOrderChar p V 1 := ⟨IsLocallyConstant.const _, 0, fun v => by simp⟩

theorem sum_weights_sub_eq_sum_cuspCharacterFunction {ρ : H0 →* MulAut F} {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hyp : MarkedGaloisHypotheses p H0 F ρ α β x)
    {e : Fin n → Multiplicative ℤ_[p] →* F} (he : ∀ c, Continuous (e c)) {κ : Fin n → Dist p ℤ_[p]}
    (hκ : isUniversalCuspDistribution ρ e κ) {V : Subgroup F} (hV : IsOpen (V : Set F)) {n' : ℕ} (c : Fin n' → Fin n)
    (t : Fin n' → F) (k : Fin n' → ℕ) (hb : Function.Bijective (cuspCosetMap V e c t k))
    (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ)
    {r r1 : ℕ} {ks : Fin r → ℤ} {ks1 : Fin r1 → ℤ} (hW : HasCohomologyWeights p ρ V ψ r ks)
    (hW1 : HasCohomologyWeights p ρ V 1 r1 ks1) :
    ((∑ i, ks i - ∑ i, ks1 i : ℤ) : ℂ_[p]) = ∑ d, κ (c d) ((p ^ k d) • cuspCharacterFunction V ψ (e (c d)) (t d)) := by
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have := Fintype.ofFinite (F ⧸ V)
  rw [sum_weights_sub_eq_sum_distributions ρ hyp e κ hκ V hV ψ hψ hW hW1
    (fun c0 => ∑ d, if c d = c0 then (p ^ k d) • cuspCharacterFunction V ψ (e (c d)) (t d) else 0) ?_]
  · simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single (c d) (fun b _ hb => by rw [if_neg hb.symm, map_zero]) (by simp), if_pos rfl]
  intro c0 a
  let G : Fin n × (F ⧸ V) → ℂ_[p] := fun s =>
    if s.1 = c0 then charInvSubOneExtend V ψ ((Quotient.out s.2)⁻¹ * e s.1 (ofAdd a) * Quotient.out s.2) else 0
  have e1 := Fintype.sum_bijective _ hb (fun s => G (cuspCosetMap V e c t k s)) G fun _ => rfl
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c0 (fun b _ hb => by simp [G, hb]) (by simp),
    Fintype.sum_sigma] at e1
  rw [finsum_eq_sum_of_fintype]
  refine Eq.trans ?_ (e1.trans (Finset.sum_congr rfl fun q _ => by simp only [G, if_true]; rfl))
  rw [← LocallyConstant.evalRingHom_apply, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [LocallyConstant.evalRingHom_apply]
  have e2 : ∀ j : Fin (p ^ k d), G (cuspCosetMap V e c t k ⟨d, j⟩) =
      if c d = c0 then cuspCharacterFunction V ψ (e (c d)) (t d) a else 0 := fun j => by
    simp only [G, cuspCosetMap]
    rw [charInvSubOneExtend_conj_out hV hψ.1, cuspCharacterFunction_apply hV hψ.1 (he _)]
    congr 2
    have := (Commute.all (ofAdd a) (ofAdd ((j : ℕ) : ℤ_[p]))).map (e (c d))
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_assoc, ← mul_assoc (e (c d) (ofAdd a)), this.eq]
    group
  simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  split_ifs
  · rfl
  · simp

theorem weightFunctionRelations_cuspDistribution {ρ : H0 →* MulAut F} {n : ℕ} {α β : Fin 0 → F} {x : Fin n → F} (hyp : MarkedGaloisHypotheses p H0 F ρ α β x)
    (hW01 : OnlyWeightsZeroOne p ρ) {e : Fin n → Multiplicative ℤ_[p] →* F} (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (ofAdd 1) = x c) {κ : Fin n → Dist p ℤ_[p]} (hκ : isUniversalCuspDistribution ρ e κ) (a : Fin n) :
    weightFunctionRelations fun ξ => κ a (invPowSubOne ξ) := by
  have hT : IsOpen ((⊤ : Subgroup F) : Set F) := isOpen_univ
  refine weightFunctionRelations_of_cusp_sums (by have := hyp.2.1.2.1; omega) (fun c ξ => κ c (invPowSubOne ξ))
    (fun d => by rw [invPowSubOne_one, map_zero]) (fun z hz h1 ⟨d0, hd0⟩ => ?_) a
  obtain ⟨χ, hlc, ⟨m, hm⟩, hχ⟩ := exists_character_with_cusp_values hyp.2.1 z hz h1
  set ψ := χ.comp (⊤ : Subgroup F).subtype with hψd
  have hψ : IsPPowerOrderChar p ⊤ ψ := ⟨hlc.comp_continuous continuous_subtype_val, m, fun v => hm _⟩
  have hψx : ∀ c, (ψ ⟨x c, Subgroup.mem_top _⟩ : ℂ_[p]) = z c := hχ
  obtain ⟨r, ks, hW⟩ := exists_hasCohomologyWeights hyp ⊤ hT ψ hψ
  obtain ⟨r1, ks1, hW1⟩ := exists_hasCohomologyWeights hyp ⊤ hT 1 (isPPowerOrderChar_one₃ ⊤)
  have h0 := (AbsoluteGrothendieck.CrossedProductTowers.WeightSum₂.sum_weights_bounds hyp hW01 1 (isPPowerOrderChar_one₃ ⊤) hW1).1 rfl
  have h2 := (AbsoluteGrothendieck.CrossedProductTowers.WeightSum₂.sum_weights_bounds hyp hW01 ψ hψ hW).2 (fun h => hd0 (by rw [← hψx, h]; rfl))
  refine ⟨∑ i, ks i, ?_, fun s hs => ⟨le_trans ?_ h2.1, h2.2⟩⟩
  · rw [← h0]
    refine (sum_weights_sub_eq_sum_distributions ρ hyp e κ hκ ⊤ hT ψ hψ hW hW1 (fun c => invPowSubOne (z c)) fun c b => ?_).symm
    have : Subsingleton (F ⧸ (⊤ : Subgroup F)) := QuotientGroup.subsingleton_quotient_top
    let _ : Unique (F ⧸ (⊤ : Subgroup F)) := ⟨⟨((1 : F) : F ⧸ (⊤ : Subgroup F))⟩, fun _ => Subsingleton.elim _ _⟩
    have e1 : invPowSubOne (z c) = cuspCharacterFunction ⊤ ψ (e c) 1 := locallyConstant_ext_natCast fun j => by
      rw [invPowSubOne_natCast (hz c), cuspCharacterFunction_apply hT hψ.1 (he c), charInvSubOneExtend, dif_pos (Subgroup.mem_top _),
        Units.val_inv_eq_inv_val, ← hχ, ← Units.val_pow_eq_pow_val, ← map_pow, ← he1, ← AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.map_ofAdd_natCast_mul]
      simp [hψd]
    rw [finsum_unique, e1, cuspCharacterFunction_apply hT hψ.1 (he c)]
    have := charInvSubOneExtend_conj_out hT hψ.1 1 (e c (ofAdd b))
    rw [inv_one, one_mul, mul_one] at this
    rw [inv_one, one_mul, mul_one, ← this]
    rfl
  · have h3 := Finset.card_le_card (show sᶜ ⊆ Finset.univ.filter fun c => ψ ⟨x c, Subgroup.mem_top _⟩ = 1 from
      fun d hd => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Units.ext ((hψx d).trans (hs d (Finset.mem_compl.1 hd))))
    have h4 := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at h4
    omega

end
end AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
