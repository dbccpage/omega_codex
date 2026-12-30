import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.GenusOneRelation.CrossedMapLift

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions MonoidAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
  [T2Space Φ] [TotallyDisconnectedSpace Φ] {x : Fin 2 → (⊤ : Subgroup Φ)}

theorem unitriangularCoord_generatorCommutator_eq_one {ε₁ : Fin 2 → Φ → ZMod p} {ε₂ : Fin 2 → Fin 2 → Φ → ZMod p}
    (h1 : IsDualCharacterFamily p 2 x ε₁) (h2 : IsUnitriangularCoordFamily p 2 x ε₁ ε₂) : ε₂ 0 1 (generatorCommutator₂ x) = 1 := by
  have m2 := (h2 0 1).2.1
  have ha0 : ε₁ 0 (x 0 : Φ) = 1 := by simpa using (h1 0).2.2 0
  have ha1 : ε₁ 1 (x 0 : Φ) = 0 := by simpa using (h1 1).2.2 0
  have hb0 : ε₁ 0 (x 1 : Φ) = 0 := by simpa using (h1 0).2.2 1
  have hb1 : ε₁ 1 (x 1 : Φ) = 1 := by simpa using (h1 1).2.2 1
  have hi : ∀ i g, ε₁ i g⁻¹ = - ε₁ i g := fun i g => additive_zmod_map_inv₂ p (h1 i).2.1 g
  have e2a : ε₂ 0 1 (x 0 : Φ) = 0 := (h2 0 1).2.2 0
  have e2b : ε₂ 0 1 (x 1 : Φ) = 0 := (h2 0 1).2.2 1
  have e1 : ε₂ 0 1 1 = 0 := by
    have h := m2 1 1
    rw [one_mul, additive_zmod_map_one p (h1 0).2.1, zero_mul, add_zero] at h
    linear_combination -h
  have einv : ∀ g, ε₂ 0 1 g⁻¹ = -ε₂ 0 1 g - ε₁ 0 g * ε₁ 1 g⁻¹ := by
    intro g
    have h := m2 g g⁻¹
    rw [mul_inv_cancel, e1] at h
    linear_combination -h
  show ε₂ 0 1 ((x 0 : Φ) * x 1 * (x 0 : Φ)⁻¹ * (x 1 : Φ)⁻¹) = 1
  simp only [m2, (h1 0).2.1, (h1 1).2.1, einv, hi, ha0, ha1, hb0, hb1, e2a, e2b]
  ring

theorem isDualityClassAtLevel_commutatorClosure (hP : ProP p Φ) (hx : FreeSys p ⊤ 2 x) {ε₁ : Fin 2 → Φ → ZMod p}
    {ε₂ : Fin 2 → Fin 2 → Φ → ZMod p} (h1 : IsDualCharacterFamily p 2 x ε₁) (h2 : IsUnitriangularCoordFamily p 2 x ε₁ ε₂)
    (U : Subgroup Φ) [U.Normal] (hU : IsOpen (U : Set Φ))
    (hRU : (Subgroup.normalClosure {generatorCommutator₂ x}).topologicalClosure ≤ U) :
    HasPoincareDualityClassAtLevel p (Subgroup.normalClosure {generatorCommutator₂ x}).topologicalClosure (ε₂ 0 1) U := by
  classical
  have hρR : generatorCommutator₂ x ∈ (Subgroup.normalClosure {generatorCommutator₂ x}).topologicalClosure :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
  have hρU : generatorCommutator₂ x ∈ U := hRU hρR
  have hε : ∀ i g h, ε₁ i (g * h) = ε₁ i g + ε₁ i h := fun i => (h1 i).2.1
  have ha0 : ε₁ 0 (x 0 : Φ) = 1 := by simpa using (h1 0).2.2 0
  obtain ⟨m, hm⟩ := hP U hU inferInstance
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hPc : IsPGroup p (Multiplicative (ZMod (p ^ (m + 1)))) :=
    IsPGroup.of_card (n := m + 1) (Nat.card_zmod _)
  obtain ⟨t, htm, htl, htv⟩ :=
    exists_locallyConstant_hom_of_freeSystem p hx hPc ![Multiplicative.ofAdd (1 : ZMod (p ^ (m + 1))), 1]
  let T : Φ →* Multiplicative (ZMod (p ^ (m + 1))) := MonoidHom.mk' t htm
  have hT0 : T (x 0 : Φ) = Multiplicative.ofAdd 1 := by simpa [T] using htv 0
  have hTo : IsOpen (T.ker : Set Φ) := by
    have e : (T.ker : Set Φ) = t ⁻¹' {1} := by ext g; simp [T]
    rw [e]; exact htl _
  haveI := additiveCommonKernel_normal p ε₁ hε
  have hKo := isOpen_additiveCommonKernel p ε₁ hε fun i => (h1 i).1
  let V : Subgroup Φ := U ⊓ (T.ker ⊓ additiveCommonKernel p ε₁ hε)
  have hVU : V ≤ U := inf_le_left
  have hVo : IsOpen (V : Set Φ) := hU.inter (hTo.inter hKo)
  have hK : ∀ l, ∀ v ∈ V, ε₁ l v = 0 := fun l v hv => (mem_additiveCommonKernel p ε₁ hε v).1 hv.2.2 l
  have hρV : generatorCommutator₂ x ∈ V := by
    refine ⟨hρU, ?_, (mem_additiveCommonKernel p ε₁ hε _).2 fun i => ?_⟩
    · change T (generatorCommutator₂ x) = 1
      simp only [generatorCommutator₂, map_mul, map_inv]
      rw [mul_right_comm (T (x 0 : Φ)) (T (x 1 : Φ)), mul_inv_cancel, one_mul, mul_inv_cancel]
    · simp only [generatorCommutator₂, hε, additive_zmod_map_inv₂ p (hε i)]
      ring
  let u : Φ := (x 0 : Φ) ^ (p ^ m)
  have hu : u ∈ U := by
    show (x 0 : Φ) ^ (p ^ m) ∈ U
    rw [← hm]; exact Subgroup.pow_index_mem U _
  have hu' : u ∉ V := by
    intro hv
    have hk : T u = 1 := MonoidHom.mem_ker.1 hv.2.1
    have h3 : T u = Multiplicative.ofAdd (((p ^ m : ℕ) : ZMod (p ^ (m + 1)))) := by
      simp only [u, map_pow, hT0]
      rw [← ofAdd_nsmul, nsmul_one]
    have h4 : ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) = 0 := by
      have := congrArg Multiplicative.toAdd (h3.symm.trans hk)
      simpa using this
    rw [ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt] at h4
    omega
  obtain ⟨ddV, hV1, hV2, hV3⟩ := universalCrossedHomsExist_holds p Φ 2 x V hP hx hVo
  obtain ⟨ddU, hU1, hU2, hU3⟩ := universalCrossedHomsExist_holds p Φ 2 x U hP hx hU
  have hde := universalCrossedHomAugmentation_holds p Φ 2 x V ε₁ ε₂ ddV hP hx hVo h1 h2 hK hV1 hV2
  have hlift : ∀ r ∈ (Subgroup.normalClosure {generatorCommutator₂ x}).topologicalClosure,
      r ∈ V ∧ ∃ a, liftsCrossedPair p x V ddV r a := fun r hr => exists_liftsCrossedPair_of_mem_commutatorClosure p hV1 hV2 hVo hρV hr
  have hd1 : coeffWeightedSum p V (quotientOutFun p V (ε₁ 0)) (bar p V (x 0 : Φ) - 1) = 1 := by
    rw [← pi_dHom_apply, map_sub, pi_dHom_apply, pi_dHom_apply, bar, pi_delta_single,
      pi_eps_mk V (ε₁ 0) (hε 0) (hK 0), MonoidAlgebra.one_def, ← QuotientGroup.mk_one,
      pi_delta_single, pi_eps_mk V (ε₁ 0) (hε 0) (hK 0), additive_zmod_map_one p (hε 0), ha0]
    ring
  have haug : ∀ r, ∀ a, liftsCrossedPair p x V ddV r a → aug p V a = ε₂ 0 1 r := by
    intro r a ha
    have e := (hde 1 r).2 0
    rw [ha.2, pi_delta_mul V (quotientOutFun p V (ε₁ 0)) (pi_eps_mul V (ε₁ 0) (hε 0) (hK 0)), hd1,
      map_sub, aug_bar, map_one, sub_self, mul_zero, zero_add, mul_one] at e
    exact e
  let β : Φ → QuotientGroupAlgebra p U := fun g =>
    if hg : ∃ a, liftsCrossedPair p x V ddV g a then quotientAlgebraTransition p V U hVU (Classical.choose hg) else 0
  have hβ : ∀ r a, liftsCrossedPair p x V ddV r a → β r = quotientAlgebraTransition p V U hVU a := by
    intro r a ha
    have hg : ∃ a, liftsCrossedPair p x V ddV r a := ⟨a, ha⟩
    show (if hg : ∃ a, liftsCrossedPair p x V ddV r a then quotientAlgebraTransition p V U hVU (Classical.choose hg)
      else 0) = _
    rw [dif_pos hg]
    exact quotientAlgebraTransition_eq_of_liftsCrossedPair p hP hx V U hVU hVo hU hρV u hu hu' ddV hV3 (Classical.choose_spec hg) ha
  have hcU := monoidAlgebra_mul_comm_of_mul_comm p (quotient_mul_comm_of_commutator_mem p hP hx U hU hρU)
  have hdd : ∀ j r, quotientAlgebraTransition p V U hVU (ddV j r) = ddU j r :=
    map_universalCrossed_eq p hP hx V U hVU hU ddV ddU hV1 hV2 hU1 hU2
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · intro r hr r' hr'
    obtain ⟨hrV, a, ha⟩ := hlift r hr
    obtain ⟨-, a', ha'⟩ := hlift r' hr'
    have hl : liftsCrossedPair p x V ddV (r * r') (a + a') :=
      ⟨by rw [crossed_mul_of_mem p (hV1 0) hrV, ha.1, ha'.1, add_mul],
        by rw [crossed_mul_of_mem p (hV1 1) hrV, ha.2, ha'.2, add_mul]⟩
    rw [hβ _ _ hl, hβ _ _ ha, hβ _ _ ha', map_add]
  · intro g r hr
    obtain ⟨hrV, a, ha⟩ := hlift r hr
    have hl : liftsCrossedPair p x V ddV (g * r * g⁻¹) (bar p V g * a) :=
      ⟨by rw [crossed_conj_of_mem p (hV1 0) hrV, ha.1, mul_assoc],
        by rw [crossed_conj_of_mem p (hV1 1) hrV, ha.2, mul_assoc]⟩
    rw [hβ _ _ hl, hβ _ _ ha, map_mul, pi_bar]
  · intro r hr
    obtain ⟨-, a, ha⟩ := hlift r hr
    rw [hβ _ _ ha, aug_quotientAlgebraTransition, haug r a ha]
  · intro g
    refine ⟨(fun h => ddU 1 h * ddU 0 g) + (fun h => ddU 0 h * -(ddU 1 g)),
      pi_crossed_add U (crossed_mul_right p (hU1 1) _) (crossed_mul_right p (hU1 0) _), fun r hr => ?_⟩
    obtain ⟨-, a, ha⟩ := hlift r hr
    have e0 : ddU 0 r = quotientAlgebraTransition p V U hVU a * (1 - bar p U (x 1 : Φ)) := by
      rw [← hdd, ha.1, map_mul, map_sub, map_one, pi_bar]
    have e1 : ddU 1 r = quotientAlgebraTransition p V U hVU a * (bar p U (x 0 : Φ) - 1) := by
      rw [← hdd, ha.2, map_mul, map_sub, map_one, pi_bar]
    have eg := hU3 _ (crossed_bar_sub_one p U hU) g
    simp only [Fin.sum_univ_two] at eg
    show ddU 1 r * ddU 0 g + ddU 0 r * -(ddU 1 g) = β r * (bar p U g - 1)
    rw [hβ _ _ ha, e0, e1, eg, hcU (ddU 0 g), hcU (ddU 1 g)]
    noncomm_ring
end

theorem commutatorClosureDualityInstance_holds : CommutatorPoincareDualityInstance p := by
  intro Φ _ _ _ _ _ _ x hP hx
  obtain ⟨ε₁, ε₂, h1, h2⟩ := freeSystemCharactersExist_holds₂ p Φ 2 x hP hx
  refine ⟨ε₂ 0 1, ?_, fun U _ hU hRU => isDualityClassAtLevel_commutatorClosure p hP hx h1 h2 U hU hRU⟩
  have h := unitriangularCoord_generatorCommutator_eq_one p h1 h2
  unfold generatorCommutator₂ at h
  rw [h]
  exact one_ne_zero

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
