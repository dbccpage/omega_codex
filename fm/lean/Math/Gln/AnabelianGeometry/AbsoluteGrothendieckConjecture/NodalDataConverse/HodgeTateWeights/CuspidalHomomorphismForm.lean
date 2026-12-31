import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.HodgeTateWeights.MarkedGroupHomomorphisms

namespace AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)}
variable {F : Type} [Group F] [TopologicalSpace F]

variable (p) in
def ht_K (S : Set F) : Submodule ℂ_[p] ((⊤ : Subgroup F) → ℂ_[p]) where
  carrier := {φ | isContinuousHomToCp p ⊤ φ ∧ ∀ d ∈ S, φ (iso0_t d) = 0}
  add_mem' := fun {a b} ha hb => ⟨(ContinuousPadicComplexHoms p ⊤).add_mem ha.1 hb.1, fun d hd => by
    rw [Pi.add_apply, ha.2 d hd, hb.2 d hd, add_zero]⟩
  zero_mem' := ⟨(ContinuousPadicComplexHoms p ⊤).zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun c a ha => ⟨(ContinuousPadicComplexHoms p ⊤).smul_mem c ha.1, fun d hd => by
    rw [Pi.smul_apply, ha.2 d hd, smul_zero]⟩

variable (p) in
def ht_B {g : ℕ} (α β : Fin g → F) :
    ((⊤ : Subgroup F) → ℂ_[p]) →ₗ[ℂ_[p]] ((⊤ : Subgroup F) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
  LinearMap.mk₂ ℂ_[p] (intersectionFormCp p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)))
    (fun a a' b => by
      simp only [intersectionFormCp, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c a b => by
      simp only [intersectionFormCp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun a b b' => by
      simp only [intersectionFormCp, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c a b => by
      simp only [intersectionFormCp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g m : ℕ}
  {α β : Fin g → F} {x : Fin (m + 1) → F} {ρ : H0 →* MulAut F}

theorem ht_form (hM : MarkSys p α β x) (hK : Marked p ρ x) (σ : H0) :
    ∀ ψ ∈ ht_K p (Set.range fun c : Fin m => x c.succ), ∀ ψ' ∈ ht_K p (Set.range fun c : Fin m => x c.succ),
      ht_B p α β (ht_tw ρ σ ψ) (ht_tw ρ σ ψ') =
        cyclotomicCharPow p σ 1 * ((σ : padicInertiaSubgroup p)⁻¹ • ht_B p α β ψ ψ') := by
  classical
  intro ψ hψ ψ' hψ'
  have hc : ∀ c : Fin m, ψ (iso0_t (x c.succ)) = 0 := fun c => hψ.2 _ ⟨c, rfl⟩
  have hc' : ∀ c : Fin m, ψ' (iso0_t (x c.succ)) = 0 := fun c => hψ'.2 _ ⟨c, rfl⟩
  obtain ⟨π, hπ, hπc, hrep⟩ := exists_dual_homs_killing_cusps p hM
  choose e he he1 hex using hK
  set a : Fin g → (⊤ : Subgroup F) := fun j => iso0_t (α j) with ha
  set b : Fin g → (⊤ : Subgroup F) := fun j => iso0_t (β j) with hb
  set T : ((⊤ : Subgroup F) → ℂ_[p]) → (⊤ : Subgroup F) → ℂ_[p] :=
    fun f u => f (iso0_t (ρ σ (u : F))) with hT
  have hrel : ∀ j j', om p a b (fun z => π j (ρ σ z)) (fun z => π j' (ρ σ z)) =
      inertiaCyclotomicCharVal p σ * om p a b (π j) (π j') := fun j j' =>
    iso0_heis p hM (hπ j) (hπ j') (hπc j) (hπc j') e he he1 (ρ σ).toMonoidHom (inertiaCyclotomicCharVal p σ)
      (fun c => hex c σ)
  have hTotalTermRep : ∀ (f : (⊤ : Subgroup F) → ℂ_[p]), isContinuousHomToCp p ⊤ f →
      (∀ c : Fin m, f (iso0_t (x c.succ)) = 0) → ∀ u, T f u =
      ∑ j, f (iso0_gen α β x (.inl j)) * (rankOneBaseCp p).ι (π j (ρ σ (u : F))) := fun f hf hfc u =>
    hrep f hf hfc _
  have E1 : intersectionFormCp p a b (T ψ) (T ψ') = cyclotomicCharPow p σ 1 * intersectionFormCp p a b ψ ψ' := by
    rw [intersectionFormCp_sum_left p a b (T ψ) (T ψ') _ _ (hTotalTermRep ψ hψ.1 hc),
      intersectionFormCp_sum_left p a b ψ ψ' _ _ (hrep ψ hψ.1 hc), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intersectionFormCp_sum_right p a b _ (T ψ') _ _ (hTotalTermRep ψ' hψ'.1 hc'),
      intersectionFormCp_sum_right p a b _ ψ' _ _ (hrep ψ' hψ'.1 hc'), Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have hio : intersectionFormCp p a b (fun u => (rankOneBaseCp p).ι (π j (ρ σ (u : F))))
        (fun u => (rankOneBaseCp p).ι (π j' (ρ σ (u : F)))) =
        (rankOneBaseCp p).ι (om p a b (fun z => π j (ρ σ z)) (fun z => π j' (ρ σ z))) :=
      intersectionFormCp_coe p a b (fun z => π j (ρ σ z)) (fun z => π j' (ρ σ z))
    rw [hio, intersectionFormCp_coe, hrel, map_mul]
    simp only [cyclotomicCharPow, zpow_one]
    ring
  have E2 : intersectionFormCp p a b (ht_tw ρ σ ψ) (ht_tw ρ σ ψ') =
      (σ : padicInertiaSubgroup p)⁻¹ • intersectionFormCp p a b (T ψ) (T ψ') := by
    unfold intersectionFormCp
    rw [padicInertia_smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inertia_smul_sub_Cp, padicInertia_smul_mul, padicInertia_smul_mul]
    rfl
  change intersectionFormCp p a b _ _ = _ * (_ • intersectionFormCp p a b _ _)
  rw [E2, E1, padicInertia_smul_mul, ht_fix]

theorem ht_nondeg (hM : MarkSys p α β x) :
    ∀ φ ∈ ht_K p (Set.range fun c : Fin m => x c.succ),
      (∀ ψ ∈ ht_K p (Set.range fun c : Fin m => x c.succ), ht_B p α β φ ψ = 0) → φ = 0 := by
  classical
  intro φ hφ h0
  obtain ⟨π, hπ, hπe, -⟩ := exists_dual_homs p (iso0_mmgen p hM)
  have hom : ∀ j : Fin g ⊕ Fin g, intersectionFormCp p (fun j => iso0_t (α j)) (fun j => iso0_t (β j)) φ
      (fun u => (rankOneBaseCp p).ι (π (.inl j) u)) = 0 := fun j => by
    refine h0 (fun u => (rankOneBaseCp p).ι (π (.inl j) u)) ⟨u0_h2_isHomC p (hπ (.inl j)), ?_⟩
    rintro _ ⟨b, rfl⟩
    have h2 := hπe (.inl j) (.inr b)
    rw [if_neg (by simp)] at h2
    have h3 : π (.inl j) (iso0_t (x b.succ) : (⊤ : Subgroup F)) = 0 := h2
    simp only [h3, map_zero]
  have ha : ∀ (j : Fin g ⊕ Fin g) (i : Fin g), π (.inl j) (iso0_t (α i) : (⊤ : Subgroup F)) =
      if (Sum.inl (Sum.inl i) : (Fin g ⊕ Fin g) ⊕ Fin m) = .inl j then 1 else 0 :=
    fun j i => hπe (.inl j) (.inl (.inl i))
  have hb : ∀ (j : Fin g ⊕ Fin g) (i : Fin g), π (.inl j) (iso0_t (β i) : (⊤ : Subgroup F)) =
      if (Sum.inl (Sum.inr i) : (Fin g ⊕ Fin g) ⊕ Fin m) = .inl j then 1 else 0 :=
    fun j i => hπe (.inl j) (.inl (.inr i))
  refine markSys_hom_eq_zero_of_generators p hM hφ.1 ?_
  rintro ((i | i) | b)
  · have h := hom (.inr i)
    simp only [intersectionFormCp, ha, hb] at h
    simpa [apply_ite, iso0_gen] using h
  · have h := hom (.inl i)
    simp only [intersectionFormCp, ha, hb] at h
    simpa [apply_ite, iso0_gen] using h
  · exact hφ.2 _ ⟨b, rfl⟩

theorem ht_cusp {n : ℕ} {x : Fin n → F} (hK : Marked p ρ x) {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : isContinuousHomToCp p ⊤ φ) (σ : H0) (c : Fin n) :
    ht_tw ρ σ φ (iso0_t (x c)) = cyclotomicCharPow p σ 1 * ((σ : padicInertiaSubgroup p)⁻¹ • φ (iso0_t (x c))) := by
  have h := AbsoluteGrothendieck.CurveSurfaceGroup.wt_w_cusp hK hφ σ c
  change (σ : padicInertiaSubgroup p)⁻¹ • φ (iso0_t (ρ σ (x c))) = _
  rw [h, padicInertia_smul_mul, ht_fix]

end
end AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
