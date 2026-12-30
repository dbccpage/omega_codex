import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.CharacterKillsTorsion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.CharacterLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.PadicDivision
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
  [T2Space Φ] [TotallyDisconnectedSpace Φ]

omit [T2Space Φ] [TotallyDisconnectedSpace Φ] in
theorem family_const_mul (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (hT : IsCofinalOpenNormalTower R U) (β : ℕ → Φ → ℤ_[p])
    (hβ : Fam R U β) (c : ℤ_[p]) : Fam R U fun i r => c * β i r := by
  refine ⟨fun i => ⟨⟨continuousOn_const.mul (hβ.1 i).1.1, fun r hr s hs => ?_⟩,
    fun u hu r hr => ?_⟩, fun i r hr => ?_⟩
  · simp only [(hβ.1 i).1.2 r hr s hs, mul_add]
  · simp only [(hβ.1 i).2 u hu r hr]
  · have := finite_quotient_subgroupOf_of_isOpen (U i) (U (i + 1)) (hT.2.2.2.1 (i + 1)).2.1
    beta_reduce
    rw [hβ.2 i r hr]
    exact (corestriction_map (U i) (U (i + 1)) (AddMonoidHom.mulLeft c) (β (i + 1)) r).symm

omit [T2Space Φ] [TotallyDisconnectedSpace Φ] in
theorem family_eq_corestriction_add (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (hT : IsCofinalOpenNormalTower R U) (β : ℕ → Φ → ℤ_[p])
    (hβ : Fam R U β) (i : ℕ) : ∀ k : ℕ, ∀ r ∈ R, β i r = cor (U i) (U (i + 1 + k)) (β (i + 1 + k)) r := by
  have hanti : Antitone U := antitone_nat_of_succ_le fun j => (hT.2.2.2.1 j).2.2.1
  intro k
  induction k with
  | zero => exact hβ.2 i
  | succ k ih =>
    intro r hr
    have := finite_quotient_subgroupOf_of_isOpen (U i) (U (i + 1 + k)) (hT.2.2.2.1 _).2.1
    have := finite_quotient_subgroupOf_of_isOpen (U (i + 1 + k)) (U (i + 1 + k + 1)) (hT.2.2.2.1 _).2.1
    rw [ih r hr]
    refine (corestriction_congr _ _ fun v _ => hβ.2 _ _ (inv_mul_mul_mem_of_normal hT.1 hr v)).trans ?_
    exact (corestriction_trans hT.1 (hanti (by omega)) (hanti (by omega)) (hβ.1 _).2 hr).symm

theorem family_extends_of_prime_mul_extends (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (hP : ProP p Φ)
    (hF : IsFreeProP p (⊤ : Subgroup Φ)) (hT : IsCofinalOpenNormalTower R U) (β : ℕ → Φ → ℤ_[p]) (hβ : Fam R U β)
    (hpβ : ∀ i, Ext R (U i) fun r => (p : ℤ_[p]) * β i r) : ∀ i, Ext R (U i) (β i) := by
  intro i
  have hanti : Antitone U := antitone_nat_of_succ_le fun j => (hT.2.2.2.1 j).2.2.1
  have hUn : ∀ j, (U j).Normal := fun j => (hT.2.2.2.1 j).1
  have hUo : ∀ j, IsOpen (U j : Set Φ) := fun j => (hT.2.2.2.1 j).2.1
  have hRU : ∀ j, R ≤ U j := fun j => (hT.2.2.2.1 j).2.2.2
  have hfin : ∀ j, Finite (U i ⧸ (U j).subgroupOf (U i)) := fun j => finite_quotient_subgroupOf_of_isOpen _ _ (hUo j)
  obtain ⟨n, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Φ hP hF (U i) (hUo i)
  choose χ hχ hχR using hpβ
  have red : ∀ (V : Subgroup Φ) (f : Φ → ℤ_[p]), IsContinuousHomOn V f → IsContinuousHomOn V fun y => PadicInt.toZMod (f y) :=
    fun V f hf => ⟨(continuous_padicInt_toZMod p).comp_continuousOn hf.1, fun y hy z hz => by
      simp only [hf.2 y hy z hz, map_add]⟩
  let ψ : ℕ → Φ → ℤ_[p] := fun k => subgroupTransfer (U (i + 1 + k)) (U i) (χ (i + 1 + k))
  have hψ : ∀ k, IsContinuousHomOn (U i) (ψ k) := fun k => transfer_hom_of_isOpen _ _ (hUo _) (hχ _)
  have hψR : ∀ k, ∀ r ∈ R, ψ k r = (p : ℤ_[p]) * β i r := fun k r hr => by
    refine (transfer_eq_corestriction _ _ (hanti (by omega)) _ (hRU _ hr)).trans ?_
    refine (corestriction_congr _ _ (β' := fun y => (p : ℤ_[p]) * β (i + 1 + k) y) fun v _ =>
      hχR _ _ (inv_mul_mul_mem_of_normal hT.1 hr v)).trans ?_
    exact (family_eq_corestriction_add p R U hT _ (family_const_mul p R U hT β hβ p) i k r hr).symm
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber fun (k : ℕ) (m : Fin n) =>
    PadicInt.toZMod (ψ k (a m))
  have hv' := Set.infinite_coe_iff.1 hv
  obtain ⟨k0, hk0⟩ := hv'.nonempty
  have h0 : ∀ z : ℤ_[p], PadicInt.toZMod ((p : ℤ_[p]) * z) = 0 := fun z => by simp
  obtain ⟨l, hl, hlR, hle⟩ := exists_padicInt_lift_of_kills_torsion p R (U i) (hUo i) (hRU i) ha _ (red _ _ (hψ k0))
    (fun r hr => by rw [hψR k0 r hr, h0])
    (character_kills_torsion_of_transfer p R (U i) hT.1 (hUo i) (hRU i) ha _ fun O hO hRO => by
      obtain ⟨j, hj⟩ := hT.2.2.2.2 O hO hRO
      obtain ⟨k, hk, hjk⟩ := hv'.exists_gt j
      refine ⟨U (i + 1 + k), hUn _, hUo _, hRU _, (hanti (by omega)).trans hj, _,
        red _ _ (hχ (i + 1 + k)), fun r hr => by rw [hχR _ r hr, h0], fun g hg => ?_⟩
      refine (hom_zmod_eq_of_eq_on_freeSys p (U i) ha p ⟨1, (pow_one p).symm⟩ (red _ _ (hψ k0)) (red _ _ (hψ k))
        (fun m => congrFun (hk0.trans hk.symm) m) g hg).trans ?_
      exact (transfer_map₂ _ _ (PadicInt.toZMod (p := p)).toAddMonoidHom _ hg).symm)
  have hd : ∀ y ∈ U i, ∃ z, ψ k0 y - l y = (p : ℤ_[p]) ^ 1 * z := fun y hy => by
    rw [pow_one]
    exact exists_eq_prime_mul_of_toZMod_eq_zero p (by rw [map_sub, hle y hy, sub_self])
  refine ⟨fun y => padicIntDivPrimePow p 1 (ψ k0 y - l y), ⟨continuousOn_divPrimePow p ((hψ k0).1.sub hl.1) hd,
    fun y hy z hz => divPrimePow_eq_of_eq_mul p ?_⟩, fun r hr => divPrimePow_eq_of_eq_mul p ?_⟩
  · rw [mul_add, prime_pow_mul_divPrimePow p (hd y hy), prime_pow_mul_divPrimePow p (hd z hz), (hψ k0).2 y hy z hz,
      hl.2 y hy z hz]
    ring
  · rw [hψR k0 r hr, hlR r hr, sub_zero, pow_one]

theorem family_extends_of_prime_pow_mul_extends (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (hP : ProP p Φ)
    (hF : IsFreeProP p (⊤ : Subgroup Φ)) (hT : IsCofinalOpenNormalTower R U) (a : ℕ) : ∀ (β : ℕ → Φ → ℤ_[p]), Fam R U β →
    (∀ i, Ext R (U i) fun r => (p : ℤ_[p]) ^ a * β i r) → ∀ i, Ext R (U i) (β i) := by
  induction a with
  | zero => intro β _ h i; simpa using h i
  | succ a ih =>
    intro β hβ h
    refine family_extends_of_prime_mul_extends p R U hP hF hT β hβ (ih _ (family_const_mul p R U hT β hβ p) fun i => ?_)
    simpa only [pow_succ, mul_assoc] using h i
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
