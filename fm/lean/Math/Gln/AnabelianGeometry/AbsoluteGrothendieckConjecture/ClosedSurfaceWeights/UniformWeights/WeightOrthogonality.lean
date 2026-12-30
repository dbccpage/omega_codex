import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem u0_h2_dual {W : Subgroup F} {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b) :
    ∃ π : Fin g ⊕ Fin g → F → ℤ_[p], (∀ j, IsHom p W (π j)) ∧
      ∀ j k, π j ((Sum.elim a b k : W) : F) = if k = j then 1 else 0 := by
  classical
  choose π hπ hπe using fun j : Fin g ⊕ Fin g =>
    exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p hS) (fun k => if k = j then (1 : ℤ_[p]) else 0)
  exact ⟨π, hπ, fun j k => hπe j k⟩

theorem u0_h2_rep {W : Subgroup F} {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b)
    {π : Fin g ⊕ Fin g → F → ℤ_[p]} (hπ : ∀ j, IsHom p W (π j))
    (hπe : ∀ j k, π j ((Sum.elim a b k : W) : F) = if k = j then 1 else 0)
    {l' : F → ℤ_[p]} (hl' : IsHom p W l') :
    ∀ x ∈ W, l' x = ∑ j, l' ((Sum.elim a b j : W) : F) * π j x := by
  classical
  have hlam : IsHom p W (fun x => ∑ j, l' ((Sum.elim a b j : W) : F) * π j x) :=
    ⟨continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul (hπ j).1), fun x hx z hz => by
      simp only [(hπ _).2 x hx z hz, mul_add, Finset.sum_add_distrib]⟩
  refine isHom_ext_of_isAbelianPPowerBasis p (gen_of_surf p hS) hl' hlam (fun k => ?_)
  simp only [hπe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem u0_h2_orthExists {W : Subgroup F} {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b)
    {y : F} (hy : y ∈ W) :
    ∃ l, IsHom p W l ∧ ∀ l', IsHom p W l' → om p a b l l' = l' y := by
  classical
  obtain ⟨π, hπ, hπe⟩ := u0_h2_dual p hS
  obtain ⟨l, hl, hle⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p hS)
    (Sum.elim (fun i => π (.inr i) y) (fun i => -π (.inl i) y))
  refine ⟨l, hl, fun l' hl' => ?_⟩
  rw [u0_h2_rep p hS hπ hπe hl' y hy, Fintype.sum_sum_type]
  have ha : ∀ i, l (a i) = π (.inr i) y := fun i => by simpa using hle (.inl i)
  have hb : ∀ i, l (b i) = -π (.inl i) y := fun i => by simpa using hle (.inr i)
  simp only [om, ha, hb, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem u0_h2_iota_inj {x : ℤ_[p]} (h : (rankOneBaseCp p).ι x = 0) : x = 0 := by
  by_contra hx
  have e := PadicInt.unitCoeff_spec hx
  rw [e, map_mul, map_pow, map_natCast] at h
  rcases mul_eq_zero.1 h with h1 | h1
  · exact (IsUnit.map (rankOneBaseCp p).ι (PadicInt.unitCoeff hx).isUnit).ne_zero h1
  · exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h1

def intersectionFormCp {W : Subgroup F} {g : ℕ} (a b : Fin g → W) (φ ψ : W → ℂ_[p]) : ℂ_[p] :=
  ∑ i, (φ (a i) * ψ (b i) - φ (b i) * ψ (a i))

theorem u0_h2_omC_anti {W : Subgroup F} {g : ℕ} (a b : Fin g → W) (φ ψ : W → ℂ_[p]) :
    intersectionFormCp p a b φ ψ = -intersectionFormCp p a b ψ φ := by
  unfold intersectionFormCp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem intersectionFormCp_sum_right {W : Subgroup F} {g : ℕ} (a b : Fin g → W) {ι : Type} [Fintype ι]
    (φ φ' : W → ℂ_[p]) (e : ι → ℂ_[p]) (ψ : ι → W → ℂ_[p]) (h : ∀ u, φ' u = ∑ j, e j * ψ j u) :
    intersectionFormCp p a b φ φ' = ∑ j, e j * intersectionFormCp p a b φ (ψ j) := by
  unfold intersectionFormCp
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem intersectionFormCp_sum_left {W : Subgroup F} {g : ℕ} (a b : Fin g → W) {ι : Type} [Fintype ι]
    (φ φ' : W → ℂ_[p]) (c : ι → ℂ_[p]) (ψ : ι → W → ℂ_[p]) (h : ∀ u, φ u = ∑ j, c j * ψ j u) :
    intersectionFormCp p a b φ φ' = ∑ j, c j * intersectionFormCp p a b (ψ j) φ' := by
  rw [u0_h2_omC_anti, intersectionFormCp_sum_right p a b φ' φ c ψ h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [u0_h2_omC_anti p a b (ψ j)]
  ring

theorem intersectionFormCp_coe {W : Subgroup F} {g : ℕ} (a b : Fin g → W) (l l' : F → ℤ_[p]) :
    intersectionFormCp p a b (fun u => (rankOneBaseCp p).ι (l u)) (fun u => (rankOneBaseCp p).ι (l' u)) =
      (rankOneBaseCp p).ι (om p a b l l') := by
  unfold intersectionFormCp om
  simp only [map_sum, map_sub, map_mul]

theorem u0_h2_isHomC {W : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p W l) :
    isContinuousHomToCp p W (fun u => (rankOneBaseCp p).ι (l u)) := by
  refine ⟨(rankOneBaseCp p).ι_cont.comp hl.1.restrict, fun u v => ?_⟩
  show (rankOneBaseCp p).ι (l ((u : F) * (v : F))) = _
  rw [hl.2 _ u.2 _ v.2, map_add]

theorem u0_h2_span [IsTopologicalGroup F] [CompactSpace F] {W : Subgroup F}
    (hW : IsOpen (W : Set F)) {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b)
    {π : Fin g ⊕ Fin g → F → ℤ_[p]} (hπ : ∀ j, IsHom p W (π j))
    (hπe : ∀ j k, π j ((Sum.elim a b k : W) : F) = if k = j then 1 else 0)
    {φ : W → ℂ_[p]} (hφ : isContinuousHomToCp p W φ) (u : W) :
    φ u = ∑ j, φ (Sum.elim a b j) * (rankOneBaseCp p).ι (π j u) := by
  classical
  set ψ : W → ℂ_[p] := fun v => φ v - ∑ j, φ (Sum.elim a b j) * (rankOneBaseCp p).ι (π j v) with hψ
  have hψh : isContinuousHomToCp p W ψ := by
    refine ⟨hφ.1.sub (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (u0_h2_isHomC p (hπ j)).1), fun u v => ?_⟩
    have e := fun j => (u0_h2_isHomC p (hπ j)).2 u v
    simp only [hψ, hφ.2 u v, e, mul_add, Finset.sum_add_distrib]
    ring
  have hι : ∀ (k j : Fin g ⊕ Fin g), (rankOneBaseCp p).ι (if k = j then 1 else 0) =
      if k = j then 1 else 0 := fun k j => by split_ifs <;> simp
  have hgen : ∀ k, ψ (Sum.elim a b k) = 0 := by
    intro k
    simp only [hψ, hπe, hι, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, sub_self]
  have h0 := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_zero_of_surf (p := p) W hW a b hS ψ hψh (fun i => hgen (.inl i))
    (fun i => hgen (.inr i))
  have := congrFun h0 u
  simp only [hψ, Pi.zero_apply, sub_eq_zero] at this
  exact this

theorem intersectionFormCp_eq_apply_of_dual [IsTopologicalGroup F] [CompactSpace F] {W : Subgroup F}
    (hW : IsOpen (W : Set F)) {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b)
    {l : F → ℤ_[p]} {y : F} (hy : y ∈ W)
    (hdual : ∀ l', IsHom p W l' → om p a b l l' = l' y)
    {ψ : W → ℂ_[p]} (hψ : isContinuousHomToCp p W ψ) :
    intersectionFormCp p a b (fun u => (rankOneBaseCp p).ι (l u)) ψ = ψ ⟨y, hy⟩ := by
  obtain ⟨π, hπ, hπe⟩ := u0_h2_dual p hS
  rw [intersectionFormCp_sum_right p a b _ ψ (fun j => ψ (Sum.elim a b j))
    (fun j u => (rankOneBaseCp p).ι (π j u)) (u0_h2_span p hW hS hπ hπe hψ),
    u0_h2_span p hW hS hπ hπe hψ ⟨y, hy⟩]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intersectionFormCp_coe, hdual _ (hπ j)]

theorem u0_h2_eigOrth (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) [IsTopologicalGroup F] [CompactSpace F]
    {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F) {W : Subgroup F} (hW : IsOpen (W : Set F))
    {g : ℕ} {a b : Fin g → W} (hS : SurfSys p W g a b)
    {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0)
    (hHK : actionPreservesSubgroup p ρ H W)
    (hrel : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ l l' : F → ℤ_[p], IsHom p W l → IsHom p W l' →
      om p a b (fun x => l (ρ σ x)) (fun x => l' (ρ σ x)) =
        ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) * om p a b l l')
    {H1 : Subgroup (padicInertiaSubgroup p)} (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    {k k' : ℤ} {ψ ψ' : W → ℂ_[p]} (hψ : isCyclotomicEigenHom p ρ W H1 k ψ) (hψ' : isCyclotomicEigenHom p ρ W H1 k' ψ')
    (hk : k + k' ≠ 1) : intersectionFormCp p a b ψ ψ' = 0 := by
  classical
  obtain ⟨π, hπ, hπe⟩ := u0_h2_dual p hS
  refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul hD0 (H ⊓ H1) (by rw [Subgroup.coe_inf]; exact hH.inter hH1) (1 - (k + k'))
    (by omega) _ ?_
  intro σ hσ
  set σ0 : H0 := ⟨σ, hHH0 hσ.1⟩ with hσ0
  have hσH : (σ0 : padicInertiaSubgroup p) ∈ H := hσ.1
  have hσH1 : (σ0 : padicInertiaSubgroup p) ∈ H1 := hσ.2
  have hkeep : ∀ u : W, ρ σ0 (u : F) ∈ W := fun u => (hHK σ0 hσH u).2 u.2
  set T : (W → ℂ_[p]) → W → ℂ_[p] := fun f u => f ⟨ρ σ0 (u : F), hkeep u⟩ with hT
  have hTotalTermRep : ∀ (f : W → ℂ_[p]), isContinuousHomToCp p W f → ∀ u, T f u =
      ∑ j, f (Sum.elim a b j) * (rankOneBaseCp p).ι (π j (ρ σ0 (u : F))) := fun f hf u =>
    u0_h2_span p hW hS hπ hπe hf _
  have E1 : intersectionFormCp p a b (T ψ) (T ψ') = cyclotomicCharPow p σ 1 * intersectionFormCp p a b ψ ψ' := by
    rw [intersectionFormCp_sum_left p a b (T ψ) (T ψ') _ _ (hTotalTermRep ψ hψ.1),
      intersectionFormCp_sum_left p a b ψ ψ' _ _ (u0_h2_span p hW hS hπ hπe hψ.1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intersectionFormCp_sum_right p a b _ (T ψ') _ _ (hTotalTermRep ψ' hψ'.1),
      intersectionFormCp_sum_right p a b _ ψ' _ _ (u0_h2_span p hW hS hπ hπe hψ'.1), Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hio : intersectionFormCp p a b (fun u => (rankOneBaseCp p).ι (π j (ρ σ0 (u : F))))
        (fun u => (rankOneBaseCp p).ι (π m (ρ σ0 (u : F)))) =
        (rankOneBaseCp p).ι (om p a b (fun x => π j (ρ σ0 x)) (fun x => π m (ρ σ0 x))) :=
      intersectionFormCp_coe p a b (fun x => π j (ρ σ0 x)) (fun x => π m (ρ σ0 x))
    rw [hio, intersectionFormCp_coe, hrel σ0 hσH _ _ (hπ j) (hπ m), map_mul]
    simp only [cyclotomicCharPow, zpow_one]
    ring
  have E2 : intersectionFormCp p a b (T ψ) (T ψ') =
      cyclotomicCharPow p σ k * cyclotomicCharPow p σ k' * σ • intersectionFormCp p a b ψ ψ' := by
    have hs : ∀ x : ℂ_[p], σ • x = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ x :=
      fun x => rfl
    unfold intersectionFormCp
    rw [hs, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hσσ : (σ0 : padicInertiaSubgroup p) = σ := rfl
    simp only [hT, hψ.2 σ0 hσH1 _ (hkeep _), hψ'.2 σ0 hσH1 _ (hkeep _), hσσ, hs, map_sub, map_mul,
      cyclotomicCharPow]
    ring
  have h := E2.symm.trans E1
  rw [chiPow_add] at h
  have h2 := congrArg (fun z => cyclotomicCharPow p σ (-(k + k')) * z) h
  simp only [← mul_assoc, chiPow_add, neg_add_cancel, chiPow_zero, one_mul] at h2
  rw [h2]
  congr 2
  ring
end

theorem u0_h2_iso : WeightsOrthogonalOfSumNeOne p := by
  intro H0 F _ _ _ _ _ _ ρ hGal Ph _ _ _ _ _ _ g gen pr ρt e hL W hW g' a' b' hS hrel y y' w w'
    hy hy' hwy hwy' hww l hl hdual
  classical
  have hD0 := diffQuotientLimitZero_of_ne_two (p := p) hGal.1
  obtain ⟨H, hHo, hHH0, hHK, hrel'⟩ := hrel
  obtain ⟨H1, hH1o, hH1H0, hH1K, hG1⟩ := hGal.2.2.2.2.2 W hW
  obtain ⟨l2, hl2, hdual2⟩ := u0_h2_orthExists p hS hy'
  obtain ⟨n, c, ψ, kk, hψ, hlrep⟩ := hG1 _ (u0_h2_isHomC p hl)
  obtain ⟨n', e', ψ', kk', hψ', hyp440⟩ := hG1 _ (u0_h2_isHomC p hl2)
  have hlr : ∀ u : W, (rankOneBaseCp p).ι (l u) = ∑ i, c i * ψ i u := fun u => congrFun hlrep u
  have hl2r : ∀ u : W, (rankOneBaseCp p).ι (l2 u) = ∑ j, e' j * ψ' j u := fun u => congrFun hyp440 u
  have horth : ∀ i j, kk i + kk' j ≠ 1 → intersectionFormCp p a' b' (ψ i) (ψ' j) = 0 := fun i j h =>
    u0_h2_eigOrth p hD0 ρ hW hS hHo hHH0 hHK hrel' hH1o (hψ i) (hψ' j) h
  have key : ∀ i j, (if kk i = w' then c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j)) else 0) =
      (if kk' j = 1 - w' then c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j)) else 0) := by
    intro i j
    by_cases h1 : kk i = w' <;> by_cases h2 : kk' j = 1 - w'
    · rw [if_pos h1, if_pos h2]
    · rw [if_pos h1, if_neg h2, horth i j (by omega), mul_zero, mul_zero]
    · rw [if_neg h1, if_pos h2, horth i j (by omega), mul_zero, mul_zero]
    · rw [if_neg h1, if_neg h2]
  have hLs : ∑ i, ∑ j, (if kk i = w' then c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j)) else 0)
      = -(rankOneBaseCp p).ι (l y') := by
    have e1 : ∀ i, ∑ j, (if kk i = w' then c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j))
        else 0) = -(c i * ψ i ⟨y', hy'⟩) := by
      intro i
      by_cases h1 : kk i = w'
      · simp only [if_pos h1]
        rw [← Finset.mul_sum, ← intersectionFormCp_sum_right p a' b' (ψ i) _ e' ψ' hl2r, u0_h2_omC_anti,
          intersectionFormCp_eq_apply_of_dual p hW hS hy' hdual2 (hψ i).1, mul_neg]
      · simp only [if_neg h1, Finset.sum_const_zero]
        have : ψ i ⟨y', hy'⟩ = 0 := by
          by_contra hne
          exact h1 (hwy' H1 (kk i) (ψ i) hy' hH1o hH1H0 hH1K (hψ i) hne)
        rw [this, mul_zero, neg_zero]
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_neg_distrib,
      show (rankOneBaseCp p).ι (l y') = _ from hlr ⟨y', hy'⟩]
  have hRs : ∑ i, ∑ j, (if kk' j = 1 - w' then c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j))
      else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h2 : kk' j = 1 - w'
    · simp only [if_pos h2]
      have e2 : ∑ i, c i * (e' j * intersectionFormCp p a' b' (ψ i) (ψ' j)) =
          e' j * intersectionFormCp p a' b' (fun u => (rankOneBaseCp p).ι (l u)) (ψ' j) := by
        rw [intersectionFormCp_sum_left p a' b' _ _ c ψ hlr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [e2, intersectionFormCp_eq_apply_of_dual p hW hS hy hdual (hψ' j).1]
      have : ψ' j ⟨y, hy⟩ = 0 := by
        by_contra hne
        have := hwy H1 (kk' j) (ψ' j) hy hH1o hH1H0 hH1K (hψ' j) hne
        exact hww (by omega)
      rw [this, mul_zero]
    · simp only [if_neg h2, Finset.sum_const_zero]
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => key i j
  rw [hLs, hRs, neg_eq_zero] at hsum
  exact u0_h2_iota_inj p hsum

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
