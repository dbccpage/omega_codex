import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.AdaptedBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.OrbitSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.LatticeOrbitBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ReductionModP.DistributionReduction

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.P1
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def reduceModP {h' : ℕ} (v : Lat p (Fin h')) : Fin h' → ZMod (p ^ 1) :=
  fun i => PadicInt.toZModPow 1 (v i)

def liftResidue {h' : ℕ} (a : Fin h' → ZMod (p ^ 1)) : Lat p (Fin h') :=
  fun i => (((a i).val : ℕ) : ℤ_[p])

theorem reduceModP_liftResidue {h' : ℕ} (a : Fin h' → ZMod (p ^ 1)) : reduceModP p (liftResidue p a) = a := by
  funext i
  simp [reduceModP, liftResidue]

theorem mem_cell_one_iff {h' : ℕ} (v w : Lat p (Fin h')) : v ∈ cell p 1 w ↔ reduceModP p v = reduceModP p w := by
  constructor
  · intro hv
    funext i
    have := (toZModPow_eq_zero_iff_norm_le (p := p) (m := 1)).2 (hv i)
    rw [map_sub, sub_eq_zero] at this
    exact this
  · intro hv i
    apply (toZModPow_eq_zero_iff_norm_le (p := p) (m := 1)).1
    rw [map_sub, sub_eq_zero]
    exact congrFun hv i

theorem mem_formCongruentOneSet_iff {h' : ℕ} (s : Lat p (Fin h') →ₗ[ℤ_[p]] ℤ_[p]) (k : ℕ) (v : Lat p (Fin h')) :
    v ∈ FormCongruentOneSet p s k ↔ PadicInt.toZModPow k (s v) = 1 := by
  show ‖s v - 1‖ ≤ _ ↔ _
  rw [← toZModPow_eq_zero_iff_norm_le, map_sub, map_one, sub_eq_zero]

section Group
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem orbit_bound (Q : Dist p F) (hconj : ∀ g : F, Inv p Q fun x => g * x * g⁻¹)
    (V W : Subgroup F) (hWV : W ≤ V) (hW : IsOpen (W : Set F))
    (hnorm : ∀ g ∈ V, ∀ y ∈ W, g * y * g⁻¹ ∈ W) (hfin : W.relIndex V ≠ 0)
    {h' : ℕ} (J : F → Lat p (Fin h')) (hJ : ContinuousOn J W)
    (hJhom : ∀ x ∈ W, ∀ y ∈ W, J (x * y) = J x + J y)
    (hJsurj : ∀ v, ∃ y ∈ W, J y = v)
    (hJrep : ∀ mu, IsHom p W mu → ∃ c : Fin h' → ℤ_[p], ∀ y ∈ W, mu y = ∑ i, c i * J y i)
    (c : Fin h' → ℤ_[p]) (k : ℕ)
    (hsconj : ∀ g ∈ V, ∀ y ∈ W, sOf p c (J (g * y * g⁻¹)) = sOf p c (J y))
    (hfree : ∀ g ∈ V, ∀ y ∈ W, J y ∈ FormCongruentOneSet p (sOf p c) k →
      (∀ mu, IsHom p W mu → (p : ℤ_[p]) ∣ mu (g * y * g⁻¹) - mu y) → g ∈ W)
    (y0 : F) (hy0 : y0 ∈ W) (hy0U : J y0 ∈ FormCongruentOneSet p (sOf p c) k)
    (B : ℝ) (hB : ∀ x g, IsInd p g (FormCongruentOneSet p (sOf p c) k ∩ cell p 1 x) → ‖latticePushforward p Q W hW J hJ g‖ ≤ B)
    (f : LocallyConstant F ℂ_[p]) (hf : IsInd p f {x | x ∈ W ∧ J x ∈ FormCongruentOneSet p (sOf p c) k}) :
    ‖(V.index : ℂ_[p]) * Q f‖ ≤ B := by
  classical
  set X := Fin h' → ZMod (p ^ 1)
  have hJi : ∀ i, IsHom p W (fun y => J y i) := fun i =>
    ⟨(continuous_apply i).comp_continuousOn hJ, fun x hx y hy => by
      show J (x * y) i = J x i + J y i
      rw [hJhom x hx y hy]; rfl⟩
  have hJ1 : J 1 = 0 := by
    have := hJhom 1 W.one_mem 1 W.one_mem
    simpa using this
  have hJinv : ∀ y ∈ W, J y⁻¹ = -J y := by
    intro y hy
    have := hJhom y hy y⁻¹ (W.inv_mem hy)
    rw [mul_inv_cancel, hJ1] at this
    funext i
    have h2 := congrFun this i
    simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at h2 ⊢
    linear_combination -h2
  have hconjc : ∀ g : F, Continuous (fun y : F => g * y * g⁻¹) :=
    fun g => (continuous_const.mul continuous_id).mul continuous_const
  have hJci : ∀ g ∈ V, ∀ i, IsHom p W (fun y => J (g * y * g⁻¹) i) := by
    intro g hg i
    refine ⟨?_, fun x hx y hy => ?_⟩
    · exact ((continuous_apply i).comp_continuousOn hJ).comp (hconjc g).continuousOn
        (fun y hy => hnorm g hg y hy)
    · show J (g * (x * y) * g⁻¹) i = J (g * x * g⁻¹) i + J (g * y * g⁻¹) i
      rw [show g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) by group,
        hJhom _ (hnorm g hg x hx) _ (hnorm g hg y hy)]
      rfl
  have hsmall : ∀ mu, IsHom p W mu → ∀ d ∈ W, reduceModP p (J d) = 0 →
      PadicInt.toZModPow 1 (mu d) = 0 := by
    intro mu hmu d hd hJd
    obtain ⟨c, hc⟩ := hJrep mu hmu
    rw [hc d hd, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul]
    have := congrFun hJd i
    simp only [reduceModP, Pi.zero_apply] at this
    rw [this, mul_zero]
  choose e he hJe using fun a : X => hJsurj (liftResidue p a)
  have hrede : ∀ a, reduceModP p (J (e a)) = a := fun a => by rw [hJe, reduceModP_liftResidue]
  let act : F → X → X := fun g a => reduceModP p (J (g * e a * g⁻¹))
  have hWD : ∀ g ∈ V, ∀ y ∈ W, reduceModP p (J (g * y * g⁻¹)) = act g (reduceModP p (J y)) := by
    intro g hg y hy
    set y' := e (reduceModP p (J y))
    have hy' : y' ∈ W := he _
    have hd : y * y'⁻¹ ∈ W := W.mul_mem hy (W.inv_mem hy')
    have hJd : reduceModP p (J (y * y'⁻¹)) = 0 := by
      rw [hJhom _ hy _ (W.inv_mem hy'), hJinv _ hy']
      funext i
      have := congrFun (hrede (reduceModP p (J y))) i
      simp only [reduceModP, Pi.add_apply, Pi.neg_apply, map_add, map_neg, Pi.zero_apply] at this ⊢
      rw [this, add_neg_cancel]
    funext i
    have h1 := hsmall _ (hJci g hg i) _ hd hJd
    have h2 : g * y * g⁻¹ = (g * (y * y'⁻¹) * g⁻¹) * (g * y' * g⁻¹) := by group
    show PadicInt.toZModPow 1 (J (g * y * g⁻¹) i) = PadicInt.toZModPow 1 (J (g * y' * g⁻¹) i)
    rw [h2, hJhom _ (hnorm g hg _ hd) _ (hnorm g hg _ hy'), Pi.add_apply, map_add]
    rw [h1, zero_add]
  have hact_mul : ∀ g ∈ V, ∀ g' ∈ V, ∀ a, act (g * g') a = act g (act g' a) := by
    intro g hg g' hg' a
    show reduceModP p (J (g * g' * e a * (g * g')⁻¹)) = _
    rw [show g * g' * e a * (g * g')⁻¹ = g * (g' * e a * g'⁻¹) * g⁻¹ by group]
    exact hWD g hg _ (hnorm g' hg' _ (he a))
  have hact_one : ∀ a, act 1 a = a := fun a => by
    show reduceModP p (J (1 * e a * 1⁻¹)) = a
    rw [show (1 : F) * e a * 1⁻¹ = e a by group, hrede]
  have hact_W : ∀ g ∈ W, ∀ a, act g a = a := by
    intro g hg a
    show reduceModP p (J (g * e a * g⁻¹)) = a
    rw [hJhom _ (W.mul_mem hg (he a)) _ (W.inv_mem hg), hJhom _ hg _ (he a), hJinv _ hg,
      show J g + J (e a) + -J g = J (e a) by abel, hrede]
  let ρ : V →* Equiv.Perm X :=
    { toFun := fun g =>
        { toFun := act g
          invFun := act (g⁻¹ : V)
          left_inv := fun a => by
            rw [← hact_mul _ (g⁻¹ : V).2 _ g.2]
            simp [hact_one]
          right_inv := fun a => by
            rw [← hact_mul _ g.2 _ (g⁻¹ : V).2]
            simp [hact_one] }
      map_one' := Equiv.ext fun a => hact_one a
      map_mul' := fun g g' => Equiv.ext fun a => hact_mul _ g.2 _ g'.2 a }
  have hρ : ∀ (g : V) a, ρ g a = act g a := fun g a => rfl
  have hdvd : ∀ g ∈ V, ∀ y ∈ W, reduceModP p (J (g * y * g⁻¹)) = reduceModP p (J y) →
      ∀ mu, IsHom p W mu → (p : ℤ_[p]) ∣ mu (g * y * g⁻¹) - mu y := by
    intro g hg y hy h2 mu hmu
    obtain ⟨c', hc⟩ := hJrep mu hmu
    rw [hc _ (hnorm g hg _ hy), hc _ hy, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← mul_sub]
    apply Dvd.dvd.mul_left
    have h3 := congrFun h2 i
    simp only [reduceModP] at h3
    have h4 : PadicInt.toZModPow 1 (J (g * y * g⁻¹) i - J y i) = 0 := by
      rw [map_sub, h3, sub_self]
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one] at h4
    exact h4
  have hker : ∀ g : V, ρ g = 1 ↔ (g : F) ∈ W := by
    intro g
    constructor
    · intro h1
      apply hfree g g.2 y0 hy0 hy0U
      apply hdvd g g.2 y0 hy0
      rw [hWD g g.2 y0 hy0, ← hρ, h1, Equiv.Perm.one_apply]
    · intro hg
      exact Equiv.ext fun a => hact_W g hg a
  have hsv : ∀ v w : Lat p (Fin h'), w ∈ cell p k v →
      PadicInt.toZModPow k (sOf p c w) = PadicInt.toZModPow k (sOf p c v) := by
    intro v w hw
    rw [← sub_eq_zero, ← map_sub, toZModPow_eq_zero_iff_norm_le, ← map_sub]
    show ‖∑ i, c i * (w - v) i‖ ≤ _
    refine padicInt_norm_sum_le p _ _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le
      fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hw i)
  have hself : ∀ n (v : Lat p (Fin h')), v ∈ cell p n v := fun n v i => by
    rw [sub_self, norm_zero]
    exact (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le
  let Φ : LocallyConstant (Lat p (Fin h')) (X × ZMod (p ^ k)) :=
    { toFun := fun v => (reduceModP p v, PadicInt.toZModPow k (sOf p c v))
      isLocallyConstant := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro v
        have h1 : cell p 1 v ∈ nhds v :=
          (AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums.orb_cell_clopen p 1 v).isOpen.mem_nhds (hself 1 v)
        have h2 : cell p k v ∈ nhds v :=
          (AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums.orb_cell_clopen p k v).isOpen.mem_nhds (hself k v)
        filter_upwards [h1, h2] with w hw1 hw2
        rw [Prod.mk.injEq]
        exact ⟨(mem_cell_one_iff p w v).1 hw1, hsv v w hw2⟩ }
  have hΦ : ∀ v, Φ v = (reduceModP p v, PadicInt.toZModPow k (sOf p c v)) := fun v => rfl
  let ind : X → LocallyConstant (Lat p (Fin h')) ℂ_[p] := fun a =>
    LocallyConstant.charFn ℂ_[p] (Φ.isLocallyConstant.isClopen_fiber (a, 1))
  have hind : ∀ a v, ind a v = if reduceModP p v = a ∧ v ∈ FormCongruentOneSet p (sOf p c) k then 1 else 0 := by
    intro a v
    have hiff : (Φ v = (a, 1)) ↔ (reduceModP p v = a ∧ v ∈ FormCongruentOneSet p (sOf p c) k) := by
      rw [hΦ, Prod.mk.injEq, mem_formCongruentOneSet_iff]
    split_ifs with hc
    · exact (LocallyConstant.charFn_eq_one ℂ_[p] v _).2 (hiff.2 hc)
    · exact (LocallyConstant.charFn_eq_zero ℂ_[p] v _).2 (fun h => hc (hiff.1 h))
  have hindB : ∀ a, ‖latticePushforward p Q W hW J hJ (ind a)‖ ≤ B := by
    intro a
    apply hB (liftResidue p a)
    intro v
    rw [hind]
    have hiff : v ∈ FormCongruentOneSet p (sOf p c) k ∩ cell p 1 (liftResidue p a) ↔
        (reduceModP p v = a ∧ v ∈ FormCongruentOneSet p (sOf p c) k) := by
      rw [Set.mem_inter_iff, mem_cell_one_iff, reduceModP_liftResidue, and_comm]
    constructor
    · intro hv; rw [if_pos (hiff.1 hv)]
    · intro hv; rw [if_neg (fun h => hv (hiff.2 h))]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hindB 0)
  have hsum : pullbackExtendZero p W hW J hJ (∑ a, ind a) = f := by
    ext x
    rw [pullbackExtendZero_apply]
    split_ifs with hx
    · rw [AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃.mp_lc_sum_apply, Finset.sum_eq_single (reduceModP p (J x))]
      · rw [hind]
        by_cases hU : J x ∈ FormCongruentOneSet p (sOf p c) k
        · rw [if_pos ⟨rfl, hU⟩, (hf x).1 ⟨hx, hU⟩]
        · rw [if_neg (fun h => hU h.2), (hf x).2 (fun h => hU h.2)]
      · intro b _ hb
        rw [hind, if_neg (fun h => hb h.1.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [(hf x).2 (fun h => hx h.1)]
  have htot : (W.index : ℂ_[p]) * Q f = ∑ a, latticePushforward p Q W hW J hJ (ind a) := by
    rw [← map_sum, latticePushforward_apply, hsum]
  let G := ρ.range
  have hGcard : Nat.card G = W.relIndex V := by
    have hk : ρ.ker = W.subgroupOf V := by
      ext g
      rw [MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]
    rw [Subgroup.relIndex, Subgroup.index, ← hk]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv).symm
  have hinv : ∀ (σ : G) (a : X), latticePushforward p Q W hW J hJ (ind (σ • a)) = latticePushforward p Q W hW J hJ (ind a) := by
    rintro ⟨σ, g, rfl⟩ a
    show latticePushforward p Q W hW J hJ (ind (ρ g a)) = _
    rw [latticePushforward_apply, latticePushforward_apply, hρ]
    congr 1
    symm
    apply hconj (g : F)
    intro x
    rw [pullbackExtendZero_apply, pullbackExtendZero_apply]
    by_cases hx : x ∈ W
    · have hgx : (g : F) * x * (g : F)⁻¹ ∈ W := hnorm g g.2 x hx
      have hU : (J ((g : F) * x * (g : F)⁻¹) ∈ FormCongruentOneSet p (sOf p c) k ↔ J x ∈ FormCongruentOneSet p (sOf p c) k) := by
        show ‖_ - 1‖ ≤ _ ↔ ‖_ - 1‖ ≤ _
        rw [hsconj g g.2 x hx]
      rw [if_pos hx, if_pos hgx, hind, hind]
      dsimp only
      rw [hWD g g.2 x hx, hU]
      have hinj : act g (reduceModP p (J x)) = act g a ↔ reduceModP p (J x) = a := by
        rw [← hρ, ← hρ]; exact (ρ g).injective.eq_iff
      by_cases h1 : reduceModP p (J x) = a ∧ J x ∈ FormCongruentOneSet p (sOf p c) k
      · rw [if_pos h1, if_pos ⟨hinj.2 h1.1, h1.2⟩]
      · rw [if_neg h1, if_neg]
        rintro ⟨h2, h3⟩
        exact h1 ⟨hinj.1 h2, h3⟩
    · have hgx : (g : F) * x * (g : F)⁻¹ ∉ W := by
        intro h
        apply hx
        have := hnorm ((g : F)⁻¹) (V.inv_mem g.2) _ h
        simpa [mul_assoc] using this
      rw [if_neg hx, if_neg hgx]
  have hfr : ∀ a, latticePushforward p Q W hW J hJ (ind a) ≠ 0 → MulAction.stabilizer G a = ⊥ := by
    intro a ha
    rw [Subgroup.eq_bot_iff_forall]
    rintro ⟨σ, g, rfl⟩ hσ
    rw [MulAction.mem_stabilizer_iff] at hσ
    have hσ' : act g a = a := hσ
    have hex : ∃ y ∈ W, reduceModP p (J y) = a ∧ J y ∈ FormCongruentOneSet p (sOf p c) k := by
      by_contra hne
      push Not at hne
      apply ha
      have h0 : pullbackExtendZero p W hW J hJ (ind a) = 0 := by
        ext x
        rw [pullbackExtendZero_apply]
        split_ifs with hx
        · rw [hind, if_neg (fun h => hne x hx h.1 h.2)]; rfl
        · rfl
      rw [latticePushforward_apply, h0, map_zero, mul_zero]
    obtain ⟨y, hy, hya, hyU⟩ := hex
    have hgW : (g : F) ∈ W := by
      apply hfree g g.2 y hy hyU
      apply hdvd g g.2 y hy
      rw [hWD g g.2 y hy, hya, hσ']
    apply Subtype.ext
    exact (hker g).2 hgW
  have hORB := AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums.freeOrbitSumBound_holds p G X (fun a => latticePushforward p Q W hW J hJ (ind a)) B hB0
    hinv hindB hfr
  rw [← htot, hGcard] at hORB
  have hidx : W.index = W.relIndex V * V.index := (Subgroup.relIndex_mul_index hWV).symm
  rw [hidx, Nat.cast_mul, mul_assoc, norm_mul, AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums.orb_norm_nat] at hORB
  have hpos : 0 < ‖((W.relIndex V : ℕ) : ℚ_[p])‖ := by
    rw [norm_pos_iff]
    exact_mod_cast hfin
  rw [mul_comm B] at hORB
  exact le_of_mul_le_mul_left hORB hpos

end Group
end
end AbsoluteGrothendieck.ScaledProcyclicMoments.P1
