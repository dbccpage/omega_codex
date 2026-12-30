import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Interpolation.Statement

namespace AbsoluteGrothendieck.SenOperatorFreeProP.BB
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
  AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

open Classical in
def charExtendZeroFun {V : Subgroup F} (ψ : V →* ℂ_[p]ˣ) : F → ℂ_[p] :=
  fun x => if h : x ∈ V then ((ψ ⟨x, h⟩ : ℂ_[p]ˣ) : ℂ_[p]) else 0

theorem extF_lc [IsTopologicalGroup F] {V : Subgroup F} (hV : IsOpen (V : Set F))
    (ψ : V →* ℂ_[p]ˣ) (hψ : IsLocallyConstant ψ) : IsLocallyConstant (charExtendZeroFun p ψ) := by
  have hVc : IsClosed (V : Set F) := V.isClosed_of_isOpen hV
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases hx : x ∈ V
  · obtain ⟨U, hU, hxU, hUc⟩ := (IsLocallyConstant.iff_exists_open _).1 hψ ⟨x, hx⟩
    refine ⟨Subtype.val '' U, hV.isOpenMap_subtype_val U hU, ⟨⟨x, hx⟩, hxU, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    simp only [charExtendZeroFun, dif_pos u.2, dif_pos hx]
    exact congrArg Units.val (hUc u hu)
  · refine ⟨(V : Set F)ᶜ, hVc.isOpen_compl, hx, fun y hy => ?_⟩
    simp only [charExtendZeroFun, dif_neg (show y ∉ V from hy), dif_neg hx]

def charExtendZero [IsTopologicalGroup F] {V : Subgroup F} (hV : IsOpen (V : Set F)) (ψ : V →* ℂ_[p]ˣ)
    (hψ : IsLocallyConstant ψ) : LocallyConstant F ℂ_[p] :=
  ⟨charExtendZeroFun p ψ, extF_lc p hV ψ hψ⟩

theorem charExtendZero_apply [IsTopologicalGroup F] {V : Subgroup F} (hV : IsOpen (V : Set F))
    (ψ : V →* ℂ_[p]ˣ) (hψ : IsLocallyConstant ψ) (v : V) :
    charExtendZero p hV ψ hψ (v : F) = ((ψ v : ℂ_[p]ˣ) : ℂ_[p]) := by
  show charExtendZeroFun p ψ (v : F) = _
  unfold charExtendZeroFun
  rw [dif_pos v.2]

theorem charExtendZero_of_not_mem [IsTopologicalGroup F] {V : Subgroup F} (hV : IsOpen (V : Set F))
    (ψ : V →* ℂ_[p]ˣ) (hψ : IsLocallyConstant ψ) (x : F) (hx : x ∉ V) :
    charExtendZero p hV ψ hψ x = 0 := by
  show charExtendZeroFun p ψ x = 0
  unfold charExtendZeroFun
  rw [dif_neg hx]

theorem isChr_charExtendZero_and_pow_eq_one [IsTopologicalGroup F] {V : Subgroup F} (hV : IsOpen (V : Set F)) (n : ℕ)
    (ψ : PPowerTorsionChars p V n) :
    IsChr p V (charExtendZero p hV ψ.1 ψ.2.1) ∧ ∀ x ∈ V, charExtendZero p hV ψ.1 ψ.2.1 x ^ p ^ n = 1 := by
  refine ⟨⟨fun x hx => charExtendZero_of_not_mem p hV _ _ x hx, ?_, fun x hx y hy => ?_⟩, fun x hx => ?_⟩
  · have h := charExtendZero_apply p hV ψ.1 ψ.2.1 1
    rw [map_one, Units.val_one] at h
    exact h
  · have h1 := charExtendZero_apply p hV ψ.1 ψ.2.1 ⟨x, hx⟩
    have h2 := charExtendZero_apply p hV ψ.1 ψ.2.1 ⟨y, hy⟩
    have h3 := charExtendZero_apply p hV ψ.1 ψ.2.1 (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, Units.val_mul] at h3
    have e3 : (((⟨x, hx⟩ * ⟨y, hy⟩ : V)) : F) = x * y := rfl
    rw [e3] at h3
    rw [h3]
    exact congrArg₂ (· * ·) h1.symm h2.symm
  · have h1 := charExtendZero_apply p hV ψ.1 ψ.2.1 ⟨x, hx⟩
    have e1 : (((⟨x, hx⟩ : V)) : F) = x := rfl
    rw [e1] at h1
    rw [h1, ← Units.val_pow_eq_pow_val, ψ.2.2 ⟨x, hx⟩, Units.val_one]

theorem toZModPow_eq_of_norm_sub_le (n : ℕ) (x y : ℤ_[p]) (h : ‖x - y‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  have hk : x - y ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact h
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hk
  exact hk

theorem toZModPow_eq_zero_iff_norm_le₂ (n : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow n x = 0 ↔ ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_dual_coordinates_of_isFreeProPBasis {V : Subgroup F} {d : ℕ} {g : Fin d → V} (hV : IsOpen (V : Set F))
    (hF : IsFreeProPBasis p V d g) :
    ∃ f : Fin d → V → ℤ_[p], (∀ k, IsContinuousPadicAddHom p (f k)) ∧
      ∀ k i, f k (g i) = if i = k then 1 else 0 := by
  have h := fun k : Fin d => ((AbsoluteGrothendieck.FreeProPHodgeTateWeights.free_basis_exists_homs p F V d g hV hF).2.1
    (fun i => if i = k then (1 : ℤ_[p]) else 0)).exists
  choose f hf hfg using h
  exact ⟨f, hf, fun k i => hfg k i⟩

theorem toAdd_basisExponentHom_eq_toZModPow {V : Subgroup F} {d : ℕ} {g : Fin d → V} (hF : IsFreeProPBasis p V d g)
    (f : Fin d → V → ℤ_[p]) (hf : ∀ k, IsContinuousPadicAddHom p (f k))
    (hfg : ∀ k i, f k (g i) = if i = k then 1 else 0) (n : ℕ) (v : V) (k : Fin d) :
    Multiplicative.toAdd (basisExponentHom p hF n v) k = PadicInt.toZModPow n (f k v) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ∀ k, f k 1 = 0 := fun k => by
    have h := (hf k).2 1 1
    rw [mul_one] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let B : V →* Multiplicative (Fin d → ZMod (p ^ n)) :=
    { toFun := fun v => Multiplicative.ofAdd (fun k => PadicInt.toZModPow n (f k v))
      map_one' := by
        show Multiplicative.ofAdd _ = 1
        rw [← ofAdd_zero]
        congr 1
        funext k
        simp [h1 k]
      map_mul' := fun v w => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
        rw [← ofAdd_add]
        congr 1
        funext k
        simp [(hf k).2, map_add] }
  have hB : IsLocallyConstant B := by
    rw [IsLocallyConstant.iff_exists_open]
    intro v
    refine ⟨⋂ k, (f k) ⁻¹' Metric.closedBall (f k v) ((p : ℝ) ^ (-(n : ℤ))),
      isOpen_iInter_of_finite fun k =>
        (IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp0 _).ne').preimage (hf k).1,
      Set.mem_iInter.2 fun k => Metric.mem_closedBall_self (zpow_pos hp0 _).le, fun w hw => ?_⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hw
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    funext k
    exact toZModPow_eq_of_norm_sub_le p n _ _ (hw k)
  have hu := (hF _ (isPGroup_exp p n d) (fun i => Multiplicative.ofAdd (Pi.single i 1))).unique
    (basisExponentHom_spec p hF n) ⟨hB, fun i => ?_⟩
  · rw [hu]
    rfl
  · show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    funext k
    rw [hfg k i, Pi.single_apply]
    by_cases hik : i = k
    · subst hik; simp
    · rw [if_neg hik, if_neg (Ne.symm hik), map_zero]

theorem NN_iff {V : Subgroup F} {d : ℕ} {g : Fin d → V} (hV : IsOpen (V : Set F))
    (hF : IsFreeProPBasis p V d g) (n : ℕ) (y : V) :
    (y : F) ∈ NN p n V ↔ basisExponentHom p hF n y = 1 := by
  classical
  obtain ⟨f, hf, hfg⟩ := exists_dual_coordinates_of_isFreeProPBasis p hV hF
  constructor
  · intro hy
    apply Multiplicative.toAdd.injective
    funext k
    rw [toAdd_basisExponentHom_eq_toZModPow p hF f hf hfg n y k]
    show PadicInt.toZModPow n (f k y) = 0
    rw [toZModPow_eq_zero_iff_norm_le₂]
    let lam : F → ℤ_[p] := fun x => if h : x ∈ V then f k ⟨x, h⟩ else 0
    have hlam : IsHom p V lam := by
      refine ⟨?_, fun x hx z hz => ?_⟩
      · refine continuousOn_iff_continuous_domRestrict.2
          (Continuous.congr (f := fun v : (V : Set F) => f k v) (hf k).1 fun v => ?_)
        show f k v = (if h : (v : F) ∈ V then f k ⟨v, h⟩ else 0)
        rw [dif_pos (show (v : F) ∈ V from v.2)]
        rfl
      · simp only [lam, dif_pos hx, dif_pos hz, dif_pos (V.mul_mem hx hz)]
        exact (hf k).2 ⟨x, hx⟩ ⟨z, hz⟩
    have h := hy.2 lam hlam
    simp only [lam, dif_pos y.2] at h
    exact h
  · intro hA
    refine ⟨y.2, fun lam hlam => ?_⟩
    have hk : ∀ k, ‖f k y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := fun k => by
      rw [← toZModPow_eq_zero_iff_norm_le₂, ← toAdd_basisExponentHom_eq_toZModPow p hF f hf hfg n y k, hA]
      rfl
    have hrest : (fun v : V => lam v) = fun v => ∑ k, lam (g k) * f k v := by
      refine ((AbsoluteGrothendieck.FreeProPHodgeTateWeights.free_basis_exists_homs p F V d g hV hF).2.1 (fun i => lam (g i))).unique
        ⟨⟨continuousOn_iff_continuous_domRestrict.1 hlam.1, fun a b => hlam.2 a a.2 b b.2⟩,
          fun i => rfl⟩
        ⟨⟨continuous_finsetSum _ fun k _ => continuous_const.mul (hf k).1, fun a b => ?_⟩,
          fun i => ?_⟩
      · show ∑ k, lam (g k) * f k (a * b) = (∑ k, lam (g k) * f k a) + ∑ k, lam (g k) * f k b
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [(hf k).2, mul_add]
      · show ∑ k, lam (g k) * f k (g i) = lam (g i)
        simp only [hfg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h : lam y = ∑ k, lam (g k) * f k y := congrFun hrest y
    rw [h]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_pos hp0 _).le fun k _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hk k)

theorem sum_pPowerTorsionChars_apply {V : Subgroup F} {d : ℕ} {g : Fin d → V} (hF : IsFreeProPBasis p V d g) (n : ℕ)
    [Fintype (PPowerTorsionChars p V n)] (y : V) :
    ∑ ψ : PPowerTorsionChars p V n, ((ψ.1 y : ℂ_[p]ˣ) : ℂ_[p]) =
      if basisExponentHom p hF n y = 1 then (p : ℂ_[p]) ^ (n * d) else 0 := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  set a : Fin d → ℕ := fun k => (Multiplicative.toAdd (basisExponentHom p hF n y) k).val with ha
  have h1 : ∑ ψ : PPowerTorsionChars p V n, ((ψ.1 y : ℂ_[p]ˣ) : ℂ_[p]) =
      ∑ ψ : PPowerTorsionChars p V n, (fun ζ : Fin d → ℂ_[p] => ∏ k, ζ k ^ a k)
        (fun j => (ψ.1 (g j) : ℂ_[p])) :=
    Finset.sum_congr rfl fun ψ _ => char_eq_prod_pow_basisExponentHom p hF n ψ.1 ψ.2.1 ψ.2.2 y
  rw [h1.trans (sum_torsionChars_eq_sum_piFinset_nthRoots p hF n (fun ζ : Fin d → ℂ_[p] => ∏ k, ζ k ^ a k)),
    ← Finset.prod_univ_sum (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p]))
      (fun k z => z ^ a k)]
  simp only [sum_nthRootsFinset_pow_eq_ite p hN hω]
  split_ifs with hA
  · have hd : ∀ k, p ^ n ∣ a k := fun k => by simp [ha, hA]
    simp only [hd, if_true]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, ← pow_mul]
  · have : ∃ k, ¬ p ^ n ∣ a k := by
      by_contra hc
      push Not at hc
      apply hA
      apply Multiplicative.toAdd.injective
      funext k
      have : NeZero (p ^ n) := ⟨hN.ne'⟩
      exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt (hc k) (ZMod.val_lt _))
    obtain ⟨k, hk⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

theorem coset_indicator_eq_sum_charExtendZero {V : Subgroup F} {d : ℕ} {g : Fin d → V} (hV : IsOpen (V : Set F))
    (hF : IsFreeProPBasis p V d g) (n : ℕ) [Fintype (PPowerTorsionChars p V n)] (d0 : F) (hd0 : d0 ∈ V)
    (f : LocallyConstant F ℂ_[p]) (hf : IsInd p f {x | d0⁻¹ * x ∈ NN p n V}) :
    f = ((p : ℂ_[p]) ^ (n * d))⁻¹ • ∑ ψ : PPowerTorsionChars p V n,
      (((ψ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) • charExtendZero p hV ψ.1 ψ.2.1 := by
  have hc : ((p : ℂ_[p]) ^ (n * d)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  ext x
  rw [LocallyConstant.smul_apply, smul_eq_mul]
  have hsum : (∑ ψ : PPowerTorsionChars p V n, (((ψ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) •
      charExtendZero p hV ψ.1 ψ.2.1) x = ∑ ψ : PPowerTorsionChars p V n,
      (((ψ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * charExtendZero p hV ψ.1 ψ.2.1 x := by
    have h := congrFun (map_sum (LocallyConstant.coeFnAddMonoidHom (X := F) (Y := ℂ_[p]))
      (fun ψ : PPowerTorsionChars p V n => (((ψ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) •
        charExtendZero p hV ψ.1 ψ.2.1) Finset.univ) x
    rw [Finset.sum_apply] at h
    exact h
  rw [hsum]
  by_cases hx : x ∈ V
  · set y : V := ⟨d0, hd0⟩⁻¹ * ⟨x, hx⟩ with hy
    have hyF : (y : F) = d0⁻¹ * x := rfl
    have hs : ∑ ψ : PPowerTorsionChars p V n, (((ψ.1 ⟨d0, hd0⟩)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
        charExtendZero p hV ψ.1 ψ.2.1 x = ∑ ψ : PPowerTorsionChars p V n, ((ψ.1 y : ℂ_[p]ˣ) : ℂ_[p]) := by
      refine Finset.sum_congr rfl fun ψ _ => ?_
      have e : charExtendZero p hV ψ.1 ψ.2.1 x = ((ψ.1 ⟨x, hx⟩ : ℂ_[p]ˣ) : ℂ_[p]) :=
        charExtendZero_apply p hV ψ.1 ψ.2.1 ⟨x, hx⟩
      rw [e, ← Units.val_mul, hy, map_mul, map_inv]
    rw [hs, sum_pPowerTorsionChars_apply p hF n y]
    by_cases hN : (y : F) ∈ NN p n V
    · have hm : d0⁻¹ * x ∈ NN p n V := by rw [← hyF]; exact hN
      rw [(hf x).1 hm, if_pos ((NN_iff p hV hF n y).1 hN), inv_mul_cancel₀ hc]
    · have hm : ¬ d0⁻¹ * x ∈ NN p n V := by rw [← hyF]; exact hN
      rw [(hf x).2 hm, if_neg (fun h => hN ((NN_iff p hV hF n y).2 h)), mul_zero]
  · have hnot : x ∉ {x | d0⁻¹ * x ∈ NN p n V} := fun h => hx (by
      have h' := (h : d0⁻¹ * x ∈ NN p n V).1
      simpa using V.mul_mem hd0 h')
    rw [(hf x).2 hnot, Finset.sum_eq_zero fun ψ _ => by rw [charExtendZero_of_not_mem p hV _ _ x hx, mul_zero],
      mul_zero]

end
end
end AbsoluteGrothendieck.SenOperatorFreeProP.BB
