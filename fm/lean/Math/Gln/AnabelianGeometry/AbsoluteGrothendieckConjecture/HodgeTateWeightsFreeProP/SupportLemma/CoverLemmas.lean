import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.CoverStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.Support
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.Abelianisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.WholeGroup.WeightOne

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem kill_int (hp3 : 3 ≤ p) {G : Subgroup (padicInertiaSubgroup p)} (hG : IsOpen (G : Set (padicInertiaSubgroup p)))
    (c : ℂ_[p]) (hc : c ≠ 0) (j : ℤ)
    (h : ∀ σ ∈ G, σ • c = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ j * c) : j = 0 := by
  by_contra hj
  have hX0 : ∀ σ : padicInertiaSubgroup p, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 0 := fun σ =>
    ((inertiaCyclotomicChar p σ).isUnit.map (rankOneBaseCp p).ι).ne_zero
  have hsi : ∀ (σ : padicInertiaSubgroup p) (a : ℂ_[p]), σ • a⁻¹ = (σ • a)⁻¹ := fun σ a => smul_inv'' σ a
  rcases lt_or_gt_of_ne hj with hneg | hpos
  · set n := (-j).toNat with hn
    have hn' : ((n : ℕ) : ℤ) = -j := Int.toNat_of_nonneg (by omega)
    have hn0 : n ≠ 0 := by omega
    refine hc (AbsoluteGrothendieck.FreeProPHodgeTateWeights.W.eq_zero_of_cyclotomic_pow_mul_smul_eq_tate hp3 hG c n hn0 fun σ hσ => ?_)
    rw [h σ hσ, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (hX0 σ), hn', neg_add_cancel, zpow_zero,
      one_mul]
  · set n := j.toNat with hn
    have hn' : ((n : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have hn0 : n ≠ 0 := by omega
    have := AbsoluteGrothendieck.FreeProPHodgeTateWeights.W.eq_zero_of_cyclotomic_pow_mul_smul_eq_tate hp3 hG c⁻¹ n hn0 fun σ hσ => by
      rw [hsi, h σ hσ, mul_inv, ← zpow_neg, ← mul_assoc, ← zpow_natCast,
        ← zpow_add₀ (hX0 σ), hn', add_neg_cancel, zpow_zero, one_mul]
    exact hc (inv_eq_zero.1 this)

def cyclotomicLevelKer (n : ℕ) : Subgroup (padicInertiaSubgroup p) :=
  ((Units.map (PadicInt.toZModPow (p := p) n).toMonoidHom).comp (inertiaCyclotomicChar p)).ker

theorem cyclotomicLevelKer_open (n : ℕ) : IsOpen (cyclotomicLevelKer p n : Set (padicInertiaSubgroup p)) := by
  have hlc : IsLocallyConstant fun σ : padicInertiaSubgroup p =>
      PadicInt.toZModPow n ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) :=
    (isLocallyConstant_fun_toZModPow p n).comp_continuous (inertiaCyclotomicChar_cont (p := p))
  have : (cyclotomicLevelKer p n : Set (padicInertiaSubgroup p)) =
      (fun σ : padicInertiaSubgroup p => PadicInt.toZModPow n ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])) ⁻¹' {1} := by
    ext σ
    simp only [cyclotomicLevelKer, SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply,
      Set.mem_preimage, Set.mem_singleton_iff, Units.ext_iff, Units.coe_map, Units.val_one]
    rfl
  rw [this]
  exact hlc.isOpen_fiber 1

theorem smul_root_eq_of_mem_cyclotomicLevelKer (n : ℕ) (σ : padicInertiaSubgroup p) (hσ : σ ∈ cyclotomicLevelKer p (n + 1)) (ζ : ℂ_[p])
    (hζ : ζ ^ (p ^ (n + 1)) = 1) : σ • ζ = ζ := by
  have h1 : PadicInt.toZModPow (n + 1) ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    have := congrArg (fun u : (ZMod (p ^ (n + 1)))ˣ => (u : ZMod (p ^ (n + 1)))) hσ
    simpa using this
  have hlt : 1 < p ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt
  have : Fact (1 < p ^ (n + 1)) := ⟨hlt⟩
  rw [inertiaCyclotomicChar_cyc (n + 1) ζ hζ σ, h1, ZMod.val_one, pow_one]

theorem levelSubgroup_conj_mem {F : Type} [Group F] [TopologicalSpace F] (m : ℕ) (g u : F)
    (hu : u ∈ zmodPrimePowHomKernel p F m) : g * u * g⁻¹ ∈ zmodPrimePowHomKernel p F m := by
  refine Subgroup.mem_iInf.2 fun f => ?_
  have := Subgroup.mem_iInf.1 hu f
  rw [MonoidHom.mem_ker] at this ⊢
  rw [map_mul, map_mul, this, mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem levelSubgroup_isOpen (hab : abelianizationCoordinates p) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F]
    [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F) (hHyp : isMarkedHodgeTateFreeProPAction p H0 F x y ρ)
    (m : ℕ) : IsOpen (zmodPrimePowHomKernel p F m : Set F) := by
  obtain ⟨α, β, hα, hβ, hαx, hαy, hβx, hβy⟩ := hab H0 F x y ρ hHyp
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let r : ℤ_[p] →+ ZMod (p ^ m) := (PadicInt.toZModPow (p := p) m).toAddMonoidHom
  let fα : F →* Multiplicative (ZMod (p ^ m)) :=
    (AddMonoidHom.toMultiplicative r).comp (addHomToMonoidHom p α hα)
  let fβ : F →* Multiplicative (ZMod (p ^ m)) :=
    (AddMonoidHom.toMultiplicative r).comp (addHomToMonoidHom p β hβ)
  have hlα : IsLocallyConstant fun g => PadicInt.toZModPow m (α g) :=
    (isLocallyConstant_fun_toZModPow p m).comp_continuous hα.1
  have hlβ : IsLocallyConstant fun g => PadicInt.toZModPow m (β g) :=
    (isLocallyConstant_fun_toZModPow p m).comp_continuous hβ.1
  have hoα : IsOpen (fα.ker : Set F) := by
    have : (fα.ker : Set F) = (fun g => PadicInt.toZModPow m (α g)) ⁻¹' {0} := by
      ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage,
        Set.mem_singleton_iff]; rfl
    rw [this]; exact hlα.isOpen_fiber 0
  have hoβ : IsOpen (fβ.ker : Set F) := by
    have : (fβ.ker : Set F) = (fun g => PadicInt.toZModPow m (β g)) ⁻¹' {0} := by
      ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage,
        Set.mem_singleton_iff]; rfl
    rw [this]; exact hlβ.isOpen_fiber 0
  refine Subgroup.isOpen_mono (H₁ := fα.ker ⊓ fβ.ker) ?_ (hoα.inter hoβ)
  intro u hu
  obtain ⟨huα, huβ⟩ := hu
  have huα' : PadicInt.toZModPow m (α u) = 0 := huα
  have huβ' : PadicInt.toZModPow m (β u) = 0 := huβ
  refine Subgroup.mem_iInf.2 fun f => ?_
  rw [MonoidHom.mem_ker]
  have hpg : IsPGroup p (Multiplicative (ZMod (p ^ m))) := by
    apply IsPGroup.of_card (n := m)
    rw [show Nat.card (Multiplicative (ZMod (p ^ m))) = Nat.card (ZMod (p ^ m)) from rfl,
      Nat.card_zmod]
  let f' : F →* Multiplicative (ZMod (p ^ m)) :=
    { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd (f.1 x) *
        PadicInt.toZModPow m (α g) + Multiplicative.toAdd (f.1 y) * PadicInt.toZModPow m (β g))
      map_one' := by
        have h1 : α 1 = 0 := congrArg Multiplicative.toAdd (addHomToMonoidHom p α hα).map_one
        have h2 : β 1 = 0 := congrArg Multiplicative.toAdd (addHomToMonoidHom p β hβ).map_one
        simp [h1, h2]
      map_mul' := fun g h => by
        simp only [hα.2, hβ.2, map_add]
        rw [← ofAdd_add]; congr 1; ring }
  have hl' : IsLocallyConstant f' :=
    (hlα.comp₂ hlβ fun a b => Multiplicative.ofAdd
      (Multiplicative.toAdd (f.1 x) * a + Multiplicative.toAdd (f.1 y) * b))
  obtain ⟨g0, -, hg0⟩ := hHyp.2.1.2 _ hpg (f.1 x) (f.1 y)
  have e1 : f.1 = g0 := hg0 f.1 ⟨f.2, rfl, rfl⟩
  have e2 : f' = g0 := hg0 f' ⟨hl', by
    show Multiplicative.ofAdd _ = _
    rw [hαx, hβx, map_one, map_zero, mul_one, mul_zero, add_zero]; rfl, by
    show Multiplicative.ofAdd _ = _
    rw [hαy, hβy, map_one, map_zero, mul_one, mul_zero, zero_add]; rfl⟩
  rw [e1, ← e2]
  show Multiplicative.ofAdd _ = 1
  rw [huα', huβ', mul_zero, mul_zero, add_zero]; rfl

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
