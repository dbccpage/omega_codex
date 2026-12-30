import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.SmallElements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem smul_cont (x : MultiplicativePadicPlane p) :
    Continuous fun c : ℤ_[p] => Multiplicative.ofAdd (c • Multiplicative.toAdd x) :=
  continuous_ofAdd.comp (continuous_id.smul continuous_const)

theorem ofAdd_smul_mem_of_isOpen (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) {x : MultiplicativePadicPlane p} (hx : x ∈ V)
    (c : ℤ_[p]) : Multiplicative.ofAdd (c • Multiplicative.toAdd x) ∈ V := by
  have hcl : IsClosed (V : Set (MultiplicativePadicPlane p)) := V.isClosed_of_isOpen hV
  refine PadicInt.denseRange_natCast.induction_on
    (p := fun c => Multiplicative.ofAdd (c • Multiplicative.toAdd x) ∈ V) c
    (hcl.preimage (smul_cont x)) (fun n => ?_)
  have e : Multiplicative.ofAdd ((n : ℤ_[p]) • Multiplicative.toAdd x) = x ^ n := by
    rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, ofAdd_toAdd]
  show Multiplicative.ofAdd ((n : ℤ_[p]) • Multiplicative.toAdd x) ∈ V
  rw [e]; exact V.pow_mem hx n

theorem plane_isHom_map_smul (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) {lam : MultiplicativePadicPlane p → ℤ_[p]}
    (hlam : IsHom p V lam) {x : MultiplicativePadicPlane p} (hx : x ∈ V) (c : ℤ_[p]) :
    lam (Multiplicative.ofAdd (c • Multiplicative.toAdd x)) = c * lam x := by
  have hc2 : Continuous fun c : ℤ_[p] => lam (Multiplicative.ofAdd (c • Multiplicative.toAdd x)) :=
    hlam.1.comp_continuous (smul_cont x) (fun c => ofAdd_smul_mem_of_isOpen V hV hx c)
  refine PadicInt.denseRange_natCast.induction_on
    (p := fun c => lam (Multiplicative.ofAdd (c • Multiplicative.toAdd x)) = c * lam x) c
    (isClosed_eq hc2 (continuous_id.mul continuous_const)) (fun n => ?_)
  show lam (Multiplicative.ofAdd ((n : ℤ_[p]) • Multiplicative.toAdd x)) = (n : ℤ_[p]) * lam x
  rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, ofAdd_toAdd, plane_isHom_map_pow hlam hx]

def plM (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) :
    Submodule ℤ_[p] (AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) where
  carrier := {v | Multiplicative.ofAdd v ∈ V}
  add_mem' := fun {a b} ha hb => by
    show Multiplicative.ofAdd (a + b) ∈ V
    rw [ofAdd_add]; exact V.mul_mem ha hb
  zero_mem' := by
    show Multiplicative.ofAdd (0 : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) ∈ V
    rw [ofAdd_zero]; exact V.one_mem
  smul_mem' := fun c v hv => by
    show Multiplicative.ofAdd (c • v) ∈ V
    simpa only [toAdd_ofAdd] using ofAdd_smul_mem_of_isOpen V hV (x := Multiplicative.ofAdd v) hv c

theorem mem_plM {V : Subgroup (MultiplicativePadicPlane p)} {hV : IsOpen (V : Set (MultiplicativePadicPlane p))} {v : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)} :
    v ∈ plM V hV ↔ Multiplicative.ofAdd v ∈ V := Iff.rfl

def plL (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) (h : ℕ) (π : Fin h → MultiplicativePadicPlane p → ℤ_[p])
    (hπ : ∀ i, IsHom p V (π i)) : plM V hV →ₗ[ℤ_[p]] (Fin h → ℤ_[p]) where
  toFun v i := π i (Multiplicative.ofAdd (v : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)))
  map_add' a b := by
    funext i
    show π i (Multiplicative.ofAdd ((a : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) + b)) =
      π i (Multiplicative.ofAdd (a : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2))) +
        π i (Multiplicative.ofAdd (b : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)))
    rw [ofAdd_add]; exact (hπ i).2 _ a.2 _ b.2
  map_smul' c v := by
    funext i
    show π i (Multiplicative.ofAdd (c • (v : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)))) =
      c * π i (Multiplicative.ofAdd (v : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)))
    have := plane_isHom_map_smul V hV (hπ i) (x := Multiplicative.ofAdd (v : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2))) v.2 c
    simpa only [toAdd_ofAdd] using this

theorem plM_finite (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) :
    Module.Finite ℤ_[p] (plM V hV) :=
  Module.Finite.of_injective (plM V hV).subtype Subtype.val_injective

theorem le_two_of_surjective_homs (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) (h : ℕ)
    (π : Fin h → MultiplicativePadicPlane p → ℤ_[p]) (hπ : ∀ i, IsHom p V (π i))
    (hs : ∀ a : Fin h → ℤ_[p], ∃ x ∈ V, ∀ i, π i x = a i) : h ≤ 2 := by
  have := plM_finite V hV
  have hsurj : Function.Surjective (plL V hV h π hπ) := by
    intro a
    obtain ⟨x, hx, hxa⟩ := hs a
    refine ⟨⟨Multiplicative.toAdd x, by rw [mem_plM, ofAdd_toAdd]; exact hx⟩, ?_⟩
    funext i
    show π i (Multiplicative.ofAdd (Multiplicative.toAdd x)) = a i
    rw [ofAdd_toAdd]; exact hxa i
  have h1 := LinearMap.finrank_le_finrank_of_surjective hsurj
  have h2 := Submodule.finrank_le (plM V hV)
  rw [Module.finrank_fin_fun] at h1
  have h3 : Module.finrank ℤ_[p] (AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) = 2 := Module.finrank_fin_fun ℤ_[p]
  omega

theorem plane_hasLinearRankGrowth (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) : HasLinearRankGrowth p V := by
  refine ⟨2, fun V' hV' hle h π hπ => ?_⟩
  have hh := le_two_of_surjective_homs V' hV' h π hπ.1 hπ.2.1
  have : Finite (MultiplicativePadicPlane p ⧸ V') := Subgroup.quotient_finite_of_isOpen V' hV'
  have hi := Subgroup.index_ne_zero_of_finite (H := V')
  have hm := Subgroup.relIndex_mul_index hle
  have hr : V'.relIndex V ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact hi hm.symm
  omega

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
