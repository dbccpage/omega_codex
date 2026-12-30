import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem a3_ab_cyc {A : Type} [CommGroup A] (n : ℕ) (a : A) (ha : a ^ n = 1) :
    ∃ ψ : Multiplicative (ZMod n) →* A, ψ (Multiplicative.ofAdd 1) = a := by
  let φ : ZMod n →+ Additive A := ZMod.lift n ⟨zmultiplesHom (Additive A) (Additive.ofMul a), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, ha, ofMul_one]⟩
  have h1 : φ 1 = Additive.ofMul a := by
    have h := ZMod.lift_coe n ⟨zmultiplesHom (Additive A) (Additive.ofMul a), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, ha, ofMul_one]⟩ 1
    rw [Int.cast_one] at h
    rw [show φ 1 = _ from h, zmultiplesHom_apply, one_zsmul]
  refine ⟨{ toFun := fun z => (φ z.toAdd).toMul
            map_one' := ?_
            map_mul' := fun y z => ?_ }, ?_⟩
  · rw [toAdd_one, map_zero, toMul_zero]
  · rw [toAdd_mul, map_add, toMul_add]
  · show (φ 1).toMul = a
    rw [h1, toMul_ofMul]

theorem a3_ab {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] {ι : Type} [Fintype ι] (x : ι → V) (hx : a3_Free p x)
    (w : V) (hw : ∀ l, IsHom p (⊤ : Subgroup V) l → l w = 0)
    (A : Type) [CommGroup A] [Finite A] (hA : IsPGroup p A) (f : V →* A)
    (hf : IsLocallyConstant f) : f w = 1 := by
  classical
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hA
  have hpow : ∀ a : A, a ^ (p ^ k) = 1 := fun a => by rw [← hk]; exact pow_card_eq_one'
  let e : ι → (⊤ : Subgroup V) := fun i => ⟨x i, Subgroup.mem_top _⟩
  have hG : AbsoluteGrothendieck.SecondMomentDistributions.MM.isAbelianPPowerBasis p (⊤ : Subgroup V) e := by
    intro m α
    obtain ⟨t, ⟨ht1, ht2⟩, hu⟩ := hx (Multiplicative (ZMod (p ^ m)))
      (AbsoluteGrothendieck.SecondMomentDistributions.MM.isPGroup_multiplicative_zmod_pow₃ p m) (fun i => Multiplicative.ofAdd (α i))
    refine ⟨t.comp (⊤ : Subgroup V).subtype,
      ⟨ht1.comp_continuous continuous_subtype_val, fun i => ht2 i⟩, fun t' ht' => ?_⟩
    have h := hu (t'.comp (Subgroup.topEquiv.symm : V ≃* (⊤ : Subgroup V)).toMonoidHom)
      ⟨ht'.1.comp_continuous (Continuous.subtype_mk continuous_id _), fun i => ht'.2 i⟩
    rw [← h]
    exact MonoidHom.ext fun y => rfl
  have hAb := (AbsoluteGrothendieck.SecondMomentDistributions.MM.hasAbelianisationCoordinates_of_isAbelianPPowerBasis p (V := (⊤ : Subgroup V)) isOpen_univ hG).2
  have hwN : w ∈ NN p k (⊤ : Subgroup V) :=
    ⟨Subgroup.mem_top _, fun lam hl => by rw [hw lam hl, norm_zero]; positivity⟩
  have hkill : ∀ t : V →* Multiplicative (ZMod (p ^ k)), IsLocallyConstant t → t w = 1 :=
    fun t ht => hAb k (t.comp (⊤ : Subgroup V).subtype)
      (ht.comp_continuous continuous_subtype_val) ⟨w, Subgroup.mem_top _⟩ hwN
  choose t ht _ using fun i => hx (Multiplicative (ZMod (p ^ k)))
    (AbsoluteGrothendieck.SecondMomentDistributions.MM.isPGroup_multiplicative_zmod_pow₃ p k)
    (fun j => Multiplicative.ofAdd (if j = i then (1 : ZMod (p ^ k)) else 0))
  choose ψ hψ using fun i => a3_ab_cyc (p ^ k) (f (x i)) (hpow _)
  have hap : ∀ v, (∏ i, (ψ i).comp (t i)) v = ∏ i, ψ i (t i v) := fun v => by
    rw [MonoidHom.finsetProd_apply]; rfl
  have hf' : f = ∏ i, (ψ i).comp (t i) := by
    obtain ⟨s, -, hs⟩ := hx A hA (fun i => f (x i))
    rw [hs f ⟨hf, fun _ => rfl⟩]
    refine (hs _ ⟨?_, fun j => ?_⟩).symm
    · let _ : TopologicalSpace A := ⊥
      have : DiscreteTopology A := ⟨rfl⟩
      rw [IsLocallyConstant.iff_continuous, show (⇑(∏ i, (ψ i).comp (t i)) : V → A) =
        fun v => ∏ i, ψ i (t i v) from funext hap]
      exact continuous_finsetProd _ fun i _ => ((ht i).1.comp (ψ i)).continuous
    · rw [hap, Finset.prod_eq_single j (fun i _ hi => by
        rw [(ht i).2 j, if_neg (Ne.symm hi), ofAdd_zero, map_one])
        (fun hj => absurd (Finset.mem_univ j) hj), (ht j).2 j, if_pos rfl, hψ]
  rw [hf', hap]
  exact Finset.prod_eq_one fun i _ => by rw [hkill _ (ht i).1, map_one]

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
