import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SeparatedSurjectiveStatements
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceMagnusMap
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationCharacteristic
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.AugmentationNilpotent

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps SurfaceMagnusMaps

namespace GroupAlgebraCard

theorem card_alg (p : ℕ) [NeZero p] (Q : Type) [Group Q] [Finite Q] :
    Nat.card (MonoidAlgebra (ZMod p) Q) = p ^ Nat.card Q := by
  rw [Nat.card_congr (MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite), Nat.card_fun,
    Nat.card_zmod]

end GroupAlgebraCard

theorem s2Meet : SurfaceStepsMeetTrivial := by
  intro p _ _ g _ F _ _ x hF w hw
  have := hF.prop.grp; have := hF.prop.compact; have := hF.prop.t2; have := hF.prop.td
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [eq_bot_iff]
  intro f hf
  rw [Subgroup.mem_bot]
  by_contra hne
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := F)
    (isOpen_compl_singleton (x := f)) (Set.mem_compl_singleton_iff.mpr (Ne.symm hne))
  let U : Subgroup F := H.toSubgroup
  have hUo : IsOpen (U : Set F) := H.isOpen'
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  have hQ : IsPGroup p (F ⧸ U) := hF.prop.pgroup U hUo
  let R := MonoidAlgebra (ZMod p) (F ⧸ U)
  have : Finite R := Finite.of_equiv _ (MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite).symm
  let u : (F ⧸ U) →* Rˣ := (MonoidAlgebra.of (ZMod p) (F ⧸ U)).toHomUnits
  obtain ⟨M, hM⟩ := PGroupAugmentationNilpotent.nil u p ⟨_, GroupAlgebraCard.card_alg p _⟩ hQ
  let uu : SL g → Rˣ := fun i => u (QuotientGroup.mk' U (x i))
  have hMn : M ≤ w * M := Nat.le_mul_of_pos_left M hw
  have hpR : (p : R) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) R), ZMod.natCast_self, map_zero]
  have hpow : ∀ i, ((uu i : R) - 1) ^ (w * M) = 0 := fun i => by
    have := hM (List.replicate (w * M) (QuotientGroup.mk' U (x i)))
      (by rw [List.length_replicate]; exact hMn)
    rwa [List.map_replicate, List.prod_replicate] at this
  have hrel : FreeGroup.lift uu (surfaceWord g) = 1 := by
    have := CharacteristicSteps.lift_comp x (u.comp (QuotientGroup.mk' U)) (surfaceWord g)
    rw [hF.rel _ (Set.mem_singleton _), map_one] at this
    exact this
  have h1 : ∀ (k : ℕ) (e : List (SL g)), w * M ≤ k + w * e.length →
      (p : R) ^ k * (e.map fun i => (uu i : R) - 1).prod = 0 := by
    intro k e he
    rcases k with _ | k
    · rw [pow_zero, one_mul]
      have hle : M ≤ e.length :=
        Nat.le_of_mul_le_mul_left (by omega) hw
      have := hM (e.map fun i => QuotientGroup.mk' U (x i)) (by rw [List.length_map]; exact hle)
      rwa [List.map_map] at this
    · rw [hpR, zero_pow (Nat.succ_ne_zero k), zero_mul]
  have h2 : SatisfiesSurfaceRelator g (w * M) (fun i => (uu i : R) - 1) := surfaceRelations_units_sub_one g (w * M) uu hrel hpow
  let ψ := sqLift p g w (w * M) (fun i => (uu i : R) - 1) h1 h2
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF (w * M)
  have hfn : f ∈ SurfaceMagnusStep p g w x (w * M) := (Subgroup.mem_iInf.mp hf) (w * M)
  rw [step_eq p x hF (w * M) φ hφ, MonoidHom.mem_ker] at hfn
  let χ1 : F →* Rˣ := (Units.map ψ.toMonoidHom).comp φ
  let χ2 : F →* Rˣ := u.comp (QuotientGroup.mk' U)
  have hχ : χ1 = χ2 := ExistUniq.eq x hF.dense χ1 χ2
    (Subgroup.isOpen_mono (fun a ha => by
      rw [MonoidHom.mem_ker] at ha ⊢
      simp only [χ1, MonoidHom.comp_apply, ha, map_one]) hφ.1)
    (Subgroup.isOpen_mono (fun a ha => by
      have hq : QuotientGroup.mk' U a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
      rw [MonoidHom.mem_ker]
      show u (QuotientGroup.mk' U a) = 1
      rw [hq, map_one]) hUo)
    (fun i => Units.ext (by
      show ψ ((φ (x i) : (SurfaceWordRing p g w (w * M))ˣ) : SurfaceWordRing p g w (w * M)) = ((uu i : Rˣ) : R)
      rw [hφ.2 i, map_add, map_one, sqLift_X, add_sub_cancel]))
  have h3 : χ2 f = 1 := by
    rw [← hχ]; simp only [χ1, MonoidHom.comp_apply, hfn, map_one]
  have h4 : QuotientGroup.mk' U f = 1 := by
    have := congrArg Units.val h3
    rw [Units.val_one] at this
    apply MonoidAlgebra.of_injective (R := ZMod p)
    rw [map_one]
    exact this
  exact hH ((QuotientGroup.eq_one_iff f).mp h4) rfl

end MagnusFiltration
end PadicSections
