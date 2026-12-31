import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.Statement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DiamondGroupSplitting
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)

theorem const_ev {α : Type} [Finite α] (s : ℕ → α) : ∃ c, ∀ᶠ n in NatHyperfilter₂, s n = c := by
  by_contra h
  have h2 : ∀ c, ∀ᶠ n in NatHyperfilter₂, s n ≠ c := fun c =>
    (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (fun hc => h ⟨c, hc⟩)
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 h2).exists
  exact hn (s n) rfl

variable [CanP] {B : Base} {D D' : Datum B}

omit [CanP] in
theorem q_above (hF : D.F ≤ D'.F) (v : RamanujanSelberg.Pl D.F) : ∃ v0 : RamanujanSelberg.Pl D'.F, PlaceLiesAbove v0 v := by
  obtain ⟨P, hP, hv⟩ := ArtinGaloisProofs.F13_zero.lies_ex v
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.F13_zero.exists_place_under_of_le hF v P hP hv
  exact ⟨w, P, hP, hw, hv⟩

variable {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f) [NeZero f]

theorem index (hT : ArtinGalois.Fam.WeightGaloisAction.PTorsor) : ∃ e : Fin D.r × ZMod f ≃ Fin D'.r, (∀ x, Y.L.ρ (e x) = x.1) ∧
    ∀ i g, ∀ᶠ n in NatHyperfilter₂, MvP Y.γ (D'.q (e (i, g)) n) (D'.q (e (i, g + 1)) n) := by
  have h1 : ∀ᶠ n in NatHyperfilter₂, ∃ s : Fin D.r × ZMod f → Fin D'.r, Function.Bijective s ∧ (∀ x, Y.L.ρ (s x) = x.1) ∧
      ∀ i g, MvP Y.γ (D'.q (s (i, g)) n) (D'.q (s (i, g + 1)) n) := by
    filter_upwards [Y.L.hR] with n hn
    obtain ⟨hov, hall, hspl, -, -⟩ := hn
    have key : ∀ i : Fin D.r, ∃ s : ZMod f → Fin D'.r, Function.Injective s ∧ (∀ g, Y.L.ρ (s g) = i) ∧
        (∀ i', Y.L.ρ i' = i → ∃ g, s g = i') ∧ ∀ g, MvP Y.γ (D'.q (s g) n) (D'.q (s (g + 1)) n) := by
      intro i
      obtain ⟨v0, hv0⟩ := q_above Y.L.hF (D.q i n)
      obtain ⟨t, -, hinj, hiff, hmv⟩ := hT B D D' A A' f Y (D.q i n) (fun P hP => hspl i P hP) v0 hv0
      choose s hs using fun g => hall i (t g) ((hiff _).2 ⟨g, rfl⟩)
      refine ⟨s, fun a b hab => hinj ?_, fun g => (hs g).1, fun i' hi' => ?_, fun g => ?_⟩
      · rw [(hs a).2, (hs b).2, hab]
      · obtain ⟨g, hg⟩ := (hiff (D'.q i' n)).1 (hi' ▸ (hov i').1)
        refine ⟨g, ?_⟩
        have hq : D'.q (s g) n = D'.q i' n := (hs g).2.symm.trans hg
        exact (Prod.ext_iff.1 (D'.hq (a₁ := (s g, n)) (a₂ := (i', n)) hq)).1
      · rw [← (hs g).2, ← (hs (g + 1)).2]; exact hmv g
    choose s hinj hρ hsur hmv using key
    refine ⟨fun x => s x.1 x.2, ⟨fun x y hxy => ?_, fun i' => ?_⟩, fun x => hρ _ _, hmv⟩
    · obtain ⟨i, g⟩ := x
      obtain ⟨j, g'⟩ := y
      have hij : i = j := by rw [← hρ i g, ← hρ j g']; exact congrArg Y.L.ρ hxy
      subst hij
      exact congrArg _ (hinj i hxy)
    · obtain ⟨g, hg⟩ := hsur _ i' rfl
      exact ⟨(Y.L.ρ i', g), hg⟩
  obtain ⟨N, ⟨s0, hs0⟩⟩ := h1.exists
  obtain ⟨c, hc⟩ := const_ev fun n => if h : ∃ s : Fin D.r × ZMod f → Fin D'.r, Function.Bijective s ∧
      (∀ x, Y.L.ρ (s x) = x.1) ∧ ∀ i g, MvP Y.γ (D'.q (s (i, g)) n) (D'.q (s (i, g + 1)) n) then h.choose else s0
  have h2 : ∀ᶠ n in NatHyperfilter₂, Function.Bijective c ∧
      (∀ x, Y.L.ρ (c x) = x.1) ∧ ∀ i g, MvP Y.γ (D'.q (c (i, g)) n) (D'.q (c (i, g + 1)) n) := by
    filter_upwards [h1, hc] with n a b
    rw [dif_pos a] at b
    exact b ▸ a.choose_spec
  obtain ⟨M, hM1, hM2, -⟩ := h2.exists
  exact ⟨Equiv.ofBijective c hM1, hM2, fun i g => h2.mono fun n h => h.2.2 i g⟩

omit [CanP] in
theorem fibre {r r' : ℕ} {G : Type} [Fintype G] {M : Type} [AddCommMonoid M] (ρ : Fin r' → Fin r)
    (e : Fin r × G ≃ Fin r') (he : ∀ x, ρ (e x) = x.1) (z : Fin r' → M) (i : Fin r) :
    ∑ i' with ρ i' = i, z i' = ∑ g, z (e (i, g)) := by
  rw [Finset.sum_filter, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun g _ => if_pos (he _)
  · intro j _ hj
    exact Finset.sum_eq_zero fun g _ => if_neg fun h => hj ((he (j, g)).symm.trans h)
  · simp

def coord {r r' p : ℕ} [Fact p.Prime] {G : Type} (e : Fin r × G ≃ Fin r') :
    Multiplicative (Fin r' → ℤ_[p]) ≃ₜ* (G → Multiplicative (Fin r → ℤ_[p])) where
  toFun d g := Multiplicative.ofAdd fun i => d.toAdd (e (i, g))
  invFun u := Multiplicative.ofAdd fun i' => (u (e.symm i').2).toAdd (e.symm i').1
  left_inv d := by
    apply Multiplicative.toAdd.injective
    funext i'
    simp
  right_inv u := by
    funext g
    apply Multiplicative.toAdd.injective
    funext i
    simp
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun g => continuous_ofAdd.comp
    (continuous_pi fun i => (continuous_apply _).comp continuous_toAdd)
  continuous_invFun := continuous_ofAdd.comp
    (continuous_pi fun i' => (continuous_apply _).comp (continuous_toAdd.comp (continuous_apply _)))

omit [CanP] in
theorem coord_single {r r' p : ℕ} [Fact p.Prime] {G : Type} (e : Fin r × G ≃ Fin r') (i : Fin r) (g h : G) (z : ℤ_[p]) :
    coord e (Multiplicative.ofAdd (Pi.single (e (i, g)) z)) h =
      Multiplicative.ofAdd (if h = g then Pi.single i z else 0) := by
  apply Multiplicative.toAdd.injective
  funext j
  show (Pi.single (e (i, g)) z : Fin r' → ℤ_[p]) (e (j, h)) = _
  by_cases hh : h = g <;> by_cases hj : j = i <;> simp [hh, hj]

end ArtinGaloisProofs.DiamondGroupSplitting

namespace ArtinGalois.Fam.WeightGaloisAction
open ArtinGalois.Fam

theorem pD_holds : ArtinGalois.Fam.WeightGaloisAction.SplitDiamondGroupPower := by
  unfold ArtinGalois.Fam.WeightGaloisAction.SplitDiamondGroupPower
  intro _ B D D' A A' f Y _ hT
  obtain ⟨e, hρ, hmv⟩ := ArtinGaloisProofs.DiamondGroupSplitting.index Y hT
  refine ⟨ArtinGaloisProofs.DiamondGroupSplitting.coord e, fun d => ?_, fun d => ?_⟩
  · let sh : (ZMod f → Dg D) →* (ZMod f → Dg D) :=
      { toFun := fun u g => u (g - 1), map_one' := rfl, map_mul' := fun _ _ => rfl }
    let F2 : Dg D' →* WeightGroup D' × Dg D' := (MonoidHom.inr _ _).comp
      ((ArtinGaloisProofs.DiamondGroupSplitting.coord e).toMulEquiv.symm.toMonoidHom.comp (sh.comp (ArtinGaloisProofs.DiamondGroupSplitting.coord e).toMulEquiv.toMonoidHom))
    suffices hs : ∀ i' z, Y.σ.comp (MonoidHom.inr _ _) (Multiplicative.ofAdd (Pi.single i' z)) =
        F2 (Multiplicative.ofAdd (Pi.single i' z)) by
      have hd : d = ∏ i', Multiplicative.ofAdd (Pi.single i' (d.toAdd i')) := by
        rw [← ofAdd_sum, Finset.univ_sum_single]; rfl
      show Y.σ.comp (MonoidHom.inr _ _) d = F2 d
      rw [hd, map_prod, map_prod]
      exact Finset.prod_congr rfl fun i' _ => hs i' _
    intro i' z
    obtain ⟨⟨i, g⟩, rfl⟩ := e.surjective i'
    show Y.σ (1, Multiplicative.ofAdd (Pi.single (e (i, g)) z)) = (1, (ArtinGaloisProofs.DiamondGroupSplitting.coord e).symm
      fun h => ArtinGaloisProofs.DiamondGroupSplitting.coord e (Multiplicative.ofAdd (Pi.single (e (i, g)) z)) (h - 1))
    rw [Y.σD _ _ (hmv i g) z]
    refine Prod.ext rfl ?_
    refine ((ArtinGaloisProofs.DiamondGroupSplitting.coord e).symm_apply_apply _).symm.trans (congrArg _ (funext fun h => ?_))
    rw [ArtinGaloisProofs.DiamondGroupSplitting.coord_single, ArtinGaloisProofs.DiamondGroupSplitting.coord_single]
    simp only [sub_eq_iff_eq_add]
    congr
  · obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective d
    rw [Y.L.νD z]
    apply Multiplicative.toAdd.injective
    funext i
    rw [toAdd_prod, Finset.sum_apply]
    exact ArtinGaloisProofs.DiamondGroupSplitting.fibre Y.L.ρ e hρ z i

end ArtinGalois.Fam.WeightGaloisAction
