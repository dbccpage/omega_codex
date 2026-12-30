import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FittingAssembly
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Fields

noncomputable section

namespace ArtinSoluble.Z

open Iwasawa

attribute [local instance] instFintypeQuot

variable {p : ℕ} [Fact p.Prime] {B : Base p} {D : R.Setting p} {L L₁ : LimitField p} {S S' : Set (Place p)} {X : R.Slice D}

theorem reached_of_G (h : G.Reached D L) : Reached D L := by
  induction h with
  | K => exact reached_K D
  | Kω => exact reached_Kω D
  | step _ a b c ih => exact ih.step a b c

namespace Tower

variable {A : Type} [CommRing A] (T : Tower B D A) (h : Reached D L) (h₁ : Reached D L₁)

theorem conj (z : OneFormMeasureTheorem B) (t) {g : 𝔾 p} (hK : g ∈ D.K) (hg : ∀ x ∈ L.toSubgroup, g * x * g⁻¹ ∈ L.toSubgroup)
    (e : ∀ w, g • w ∈ S' ↔ w ∈ S) (hS : IsLevel L S) (hR : D.R ⊆ S) :
    push A (Cl.conj g hg fun w => (e w).1) (T.Θ h t false S) = T.Θ h t false S' := by
  have e' : ∀ w, w ∈ S' ↔ g⁻¹ • w ∈ S := fun w => by simp [← e]
  have hS' : IsLevel L S' := by
    refine ⟨⟨fun x hx w hw => ?_, hS.finite.subset ?_⟩, fun w hw => (e' w).2 (hS.pPlaces_subset (by simpa))⟩
    · simpa [e', mul_smul] using hS.stable (g⁻¹ * x * g) ((conj_mem_iff (L := L) hg _).1 (by simpa [mul_assoc])) _ ((e' w).1 hw)
    · rintro _ ⟨w, hw, rfl⟩; exact ⟨_, (e' w).1 hw, by simp⟩
  have a := T.at h z hS hR
  rw [Θ, Θ, a.push (eta_unr _ _ hS.pPlaces_subset) unrOut_toCl, Family.conj ((T.fam _ (reached_K D)).le_E g hK) hg (T.isConj h hK hg) a
    (T.at h z hS' fun w hw => (e' w).2 (hR (D.R_primeSet.stable _ (D.K_le_F (inv_mem hK)) w hw))) e
    (eta_unr _ _ hS'.pPlaces_subset) unrOut_toCl]
  congr 1 <;> refine DFunLike.ext _ _ fun x => ?_
  · change eta D false le_rfl (incl h.le x) = eta D false le_rfl (⟨g, hK⟩ * incl h.le x * ⟨g, hK⟩⁻¹)
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

theorem artin_prod [PComplete p A] (z : OneFormMeasureTheorem B) (t) (le : L₁ ≤ L) [IsFiniteZpModule p (Cl L.toSubgroup S)] (hS : IsLevel L S) (hR : D.R ⊆ S)
    {C σ : Type} [CommRing C] [IsDomain C] (j : A →+* C) (J : Ideal C) [IsAdicComplete J C] (hp : (p : C) ∈ J) [Fintype σ]
    (η : σ → Cl L.toSubgroup S →* Cˣ) (hη : ∀ i, AdicCont J (η i)) (inj : Function.Injective η)
    (hσ : Fintype.card σ = L₁.toSubgroup.relIndex L) (h1 : ∀ i, ∀ g ∈ L₁, η i (cl L S g) = 1) :
    mapCoeff _ j (push A (Cl.map (K := L.toSubgroup) (L := L₁.toSubgroup) le (subset_refl S)) (T.Θ h₁ t false S)) =
      ∏ i, Iwasawa.twist J hp (η i) (hη i) (mapCoeff _ j (T.Θ h t false S)) := by
  let U := clSub L L₁ S
  let α (i) : _ ⧸ U.toSubgroup →* C := (Units.coeHom C).comp (QuotientGroup.lift _ (η i) <| by
    rintro _ ⟨g, hg, rfl⟩; simpa using h1 i g hg)
  have hα : Function.Injective α := fun i k e => inj (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun e (g : _ ⧸ U.toSubgroup)))
  have hU : U.toSubgroup.comap (toCl _ S).toMonoidHom = L₁.toSubgroup.subgroupOf L :=
    Eq.symm <| (Subgroup.le_comap_map _ _).eq_of_not_lt fun lt => (Subgroup.index_strictAnti lt).not_ge <| by
      rw [Subgroup.index_comap_of_surjective _ (toCl_surjective _ _)]
      exact hσ.ge.trans ((card_le_of_injective hα).trans Fintype.card_eq_nat_card.le)
  rw [T.artin h h₁ z t le hS hR hU, map_groupDet, groupDet_eq_prod (algebraMap C _) hα ((card_eq_relIndex hU).trans hσ.symm)]
  have := isAdicComplete (Cl L.toSubgroup S) J hp
  refine Finset.prod_congr rfl fun i _ => sum_parts U (adicIdeal _ J) (mapCoeff _ j)
    ((Iwasawa.twist J hp (η i) (hη i)).toRingHom.comp (mapCoeff _ j)) ((algebraMap C _).toMonoidHom.comp (α i)) ?_ (by simp)
    (by simp [α, mul_comm]) _
  convert adicCont_univChar (Cl L.toSubgroup S) J hp
  exact MonoidHom.ext fun g => Units.ext (mapCoeff_of j g)

end Tower

namespace Imports

variable (I : Imports B X)

open Classical in
def measuresG : G.Measures X where
  Θ t b L := if h : Reached D L then I.Θ h t b else 0
  H L := if h : Reached D L then (I.fam L h).H else 0

theorem ΘG (h : Reached D L) (t b) : I.measuresG.Θ t b L = I.Θ h t b := dif_pos h
theorem measuresG_H_eq_fam_H (h : Reached D L) : I.measuresG.H L = (I.fam L h).H := dif_pos h

theorem normRelG (z : OneFormMeasureTheorem B) (z3 : KatzThetaProperties B) (h : Reached D L) (t b) : (I.measuresG.sys t b L h.le).NormRel D.pR := by
  rw [G.Measures.sys, I.ΘG h, I.measuresG_H_eq_fam_H h]; exact I.normRel_theta_eulerPoly z z3 h t b

include I in
theorem even_r₂ : Even (numComplexPlaces D.K D.c) := by
  have : Nat.card {σ : 𝔾 p ⧸ D.K.toSubgroup // D.c⁻¹ * (σ.out⁻¹ * complexConjugation p * σ.out) ∉ D.K} = D.K.toSubgroup.index :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun σ h => D.Kc_totallyComplex σ.out⁻¹ (by simpa using D.mem_Kc.2 (.inr h)))
  have e := I.eight_dvd
  rw [numComplexPlaces, this, Nat.even_iff]; omega

def toG (z : OneFormMeasureTheorem B) (z3 : KatzThetaProperties B) := G.Imports.mk I.measuresG
  (Θ_K := fun t b => (I.ΘG _ t b).trans (funext (I.Θ_eq t b)).symm)
  (H_K := (I.measuresG_H_eq_fam_H _).trans I.H_eq.symm)
  (Θ_layer := fun t L h => (I.ΘG _ t false).trans (funext (I.ΘL_eq t L (reached_of_safe h))).symm)
  (H_layer := fun L h => (I.measuresG_H_eq_fam_H _).trans (I.LayerObject_eq_family L (reached_of_safe h)).symm)
  (roots := fun L h w hw k _ j α _ e => by
    rw [I.measuresG_H_eq_fam_H (reached_of_G h), I.roots L _ w hw k j (Finset.univ.val.map α) (by rw [← I.H_eq, e]; simp [ofRoots])]
    simp [ofRoots])
  (normRel := fun t _ _ h => I.normRelG z z3 (reached_of_G h) t false)
  (conj := fun t L h g hK hg S S' e hS hR => by rw [I.ΘG (reached_of_G h)]; exact I.conj _ z t hK hg e hS hR)
  (artin := fun t L L' le h h' S _ hS hR C _ _ j J _ hp σ _ η hη _ inj hσ h1 => by
    rw [I.ΘG (reached_of_G h), I.ΘG (reached_of_G h')]
    exact I.artin_prod _ _ z t le hS hR j J hp η hη inj hσ h1)
  (fe := fun t L h S k hS => by
    rw [I.ΘG (reached_of_G h.reached)]
    exact I.flip z3 _ t false h.conj_mem h.reached.N_le hS.level hS.R_subset k hS.deep)
  (sign := fun t b S q hS hq only => by
    rw [I.Θ_eq]
    refine z3.sign _ _ _ _ (I.polarised _ _ (fun _ => D.conj_mem_K D.c_mem_F) (D.N_le_K D.c_sq)) (I.measures _ _) t _
      (eta_central b _) S (hS.cStable.mem_of_c_smul hS.level.stable) hS.level
      (I.level _ (reached_K D) ▸ Set.union_subset hS.level.pPlaces_subset hS.R_subset) 1 (fun _ => q.w)
      ⟨fun _ => ⟨hq, (G.probe_line_and_inert q .K).2⟩, fun w hw => ⟨0, only w hw.1 hw.2⟩, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
      (fun _ => q.isDeep.deep) I.even_r₂.add_one _ _ fun g hg => ?_
    rw [cl_of_mem (K := D.K.toSubgroup) hg, cl_of_mem (K := D.K.toSubgroup) (D.conj_mem_K D.c_mem_F hg)]
    exact D.toT_cK_eq_inv ⟨g, hg⟩)

end Imports

end ArtinSoluble.Z
