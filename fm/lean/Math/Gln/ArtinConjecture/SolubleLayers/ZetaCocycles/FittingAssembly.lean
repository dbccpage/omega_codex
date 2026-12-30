import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TowerIdentities
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Ramified
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.EulerPolynomials

noncomputable section

namespace ArtinSoluble.Z

open Iwasawa

variable {p : ℕ} [Fact p.Prime] {B : Base p} {D : R.Setting p} {L : LimitField p} {S : Set (Place p)} {X : R.Slice D}

theorem eta_K (b) (g : D.GK) : (eta D b le_rfl g : ℤ_[p]) = D.sqrtEps g * D.branch ℤ_[p] b g := rfl

theorem Tower.normRel {A : Type} [CommRing A] [Algebra ℤ_[p] A] (T : Tower B D A) (z : OneFormMeasureTheorem B) (z3 : KatzThetaProperties B) (h : Reached D L)
    (t b) (hS : IsLevel L S) (hE : (T.fam L h).EulerAt (D.R \ S)) :
    System.NormRel ⟨T.Θ h t b, fun w => D.eulerPoly b (D.someFrob L h.le w) ((T.fam L h).H w)⟩ S := by
  have E : ∀ U, S ⊆ U → (T.fam L h).EulerAt ((T.fam L h).S₀ \ U) := fun U k x hx v hv =>
    hE x hx v ⟨((T.level L h).le hv.1).resolve_left fun m => hv.2 (k (hS.pPlaces_subset m)), mt (@k _) hv.2⟩
  refine Family.normRel hS (fun U hU k => ⟨z, hU, z3.remove _ _ _ (T.measures L h) U hU (E U k)⟩) (E S le_rfl)
    (eta_unr b h.le hS.pPlaces_subset) (fun _ => rfl) fun w => ⟨⟨_, (D.isFrob_someFrob L h.le w).1⟩, D.isFrob_someFrob L h.le w, ?_⟩
  dsimp only [R.Setting.eulerPoly]
  rw [← D.map_branch (algebraMap ℤ_[p] A), ← map_mul]; rfl

theorem Tower.normRel_theta_eulerPoly {A : Type} [CommRing A] [Algebra ℤ_[p] A] (T : Tower B D A) (z : OneFormMeasureTheorem B) (z3 : KatzThetaProperties B) (h : Reached D L)
    (t b) : System.NormRel ⟨T.Θ h t b, fun w => D.eulerPoly b (D.someFrob L h.le w) ((T.fam L h).H w)⟩ D.pR :=
  T.normRel z z3 h t b ((isLevel_pPlaces _).union (D.R_primeSet.mono (h.le.trans D.K_le_F)))
    fun _ _ _ hv => (hv.2 (.inr hv.1)).elim

theorem Tower.flip {A : Type} [CommRing A] (T : Tower B D A) (z3 : KatzThetaProperties B) (h : Reached D L) (t b)
    (hc : ∀ g ∈ L, D.c * g * D.c⁻¹ ∈ L) (hN : D.N ≤ L) (hS : IsLevel L S) (hR : D.R ⊆ S) (k : ∀ w, D.c • w ∈ S → w ∈ S)
    (deep : ∀ w ∈ S, w ∉ pPlaces p → w.IsDeep L) :
    Associated (T.Θ h t b S) (push A (Cl.conj (K := L.toSubgroup) (L := L.toSubgroup) D.c hc k)⁻¹ (T.Θ h t b S)) :=
  z3.flip _ _ _ _ (T.polarised L h hc (hN D.c_sq)) (T.measures L h) t _ (eta_central b h.le) S k hS
    (T.level L h ▸ Set.union_subset hS.pPlaces_subset hR) deep

theorem Tower.artin_Kω {A : Type} [CommRing A] (T : Tower B D A) (z : OneFormMeasureTheorem B) (t) (hS : D.IsModulus S) :
    Associated (push A (Cl.map (K := D.K.toSubgroup) (L := D.Kω.toSubgroup) D.Kω_le_K (subset_refl S)) (T.Θ (reached_Kω D) t false S))
      (T.Θ (reached_K D) t false S * T.Θ (reached_K D) t true S) := by
  let α (b) := (eta D false le_rfl)⁻¹ * eta D b le_rfl
  have e : ∀ b g, (α b g : ℤ_[p]) = if b then ((D.ω g : ℤ) : ℤ_[p]) else 1 := fun b g =>
    (Units.inv_mul_eq_iff_eq_mul (eta D false le_rfl g) (b := (eta D b le_rfl g : ℤ_[p]))).2 (by simp [eta_val])
  have u := fun b => eta_unr (D := D) b le_rfl hS.pPlaces_subset
  rw [Tower.Θ, ← eta_comp false le_rfl D.Kω_le_K]
  refine (Family.artin_formalism_padicInt (star := t) (α := α) D.Kω_le_K (T.isBC (reached_K D) (reached_Kω D) D.Kω_le_K)
    (T.at _ z hS.toIsLevel hS.R_subset) (T.at _ z (hS.toIsLevel.mono D.Kω_le_K) hS.R_subset) (u false)
    (eta_seq _ _ hS.pPlaces_subset) (Bool.injective_iff.2 fun k => ?_) (relIndex_Kω D).symm
    (fun b w hw g hg => inv_mul_eq_one.2 ((u false w hw g hg).trans (u b w hw g hg).symm)) fun b g => Units.ext ?_).trans (.of_eq ?_)
  · have := e true D.σK
    rw [← k, e] at this; norm_num at this
  · rw [e, show D.ω (incl D.Kω_le_K g) = 1 from (D.mem_Kω.1 g.2).2]; simp
  · simp only [α, mul_inv_cancel_left, Fintype.prod_bool]; exact mul_comm _ _

namespace Imports

variable (I : Imports B X)

theorem sys_eq (t b) : X.sys t b = ⟨I.Θ (reached_K D) t b,
    fun w => D.eulerPoly b (D.someFrob D.K le_rfl w) ((I.fam _ (reached_K D)).H w)⟩ := by
  rw [R.Slice.sys, I.H_eq]; congr 1; exact funext (I.Θ_eq t b)

theorem layerSystem_eq_of_reached (t) {L : D.Layer} (h : Reached D L.U) : X.layerMeasureSystem t L = ⟨I.Θ h t false,
    fun w => D.eulerPoly false (D.someFrob L.U h.le w) ((I.fam _ h).H w)⟩ := by
  rw [R.Slice.layerMeasureSystem, I.LayerObject_eq_family L h]; congr 1; exact funext (I.ΘL_eq t L h)

include I in
theorem map_quotient_eq_charpolyRev_frobenius (Hplus : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → (X.Hplus q).coeff 0 = 1)
    (Hminus : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → (X.Hminus q).coeff 0 = 1)
    (H_axis : ∀ w ∉ D.pR, ∀ φ : D.GK, w.IsFrob D.K φ → (X.H w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev)
    (δ_axis : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → X.δ q - 1 ∈ X.𝔓)
    (L : D.Layer) (hL : L.Safe) (w) (hw : w ∉ pPlaces p) (hc : w ∈ D.R → L.Clean X.n) (φ : D.GK) (hφ : w.IsFrob L.U φ) :
    (X.HL L w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev := by
  have h := reached_of_safe hL
  suffices ∃ ψ : D.GK, w.IsFrob D.K ψ ∧ RootsPow (w.resDeg L.U / w.resDeg D.K) (X.V ψ).charpolyRev
      (((I.fam _ h).H w).map (Ideal.Quotient.mk X.𝔓)) by
    obtain ⟨ψ, hψ, r⟩ := this
    rw [I.LayerObject_eq_family L h, r.eq_charpolyRev, ← mul_inv_cancel_left (ψ ^ (w.resDeg L.U / w.resDeg D.K)) φ, map_mul, X.V_eq,
      D.V_unram _ hw (g := _ * φ) (hψ.of_le hφ L.le_K).1, mul_one, map_pow]
  by_cases hR : w ∈ D.R
  · obtain ⟨q, rfl, hq⟩ := (D.R_deep w hR).1.exists_marked D.K
    obtain ⟨k, P, Q, a, b, e⟩ := (I.clean L h (hc hR)).2 q hq hR
    refine ⟨⟨q.φ, hq.isFrob.1⟩, hq.isFrob, ?_⟩
    have d : Ideal.Quotient.mk X.𝔓 (X.δ q) = 1 := Ideal.Quotient.eq.2 (δ_axis q hR hq)
    rw [← I.axis q hq hR]
    simpa [e, Polynomial.map_comp, d] using (a.mul b ((Nat.div_ne_zero_iff_of_dvd (q.w.resDeg_dvd L.le_K)).2
      ⟨(q.w.resDeg_pos _).ne', (q.w.resDeg_pos _).ne'⟩) (Hplus q hR hq) (Hminus q hR hq)).map (Ideal.Quotient.mk X.𝔓)
  · have n : w ∉ D.pR := not_or.2 ⟨hw, hR⟩
    refine ⟨_, D.isFrob_someFrob D.K le_rfl w, ?_⟩
    rw [← H_axis w n _ (D.isFrob_someFrob D.K le_rfl w), I.H_eq]
    exact (I.roots _ h w n).map _

def laws (z : OneFormMeasureTheorem B) (z3 : KatzThetaProperties B) := fun H_coeff_zero Hplus_spec Hminus_spec H_axis δ_axis δ_pow =>
  R.Slice.Laws.mk (X := X) (H_coeff_zero := H_coeff_zero) (Hplus_spec := Hplus_spec) (Hminus_spec := Hminus_spec)
    (H_axis := H_axis) (δ_axis := δ_axis) (δ_pow := δ_pow)
    (H_smul := fun w _ => I.H_eq ▸ (I.fam _ (reached_K D)).H_smul w)
    (Z1 := fun t b => I.sys_eq t b ▸ I.normRel_theta_eulerPoly z z3 _ t b)
    (Z1_layer := fun t _ h => I.layerSystem_eq_of_reached t (reached_of_safe h) ▸ I.normRel_theta_eulerPoly z z3 _ t false)
    (Z1_clean := fun t L h c => I.layerSystem_eq_of_reached t (reached_of_safe h) ▸
      I.normRel z z3 _ t false (isLevel_pPlaces _) fun x hx v hv => (I.clean L _ c).1 x hx v hv.1)
    (LayerPolynomial_split := fun L h w hw s => by
      have := I.roots _ (reached_of_safe h) w hw
      have e : w.resDeg L.U = w.resDeg D.K := by
        rw [Place.resDeg, le_antisymm (inf_le_inf_left w.D (show L.U.toSubgroup ≤ D.K from L.le_K)) (le_inf inf_le_left s)]; rfl
      rw [e, Nat.div_self (w.resDeg_pos _), ← I.H_eq, ← I.LayerObject_eq_family] at this
      exact this.eq_self (H_coeff_zero w hw))
    (HL_axis := I.map_quotient_eq_charpolyRev_frobenius (fun q a b => (Hplus_spec q a b).1) (fun q a b => (Hminus_spec q a b).1) H_axis δ_axis)
    (Z2 := fun t S hS => by rw [I.ΘL_eq t ⊤ (reached_Kω D), I.Θ_eq, I.Θ_eq]; exact I.artin_Kω z t hS)
    (Z3 := fun t L M le h S hS hR u => by
      rw [I.ΘL_eq t L (reached_of_safe h), I.ΘL_eq t M (reached_of_safe (h.mono le))]
      exact I.congruence _ _ z t le hS hR (R.Setting.Layer.isGalPExt le) u)
    (Z4 := fun t b S hS q hq hR free => by
      have d : q.IsDeep D.K := ⟨hq, D.R_deep _ hR⟩
      have a := I.at (reached_K D) z hS.toIsLevel hS.R_subset
      have u := eta_unr (D := D) b le_rfl le_rfl
      have x := (I.plus q hq hR).mem_span (star := t) d a (hS.R_subset hR) free (one_pow (p ^ 0)) (Hplus_spec q hR hq).1 u
      rw [map_one, one_mul] at x
      simp only [R.Setting.eulerPoly, I.Θ_eq]
      rw [← D.map_branch (algebraMap ℤ_[p] X.Λ), ← map_mul, ← eta_K]
      exact ⟨x, (I.minus q hq hR).mem_span d a (hS.R_subset hR) free (δ_pow q hR hq) (Hminus_spec q hR hq).1 u⟩)
    (Z5 := fun t S hS hc => by
      rw [I.Θ_eq]
      exact I.flip z3 (reached_K D) t false (fun _ => D.conj_mem_K D.c_mem_F) D.N_le_K hS.toIsLevel hS.R_subset
        (hc.mem_of_c_smul hS.stable) hS.deep)

end Imports

end ArtinSoluble.Z
