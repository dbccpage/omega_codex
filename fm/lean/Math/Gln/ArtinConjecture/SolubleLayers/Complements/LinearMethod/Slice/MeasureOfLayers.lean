import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerLaws
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Tower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.ArtinNorm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slice.Congruences.Tower
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open KuriharaNumbers Fam.CentralTwist
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [Fam.IsIso D.B] {X : R.Slice D.toR} (𝒯 : Fam.Tower D X.Λ) (V : Fam.Values D.B D.basic)

attribute [local instance] ArtinSoluble.L.SliceTheory.Inst.cnl
variable {𝒯 V}

theorem Inst.normRel (hV : V.Laws) (t b) (L : Fld D) {S} (hS : IsLevel L.U.toSubgroup S) (eu : ∀ w ∉ S, (𝒯.fam _ L.z).EulerAt (w.prime L.U))
    (has : ∀ T : KuriharaLevel L.U, S ⊆ T.S → V.HasΘ (𝒯.forms L.z) (Fam.Ch.res (Fam.br D b) L.le_K) T.S) : ((Meas.of 𝒯 V).sys t b L).NormRel S := by
  have H {w} (n : w ∉ S) {φ : L.U.toSubgroup} (hφ : w.IsFrob L.U φ) :
      ((Meas.of 𝒯 V).sys t b L).H w = ((𝒯.fam _ L.z).H w).comp (.C (algebraMap ℤ_[p] _ (Z.eta D.toR b L.le_K φ)) * .X) := by
    have f := D.isFrob_someFrob L.U L.le_K w
    have := Z.eta_unr (D := D.toR) b L.le_K hS.2 w n (φ⁻¹ * ⟨_, f.1⟩) (hφ.isFrob_iff.1 f).1
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    dsimp only [Meas.sys, R.Setting.eulerPoly]
    rw [this, ← D.map_branch (algebraMap ℤ_[p] X.Λ), ← map_mul]; rfl
  refine ⟨hS, fun w n g m => ?_, fun T T' le s w n e φ hφ => ?_⟩
  · obtain ⟨φ, hφ⟩ := w.exists_isFrob L.U
    lift φ to L.U.toSubgroup using hφ.1
    rw [H n hφ, H (φ := ⟨g, m⟩ * φ * ⟨g, m⟩⁻¹) (mt (hS.stable.smul_mem_iff m).1 n) (hφ.smul m), (𝒯.fam _ _).H_smul w g m, map_mul, map_mul, map_inv,
      mul_inv_cancel_comm]
  lift φ to L.U.toSubgroup using hφ.1
  refine (down_centre L.le_K L.le_K _ _ _).trans ?_
  rw [(has T' (s.trans le)).norm hV n e hφ (has T s) (𝒯.euler _ b (mt (@T.level.2 w) n) (eu w (mt (@s w) n)) hφ), map_mul]
  refine congrArg (· * _) ((twist_eul ..).trans ?_)
  rw [System.euler, Sys.base_H, H (mt (@s w) n) hφ, cl_coe, Fam.eul, Polynomial.comp_assoc]
  congr 3
  cases b <;> simp [half_toCl, Z.eta_val, mul_left_comm, mul_assoc] <;> rfl

variable (h : Inst.Hyp 𝒯 V)
include h

theorem Inst.artin (t) (L L' : Fld D) {O σ : Type} [CommRing O] [IsDomain O] [Fintype σ] (x : BoundaryTwist D.B L.U X.Λ O) {η : σ → 𝔾 p → O} (d : Dual L.U L'.U η)
    (R : D.R ⊆ x.T.S) (u : UnramOutside L.U L'.U x.T.S) :
    Associated (∏ s, ((Meas.of 𝒯 V).sys t false L).val (x.mul (η s))) (((Meas.of 𝒯 V).sys t false L').val (x.res d.le)) := by
  obtain ⟨U, _, _, _, _, hU, π, sur, ker, α, q, inj, e⟩ := exists_group d u
  obtain ⟨T, _, _, sub, R', pr⟩ := 𝒯.exists_primitive L.z h.laws x.T.S h.prim h.mu (pReached L.2)
  have := Fam.level_up d.le T
  have := Fam.level_up d.le x.T.S
  have has (L : Fld D) {S} [Fact (IsLevel L.U.toSubgroup S)] (R : D.pR ⊆ S) : V.IsΘ (𝒯.forms L.z) 1 S (𝒯.Θ L.z V false S) := 𝒯.hasΘ L.z h.laws false R
  replace sur : Function.Surjective (π.comp (toCl _ x.T.S)) := sur.comp (toCl_surjective _ _)
  have rel := 𝒯.forms_rel_baseChange L.z L'.z d.le
  have k := (Fix.Grp.artin hU d.le sur ker rel h.laws.isU sub rfl (has L (pR R)) (has L' (pR R)) (has L R') (has L' R')
    (fun t => (Fix.Grp.artin_top hU d.le sur ker rel h.laws.isU (πT := π.comp (Cl.map le_rfl sub))
      (ContinuousMonoidHom.ext fun g => congrArg π (Fam.LevelDescent₂.map_toCl sub g)) (has L R') (has L' R') (.inl (pr false)) t).1) t).map
    (x.f.comp (centre D X.Λ L.le_K x.T.S))
  refine .trans (.of_eq ?_) (k.trans (.of_eq (congrArg x.f (down_centre L.le_K L'.le_K _ _ _).symm)))
  exact (Finset.prod_congr rfl fun s _ => (RingHom.congr_fun (mul_twist x _ (half_mem D X.Λ L.le_K x.T.S) (isFin d u s)) _).symm).trans
    (prod_eq_norm ⟨x.T, x.f.comp (centre D X.Λ L.le_K x.T.S)⟩ hU π.toMonoidHom q inj e (𝒯.Θ L.z V false x.T.S t))

theorem Inst.fe (t b) (L : Fld D) (hL : ∀ g ∈ L.U.toSubgroup, D.c * g * D.c⁻¹ ∈ L.U.toSubgroup) (T : KuriharaLevel L.U) (hT : ∀ w, D.c • w ∈ T.S → w ∈ T.S)
    (d : G.DeepLevel D.toR D.K T.S) : Associated ((Meas.of 𝒯 V).Θ t b L T) (Edge.map (Fam.isHom_conj_inv D.B D.c hL hT) (.id X.Λ) ((Meas.of 𝒯 V).Θ t b L T)) :=
  Inst.flip 𝒯 h.laws h.prim h.mu L.2 (pR d.R_subset) (by rw [h.H]; exact fun w n => ⟨h.F.H_coeff_zero w n, h.F.H_natDegree w n, h.F.H_c w n⟩) hL hT d b t

theorem Inst.sim_ω (T : KuriharaLevel D.K) (R : D.R ⊆ T.S) : Fam.Sim (Fam.edge D.B D.K T.S) (fun t => ∏ c, (Meas.of 𝒯 V).Θ t c .K T)
    fun t => KuriharaNumbers.norm T (Fld.le_K .Kω) ((Meas.of 𝒯 V).Θ t false .Kω _) := by
  have := Fam.level_up D.Kω_le_K T.S
  convert (𝒯.artin_ω (Z.reached_K _) h.laws h.prim h.mu .refl (Z.reached_Kω _) (D.Kω_le_K.lt_of_not_ge fun l => by
    simpa using (D.mem_Kω.1 (l D.σ_mem_K)).2) (inf_of_le_right D.Kω_le_K).symm (pR R)).twist _ (half_mem D X.Λ le_rfl T.S) using 1
  exacts [funext fun _ => (map_prod ..).symm, funext fun _ => down_centre le_rfl D.Kω_le_K ..]

open Inst

theorem Meas.of_flips : (Meas.of 𝒯 V).Flips := fun t b => fe h t b .K

theorem Meas.of_laws : (Meas.of 𝒯 V).Laws where
  __ := h.F
  H_K := h.H
  roots L w n k _ j α _ e := (𝒯.roots _ L.z w n k j (Finset.univ.val.map α) (by rw [h.H, e]; simp [Z.ofRoots])).trans (by simp [Z.ofRoots])
  normRel t b L _ := normRel h.laws t b L (D.isGoodModulus_basePlaces.toIsLevel.mono L.le_K) (fun _ => eulerAt 𝒯 _) fun _ => 𝒯.hasΘ _ h.laws b
  conj t L g m hg T hT l R := by
    have k := 𝒯.hasΘ L.z h.laws false (pR R)
    exact (((𝒯.conj L.z h.laws false h.prim h.mu (pReached L.2) L.z m (Z.conj_mem_iff (L := L.U) hg) (fun _ => l.stable.smul_mem_iff m) k k).associated t).map
      (centre D X.Λ L.le_K T.S)).trans (.of_eq (conj_centre L.le_K L.le_K g hg hT _).symm)
  artin t L L' _ _ _ x _ _ _ d _ _ R u := Inst.artin h t L L' x d R fun w n _ m => u w n ⟨m.1, L.le_K m.2⟩
  artinω t T R := .trans (.of_eq (by rw [Fintype.prod_bool, mul_comm])) ((sim_ω h T R).associated t)
  fe t := fe h t false

theorem Meas.of_layers (r : AtR 𝒯) : (Meas.of 𝒯 V).Layers := by
  have lv {L : D.Layer} {w} (n : w ∉ X.level L) : w ∉ D.pR ∨ w ∈ D.R ∧ L.Clean X.n := by
    unfold R.Slice.level at n
    split_ifs at n with c
    exacts [(em' _).imp_right fun m => ⟨m.resolve_left n, c⟩, .inl n]
  have eu {L : D.Layer} (z) (w) (n : w ∉ X.level L) : (𝒯.fam L.U z).EulerAt (w.prime L.U) := (lv n).elim (eulerAt 𝒯 z)
    fun ⟨m, c⟩ x hx v ⟨g, hg, q⟩ => (r L z c).1 x hx v (q ▸ D.R_primeSet.stable g (D.K_le_F (L.le_K hg)) w m)
  refine { of_laws h with clean := fun t L s c => ?_, LayerPolynomial_coeff_zero := fun {L} s w n => ?_, LayerPolynomial_split := fun {L} s w n sp => ?_
                          HL_axis := fun {L} s w n φ hφ => ?_, congr := fun B L g T R u => ?_, congrω := fun T R => ?_ }
  · exact normRel h.laws t _ _ (isLevel_pPlaces _) (fun w n => eu _ w (by rwa [R.Slice.level, if_pos c]))
      fun _ _ => 𝒯.hasΘ_of_eulerAt _ h.laws _ (r L _ c).1
  · obtain ⟨φ, hφ⟩ := w.exists_isFrob L.U
    simpa [Meas.of] using (𝒯.euler (Z.reached_of_safe s) false (φ := ⟨φ, hφ.1⟩) (fun m => n (X.subset_level L m)) (eu _ w n) hφ).coeff_zero
  · have := 𝒯.roots _ (Z.reached_of_safe s) w n
    have e : w.resDeg L.U = w.resDeg D.K := by
      rw [Place.resDeg, le_antisymm (inf_le_inf_left w.D (show L.U.toSubgroup ≤ D.K from L.le_K)) (le_inf inf_le_left sp)]; rfl
    rw [e, Nat.div_self (w.resDeg_pos _), h.H] at this
    exact this.eq_self (h.F.H_coeff_zero w n)
  · refine (lv n).elim (fun n => ?_) fun k => (r L _ k.2).2 w k.1 φ hφ
    have f := D.isFrob_someFrob D.K le_rfl w
    have k := (𝒯.roots _ (Z.reached_of_safe s) w n).map (Ideal.Quotient.mk X.𝔓)
    rw [h.H, h.F.H_axis w n _ f] at k
    refine k.eq_charpolyRev.trans ?_
    rw [← mul_inv_cancel_left (D.someFrob D.K le_rfl w ^ (w.resDeg L.U / w.resDeg D.K)) φ, map_mul, X.V_eq,
      D.V_unram _ (fun m => n (.inl m)) (g := _ * φ) (f.of_le hφ L.le_K).1, mul_one, map_pow]
  · have := Fam.level_up (show L.U ≤ B.U from g.le) T.S
    have k := (cong 𝒯 h.laws h.prim h.mu B.2 (pR R) L.z u g).map (centre D X.Λ B.le_K T.S) (centre_coef B T)
    simp only [← down_centre B.le_K L.le_K] at k
    exact k
  · obtain ⟨b, u, k, e⟩ := sim_ω h T R
    exact ⟨_, u, by rw [← map_mul, k]; exact map_coef .., e⟩

end ArtinSoluble.L.SliceTheory
