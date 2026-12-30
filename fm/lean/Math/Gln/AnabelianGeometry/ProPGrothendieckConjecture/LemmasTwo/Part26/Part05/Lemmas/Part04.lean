import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part02.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ Multiplicative PadicInt ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.C Finset
open ProPGrothendieck.CurveTowers.X.E (NormsSupportedOn LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {I : Subgroup Y.Q}
theorem prod_range_mul_eq_prod_prod_add_mul {M : Type} [CommMonoid M] (F : ℕ → M) (q c : ℕ) : ∏ n ∈ range (q * c), F n = ∏ j ∈ range q, ∏ i ∈ range c, F (j + i * q) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, prod_range_add, ih, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by rw [prod_range_succ, Nat.mul_comm q c, Nat.add_comm (c * q) j]
theorem exists_bg_of_orthogonal_classes {l η : Y.Q → ℤ_[p]} (hl : IsHom p ⊤ l) (hη : IsHom p ⊤ η) (o : SecondMomentModules.om p (tp Y.a) (tp Y.b) η l = 0) {t y : Y.Q} (tI : t ∈ I) (yI : y ∈ I) (t1 : l t = 1) (y0 : l y = 0) (y1 : η y = 1) :
    ∃ τ : Y.Q →* Multiplicative ℤ_[p], NormsSupportedOn I τ := by
  let τ : Y.Q →* Multiplicative ℤ_[p] := (c1M hl).comp Subgroup.topEquiv.symm.toMonoidHom
  have c : Continuous τ := continuousOn_univ.1 hl.1
  obtain ⟨e, e0, e1⟩ := exists_characters_eq_prod_conj_level_succ c (T := t) t1 hη o
  have le : ∀ k, LevelSubgroupAt τ⁻¹ k ≤ CyclicTowerLevel τ k := fun k d m => (Ideal.neg_mem_iff (Ideal.span _) (a := toAdd (τ d))).1 m
  have cj : ∀ k (n : ℕ), (t ^ n)⁻¹ * y * t ^ n ∈ LevelSubgroupAt τ⁻¹ k := fun k n => by
    change toAdd (τ⁻¹ _) ∈ Ideal.span _
    rw [map_mul τ⁻¹, map_mul τ⁻¹, map_inv τ⁻¹, inv_mul_cancel_comm, show toAdd (τ⁻¹ y) = -l y from rfl, y0, neg_zero]
    exact zero_mem _
  have key : ∀ k, ∏ n ∈ range (p ^ k), e k ⟨_, le k (cj k n)⟩ = ofAdd 1 := fun k => by
    induction k with
    | zero => simpa [y1] using congrArg ofAdd (e0 ⟨_, le 0 (cj 0 0)⟩)
    | succ k ih =>
      rw [pow_succ, prod_range_mul_eq_prod_prod_add_mul, ← ih]
      refine prod_congr rfl fun n _ => ?_
      rw [prod_range]
      exact ((e1 k).2 _ _ fun i => by simp only [pow_add]; group).symm
  refine ⟨τ⁻¹, c.inv, t⁻¹, inv_mem tI, by rw [map_inv τ⁻¹]; exact (neg_neg (l t)).trans t1, fun k => ⟨(e k).comp (Subgroup.inclusion (le k)), y, fun i => ⟨_, cj k i⟩,
    (e1 k).1.comp (continuous_inclusion (le k)), ⟨yI, (neg_eq_zero (a := l y)).2 y0⟩, fun i => by simp, fun d => (prime_p (p := p)).not_dvd_one ?_⟩⟩
  have := key k
  rw [prod_range] at this
  exact (congrArg (_ ∣ toAdd ·) this).mp d
theorem exists_padic_character_of_not_orthogonal {l m : Y.Q → ℤ_[p]} (hl : IsHom p ⊤ l) (hm : IsHom p ⊤ m) {t y : Y.Q} (tI : t ∈ I) (yI : y ∈ I) (t1 : l t = 1) (y0 : l y = 0) (y1 : m y = 1) :
    ∃ τ : Y.Q →* Multiplicative ℤ_[p], NormsSupportedOn I τ := by
  classical
  by_contra n
  obtain ⟨ω, hω⟩ : ∃ ω, ω = SecondMomentModules.om p (tp Y.a) (tp Y.b) := ⟨_, rfl⟩
  have a1 : ∀ (u w z : Y.Q → ℤ_[p]) c, ω (fun d => u d + c * w d) z = ω u z + c * ω w z := fun u w z c => by
    simp only [hω, SecondMomentModules.om, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have a2 : ∀ (u w : Y.Q → ℤ_[p]), ω u w = -ω w u := fun u w => by
    simp only [hω, SecondMomentModules.om, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have a3 : ω m m = 0 := by simp [hω, SecondMomentModules.om, mul_comm]
  have k : ∀ u w, IsHom p ⊤ u → IsHom p ⊤ w → u y = 0 → w y = 0 → w t = 1 → toZMod (ω u w) = 0 := fun u w a b c d e => ker_toZMod.ge fun ⟨r, s⟩ =>
    n (exists_bg_of_orthogonal_classes b (c1_lin hm a (-ω m w * ↑r⁻¹)) (by rw [← hω, a1, ← s, Units.inv_mul_cancel_right, add_neg_cancel]) tI yI e d (by simp [c, y1]))
  have k2 : ∀ u w, IsHom p ⊤ u → IsHom p ⊤ w → toZMod (ω u w) = toZMod (u y) * toZMod (ω m w) - toZMod (w y) * toZMod (ω m u) := fun u w a b => by
    have a' := c1_lin a hm (-u y)
    have b' := c1_lin b hm (-w y)
    have := k _ _ a' (c1_lin b' hl (1 - (w t + -w y * m t))) (by simp [y1]) (by simp [y1, y0]) (by simp [t1])
    rw [a2, a1, a2 l, map_neg, map_add, map_mul, map_neg, k _ _ a' hl (by simp [y1]) y0 t1, a1, a2 w, a2 m, a1, a1, a3, a2 u m] at this
    simp only [map_add, map_mul, map_neg, map_zero] at this
    linear_combination this
  obtain ⟨π, hπ, he⟩ := u0_h2_dual p (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  have h1 : ∀ j i, π j (tp Y.a i) = if .inl i = j then 1 else 0 := fun j i => he j (.inl i)
  have h2 : ∀ j i, π j (tp Y.b i) = if .inr i = j then 1 else 0 := fun j i => he j (.inr i)
  have := Fin.nontrivial_iff_two_le.2 Y.sf.1
  obtain ⟨i, j, ij⟩ := exists_pair_ne (Fin Y.g)
  have : toZMod (ω (π (.inl i)) (π (.inr i))) * toZMod (ω (π (.inl j)) (π (.inr j))) - toZMod (ω (π (.inl i)) (π (.inl j))) * toZMod (ω (π (.inr i)) (π (.inr j)))
      - toZMod (ω (π (.inl i)) (π (.inr j))) * toZMod (ω (π (.inl j)) (π (.inr i))) = 0 := by
    simp only [k2 _ _ (hπ _) (hπ _)]; ring
  simp [hω, SecondMomentModules.om, h1, h2, ij, ij.symm] at this
theorem exists_bg_of_card_classes_le (le : Nat.card {l : (⊤ : Subgroup Y.Q) →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : (⊤ : Subgroup Y.Q), d.1 ∈ I → l d = 1} ≤ p ^ ((⊤ : Subgroup Y.Q).index * (Y.g - 1) + 1)) :
    ∃ τ : Y.Q →* Multiplicative ℤ_[p], NormsSupportedOn I τ := by
  by_contra n
  have g2 := Y.sf.1
  have q : 2 ≤ (⊤ : Subgroup Y.Q).index * (Y.g - 1) + 1 := by rw [Subgroup.index_top]; omega
  refine (a5_cnt Y ⊤ isOpen_univ (·.1 ∈ I) rfl le (· < 2) (fun r χ c ind => not_le.1 fun h => n ?_) (by omega)).1.not_ge q
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
  choose L hL eL using fun i => c1_lift (isProPSurfaceGroup_surfaceSystem_top Y.sf) (χ i) ((IsLocallyConstant.iff_continuous _).2 (c i))
  have z : IsHom p ⊤ fun _ : Y.Q => (0 : ℤ_[p]) := ⟨continuousOn_const, by simp⟩
  have k : ∀ a b : ℤ_[p], a = 1 ∨ b = 1 → ∃ d ∈ I, IsUnit (a * L 0 d + b * L 1 d) := fun a b o => by_contra fun u => by
    have := ind (Fin.cons (toZMod a).val (Fin.cons (toZMod b).val 0)) fun d m => toAdd.injective (by
      have : toZMod (a * L 0 d + b * L 1 d) = 0 := ker_toZMod.ge fun w => u ⟨d, m, w⟩
      rw [map_add, map_mul, map_mul] at this
      generalize toZMod a = a', toZMod b = b' at this ⊢
      simpa [Fin.prod_univ_succ, eL, -ZMod.natCast_val, ZMod.natCast_zmod_val] using this)
    have f : ¬ (p : ℤ) ∣ (toZMod (1 : ℤ_[p])).val := by rw [map_one, ZMod.val_one, Int.natCast_dvd_natCast, Nat.dvd_one]; exact hp.out.ne_one
    exact o.elim (fun e => f (e ▸ this 0)) fun e => f (e ▸ this 1)
  obtain ⟨y, yI, s, hs⟩ := k 0 1 (.inr rfl)
  obtain ⟨t, tI, u, hu⟩ := k 1 (-L 0 y * ↑s⁻¹) (.inl rfl)
  rw [zero_mul, zero_add, one_mul] at hs
  rw [one_mul] at hu
  exact exists_padic_character_of_not_orthogonal (c1_lin z (c1_lin (hL 0) (hL 1) (-L 0 y * ↑s⁻¹)) ↑u⁻¹) (c1_lin z (hL 1) ↑s⁻¹) tI yI (by simp only [← hu]; simp) (by simp [← hs]) (by simp [← hs])
theorem abs_action_eq_of_goodReduction : G.ForAllValuedTowersWithCoordinate fun _ _ _ T v D x => Gd v D (fx _ T.af ⊤) x → ∀ d a, v (T.af d a) = v a := by
  intro p hp Y T v D x hF na vc hx hD gd d a
  let Z : Subgroup Y.Q :=
    { carrier := {d | ∀ a, v (T.af d a) = v a}
      mul_mem' := fun {s t} h k a => by rw [map_mul, RingAut.mul_apply, h, k]
      one_mem' := fun a => by rw [map_one]; rfl
      inv_mem' := fun {s} h a => by rw [← h, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl }
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (T.lin.2 a) (by simp)
  have t := a5_ind (· = ⊤) Z rfl (fun V d hV s dV dn dp e => absurd ?_ dV) (Z ⊔ N.toSubgroup) (Subgroup.isOpen_mono le_sup_right N.isOpen) (le_sup_left (a := Z))
  · obtain ⟨z, hz, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (t.ge (Subgroup.mem_top d))
    rw [map_mul, RingAut.mul_apply, hz, hN hn]
  have k := a5_st na vc s0_holds kummerNormalForm_holds y_ST hV dV dn dp (e ▸ gd.1)
  rw [e] at k
  obtain ⟨c, hc, u⟩ := exists_mem_abv_act_mul_eq na vc hV (d := d) fun a ha => k.elim (fun ⟨ζ, G, y, k1, k2, k3, k4, k5⟩ =>
    y_A3 p Y T v D x hF na vc hx hD ⊤ gd ζ _ G y k1 k2 k3 k4 rfl d trivial a (k5.ge ha)) fun k => by
      by_cases a0 : a = 0
      · simp [a0]
      exact abv_eq_of_abv_sub_lt₂ na (k a ha a0)
  simpa using V.mul_mem (s u) (V.inv_mem hc)
theorem enoughRamifiedLayers_holds : EnoughRamifiedLayers := by
  rintro p hp g Ω P _ _ _ _ _ _ _ _ _ M h₀ - - - v' Y q ⟨na, vc, D', x, dx, gd⟩ G
  generalize q.comp h₀ = h at G ⊢
  have := G.1.2.2.2.1
  have := AbsoluteGenusZero.isGalois_of_isAlgebraic₂ (M := M)
  obtain ⟨T, ε₀, fu, t0, t1, t2⟩ := e3_tw Y G
  let ε : T.KK →ₐ[Qb p] Ω := ⟨ε₀, t0⟩
  replace t1 : ∀ u z, ε (T.af (h u) z) = u.1 (ε z) := t1
  replace t2 : ∀ z, (∃ w, ε w = z) ↔ ∀ s ∈ h.ker, s.1 z = z := t2
  clear_value ε
  obtain ⟨D, hD⟩ := A.P.exists_derivation_restrict_of_stable ε D' fun a => (t2 _).2 fun s o => by rw [← A.P.derivation_comm_algEquiv D' (fun a m => (gd.1.2.2.2.2 a m).1), (t2 _).1 ⟨a, rfl⟩ s o]
  have e : (fx (Qb p) T.af ⊤).map ε = M := by
    refine le_antisymm ?_ fun z m => ?_
    · rintro _ ⟨w, m, rfl⟩
      obtain ⟨y, e⟩ := (A.P.forall_top_fixed_iff_mem_range_val (M := M) (ε w)).1 fun s _ => (t1 s w).symm.trans (congrArg ε ((tower_mem_fixedField_top_iff T w).1 m _))
      exact (show ε w ∈ M from e ▸ y.2)
    · obtain ⟨w, rfl⟩ := (t2 z).2 fun s _ => s.1.commutes ⟨z, m⟩
      exact ⟨w, (tower_mem_fixedField_top_iff T w).2 (G.2.2.1.forall.2 fun s => ε.injective ((t1 s w).trans (s.1.commutes ⟨_, m⟩))), rfl⟩
  obtain ⟨x, xm, rfl⟩ := e.ge gd.1.1.1
  have hv : ∀ a, v' (ε a) = v'.comp ε.toRingHom.injective a := fun _ => rfl
  generalize v'.comp ε.toRingHom.injective = v at hv
  have vc' : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖ := fun c => by rw [← hv, ε.commutes, vc]
  have na' : IsNonarchimedean v := fun a b => by rw [← hv, ← hv, ← hv, map_add]; exact na _ _
  have dx' : D x = 1 := ε.injective ((hD x).trans (dx.trans (map_one ε).symm))
  have gd' := A.P.Gd_of_Gd_map hv hD na (e.symm ▸ gd)
  have iso := abs_action_eq_of_goodReduction p Y T v D x fu na' vc' xm dx' gd'
  let I : Subgroup Y.Q :=
    { carrier := CurveTowers.G.AuxiliaryGroupSubset T v
      mul_mem' := fun {s t} a b z o => by rw [map_mul, RingAut.mul_apply]; exact et_tr na' (a _ ((iso t z).trans_le o)) (b z o)
      one_mem' := fun z _ => by simp
      inv_mem' := fun {s} a z o => by
        have := a _ ((iso s⁻¹ z).trans_le o)
        rwa [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, v.map_sub] at this }
  obtain ⟨τ, bg⟩ := exists_bg_of_card_classes_le (I := I) (d3_of s0_holds kummerNormalForm_holds y_ST discs_statement_holds y_A1 y_A4 y_D1 p Y T v D x fu na' vc' xm dx' ⊤ gd' iso)
  intro U
  obtain ⟨B, O, l₀, a, b, c, k⟩ := X.E.enoughLayersLemma_holds p Y I τ bg U
  refine ⟨B, O, l₀, a, b, c, fun l m i j => (k l m i j).imp fun S o => ⟨fun y => ?_, o.2⟩⟩
  obtain ⟨d, dI, w⟩ := o.1 0 y
  obtain ⟨u, rfl⟩ := G.2.2.1 d
  obtain ⟨R, r1, r2⟩ := exists_valuationSubring_of_isNonarchimedean v' na
  obtain ⟨s, s1, s2⟩ := SenTheoryCharts.exists_inertia_lift R (IntermediateField.extendScalars (show M ≤ ε.fieldRange from fun z m => (t2 z).2 fun s _ => s.1.commutes ⟨z, m⟩)) u.1 (by
    rintro _ ⟨z, rfl⟩ m
    refine (r2 _).2 ?_
    change v' (u.1 (ε z) - ε z) < 1
    rw [← t1, ← map_sub, hv]
    exact dI z ((hv z).ge.trans ((r1 _).1 m)))
  refine ⟨⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩, fun a m => (r2 _).1 (s1 a ((r1 a).2 m)), ?_⟩
  rw [show h ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩ = h u from T.inj (RingEquiv.ext fun z => ε.injective ((t1 _ z).trans ((s2 _ ⟨z, rfl⟩).trans (t1 u z).symm)))]
  exact w.1
end ProPGrothendieck.MotivicMarkedExtensions.T1.E
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
theorem enoughRamifiedLayers_restated : EnoughRamifiedLayers := E.enoughRamifiedLayers_holds
end ProPGrothendieck.MotivicMarkedExtensions.T1
