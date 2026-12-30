import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.Weights.CupProduct

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.A.P (Su Kv CentralizerFixesRootsOfUnity exists_map_algebraMap_eq_algebraMap rootOfUnity_fixed_of_commute_inertia)
open ProPGrothendieck.AbsoluteGenusZero.N (place_iff_algebraMap_mem_and_ne_top)
theorem exists_class_two_quotient_first_cusp_central {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p (γ + 1) (r + 1) Q) (k : ℕ) :
    ∃ t : Q →* kap_Heis (p ^ k), (∀ s, t (S.c 0 s) = ⟨0, 0, PadicInt.toZModPow k s.toAdd⟩) ∧ ∀ i, i ≠ 0 → ∀ s, t (S.c i s) = 1 := by
  let φ := PadicInt.toZModPow (p := p) k
  have lc : IsLocallyConstant φ := (IsLocallyConstant.iff_continuous _).2 (CurveFamilyReduction.continuous_padicInt_toZModPow p k)
  have : Finite (kap_Heis (p ^ k)) := Nat.finite_of_card_ne_zero (by rw [kap_t_heis_card]; have := (Fact.out : p.Prime).pos; positivity)
  obtain ⟨t, ⟨c, -, -, w⟩, -⟩ := S.univ (kap_Heis (p ^ k)) (.of_card (n := k * 3) (by rw [kap_t_heis_card, pow_mul])) (Fin.cons ⟨0, 1, 0⟩ fun _ => 1) (Fin.cons ⟨1, 0, 0⟩ fun _ => 1)
    (Fin.cons ⟨0, 0, 1⟩ fun _ => 1) (by simp only [CuspidalExtension.rel, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons, List.ofFn_const, List.prod_replicate, mul_one, inv_one, one_pow]; simp [kap_t_heis_mul, kap_t_heis_inv, kap_t_heis_one])
  let : TopologicalSpace (kap_Heis (p ^ k)) := ⊥
  have : DiscreteTopology (kap_Heis (p ^ k)) := ⟨rfl⟩
  let Z : Multiplicative ℤ_[p] →* kap_Heis (p ^ k) := .mk' (fun x => ⟨0, 0, φ x.toAdd⟩) fun x y => by simp [kap_t_heis_mul]
  refine ⟨t, fun s => padicInt_hom_ext_one p (t.comp (S.c 0).toMonoidHom) Z (c.comp_continuous (S.c 0).continuous_toFun).continuous
    ((lc.comp_continuous continuous_toAdd).comp fun x => (⟨0, 0, x⟩ : kap_Heis _)).continuous (by simpa [Z, φ] using w 0) s, fun i i0 s => ?_⟩
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 i0
  exact padicInt_hom_ext_one p (t.comp (S.c i.succ).toMonoidHom) 1 (c.comp_continuous (S.c i.succ).continuous_toFun).continuous continuous_const (by simpa using w i.succ) s
theorem first_cusp_infinite_order_not_conj {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p (γ + 1) (r + 1) Q) (q : Q) :
    (∀ j, S.c 0 (ofAdd 1) ^ p ^ j ≠ 1) ∧ ∀ i s, S.c 0 (ofAdd 1) = q * S.c i s * q⁻¹ → i = 0 ∧ s = ofAdd 1 := by
  have hp := (Fact.out : p.Prime)
  refine ⟨fun j o => ?_, fun i s e => ?_⟩
  · obtain ⟨t, a, -⟩ := exists_class_two_quotient_first_cusp_central S (j + 1)
    have := congrArg kap_Heis.c (congrArg t o)
    rw [map_pow, a, heisenberg_central_pow, t.map_one, kap_t_heis_one, toAdd_ofAdd, (PadicInt.toZModPow (j + 1)).map_one, mul_one] at this
    have d := (ZMod.natCast_eq_zero_iff _ _).1 this
    exact absurd (Nat.pow_dvd_pow_iff_le_right hp.one_lt |>.1 d) (by omega)
  · have i0 : i = 0 := by
      by_contra i0
      obtain ⟨t, a, b⟩ := exists_class_two_quotient_first_cusp_central S 1
      have h := congrArg kap_Heis.c (congrArg t e)
      rw [a, map_mul, map_mul, b i i0, mul_one, map_inv, mul_inv_cancel, kap_t_heis_one, toAdd_ofAdd, (PadicInt.toZModPow 1).map_one] at h
      have : Fact (1 < p ^ 1) := ⟨by simpa using hp.one_lt⟩
      exact one_ne_zero h
    subst i0
    refine ⟨rfl, toAdd.injective (PadicInt.ext_of_toZModPow.1 fun k => ?_)⟩
    obtain ⟨t, a, -⟩ := exists_class_two_quotient_first_cusp_central S k
    have := congrArg kap_Heis.c (congrArg t e)
    rw [a, map_mul, map_mul, a, map_inv] at this
    simp [kap_t_heis_mul, kap_t_heis_inv] at this
    rw [toAdd_ofAdd, map_one]; linear_combination -this
theorem cuspidalLayerLemma_holds : CuspidalLayerLemma := by
  rintro p _ Y T γ r S V g2 ⟨hV, cl⟩ σ cm c j hc
  obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ γ by omega)
  replace cm : ∀ d a, σ (T.af d a) = T.af d (σ a) := fun d => DFunLike.congr_fun (cm d).eq
  have ml : ∀ a b z, T.af (a * b) z = T.af a (T.af b z) := fun a b z => by rw [map_mul]; rfl
  have n0 : ∀ j, S.c 0 (ofAdd 1) ^ p ^ j ≠ 1 := (first_cusp_infinite_order_not_conj S 1).1
  have k0 : Kv (T.af (S.c 0 (ofAdd 1))) (V 0) := ((hV 0).2 _).2 ⟨ofAdd 1, rfl⟩
  have v0 := (place_iff_algebraMap_mem_and_ne_top _).1 (hV 0).1
  obtain ⟨W, hW⟩ : ∃ W : ValuationSubring T.KK, ∀ a, σ a ∈ W ↔ a ∈ V 0 := ⟨(V 0).comap σ.symm.toRingHom, fun a => show σ.symm (σ a) ∈ V 0 ↔ _ by rw [σ.symm_apply_apply]⟩
  have pW : IsPlaceTrivialOnConstants (Qb p) W := (place_iff_algebraMap_mem_and_ne_top _).2 ⟨fun c => by
      obtain ⟨b, e⟩ := exists_map_algebraMap_eq_algebraMap T (τ := σ.symm) (s := 1) (fun d a => σ.symm_apply_eq.2 (by simp [cm])) c
      rw [σ.symm_apply_eq.1 e, hW]
      exact v0.1 b, fun o => (hV 0).1.1 (top_unique fun z _ => (hW z).1 (o.ge trivial))⟩
  have kW : Kv (T.af (S.c 0 (ofAdd 1))) W := fun z => by
    obtain ⟨w, rfl⟩ := σ.surjective z
    rw [← cm, hW, hW, k0]
  obtain ⟨i, q, hq⟩ := cl W _ pW (fun o => n0 0 (by rw [o, one_pow])) kW
  obtain ⟨t, ht⟩ := ((hV i).2 (q⁻¹ * S.c 0 (ofAdd 1) * q)).1 fun z => by rw [← hq, ← hq, ← ml, ← mul_assoc, mul_inv_cancel_left, ml, kW]
  obtain ⟨rfl, rfl⟩ := (first_cusp_infinite_order_not_conj S q).2 i t (by rw [ht]; group)
  obtain ⟨a, b⟩ := rootOfUnity_fixed_of_commute_inertia T (τ := T.af q⁻¹ * σ) (s := q) (fun d a => by rw [RingAut.mul_apply, RingAut.mul_apply, cm, ← ml, ← ml]; congr 2; group) (hV 0).1
    (fun a => show T.af q⁻¹ (σ a) ∈ V 0 ↔ a ∈ V 0 by rw [← hq, ← ml, mul_inv_cancel, map_one, RingAut.one_apply, hW]) k0 (by nth_rw 1 [ht]; group) (n0 j) hc
  exact (T.af q⁻¹).injective (a.trans (b _).symm)
end ProPGrothendieck.CurveTowers.W
