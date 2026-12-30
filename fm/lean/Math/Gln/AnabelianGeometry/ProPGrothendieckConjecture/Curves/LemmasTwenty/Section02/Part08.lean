import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part31

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.A.P (Kv cusp_pow_not_mem_Kn_and_conj_unique exists_map_algebraMap_eq_algebraMap rootOfUnity_fixed_of_commute_inertia rc_holds)
open ProPGrothendieck.AbsoluteGenusZero.N (place_iff_algebraMap_mem_and_ne_top)
theorem genusOneLayerLemma_holds : GenusOneLayerLemma := by
  rintro p _ Y T N - r S ⟨-, V, hV, cl⟩ σ cm c j hc
  replace cm : ∀ d a, σ (T.af d a) = T.af d (σ a) := fun d => DFunLike.congr_fun (cm d).eq
  have ml : ∀ a b z, T.af (a * b) z = T.af a (T.af b z) := fun a b z => by rw [map_mul]; rfl
  have n0 : ∀ j, S.c 0 (ofAdd 1) ^ p ^ j ≠ 1 := fun j o => (cusp_pow_not_mem_Kn_and_conj_unique rc_holds S 1).1 j (o ▸ one_mem _)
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
  obtain ⟨rfl, rfl⟩ := (cusp_pow_not_mem_Kn_and_conj_unique rc_holds S q).2 1 (one_mem _) i t (by rw [ht]; group)
  obtain ⟨a, b⟩ := rootOfUnity_fixed_of_commute_inertia T (τ := T.af q⁻¹ * σ) (s := q) (fun d a => by rw [RingAut.mul_apply, RingAut.mul_apply, cm, ← ml, ← ml]; congr 2; group) (hV 0).1
    (fun a => show T.af q⁻¹ (σ a) ∈ V 0 ↔ a ∈ V 0 by rw [← hq, ← ml, mul_inv_cancel, map_one, RingAut.one_apply, hW]) k0 (by nth_rw 1 [ht]; group) (n0 j) hc
  exact (T.af q⁻¹).injective (a.trans (b _).symm)
end ProPGrothendieck.CurveTowers.T.B
