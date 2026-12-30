import Gln.ArtinConjecture.AllFields.PatchedComplexes.CommonCurve.Ext
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CommonCurve.Depth
namespace ArtinAllFields.CyclicPatchedModules.CommonCurve
open Ideal IsLocalRing
variable {A : Type} [CommRing A] [IsNoetherianRing A] {s : A →+* A} {I 𝔞 𝔓 : Ideal A} [𝔓.IsPrime] {f : ℕ} {a : Fin (f + 1) → A} {c : A}
  {P : Cx A} {M : Finset (Fin (f + 1)) → Mat P ((twist s).obj P)} {k : ℤ}

theorem exists_local (cm : IsCM (A ⧸ 𝔞)) {t γ : A} (ann : Ann 𝔞 t γ) (ann' : Ann 𝔞 γ t) (le : 𝔞 ≤ 𝔓) (mt : t ∈ 𝔓) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (g : A →+* B), IsNoetherianRing B ∧ IsCM B ∧ (∀ x ∈ 𝔞, g x = 0) ∧ g t = 0 ∧
      (maximalIdeal B).comap g = 𝔓 ∧ 𝔓.map g = maximalIdeal B ∧ (𝔓.map (Ideal.Quotient.mk 𝔞)).height ≤ (maximalIdeal B).height := by
  have pr := isPrime_map_quotientMk_of_isPrime le
  have cmp := comap_map_mk le
  generalize hQ : 𝔓.map (Ideal.Quotient.mk 𝔞) = Q at *
  obtain ⟨T, _, _, _⟩ : ∃ (T : Type) (_ : CommRing T) (_ : Algebra (A ⧸ 𝔞) T), IsLocalization.AtPrime T Q :=
    ⟨Localization.AtPrime Q, inferInstance, inferInstance, inferInstance⟩
  have := IsLocalization.AtPrime.isLocalRing T Q
  have := IsLocalization.isNoetherianRing Q.primeCompl T inferInstance
  have : IsCM T := .of_isLocalization Q.primeCompl
  have a1 := ann_loc (B := T) ann Q.primeCompl
  have a2 := ann_loc (B := T) ann' Q.primeCompl
  have m := (IsLocalization.AtPrime.to_map_mem_maximal_iff T Q (Ideal.Quotient.mk 𝔞 t)).2 (cmp.ge mt)
  generalize hu : algebraMap _ T (Ideal.Quotient.mk 𝔞 t) = u at *
  have : Nontrivial (T ⧸ span {u}) := Ideal.Quotient.nontrivial_iff.2 (span_singleton_ne_top m)
  have sj := Ideal.Quotient.mk_surjective (I := span {u})
  have := IsLocalRing.of_surjective' _ sj
  have := IsLocalHom.of_surjective _ sj
  have e : (maximalIdeal T).comap (algebraMap (A ⧸ 𝔞) T) = Q := Ideal.ext fun x => IsLocalization.AtPrime.to_map_mem_maximal_iff T Q x
  refine ⟨T ⧸ span {u}, _, ‹_›, ((Ideal.Quotient.mk _).comp (algebraMap _ T)).comp (Ideal.Quotient.mk 𝔞), inferInstance, (cm_pair a1 a2).1,
    fun x hx => by rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero], by simp only [RingHom.comp_apply, hu]; simp,
    ?_, ?_, le_trans ?_ (cm_pair a1 a2).2⟩
  · rw [← comap_comap, ← comap_comap, maximalIdeal_comap, e, cmp]
  · rw [← map_map, ← map_map, hQ, IsLocalization.AtPrime.map_eq_maximalIdeal, map_maximalIdeal_of_surjective _ sj]
  · rw [← IsLocalization.height_under Q.primeCompl (maximalIdeal T)]; exact height_mono e.ge

theorem main (h : IsBruhat s I a c M) (R : IsRes P k 𝔞) (cm : IsCM (A ⧸ 𝔞)) (hc : c ∉ 𝔓) (ht : f + 1 ≤ (𝔓.map (Ideal.Quotient.mk 𝔞)).height)
    {t γ : A} (ann : Ann 𝔞 t γ) (ann' : Ann 𝔞 γ t) (le : 𝔞 ⊔ span {t} ⊔ I ≤ 𝔓) {Φ : P ⟶ P} {φ : A} (val : HasVal ⊥ k Φ φ)
    (eq : ∀ J, J.card = f → Inter ⊥ f (M J) Φ ((twist s).map Φ)) :
    ∃ 𝔠 < 𝔓, 𝔠.IsPrime ∧ 𝔞 ⊔ (𝔞 ⊔ span {t}).map s ≤ 𝔠 ∧ s φ - φ ∈ 𝔠 := by
  simp only [sup_le_iff, span_singleton_le_iff_mem, map_le_iff_le_comap] at le ⊢
  obtain ⟨B, _, _, g, _, _, g0, gt, g1, g2, hB⟩ := exists_local cm ann ann' le.1.1 le.1.2
  obtain ⟨Q, pr, q1, q2, q3⟩ : ∃ Q : Ideal B, Q.IsPrime ∧ 𝔞.map (g.comp s) ≤ Q ∧ g (s φ - φ) ∈ Q ∧ ¬ maximalIdeal B ≤ Q := by
    by_contra! H
    obtain ⟨z, l, h1, h2, h3, h4⟩ := exists_seq _ _ fun Q a b c => (ht.trans hB).trans (height_mono (H Q a b c))
    exact hc (g1.le (no_seq h R val eq g g0 (fun x hx => g1.ge (le.2 hx)) h1 h2 h3 h4))
  have st : ∀ x ∈ 𝔓, s x ∈ 𝔓 := fun x hx => (𝔓.sub_mem_iff_left hx).1 (le.2 (h.congr x))
  refine ⟨Q.comap (g.comp s), lt_of_le_not_ge (fun x hx => ?_) fun l => q3 ?_, inferInstance,
    ⟨map_le_iff_le_comap.1 q1, fun x hx => by simp [h.invol, g0 x hx], by simp [h.invol, gt]⟩, ?_⟩
  · exact h.invol x ▸ st (s x) (g1.le (le_maximalIdeal pr.ne_top hx))
  · rw [← g2, map_le_iff_le_comap]
    exact fun x hx => by simpa [h.invol] using l (st x hx)
  · simpa [h.invol] using neg_mem q2

theorem inter_zero {X Y : Cx A} (n) (m : Mat X Y) : Inter ⊥ n m 0 0 := fun i j _ => ⟨0, 0, by simp [comp, mat]⟩

end ArtinAllFields.CyclicPatchedModules.CommonCurve
