import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Function PadicInt ProPGrothendieck.IR TrivSqZeroExt
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {χ : PadicCoordinateGroup p 2 →* MvPowerSeries (Fin 2) ℤ_[p]} {V : Type} [Group V] [TopologicalSpace V] [Pf V] (T : CuspidalExtension.ProPSurfaceGroup p 0 3 V) {l : V →* PadicCoordinateGroup p 2}
  {f : V → MvPowerSeries (Fin 2) ℤ_[p]} (un : IsUniversalCharacter₃ χ) (cl : Continuous l) (hl : ∀ k : Fin 2, l (T.c k.castSucc (ofAdd 1)) = ofAdd (Pi.single k 1)) (hf : f ∈ ContinuousTwistedCocycles (χ.comp l))
  (f0 : f (T.c 0 (ofAdd 1)) = 0) (f1 : f (T.c 1 (ofAdd 1)) = 1) {Φ : V → ZMod (p ^ 1) → ℤ_[p]} (h : ShiftedCocycle T Φ)
include un cl hl hf f0 f1 h
theorem sum_mul_root_of_unity_pow_eq {η : ℂ_[p]} (e : η ^ p ^ 1 = 1) {q : V} {y : PadicCoordinateGroup p 2} (hq : f (q * T.c 1 (ofAdd 1) * q⁻¹) = χ (y ^ p ^ 1)) :
    η ^ (toZModPow 1 (nmL T q)).val = 1 ∧ ∑ i, nmI p (Φ q i) * η ^ i.val = nmI p ((l q).toAdd 1 - (y ^ p ^ 1).toAdd 1) := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : Fact (1 < p ^ 1) := ⟨by simpa using hp.out.one_lt⟩
  obtain ⟨ev, c, x1, W, v0, v1⟩ := exists_dual_number_evaluation un e
  have z : ∀ u v, f (u * v) = f u + χ (l u) * f v := (continuous_and_cocycle_of_mem_Zc₂ hf).2
  let ψ : V →* ℂ_[p] := ((fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev).toMonoidHom.comp (χ.comp l)
  have ψa : ∀ u, ψ u = (ev (χ (l u))).fst := fun _ => rfl
  have cψ : Continuous ψ := TrivSqZeroExt.continuous_fst.comp (c.comp (un.1.comp cl))
  have ψe : ψ = nmE T η e := continuous_hom_ext_kc T cψ (continuous_nmE T η e) (Fin.forall_fin_two.2 ⟨by
    change (ev (χ (l (T.c (0 : Fin 2).castSucc (ofAdd 1))))).fst = η ^ (toZModPow 1 (nmL T (T.c 0 (ofAdd 1)))).val
    rw [hl, v0, nmL_c_ofAdd_one]; simp [ZMod.val_one], by
    change (ev (χ (l (T.c (1 : Fin 2).castSucc (ofAdd 1))))).fst = η ^ (toZModPow 1 (nmL T (T.c 1 (ofAdd 1)))).val
    rw [hl, v1, nmL_c_ofAdd_one]; simp⟩)
  have ψv : ∀ u, ψ u = η ^ (toZModPow 1 (nmL T u)).val := fun u => DFunLike.congr_fun ψe u
  have E : (fun u => (ev (f u)).fst) = fun u => ∑ i, nmI p (Φ u i) * η ^ i.val := crossedHom_ext_kc T (ψ := ψ)
    (Submodule.subset_span ⟨TrivSqZeroExt.continuous_fst.comp (c.comp (continuous_and_cocycle_of_mem_Zc₂ hf).1), fun u v => by
      change (ev (f (u * v))).fst = (ev (f u)).fst + ψ u * (ev (f v)).fst
      rw [z, map_add, map_mul, fst_add, fst_mul, ψa]⟩)
    (Submodule.subset_span ⟨continuous_finsetSum _ fun i _ => (continuous_nmI.comp (h.1 i)).mul continuous_const, fun u v => by
      simp only [h.2.1, map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg _ (Fintype.sum_equiv (Equiv.addRight (toZModPow 1 (nmL T u))) _ _ fun i => ?_).symm
      rw [Equiv.coe_addRight, add_sub_cancel_right, ZMod.val_add, ← pow_eq_pow_mod _ e, pow_add, ψv]; ring⟩)
    (Fin.forall_fin_two.2 ⟨by
      change (ev (f (T.c 0 (ofAdd 1)))).fst = ∑ i, nmI p (Φ (T.c 0 (ofAdd 1)) i) * η ^ i.val
      simp [f0, h.2.2.1], by
      change (ev (f (T.c 1 (ofAdd 1)))).fst = ∑ i, nmI p (Φ (T.c 1 (ofAdd 1)) i) * η ^ i.val
      simp [f1, h.2.2.2, apply_ite (nmI p)]⟩)
  have A := congrArg ev (crossedHom_conj_c_one_eq_sub T un hl hf f1 q)
  rw [hq, map_sub, map_mul, x1] at A
  have a1 : (ev (χ (y ^ p ^ 1))).fst = 1 := by rw [map_pow, map_pow, fst_pow, (W y).1]
  have Af := congrArg fst A
  have As := congrArg snd A
  rw [fst_sub, fst_mul, DualNumber.fst_eps, zero_mul, sub_zero, a1] at Af
  rw [snd_sub, (W _).2, (W _).2, a1, ← Af, one_mul, one_mul, DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, zero_mul, zero_add, one_mul] at As
  refine ⟨by rw [← ψv, ψa, ← Af], ?_⟩
  rw [← congrFun E q, map_sub]
  linear_combination As
theorem mem_cover_and_crossed_map_point_mass_key {q : V} {y : PadicCoordinateGroup p 2} (e : f (q * T.c 1 (ofAdd 1) * q⁻¹) = χ (y ^ p ^ 1)) : q ∈ degreePBranchedCover T ∧ ∀ i ≠ 0, Φ q i = 0 := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  refine ⟨?_, fun i i0 => ?_⟩
  · obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ 1)
    have := (sum_mul_root_of_unity_pow_eq T un cl hl hf f0 f1 h hη.pow_eq_one e).1
    rw [hη.pow_eq_one_iff_dvd] at this
    rw [mem_degreePBranchedCover_iff, ← ZMod.val_eq_zero]
    exact Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt _)
  · have := eq_zero_of_sum_mul_rootOfUnity_pow_eq_zero (a := fun i => nmI p (Φ q i) - if i = 0 then nmI p ((l q).toAdd 1 - (y ^ p ^ 1).toAdd 1) else 0) (fun η hη => by
      simp only [sub_mul, Finset.sum_sub_distrib, (sum_mul_root_of_unity_pow_eq T un cl hl hf f0 f1 h hη e).2, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ZMod.val_zero, pow_zero, mul_one, sub_self]) i
    rw [if_neg i0, sub_zero] at this
    exact injective_nmI (this.trans (map_zero _).symm)
end ProPGrothendieck.MotivicMarkedExtensions.G
