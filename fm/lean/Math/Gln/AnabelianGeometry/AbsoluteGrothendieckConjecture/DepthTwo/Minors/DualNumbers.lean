import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Minors.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.D

open Matrix Finset TrivSqZeroExt

noncomputable section

theorem dualNumber_snd_prod {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → DualNumber K) :
    (∏ i ∈ s, x i).snd = ∑ c ∈ s, (x c).snd * ∏ i ∈ s.erase c, (x i).fst := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hfp : (∏ i ∈ s, x i).fst = ∏ i ∈ s, (x i).fst :=
      map_prod (TrivSqZeroExt.fstHom K K K) _ _
    rw [Finset.prod_insert hk, DualNumber.snd_mul, ih, Finset.sum_insert hk,
      Finset.erase_insert hk, hfp, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro c hc
    have hck : c ≠ k := fun h => hk (h ▸ hc)
    rw [Finset.erase_insert_of_ne hck.symm, Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
    ring

theorem snd_det {K : Type*} [CommRing K] {n : ℕ} (f0 f1 : Fin n → Fin n → K) :
    (Matrix.of fun a b => (inl (f0 a b) + DualNumber.eps * inl (f1 a b) : DualNumber K)).det.snd =
      ∑ c : Fin n, ((Matrix.of f0).updateCol c (fun a => f1 a c)).det := by
  have hR : ∀ c : Fin n, ((Matrix.of f0).updateCol c (fun a => f1 a c)).det =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : K) *
        (f1 (σ c) c * ∏ i ∈ Finset.univ.erase c, f0 (σ i) i) := by
    intro c
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c), Matrix.updateCol_self]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi), Matrix.of_apply]
  rw [Finset.sum_congr rfl (fun c _ => hR c), Finset.sum_comm, Matrix.det_apply',
    TrivSqZeroExt.snd_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [DualNumber.snd_mul, dualNumber_snd_prod, Finset.mul_sum]
  have hs : ((Equiv.Perm.sign σ : ℤ) : DualNumber K).snd = 0 := by simp
  have hf : ((Equiv.Perm.sign σ : ℤ) : DualNumber K).fst = ((Equiv.Perm.sign σ : ℤ) : K) := by simp
  rw [hs, zero_mul, add_zero, hf]
  apply Finset.sum_congr rfl
  intro c _
  have h1 : (Matrix.of (fun a b => (inl (f0 a b) + DualNumber.eps * inl (f1 a b) : DualNumber K))
      (σ c) c).snd = f1 (σ c) c := by
    rw [Matrix.of_apply]; simp
  have h2 : ∀ i, (Matrix.of (fun a b => (inl (f0 a b) + DualNumber.eps * inl (f1 a b) : DualNumber K))
      (σ i) i).fst = f0 (σ i) i := by
    intro i; rw [Matrix.of_apply]; simp
  rw [h1]
  simp only [h2]

theorem minorEpsCoeff_eq : minorEpsCoeffEqSum := by
  intro K _ R m B0 B1 I J
  unfold minorEpsCoeff minorColumnReplaceSum sortedMinor
  split_ifs with h
  · exact snd_det (fun a b : Fin m => B0 (I.orderEmbOfFin h.1 a) (J.orderEmbOfFin h.2 b))
      (fun a b : Fin m => B1 (I.orderEmbOfFin h.1 a) (J.orderEmbOfFin h.2 b))
  · rfl

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.D
