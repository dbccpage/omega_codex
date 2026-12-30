import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Differentials.Residue

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open PowerSeries Matrix
open scoped Classical
variable {k : Type} [Field k] {φ φ' : k⟦X⟧ →ₐ[k] k⟦X⟧}
theorem fs_sh (f : k⟦X⟧) : ∃ h, constantCoeff h = coeff 1 f ∧ ∀ φ : k⟦X⟧ →ₐ[k] k⟦X⟧, φ f = φ X * φ h + C (constantCoeff f) := ⟨mk fun n => coeff (n + 1) f, by simp, fun φ =>
  (congrArg φ (eq_X_mul_shift_add_const f)).trans (by rw [map_add, map_mul]; exact congrArg _ (φ.commutes _))⟩
theorem fs_c0 (h : X ∣ φ X) (f) : constantCoeff (φ f) = constantCoeff f := by
  obtain ⟨g, -, e⟩ := fs_sh f
  simp [e, X_dvd_iff.1 h]
theorem fs_c1 (h : X ∣ φ X) (n : ℕ) : X ^ n ∣ φ' X - φ X → ∀ f, X ^ n ∣ φ' f - φ f := n.rec (by simp) fun n i o f => by
  obtain ⟨g, -, e⟩ := fs_sh f
  convert (o.mul_right (φ' g)).add (mul_dvd_mul (i ((pow_dvd_pow _ n.le_succ).trans o) g) h) using 1
  rw [e, e φ]; ring
theorem fs_c2 (h : X ∣ φ X) (h' : X ∣ φ' X) {n : ℕ} (o : X ^ n ∣ φ' X - φ X) (f) : X ^ (n + 1) ∣ φ' f - φ f - C (coeff 1 f) * (φ' X - φ X) := by
  obtain ⟨g, a, e⟩ := fs_sh f
  rw [pow_succ]
  convert (mul_dvd_mul o (X_dvd_iff.2 (show constantCoeff (φ' g - C (coeff 1 f)) = 0 by simp [fs_c0 h', a]))).add (mul_dvd_mul (fs_c1 h n o g) h) using 1
  rw [e, e φ]; ring
theorem fs_ex (h : X ∣ φ X) (n : φ X ≠ 0) : ∃ Ψ : LaurentSeries k →+* LaurentSeries k, ∀ f, Ψ (HahnSeries.ofPowerSeries ℤ k f) = HahnSeries.ofPowerSeries ℤ k (φ f) := by
  have i : Function.Injective ((HahnSeries.ofPowerSeries ℤ k).comp φ.toRingHom) := HahnSeries.ofPowerSeries_injective.comp ((injective_iff_map_eq_zero φ).2 fun f e => by_contra fun z => by
    rw [← X_pow_order_mul_divXPowOrder (f := f), map_mul, map_pow] at e
    have := fs_c0 h (divXPowOrder f)
    rw [(mul_eq_zero.1 e).resolve_left (pow_ne_zero _ n), map_zero] at this
    exact z (constantCoeff_divXPowOrder_eq_zero_iff.1 this.symm))
  exact ⟨_, IsFractionRing.lift_algebraMap (K := LaurentSeries k) i⟩
theorem fs_up {I : Type} [Fintype I] (B : Matrix I I k⟦X⟧) (h : (B.map constantCoeff).det ≠ 0) : (B.map (HahnSeries.ofPowerSeries ℤ k)).det ≠ 0 := fun e => h (by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at e ⊢
  rw [HahnSeries.ofPowerSeries_injective (e.trans (map_zero _).symm), map_zero])
variable {I J O R S : Type} [Fintype I] [Fintype O] [CommRing R] [CommRing S] (e : I ⊕ O ≃ J ⊕ Bool) (κ : J → O) (a₀ : I) (o₀ : O) (α : J → I → R) (β : J → R)
def linearPartMatrix : Matrix (I ⊕ O) (I ⊕ O) R := fun r => (e r).elim (fun j => Sum.elim (α j) fun o => if o = κ j then β j else 0) fun b c => if c = cond b (.inl a₀) (.inr o₀) then 1 else 0
theorem fs_mv (z : I ⊕ O → R) (r) : (linearPartMatrix e κ a₀ o₀ α β *ᵥ z) r = (e r).elim (fun j => ∑ a, z (.inl a) * α j a + z (.inr (κ j)) * β j) fun b => z (cond b (.inl a₀) (.inr o₀)) := by
  simp only [mulVec, linearPartMatrix]
  cases e r
  · simp [dotProduct, mul_comm]
  · simp [dotProduct, -Fintype.sum_sum_type]
omit [Fintype I] [Fintype O] in
theorem fs_mp (f : R →+* S) : (linearPartMatrix e κ a₀ o₀ α β).map f = linearPartMatrix e κ a₀ o₀ (fun j a => f (α j a)) fun j => f (β j) := by
  ext r c
  simp only [linearPartMatrix, map_apply]
  cases e r <;> cases c <;> simp [apply_ite f]
def FsR : Prop := ∀ (μ : I → R) (ν : O → R), μ a₀ = 0 → ν o₀ = 0 → (∀ j, ∑ a, μ a * α j a + ν (κ j) * β j = 0) → μ = 0 ∧ ν = 0
theorem det_linearPartMatrix_ne_zero_iff [IsDomain R] : (linearPartMatrix e κ a₀ o₀ α β).det ≠ 0 ↔ FsR κ a₀ o₀ α β := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h μ ν a b c => ?_, fun h ⟨z, a, b⟩ => a ?_⟩
  · have : Sum.elim μ ν = 0 := by_contra fun n => h ⟨_, n, funext fun r => by
      rw [fs_mv]
      rcases e r with j | _ | _
      exacts [c j, b, a]⟩
    exact ⟨funext fun i => congrFun this (.inl i), funext fun i => congrFun this (.inr i)⟩
  have c := fun r => (fs_mv e κ a₀ o₀ α β z (e.symm r)).symm.trans (congrFun b _)
  simp only [e.apply_symm_apply] at c
  have := h (z ∘ .inl) (z ∘ .inr) (c (.inr true)) (c (.inr false)) fun j => c (.inl j)
  exact funext (Sum.rec (congrFun this.1) (congrFun this.2))
include e o₀ in
theorem fs_sol (nw : ContractionStatement) (f : J → I → k⟦X⟧) (f0 : ∀ j, constantCoeff (f j a₀) = 0) (h : ∀ o, FsR κ a₀ o (fun j a => constantCoeff (f j a)) fun j => coeff 1 (f j a₀)) :
    ∃ (φ : O → k⟦X⟧ →ₐ[k] k⟦X⟧) (l : I → k⟦X⟧), (∀ o, X ∣ φ o X ∧ φ o X ≠ 0) ∧ l a₀ = 1 ∧ (∀ a ≠ a₀, constantCoeff (l a) = 0) ∧ ∀ j, ∑ a, l a * φ (κ j) (f j a) = 0 := by
  choose! σ hσ using fun (s : k⟦X⟧) (o : X ∣ s) => show ∃ φ : k⟦X⟧ →ₐ[k] k⟦X⟧, φ X = s from ⟨substAlgHom (HasSubst.of_constantCoeff_zero' (X_dvd_iff.1 o)), substAlgHom_X _⟩
  let G (z : I ⊕ O → k⟦X⟧) (j : J) := σ (z (.inr (κ j))) (f j a₀) + ∑ a, z (.inl a) * σ (z (.inr (κ j))) (f j a)
  have es : ∀ v w (m : ℕ), (∀ i, X ∣ v i ∧ X ^ (m + 1) ∣ w i) → ∀ j, X ^ (m + 2) ∣ G (v + w) j - G v j - (∑ a, w (.inl a) * C (constantCoeff (f j a)) + w (.inr (κ j)) * C (coeff 1 (f j a₀))) := fun v w m o j => by
    have a := (o (.inr (κ j))).1
    have b := a.add ((dvd_pow_self _ m.succ_ne_zero).trans (o (.inr (κ j))).2)
    have c : w (.inr (κ j)) = _ := (add_sub_cancel_left _ _).symm.trans (congrArg₂ _ (hσ _ b) (hσ _ a)).symm
    have d := c ▸ (o (.inr (κ j))).2
    rw [← hσ _ a] at a
    rw [← hσ _ b] at b
    convert (fs_c2 a b d (f j a₀)).add (Finset.dvd_sum fun i (_ : i ∈ Finset.univ) => (mul_dvd_mul (fs_c1 a _ d (f j i)) (o (.inl i)).1).add
      (mul_dvd_mul (o (.inl i)).2 (X_dvd_iff.2 (show constantCoeff (_ - C (constantCoeff (f j i))) = 0 by rw [map_sub, fs_c0 b (f j i), constantCoeff_C, sub_self])))) using 1
    simp only [G, ← c, Pi.add_apply, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm _ (v _)]
    ring
  have G0 : ∀ j, G 0 j = 0 := fun j => by
    obtain ⟨g, -, e⟩ := fs_sh (f j a₀)
    simp [G, e, hσ 0 (dvd_zero _), f0]
  obtain ⟨z, z1, z2⟩ := nw k _ (fun z r => (e r).elim (G z) fun b => z (cond b (.inl a₀) (.inr o₀)) - cond b 0 X) _ (by convert (det_linearPartMatrix_ne_zero_iff e κ a₀ o₀ _ _).2 (h o₀)) (fun r => by
    rcases e r with j | _ | _ <;> simp [G0]) fun v w m o r => by
      rw [fs_mp, fs_mv]
      rcases e r with j | b
      exacts [es v w m o j, by simp]
  replace z2 := fun r => congrFun z2 (e.symm r)
  simp only [e.apply_symm_apply] at z2
  have a : z (.inl a₀) = 0 := (sub_zero _).symm.trans (z2 (.inr true))
  refine ⟨fun o => σ (z (.inr o)), fun a => Pi.single (M := fun _ => k⟦X⟧) a₀ 1 a + z (.inl a), fun o => ?_, by simp [a], fun a n => by simp [n, X_dvd_iff.1 (z1 _)], fun j => ?_⟩
  · rw [hσ _ (z1 _)]
    refine ⟨z1 _, fun n => ?_⟩
    simpa [show z (.inr o₀) = X from sub_eq_zero.1 (z2 (.inr false))] using congrFun (h o (fun a => coeff 1 (z (.inl a))) (fun o => coeff 1 (z (.inr o))) (by simp [a]) (by simp [n]) fun j => by
      have := X_pow_dvd_iff.1 (es 0 z 0 (fun i => ⟨dvd_zero _, by simpa using z1 i⟩) j) 1 (by omega)
      rw [G0, zero_add, show G z j = 0 from z2 (.inl j), sub_self, zero_sub, map_neg, neg_eq_zero] at this
      simpa using this).2 o₀
  simpa [add_mul, Finset.sum_add_distrib, Pi.single_apply] using z2 (.inl j)
theorem exists_linearIndependent_fin_zero_eq {M : Type} [AddCommGroup M] [Module k M] {x : M} (h : x ≠ 0) (m : ℕ) : m < Module.finrank k M → ∃ v : Fin (m + 1) → M, LinearIndependent k v ∧ v 0 = x :=
  m.rec (fun _ => ⟨fun _ => x, .of_subsingleton (ι := Fin 1) 0 h, rfl⟩) fun m i l => by
    obtain ⟨v, a, b⟩ := i (by omega)
    obtain ⟨y, c⟩ := exists_linearIndependent_snoc_of_lt_finrank a l
    exact ⟨_, c, (Fin.snoc_castSucc (α := fun _ => M) y v 0).trans b⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
