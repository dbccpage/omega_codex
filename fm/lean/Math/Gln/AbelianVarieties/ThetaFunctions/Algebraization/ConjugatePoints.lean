import Gln.AbelianVarieties.ThetaFunctions.Algebraization.UniformizationDefs
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.LawPart02
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.PolynomialLemmas
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.LawPart01
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.PolynomialContinuity
import Gln.AbelianVarieties.ThetaFunctions.Algebraization.SegreProduct
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

namespace ThetaAlgebraization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial Five ThetaGeometricPoints
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : Qb →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : Fld}
set_option linter.unusedSectionVars false

theorem Tor.pow (h : Tor e Λ f) (n : ℕ) : Tor e (AddSubgroup.pi Set.univ fun _ : Fin n => Λ)
    fun (z : Fin n → E) (x : Fin n → ι) => ∏ j, f (z j) (x j) :=
  btw_seg h

def isConjugatePoint (f : E → ι → ℂ) (σ : RingAut ℂ) (z w : E) : Prop :=
  ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

theorem btw_ne (h : Tor e Λ f) {σ : RingAut ℂ} {z : E} {c : ℂ} {y : ι → ℂ}
    (k : (fun i => σ (f z i)) = c • y) : c ≠ 0 := by
  rintro rfl
  exact h.ne z (funext fun i => (map_eq_zero_iff σ σ.injective).1 (by simpa using congrFun k i))

theorem btw_uniq (h : Tor e Λ f) {σ : RingAut ℂ} {z w w' : E} (a : isConjugatePoint f σ z w) :
    isConjugatePoint f σ z w' ↔ w - w' ∈ Λ := by
  obtain ⟨c, hc⟩ := a
  rw [← h.inj]
  refine ⟨fun ⟨c', hc'⟩ => ⟨c⁻¹ * c', ?_⟩, fun ⟨c', hc'⟩ => ⟨c * c', ?_⟩⟩
  · rw [mul_smul, ← hc', hc, inv_smul_smul₀ (btw_ne h hc)]
  · rw [hc, hc', mul_smul]

theorem btw_via (h : Tor e Λ f) {σ : RingAut ℂ} {Q : E → E → Prop} (h₁ : ∀ z, ∃ w, Q z w)
    (h₂ : ∀ z w z' w', Q z w → Q z' w' → Q (z + z') (w + w')) (h₃ : ∀ z w, Q z w → isConjugatePoint f σ z w) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, Via f σ φ := by
  choose W hW using h₁
  let ψ : E →+ E ⧸ Λ := AddMonoidHom.mk' (fun z => W z) fun z z' =>
    QuotientAddGroup.eq_iff_sub_mem.2
      ((btw_uniq h (h₃ _ _ (hW _))).1 (h₃ _ _ (h₂ _ _ _ _ (hW z) (hW z'))))
  refine ⟨QuotientAddGroup.lift Λ ψ fun z hz => ?_, fun z w k =>
    (btw_uniq h (h₃ _ _ (hW z))).2 (QuotientAddGroup.eq_iff_sub_mem.1 k)⟩
  refine Eq.trans (QuotientAddGroup.eq_iff_sub_mem.2 ((btw_uniq h (h₃ _ _ (hW z))).1 ?_)) ψ.map_zero
  obtain ⟨c, hc⟩ := (h.inj z 0).2 (by rwa [sub_zero])
  obtain ⟨c', hc'⟩ := h₃ _ _ (hW 0)
  refine ⟨σ c * c', ?_⟩
  rw [mul_smul, ← hc', hc]
  exact funext fun i => map_mul σ _ _

theorem btw_comm (h : Tor e Λ f) {T : E →L[ℂ] E} (hT : ∀ z ∈ Λ, T z ∈ Λ) {g : RingAut Qb}
    {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x)) (k : ∀ w (n : ℕ), n ≠ 0 → n • w ∈ Λ →
      ∃ z, isConjugatePoint f σ z w ∧ isConjugatePoint f σ (T z) (T w)) {z w : E} (a : isConjugatePoint f σ z w) :
    isConjugatePoint f σ (T z) (T w) := by
  obtain ⟨p, d, -, p1, p2⟩ := (h.laws h (J := Unit) (T.comp (ContinuousLinearMap.proj ()))
    fun z hz => hT _ (hz ())).congr (β := ℂˣ × E) (x' := fun b _ => (b.1 : ℂ) • f b.2)
    (y' := fun b => f (T b.2)) (fun b => ⟨fun _ => b.2, fun _ => ⟨b.1, b.1.ne_zero, rfl⟩, 1,
      (one_smul _ _).symm⟩) (1, z)
  have cj : ∀ (y : (Σ _ : Unit, ι) → ℂ) i, σ (eval₂ e y (p i)) =
      eval₂ (e.comp g.toRingHom) (fun s => σ (y s)) (p i) := fun y i =>
    (eval₂_comp_left σ.toRingHom e y (p i)).trans (by
      rw [show σ.toRingHom.comp e = e.comp g.toRingHom from RingHom.ext hσ]; rfl)
  obtain ⟨c, hc⟩ := a
  have all : ∀ i j w, eval₂ (e.comp g.toRingHom) (fun s => c * f w s.2) (p i) * f (T w) j =
      eval₂ (e.comp g.toRingHom) (fun s => c * f w s.2) (p j) * f (T w) i := fun i j => by
    have ct : ∀ i, Continuous fun w =>
        eval₂ (e.comp g.toRingHom) (fun s : Σ _ : Unit, ι => c * f w s.2) (p i) := fun i => by
      simp only [eval₂_eq_eval_map]
      exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun s =>
        continuous_const.mul ((continuous_apply _).comp h.diff.continuous))
    have cf : ∀ i, Continuous fun w => f (T w) i := fun i =>
      (continuous_apply i).comp (h.diff.continuous.comp T.continuous)
    refine congrFun (Continuous.ext_on h.dense ((ct i).mul (cf j)) ((ct j).mul (cf i)) ?_)
    rintro w ⟨n, n0, hn⟩
    obtain ⟨z, ⟨a, ha⟩, b, hb⟩ := k w n n0 hn
    have a0 := btw_ne h ha
    obtain ⟨t, ht⟩ := p2 (Units.mk0 _ ((map_ne_zero σ.symm).2 (div_ne_zero (btw_ne h hc) a0)), z)
    have v : ∀ i, eval₂ (e.comp g.toRingHom) (fun s : Σ _ : Unit, ι => c * f w s.2) (p i) =
        σ t * (b * f (T w) i) := fun i => by
      have := (cj _ i).symm.trans (congrArg σ (congrFun ht i))
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Units.val_mk0, RingEquiv.apply_symm_apply,
        congrFun ha, congrFun hb, ← mul_assoc, div_mul_cancel₀ _ a0] at this
      rw [this, mul_assoc]
    simp only [v]
    ring
  obtain ⟨t, ht⟩ := p2 (1, z)
  have v : ∀ i, eval₂ (e.comp g.toRingHom) (fun s : Σ _ : Unit, ι => c * f w s.2) (p i) =
      σ t * σ (f (T z) i) := fun i => by
    simpa only [Pi.smul_apply, smul_eq_mul, map_mul, Units.val_one, map_one, one_mul, congrFun hc]
      using (cj _ i).symm.trans (congrArg σ (congrFun ht i))
  have t0 : σ t ≠ 0 := (map_ne_zero σ).2 (by
    rintro rfl
    exact p1 (ht.trans (zero_smul _ _)))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (T w))
  refine ⟨σ (f (T z) j) / f (T w) j, funext fun i => ?_⟩
  have := all i j w
  rw [v, v, mul_assoc, mul_assoc] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
  exact mul_left_cancel₀ t0 this

end ThetaAlgebraization
