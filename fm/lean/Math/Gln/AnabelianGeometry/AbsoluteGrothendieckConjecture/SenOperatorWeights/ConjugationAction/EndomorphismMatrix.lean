import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ConjugationAction.Linearity

namespace AbsoluteGrothendieck.OpenSubgroupModule.ConjugationAction₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_matrix_of_endomorphism {X : Ctx p} (M : Mod X) (φ : X.F → X.F) (hc : Continuous φ)
    (hm : ∀ x y, φ (x * y) = φ x * φ y) (hV : ∀ z ∈ M.V, φ z ∈ M.V) :
    ∃ π : Fin M.h → Fin M.h → ℤ_[p], ∀ z ∈ M.V, M.ab (φ z) = ∑ i, M.ab z i • π i := by
  have hab := M.pair.2.2.1
  have hl : ∀ j, IsHom p M.V fun z => M.ab (φ z) j := fun j =>
    ⟨(hab j).1.comp hc.continuousOn fun z hz => hV z hz,
      fun x hx y hy => by simp only [hm]; exact (hab j).2 _ (hV x hx) _ (hV y hy)⟩
  choose π hπ using fun j => isHom_linear_in_abelianisation hab M.pair.2.2.2.1 M.full (hl j)
  refine ⟨fun i j => π j i, fun z hz => funext fun j => ?_⟩
  rw [hπ j z hz, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem continuous_galois_action₂ (X : Ctx p) (σ : X.H0) : Continuous fun y : X.F => X.ρ σ y :=
  (X.hyp.2.2.2.2.1 : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2).comp
    (continuous_const.prodMk continuous_id)

def twistedConj₄ (X : Ctx p) (v : X.F) (σ : X.H0) (y : X.F) : X.F := v * X.ρ σ y * v⁻¹
def twistedConjInv₂ (X : Ctx p) (v : X.F) (σ : X.H0) (y : X.F) : X.F := X.ρ σ⁻¹ (v⁻¹ * y * v)

theorem twistedConj_twistedConjInv₂ (X : Ctx p) (v : X.F) (σ : X.H0) (y : X.F) : twistedConj₄ X v σ (twistedConjInv₂ X v σ y) = y := by
  simp only [twistedConj₄, twistedConjInv₂]
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]; group

theorem twistedConjInv_twistedConj₂ (X : Ctx p) (v : X.F) (σ : X.H0) (y : X.F) : twistedConjInv₂ X v σ (twistedConj₄ X v σ y) = y := by
  simp only [twistedConj₄, twistedConjInv₂]
  rw [show v⁻¹ * (v * X.ρ σ y * v⁻¹) * v = X.ρ σ y by group, ← MulAut.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, MulAut.one_apply]

theorem exists_bijective_matrix_twistedConj₂ (X : Ctx p) (M : Mod X) (v : X.F) (σ : X.H0)
    (h1 : ∀ y, v * X.ρ σ y * v⁻¹ ∈ M.V ↔ y ∈ M.V) :
    ∃ π : Fin M.h → Fin M.h → ℤ_[p], (∀ z ∈ M.V, M.ab (v * X.ρ σ z * v⁻¹) = ∑ i, M.ab z i • π i) ∧
      Function.Bijective (fun z : Fin M.h → ℤ_[p] => ∑ i, z i • π i) := by
  have hc : Continuous (twistedConj₄ X v σ) :=
    (continuous_const.mul (continuous_galois_action₂ X σ)).mul continuous_const
  have hc' : Continuous (twistedConjInv₂ X v σ) :=
    (continuous_galois_action₂ X σ⁻¹).comp ((continuous_const.mul continuous_id).mul continuous_const)
  have hm : ∀ x y, twistedConj₄ X v σ (x * y) = twistedConj₄ X v σ x * twistedConj₄ X v σ y := fun x y => by
    simp only [twistedConj₄, map_mul]; group
  have hm' : ∀ x y, twistedConjInv₂ X v σ (x * y) = twistedConjInv₂ X v σ x * twistedConjInv₂ X v σ y := fun x y => by
    simp only [twistedConjInv₂]; rw [← map_mul]; congr 1; group
  have hV : ∀ z ∈ M.V, twistedConj₄ X v σ z ∈ M.V := fun z hz => (h1 z).2 hz
  have hV' : ∀ z ∈ M.V, twistedConjInv₂ X v σ z ∈ M.V := fun z hz =>
    (h1 _).1 (by rw [show v * X.ρ σ (twistedConjInv₂ X v σ z) * v⁻¹ = twistedConj₄ X v σ (twistedConjInv₂ X v σ z) from rfl,
      twistedConj_twistedConjInv₂]; exact hz)
  obtain ⟨π, hπ⟩ := exists_matrix_of_endomorphism M _ hc hm hV
  obtain ⟨π', hπ'⟩ := exists_matrix_of_endomorphism M _ hc' hm' hV'
  refine ⟨π, hπ, ⟨fun a b hab => ?_, fun a => ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := M.pair.2.2.2.1 a
    obtain ⟨y, hy, rfl⟩ := M.pair.2.2.2.1 b
    have e : M.ab (twistedConj₄ X v σ x) = M.ab (twistedConj₄ X v σ y) := by
      rw [hπ x hx, hπ y hy]; exact hab
    rw [← twistedConjInv_twistedConj₂ X v σ x, ← twistedConjInv_twistedConj₂ X v σ y, hπ' _ (hV x hx), hπ' _ (hV y hy), e]
  · obtain ⟨z, hz, rfl⟩ := M.pair.2.2.2.1 a
    refine ⟨M.ab (twistedConjInv₂ X v σ z), ?_⟩
    simp only
    rw [← hπ _ (hV' z hz), twistedConj_twistedConjInv₂]

end
end AbsoluteGrothendieck.OpenSubgroupModule.ConjugationAction₂
