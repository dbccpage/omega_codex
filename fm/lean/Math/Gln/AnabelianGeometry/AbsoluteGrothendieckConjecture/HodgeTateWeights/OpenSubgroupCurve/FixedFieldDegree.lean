import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Main

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
open AbsoluteGrothendieck.L0
variable {p : ℕ} [Fact p.Prime]

theorem geometric_group_eq_top {X : R.Ctx p} {A : R.Arith X} (T : R.Pre A) (hE : T.E = ⊤) : T.D = ⊤ := by
  show T.E.comap SemidirectProduct.inl = ⊤
  rw [hE, Subgroup.comap_top]

theorem fixedField_top_eq_bot {X : R.Ctx p} {A : R.Arith X} (T : R.Pre A) (hE : T.E = ⊤)
    (j : T.KK →ₐ[RatFunc (Qb p)] RatFuncAlgClosure p) (π : RatFuncAbsGaloisGroup p →* X.F)
    (hj : ∀ (γ : RatFuncAbsGaloisGroup p) (z : T.KK), j (T.a (π γ) z) = γ (j z)) : T.M ⊤ = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have hz' : ∀ d ∈ T.D ⊓ ⊤, T.a d z = z := hz
  have hf : ∀ γ : RatFuncAbsGaloisGroup p, γ (j z) = j z := fun γ => by
    rw [← hj, hz' (π γ) ⟨by rw [geometric_group_eq_top T hE]; trivial, trivial⟩]
  obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := RatFunc (Qb p)) (j z)).2 hf
  rw [IntermediateField.mem_bot]
  refine ⟨r, j.toRingHom.injective ?_⟩
  show j _ = j z
  rw [← hr]
  exact j.commutes r

variable (p) in
theorem finrank_fixedField_eq_index {X : R.Ctx p} {A : R.Arith X} (T : R.Pre A) (hE : T.E = ⊤)
    (j : T.KK →ₐ[RatFunc (Qb p)] RatFuncAlgClosure p) (π : RatFuncAbsGaloisGroup p →* X.F)
    (hj : ∀ (γ : RatFuncAbsGaloisGroup p) (z : T.KK), j (T.a (π γ) z) = γ (j z)) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    Module.finrank (RatFunc (Qb p)) (T.M V) = V.index := by
  have hG := R.r_Gal p X A T.toPre0 ⊤ isOpen_univ
  have h1 := hG.2.2.2.1 V hV le_top
  have h2 : Module.finrank (RatFunc (Qb p)) (T.M ⊤) = 1 := by
    rw [fixedField_top_eq_bot T hE j π hj]
    exact IntermediateField.finrank_bot
  have h3 : (T.D ⊓ V).relIndex (T.D ⊓ ⊤) = V.index := by
    rw [geometric_group_eq_top T hE, top_inf_eq, inf_top_eq, Subgroup.relIndex_top_right]
  have h4 : Module.finrank (RatFunc (Qb p)) (T.toPre0.M V) =
      (T.D ⊓ V).relIndex (T.D ⊓ ⊤) * Module.finrank (RatFunc (Qb p)) (T.toPre0.M ⊤) := h1
  rw [h3] at h4
  rw [h2, mul_one] at h4
  exact h4

end AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
