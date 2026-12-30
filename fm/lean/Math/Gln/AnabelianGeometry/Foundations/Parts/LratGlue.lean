import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.SubgroupStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B CurveTraceFormula GeometricTowerFields

theorem parts_lemma107 {O F : Type} [CommRing O] [CommRing F] (ι : O →+* F) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) O) : Matrix.trace (M.map ι) = ι (Matrix.trace M) := by
  simp [Matrix.trace, map_sum]

theorem parts_lemma106 (hR : CurveTraceFormula.Stmt) (ha : EquivariantTraceFormula) (hb : ExistsTowerSetup) (hc : FixedPlaceTraceCount)
    (hd : DualInvariantsVanish) : AveragedTwistedLefschetz := by
  intro l p _ hp hlp ka K _ _ _ _ _ hF pi hpi E _ _ _ _ _ j W hW hD s hsc hs2 hs1 f ch et h3f hH hG
  obtain ⟨L', _, SL, O, _, _, _, _, _, ι, ρ, act, Ψ, U, Γ, _, _, lift, σΓ, ph0, hS⟩ :=
    hb l p hp hlp ka K hF pi hpi E j W hW hD s hsc hs2 hs1 f ch et h3f hH hG
  have hS' := hS
  obtain ⟨-, -, hk, hCI, hFL, hA, hAlg, hl, hHyp, hNe, hι, hιn, hcont, hact, hρW, hΨW, hcomp,
    hnorm, -, hUet, -, -, hUin, -, -, -, hlmul, hlconj, hFr⟩ := hS
  have hinv := hd l p hp hlp ka K hF pi hpi E j W hW hD s hsc hs2 hs1 f ch et h3f hH hG L' SL O ι ρ
    act Ψ U Γ lift σΓ ph0 hS'
  obtain ⟨r, ta, hta1, htr⟩ := ha hR (kk p K) L' (HE.Cl K) l SL O (HE.GK K) act ρ Ψ hk hCI hFL hA
    hAlg hl hHyp hNe hcont hcomp hnorm hinv
  have hUta : ∀ u ∈ U, ta u = 1 := by
    intro u hu
    obtain ⟨g0, hg0⟩ := hUin u hu
    refine hta1 u g0 hg0 fun v => ?_
    funext i
    apply hι
    have h1 := congrFun (hΨW u v) i
    have h2 := congrFun (hρW g0 u (fun x => by rw [← hg0 x]; exact hact u x) v) i
    exact h1.trans h2.symm
  let mp : Matrix.GeneralLinearGroup (Fin r) O →* Matrix.GeneralLinearGroup (Fin r) (EllAdicAlgClosure l) :=
    Units.map ((ι.mapMatrix : Matrix (Fin r) (Fin r) O →+* Matrix (Fin r) (Fin r) (EllAdicAlgClosure l)) :
      Matrix (Fin r) (Fin r) O →* Matrix (Fin r) (Fin r) (EllAdicAlgClosure l))
  let tb : HE.GK K →* Matrix.GeneralLinearGroup (Fin r) (EllAdicAlgClosure l) := mp.comp ta
  have htbv : ∀ σ, ((tb σ : Matrix.GeneralLinearGroup (Fin r) (EllAdicAlgClosure l)) : Matrix (Fin r) (Fin r) (EllAdicAlgClosure l)) =
      (ta σ : Matrix (Fin r) (Fin r) O).map ι := fun σ => rfl
  have key : ∀ a b, a⁻¹ * b ∈ U → tb b = tb a := by
    intro a b hab
    have : b = a * (a⁻¹ * b) := by group
    rw [this, map_mul, MonoidHom.comp_apply, MonoidHom.comp_apply, hUta _ hab, map_one, mul_one]
  have keye : ∀ a b, a⁻¹ * b ∈ U → et b = et a := by
    intro a b hab
    have : b = a * (a⁻¹ * b) := by group
    rw [this, map_mul, hUet _ hab, mul_one]
  have hl1 : tb (lift 1) = 1 := by
    have h := key _ _ (hlmul 1 1)
    rw [map_mul, mul_one] at h
    have := congrArg ((tb (lift 1))⁻¹ * ·) h
    simpa using this
  have hl1e : et (lift 1) = 1 := by
    have h := keye _ _ (hlmul 1 1)
    rw [map_mul, mul_one] at h
    have := congrArg ((et (lift 1))⁻¹ * ·) h
    simpa using this
  let τ : Γ →* Matrix.GeneralLinearGroup (Fin r) (EllAdicAlgClosure l) :=
    { toFun := fun γ => tb (lift γ)
      map_one' := hl1
      map_mul' := fun γ δ => by rw [← map_mul]; exact (key _ _ (hlmul γ δ)).symm }
  let e : Γ →* (EllAdicAlgClosure l)ˣ :=
    { toFun := fun γ => (et (lift γ))⁻¹
      map_one' := by simp only [hl1e, inv_one]
      map_mul' := fun γ δ => by
        rw [← mul_inv, ← map_mul, keye _ _ (hlmul γ δ)] }
  have hcard : (Fintype.card Γ : EllAdicAlgClosure l) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨r, Γ, inferInstance, inferInstance, τ, e, tb ph0, σΓ, ph0⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    rw [htbv, Matrix.map_apply]; exact hιn _
  · intro i k
    rw [← map_inv, htbv, Matrix.map_apply]; exact hιn _
  · intro γ
    show tb ph0 * tb (lift γ) * (tb ph0)⁻¹ = tb (lift (σΓ γ))
    rw [← map_inv, ← map_mul, ← map_mul]
    exact (key _ _ (hlconj γ))
  · intro γ
    show (et (lift (σΓ γ)))⁻¹ = (et (lift γ))⁻¹
    rw [← keye _ _ (hlconj γ), map_mul, map_mul, map_inv]
    congr 1
    rw [mul_comm (et ph0), mul_assoc, mul_inv_cancel, mul_one]
  · intro m hm
    have hex : ∀ γ, ∃ (Wp : HPlace (kk p K) L' → towerPlace (kk p K) L' (HE.Cl K) l SL)
        (gx : HPlace (kk p K) L' → towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l SL),
        ∀ x, x ∉ SL → phFix (act (lift γ * ph0 ^ m)) x →
          lies (Wp x) x ∧ keeps (act (lift γ * ph0 ^ m)) (gx x) (Wp x) :=
      fun γ => (htr _ _ (hFr m hm γ)).2.1
    choose Wp gx hWg using hex
    have hC := hc l p hp hlp ka K hF pi hpi E j W hW hD s hsc hs2 hs1 f ch et h3f hH hG L' SL O ι ρ
      act Ψ U Γ lift σΓ ph0 hS' m hm Wp gx hWg
    rw [← mul_div_cancel_right₀ (tS pi f (y0 j W s) ch m) hcard, hC, ← neg_div,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [(htr _ _ (hFr m hm γ)).2.2 (Wp γ) (gx γ) (hWg γ)]
    show (et (lift γ * ph0 ^ m) : EllAdicAlgClosure l) * ι (-(((Nat.card ka ^ m : ℕ) : O) *
        Matrix.trace (ta (lift γ * ph0 ^ m) : Matrix (Fin r) (Fin r) O))) =
      -(((et (lift γ))⁻¹⁻¹ : (EllAdicAlgClosure l)ˣ) * (((Nat.card ka : EllAdicAlgClosure l) * ((et ph0⁻¹)⁻¹ : (EllAdicAlgClosure l)ˣ)) ^ m *
        Matrix.trace ((tb (lift γ) : Matrix (Fin r) (Fin r) (EllAdicAlgClosure l)) *
          (tb ph0 : Matrix (Fin r) (Fin r) (EllAdicAlgClosure l)) ^ m)))
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← map_pow, ← map_mul, htbv,
      parts_lemma107, inv_inv, map_inv, inv_inv, map_neg, map_mul ι, map_natCast, map_mul et, map_pow et,
      Units.val_mul, Units.val_pow_eq_pow_val]
    push_cast
    ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
