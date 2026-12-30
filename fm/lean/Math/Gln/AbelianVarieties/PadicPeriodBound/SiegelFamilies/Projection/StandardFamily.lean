import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Projection.Family

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.I.Hy
variable {K : IntermediateField ℚ ℂ} {b n m g : ℕ} {D : ProjectionData₂ (IntegersAwayFrom₂ K b) (CharacteristicVector₂ (g + g)) n m} {Z : Lin n g} (h : Hy D Z)
include h

theorem bn (τ) : bd (Phi D Z) τ ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 h.b0)) τ.2.2

theorem full (hM : ModStmt) (φ : RegK (Phi D Z) K →+* ℂ) (hφ : ∀ (f : RegK (Phi D Z) K) (a : ℂ), a ∈ K → f.1 = (fun _ => a) → φ f = a) :
    ∃ τ : (Phi D Z).T, ∀ f, φ f = f.1 τ := by
  have br := brgRow K n g (Phi D Z) h.b0
  let c : IntegersAwayFrom₂ K b →+* RegK (Phi D Z) K := RingHom.codRestrict (Pi.ringHom fun _ => (IntegersAwayFrom₂ K b).subtype) _ fun a =>
    (br _).2 ⟨_, (Phi D Z).Reg.algebraMap_mem a, fun _ => rfl⟩
  let xr : CharacteristicVector₂ (g + g) → RegK (Phi D Z) K := fun i => ⟨fun τ => xi D Z τ i, (br _).2 ⟨_, coeffFunction_mem_regular D Z _, fun τ => h.normalisedNull_eq_coeffFunction τ.2 i⟩⟩
  let rr : PP n (IntegersAwayFrom₂ K b) → RegK (Phi D Z) K := fun B => ⟨fun τ => cf D Z B τ, (br _).2 ⟨_, coeffFunction_mem_regular D Z _, fun _ => rfl⟩⟩
  let ev := fun τ : (Phi D Z).T => (Pi.evalRingHom _ τ).comp (RegK (Phi D Z) K).subtype
  have e0 : φ.comp c = (IntegersAwayFrom₂ K b).subtype := RingHom.ext fun a => hφ _ a (LevelRing.K.localisedIntegers_le_toSubring a.2) rfl
  have e1 : ∀ f τ, (MvPolynomial.eval₂ c xr f).1 τ = MvPolynomial.eval₂ (IntegersAwayFrom₂ K b).subtype (xi D Z τ) f := fun f τ =>
    MvPolynomial.eval₂_comp_left (ev τ) c xr f
  have e2 : ∀ f, φ (MvPolynomial.eval₂ c xr f) = MvPolynomial.eval₂ (IntegersAwayFrom₂ K b).subtype (φ ∘ xr) f := fun f => by
    rw [MvPolynomial.eval₂_comp_left, e0]
  obtain ⟨Ω, a, s, e⟩ := hM g (φ ∘ xr) (fun e f h1 h2 => (h.gen _).1 (fun k => by
      rw [← e2, show MvPolynomial.eval₂ c xr (D.s k) = 0 from Subtype.ext (funext fun τ => (e1 _ τ).trans (h.xi_s τ.2.1 k)), map_zero]) f ⟨⟨e, h1⟩, h2⟩)
    fun β => by_contra fun k => by
      have : ∑ δ, rr (D.Q β δ) * xr (cl β δ) = 1 := Subtype.ext (funext fun τ => (map_sum (ev τ) _ _).trans (h.sum_coeffFunction_mul_eq_one τ.2 β))
      have := congrArg φ this
      rw [map_sum, Finset.sum_eq_zero fun δ _ => by
        rw [map_mul, show φ (xr (cl β δ)) = 0 from by_contra fun z => k ⟨δ, z⟩, mul_zero], map_one] at this
      exact zero_ne_one this
  obtain ⟨τ, rfl⟩ := (h.rng.2 Ω).2 s.1
  have l1 : a * lv D Z τ = 1 := by
    have := e2 (lf D.lam)
    rw [show MvPolynomial.eval₂ c xr (lf D.lam) = 1 from Subtype.ext (funext fun τ => (e1 _ τ).trans ((eval2_linearForm_eq_sum _ _ _).trans (xi_l τ.2.1))),
      map_one, eval2_linearForm_eq_sum, e] at this
    rw [this, lv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have e3 : φ ∘ xr = xi D Z τ := e.trans (congrArg (· • nul (Z τ)) (eq_inv_of_mul_eq_one_left l1))
  have e4 : ((b : RegK (Phi D Z) K) ^ cc (Phi D Z) * D.y c xr D.d) * ⟨_, LevelRing.K.inv_mem_regularFunctions⟩ = 1 := Subtype.ext (funext fun z => by
    rw [← show _ = (1 : RegK (Phi D Z) K).1 z from mul_inv_cancel₀ (h.bn z)]
    exact congrArg (fun t => (b : ℂ) ^ cc (Phi D Z) * t * _) (DFunLike.congr_fun (D.hom_y c xr (ev z)) D.d))
  have e5 := congrArg φ e4
  rw [map_mul, map_mul, map_pow, map_natCast, map_one, show φ (D.y c xr D.d) = _ from DFunLike.congr_fun (D.hom_y c xr φ) D.d, e0, e3] at e5
  let τ' : (Phi D Z).T := ⟨τ, ⟨s, right_ne_zero_of_mul_eq_one l1⟩, right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one e5)⟩
  have e6 : ∀ f, (fun z : (Phi D Z).T => MvPolynomial.eval₂ (IntegersAwayFrom₂ K b).subtype (xi D Z z) f) ∈ (φ.eqLocus (ev τ')).map (RegK (Phi D Z) K).subtype :=
    fun f => ⟨_, (e3 ▸ e2 f).trans (e1 f τ').symm, funext (e1 f)⟩
  refine ⟨τ', fun f => ?_⟩
  obtain ⟨f', a, a'⟩ := LevelRing.K.regK_le (Φ := Phi D Z) h.b0 _ (fun c hc => by simpa using e6 (MvPolynomial.C ⟨c, hc⟩)) (fun i => e6 _) (e6 _)
    (fun _ => ⟨⟨_, LevelRing.K.inv_mem_regularFunctions⟩, eq_inv_of_mul_eq_one_right e5, rfl⟩) f.2
  obtain rfl : f' = f := Subtype.ext a'
  exact a

theorem std (hK : Stk) (hM : ModStmt) (fin : FiniteDimensional ℚ K) : Std (Phi D Z) Z 0 := by
  refine ⟨fin, rfl, ⟨h.rng.1, fun M => by simpa using h.rng.2 M⟩, fun τ t => ⟨t.1.1, (AH.frame_O₀ t.1.1).2⟩,
    ⟨Equiv.refl _, fun τ t => ⟨_, inv_ne_zero t.1.2, fun i x => ?_⟩⟩, h.full hM, fun τ t τ' a s e => ?_, fun f τ₀ => ?_⟩
  · rw [X0, ← AH.frameTranslate_holomorphicTheta_zero t.1.1]; exact mul_left_comm _ _ _
  · obtain ⟨o, ho⟩ := LevelRing.Z.exists_thetaNull_ne_zero hK s
    have a0 : a ≠ 0 := left_ne_zero_of_mul (congrFun e o ▸ ho : (a • nul (Z τ)) o ≠ 0)
    have l : lv D Z τ' = a * lv D Z τ := by
      rw [lv, e, lv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    have x : xi D Z τ' = xi D Z τ := by
      show (lv D Z τ')⁻¹ • _ = (lv D Z τ)⁻¹ • _
      rw [l, e, smul_smul, _root_.mul_inv_rev, inv_mul_cancel_right₀ a0]
    refine ⟨⟨s, l ▸ mul_ne_zero a0 t.1.2⟩, ?_⟩
    unfold yv
    rw [x]; exact t.2
  · have cs : ∀ c ∈ IntegersAwayFrom₂ K b, (fun _ => c) ∈ LevelRing.K.Quo K (fun τ : (Phi D Z).T => nul (Z τ)) τ₀ := fun c hc => by
      refine ⟨0, MvPolynomial.C ⟨c, LevelRing.K.localisedIntegers_le_toSubring hc⟩, 1, MvPolynomial.isHomogeneous_C _ _, MvPolynomial.isHomogeneous_one _ _, by simp, fun τ => ?_⟩
      rw [map_one, mul_one, MvPolynomial.aeval_C]; rfl
    have up : ∀ f, (fun z : (Phi D Z).T => MvPolynomial.eval₂ (IntegersAwayFrom₂ K b).subtype (xi D Z z) f) ∈ LevelRing.K.Quo K (fun τ : (Phi D Z).T => nul (Z τ)) τ₀ := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => simp only [MvPolynomial.eval₂_C]; exact cs _ c.2
      | add p q hp hq => simp only [MvPolynomial.eval₂_add]; exact add_mem hp hq
      | mul_X p i hp =>
        simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
        have q : ∀ τ, MvPolynomial.aeval (nul (Z τ)) (lf fun i => LevelRing.K.ringHomToField K b (D.lam i)) = lv D Z τ := fun τ => eval2_linearForm_eq_sum _ _ _
        exact mul_mem hp ⟨1, MvPolynomial.X i, _, MvPolynomial.isHomogeneous_X _ _, linearForm_isHomogeneous _, q _ ▸ τ₀.2.1.2, fun τ => by
          rw [q, MvPolynomial.aeval_X, mul_comm]; exact (thetaNull_eq_mul_normalised τ.2.1 i).symm⟩
    refine LevelRing.K.regK_le (Φ := Phi D Z) h.b0 _ cs (fun i => up _) (up _) ?_ f.2
    rintro ⟨k, F, H, a1, a2, a3, a4⟩
    exact ⟨k, H, F, a2, a1, a4 τ₀ ▸ mul_ne_zero (h.bn τ₀) a3, fun τ => by rw [← a4, Pi.inv_apply, inv_mul_cancel_left₀ (h.bn τ)]⟩

end MumfordTateTateForms.LG.LevelRing.I.Hy
