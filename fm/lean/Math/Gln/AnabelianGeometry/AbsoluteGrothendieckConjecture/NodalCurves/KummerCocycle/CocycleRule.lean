import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.Existence

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ℤ_[p]ˣ} {g : ℕ}

theorem continuousOn_of_toZModPow_locally_constant {X : Type} [TopologicalSpace X] (f : X → ℤ_[p]) (S : Set X)
    (hf : ∀ (m : ℕ), ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ x' ∈ U, x' ∈ S →
      PadicInt.toZModPow m (f x') = PadicInt.toZModPow m (f x)) : ContinuousOn f S := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hδ
  obtain ⟨U, hU, hxU, h1⟩ := hf m x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin] with x' h2 h3
  refine lt_of_le_of_lt ?_ hm
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    h1 x' h2 h3, sub_self]

variable {O : ValuationSubring (Fx C.π)} {r : ℕ → Fx C.π} {κ : E → ℤ_[p]}

theorem kummer_cocycle_toZModPow_eq_of_fixes_root (hk : ∀ c : Qb p, algebraMap (Qb p) (Fx C.π) c ∈ O) (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε)
    (hκ : ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ, congruentToConstant O (C.Φ e (r m) / r m) (ε m ^ (PadicInt.toZModPow m (κ e)).val))
    {e e' : E} (he : C.KeepsValuationSubring O e) (he' : C.KeepsValuationSubring O e') {m : ℕ} (h1 : C.Φ (e⁻¹ * e') (r m) = r m) :
    PadicInt.toZModPow m (κ e') = PadicInt.toZModPow m (κ e) := by
  have h2 : C.Φ e' (r m) = C.Φ e (r m) := by
    conv_rhs => rw [← h1]
    rw [show C.Φ e' = C.Φ e * C.Φ (e⁻¹ * e') by rw [← map_mul, mul_inv_cancel_left]]
    rfl
  exact congruentToConstant_exponent_unique hk hε (hκ e' he' m) (h2 ▸ hκ e he m)

theorem continuousOn_kummer_cocycle [IsTopologicalGroup E] (hI : C.IsCurveGaloisGroup ε ι pr y h g)
    (hk : ∀ c : Qb p, algebraMap (Qb p) (Fx C.π) c ∈ O) (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε)
    (hκ : ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ, congruentToConstant O (C.Φ e (r m) / r m) (ε m ^ (PadicInt.toZModPow m (κ e)).val)) :
    ContinuousOn κ {e : E | C.KeepsValuationSubring O e} :=
  continuousOn_of_toZModPow_locally_constant κ _ fun m e he => ⟨(fun e' => e⁻¹ * e') ⁻¹' {a : E | C.Φ a (r m) = r m},
    (hI.2.2.2.2.2.2.1 (r m)).preimage (continuous_const.mul continuous_id), by simp,
    fun _ h1 he' => kummer_cocycle_toZModPow_eq_of_fixes_root hk hε hκ he he' h1⟩

theorem kummer_cocycle_mul₂ (hI : C.IsCurveGaloisGroup ε ι pr y h g) (hk : ∀ c : Qb p, algebraMap (Qb p) (Fx C.π) c ∈ O)
    (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) (hr : ∀ m : ℕ, r m ≠ 0)
    (hκ : ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ, congruentToConstant O (C.Φ e (r m) / r m) (ε m ^ (PadicInt.toZModPow m (κ e)).val))
    (e e' : E) (he : C.KeepsValuationSubring O e) (he' : C.KeepsValuationSubring O e') : κ (e * e') = κ e + chG p (pr e) * κ e' := by
  have hm : ∀ z : Fx C.π, C.Φ (e * e') z = C.Φ e (C.Φ e' z) := fun z => by rw [map_mul]; rfl
  have h1 : C.KeepsValuationSubring O (e * e') := fun z => by rw [hm, ← he, ← he']
  refine congruentToConstant_padic_exponent_unique hk hε (hκ _ h1) fun m => ?_
  rw [hm]
  exact ratio_exponent_cocycle (T1 := C.Φ e) (T2 := C.Φ e') hk ⟨he, curveTower_action_constant hI e⟩ hε (hr m) (hκ e he m) (hκ e' he' m)

theorem kummer_cocycle_padicPower (hI : C.IsCurveGaloisGroup ε ι pr y h g) (hι : ι.range = pr.ker) {c : J} (hO : C.IsPlaceWithCyclicStabiliser ι c (y c) O)
    (hk : ∀ c : Qb p, algebraMap (Qb p) (Fx C.π) c ∈ O) (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) (hr : ∀ m : ℕ, r m ≠ 0)
    (hκ : ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ, congruentToConstant O (C.Φ e (r m) / r m) (ε m ^ (PadicInt.toZModPow m (κ e)).val))
    {w0 : F} (h0 : IsPadicPower₄ p (y c) h w0) (h1 : κ (ι w0) = 1) (a : ℤ_[p]) (w : F) (hw : IsPadicPower₄ p (y c) a w) :
    h * κ (ι w) = a := by
  have := charZero_curve_functionField (C := C)
  obtain ⟨hc, hs, -⟩ := group_property_aux hI
  obtain ⟨e, he, he1, rfl⟩ := hw
  obtain rfl := padicPower_unique ⟨e, he, he1, rfl⟩ h0
  have hK : ∀ u : ℤ_[p], C.KeepsValuationSubring O (ι (e (Multiplicative.ofAdd u))) := fun u =>
    (hO.2 _).2 (power_mem_aux ⟨e, he, he1, rfl⟩)
  have he' : Continuous fun u : ℤ_[p] => e (Multiplicative.ofAdd u) := he.comp continuous_ofAdd
  have h2 := padicInt_additive_eq_mul_apply_one₂ (fun u : ℤ_[p] => κ (ι (e (Multiplicative.ofAdd u)))) (continuousOn_univ.1
    (continuousOn_of_toZModPow_locally_constant _ _ fun m u _ => by
      obtain ⟨N, hN, -, h3⟩ := exists_open_normal_fixing_kernelField hc hs (curveTower_acts hI) (r m)
      refine ⟨(fun u' => (e (Multiplicative.ofAdd u))⁻¹ * e (Multiplicative.ofAdd u')) ⁻¹' N,
        hN.preimage (continuous_const.mul he'), by simp, fun u' h4 _ => kummer_cocycle_toZModPow_eq_of_fixes_root hk hε hκ (hK u) (hK u') ?_⟩
      rw [← map_inv, ← map_mul]
      exact h3 _ h4)) fun u v => by
      have h5 : pr (ι (e (Multiplicative.ofAdd u))) = 1 := MonoidHom.mem_ker.1 (hι ▸ ⟨_, rfl⟩)
      rw [ofAdd_add, map_mul, map_mul, kummer_cocycle_mul₂ hI hk hε hr hκ _ _ (hK u) (hK v), h5]
      simp [chG]
  have h6 := h2 h
  rw [h2 a]
  rw [h1] at h6
  linear_combination -a * h6

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
