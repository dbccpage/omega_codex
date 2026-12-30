import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.NormalisedAutomorphisms.CentreAndDualBasis

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
open Topology
noncomputable section
variable {l : ℕ} [Fact l.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {lam : F → ℤ_[l]}

theorem isHom_top_map_mul (hl : IsHom l ⊤ lam) (x y : F) : lam (x * y) = lam x + lam y :=
  hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)

theorem isHom_map_one (hl : IsHom l ⊤ lam) : lam 1 = 0 := by
  have h := isHom_top_map_mul hl 1 1
  rw [one_mul] at h
  simpa using h

theorem isHom_map_inv₂ (hl : IsHom l ⊤ lam) (x : F) : lam x⁻¹ = - lam x := by
  have h := isHom_top_map_mul hl x⁻¹ x
  rw [inv_mul_cancel, isHom_map_one hl] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem isHom_top_map_conj (hl : IsHom l ⊤ lam) (g x : F) : lam (g * x * g⁻¹) = lam x := by
  rw [isHom_top_map_mul hl, isHom_top_map_mul hl, isHom_map_inv₂ hl]; ring

theorem isHom_top_map_inv_conj (hl : IsHom l ⊤ lam) (g x : F) : lam (g⁻¹ * x * g) = lam x := by
  rw [isHom_top_map_mul hl, isHom_top_map_mul hl, isHom_map_inv₂ hl]; ring

theorem isHom_top_continuous (hl : IsHom l ⊤ lam) : Continuous lam := by
  have := hl.1
  rw [Subgroup.coe_top] at this
  exact continuousOn_univ.mp this

theorem exists_hom_reduction_zmod_pow (hl : IsHom l ⊤ lam) (k : ℕ) : ∃ t : F →* Multiplicative (ZMod (l ^ k)),
    IsLocallyConstant t ∧ ∀ y, t y = Multiplicative.ofAdd (PadicInt.toZModPow k (lam y)) := by
  refine ⟨{ toFun := fun y => Multiplicative.ofAdd (PadicInt.toZModPow k (lam y)),
            map_one' := by simp [isHom_map_one hl],
            map_mul' := fun x y => by simp [isHom_top_map_mul hl, ofAdd_add] }, ?_, fun y => rfl⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y₀
  have hpos : (0 : ℝ) < (l : ℝ) ^ (-(k : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
  filter_upwards [(isHom_top_continuous hl).continuousAt.eventually (Metric.ball_mem_nhds (lam y₀) hpos)] with y hy
  have h1 : ‖lam y - lam y₀‖ ≤ (l : ℝ) ^ (-(k : ℤ)) := le_of_lt (by rw [← dist_eq_norm]; exact hy)
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    sub_eq_zero] at h1
  show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
  rw [h1]

theorem isHom_ext_basis {r : ℕ} {b : Fin r → F} (hF : Fre l b) {lam' : F → ℤ_[l]} (hl : IsHom l ⊤ lam)
    (hl' : IsHom l ⊤ lam') (h : ∀ i, lam (b i) = lam' (b i)) : lam = lam' := by
  funext y
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨t, ht, hty⟩ := exists_hom_reduction_zmod_pow hl k
  obtain ⟨t', ht', hty'⟩ := exists_hom_reduction_zmod_pow hl' k
  have hp : IsPGroup l (Multiplicative (ZMod (l ^ k))) := IsPGroup.of_card (n := k) (by
      rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod (l ^ k)) ≃ ZMod (l ^ k)), Nat.card_zmod])
  obtain ⟨t0, -, hu⟩ := hF.2 _ hp (fun i => t' (b i))
  have e1 := hu t ⟨ht, fun i => by rw [hty, hty', h]⟩
  have e2 := hu t' ⟨ht', fun i => rfl⟩
  have := congrArg (fun φ : F →* Multiplicative (ZMod (l ^ k)) => Multiplicative.toAdd (φ y)) (e1.trans e2.symm)
  simpa [hty, hty'] using this
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]

theorem padicInt_continuous_hom_ext₂ (f₁ f₂ : Multiplicative ℤ_[l] →* F) (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h : f₁ (Multiplicative.ofAdd 1) = f₂ (Multiplicative.ofAdd 1)) : f₁ = f₂ := by
  have H := (PadicInt.denseRange_intCast (p := l)).equalizer (g := fun a => f₁ (Multiplicative.ofAdd a))
    (h := fun a => f₂ (Multiplicative.ofAdd a)) (h₁.comp continuous_ofAdd) (h₂.comp continuous_ofAdd)
    (funext fun n => by
      simp only [Function.comp_apply]
      rw [← zsmul_one, ofAdd_zsmul, map_zpow, map_zpow, h])
  ext a
  exact congrFun H (Multiplicative.toAdd a)

theorem eq_one_parameter_of_pw {x y : F} {u : ℤ_[l]} (hy : IsPadicPower₂ l x u y) (e : Multiplicative ℤ_[l] →* F) (he : Continuous e)
    (he1 : e (Multiplicative.ofAdd 1) = x) : y = e (Multiplicative.ofAdd u) := by
  obtain ⟨e', he', he'1, hy'⟩ := hy
  rw [hy', padicInt_continuous_hom_ext₂ e' e he' he (he'1.trans he1.symm)]

theorem aut_padic_power_eq_conj (β : MulAut F) (hβ : Continuous β) (e e' : Multiplicative ℤ_[l] →* F) (he : Continuous e)
    (he' : Continuous e') (g : F) (u : ℤ_[l])
    (hx : β (e (Multiplicative.ofAdd 1)) = g * e' (Multiplicative.ofAdd u) * g⁻¹) (v : ℤ_[l]) :
    β (e (Multiplicative.ofAdd v)) = g * e' (Multiplicative.ofAdd (u * v)) * g⁻¹ := by
  have H := padicInt_continuous_hom_ext₂ (β.toMonoidHom.comp e)
    ((MulAut.conj g).toMonoidHom.comp (e'.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft u))))
    (hβ.comp he) (by
      show Continuous (fun a : Multiplicative ℤ_[l] =>
        g * e' (Multiplicative.ofAdd (u * Multiplicative.toAdd a)) * g⁻¹)
      exact (continuous_const.mul (he'.comp (continuous_ofAdd.comp
        (continuous_const.mul continuous_toAdd)))).mul continuous_const)
    (by
      show β (e _) = g * e' (Multiplicative.ofAdd (u * 1)) * g⁻¹
      rw [mul_one, hx])
  exact DFunLike.congr_fun H (Multiplicative.ofAdd v)

theorem actsByScalarOnHoms_of_basis {r : ℕ} {b : Fin r → F} (hF : Fre l b) (β : MulAut F) (hβ : Continuous β) (u : ℤ_[l])
    (hb : ∀ c, ∃ g : F, IsPadicPower₂ l (b c) u (g * β (b c) * g⁻¹)) : ActsByScalarOnHoms l β u := by
  intro lam hl
  have hc := isHom_top_continuous hl
  have h1 : IsHom l ⊤ (fun y => lam (β y)) :=
    ⟨(hc.comp hβ).continuousOn, fun x _ y _ => by simp only [map_mul]; exact isHom_top_map_mul hl _ _⟩
  have h2 : IsHom l ⊤ (fun y => u * lam y) :=
    ⟨(continuous_const.mul hc).continuousOn, fun x _ y _ => by simp only [isHom_top_map_mul hl]; ring⟩
  have H := isHom_ext_basis hF h1 h2 (fun c => by
    obtain ⟨g, e, he, he1, hy⟩ := hb c
    have hβc : β (b c) = g⁻¹ * e (Multiplicative.ofAdd u) * g := by rw [← hy]; group
    show lam (β (b c)) = u * lam (b c)
    rw [hβc, isHom_top_map_inv_conj hl, isHom_one_parameter_linear lam hl e he, he1])
  exact fun y => congrFun H y
end

end
end AbsoluteGrothendieck.GenusZeroProLGluing
