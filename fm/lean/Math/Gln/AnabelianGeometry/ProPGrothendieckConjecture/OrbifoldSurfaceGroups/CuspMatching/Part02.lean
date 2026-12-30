import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.RescaledMark

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf map_apply_ofAdd_eq_conj_of_one)

theorem surfaceZariskiDensity_of_orbifoldQuotientLemma2 (hT : OrbifoldQuotientLemma2) : CuspMatchingConclusion := by
  intro p _ n B D E W _ _ _ _ _ _ _ _ _ _ χ j π m a L f i E₁ _ _ _ γ f₁ C z hp ⟨⟨o1, o2, o3, o4⟩, nv, od, ol, ar⟩ mi hγ hf hC st z1 z2 z3 hz
  obtain ⟨D₁, _, _, _, j₁, i1, i2⟩ : ∃ (D₁ : Type) (_ : Group D₁) (_ : TopologicalSpace D₁) (_ : Pf D₁) (j₁ : D₁ →ₜ* E₁), Function.Injective j₁ ∧
      ∀ e, π (γ e) = 1 ↔ ∃ q, j₁ q = e := by
    let K := (π.comp γ).toMonoidHom.ker
    have : CompactSpace K := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage (π.comp γ).continuous_toFun).isCompact
    exact ⟨K, _, _, {}, ⟨K.subtype, continuous_subtype_val⟩, Subtype.val_injective, fun e => ⟨fun h => ⟨⟨e, h⟩, rfl⟩, fun ⟨q, h⟩ => h ▸ q.2⟩⟩
  set a' := Function.update a i 0 with ha'
  have ai : a' i = 0 := by simp [ha']
  have ac : ∀ c, c ≠ i → a' c = a c := fun c h => by simp [ha', h]
  have nu : ¬ IsUnit (a i) := fun h => mi ((od i 1).2 h.dvd)
  have au : ∀ c, IsUnit (a c) → a' c = a c := fun c h => ac c fun e => nu (e ▸ h)
  have pa : (p : ℤ_[p]) ∣ a i := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 nu)
  obtain ⟨δ, hδ⟩ := exists_continuousHom_factor_of_injective j o1 (γ.comp j₁) fun x => (o3 _).1 ((i2 _).2 ⟨x, rfl⟩)
  replace hδ : ∀ x, j (δ x) = γ (j₁ x) := hδ
  choose φ p1 p2 p3 p4 p5 using ol
  have := fun w => exists_continuousHom_factor_of_injective j₁ i1 ((f₁ w).comp (L w).N.j) fun x => (i2 _).1 (by
    change π (γ (f₁ w ((L w).N.j x))) = 1
    rw [hf, p2]; exact (o3 _).2 ⟨_, rfl⟩)
  choose ψ hψ using this
  replace hψ : ∀ w x, j₁ (ψ w x) = f₁ w ((L w).N.j x) := hψ
  have dψ : ∀ w x, δ (ψ w x) = φ w x := fun w x => o1 (by rw [hδ, hψ, hf, p2])
  have pr : ∀ w, IsCuspPowerQuotient (L w).N.S (ψ w) a' := fun w => by
    refine ⟨fun x => ?_, Set.ext fun q => ?_⟩
    · obtain ⟨q, hq⟩ := (p1 w).1 (δ x)
      have g1 : γ (j₁ (x * (ψ w q)⁻¹)) = 1 := by rw [← hδ, map_mul, map_inv, dψ, hq, mul_inv_cancel, map_one]
      obtain ⟨e, he⟩ := (hC w).2 _ g1
      obtain ⟨r, rfl⟩ := ((L w).N.ex e).1 (p3 w e (by rw [← hf, he, g1, map_one]))
      exact ⟨r * q, by rw [map_mul, i1 ((hψ w r).trans he), inv_mul_cancel_right]⟩
    · change ψ w q = 1 ↔ _
      rw [← map_eq_one_iff j₁ i1, hψ, (hC w).1.1]
      exact ⟨fun ⟨r, h, e⟩ => (L w).N.inj e ▸ h, fun h => ⟨q, h, rfl⟩⟩
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have nv₁ : NotVirtuallyCommutative D₁ := Nv_of_surjective δ (fun x => let ⟨q, hq⟩ := (p1 w₀).1 x; ⟨ψ w₀ q, (dψ _ _).trans hq⟩) nv
  have S := rescaledMark_of_isConj (rescaledMark_to hT _ _ _ (p1 w₀) nv i.pos) (p5 w₀)
  have T := fun w => rescaledMark_to hT _ _ _ (pr w) nv₁ i.pos
  choose u hu using p5 w₀
  choose r hr using fun c => isConj_iff.1 (hu c)
  choose r' hr' using fun c => (p1 w₀).1 (r c)
  obtain ⟨m₁, e1⟩ : ∃ m₁ : Fin n → Multiplicative ℤ_[p] →ₜ* D₁, ∀ c t, ψ w₀ ((L w₀).N.S.c c (ofAdd t)) = ψ w₀ (r' c) * m₁ c (ofAdd (u c * t)) * (ψ w₀ (r' c))⁻¹ :=
    ⟨fun c => conjRescaledMark ((ψ w₀).comp ((L w₀).N.S.c c)) (ψ w₀ (r' c))⁻¹ ↑(u c)⁻¹, fun c t => by simp [conjRescaledMark_apply, mul_assoc]⟩
  have dm : ∀ c t, δ (m₁ c t) = m c t := fun c t => by
    have k1 := congrArg δ (e1 c (↑(u c)⁻¹ * t.toAdd))
    have k2 := map_apply_ofAdd_eq_conj_of_one _ _ (φ w₀).toMonoidHom (φ w₀).continuous_toFun _ _ (hr c).symm (↑(u c)⁻¹ * t.toAdd)
    rw [dψ, map_mul δ, map_mul δ, map_inv δ, dψ, hr', show φ w₀ _ = _ from k2] at k1
    simpa using k1.symm
  have S₁ : XdS m₁ a' := rescaledMark_of_isConj (T w₀) fun c => ⟨u c, isConj_iff.2 ⟨_, by simpa using (e1 c 1).symm⟩⟩
  have cC : ∀ x, j₁ x ∈ C → ∃ b q t, a' b = 0 ∧ x = q * m₁ b (ofAdd t) * q⁻¹ := fun x hx => by
    obtain ⟨b, q, t, b0, e⟩ := (hC w₀).1.2.1 _ hx
    refine ⟨b, ψ w₀ q * ψ w₀ (r' b), u b * t.toAdd, b0, ?_⟩
    rw [i1 (e.trans (hψ _ _).symm), map_mul, map_mul, map_inv, show ψ w₀ ((L w₀).N.S.c b t) = _ from e1 b t.toAdd]; group
  have key : ∀ c (ν : Multiplicative ℤ_[p] →ₜ* D₁) (v : ℤ_[p]ˣ) (s : D), δ (ν (ofAdd 1)) = s * m c (ofAdd (v : ℤ_[p])) * s⁻¹ → ν (ofAdd (a' c)) = 1 →
      (a' c = 0 → ∃ t, ν t ≠ 1 ∧ j₁ (ν t) ∈ C) → ∃ q t, ν (ofAdd 1) = q * m₁ c (ofAdd t) * q⁻¹ ∧ a c ∣ t - v ∧ (c ≠ i → t = v) := by
    intro c ν v s k1 k2 k3
    obtain ⟨q, t, k4, k5⟩ := rescaledMark_key S S₁ (fun c t => (od c t).1) δ dm c (au c) ν v s k1 k2 fun h => by
      obtain ⟨t, t1, t2⟩ := k3 h
      obtain ⟨b, q, s, -, e⟩ := cC _ t2
      exact ⟨t, b, q, s, t1, e⟩
    by_cases h : c = i
    · exact ⟨q, t, k4, k5, fun h' => (h' h).elim⟩
    · exact ⟨q, v, by rw [k4, (padicHom_sub_eq_one_iff _ _ _).1 (padicHom_eq_one_of_dvd _ (S₁.2.2.1 c) (ac c h ▸ k5))], by simp, fun _ => rfl⟩
  refine ⟨D₁, E₁, _, _, ‹_›, _, _, ‹_›, j₁, γ, m₁, f₁, ⟨⟨i1, o2.comp hγ, i2, fun e c => ?_⟩, nv₁, fun c t => ⟨fun h => ?_, padicHom_eq_one_of_dvd _ (S₁.2.2.1 c)⟩,
    fun w => ⟨ψ w, pr w, fun q => (hψ w q).symm, fun e h => p3 w e (hf w e ▸ h), fun e => (congrArg (fun x => χ (π x)) (hf w e)).trans (p4 w e), fun c => ?_⟩, ?_⟩,
    hf, fun c t => by rw [← hδ, dm]⟩
  · obtain ⟨σ, hσ⟩ := exists_continuousHom_factor_of_injective j₁ i1 ((⟨(MulAut.conj e).toMonoidHom, by change Continuous fun x => e * x * e⁻¹; fun_prop⟩ : E₁ →ₜ* E₁).comp j₁) fun x => (i2 _).1 (by
      change π (γ (e * j₁ x * e⁻¹)) = 1
      simp [(i2 _).2 ⟨x, rfl⟩])
    replace hσ : ∀ x, j₁ (σ x) = e * j₁ x * e⁻¹ := hσ
    obtain ⟨s, hs⟩ := o4 (γ e) c
    obtain ⟨q, t, k1, k2, k3⟩ := key c (σ.comp (m₁ c)) (χ (π (γ e))) s (o1 (by
        change j (δ (σ (m₁ c _))) = _
        rw [hδ, hσ, map_mul, map_mul, map_inv, ← hδ, dm, hs])) (by change σ (m₁ c _) = 1; rw [S₁.2.2.1, map_one]) fun h => by
      obtain ⟨t, t1, t2⟩ := (hC w₀).1.2.2 c h
      refine ⟨ofAdd (u c * t.toAdd), fun k => t1 ?_, ?_⟩
      · have k' := congrArg j₁ k
        change j₁ (σ (m₁ c _)) = _ at k'
        rw [hσ, map_one, conj_eq_one_iff, map_eq_one_iff j₁ i1] at k'
        simpa using S₁.2.1 c _ h k'
      · change j₁ (σ (m₁ c _)) ∈ C
        have := st (j₁ (ψ w₀ (r' c)))⁻¹ _ t2
        rw [← hψ w₀ ((L w₀).N.S.c c t), show ψ w₀ ((L w₀).N.S.c c t) = _ from e1 c t.toAdd] at this
        rw [hσ]
        exact st _ _ (by simpa [mul_assoc] using this)
    change σ (m₁ c _) = _ at k1
    suffices t = χ (π (γ e)) from ⟨q, by rw [← hσ, k1, this]; rfl⟩
    by_cases h : c = i
    swap
    · exact k3 h
    subst h
    obtain ⟨y, v, y1, y2, y3⟩ := hz e
    obtain ⟨y, rfl⟩ := (i2 y).1 y1
    obtain ⟨x, hx⟩ := (i2 (z (ofAdd 1))).1 (by rw [z3, map_one])
    obtain ⟨b, g, l, b0, hb⟩ := cC x (hx ▸ z1)
    have l0 : l ≠ 0 := fun k => z2 (by rw [← hx, hb, k]; simp)
    obtain rfl : b = c := by
      by_contra k
      have : j (δ x) = 1 := by rw [hδ, hx, z3]
      rw [map_eq_one_iff j o1, hb, map_mul, map_mul, map_inv, conj_eq_one_iff, dm, od, ← ac b k, b0, zero_dvd_iff] at this
      exact l0 this
    have z4 := padicHom_mul_eq_conj_of_eq_conj z (j₁.comp (m₁ b)) (q := j₁ g) (u := l) (by rw [← hx, hb]; simp) v
    have z5 : σ (m₁ b _) = _ := padicHom_mul_eq_conj_of_eq_conj (σ.comp (m₁ b)) (m₁ b) k1 l
    rw [one_mul] at z4 z5
    have z6 : σ x = y * g * m₁ b (ofAdd (l * v)) * (y * g)⁻¹ := i1 (by rw [hσ, hx, y3, z4]; simp [mul_assoc])
    have z7 : (y * g)⁻¹ * σ g * q * m₁ b (ofAdd (t * l)) * ((y * g)⁻¹ * σ g * q)⁻¹ = m₁ b (ofAdd (l * v)) := by
      rw [hb, map_mul σ, map_mul σ, map_inv σ, z5] at z6
      rw [show m₁ b (ofAdd (l * v)) = (y * g)⁻¹ * (y * g * m₁ b (ofAdd (l * v)) * (y * g)⁻¹) * (y * g) by group, ← z6]; group
    obtain ⟨-, s, hs⟩ := S₁.2.2.2 b b _ _ _ z7 fun k => l0 (by simpa using S₁.2.1 b _ b0 k)
    rw [hs, padicHom_conj_self, ← padicHom_sub_eq_one_iff] at z7
    have z8 := S₁.2.1 b _ b0 z7
    obtain rfl : t = v := mul_left_cancel₀ l0 (by linear_combination z8)
    have := padicUnit_eq_one_of_isOfFinOrder hp _ y2 (by
      have := (pa.trans k2).mul_right ↑(χ (π (γ e)))⁻¹
      rwa [sub_mul, Units.mul_inv, ← Units.val_mul, ← div_eq_mul_inv] at this)
    rw [div_eq_one.1 this]
  · by_cases k : c = i
    · rw [S₁.2.1 c t (k ▸ ai) h]; exact dvd_zero _
    · rw [ac c k, ← od, ← dm, h, map_one]
  · obtain ⟨v, hv⟩ := p5 w c
    obtain ⟨s, hs⟩ := isConj_iff.1 hv
    obtain ⟨q, t, k1, k2, k3⟩ := key c ((ψ w).comp ((L w).N.S.c c)) v s ((dψ _ _).trans hs.symm) ((T w).2.2.1 c) fun h => by
      obtain ⟨t, t1, t2⟩ := (hC w).1.2.2 c h
      exact ⟨t, fun k => t1 ((T w).2.1 c t.toAdd h k), (hψ _ _).symm ▸ t2⟩
    have : IsUnit t := by
      by_cases h : c = i
      · by_contra k
        have k4 := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 k)
        have := dvd_sub k4 (pa.trans (h ▸ k2))
        rw [sub_sub_cancel] at this
        exact PadicInt.prime_p.not_unit (isUnit_of_dvd_unit this v.isUnit)
      · exact k3 h ▸ v.isUnit
    obtain ⟨t, rfl⟩ := this
    exact ⟨t, isConj_iff.2 ⟨q, k1.symm⟩⟩
  · have : ∀ w, (π.comp γ).comp (f₁ w) = π.comp (f w) := fun w => ContinuousMonoidHom.ext fun e => congrArg π (hf w e)
    simpa only [this] using ar
end ProPGrothendieck.OrbifoldSurfaceGroup
