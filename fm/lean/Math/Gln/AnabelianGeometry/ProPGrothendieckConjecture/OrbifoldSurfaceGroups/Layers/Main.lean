import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Layers.FiniteOrderCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Layers.LocalCurve

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition map_apply_ofAdd_eq_conj_of_one)
theorem orbifoldLayerLemma_of : ProPSurfaceSubgroupLemma → OrbifoldQuotientLemma1 → OrbifoldQuotientLemma2 → LocalCurveCoverLemma → LocalCurveExtensionLemma → SurfaceMarkingGenusComparison → OrbifoldLayerLemma := by
  intro hS hF hT hL hM hE p _ n B D E W _ _ _ _ _ _ _ _ _ _ χ j π m a L f O ⟨⟨ji, πs, ex, ob⟩, hN, ha, hO, hA⟩ hn oo tf no
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen oo).isCompact
  have : Pf O := {}
  have nv := Nv_of_isOpen_subgroup₂ hN oo
  have loc := fun w => layer_loc hS hF hT hL hM ji hN ha (hO w) hn oo tf no
  let w₀ := Classical.arbitrary W
  obtain ⟨g, k, T, t1, t2, t3, -⟩ := loc w₀
  have hy := two_lt_two_mul_genus_add_of_Nv hT nv T
  let oj : O →ₜ* E := j.comp ⟨O.subtype, continuous_subtype_val⟩
  have oi : Function.Injective oj := ji.comp Subtype.val_injective
  choose σ hσ using fun e : E => exists_continuousHom_lift_of_injective oj oi ⟨(MulAut.conj e).toMonoidHom.comp oj.toMonoidHom, by
    change Continuous fun q => e * oj q * e⁻¹; fun_prop⟩ fun q => by
      obtain ⟨y, hy, h⟩ := no.conj_mem _ ⟨q, q.2, rfl⟩ e
      exact ⟨⟨y, hy⟩, h⟩
  replace hσ (e q) : oj (σ e q) = e * oj q * e⁻¹ := hσ e q
  have σ1 (q) : σ 1 q = q := oi (by simp [hσ])
  have σ2 (e e' q) : σ (e * e') q = σ e (σ e' q) := oi (by simp only [hσ]; group)
  have pj (d) : π (j d) = 1 := (ex _).2 ⟨d, rfl⟩
  have rj (w d) : ∃ e, f w e = j d := by
    obtain ⟨φ, hφ, fj, -⟩ := hO w
    obtain ⟨x, rfl⟩ := hφ.1 d
    exact ⟨_, fj x⟩
  have rg (w e e') (h : π (f w e') = π e) : ∃ x, f w x = e := by
    obtain ⟨d, hd⟩ := (ex (e * (f w e')⁻¹)).1 (by simp [h])
    obtain ⟨x, hx⟩ := rj w d
    exact ⟨x * e', by simp [hx, hd]⟩
  have ab {g k g' k'} {T : ProPGrothendieck.CuspidalExtension.ProPSurfaceGroup p g k O} {T' : ProPGrothendieck.CuspidalExtension.ProPSurfaceGroup p g' k' O} (h1 : ∀ b, ∃ i q t, a i = 0 ∧ (T.c b (ofAdd 1) : D) = q * m i t * q⁻¹)
      (h2 : ∀ i q t, a i = 0 → q * m i t * q⁻¹ ∈ O → ∃ (b : Fin k') (v : O) (r : Multiplicative ℤ_[p]), q * m i t * q⁻¹ = (v * T'.c b r * v⁻¹ : O)) (b) :
      ∃ b' r, IsConj (T'.c b' (ofAdd r)) (T.c b (ofAdd 1)) := by
    obtain ⟨i, q, t, h0, h⟩ := h1 b
    obtain ⟨b', v, r, h'⟩ := h2 i q t h0 (h ▸ Subtype.prop _)
    exact ⟨b', toAdd r, isConj_iff.2 ⟨v, Subtype.ext (h'.symm.trans h.symm)⟩⟩
  have χc : Continuous (χ.comp π.toMonoidHom) := hA.1.comp π.continuous
  obtain ⟨u, uc, u1, u2⟩ : ∃ u : E →* ℤ_[p]ˣ, Continuous u ∧ (∀ e, T.HasCuspExponent (σ e) (u e)) ∧ ∀ w e, u (f w e) = χ (π (f w e)) := by
    rcases k with _ | k
    · obtain ⟨u, uc, u1, u2⟩ := exists_continuous_exponent_character T (by omega) σ σ1 σ2 fun q => (oj.continuous.isClosedEmbedding oi).isInducing.continuous_iff.2
        ((by fun_prop : Continuous fun e => e * oj q * e⁻¹).congr fun e => (hσ e q).symm)
      refine ⟨u, uc, u1, fun w e => ?_⟩
      obtain ⟨g', k', T', s1, s2, s3, -⟩ := loc w
      obtain ⟨rfl, τ, -⟩ := genus_eq_and_exists_cusp_equiv hT hF hE nv T T' (ab t1 s2) (ab s1 t2)
      obtain rfl := Fin.equiv_iff_eq.1 ⟨τ⟩
      exact u2 _ T' _ (s3 e _ (hσ _))
    refine ⟨_, χc, fun e => cuspExponent_of_bijective_of_isConj hT nv T k.succ_pos _ (Function.bijective_iff_has_inverse.2 ⟨σ e⁻¹, fun q => by rw [← σ2, inv_mul_cancel, σ1],
      fun q => by rw [← σ2, mul_inv_cancel, σ1]⟩) _ fun b => ?_, fun _ _ => rfl⟩
    obtain ⟨i, d, t, -, h⟩ := t1 b
    obtain ⟨q, hq⟩ := ob e i
    obtain ⟨d', hd⟩ := (ex (e * j d * e⁻¹)).1 (by simp [pj])
    obtain ⟨x, hx⟩ := rj w₀ (d' * q * d⁻¹)
    obtain ⟨b', hb⟩ := (t3 x _ (hσ _)).1 b
    rw [hx, pj, map_one χ] at hb
    refine ⟨b', ?_⟩
    have h1 := isConj_ofAdd_mul_map_of_isConj _ _ _ _ hb (χ (π e))
    rw [Units.val_one, one_mul] at h1
    have h2 : oj _ = _ := congrArg j (map_apply_ofAdd_eq_conj_of_one (T.c b) (m i) O.subtype continuous_subtype_val (toAdd t) d h (χ (π e)))
    have h3 : e * j (m i t) * e⁻¹ = j q * j (m i (ofAdd (χ (π e) * toAdd t))) * (j q)⁻¹ := map_apply_ofAdd_eq_conj_of_one (m i) (j.comp (m i)) ((MulAut.conj e).toMonoidHom.comp j.toMonoidHom) (by
      change Continuous fun q => e * j q * e⁻¹; fun_prop) (χ (π e)) (j q) (hq.trans (by simp)) (toAdd t)
    have h4 : oj _ = _ := congrArg j h
    refine h1.trans (Eq.subst (oi ?_) (IsConj.refl _))
    rw [hσ, hσ, h2, h4, mul_comm (toAdd t)]
    simp only [map_mul, map_inv, hd]
    rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at h3
    rw [h3]; group
  have hE' := filtration_AL_holds p B E W χ π _ πs hA
  obtain ⟨B₁, _, _, _, ρ, ρs, ρk⟩ := exists_profinite_quotient_ker_eq _ no ((O.isClosed_of_isOpen oo).isCompact.image j.continuous).isClosed
  have hk : ρ.toMonoidHom.ker ≤ u.ker := by
    rw [ρk]
    rintro _ ⟨d, -, rfl⟩
    obtain ⟨x, hx⟩ := rj w₀ d
    have := u2 w₀ x
    rwa [hx, pj, map_one χ] at this
  let u₁ := ρ.toMonoidHom.liftOfSurjective ρs ⟨u, hk⟩
  have e1 (e) : u₁ (ρ e) = u e := ρ.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ e
  let M : ProPGrothendieck.CuspidalExtension.Mx u₁ g k O E := ⟨T, oj, ρ, oi, ρs, fun e => (SetLike.ext_iff.1 ρk e).trans ⟨fun ⟨d, hd, h⟩ => ⟨⟨d, hd⟩, h⟩, fun ⟨d, h⟩ => ⟨d, d.2, h⟩⟩, fun e s hs => by
    rw [e1, show s = σ e from funext fun q => oi ((hs q).trans (hσ e q).symm)]; exact u1 e⟩
  have e2 (w e) : u₁ (M.π (f w e)) = χ (π (f w e)) := (e1 _).trans (u2 w e)
  refine ⟨B₁, _, _, ‹_›, u₁, g, k, M, hy, fun _ => rfl, ⟨?_, fun w => ?_, fun U ψ hψ h => ?_⟩, fun w => ?_, e2, fun e => ?_, t1, t2⟩
  · exact (ρ.continuous.isClosedMap.isQuotientMap ρ.continuous ρs).continuous_iff.2 (uc.congr fun e => (e1 e).symm)
  · obtain ⟨_, ⟨e, rfl⟩, h⟩ := hA.2.1 w
    exact ⟨_, ⟨e, rfl⟩, fun c => h (e2 w e ▸ c)⟩
  · have := hE'.2.2 (U.comap ρ.toMonoidHom ρ.continuous) (ψ.comp (ρ.toMonoidHom.subgroupComap U.toSubgroup))
      (hψ.comp ((ρ.continuous.comp continuous_subtype_val).subtype_mk _)) fun w x ⟨e, he⟩ => by
        obtain ⟨y, hy⟩ := rg w _ e he
        exact h w _ ⟨y, congrArg ρ hy⟩
    ext ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := ρs x
    exact congrArg _ (DFunLike.congr_fun this ⟨x, hx⟩)
  · obtain ⟨g', k', T', s1, s2, -, s4⟩ := loc w
    obtain ⟨hg, τ, v, h⟩ := genus_eq_and_exists_cusp_equiv hT hF hE nv T T' (ab t1 s2) (ab s1 t2)
    exact s4 B₁ u₁ g k M τ v hg (fun _ => rfl) (e2 w) h
  · have := isOfFinOrder_of_continuous_trivial_on_family hE' (u / χ.comp π.toMonoidHom) (uc.div' χc) (fun w x ⟨e, he⟩ => by
      obtain ⟨y, rfl⟩ := rg w _ e he
      exact div_eq_one.2 (u2 w y)) e
    exact e1 e ▸ this
end ProPGrothendieck.OrbifoldSurfaceGroup
