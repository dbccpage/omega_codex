import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.FrobeniusSplittings
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.CompactSplitting
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Topology RamanujanSelberg Matrix Function

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Shape
open GeneralLinearForms.Unique (ph proj_apply_of_mem_ker componentMapKernel exists_small)

theorem dense (W : CommonWitness) (O : Set W.M.Z.ker) (δ : ℝ) (o : IsOpen O) (ne : O.Nonempty) (d : 0 < δ) : ∀ᶠ t in atTop, ∃ (p : ℕ) (_ : Fact p.Prime) (w : Weil p) (y : W.M.Z.ker),
    w.val.2.toAdd = 1 ∧ |Real.log p - t| < δ ∧ y * ph _ (W.L.fin p (w, 1)) * y⁻¹ ∈ O := by
  obtain ⟨L, _, _, _, _, S, -, -, -, -, -, -, fr⟩ := W.built
  obtain ⟨x, m⟩ := ne
  obtain ⟨A, a, B, b, h⟩ := mem_nhds_prod_iff.1 (continuous_mul.continuousAt (x := (x, 1)) (o.mem_nhds (by simpa using m)))
  obtain ⟨n, ρ, k⟩ := exists_small ⟨W.M.Z.ker⟩ b
  let R := ρ.toMonoidHom.range
  have : CompactSpace R := isCompact_iff_compactSpace.1 (isCompact_range ρ.continuous)
  let π : W.M.Z →ₜ* R := ⟨ρ.toMonoidHom.rangeRestrict.comp (ph _).toMonoidHom, (ρ.continuous.comp (ph _).continuous).subtype_mk _⟩
  have ns : GaussianFoundations.Galois.NoSmallSubgroups R := by
    obtain ⟨V, v, e⟩ := GaussianFoundations.Motives.Local.noSmall_unitary (ι := Fin n)
    exact ⟨_, continuous_subtype_val.continuousAt v, fun H l => (H.map_eq_bot_iff_of_injective R.subtype_injective).1 (e _ (by rintro _ ⟨x, a, rfl⟩; exact l a))⟩
  have u : ph _ ⁻¹' A ∩ W.M.Z.pos ⁻¹' Metric.ball 0 δ ∈ 𝓝 x.1 := inter_mem ((map_continuous (ph _)).continuousAt (by rwa [proj_apply_of_mem_ker]))
    (W.M.Z.continuous_pos.continuousAt (by rw [show W.M.Z.pos x = 0 from x.2]; exact Metric.ball_mem_nhds _ d))
  filter_upwards [LanglandsGroupTheory.dense_frobenius S.E.toCover ((fr R π ns).and ((LanglandsGroupTheory.IsMorphism.id S.E.toCover).2 π ns)) u] with t ⟨p, ⟨⟨_, c⟩, e⟩, θ, f, i, j⟩
  obtain ⟨w, dg⟩ : ∃ w : QuaternionForms.WeilGroup p, QuaternionForms.WeilGroup.deg w = 1 := QuaternionForms.Local.deg_surjective 1
  obtain ⟨g, e⟩ := e _ θ (LanglandsGroupTheory.isFrobenius_frob _ p) f
  obtain ⟨⟨_, y, rfl⟩, c⟩ := isConj_iff.1 (c (w, 1) dg).symm
  have r : ph _ (W.M.Z.real (-t)) = 1 := Subtype.ext (Unique.UniquenessHypothesesOverField.phase_real _ _)
  rw [Set.mem_preimage, map_mul, r, mul_one] at i
  refine ⟨p, _, w, ph _ g * y, dg, ?_, ?_⟩
  · simpa [W.M.Z.pos_mul, f.pos, sub_eq_add_neg] using j
  · rw [map_mul, map_mul, map_inv, ← c] at e
    have e : ρ (ph _ θ) = ρ (ph _ g) * (ρ y * ρ (ph _ (W.L.fin p (w, 1))) * (ρ y)⁻¹) * (ρ (ph _ g))⁻¹ := congrArg Subtype.val e
    have := h (a := (_, (ph _ θ)⁻¹ * (ph _ g * y * ph _ (W.L.fin p (w, 1)) * (ph _ g * y)⁻¹))) ⟨i, k (show ρ _ = 1 by simp [e, mul_assoc])⟩
    simpa using this

abbrev splitting (W : CommonWitness) : Splitting W.L where
  G := W.M.Z.ker
  f := GeneralLinearForms.Langlands.split W.M.Z
  fin p _ g := by obtain ⟨L, _, _, _, _, S, -, -, -, -, a, -⟩ := W.built; exact a ⟨p, Fact.out⟩ g
  inf w := by obtain ⟨L, _, _, _, _, S, -, -, -, -, -, a, -⟩ := W.built; exact a w
  dense := dense W

theorem phase_ne (u : ℂˣ) : phase (FiniteCoverTheory.toWeil u) ≠ 0 := by
  refine div_ne_zero (fun h => u.ne_zero ((Complex.re_add_im _).symm.trans h)) ?_
  simp

theorem shape [Footing] (W : CommonWitness) : Shape W.L := by
  obtain ⟨L, _, _, _, _, S, e, g, i, -⟩ := W.built
  refine ⟨⟨splitting W⟩, fun z => ?_, ?_, fun H d ρ o h => FiniteCoverTheory.Main.no_legs e S.absolute i H d ρ o fun x u y => h x _ y (phase_ne u),
    fun K _ _ => frobenius _, fun K _ _ ε d e => (splitting W).chebotarev⟩
  · show W.M.gal z = 1 ↔ _
    rw [g]
    exact FiniteCoverTheory.Join.galois_eq_one_iff (FiniteCoverTheory.FiniteCovers.out S) z
  refine Eq.trans (congrArg (fun s : Set W.M.Z => closure ((Subgroup.normalClosure s : Subgroup W.M.Z) : Set W.M.Z)) (Set.ext fun z => ⟨?_, ?_⟩)) (FiniteCoverTheory.Main.generation e S.absolute i)
  · rintro ⟨w, n, rfl⟩
    obtain ⟨ζ, rfl⟩ := (Twisted.Weil.inner w).1 n
    exact ⟨_, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, phase_ne u, rfl⟩

end GeneralLinearForms.MainStatements₂.Shape
