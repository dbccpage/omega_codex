import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.CorollaryReduction
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ComponentPullback.Pullback
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterUniqueness.Main
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath.PathConcatenation
open ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime] (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦]

theorem exists_coef : ∃ E₁ : PField p, FiniteDimensional ℚ_[p] E₁ ∧ ∀ E ≥ E₁, FiniteDimensional ℚ_[p] E → ∃ ϖ : IntegerSubring₂ E, IsLargeCoefficientField C 𝒦 ϖ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) three_pos
  have : FiniteDimensional ℚ_[p] (UnramifiedQuadraticBase C) := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {r}) := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  refine ⟨UnramifiedQuadraticBase C ⊔ IntermediateField.adjoin ℚ_[p] {r} ⊔ IntermediateField.normalClosure ℚ_[p] 𝒦 (PadicAlgCl p), inferInstance, fun E hE fd => ?_⟩
  rw [ge_iff_le, sup_le_iff, sup_le_iff] at hE
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (IntegerSubring₂ E)
  have dv : ∀ o : IntegerSubring₂ E, ‖(o : PadicAlgCl p)‖ < 1 → ϖ ∣ o := fun o h => by
    rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]; exact IntegerSubring₂.not_isUnit.2 h
  have r1 : ‖r‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 (by
    rw [← norm_pow, hr, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']; exact Padic.norm_p_lt_one)
  refine ⟨ϖ, fd, hE.1.1, fun a ha γ => hE.2 ?_, IntegerSubring₂.not_isUnit.1 hϖ.not_isUnit, dv,
    (pow_dvd_pow_of_dvd (dv ⟨r, hE.1.2 (IntermediateField.mem_adjoin_simple_self _ r), r1.le⟩ r1) 3).trans (dvd_of_eq (Subtype.ext hr))⟩
  have : a ∈ 𝒦 := (InfiniteGalois.fixedField_fixingSubgroup 𝒦).le fun s => ha s.1 s.2
  exact AlgHom.fieldRange_le_normalClosure ((AlgEquiv.toAlgHom γ).comp 𝒦.val) ⟨⟨a, this⟩, rfl⟩

theorem exists_mark {V : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p)} (h : IsOrd C V) (i : Fin C.N) :
    ∃ z, ∀ s : 𝒦.fixingSubgroup, HasDeg s.1 (resDeg 𝒦) → V s i i = toQ (epsL s.1) ^ C.h i * z := by
  by_cases ex : ∃ t : 𝒦.fixingSubgroup, HasDeg t.1 (resDeg 𝒦)
  swap
  · exact ⟨1, fun s hs => (ex ⟨s, hs⟩).elim⟩
  obtain ⟨t, ht⟩ := ex
  refine ⟨V t i i / toQ (epsL t.1) ^ C.h i, fun s hs => ?_⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u : 𝒦.fixingSubgroup, HasDeg u.1 0 ∧ s = u * t := by
    obtain ⟨a, ha, da⟩ := (Blk.exists_weil_iff _ _).2 hs
    obtain ⟨b, hb, db⟩ := (Blk.exists_weil_iff _ _).2 ht
    exact ⟨s * t⁻¹, (Blk.exists_weil_iff _ _).1 ⟨a * b⁻¹, by simp [ha, hb], by simp [Blk.deg_mul, Blk.deg_inv, da, db]⟩, by simp⟩
  have t0 : toQ (epsL t.1) ^ C.h i ≠ 0 := zpow_ne_zero _ (by simp [toQ])
  rw [h.mul, Matrix.mul_apply, Fintype.sum_eq_single i fun k hk => by rcases hk.lt_or_gt with l | l <;> simp [h.tri _ _ _ l], h.wt u hu,
    show toQ (epsL (u * t).1) = toQ (epsL u.1) * toQ (epsL t.1) by simp [toQ], mul_zpow, mul_assoc, mul_div_cancel₀ _ t0]

theorem three_of (h7 : ST.lemma7 (p := p)) (h8 : ST.lemma8 (p := p)) (hb : ST.three_b (p := p)) : ST.three (p := p) := by
  intro C 𝒦 _ h𝒦 w₁ V' Vi hV' hw hVi tri diag h6' h6 hZ I _ V₀ hV₀
  choose z₀ hz₀ using fun u => exists_mark C 𝒦 (hV₀ u)
  obtain ⟨E₁, _, h1⟩ := exists_coef C 𝒦
  obtain ⟨E₇, _, h7⟩ := h7 C 𝒦 h𝒦 w₁ V' hV' hw I
  obtain ⟨E₈, _, h8⟩ := h8 C 𝒦 h𝒦 Vi hVi tri diag I V₀ hV₀ z₀ hz₀
  refine ⟨E₁ ⊔ E₇ ⊔ E₈, inferInstance, fun E hE X ρX hX va ex => ?_⟩
  rw [ge_iff_le, sup_le_iff, sup_le_iff] at hE
  obtain ⟨ϖ, hϖ⟩ := h1 E hE.1.1 X.fd
  obtain ⟨Z, w, ρ, z, sZ, cZ, t', ti, dim⟩ := hZ I E ϖ hϖ
  obtain ⟨Zc, wc, ρc, zc, B, wB, ρB, zB, N, wN, ρN, zN, g, h, sc, cc, tc, fB, fN, mg, mh, inj, d⟩ := h7 E hE.1.2 ϖ hϖ X ρX hX va ex
  obtain ⟨Zo, wo, ρo, zo, so, co, to', b, bw, bρ, bz⟩ := h8 E hE.2 ϖ hϖ
  obtain ⟨f, mf, fw, fρ, fz⟩ := h6' I E ϖ hϖ Z Zc w ρ z wc ρc zc sZ sc cZ cc t' tc dim
  obtain ⟨o, mo, ow, oρ, oz⟩ := h6 I E ϖ hϖ Z Zo w ρ z wo ρo zo sZ so cZ co (by rw [Nat.cast_zero]; exact ti) (by rw [Nat.cast_zero]; exact to') dim
  obtain ⟨fZ, tr⟩ := hb C 𝒦 h𝒦 I V₀ hV₀ z₀ hz₀ E ϖ hϖ Z w ρ z sZ cZ ⟨ArtinAllFieldsProofs.DensePullback.pull mo b, (congrArg b.f ow).trans bw,
    Eq.trans (funext₂ fun u s => congrArg (Matrix.map · b.f) (oρ u s)) bρ, fun u i => (congrArg b.f (oz u i)).trans (bz u i)⟩
  have := mf.loc
  have := mg.loc
  refine ⟨Z, w, ρ, _, B, wB, ρB, zB, N, wN, ρN, zN, g.comp f, h, fZ, fB, fN, tr, ⟨⟨fun a => (congrArg g (mf.lin a)).trans (mg.lin a),
    inferInstance⟩, (congrArg g fw).trans mg.w, fun u s => (congrArg (Matrix.map · g) (fρ u s)).trans (mg.rep u s), fun u i b' c e => ?_⟩, mh, inj, d⟩
  rw [mg.mark u i b' (ArtinAllFieldsProofs.DensePullback.pull mg.toIsMap b') rfl, e, ← fz]
  rfl

theorem cor_of (hg : ST.cor_good (p := p)) (hc : ST.cor_control (p := p)) (h5 : ST.lemma5b (p := p)) (hp : ST.prodFam (p := p)) :
    ST.cor (p := p) := by
  rintro C 𝒦 _ h𝒦 w₁ hw V V' ⟨E₁, _, h1⟩ h3 I _ E₀ V₀ G₁ G₂ G W hW
  obtain ⟨E₃, _, h3⟩ := h3 I V₀ G.ord
  have := G.fd
  obtain ⟨E, fd, hE⟩ : ∃ E : PField p, FiniteDimensional ℚ_[p] E ∧ E₀ ⊔ E₁ ⊔ E₃ ≤ E := ⟨E₀ ⊔ E₁ ⊔ E₃, inferInstance, le_rfl⟩
  rw [sup_le_iff, sup_le_iff] at hE
  obtain ⟨X, ρX, hX, va, ex, all⟩ := h1 E hE.1.2 fd
  obtain ⟨Z, wZ, ρZ, zZ, B, wB, ρB, zB, N, wN, ρN, zN, f, h, fZ, fB, fN, tr, mf, mh, inj, d⟩ := h3 E hE.2 X ρX hX va ex
  obtain ⟨c, c1, ctl⟩ := G.control
  have key := hc C 𝒦 w₁ I G₁ G₂ c hw ctl X ρX N wN ρN zN d
    (hg C 𝒦 w₁ I E₀ E V₀ G₁ G₂ G hE.1.1 Z B N wZ ρZ zZ wB ρB zB wN ρN zN f h fZ fB fN tr mf mh inj)
  obtain ⟨Y, j, mj, onto, -, dense⟩ := hp X hX.geo I
  choose x hx using fun u => all (W u) (hW u).1 (hW u).2
  obtain ⟨y, hy⟩ := onto x
  have eq : ∀ (x : I → X.Pt) (y : Y.Pt), (∀ u, y.f.comp (j u) = (x u).f) →
      (fun u s => ((ρX s).map (j u)).map y.f) = fun u => ArtinAllFieldsProofs.CrystallinePath.pt ρX (x u) := fun x y e => funext₂ fun u s => by
    rw [ArtinAllFieldsProofs.CrystallinePath.pt, ← e]; rfl
  have := G.closed₂ E hE.1.1 Y (fun u s => (ρX s).map (j u)) (fun u => hX.lift.map _ (mj u).loc)
    (fun a ha => dense _ (h5 C w₁ 𝒦 h𝒦.1 X ρX hX va c c1) a fun y h => ha y (by
      choose x e hx using h
      beta_reduce
      rw [eq x y fun u => (e u).symm]
      exact key x hx)) y
  rwa [eq x y hy, funext hx] at this

end ArtinAllFields.EF.EveryFieldAutomorphy.LocalPath.PathConcatenation
