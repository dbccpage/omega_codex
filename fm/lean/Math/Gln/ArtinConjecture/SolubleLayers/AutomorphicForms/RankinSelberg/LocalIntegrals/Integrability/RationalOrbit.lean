import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.RationalEmbedding
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.RepresentativeCount
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.UnitaryTraceFormula.AdelicModel
open NumberField Matrix
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace ArtinSoluble.X.A12.Int
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.MeanTestUnfolding
open ArtinGaloisProofs.ThetaRegularity (dia_mul_val_apply ψw)
open RamanujanSelberg.AdelicModelIsomorphism (sn co)
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ}

theorem conj_conj (a) : g.c (g.c a) = a := DefiniteUnitaryTraceFormula.ad_ext (fun w => by rw [DefiniteUnitaryTraceFormula.co_conj g.hc, DefiniteUnitaryTraceFormula.co_conj g.hc, star_star]) (by rw [DefiniteUnitaryTraceFormula.sn_conj_eq_star g.hc, DefiniteUnitaryTraceFormula.sn_conj_eq_star g.hc, star_star])

theorem mem_symmetricSpace_act {s : RamanujanSelberg.G k N} (h : g.InAdelicSymmetricSpace s) (x) : g.InAdelicSymmetricSpace (g.act s x) := by
  have key {G : Type} [Group G] (b : G →* G) (s x) (h : s * b s = 1) (e : b (b x) = x) : x⁻¹ * s * b x * b (x⁻¹ * s * b x) = 1 := by
    simp [e, eq_inv_of_mul_eq_one_right h, mul_assoc]
  exact key (GeneralLinearGroup.map g.c.toRingHom) s x h (bar_bar g (conj_conj g) x)

theorem act_eq_iff (x y : RamanujanSelberg.G k N) : g.act 1 x = g.act 1 y ↔ g.bar (x * y⁻¹) = x * y⁻¹ := by
  have key {G : Type} [Group G] (b : G →* G) (x y) : x⁻¹ * 1 * b x = y⁻¹ * 1 * b y ↔ b (x * y⁻¹) = x * y⁻¹ := by
    simp [inv_mul_eq_iff_eq_mul, _root_.mul_inv_eq_iff_eq_mul, mul_assoc]
  exact key (GeneralLinearGroup.map g.c.toRingHom) x y

variable (N) in
theorem exists_class : ∃ cl : RationalGeneralLinear k N → g.RationalSymmetricSpaceModCenter N, (∀ η γ, g.bar η.1 = η.1 → cl (η * γ) = cl γ) ∧ ∀ (q : g.RationalSymmetricSpaceModCenter N) (ζ : k), ζ * IsCMField.complexConj k ζ = 1 →
    ∃ γ, cl γ = q ∧ ∀ x i j, (g.act 1 (γ.1 * x)).1 i j = algebraMap k (RamanujanSelberg.Ad k) ζ * (g.act q.out.1.1 x).1 i j := by
  have m (γ : RationalGeneralLinear k N) : g.act 1 γ.1 ∈ RationalGeneralLinear k N := by obtain ⟨t, e⟩ := mem_rationalPoints_iff.1 γ.2; rw [← e, act_ι]; exact mem_rationalPoints_iff.2 ⟨_, rfl⟩
  refine ⟨fun γ => Quot.mk _ ⟨⟨_, m γ⟩, inS_act_one g (conj_conj g) γ.1⟩, fun η γ h => congrArg (Quot.mk _) (Subtype.ext (Subtype.ext
    ((act_eq_iff g (η.1 * γ.1) γ.1).2 (by rwa [mul_inv_cancel_right])))), fun q ζ h => ?_⟩
  lift ζ to kˣ using .of_mul_eq_one _ h
  obtain ⟨t, e⟩ := mem_rationalPoints_iff.1 q.out.1.2
  obtain ⟨γ, hγ⟩ := ArtinGaloisProofs.MeanTestUnfolding.h90 (dk k N ζ * t) (by
    rw [MonoidHom.map_mul, conjGL_scalarGL, scalarGL_mul_comm₃ _ (sgG k N t), mul_assoc, ← mul_assoc t, (inS_rationalEmbedding_iff_mul_conjGL_eq_one g t).1 (e ▸ q.out.2), one_mul, ← MonoidHom.map_mul, ← (dk k N).map_one]
    exact congrArg _ (Units.ext h))
  have a := act_ι g γ
  rw [InvMulTwistCocycle, ← hγ, MonoidHom.map_mul, rationalEmbedding_scalarGL, e] at a
  refine ⟨⟨_, mem_rationalPoints_iff.2 ⟨γ, rfl⟩⟩, (Quot.sound ⟨ζ, a⟩).symm.trans (Quot.out_eq q), fun x i j => ?_⟩
  rw [← act_act_one, a, act_scalar_mul, dia_mul_val_apply]; rfl

theorem mnorm_eq {s t : RamanujanSelberg.G k N} {ζ : k} (h : ζ * IsCMField.complexConj k ζ = 1) (e : ∀ i j, t.1 i j = algebraMap k (RamanujanSelberg.Ad k) ζ * s.1 i j) (w) :
    ArtinGalois.KA.entrywiseNorm (cI w t) = ArtinGalois.KA.entrywiseNorm (cI w s) := by
  simp only [ArtinGalois.KA.entrywiseNorm, ArtinGaloisProofs.ThetaRegularity.complexComponent_eq_map, map_apply, e, RingHom.map_mul, norm_mul, ArtinGaloisProofs.ThetaRegularity.psi_alg, ArtinGaloisProofs.ThetaRegularity.emb_norm_one w h, one_mul]

open Pointwise in
theorem exists_centre {k : Type} [Field k] [NumberField k] [IsCMField k] {c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k} (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) {L : ℕ} (pos : 0 < L) :
    ∃ C : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ k), IsCompact C ∧ ∀ z : (RamanujanSelberg.Ad k)ˣ, z.1 * c z.1 = 1 → ∃ ζ : k, ζ * IsCMField.complexConj k ζ = 1 ∧
      ∀ x : RamanujanSelberg.Ad k, (∀ w : RamanujanSelberg.Pl k, Valued.v ((L : w.adicCompletion k) * (z.1.2 w * x.2 w)) ≤ 1) → sn (algebraMap k (RamanujanSelberg.Ad k) ζ * x) ∈ C := by
  obtain ⟨C, cp, h⟩ := DefiniteUnitaryTraceFormula.cocompact 1 hc
  have mem (u : RamanujanSelberg.G k 1) : u ∈ ArtinGalois.AutomorphicAnalyticInputs.AdelicUnitarySubgroup c 1 ↔ u.1 0 0 * c (u.1 0 0) = 1 := by
    rw [DefiniteUnitaryTraceFormula.mem_adelicUnitaryGroup_iff hc, ← DefiniteUnitaryTraceFormula.unitary_iff hc, ← Matrix.ext_iff]; simp [Matrix.mul_apply]
  obtain ⟨l, hl⟩ := ((Nat.cast_ne_zero.2 pos.ne' : (L : k) ≠ 0).isUnit.map (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k))).exists_left_inv
  rw [map_natCast] at hl
  refine ⟨(fun u : ArtinGalois.AutomorphicAnalyticInputs.AdelicUnitarySubgroup c 1 => sn (u.1.1 0 0) * l) '' C * AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k, (cp.image ((RamanujanSelberg.AdelicModelIsomorphism.continuous_finiteAdelePart.comp
    ((Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 0)).mul continuous_const)).mul AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄, fun z hz => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : ArtinGalois.AutomorphicAnalyticInputs.AdelicUnitarySubgroup c 1, u.1.1 0 0 * z = 1 := ⟨⟨GeneralLinearGroup.scalar _ z, (mem _).2 hz⟩⁻¹, z.inv_mul⟩
  obtain ⟨⟨γ, t, e⟩, m⟩ := h u
  have a : γ.1.1 0 0 = algebraMap k _ (t.1 0 0) := (congrArg (·.1 0 0) e).symm
  refine ⟨t.1 0 0, AdeleRing.algebraMap_injective (𝓞 k) k ?_, fun x hx => ⟨_, ⟨_, m, rfl⟩, L * (sn z.1 * sn x), fun w => ?_, ?_⟩⟩
  · rw [RingHom.map_mul, ← hc.2, RingHom.map_one, ← a]; exact (mem _).1 γ.2
  · exact Valued.toNormedField.norm_le_one_iff.2 (hx w)
  replace hu := congrArg sn hu
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, a, RingHom.map_mul, RingHom.map_one] at hu ⊢
  linear_combination sn (algebraMap k (RamanujanSelberg.Ad k) (t.1 0 0)) * sn x * (l * L * hu + hl)

end ArtinSoluble.X.A12.Int
