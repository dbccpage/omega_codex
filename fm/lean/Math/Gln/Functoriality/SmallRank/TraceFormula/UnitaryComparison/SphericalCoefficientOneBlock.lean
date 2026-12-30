import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.CuspidalDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.KFiniteVectors
open scoped NumberField Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (GA G1 Γ1 𝒩 finitePlaceEmbeddingGL rationalToAdelicGL₄ res1 Cen pj scA aI)
open SymplecticTransfer (rt IntegralGLSubgroup C2 CuspRep)
open UnitaryTraceComparison.ConstantTermAnalysis LocalHarmonicAnalysis.NumberFieldFlath
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.CuspidalHeckePairing
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem jF_mem_KA_of_integral₂ {v : Pl K} {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : finitePlaceEmbeddingGL v k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n :=
  AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun _ => one_mem _, fun _ => one_mem _, AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => by
    by_cases e : w = v
    · subst e; rwa [AutomorphicRepresentationsGL.Loc.cp_jF_snd]
    · rw [AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e]; exact one_mem _⟩
theorem pj_jF_of_integral {v : Pl K} {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : (pj (finitePlaceEmbeddingGL v k)).1 = finitePlaceEmbeddingGL v k := by
  have := AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj (finitePlaceEmbeddingGL v k)
  rwa [tG_eq_zero_of_mem_KA (jF_mem_KA_of_integral₂ hk), AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one, one_mul] at this
def up : (G1 K (Fin n) → ℂ) →ₗ[ℂ] (GA K (Fin n) → ℂ) := LinearMap.funLeft ℂ ℂ pj
theorem res_up (φ : G1 K (Fin n) → ℂ) : res1 (up φ) = φ := funext fun g => congrArg φ (AutomorphicRepresentationsGL.normOneProj_coe g)
theorem rightTranslate_lift (g) (φ : G1 K (Fin n) → ℂ) : rt g (up φ) = up (rt (pj g) φ) :=
  funext fun x => congrArg φ (AutomorphicRepresentationsGL.normOneProj_mul x g)
theorem map_up (σ : Submodule ℂ (G1 K (Fin n) → ℂ)) : (σ.map up).map res1 = σ := by
  rw [← Submodule.map_comp, show res1 ∘ₗ up = LinearMap.id from LinearMap.ext res_up, Submodule.map_id]
theorem cen_up (hn : 0 < n) (σ : Submodule ℂ (G1 K (Fin n) → ℂ)) : Cen (σ.map up) 0 := by
  rintro _ ⟨φ, -, rfl⟩ t g
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have e : pj (scA (aI t) : GA K (Fin n)) = 1 := Subtype.ext (by
    show scA _ * scA _ = 1
    rw [AutomorphicRepresentationsGL.tG_scA_aI, ← AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add, neg_add_cancel, AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one])
  show φ (pj _) = _ * φ (pj _)
  rw [AutomorphicRepresentationsGL.normOneProj_mul, e]; simp
theorem blk (th : SphericalHeckeActsByScalars₂) (hn : 0 < n) {μ : Measure (G1 K (Fin n))} [μ.IsHaarMeasure] {D}
    (hD : IsFundamentalDomain (Γ1 K (Fin n)) D μ) {A} (cA : A ∈ C2 (Γ1 K (Fin n)) (𝒩 K _) μ D) (h0 : A ≠ 0)
    (hA : ∀ᶠ v in cofinite, ∀ k ∈ IntegralGLSubgroup v (Fin n), rt (pj (finitePlaceEmbeddingGL v k)) A = A) :
    ∃ (ρ : AutomorphicRepresentationsGL.Cusp K (Fin n)) (ψ : _), ψ ∈ C2 (Γ1 K (Fin n)) (𝒩 K _) μ D ∧ Cen ρ.1 0 ∧ ip μ D A ψ ≠ 0 ∧
      ∀ᶠ v in cofinite, ∃ y c, (ρ.loc v).Good ∧ IsSphericalHeckeEigenvector₂ (ρ.loc v) y c ∧ ∀ B ∈ C2 (Γ1 K (Fin n)) (𝒩 K _) μ D,
        (∀ k ∈ IntegralGLSubgroup v (Fin n), rt (pj (finitePlaceEmbeddingGL v k)) B = B) → ∀ g, ip μ D (rt (pj (finitePlaceEmbeddingGL v g)) B) ψ = c g * ip μ D B ψ := by
  obtain ⟨hf, sm⟩ := LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ D inferInstance hD
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  let St : Subgroup (G1 K (Fin n)) :=
    { carrier := {k | ∀ x, A (x * k) = A x}
      one_mem' := fun x => by rw [mul_one]
      mul_mem' := fun {a b} ha hb x => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha x => by rw [← ha, inv_mul_cancel_right] }
  have Sc : IsClosed (St : Set (G1 K (Fin n))) := by
    show IsClosed {k | ∀ x, A (x * k) = A x}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_eq (cA.1.comp (continuous_const_mul x)) continuous_const
  obtain ⟨σ, hσ, ψ, hψ, ne, fx⟩ := ex_fix hD (LocalHarmonicAnalysis.specAbs hD Γ1_fin hf sm) cA h0 ((AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n).map pjH ⊓ St)
    ((AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄.image AutomorphicRepresentationsGL.continuous_normOneProj).inter_right Sc) fun u hu => funext hu.2
  have cen := cen_up hn σ
  have hσ' : CuspRep _ _ μ D ((σ.map up).map res1) := (map_up σ).symm ▸ hσ
  let ρ : AutomorphicRepresentationsGL.Cusp K (Fin n) := ⟨σ.map up, ⟨0, cen⟩, μ, D, inferInstance, hD, hσ'⟩
  have ψ0 : ψ ≠ 0 := fun e => ne (by simp [ip, e])
  have u0 : up ψ ≠ 0 := fun e => ψ0 (by rw [← res_up ψ, e, map_zero])
  refine ⟨ρ, ψ, hσ.1.1 hψ, cen, ne, hA.mono fun v hv => ?_⟩
  have f1 : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt (pj (finitePlaceEmbeddingGL v k)) ψ = ψ := fun k hk =>
    fx _ ⟨⟨_, jF_mem_KA_of_integral₂ hk, rfl⟩, congrFun (hv k hk)⟩
  have f2 : Fix v (up ψ) := fun k hk => by rw [rightTranslate_lift, f1 k hk]
  obtain ⟨t, t1, t2, t3⟩ := (th K n _ 0 μ D _ hn (by simp) cen inferInstance hD hσ').2.2.2 v
    ⟨_, ⟨ψ, hψ, rfl⟩, u0, f2⟩
  obtain ⟨τ, j, y, g1, g2, g3, -, g4⟩ := t3 _ ⟨ψ, hψ, rfl⟩ u0 f2
  have lo : ρ.IsLoc v (ρ.loc v) := Classical.epsilon_spec (p := ρ.IsLoc v)
    ⟨τ, g1, j, fun e => u0 (by rw [← g4, e]; rfl), g2, g3⟩
  obtain ⟨y, hy⟩ := t2 _ lo
  have df := Gl.finite_doubleCoset_of_compact_open (SymplecticTransfer.integralGLSubgroup_open (v := v) (ι := Fin n)) SymplecticTransfer.integralGLSubgroup_compact
  refine ⟨y, t, lo.1, hy, fun B cB hB => hecke hD (pjH.comp (finitePlaceEmbeddingGL v)) df (hσ.1.1 hψ) ψ0 f1 (fun g => ?_) cB hB⟩
  have := congrArg res1 (t1 _ ⟨ψ, hψ, rfl⟩ f2 g)
  rw [Gl.linearMap_doubleCosetAverage (df g), map_smul, res_up] at this
  simp only [rightTranslate_lift, res_up] at this
  exact this
end UnitaryTraceComparison.CuspidalHeckePairing
