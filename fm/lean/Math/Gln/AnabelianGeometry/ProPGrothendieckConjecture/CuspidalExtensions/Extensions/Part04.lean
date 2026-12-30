import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FibreProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.EquivariantFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalTheoremUnconditional

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam prG)
open AbsoluteGrothendieck.L0 (Qb)

theorem xz_sys {l : ℕ} [Fact l.Prime] {g : ℕ} {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G] (S : ProPSurfaceGroup l g 0 F) (V : Subgroup G) (θ : F ≃* V)
    (t1 : Continuous θ) (t2 : Continuous θ.symm) (hg : 1 < g) : AbsoluteGrothendieck.SecondMomentDistributions.SurfSys l V g (fun i => θ (S.a i)) (fun i => θ (S.b i)) := by
  refine ⟨hg, ?_, fun D _ _ hD u v h => ?_⟩
  · have := map_rel S.a S.b (fun i => S.c i (ofAdd 1)) θ.toMonoidHom
    rw [S.one, map_one, rel, List.ofFn_zero, List.prod_nil, mul_one] at this
    exact this.symm
  · obtain ⟨t, ⟨b1, b2, b3, -⟩, b4⟩ := S.univ D hD u v Fin.elim0 (by rw [rel, List.ofFn_zero, List.prod_nil, mul_one]; exact h)
    refine ⟨t.comp θ.symm.toMonoidHom, ⟨b1.comp_continuous t2, fun i => (congrArg t (θ.symm_apply_apply _)).trans (b2 i),
      fun i => (congrArg t (θ.symm_apply_apply _)).trans (b3 i)⟩, fun s ⟨c1, c2, c3⟩ => ?_⟩
    rw [← b4 (s.comp θ.toMonoidHom) ⟨c1.comp_continuous t1, c2, c3, fun i => i.elim0⟩]
    exact MonoidHom.ext fun x => (congrArg s (θ.apply_symm_apply x)).symm
theorem curveNearPlaceOfHodgeTate_holds : CurveNearPlaceOfHodgeTate := by
  intro l _ g k F E _ _ _ _ _ _ _ _ M hl hg H v hv hlv
  have := isProfiniteGroup_galoisGroup k (Kb k)
  obtain ⟨w, hw, hwv⟩ := gal_over k (Kb k) v
  obtain ⟨ι, hι⟩ := (prime_of_embedding l k).2 w hw (by
    rw [← hwv, Ideal.mem_comap, map_natCast] at hlv
    exact hlv)
  refine ⟨w, Dk l ι ⊤, hw, hwv, by rw [Subgroup.relIndex_eq_one.2 hι]; exact one_ne_zero, ?_⟩
  let pr : E →* AbsGaloisGroup₂ k := M.π.toMonoidHom
  have hc : Continuous pr := M.π.continuous
  have : CompactSpace (Gam pr l ι) := isCompact_iff_compactSpace.1 (isClosed_galois_fibreProduct l hc ι).isCompact
  let ϖ := (prG pr l ι).rangeRestrict
  let j : F →* pr.ker := M.j.toMonoidHom.codRestrict _ fun q => (M.ex _).2 ⟨q, rfl⟩
  have jb : Function.Bijective j := ⟨fun a b h => M.inj (congrArg Subtype.val h), fun y => ((M.ex _).1 y.2).imp fun q h => Subtype.ext h⟩
  let η : F ≃* ϖ.ker := ((MulEquiv.ofBijective j jb).trans (galoisFibreProductKerEquiv l pr ι ⊤)).trans (fibreProductKerEquiv l pr ι ⊤)
  have ηv : ∀ q, (η q).1.1 = (M.j q, 1) := fun q => rfl
  have e1 : Continuous η := continuous_induced_rng.2 (continuous_induced_rng.2 (M.j.continuous.prodMk continuous_const))
  have e2 : Continuous η.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := η.toEquiv) e1
  let θ : F ≃* (⊤ : Subgroup ϖ.ker) := η.trans Subgroup.topEquiv.symm
  have t1 : Continuous θ := e1.subtype_mk _
  have t2 : Continuous θ.symm := e2.comp continuous_subtype_val
  obtain ⟨hW, hN⟩ := H ι
  have hΓ : IsOpen ((prG pr l ι).range : Set (padicAbsGaloisGroup l)) := by
    obtain ⟨Γ, _, ⟨a, b, -⟩, -⟩ := hW
    exact Subgroup.isOpen_mono b a
  have hs : Function.Surjective ϖ := (prG pr l ι).rangeRestrict_surjective
  have hD : ∀ γ : Gam pr l ι, M.π γ.1.1 ∈ Dk l ι ⊤ := fun γ => (mem_Dk_iff ι ⊤ _).2 ⟨γ.1.2, trivial, γ.2⟩
  have hχ : ∀ γ : Gam pr l ι, cy l k (Kb k) (M.π γ.1.1) = padicCyclotomicChar (ϖ γ : padicAbsGaloisGroup l) := fun γ => cyclotomicChar_eq_of_compatible l γ.2
  have key := AbsoluteGrothendieck.SurfaceGroupCrossedProduct.localTheoremProPExtensionAnyWeights_holds l hl _ (Gam pr l ι) ϖ g (fun i => θ (M.S.a i)) (fun i => θ (M.S.b i)) hΓ
    (continuous_subtype_val.snd.subtype_mk _) hs (AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.proP_of_continuous_mulEquiv η e1 fun N a _ => M.S.pro ⟨N, a⟩) (xz_sys M.S _ θ t1 t2 hg) ?_ hW hN
  · obtain ⟨C, i, i1, i2, i3, i4, S, b, ε, π, a1, ⟨a2, a3, a4⟩, ⟨a5, a6, a7⟩, a8⟩ := exists_cuspidal_data_restrictScalars l _ _ hs _ g key
    refine ⟨C, (MonoidHom.fst E _).comp ((Gam pr l ι).subtype.comp i), ⟨(continuous_subtype_val.comp i1).fst, i3,
      fun γ => (hχ (i γ)).trans (i4 γ), S, b, ε, η.symm.toMonoidHom.comp π, a1, ⟨e2.comp a2, η.symm.surjective.comp a3,
        fun γ => η.symm.map_eq_one_iff.trans (a4 γ)⟩, ⟨a5, a6, fun c => c.elim0⟩, fun γ => ?_⟩, ?_⟩
    · have t := ηv (η.symm (π γ))
      rw [η.apply_symm_apply] at t
      show (i (γ.restrictScalars C.L)).1.1 = M.j (η.symm (π γ))
      rw [a8]
      exact congrArg Prod.fst t
    · ext e
      constructor
      · rintro ⟨γ, rfl⟩
        exact hD (i γ)
      · intro he
        obtain ⟨τ, a, b⟩ := (mem_Dk_iff ι ⊤ _).1 he
        obtain ⟨γ, hγ⟩ := i2 ⟨(e, τ), b⟩
        exact ⟨γ, congrArg (fun y => y.1.1) hγ⟩
  · intro e f f' hf hf'
    let L (f : ϖ.ker → ℤ_[l]) (hf : AbsoluteGrothendieck.SecondMomentDistributions.IsHom l ⊤ f) : F →ₜ* Multiplicative ℤ_[l] :=
      ⟨MonoidHom.mk' (fun q => ofAdd (f (η q))) fun a b => by rw [map_mul, hf.2 _ trivial _ trivial, ofAdd_add],
        continuous_ofAdd.comp ((continuousOn_univ.1 hf.1).comp e1)⟩
    have h1 := (M.mark e.1.1 _ (j_kernelConj M _)).2 (L f hf) (L f' hf') (fun i => i.elim0) (fun i => i.elim0)
    have h2 : ∀ q, MulAut.conjNormal e (η q) = η (KernelConj M e.1.1 q) := fun q => by
      ext : 3
      · exact (j_kernelConj M _ _).symm
      · exact mul_inv_eq_one.2 (mul_one _)
    rw [← hχ]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    change f (MulAut.conjNormal e (η _)) * f' (MulAut.conjNormal e (η _)) - f (MulAut.conjNormal e (η _)) * f' (MulAut.conjNormal e (η _)) = _
    rw [h2, h2]; rfl
end ProPGrothendieck.CuspidalExtension
