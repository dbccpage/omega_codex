import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.CardinalityStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField

namespace S5CardP

section loc
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} {β : SymplecticTransfer.Blocks n}

theorem sph_of_emb {π : (i : Fin β.r) → AutomorphicComparison.Rp (AutomorphicComparison.GLv (β.B i) v)} {z : Fin β.r → ℂ} (hπ : ∀ i, (π i).Good)
    {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} (hs : ρ.Sph) (hE : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace β π z) ρ) :
    ∀ i, (π i).Sph := by
  obtain ⟨y, y0, hy⟩ := hs
  obtain ⟨T, hinj, hm, he⟩ := hE
  obtain ⟨-, hl⟩ := AutomorphicRepresentationsGL.Lc.mem_I.mp (hm y)
  have fK : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), T y k = T y 1 := by
    intro k hk
    have h := congrFun (he k y) 1
    rw [hy k hk] at h
    simpa [SymplecticTransfer.rt] using h.symm
  have f0 : T y 1 ≠ 0 := by
    intro e0
    refine y0 (hinj ?_)
    rw [map_zero]
    funext g
    obtain ⟨l, p, k, hk, hp, rfl⟩ := SymplecticTransfer.LA.exists_parabolic_mul_integral β g
    rw [hl l p k hp, fK k hk, e0, map_zero]
    rfl
  intro i
  refine AutomorphicRepresentationsGL.Red.tensor_vector_fixed_by_integralGL_block hπ i (fun k hk => ?_) f0
  have hlk : ∀ j, (Pi.mulSingle i k : ∀ j, AutomorphicComparison.GLv (β.B j) v) j ∈ SymplecticTransfer.IntegralGLSubgroup v (β.B j) := by
    intro j
    rcases eq_or_ne j i with rfl | h
    · simpa using hk
    · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _
  have hk' : β.levi (Pi.mulSingle i k) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
    refine SymplecticTransfer.mem_integralGL_iff_norm_det.mpr ⟨fun a b => ?_, ?_⟩
    · show ‖(if h : β.blk b = β.blk a then _ else 0 : AdelicSymplecticBasics.Fv F v)‖ ≤ 1
      split_ifs with h
      · exact (SymplecticTransfer.mem_integralGLSubgroup.mp (hlk (β.blk a))).left _ _
      · simp
    · rw [SymplecticTransfer.Blocks.HasLeviComponent.det (SymplecticTransfer.Blocks.hasLeviComponent_levi (Pi.mulSingle i k)), norm_prod]
      exact Finset.prod_eq_one fun j _ => SymplecticTransfer.norm_det_integralGLSubgroup (hlk j)
  have h1 := hl _ _ 1 (SymplecticTransfer.Blocks.hasLeviComponent_levi (Pi.mulSingle i k))
  rw [mul_one, fK _ hk'] at h1
  rw [AutomorphicRepresentationsGL.Lc.act, Finset.prod_eq_one (fun j _ => by rw [SymplecticTransfer.norm_det_integralGLSubgroup (hlk j)]; simp), one_smul] at h1
  exact h1.symm

theorem emb_triv {τ : (i : Fin β.r) → AutomorphicComparison.Rp (AutomorphicComparison.GLv (β.B i) v)} {z : Fin β.r → ℂ}
    (hz : ∀ i, AutomorphicRepresentationsGL.IsIsomorphicRep ((AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (β.B i) v)).tw (z i)) (τ i))
    {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} (hE : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace β τ 0) ρ) :
    AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (β.B i) v)) z) ρ := by
  choose e he using hz
  obtain ⟨T, hinj, hm, heq⟩ := hE
  let e' : ∀ i, (τ i).Y ≃ₗ[ℂ] (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (β.B i) v)).Y := fun i => (e i).symm
  let L : (PiTensorProduct ℂ fun i => (τ i).Y) ≃ₗ[ℂ]
      (PiTensorProduct ℂ fun i => (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (β.B i) v)).Y) :=
    PiTensorProduct.congr e'
  refine ⟨(L.toLinearMap.compLeft _).comp T, fun a b h => hinj (funext fun g => L.injective (congrFun h g)),
    fun y => ?_, fun g y => ?_⟩
  · obtain ⟨hsm, hl⟩ := AutomorphicRepresentationsGL.Lc.mem_I.mp (hm y)
    refine AutomorphicRepresentationsGL.Lc.mem_I.mpr ⟨?_, fun l p g hp => ?_⟩
    · have hset : {h | SymplecticTransfer.rt h ((L.toLinearMap.compLeft _).comp T y) = (L.toLinearMap.compLeft _).comp T y}
          = {h | SymplecticTransfer.rt h (T y) = T y} := by
        ext h
        exact ⟨fun e => funext fun g => L.injective (congrFun e g),
          fun e => funext fun g => congrArg L (congrFun e g)⟩
      unfold SymplecticTransfer.FSmooth at hsm ⊢
      rw [hset]
      exact hsm
    · show L (T y (p * g)) = _
      rw [hl l p g hp]
      have key : L.toLinearMap ∘ₗ AutomorphicRepresentationsGL.Lc.act β τ 0 l =
          AutomorphicRepresentationsGL.Lc.act β (fun i => AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (β.B i) v)) z l ∘ₗ L.toLinearMap := by
        refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
        have hstep : ∀ i, e' i ((τ i).π (l i) (u i)) =
            ((‖(l i).val.det‖ : ℂ) ^ z i) • e' i (u i) := by
          intro i
          show (e i).symm ((τ i).π (l i) (u i)) = ((‖(l i).val.det‖ : ℂ) ^ z i) • (e i).symm (u i)
          apply (e i).injective
          have := he i (l i) ((e i).symm (u i))
          rw [LinearEquiv.apply_symm_apply] at this
          rw [LinearEquiv.apply_symm_apply, ← this]
          exact congrArg (e i) rfl
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          AutomorphicRepresentationsGL.Lc.act, LinearMap.smul_apply, PiTensorProduct.map_tprod, map_smul, L, PiTensorProduct.congr_tprod,
          Pi.zero_apply, zero_add]
        simp only [hstep, MultilinearMap.map_smul_univ, smul_smul]
        rw [← Finset.prod_mul_distrib]
        have hdet : ∀ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ≠ 0 := fun i => by
          simpa using ((Matrix.isUnit_iff_isUnit_det _).mp (l i).isUnit).ne_zero
        congr 1
        exact Finset.prod_congr rfl fun i _ => by rw [Complex.cpow_add _ _ (hdet i)]; ring
      exact LinearMap.congr_fun key (T y g)
  · funext h
    exact congrArg L (congrFun (heq g y) h)

theorem borel_eq (h : ∀ i, Subsingleton (β.B i)) : β = AutomorphicRepresentationsGL.borel n := by
  obtain ⟨r, blk, mono, surj⟩ := β
  have inj : Function.Injective blk := fun a b e =>
    congrArg Subtype.val ((h (blk b)).elim ⟨a, e⟩ ⟨b, rfl⟩)
  obtain rfl : r = n := by simpa using (Fintype.card_of_bijective ⟨inj, surj⟩).symm
  have : blk = id := funext fun a => congrArg (fun f : Fin r ≃o Fin r => f a)
    (Subsingleton.elim ((mono.strictMono_of_injective inj).orderIsoOfSurjective blk surj) (OrderIso.refl (Fin r)))
  subst this
  rfl

end loc

theorem heckeM_ex {x : WeilDeligneTheory.Pt} {n : ℕ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)} (hρ : ρ.Good) (hs : ρ.Sph) :
    ∃ α, AutomorphicRepresentationsGL.HeckeM ρ α := by
  obtain ⟨β, τ, hτ, hE⟩ := AutomorphicRepresentationsGL.Red.emb_cusp hρ
  have hsph := sph_of_emb (fun i => (hτ i).1) hs hE
  have hsub : ∀ i, Subsingleton (β.B i) := fun i => by
    obtain ⟨y, y0, hy⟩ := hsph i
    exact LocalHarmonicAnalysis.Jac.sph_cusp (hτ i).1.1 (hτ i).2 (x := y) hy y0
  have hz : ∀ i, ∃ z, AutomorphicRepresentationsGL.IsIsomorphicRep ((AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (β.B i) x.v)).tw z) (τ i) := fun i => by
    have : Nonempty (β.B i) := let ⟨a, ha⟩ := β.surj i; ⟨⟨a, ha⟩⟩
    exact (AutomorphicRepresentationsGL.Red.sph_sc (hτ i).1 (fun c ⟨b, hb⟩ => absurd ((hsub i).elim c b) hb.ne) (hsph i)).2
  choose z hz using hz
  have hS := (emb_triv hz hE).subquotient_of_embedding
  obtain rfl := borel_eq hsub
  exact ⟨fun a => (SymplecticTransfer.qv x.v : ℂ) ^ (-z a), hs, z, hS, fun a => rfl⟩

end S5CardP

theorem s5Card_holds : S5Card := by
  intro E _ n π v _ hs
  have hg : (π.loc v).Good := (LocalCoefficients.locF_holds E n π v).1.1
  obtain ⟨α, hα⟩ := S5CardP.heckeM_ex (x := WeilDeligneTheory.ptV E v) hg hs
  obtain ⟨β, -, e⟩ := Classical.epsilon_spec (p := fun t => ∃ β, AutomorphicRepresentationsGL.HeckeM (π.loc v) β ∧ t = AutomorphicRepresentationsGL.ms β) ⟨_, α, hα, rfl⟩
  unfold AutomorphicTensorProduct.sat
  rw [e]
  simp [AutomorphicRepresentationsGL.ms]

end ArtinAllFieldsProofs.EfAuto
