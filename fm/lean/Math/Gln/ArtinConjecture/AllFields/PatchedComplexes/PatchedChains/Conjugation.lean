import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Conjugation.Main
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Conjugation.LimitField
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.WittVectors
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit ideleMap gal)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

open scoped Zeta.ZetaKatzMeasure in
theorem KroneckerClassFamily.Std.keepsKer (s : κ.Std) {m} (σ : F.StageField m ≃ₐ[s.E₀] F.StageField m) (R : Type) [CommRing R] [Algebra W R] [Algebra ℤ_[p] R] [IsScalarTower ℤ_[p] W R] (N) :
    ∃ w : Wˣ, ArtinAllFields.Cx.StageConjugation.KeepsKer (F.side m) σ (κ.ker F R N m) (algebraMap W R w) := by
  refine ⟨(s.e.toRingHom.toMonoidHom.comp s.χ).toHomUnits (SphereSpectrum.galoisMatrix (s.basis F m) (Fin N × Fin N) σ).det,
    ArtinAllFields.Cx.StageConjugation.keepsKer σ (s.basis F m) ((Kron.RestrictionOfScalars.mapKron s.κ₀ ((algebraMap W R).comp s.e.toRingHom)).cocycle _) (s.side F m) (fun a => ?_)
      (by simp only [Fintype.card_prod, Fintype.card_fin]; ring) fun t U => congrArg (algebraMap W R) ((s.eq F m _ _ _).trans (congrArg s.e (s.res F m _ _ _)))⟩
  rw [ArtinAllFields.Cx.EpsilonCharacter.val_eps, IsScalarTower.algebraMap_apply ℤ_[p] W R, padicIntHom_unique (algebraMap ℤ_[p] W), ← padicIntHom_unique (s.e.toRingHom.comp (algebraMap ℤ_[p] _))]
  exact congrArg (fun x => algebraMap W R (s.e x)) ((DFunLike.congr_fun (Zeta.ZetaKatzMeasure.eps_norm s.quad (s.side F m)) a).trans (ArtinAllFields.Cx.EpsilonCharacter.val_eps (p := p) (R := Z.K.Witt p) (F.side m).P (princ a)))

theorem Approx.conj {l : S.LevelClassGroup → Iwasawa (OO W) Γ} {la} (A : Approx l la) {g : 𝔾 p} {h : ∀ a, g * a * g⁻¹ ∈ F.G ↔ a ∈ F.G} {G : ℕ → Type} [∀ m, Group (G m)]
    [∀ m, MulSemiringAction (G m) (F.StageField m)] {σ : ∀ m, G m} (k : ArtinAllFields.Cx.StageConjugation.Stages S h σ) (hS : ∀ w : Place p, g • w ∈ S ↔ w ∈ S) :
    Approx (T := S) (l ∘ Cl.conj g (fun a => (h a).2) fun w => (hS w).1) fun i => la i ∘ ideleMap (gal (F.StageField i.2) (σ i.2)) := by
  have t (x : ∀ i, StageIdeles F i) : Tendsto (fun j => S.recCl fun m => x (j, m)) NatHyperfilter (nhds (limCl S x)) :=
    tendsto_nhds_limUnder ⟨_, (NatHyperfilter.map fun j => S.recCl fun m => x (j, m)).le_nhds_lim⟩
  refine ⟨fun i => ArtinAllFields.Cx.IsClassFn.comp_ideleMap _ _ (by rw [(k.keeps i.2).stable]; exact A.cls i), fun x =>
    (A.lim fun i => ideleMap (gal (F.StageField i.2) (σ i.2)) (x i)).trans (congrArg l (tendsto_nhds_unique (t _) ?_))⟩
  simp only [k.recCl hS]
  exact ((ContinuousMonoidHom.continuous_toFun _).tendsto _).comp (t x)

set_option maxHeartbeats 400000 in
theorem real_conj (s : κ.Std) (δ : S.Tor (n + 1) →ₜ* Γ) (e) : (real κ).Conj δ e := by
  intro g hg h hS
  obtain ⟨σ, k⟩ := ArtinAllFields.Cx.StageConjugation.exists_stages h hS hg s.ι (fun g => (s.range g).1) (s.toQb F)
  choose w hw using fun i : StageIndex₂ => s.keepsKer κ (σ i.2) (StageRing W Γ i.1) (n + 1)
  generalize hδ : δ.comp (torMap (n + 1) (S.levelConjugationHom S g fun a => (h a).2)) = δ'
  have ch : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ a x, chr W δ i a (ideleMap (gal (F.StageField i.2) (σ i.2)) x) = chr W δ' i a x :=
    StageUltrafilter₃.of_forall fun j => eventually_all.2 fun a => los fun x => by
      filter_upwards [(isCharacter_toFiniteTorus S j).lim x, (isCharacter_toFiniteTorus S j).lim fun m => ideleMap (gal (F.StageField m) (σ m)) (x m)] with m u v
      simp only [chr, MonoidHom.comp_apply]
      rw [u, v, k.recH, ← hδ]
      exact congrArg (fun t => StageRing.of W (δ t : Qt Γ j)) (torMap_emb ..).symm
  obtain ⟨f, q, eq, ev⟩ := (isLim W Γ).equiv (X := stY W δ' (S.ends e _)) (Y := stY W δ (S.ends e _))
    (P := fun i f => ∃ u : ℤˣ, (∀ la, IsClassFn (S.st i.2) la →
        Inter ⊥ 0 (mat f) (ordinaryZetaOperator _ _ _ _ (S.st i.2) (κ.ker F _ _ i.2) (la ∘ ideleMap (gal (F.StageField i.2) (σ i.2))))
          ((algebraMap W (StageRing W Γ i.1) (w i) * (u : ℤ)) • ordinaryZetaOperator _ _ _ _ (S.st i.2) (κ.ker F _ _ i.2) la)) ∧
      ∀ v ∉ S.st i.2, ∀ a, Inter ⊥ 0 (mat f) (ordinaryHeckeOperator _ _ _ _ (ArtinAllFields.Cx.below (gal (F.StageField i.2) (σ i.2)) v) a) (ordinaryHeckeOperator _ _ _ _ v a)) (by
    refine ch.mp (StageUltrafilter₃.of_forall fun j => (agree_ends S (n + 1) e).mono fun m ag c => ?_)
    exact (ArtinAllFields.Cx.StageConjugation.Takes.mk (k.keeps m) c).equiv _ _ (S.isLev_st m) StageRing.nil (κ.zetaKernel_eq_ker (F := F) (Γ := Γ) (j, m) ▸ Zeta.RankOneMeasure.kernel_cocycle _ _) (hw (j, m))
      (sys_congr (fun _ _ => rfl) ag) (sys_congr (fun _ _ => rfl) ag) _ _)
  obtain ⟨u, ev⟩ := Filter.skolem.1 ev
  obtain ⟨o, ho⟩ := (Pi.isUnit_iff.2 fun i => (w i).isUnit.mul ((u i).isUnit.map (Int.castRingHom W))).map (ultraLimitHom W)
  have L := (lim_algebraMap (Γ := Γ) _).trans (congrArg _ ho.symm)
  simp only [map_mul, eq_intCast, map_intCast] at L
  refine ⟨q, o, fun l hl => ?_, fun v hv a => ?_⟩
  · have A := approx_spec hl
    have I := (isLim W Γ).inter (𝔟 := ⊥) into_bot (ev.mono fun i z => z.1 _ (A.cls i))
    rw [patchedGradedMap_mat, ← eq, patchedMap_smul, L] at I
    rw [(A.conj k hS).Z_eq κ le_rfl δ']; exact I
  · change Inter ⊥ 0 (mat q.hom) (patchedMap (lim W Γ) (stT W δ' _ _ a)) (patchedMap (lim W Γ) (stT W δ _ _ a))
    rw [eq, ← patchedGradedMap_mat]
    refine (isLim W Γ).inter into_bot (ev.mp (StageUltrafilter₃.of_forall fun j => ?_))
    filter_upwards [k.prime v, S.mem_st (F.prime (g • v))] with m x y z
    have := z.2 ((F.prime (g • v)).st m) (by rwa [y, S.prime_mem_primes, hS]) a
    rwa [x] at this

end ArtinAllFields.Pat
