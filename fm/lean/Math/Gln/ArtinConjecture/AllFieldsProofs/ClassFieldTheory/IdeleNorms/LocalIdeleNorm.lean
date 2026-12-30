import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.LocalIdeleNormStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.SmoothPartNorm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.LocalIdeleNorm
open ArtinAllFieldsLemmas.KatzArtinCriticality (ev glue glue_apply cut cut_apply cut_self principalIdele₅ principalIdele_apply unit unit_val approach
  eventually_ne_zero tendsto_cut continuous_cls nm)
open ArtinAllFieldsLemmas.SmoothPartLocalNorm (finite_over tendsto_glue tendsto_norm)

variable {K : Type} [Field K] [NumberField K] {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K K₁]
  {Q : FinitePlaceType K₁} {w : FinitePlaceType K}

theorem main {S : Set (FinitePlaceType K)}
    {N : Gal K₁ (above K K₁ S) →ₜ* Gal K S} (hN : IsNorm K K₁ S N) (h : Over K K₁ Q w)
    {y₁ : (FiniteAdeles₆ K₁)ˣ} (hy₁ : ∀ Q', Q' ≠ Q → y₁.val Q' = 1) {y : (FiniteAdeles₆ K)ˣ}
    (hy : y.val w = locNorm K K₁ Q w (y₁.val Q)) (hy' : ∀ w', w' ≠ w → y.val w' = 1) :
    N (cls K₁ _ y₁) = cls K S y := by
  let P : Finset (FinitePlaceType K₁) := (finite_over (K₁ := K₁) w).toFinset
  have mP : ∀ Q', Q' ∈ P ↔ Over K K₁ Q' w := fun Q' => (finite_over w).mem_toFinset
  let z₁ : K₁ → (FiniteAdeles₆ K₁)ˣ := fun b => cut P (principalIdele₅ (unit b))
  let z : K₁ → (FiniteAdeles₆ K)ˣ := fun b => cut {w} (principalIdele₅ (nm (unit b)))
  have t₁ : Tendsto z₁ (approach y₁) (𝓝 y₁) := by
    have := tendsto_cut P y₁
    rwa [cut_self fun Q' hQ' => hy₁ Q' fun e => hQ' (e ▸ (mP Q).2 h)] at this
  have t : Tendsto z (approach y₁) (𝓝 y) := by
    rw [← cut_self (P := {w}) (y := y) fun v hv => hy' v (mt Finset.mem_singleton.2 hv)]
    let g₀ : ∀ v : FinitePlaceType K, (v.adicCompletion K)ˣ := fun v => if v = w then Units.map (ev v).toMonoidHom y else 1
    let g : K₁ → ∀ v : FinitePlaceType K, (v.adicCompletion K)ˣ := fun b v =>
      if v = w then Units.map (ev v).toMonoidHom (principalIdele₅ (nm (unit b))) else 1
    have r : ∀ b, glue {w} (g b) = z b := fun b => ArtinAllFieldsLemmas.KatzArtinCriticality.ext fun v => by
      rw [glue_apply, cut_apply]
      by_cases e : v = w <;> simp [g, e]; rfl
    have r₀ : glue {w} g₀ = cut {w} y := ArtinAllFieldsLemmas.KatzArtinCriticality.ext fun v => by
      rw [glue_apply, cut_apply]
      by_cases e : v = w <;> simp [g₀, e]; rfl
    rw [← r₀]
    refine (tendsto_glue {w} g g₀ fun v => ?_).congr r
    by_cases e : v = w
    · subst e
      simp only [g, g₀, if_true]
      show Tendsto (fun b => (principalIdele₅ (nm (unit b))).val v) _ (𝓝 (y.val v))
      rw [hy]
      refine (tendsto_norm h hy₁).congr' ((eventually_ne_zero y₁).mono fun b hb => ?_)
      show _ = (principalIdele₅ (nm (unit b))).val v
      rw [principalIdele_apply, nm, Units.coe_map, unit_val hb]
    · simp only [g, g₀, if_neg e]
      exact tendsto_const_nhds
  have clsEq (b : K₁) : N (cls K₁ _ (z₁ b)) = cls K S (z b) := by
    refine hN w (unit b) _ _ (fun Q' hQ' => ?_) (fun Q' hQ' => ?_) ?_ fun v hv => ?_
    · rw [cut_apply, if_pos ((mP Q').2 hQ')]; rfl
    · rw [cut_apply, if_neg (mt (mP Q').1 hQ')]
    · rw [cut_apply, if_pos (Finset.mem_singleton_self w)]; rfl
    · rw [cut_apply, if_neg (mt Finset.mem_singleton.1 hv)]
  have : IsClosed (clKer K S : Set (FiniteAdeles₆ K)ˣ) := Subgroup.isClosed_topologicalClosure _
  exact tendsto_nhds_unique
    ((((map_continuous N).comp (continuous_cls _)).tendsto _).comp t₁)
    ((((continuous_cls S).tendsto _).comp t).congr fun b => (clsEq b).symm)

end ArtinAllFieldsLemmas.LocalIdeleNorm

theorem ArtinAllFieldsProofs.Z.B.headNormLocal_holds : ArtinAllFieldsProofs.Z.B.HeadNormLocal := by
  unfold ArtinAllFieldsProofs.Z.B.HeadNormLocal
  intro K _ _ K₁ _ _ _ S N hN Q w h y₁ y hy₁ hy hy'
  exact ArtinAllFieldsLemmas.LocalIdeleNorm.main hN h hy₁ hy hy'
