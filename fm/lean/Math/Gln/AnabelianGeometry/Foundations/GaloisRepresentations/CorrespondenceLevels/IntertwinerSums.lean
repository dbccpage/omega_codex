import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Levels
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (PicardTorsionBasis)

theorem mq_comm_of_mt_comm {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)
    (f g : Pic Ω F →+ Pic Ω F) (h : T.mt f * T.mt g = T.mt g * T.mt f) : mq T f * mq T g = mq T g * mq T f := by
  set Mf := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (M *ᵥ v) with hMf
  set Mg := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, g (T.b v) = T.b (M *ᵥ v) with hMg
  have hf : T.mt f = Mf.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  have hg : T.mt g = Mg.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  have hinj : Function.Injective (fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => M.map (algebraMap ℚ_[l] ℂ_[l])) :=
    Matrix.map_injective (algebraMap ℚ_[l] ℂ_[l]).injective
  have hc : Mf * Mg = Mg * Mf := hinj (by
    simp only [Matrix.map_mul]
    rw [← hf, ← hg]; exact h)
  have := congrArg (Matrix.toLinAlgEquiv' (R := ℚ_[l]) (n := Fin T.w)) hc
  rw [map_mul, map_mul] at this
  exact this

theorem LtL_Cm_g {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)
    (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l])
    (g : Option (Au l) → Module.End ℚ_[l] (Vp T a θ)) (hRs : IsActionFamily T k τ a θ g) (σ : Au l) (hσ : IsIsometryFixingField k σ)
    (hcm : T.m (τ σ) * T.mt a = T.mt a * T.m (τ σ)) : Commute (g none) (g (some σ)) := by
  have hmq := mq_comm_of_mt_comm T _ _ hcm
  show g none * g (some σ) = g (some σ) * g none
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, (hRs _).1, (hRs _).2 σ hσ, (hRs _).2 σ hσ, (hRs _).1]
  exact (LinearMap.congr_fun hmq v.1).symm

theorem smul_sum_aeval_intertwines {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (gn : Module.End K V) (hn : Module.End K W) (N : ℕ) {m : ℕ} (ψ : Fin m → V →ₗ[K] W)
    (c : Fin m → K[X]) (h1 : ∀ i, N • (ψ i ∘ₗ gn) = hn ∘ₗ ψ i) :
    N • ((∑ q, ψ q ∘ₗ aeval gn (c q)) ∘ₗ gn) = hn ∘ₗ (∑ q, ψ q ∘ₗ aeval gn (c q)) := by
  have cn : ∀ p : K[X], Commute gn (aeval gn p) := fun p => by
    rw [aeval_eq_sum_range]
    exact Commute.sum_right _ _ _ fun i _ => ((Commute.refl gn).pow_right i).smul_right _
  have sc : ∀ (f : Fin m → V →ₗ[K] W) (h : Module.End K V), (∑ q, f q) ∘ₗ h = ∑ q, f q ∘ₗ h :=
    fun f h => LinearMap.ext fun v => by simp [LinearMap.sum_apply]
  have cs' : ∀ (f : Fin m → V →ₗ[K] W) (h : Module.End K W), h ∘ₗ (∑ q, f q) = ∑ q, h ∘ₗ f q :=
    fun f h => LinearMap.ext fun v => by simp [LinearMap.sum_apply]
  rw [sc, cs', Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : aeval gn (c q) ∘ₗ gn = gn ∘ₗ aeval gn (c q) := (cn (c q)).eq.symm
  calc N • ((ψ q ∘ₗ aeval gn (c q)) ∘ₗ gn) = N • (ψ q ∘ₗ (aeval gn (c q) ∘ₗ gn)) := rfl
    _ = N • (ψ q ∘ₗ (gn ∘ₗ aeval gn (c q))) := by rw [e]
    _ = (N • (ψ q ∘ₗ gn)) ∘ₗ aeval gn (c q) := by rw [LinearMap.smul_comp]; rfl
    _ = hn ∘ₗ (ψ q ∘ₗ aeval gn (c q)) := by rw [h1 q]; rfl

theorem sum_aeval_intertwines_of_commute {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (gn gs : Module.End K V) (hs : Module.End K W) {m : ℕ} (ψ : Fin m → V →ₗ[K] W)
    (c : Fin m → K[X]) (hc : Commute gn gs) (h2 : ∀ i, ψ i ∘ₗ gs = hs ∘ₗ ψ i) :
    (∑ q, ψ q ∘ₗ aeval gn (c q)) ∘ₗ gs = hs ∘ₗ (∑ q, ψ q ∘ₗ aeval gn (c q)) := by
  have cs : ∀ p : K[X], Commute gs (aeval gn p) := fun p => by
    rw [aeval_eq_sum_range]
    exact Commute.sum_right _ _ _ fun i _ => (hc.symm.pow_right i).smul_right _
  have sc : ∀ (f : Fin m → V →ₗ[K] W) (h : Module.End K V), (∑ q, f q) ∘ₗ h = ∑ q, f q ∘ₗ h :=
    fun f h => LinearMap.ext fun v => by simp [LinearMap.sum_apply]
  have cs' : ∀ (f : Fin m → V →ₗ[K] W) (h : Module.End K W), h ∘ₗ (∑ q, f q) = ∑ q, h ∘ₗ f q :=
    fun f h => LinearMap.ext fun v => by simp [LinearMap.sum_apply]
  rw [sc, cs']
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : aeval gn (c q) ∘ₗ gs = gs ∘ₗ aeval gn (c q) := (cs (c q)).eq.symm
  calc (ψ q ∘ₗ aeval gn (c q)) ∘ₗ gs = ψ q ∘ₗ (aeval gn (c q) ∘ₗ gs) := rfl
    _ = ψ q ∘ₗ (gs ∘ₗ aeval gn (c q)) := by rw [e]
    _ = (ψ q ∘ₗ gs) ∘ₗ aeval gn (c q) := rfl
    _ = hs ∘ₗ (ψ q ∘ₗ aeval gn (c q)) := by rw [h2 q]; rfl

end PadicSections.G.LocalCurveModels
