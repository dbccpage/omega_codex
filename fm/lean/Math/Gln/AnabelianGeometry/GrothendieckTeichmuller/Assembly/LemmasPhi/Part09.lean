import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part05
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.X
open PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K} {a : SurfaceSideData D ι y} {θ : ℝ}
theorem Lo_conj₃ (n : TubeData a θ) {u v p q r} (h : n.Lo u v p q) (hr : r ∈ ProfiniteFundamentalGroup n.b) :
    n.Lo u v ((n.ψ r)⁻¹ * p * n.ψ r) ((n.ψ r)⁻¹ * q * n.ψ r) := by
  obtain ⟨h1, h2, h3, γ, δ, h4, π, hπ, rfl, rfl⟩ := h
  refine ⟨h1, h2, h3, γ, δ, h4, π * r, P.mul hπ (mem_Pi.1 hr), ?_, ?_⟩ <;>
  · simp only [TubeData.ψ, map_mul, map_inv]; group
theorem isClusterTwist_pair_of_fst_circle (hB : Base) {ρ : ℝ} (h0 : 0 < ρ) (j : D.S) (hs : ∀ i ≠ j, ρ < ‖ι i.1 - ι j.1‖) {u v : ℝ → ℂ × ℂ} {p q}
    (hu : ∀ s, (u s).1 = ι j.1 + ρ * unitCirclePoint₂ s) (h : a.IsBasedLoopPair u v p q) : IsClusterTwist {none, some j} (a.f0 a.b) (a.Φ p).1 := by
  obtain ⟨γ, _, hγ, π, hπ, rfl, -⟩ := h
  obtain ⟨b, hb, hb'⟩ := a.rep.1 (γ 0)
  have k : ∀ s : unitInterval, (fun i => fv ι (D.g0 i) (γ s).1) =
      DoubledPoint j (cf ι (Function.Embedding.subtype (· ∈ D.S))).1 (unitCirclePoint₂ s * ρ) := fun s => by
    ext (_ | i) <;> simp [fv, ClosedPlaneData.g0, DoubledPoint, (hγ s).1, hu, cf, mul_comm]
  have r := isClusterTwist_doubledPoint hB j (cf ι (Function.Embedding.subtype (· ∈ D.S))) (ρ : ℂ) (by exact_mod_cast h0.ne')
    (fun i h => by simpa [abs_of_pos h0, cf] using hs i h) b (by simpa [circle_param_zero₂] using hb.trans (k 0))
    (cv_profinitePathMap_clc a.rep.1 γ _ k)
  show IsClusterTwist _ _ (profinitePathMap a.f0 _)
  rw [map_mul, map_mul, map_inv]
  exact isT_mv' (hb' ▸ r) (P.map _ hπ)
end
theorem k8_holds₂ : K8 := fun L b0 b4 b7 K _ ι d f h1 h2 h3 h4 h5 D y a ty => by
  have l := L.lib
  have := (L.th K ι d f h1 h2 h3 h4 h5 D y a).1
  obtain ⟨x, x1, x2, x3⟩ := f1_basis l (a.f0 a.b)
  have sm : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j i : D.S, i ≠ j → ρ < ‖ι i.1 - ι j.1‖ :=
    eventually_all.2 fun j => eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h =>
      (eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 fun e => h (Subtype.ext (ι.injective e))))).filter_mono nhdsWithin_le_nhds
  filter_upwards [b7 K ι d f h1 h2 h3 h4 h5 D y a ty] with θ hθ
  filter_upwards [hθ, sm, self_mem_nhdsWithin] with ρ hρ hs h0 n
  have key : ∀ o : Option D.S, ∃ p q, n.IsSurfaceCuspPair ρ (o.map Subtype.val) p q ∧ ∀ j, o = some j → (a.Φ p).1 = x j := fun o => by
    obtain ⟨p, q, h⟩ := (hρ n o).1
    cases o with
    | none => exact ⟨p, q, h, fun _ e => by cases e⟩
    | some j =>
      have t := isClusterTwist_pair_of_fst_circle l.b h0 j (hs j) (fun s => rfl)
        (((b0 K ι d f h1 h2 h3 h4 h5 D y a ty).2.2 θ n).2.2.2.1 _ _ _ _ h).1
      obtain ⟨c, hc, e⟩ := ((l.p3.cu _ (a.f0 a.b) none (some (some j)) (by simp)).1 _ (x1 j)).2.1 _ t
      rw [← kr_some_eq_pu_none l] at hc
      obtain ⟨r, hr, -, er⟩ := (b4 K ι d f h1 h2 h3 h4 h5 D y a ty θ n).1 c hc
      refine ⟨_, _, Lo_conj₃ n h hr, fun _ e' => ?_⟩
      cases e'
      rw [map_mul, map_mul, map_inv, Prod.fst_mul, Prod.fst_mul, Prod.fst_inv, er, e]; group
  choose p q hp hx using key
  refine ⟨p, q, hp, ?_⟩
  rw [funext fun j => hx (some j) j rfl, SurfaceSideData.BaseSubgroup, ← x3]
  exact f1_fr l x x2
end PadicSections.GrothendieckTeichmullerTheory.X
