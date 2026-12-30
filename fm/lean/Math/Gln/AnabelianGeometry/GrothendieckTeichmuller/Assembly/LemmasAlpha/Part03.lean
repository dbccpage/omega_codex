import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part02
noncomputable section
open Filter Topology Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
open PadicSections.GrothendieckTeichmullerTheory.X
variable {I : Type}
theorem exists_separating_real_of_lt [Finite I] (f : I → ℝ) (A : Set I) (h0 : ∀ i, 0 ≤ f i) (h : ∀ i ∈ A, ∀ k ∉ A, f i < f k) :
    ∃ r, (∀ i ∈ A, f i < r) ∧ ∀ k ∉ A, r < f k := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨-1, by simp, fun k _ => by linarith [h0 k]⟩
  obtain ⟨i, hi, hm⟩ := Set.exists_max_image A f A.toFinite hA
  obtain ⟨r, h1, h2⟩ := sep f (f i) Aᶜ (h i hi)
  exact ⟨r, fun j hj => (hm j hj).trans_lt h1, h2⟩
open Classical in
theorem rotate_inner_points_commute (l : BaseFacts) [Finite I] {Z : Type} [TopologicalSpace Z] (g : C(Z, PlaneConfiguration I)) (A : Set I)
    (h : ∀ z, ∀ i ∈ A, ∀ k ∉ A, ‖(g z).1 i‖ < ‖(g z).1 k‖) (z : Z) : ∃ γ : Path (g z) (g z), Turn A γ ∧
      ∀ p ∈ ProfiniteFundamentalGroup z, Commute (profinitePathMap (mk.comp g) p) (profinitePathMap mk (cls γ)) := by
  let F : C(unitInterval × Z, PlaneConfiguration I) := ⟨fun w => ⟨fun i => if i ∈ A then unitCirclePoint₂ w.1 * (g w.2).1 i else (g w.2).1 i,
    fun i j e => by
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp only [hi, hj, if_true, if_false] at e
      · exact (g w.2).2 (mul_left_cancel₀ (unitCirclePoint_ne_zero₂ _) e)
      · have := h w.2 i hi j hj
        rw [← e, norm_mul, norm_unitCirclePoint_eq_one₂, one_mul] at this; exact (lt_irrefl _ this).elim
      · have := h w.2 j hj i hi
        rw [e, norm_mul, norm_unitCirclePoint_eq_one₂, one_mul] at this; exact (lt_irrefl _ this).elim
      · exact (g w.2).2 e⟩, Continuous.subtype_mk (continuous_pi fun i => by
      have := (continuous_configuration_coord g i).comp (continuous_snd (X := unitInterval))
      split_ifs
      · exact Continuous.mul (by fun_prop) this
      · exact this) _⟩
  have h0 : ∀ y, F (0, y) = g y := fun y => Subtype.ext (funext fun i => by simp [F, circle_param_zero₂])
  have h1 : ∀ y, F (1, y) = g y := fun y => Subtype.ext (funext fun i => by simp [F, circle_param_one₂])
  let c : C(unitInterval, PlaneConfiguration I) := F.comp ⟨fun s => (s, z), by fun_prop⟩
  obtain ⟨r, r1, r2⟩ := exists_separating_real_of_lt (fun i => ‖(g z).1 i‖) A (fun _ => norm_nonneg _) (h z)
  refine ⟨⟨c, h0 z, h1 z⟩, ⟨0, r, by simpa using r1, by simpa using r2, fun s => ⟨fun i hi => ?_,
    fun i hi => ?_⟩⟩, fun p hp => ?_⟩
  · simp [c, F, hi, unitCirclePoint₂]
  · simp [c, F, hi]
  · rw [cls_eq _ c fun _ => rfl, profinitePathMap_comp]
    exact Commute.map (hty l.ta.homotopy_holds F g h0 h1 c c (fun _ => rfl) (fun _ => rfl) (mem_Pi.1 hp)) (profinitePathMap mk)
theorem clusterTwist_unique_of_commute (l : BaseFacts) [Finite I] [Nontrivial I] {a : M (Option I)} {τ x x'} (h : IsPositiveMultiTwistPower a {none}ᶜ τ)
    (hx : IsClusterTwist {none}ᶜ a x) (hx' : IsClusterTwist {none}ᶜ a x') (c : Commute x τ) (c' : Commute x' τ) : x' = x := by
  have cu := l.p3.cu _ a none none (by simp)
  obtain ⟨t, ht, H⟩ := cu.2 τ h
  obtain ⟨i, j, ne⟩ := exists_pair_ne I
  obtain ⟨⟨w, hw⟩, W⟩ := l.p3.wd.2 _ (some i) (some j) none (some i) (by simpa) (by simp)
  have : ∀ y, IsClusterTwist {none}ᶜ a y → Commute y τ → y = t := fun y hy cy => by
    have z := l.p1.zp _ ProfiniteInt₃ t
    obtain ⟨m, rfl⟩ := z.2.2.2.2.2.2.2.1.ge ((H y (cu.1 y hy).1).1 cy.symm)
    have e1 := (W w hw).2 _ a _ hy
    have e2 := (W w hw).2 _ a _ ht
    have : cnt [({none}ᶜ : Set (Option I))] 1 (some i) (some j) - cnt [({none}ᶜ : Set (Option I))] 1 none (some i) = 1 := by
      simp [cnt]
    rw [this] at e1
    rw [show cuspCondition₂ (none : Option I) none = {none}ᶜ from rfl, this] at e2
    rw [(z.2.2.1 w m).1, e2, l.p1.zh.2.2.1] at e1
    rw [e1, z.1, zpow_one]
  rw [this x hx c, this x' hx' c']
theorem cen_mv {a a' : M I} {τ T q} (hq : q ∈ P a a') (h : Cen a τ T) :
    Cen a' (q * τ * q⁻¹) (q * T * q⁻¹) := fun c hc e => by
  have := h _ (pi_mv' hc hq) (by simpa [mul_assoc] using commute_inv_conj e q)
  simpa [mul_assoc] using this.conj q
theorem ev_far {p : ℂ → Prop} (h : ∀ᶠ t in Bornology.cobounded ℂ, p t) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ t, ρ⁻¹ / 2 ≤ ‖t‖ → p t := by
  rw [← comap_norm_atTop, eventually_comap, eventually_atTop] at h
  obtain ⟨R, hR⟩ := h
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually_ge_atTop (2 * R)] with ρ hρ t ht
  exact hR _ (by linarith) t rfl
theorem inS {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (ι : K →+* ℂ) (t p : ℂ) :
    (∀ g ∈ D.SurfaceFormSet, fv ι g (t, p) ≠ 0) ↔ (∀ x ∈ D.S, t ≠ ι x) ∧ (∀ g ∈ D.Gr, p ≠ g.eval₂ ι t) ∧
      ∀ l ∈ D.Pl, t * p ≠ ι l.1 * p + l.2.eval₂ ι t := by
  simp only [ClosedPlaneData.SurfaceFormSet, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, and_assoc, Subtype.forall]
  refine and_congr (forall₂_congr fun x _ => ?_) (and_congr (forall₂_congr fun x _ => ?_)
    (forall₂_congr fun x _ => ?_)) <;> simp [fv, ClosedPlaneData.g0, ClosedPlaneData.g1, ClosedPlaneData.g2] <;> apply not_congr <;>
    constructor <;> intro h <;> linear_combination h
end PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
