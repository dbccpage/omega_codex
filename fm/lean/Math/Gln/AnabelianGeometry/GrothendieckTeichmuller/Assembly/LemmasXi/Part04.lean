import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.Z
open Polynomial Filter Topology PadicSections.GrothendieckTeichmullerTheory.X

section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (ι : K →+* ℂ)
def zf (j : Option D.Pl) : SurfaceForm₂ K := j.elim (om K d) fun l => D.g2 none - D.g2 (some l)
def BoxRegion : Set (ℂ × ℂ) := {z | (∀ x ∈ D.S, z.1 ≠ ι x) ∧
  (∀ g ∈ D.Gr, g ≠ X ^ d → ‖z.2 - z.1 ^ d‖ < ‖g.eval₂ ι z.1 - z.1 ^ d‖) ∧
  ∀ i j, i ≠ j → fv ι (zf D i) z ≠ 0 ∨ fv ι (zf D j) z ≠ 0}

theorem isOpen_boxRegion : IsOpen (BoxRegion D ι) := by
  simp only [BoxRegion, Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_biInter_finset fun x _ => isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_biInter_finset fun g _ => isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) ?_).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        (isOpen_ne_fun (continuous_fv₂ ι _) continuous_const).union (isOpen_ne_fun (continuous_fv₂ ι _) continuous_const)))
  exact (((continuous_polynomial_eval2_complex ι g).comp continuous_fst).sub (by fun_prop)).norm

theorem exists_eq_zf_of_mem_boxRegion {z} (hz : z ∈ BoxRegion D ι) {g} (hg : g ∈ D.SurfaceFormSet) (e : fv ι g z = 0) : ∃ j, g = zf D j := by
  rcases hg with (⟨x, rfl⟩ | ⟨h, rfl⟩) | ⟨l, rfl⟩
  · rw [fv_g0_sub, sub_eq_zero] at e; exact (hz.1 _ x.2 e).elim
  · by_cases hh : h.1 = X ^ d
    · exact ⟨none, (g1_sub_eq_om_iff D h).2 hh⟩
    · rw [fv_g1_sub, sub_eq_zero] at e
      exact absurd (hz.2.1 _ h.2 hh) (by rw [e]; exact lt_irrefl _)
  · exact ⟨some l, rfl⟩

theorem zf_mem_Fo (j) : zf D j ∈ D.SurfaceFormSet := by
  cases j with
  | none => exact Or.inl (Or.inr ⟨⟨_, D.mem.2.2.1⟩, (g1_sub_eq_om_iff D _).2 rfl⟩)
  | some l => exact Or.inr ⟨l, rfl⟩

theorem exists_hom_extending_on_loops (km : FunctorExtendsOverGraphs) {A : Type} [Group A] (k : PathGroupoidUniversalGroup (TubeAboutPowerCurve D ι) →* A) {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hs : U ⊆ BoxRegion D ι) (hk : ∀ j t c (r : ℝ), DiscMeetsSingleCurve D ι (zf D j) t c r →
      (∀ p ∈ Metric.closedBall c r, (t, p) ∈ U) → ∀ (w : TubeAboutPowerCurve D ι) (γ : Path w w),
      (∀ s, (γ s).1.1 = (t, c + r * unitCirclePoint₂ s)) → k (discretePathClass γ) = 1) :
    ∃ k' : PathGroupoidUniversalGroup U →* A, ∀ x (γ : Path x x) y (δ : Path y y), (∀ s, (δ s).1 = (γ s).1.1) →
      k' (discretePathClass δ) = k (discretePathClass γ) := by
  let α : Option D.Pl → ℂ[X] := fun j => j.elim 1 fun l => X - C (ι l.1.1)
  let β : Option D.Pl → ℂ[X] := fun j => j.elim (-X ^ d) fun l => -l.1.2.map ι
  have hF : ∀ j z, (α j).eval z.1 * z.2 + (β j).eval z.1 = fv ι (zf D j) z := by
    rintro (_ | l) z
    · simp [α, β, zf, fv_om_eq_sub_pow, sub_eq_add_neg]
    · change _ = fv ι (D.g2 none - D.g2 (some l)) z
      rw [fv_g2_sub]; simp [α, β, eval_map, sub_eq_add_neg]
  let W : Set U := {z | ∀ j, fv ι (zf D j) z.1 ≠ 0}
  let i : C(W, TubeAboutPowerCurve D ι) := ⟨fun z => ⟨⟨z.1.1, fun g hg e => by
    obtain ⟨j, rfl⟩ := exists_eq_zf_of_mem_boxRegion D ι (hs z.1.2) hg e; exact z.2 j e⟩, (hs z.1.2).2.1⟩, by fun_prop⟩
  obtain ⟨k', hk'⟩ := km _ A U α β W (k.comp (umap i)) hU (by
      rintro z hz (_ | l)
      · simp [α]
      · simpa [α, sub_eq_zero] using (hs hz).1 _ (D.sl _ l.2).1)
    (fun z => by simp only [hF]; rfl)
    (fun z hz a ha b hb => by
      by_contra n
      exact ((hs hz).2.2 a b n).elim (fun h => h ((hF _ _).symm.trans ha)) fun h => h ((hF _ _).symm.trans hb))
    fun z hz => by
      obtain ⟨j, hj⟩ := not_forall.1 hz
      replace hj := not_not.1 hj
      have ev : ∀ᶠ v in 𝓝 z.1, v ∈ U ∧ ∀ g ∈ D.SurfaceFormSet, g ≠ zf D j → fv ι g v ≠ 0 :=
        (hU.eventually_mem z.2).and ((eventually_all_finite (finite_Fo D)).2 fun g hg =>
          eventually_all.2 fun hn => (continuous_fv₂ ι g).continuousAt.eventually_ne fun e => by
            obtain ⟨j', rfl⟩ := exists_eq_zf_of_mem_boxRegion D ι (hs z.2) hg e
            exact ((hs z.2).2.2 j' j fun h => hn (h ▸ rfl)).elim (fun h => h e) fun h => h hj)
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 ev
      filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ w γ hγ
      have hb' : ∀ p ∈ Metric.closedBall z.1.2 ρ, _ := fun p hp => hb (y := (z.1.1, p)) (by
        rw [Prod.dist_eq, dist_self]; exact max_lt hr (lt_of_le_of_lt hp hρ.2))
      rw [MonoidHom.comp_apply, discretePathMap_discretePathClass_eq_map]
      exact hk j z.1.1 z.1.2 ρ ⟨hρ.1, hj, fun g hg hn p hp => (hb' p hp).2 g hg hn⟩
        (fun p hp => (hb' p hp).1) _ _ hγ
  refine ⟨k', fun x γ y δ h => ?_⟩
  have hw : ∀ s, δ s ∈ W := fun s j => h s ▸ (γ s).1.2 _ (zf_mem_Fo D j)
  let η : Path (⟨_, hw 0⟩ : W) ⟨_, hw 1⟩ := ⟨⟨fun s => ⟨_, hw s⟩, by fun_prop⟩, rfl, rfl⟩
  rw [← discretePathMap_discretePathClass_of_apply_eq (T.sv W) η δ fun _ => rfl, ← MonoidHom.comp_apply, hk', MonoidHom.comp_apply,
    discretePathMap_discretePathClass_of_apply_eq i η γ fun s => Subtype.ext (Subtype.ext (h s))]

theorem map_ucls_eq_of_free_homotopy (fh : FreelyHomotopicConjugate) {Y A : Type} [TopologicalSpace Y] [CommGroup A] (k : PathGroupoidUniversalGroup Y →* A)
    (F : C(unitInterval × unitInterval, Y)) {x y : Y} (γ : Path x x) (δ : Path y y)
    (h : ∀ r, F (r, 0) = F (r, 1)) (h' : ∀ s, γ s = F (0, s) ∧ δ s = F (1, s)) :
    k (discretePathClass γ) = k (discretePathClass δ) := isConj_iff_eq.1 (k.map_isConj (fh Y F x y γ δ h h'))

variable {D ι} {y : K × K} {a : SurfaceSideData D ι y} {θ : ℝ} (n : TubeData a θ)
theorem exists_loop_of_Lo {u p} (h : n.Lo u u p p) : ∃ (z : TubeAboutPowerCurve D ι) (γ : Path z z), (∀ s, (γ s).1.1 = u s) ∧
    ∃ π ∈ P n.b z, p = n.ψ (π⁻¹ * cls γ * π) := by
  obtain ⟨h0, -, -, γ, δ, h1, π, hπ, e, -⟩ := h
  refine ⟨γ 0, ⟨γ, rfl, Subtype.ext (Subtype.ext ?_)⟩, fun s => (h1 s).1, π, hπ, ?_⟩
  · exact (h1 1).1.trans (h0.symm.trans (h1 0).1.symm)
  · rw [e, xa_cls]
theorem Lo_psi_conj_cls {u : ℝ → ℂ × ℂ} {z : TubeAboutPowerCurve D ι} (γ : Path z z) (h : ∀ s, (γ s).1.1 = u s) {π}
    (hπ : π ∈ P n.b z) : n.Lo u u (n.ψ (π⁻¹ * cls γ * π)) (n.ψ (π⁻¹ * cls γ * π)) := by
  have h0 : u 0 = u 1 := (h 0).symm.trans ((by rw [γ.source, γ.target]) : _ = (γ 1).1.1) |>.trans (h 1)
  exact ⟨h0, h0, rfl, γ.toContinuousMap, γ.toContinuousMap, fun s => ⟨h s, h s⟩, π,
    by simpa using hπ, by rw [xa_cls], by rw [xa_cls]⟩
theorem hm_eq_of_cj {G : Type} [Group G] [TopologicalSpace G] {N : ℕ} {H : Subgroup G} {χ : G → ProfiniteLoopLemmas.MultiplicativeZMod N}
    (h : ProfiniteLoopLemmas.IsContinuousHomOn₂ H χ) {g m : G} (hm : m ∈ H) (c : ProfiniteLoopLemmas.IsConjugateIn H g m) : χ g = χ m := by
  obtain ⟨u, hu, rfl⟩ := c
  have := h.1 _ (mul_mem (mul_mem hu hm) (inv_mem hu)) u hu
  rw [inv_mul_cancel_right, h.1 u hu m hm, mul_comm] at this
  exact (mul_right_cancel this).symm
end

end PadicSections.GrothendieckTeichmullerTheory.Z
