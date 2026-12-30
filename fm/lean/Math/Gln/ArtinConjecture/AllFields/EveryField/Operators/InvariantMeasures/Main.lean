import Gln.ArtinConjecture.AllFields.EveryField.Operators.InvariantMeasures.OverconvergentCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Operators.InvariantMeasures.FarValues
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.InvariantMeasures₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]

open scoped Weak in
theorem meas_shell [Algebra (Z2 p) Λ] {G' Λ' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} {S' : Vec.Site K E'} [CommRing Λ']
    [IsLocalRing Λ'] [IsNoetherianRing Λ'] [IsAdicComplete (maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] {φ : G →ₜ* G'} (hφ : E.IsHom E' φ)
    (j : Λ →+* Λ') [IsLocalHom j] (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S.π z) = S'.π z) (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z)
    {U : Set (GL (Fin N) K)} {r : ℝ} (hU : ∀ g ∈ U, ‖g.det.val‖ = r) : ∃ u, ∀ α, meas F s S' Λ' α U = u * Edge.map hφ j (meas F s S Λ α U) := by
  obtain ⟨g, W, rfl, hW⟩ : ∃ g W, LocalMeasure.pre g 1 W = U ∧ ∀ x ∈ W, ‖x.det.val‖ = 1 := by
    obtain rfl | ⟨g, m⟩ := U.eq_empty_or_nonempty
    · exact ⟨1, ∅, rfl, by simp⟩
    refine ⟨g⁻¹, (g * ·) ⁻¹' U, by ext; simp [LocalMeasure.pre], fun x k => (mul_eq_left₀ (norm_ne_zero_iff.2 g.det.ne_zero)).1 ?_⟩
    rw [← norm_mul, ← Units.val_mul, ← map_mul, hU _ k, hU _ m]
  have e := meas_map F s S Λ S' hφ j hS hj fun x m => hS _ (hW x m)
  have sm (a : Λ) (x : E.𝔸 Λ) : Edge.map hφ j (a • x) = j a • Edge.map hφ j x := by simp [CoefficientExtension₂.smul_eq]
  refine ⟨(E'.univ Λ' (S'.π (g * 1).det)⁻¹)⁻¹.val * Edge.map hφ j (E.univ Λ (S.π (g * 1).det)⁻¹), fun α => ?_⟩
  have := (LocalMeasure.hasSum_meas F s S Λ g 1 W α).map _ (Weak.continuous_map hφ j)
  simp only [comp_def, sm, hj, e, (Edge.map hφ j).map_mul] at this
  rw [mul_assoc, this.unique (LocalMeasure.hasSum_meas F s S' Λ' g 1 W α), Units.inv_mul_cancel_left]

variable (a b) in
def terms : Set (Pole p (F.Idx (a + b)) → ℂ_[p]) := {t | ∃ t', IsTerm (a := a) (b := b) F s t t'}

theorem null_of_term : ∀ t ∈ terms F s a b, Tendsto t cofinite (𝓝 0) := by
  rintro _ ⟨_, T, -, -, -, -, -, rfl, -⟩; exact ArtinSoluble.C.Rec.M.tendsto _

theorem far_mem (hS : S.IsUniv) {U : Set (GL (Fin (a + b)) K)} (t : Kron.IsTest .univ U) (inv : RadInv (· ∈ U)) :
    ∃ δ : Chars G ℂ_[p], ∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop, ∀ ζ,
      (fun α => E.val (Witt p).subtype (meas F s S (Witt p) α U) (E.θ ζ n * (δ * ξ))) ∈ hull (terms F s a b) := by
  obtain ⟨w, h⟩ := val_mem F s hS t inv
  refine (hS.exists_character_weights_eq w).imp fun δ hδ ξ k => ((S.far_of 1 (by simpa using hS.ℓ_π) h).frequently (δ * ξ)).mono fun n h ζ => ?_
  obtain ⟨η, e⟩ := exists_unit_roots 𝔈 ζ
  exact (Submodule.span_le (p := hull (terms F s a b))).2 (fun x m => ⟨null_of_term F s x m, fun _ _ _ k => k x m⟩)
    (h.2 ζ η e _ (hδ ξ k ζ n).1 (fun _ _ => rfl) (hδ ξ k ζ n).2)

variable [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A]

theorem bd_mem {ι : Type} {X : Set (ι → ℂ_[p])} (𝔟 : Bd Λ A K) (hD : E.D = ⊤) {φ} (hφ : E.IsHom 𝔟.E φ) {c} {x : ι → E.𝔸 (Witt p)} (hx : Bdry.Null c x)
    {δ : Chars G ℂ_[p]} (h : ∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop, ∀ ζ, (fun i => E.val (Witt p).subtype (x i) (E.θ ζ n * (δ * ξ))) ∈ hull X) :
    (fun i => 𝔟.φ (Edge.map hφ (algebraMap (Witt p) 𝔟.Λ₀) (x i))) ∈ lims A (wittHullVectors Λ X) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · convert zero_mem (lims A (wittHullVectors Λ X))
  obtain ⟨e, he⟩ := 𝔟.nil
  obtain ⟨m, hm⟩ := hx.bdd
  obtain ⟨f, hf, witt, one⟩ : ∃ f : Iwasawa (Witt p) G →+* Λ, (∀ x, 𝔟.φ (Edge.map hφ (algebraMap (Witt p) 𝔟.Λ₀) (algebraMap _ _ x)) = algebraMap Λ A (f x)) ∧
      (∀ w : Witt p, f (algebraMap _ _ w) = algebraMap _ _ w) ∧ ∀ g, f (Iwasawa.of _ g) - 1 ∈ maximalIdeal Λ := by
    refine ⟨𝔟.φ₀.comp ((Iwasawa.push _ φ).toRingHom.comp (Iwasawa.mapCoeff G (algebraMap _ _))), fun x => by simp [𝔟.φ_eq],
      fun z => by rw [← 𝔟.φ₀_witt]; simp, fun g => ?_⟩
    suffices le : Ideal.span {𝔟.E.T 𝔟.Λ₀} ⊔ 𝔟.E.I 𝔟.Λ₀ ≤ (maximalIdeal Λ).comap 𝔟.φ₀ by
      simpa using le (𝔟.E.of_sub_one_mem_sup 𝔟.Λ₀ (hφ.mem g (hD.ge trivial)))
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 𝔟.small) fun x m (u : IsUnit _) => ((u.map (algebraMap Λ A)).pow e).ne_zero ?_
    rw [← 𝔟.φ_eq, ← map_pow]; exact he (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ m) e)
  have q i := he ((Edge.extends_map (algebraMap (Witt p) 𝔟.Λ₀) hφ).mem_pow (sub_series (E.coord (Witt p) hD) (hm i) e))
  simp only [RingHom.map_sub, RingHom.sub_mem_ker_iff, RingHom.map_mul, hf, Algebra.commutes (R := Λ) (A := A)] at q
  simp only [q]
  refine Submodule.smul_mem (lims A (wittHullVectors Λ X)) _ (mem_lims fun j => ?_)
  have hM (w : ι → Λ) (k : ∀ i, w i ∈ maximalIdeal Λ ^ j) : w ∈ Submodule.span Λ (wittHullVectors Λ X) ⊔ .pi .univ fun _ => maximalIdeal Λ ^ j :=
    Submodule.mem_sup_right fun i _ => k i
  refine series_mem hM _ f (by simpa [Edge.T] using one E.γ) fun n => measure_mem hM f (PComplete.mem_maximalIdeal p Λ) one fun ψ => ?_
  simp only [witt]
  exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_image_of_mem (fun (x : ι → Witt p) i => algebraMap (Witt p) Λ (x i))
    (integral_mem (e := (Witt p).subtype) WittRing.norm_le (fun ξ k => ev_mem WittRing.norm_le WittRing.isPoint hD hx (h ξ k) _) ψ)))

theorem mu_mem (𝔟 : Bd Λ A K) {χ : Kˣ →* Aˣ} (hχ : ∀ u : Kˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u) {f : GL (Fin (a + b)) K → A} (hf : IsCc f) (inv : RadInv f) :
    𝔟.mu F s χ f ∈ lims A (wittHullVectors Λ (terms F s a b)) := by
  obtain ⟨h, sh, inv, e⟩ : ∃ h : GL (Fin (a + b)) K → A, Cx.Lc.IsSch .univ h ∧ RadInv h ∧ 𝔟.mu F s χ f = fun α => Cx.integ (ArtinAllFieldsProofs.FiniteSubmoduleSum.bdMeas 𝔟 F s α) h :=
    ⟨_, ArtinAllFieldsProofs.FiniteSubmoduleSum.isSchwartz_twist 𝔟 hχ hf, fun m hm g => by simp only [map_mul, ArtinAllFieldsProofs.WildPlaceContraction.det_rad, one_mul, inv m hm g], rfl⟩
  have : IsUltrametricDist K := CoefficientExtension₂.ultra K
  have lc : IsLocallyConstant fun g : GL (Fin (a + b)) K => ‖g.det.val‖ := (IsLocallyConstant.iff_isOpen_fiber_apply).2 fun g => by
    convert (IsUltrametricDist.isOpen_sphere (0 : K) (norm_ne_zero_iff.2 g.det.ne_zero)).preimage
      (Units.continuous_val (M := Matrix (Fin (a + b)) (Fin (a + b)) K)).matrix_det using 1
    ext; simp
  let H g : A × ℝ := (h g, if h g = 0 then 0 else ‖g.det.val‖)
  have sH : Cx.Lc.IsSch .univ H := sh.pair (sh.of_le (sh.1.comp₂ lc fun x r => if x = 0 then 0 else r) fun _ k => if_pos k)
  rw [show 𝔟.mu F s χ f = ∑ w ∈ sH.finite.toFinset, w.1 • fun α => 𝔟.φ (meas F s 𝔟.S 𝔟.Λ₀ α (H ⁻¹' {w})) from e.trans (funext fun α =>
    (Cx.Lc.integ_comp (ArtinAllFieldsProofs.FiniteSubmoduleSum.dist_bdMeas 𝔟 F s α) sH Prod.fst rfl).trans (by simp [ArtinAllFieldsProofs.FiniteSubmoduleSum.bdMeas, mul_comm]))]
  refine sum_mem fun w _ => ?_
  by_cases w0 : w.1 = 0
  · simp [w0]
  obtain ⟨G, _, _, _, E, S, hS⟩ := exists_isUniv K
  obtain ⟨φ, hφ, hπ⟩ := hS.exists_hom 𝔟.S
  obtain ⟨u, hu⟩ := meas_shell F s hφ (algebraMap (Witt p) 𝔟.Λ₀) hπ (WittRing.alg_alg _) (U := H ⁻¹' {w}) (r := w.2)
    (by rintro g rfl; exact (if_neg w0).symm)
  obtain ⟨c, hc⟩ := (isMeas F s (a + b) S (Witt p)).null (H ⁻¹' {w})
  obtain ⟨δ, hδ⟩ := far_mem F s hS (sH.fibre (w := w) (ne_of_apply_ne Prod.fst w0)) fun m hm g => by
    simp only [Set.mem_preimage, H, map_mul, ArtinAllFieldsProofs.WildPlaceContraction.det_rad, one_mul, inv m hm g]
  simp only [hu, RingHom.map_mul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ (𝔟.φ u) (bd_mem 𝔟 hS.D_eq hφ hc hδ))

theorem contracts {P : Type} [Fintype P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] (F : ∀ v, Model 𝔈 (𝒦 v)) (s : Bool) (𝔟 : ∀ v, Bd Λ A (𝒦 v))
    {χ : ∀ v, (𝒦 v)ˣ →* Aˣ} (hχ : ∀ v (u : (𝒦 v)ˣ), ‖u.val‖ = 1 → χ v u = (𝔟 v).char u) : ArtinAllFieldsProofs.WildPlaceContraction.Contracts F s a b Λ 𝔟 χ := fun D h f hf inv => by
  have m v := mu_mem (F v) s (𝔟 v) (hχ v) (hf v) (inv v)
  rw [← kills_lims (D := D) (fun v => null_of_term (F v) s) (fun t k => h t _ fun v => (k v).choose_spec) _ m]
  exact ((TestVectors₂.PartialKernel.nul_cofinite_prod_poleAt fun v => (m v).1).smul _).fsum

end ArtinAllFields.EF.Op.InvariantMeasures₂
