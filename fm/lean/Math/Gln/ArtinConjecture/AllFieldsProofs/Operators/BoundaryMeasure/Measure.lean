import Gln.ArtinConjecture.AllFieldsProofs.Operators.BoundaryMeasure.FormalSumRules
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing Matrix
namespace ArtinAllFieldsProofs.FiniteSubmoduleSum
open ArtinAllFields.EF.Op
open ArtinSoluble.C.Rec (Pole)
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsDist IsTest)
open scoped Weak

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L] {N : ℕ} [NeZero N]
  {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A]
  (𝔟 : Bd Λ A L) (F : Model 𝔈 L) (s : Bool)

abbrev bdMeas (α : Pole p (F.Idx N)) : Set (GL (Fin N) L) → A := 𝔟.φ ∘ meas F s 𝔟.S 𝔟.Λ₀ α

theorem dist_bdMeas (α : Pole p (F.Idx N)) : IsDist .univ (bdMeas 𝔟 F s α) :=
  ((isMeas F s N 𝔟.S 𝔟.Λ₀).dist α).map 𝔟.φ.toAddMonoidHom

theorem toWitt_coe (z : Z2 p) : toW ((z : PadicAlgCl p) : ℂ_[p]) = algebraMap (Z2 p) (Witt p) z :=
  leftInverse_invFun Subtype.val_injective (algebraMap (Z2 p) (Witt p) z)

theorem bd_z2 (z : Z2 p) (x : 𝔟.E.𝔸 𝔟.Λ₀) :
    𝔟.φ (algebraMap (Z2 p) 𝔟.Λ₀ z • x) = algebraMap (Witt p) Λ (toW ((z : PadicAlgCl p) : ℂ_[p])) • 𝔟.φ x := by
  rw [← WittRing.alg_alg 𝔟.Λ₀ z, bd_witt, toWitt_coe]

theorem formalSum_boundaryMeasure_equivariant (g h : GL (Fin N) L) (U : Set (GL (Fin N) L)) (β : Pole p (F.Idx N)) :
    FSum Λ (fun α => algebraMap _ Λ (toW ((𝔈.mat (F.mulMat g.1 h.1) α β : PadicAlgCl p) : ℂ_[p])) • bdMeas 𝔟 F s α U)
      ((𝔟.char (g * h).det)⁻¹.val * bdMeas 𝔟 F s β ((g * · * h) ⁻¹' U)) := by
  obtain ⟨c, hc⟩ := (isMeas F s N 𝔟.S 𝔟.Λ₀).act g h U
  have w := formalSum_map_of_wSum 𝔟 (fun e j => Weak.tendsto_iff.1 (Weak.of_sums (hc β)) e j)
  rw [map_mul] at w
  refine formalSum_congr₂ ?_ fun α => (bd_z2 𝔟 (𝔈.mat (F.mulMat g.1 h.1) α β) (meas F s 𝔟.S 𝔟.Λ₀ α U)).symm
  exact w

theorem isSchwartz_comp_mul {W : Type} [AddCommGroup W] {f : GL (Fin N) L → W} (hf : IsSch .univ f) (g h : GL (Fin N) L) :
    IsSch .univ fun x => f (g * x * h) := by
  have := hf.precomp ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight h)).isClosedEmbedding
  simpa [Function.comp_def] using this

theorem formalSum_integ_boundaryMeasure_equivariant (g h : GL (Fin N) L) (β : Pole p (F.Idx N)) {f : GL (Fin N) L → A} (hf : IsSch .univ f) :
    FSum Λ (fun α => algebraMap _ Λ (toW ((𝔈.mat (F.mulMat g.1 h.1) α β : PadicAlgCl p) : ℂ_[p])) • integ (bdMeas 𝔟 F s α) f)
      ((𝔟.char (g * h).det)⁻¹.val * integ (bdMeas 𝔟 F s β) fun x => f (g * x * h)) := by
  refine LocalMeasure.isSchwartz_induction₂ (P := fun f => FSum Λ (fun α => algebraMap _ Λ (toW ((𝔈.mat (F.mulMat g.1 h.1) α β : PadicAlgCl p) : ℂ_[p])) • integ (bdMeas 𝔟 F s α) f)
      ((𝔟.char (g * h).det)⁻¹.val * integ (bdMeas 𝔟 F s β) fun x => f (g * x * h))) hf (fun f f' c c' k k' => ?_) (fun U w _ => ?_)
  · simp only [integ_add (dist_bdMeas 𝔟 F s _) c c', integ_add (dist_bdMeas 𝔟 F s β) (isSchwartz_comp_mul c g h) (isSchwartz_comp_mul c' g h), smul_add, mul_add]
    exact formalSum_add₃ k k'
  · have e : (integ (bdMeas 𝔟 F s β) fun x => if g * x * h ∈ U then w else 0) = bdMeas 𝔟 F s β ((g * · * h) ⁻¹' U) • w :=
      integ_ite (dist_bdMeas 𝔟 F s β).empty ((g * · * h) ⁻¹' U) w
    simp only [integ_ite (dist_bdMeas 𝔟 F s _).empty, e, smul_eq_mul, ← smul_mul_assoc, ← mul_assoc]
    exact formalSum_map_linear (formalSum_boundaryMeasure_equivariant 𝔟 F s g h U β) (LinearMap.mulRight Λ w)

theorem smooth_ratio {χ : Lˣ →* Aˣ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u) :
    IsLocallyConstant fun g : GL (Fin N) L => (𝔟.char g.det / χ g.det).val := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have s : IsLocallyConstant fun u : Lˣ => (𝔟.char u / χ u).val := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    have o : IsOpen {z : L | ‖z - 1‖ < 1} := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have c : Continuous fun y : Lˣ => ((y * x⁻¹ : Lˣ) : L) := Units.continuous_val.comp (continuous_id.mul continuous_const)
    filter_upwards [(o.preimage c).mem_nhds (show x ∈ _ by simp)] with y hy
    have n : ‖((y * x⁻¹ : Lˣ) : L)‖ = 1 := by
      have lt : ‖((y * x⁻¹ : Lˣ) : L) - 1‖ < ‖(1 : L)‖ := by rw [norm_one]; exact hy
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne
      rwa [sub_add_cancel, max_eq_right lt.le, norm_one] at this
    have e : 𝔟.char (y * x⁻¹) / χ (y * x⁻¹) = 1 := by rw [hχ _ n, div_self']
    rw [show y = y * x⁻¹ * x from (inv_mul_cancel_right y x).symm, map_mul 𝔟.char, map_mul χ, mul_div_mul_comm, e, one_mul]
  exact s.comp_continuous GeneralLinearGroup.continuous_det

theorem isSchwartz_twist {χ : Lˣ →* Aˣ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u) {f : GL (Fin N) L → A} (hf : ArtinSoluble.L.Loc.IsCc f) :
    IsSch .univ fun g => (𝔟.char g.det / χ g.det).val • f g :=
  (IsSch.mk (O := .univ) hf.smooth hf.compact (Set.subset_univ _)).smul (smooth_ratio 𝔟 hχ)

theorem ratio_mul {G H : Type} [Group G] [CommGroup H] {K : Type} [CommGroup K] (d : G →* K) (c χ : K →* H) (g x h : G) :
    c (d (g * x * h)) / χ (d (g * x * h)) = c (d (g * h)) / χ (d (g * h)) * (c (d x) / χ (d x)) := by
  rw [map_mul d, map_mul d, map_mul d, mul_right_comm, map_mul c (d g * d h), map_mul χ (d g * d h), mul_div_mul_comm]

theorem mu_eq_integral_boundaryMeasure (f : GL (Fin N) L → A) (χ : Lˣ → Aˣ) (α : Pole p (F.Idx N)) :
    𝔟.mu F s χ f α = integ (bdMeas 𝔟 F s α) fun g => (𝔟.char g.det / χ g.det).val • f g := by
  rw [Bd.mu]

theorem integ_twist {χ : Lˣ →* Aˣ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u) {f : GL (Fin N) L → A} (hf : ArtinSoluble.L.Loc.IsCc f)
    (g h : GL (Fin N) L) (β : Pole p (F.Idx N)) :
    (integ (bdMeas 𝔟 F s β) fun x => (𝔟.char (g * x * h).det / χ (g * x * h).det).val • f (g * x * h)) =
      (𝔟.char (g * h).det / χ (g * h).det).val * 𝔟.mu F s χ (fun x => f (g * x * h)) β := by
  let e : GL (Fin N) L ≃ₜ GL (Fin N) L := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight h)
  have cc : ArtinSoluble.L.Loc.IsCc fun x => f (g * x * h) := ⟨hf.smooth.comp_continuous e.continuous, hf.compact.comp_homeomorph e⟩
  have c := isSchwartz_twist 𝔟 hχ cc
  have q : ∀ x : GL (Fin N) L, (𝔟.char (g * x * h).det / χ (g * x * h).det).val • f (g * x * h) =
      (𝔟.char (g * h).det / χ (g * h).det).val • ((𝔟.char x.det / χ x.det).val • f (g * x * h)) := fun x => by
    rw [ratio_mul GeneralLinearGroup.det 𝔟.char χ g x h, Units.val_mul, mul_smul]
  rw [funext q, integ_smul (dist_bdMeas 𝔟 F s β) c, smul_eq_mul, mu_eq_integral_boundaryMeasure]

theorem formalSum_mu_equivariant {χ : Lˣ →* Aˣ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u) {f : GL (Fin N) L → A} (hf : ArtinSoluble.L.Loc.IsCc f)
    (g h : GL (Fin N) L) (β : Pole p (F.Idx N)) :
    FSum Λ (fun α => algebraMap _ Λ (toW ((𝔈.mat (F.mulMat g.1 h.1) α β : PadicAlgCl p) : ℂ_[p])) • 𝔟.mu F s χ f α)
      ((χ (g * h).det)⁻¹.val * 𝔟.mu F s χ (fun x => f (g * x * h)) β) := by
  have u : (𝔟.char (g * h).det)⁻¹.val * (𝔟.char (g * h).det / χ (g * h).det).val = (χ (g * h).det)⁻¹.val := by
    rw [← Units.val_mul, div_eq_mul_inv, inv_mul_cancel_left]
  have S := formalSum_integ_boundaryMeasure_equivariant 𝔟 F s g h β (isSchwartz_twist 𝔟 hχ hf)
  rw [integ_twist 𝔟 F s hχ hf g h β, ← mul_assoc, u] at S
  simp only [mu_eq_integral_boundaryMeasure] at S ⊢
  exact S

theorem tends0_integ {f : GL (Fin N) L → A} (hf : IsSch .univ f) :
    ∃ B : Submodule Λ A, B.FG ∧ Tends0 B fun α => integ (bdMeas 𝔟 F s α) f := by
  refine LocalMeasure.isSchwartz_induction₂ (P := fun f => ∃ B : Submodule Λ A, B.FG ∧ Tends0 B fun α => integ (bdMeas 𝔟 F s α) f) hf (fun f f' c c' => ?_) (fun U w _ => ?_)
  · rintro ⟨B, hB, k⟩ ⟨B', hB', k'⟩
    simp only [integ_add (dist_bdMeas 𝔟 F s _) c c']
    exact ⟨B ⊔ B', hB.sup hB', (k.mono le_sup_left).add (k'.mono le_sup_right)⟩
  · have t : Tends0 (Submodule.span Λ ({1} : Set A)) fun α => bdMeas 𝔟 F s α U := fun n => by
      obtain ⟨e, he⟩ := bd_mem 𝔟 n
      refine (Weak.hasBasis_zero.tendsto_right_iff.1 (LocalMeasure.null_of ((isMeas F s N 𝔟.S 𝔟.Λ₀).null U)) (e, n) trivial).mono fun α k => he _ ?_
      exact k
    simp only [integ_ite (dist_bdMeas 𝔟 F s _).empty, smul_eq_mul]
    exact ⟨_, (Submodule.fg_span (Set.finite_singleton _)).map (LinearMap.mulRight Λ w), t.map (LinearMap.mulRight Λ w)⟩

theorem tends0_mu {χ : Lˣ →* Aˣ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u) {f : GL (Fin N) L → A} (hf : ArtinSoluble.L.Loc.IsCc f) :
    ∃ B : Submodule Λ A, B.FG ∧ Tends0 B (𝔟.mu F s χ f) := by
  obtain ⟨B, hB, k⟩ := tends0_integ 𝔟 F s (isSchwartz_twist 𝔟 hχ hf)
  exact ⟨B, hB, fun n => (k n).mono fun α a => by rwa [mu_eq_integral_boundaryMeasure]⟩

end ArtinAllFieldsProofs.FiniteSubmoduleSum
