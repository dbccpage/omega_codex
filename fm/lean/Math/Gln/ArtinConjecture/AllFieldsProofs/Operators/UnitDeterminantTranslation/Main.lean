import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Equivariance
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.UnitDeterminantTranslate
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
open ArtinAllFields.Cx.Lc (IsSch)
open scoped Weak

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)

variable (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

theorem cen_comm (z : (Z2 p)ˣ) (x : GL (Fin N) K) : cen N F z * x = x * cen N F z :=
  Units.ext (Algebra.commutes (Vec.ofUnramifiedQuadraticIntegers F z.1) x.val)

variable {Λ} in
include p in
theorem inv_near (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (e : ℕ) (a : G) :
    ∀ᶠ b in 𝓝 a, ((η b)⁻¹ : Λˣ).val - ((η a)⁻¹ : Λˣ).val ∈ maximalIdeal Λ ^ e := by
  obtain ⟨U, hU⟩ := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p Λ) hη e
  have t : Tendsto (fun b => a⁻¹ * b) (𝓝 a) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [t.eventually U.mem_nhds_one] with b hb
  have k := hU _ hb
  rw [show η b = η a * η (a⁻¹ * b) by rw [← map_mul, mul_inv_cancel_left]]
  have h1 : ((η a * η (a⁻¹ * b))⁻¹ : Λˣ).val * (η (a⁻¹ * b) : Λ) = ((η a)⁻¹ : Λˣ).val := by
    rw [← Units.val_mul, mul_inv, inv_mul_cancel_right]
  rw [show ((η a * η (a⁻¹ * b))⁻¹ : Λˣ).val - ((η a)⁻¹ : Λˣ).val =
      -((η a * η (a⁻¹ * b))⁻¹ : Λˣ).val * ((η (a⁻¹ * b) : Λ) - 1) by linear_combination h1]
  exact Ideal.mul_mem_left _ _ k

variable {Λ} in
theorem alg_mem_pow {x : Λ} {e : ℕ} (h : x ∈ maximalIdeal Λ ^ e) : algebraMap Λ (E.𝔸 Λ) x ∈ E.𝕀 Λ ^ e :=
  (E.𝕀 Λ).le_comap_pow (algebraMap Λ (E.𝔸 Λ)) e (Ideal.pow_right_mono (Weak.max_le Λ E) e h)

variable {Λ} in
theorem twist_ite (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (P : Prop) [Decidable P] :
    E.twist η hη (if P then (1 : E.𝔸 Λ) else 0) = if P then 1 else 0 := by
  split_ifs <;> simp

variable {Λ} in
theorem twist_smul (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (a : Λ) (x : E.𝔸 Λ) :
    E.twist η hη (a • x) = a • E.twist η hη x := by
  rw [Algebra.smul_def, map_mul, Rep.Shear.twist_const, ← Algebra.smul_def]

def phi (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (U : Set (GL (Fin N) K))
    (w : (Z2 p)ˣ × GL (Fin N) K) : E.𝔸 Λ :=
  (η (S.π (cen N F w.1 * w.2).det))⁻¹.val • E.twist η hη (if cen N F w.1 * w.2 ∈ U then (1 : E.𝔸 Λ) else 0)

def psi (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (v : Set (Z2 p)ˣ → E.𝔸 Λ) (U : Set (GL (Fin N) K))
    (g : GL (Fin N) K) : E.𝔸 Λ :=
  adic (E.𝕀 Λ) v fun z => phi F S Λ η hη U (z, g)

def Good (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (v : Set (Z2 p)ˣ → E.𝔸 Λ) (U : Set (GL (Fin N) K)) : Prop :=
  ∀ β, E.twist η hη (mu F s S Λ (fun y => if y ∈ U then (1 : E.𝔸 Λ) else 0) β) = mu F s S Λ (psi F S Λ η hη v U) β

theorem isCont_ind {U : Set (GL (Fin N) K)} (t : IsTest .univ U) :
    IsCont (E.𝕀 Λ) (fun y : GL (Fin N) K => if y ∈ U then (1 : E.𝔸 Λ) else 0) :=
  .of_isSchwartz (IsSch.ite t 1)

theorem isCont_phi (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {U : Set (GL (Fin N) K)} (t : IsTest .univ U) :
    IsCont (E.𝕀 Λ) (phi F S Λ η hη U) := by
  have hm : Continuous fun w : (Z2 p)ˣ × GL (Fin N) K => cen N F w.1 * w.2 :=
    ((CoefficientExtension₂.continuous_cen F).comp continuous_fst).mul continuous_snd
  have e : phi F S Λ η hη U = fun w => algebraMap Λ (E.𝔸 Λ) ((η (S.π (cen N F w.1 * w.2).det))⁻¹ : Λˣ).val *
      (fun g : GL (Fin N) K => if g ∈ U then (1 : E.𝔸 Λ) else 0) (cen N F w.1 * w.2) := by
    funext w; simp only [phi, twist_ite, Algebra.smul_def]
  rw [e]
  refine IsCont.mul_left ⟨?_, fun e => ((IsSch.ite t (1 : E.𝔸 Λ)).smooth.comp_continuous hm).comp _⟩ fun e => ?_
  · refine HasCompactSupport.intro ((isCompact_univ.prod t.compact).image
      (f := fun w : (Z2 p)ˣ × GL (Fin N) K => (w.1, (cen N F w.1)⁻¹ * w.2))
      (continuous_fst.prodMk (((CoefficientExtension₂.continuous_cen F).comp continuous_fst).inv.mul continuous_snd))) fun w hw => ?_
    dsimp only
    rw [if_neg]
    intro h
    exact hw ⟨(w.1, cen N F w.1 * w.2), ⟨trivial, h⟩, by simp⟩
  · refine LocalMeasure.smooth_iff.2 fun w => ?_
    have hc : Continuous fun w : (Z2 p)ˣ × GL (Fin N) K => S.π (cen N F w.1 * w.2).det :=
      (map_continuous S.π).comp (Matrix.GeneralLinearGroup.continuous_det.comp hm)
    filter_upwards [hc.continuousAt.eventually (inv_near η hη e _)] with w' h
    rw [← map_sub]
    exact alg_mem_pow h

theorem isCont_phi_left (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {U : Set (GL (Fin N) K)} (t : IsTest .univ U)
    (g : GL (Fin N) K) : IsCont (E.𝕀 Λ) fun z => phi F S Λ η hη U (z, g) :=
  (isCont_phi F S Λ η hη t).swap.right g

theorem isCont_psi (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {v : Set (Z2 p)ˣ → E.𝔸 Λ} (hv : IsUnitDist v)
    {U : Set (GL (Fin N) K)} (t : IsTest .univ U) : IsCont (E.𝕀 Λ) (psi F S Λ η hη v U) :=
  isCont_adic (Φ := fun w : GL (Fin N) K × (Z2 p)ˣ => phi F S Λ η hη U (w.2, w.1)) hv.dist (isCont_phi F S Λ η hη t).swap

theorem mu_add {f g : GL (Fin N) K → E.𝔸 Λ} (hf : IsCont (E.𝕀 Λ) f) (hg : IsCont (E.𝕀 Λ) g) (β : Pole p (F.Idx N)) :
    mu F s S Λ (fun x => f x + g x) β = mu F s S Λ f β + mu F s S Λ g β :=
  adic_add ((isMeas F s N S Λ).dist β) hf hg

theorem mu_const_mul {f : GL (Fin N) K → E.𝔸 Λ} (hf : IsCont (E.𝕀 Λ) f) (b : E.𝔸 Λ) (β : Pole p (F.Idx N)) :
    mu F s S Λ (fun x => b * f x) β = b * mu F s S Λ f β :=
  adic_const_mul ((isMeas F s N S Λ).dist β) hf b

theorem fubini_integral_coordinate_eq_mu_psi (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {v : Set (Z2 p)ˣ → E.𝔸 Λ} (hv : IsUnitDist v)
    {U : Set (GL (Fin N) K)} (t : IsTest .univ U) (β : Pole p (F.Idx N)) :
    (adic (E.𝕀 Λ) v fun z => mu F s S Λ (fun g => phi F S Λ η hη U (z, g)) β) = mu F s S Λ (psi F S Λ η hη v U) β :=
  adic_comm ((isMeas F s N S Λ).dist β) hv.dist (isCont_phi F S Λ η hη t)

theorem good_union (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {v : Set (Z2 p)ˣ → E.𝔸 Λ} (hv : IsUnitDist v)
    {A B : Set (GL (Fin N) K)} (tA : IsTest .univ A) (tB : IsTest .univ B) (hAB : Disjoint A B)
    (gA : Good F s S Λ η hη v A) (gB : Good F s S Λ η hη v B) : Good F s S Λ η hη v (A ∪ B) := by
  intro β
  have e1 : (fun y : GL (Fin N) K => @ite _ (y ∈ A ∪ B) (Classical.propDecidable _) (1 : E.𝔸 Λ) 0) =
      fun y => (if y ∈ A then (1 : E.𝔸 Λ) else 0) + (if y ∈ B then (1 : E.𝔸 Λ) else 0) := by
    funext y
    by_cases a : y ∈ A
    · have b : y ∉ B := Set.disjoint_left.1 hAB a
      simp [a, b]
    · by_cases b : y ∈ B <;> simp [a, b]
  have e2 : psi F S Λ η hη v (A ∪ B) = fun g => psi F S Λ η hη v A g + psi F S Λ η hη v B g := by
    funext g
    unfold psi
    rw [← adic_add hv.dist (isCont_phi_left F S Λ η hη tA g) (isCont_phi_left F S Λ η hη tB g)]
    congr 1
    funext z
    simp only [phi, ← smul_add, ← map_add]
    congr 2
    by_cases a : cen N F z * g ∈ A
    · have b : cen N F z * g ∉ B := Set.disjoint_left.1 hAB a
      simp [a, b]
    · by_cases b : cen N F z * g ∈ B <;> simp [a, b]
  rw [e1, e2, mu_add F s S Λ (isCont_ind Λ tA) (isCont_ind Λ tB), map_add,
    mu_add F s S Λ (isCont_psi F S Λ η hη hv tA) (isCont_psi F S Λ η hη hv tB), gA β, gB β]

theorem good_translate (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {v : Set (Z2 p)ˣ → E.𝔸 Λ} (hv : IsUnitDist v)
    {U U' : Set (GL (Fin N) K)} (t : IsTest .univ U) (t' : IsTest .univ U') (g0 : GL (Fin N) K)
    (hU' : ∀ x, x ∈ U' ↔ g0 * x ∈ U) (hg : Good F s S Λ η hη v U') : Good F s S Λ η hη v U := by
  intro β
  have W1 := (mu_act F s S Λ (isCont_ind Λ t') g0⁻¹ 1 β).map (Weak.continuous_twist η hη)
  have W2 := mu_act F s S Λ (isCont_psi F S Λ η hη hv t') g0⁻¹ 1 β
  have e1 (x : GL (Fin N) K) : g0⁻¹ * x * 1 ∈ U' ↔ x ∈ U := by rw [hU', mul_one, mul_inv_cancel_left]
  have hg' : ∀ α, E.twist η hη (mu F s S Λ (fun y => if y ∈ U' then (1 : E.𝔸 Λ) else 0) α) =
      mu F s S Λ (psi F S Λ η hη v U') α := hg
  simp only [e1, twist_smul, hg'] at W1
  have e2 (x : GL (Fin N) K) : psi F S Λ η hη v U' (g0⁻¹ * x * 1) =
      algebraMap Λ (E.𝔸 Λ) ((η (S.π (g0⁻¹ * 1).det))⁻¹ : Λˣ).val * psi F S Λ η hη v U x := by
    unfold psi
    rw [← adic_const_mul hv.dist (isCont_phi_left F S Λ η hη t x)]
    congr 1
    funext z
    have m1 : cen N F z * (g0⁻¹ * x * 1) ∈ U' ↔ cen N F z * x ∈ U := by
      rw [hU', show g0 * (cen N F z * (g0⁻¹ * x * 1)) = cen N F z * x by
        rw [mul_one, ← mul_assoc (cen N F z), cen_comm F z g0⁻¹]; group]
    have m2 : (cen N F z * (g0⁻¹ * x * 1)).det = (g0⁻¹ * 1).det * (cen N F z * x).det := by
      simp only [map_mul, mul_one]
      exact mul_left_comm _ _ _
    simp only [phi, twist_ite, Algebra.smul_def, m1]
    rw [m2, map_mul S.π, map_mul η, mul_inv, Units.val_mul, map_mul]
    ring
  simp only [e2] at W2
  rw [mu_const_mul F s S Λ (isCont_psi F S Λ η hη hv t)] at W2
  have k := W1.unique W2
  rw [map_mul, Rep.Shear.twist_univ hη, map_inv η] at k
  have hu : IsUnit (algebraMap Λ (E.𝔸 Λ) ((η (S.π (g0⁻¹ * 1).det))⁻¹ : Λˣ).val *
      ((E.univ Λ (S.π (g0⁻¹ * 1).det)⁻¹ : (E.𝔸 Λ)ˣ) : E.𝔸 Λ)) :=
    ((Units.isUnit _).map _).mul (Units.isUnit _)
  refine hu.mul_left_cancel ?_
  linear_combination k

theorem isClopen_level (r : ℝ) : IsClopen {g : GL (Fin N) K | ‖(g.det : K)‖ = r} := by
  by_cases hr : r = 0
  · subst hr
    convert isClopen_empty
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, norm_eq_zero]
    exact Units.ne_zero _
  · convert (IsUltrametricDist.isClopen_sphere (0 : K) hr).preimage
      (Units.continuous_val.comp (Matrix.GeneralLinearGroup.continuous_det (n := Fin N) (R := K))) using 1
    ext g
    simp

theorem exists_finset {U : Set (GL (Fin N) K)} (t : IsTest .univ U) : ∃ T : Finset ℝ, ∀ g ∈ U, ‖(g.det : K)‖ ∈ T := by
  obtain ⟨T0, hT0⟩ := t.compact.elim_finite_subcover
    (fun g : U => {y : GL (Fin N) K | ‖(y.det : K)‖ = ‖((g : GL (Fin N) K).det : K)‖})
    (fun g => (isClopen_level _).isOpen) (fun g hg => Set.mem_iUnion.2 ⟨⟨g, hg⟩, rfl⟩)
  refine ⟨T0.image fun g : U => ‖((g : GL (Fin N) K).det : K)‖, fun g hg => ?_⟩
  obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 (hT0 hg)
  exact Finset.mem_image.2 ⟨i, hi, h.symm⟩

theorem good_all (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) {v : Set (Z2 p)ˣ → E.𝔸 Λ} (hv : IsUnitDist v)
    (hunit : ∀ U : Set (GL (Fin N) K), IsTest .univ U → (∀ g ∈ U, ‖(g.det : K)‖ = 1) → Good F s S Λ η hη v U)
    (T : Finset ℝ) : ∀ U : Set (GL (Fin N) K), IsTest .univ U → (∀ g ∈ U, ‖(g.det : K)‖ ∈ T) → Good F s S Λ η hη v U := by
  induction T using Finset.induction_on with
  | empty => exact fun U t hU => hunit U t fun g hg => absurd (hU g hg) (Finset.notMem_empty _)
  | insert r T hr ih =>
    intro U t hU
    have hC := isClopen_level (N := N) (K := K) r
    have t1 : IsTest .univ (U ∩ {g : GL (Fin N) K | ‖(g.det : K)‖ = r}) :=
      ⟨t.compact.inter_right hC.isClosed, t.isOpen.inter hC.isOpen, Set.subset_univ _⟩
    have t2 : IsTest .univ (U ∩ {g : GL (Fin N) K | ‖(g.det : K)‖ = r}ᶜ) :=
      ⟨t.compact.inter_right hC.compl.isClosed, t.isOpen.inter hC.compl.isOpen, Set.subset_univ _⟩
    have g1 : Good F s S Λ η hη v (U ∩ {g : GL (Fin N) K | ‖(g.det : K)‖ = r}) := by
      by_cases ne : (U ∩ {g : GL (Fin N) K | ‖(g.det : K)‖ = r}).Nonempty
      · obtain ⟨g0, hg0⟩ := ne
        have t' : IsTest .univ ((g0 * ·) ⁻¹' (U ∩ {g : GL (Fin N) K | ‖(g.det : K)‖ = r})) :=
          ⟨(Homeomorph.mulLeft g0).isCompact_preimage.2 t1.compact, t1.isOpen.preimage (continuous_const_mul g0),
            Set.subset_univ _⟩
        refine good_translate F s S Λ η hη hv t1 t' g0 (fun x => Iff.rfl) (hunit _ t' fun y hy => ?_)
        have a : ‖((g0 * y).det : K)‖ = r := hy.2
        have b : ‖(g0.det : K)‖ = r := hg0.2
        rw [map_mul, Units.val_mul, norm_mul, b] at a
        have r0 : r ≠ 0 := b ▸ norm_ne_zero_iff.2 (Units.ne_zero _)
        exact mul_left_cancel₀ r0 (a.trans (mul_one r).symm)
      · rw [Set.not_nonempty_iff_eq_empty] at ne
        rw [ne] at t1 ⊢
        exact hunit ∅ t1 fun g hg => hg.elim
    have g2 : Good F s S Λ η hη v (U ∩ {g : GL (Fin N) K | ‖(g.det : K)‖ = r}ᶜ) :=
      ih _ t2 fun g hg => (Finset.mem_insert.1 (hU g hg.1)).resolve_left hg.2
    rw [← Set.inter_union_compl U {g : GL (Fin N) K | ‖(g.det : K)‖ = r}]
    exact good_union F s S Λ η hη hv t1 t2
      ((disjoint_compl_right (a := {g : GL (Fin N) K | ‖(g.det : K)‖ = r})).mono Set.inter_subset_right Set.inter_subset_right) g1 g2

variable (N) in
theorem of_unit_det (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (v : Set (Z2 p)ˣ → E.𝔸 Λ) (hv : IsUnitDist v)
    (h : ∀ U : Set (GL (Fin N) K), IsTest .univ U → (∀ g ∈ U, ‖(g.det : K)‖ = 1) → ∀ α,
      E.twist η hη (mu F s S Λ (fun y => if y ∈ U then (1 : E.𝔸 Λ) else 0) α) =
        adic (E.𝕀 Λ) v fun z => mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val •
          E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α) :
    ∀ U : Set (GL (Fin N) K), IsTest .univ U → ∀ α,
      E.twist η hη (mu F s S Λ (fun y => if y ∈ U then (1 : E.𝔸 Λ) else 0) α) =
        adic (E.𝕀 Λ) v fun z => mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val •
          E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α := by
  have hunit (U : Set (GL (Fin N) K)) (t : IsTest .univ U) (hu : ∀ g ∈ U, ‖(g.det : K)‖ = 1) : Good F s S Λ η hη v U :=
    fun α => (h U t hu α).trans (fubini_integral_coordinate_eq_mu_psi F s S Λ η hη hv t α)
  intro U t α
  obtain ⟨T, hT⟩ := exists_finset t
  exact (good_all F s S Λ η hη hv hunit T U t hT α).trans (fubini_integral_coordinate_eq_mu_psi F s S Λ η hη hv t α).symm

end ArtinAllFieldsProofs.UnitDeterminantTranslate
