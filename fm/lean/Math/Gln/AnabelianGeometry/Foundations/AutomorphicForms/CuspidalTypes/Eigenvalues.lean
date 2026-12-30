import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.Eigenspaces
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.CuspForms
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {sq : Om} {A : Sat ka K Om}
  {l l' : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ} {φ : Fam ka K (k + 1) → Om}

theorem isDeg_mulSingle_inv {t : Kˣ} (ht : B.IsUnif v (t : K)) {c : GL (Fin k) K} {n : ℤ} (h : v.1.valuation c.val.det = v.1.valuation (t : K) ^ n) :
    IsDeg (Pi.mulSingle v c⁻¹ : Fam ka K k) (-n * v.deg) := by
  refine ⟨Finsupp.single v (-n), by unfold B.HDiv.deg; rw [Finsupp.sum_single_index (by simp)], fun V s hs => ?_⟩
  by_cases e : V = v
  · subst e
    simp [h, unif_eq ht hs]
  · simp [e]

theorem exists_apply_ne_zero_of_span_ne_bot {S : Set (Fam ka K k → Om)} (h : Submodule.span Om S ≠ ⊥) : ∃ φ ∈ S, ∃ g, φ g ≠ 0 := by
  by_contra H
  push Not at H
  exact h (Submodule.span_eq_bot.2 fun φ hφ => funext (H φ hφ))

theorem exists_addChar_eq_mulShift {F : Type} [Field F] [Finite F] [CharZero Om] {Ψ : AddChar F Om} (h : Ψ ≠ 1) (Ψ' : AddChar F Om) : ∃ c, ∀ x, Ψ' x = Ψ (c * x) := by
  have := Fintype.ofFinite F
  by_contra H
  have h1 : ∀ c, ∑ x, Ψ' x * Ψ (c * x) = 0 := fun c => AddChar.sum_eq_zero_of_ne_one (ψ := Ψ' * Ψ.mulShift c) fun e => H ⟨-c, fun x => by
    have : Ψ' x * Ψ (c * x) = 1 := DFunLike.congr_fun e x
    rw [neg_mul, AddChar.map_neg_eq_inv]; exact eq_inv_of_mul_eq_one_left this⟩
  have h2 : ∑ c, ∑ x, Ψ' x * Ψ (c * x) = 0 := Finset.sum_eq_zero fun c _ => h1 c
  rw [Finset.sum_comm] at h2
  simp [← Finset.mul_sum, AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one h)] at h2

namespace AffineGenericHypotheses
variable (E : AffineGenericHypotheses gen K0 om ψ pi m D v ω Ψ)
include E
theorem hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K := have := E.fr.1; FunctionFieldLFunctionRoots.base_holds ka K E.fr.2.1

theorem pr {N} (h : IsCuspFormWithoutCentralCharacter N φ) (hN : ∀ V ∉ D.T, N V = 0) {d : Fam ka K (k + 1)} (hd : ∀ V ∉ D.T, d V = 1) {χ} (t : TransformsByCharacter D χ fun g => φ (g * d))
    {g u : Fam ka K (k + 1)} (hg : IsAdelicFamily g) (hK : ∀ V ∉ D.T, u V ∈ Kx _ V) (hu : ∀ V ∈ D.T, u V ∈ OnePlusExtendedSubalgebra (one ka K) (D.i V)) : φ (g * u * d) = (∏ x ∈ D.T, χ x (u x)) * φ (g * d) := by
  refine affineSimpleCoord_prod (φ := fun g => φ (g * d)) (fun g u hg h1 h2 => ?_) t hg (fun V => ?_) hu
  · rw [← h.2.2.1 _ u (ad_mul hg (ad_off _ hd)) fun V => ?_]
    · congr 1
      funext V
      by_cases e : V ∈ D.T
      · simp [h2 V e]
      · simp [hd V e]
    · by_cases e : V ∈ D.T
      · rw [h2 V e]; exact cong_one _ _
      · rw [hN V e]; exact cong_zero_of_mem_Kx₂ (h1 V)
  · by_cases e : V ∈ D.T
    exacts [E.kx (E.nl e) (hu V e), hK V e]

theorem lev {N} (h : IsCuspFormWithoutCentralCharacter N φ) (hN : ∀ V ∉ D.T, N V = 0) {d : Fam ka K (k + 1)} (hd : ∀ V ∉ D.T, d V = 1) (t : TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ l) fun g => φ (g * d)) :
    IsCuspFormWithoutCentralCharacter D.N fun g => φ (g * d) := by
  have ad := ad_off _ hd
  refine ⟨E.nn, fun g hg γ => ?_, fun g u hg hu => ?_, fun j h1 h2 g hg => ?_⟩
  · simp only [mul_assoc]; exact h.2.1 _ (ad_mul hg ad) γ
  · beta_reduce
    rw [E.pr h hN hd t hg (fun V _ => (hu V).1) fun V e => (E.x1 (l := l) e (hu V)).1, Finset.prod_eq_one fun V e => (E.x1 e (hu V)).2, one_mul]
  · simp only [mul_assoc]; exact h.2.2.2 j h1 h2 _ (ad_mul hg ad)

theorem tr {c : GL (Fin (k + 1)) K} (hc : ∀ h, MemProUnipotentIwahori v (pi v) h → MemProUnipotentIwahori v (pi v) (c * h * c⁻¹) ∧ LocalTypeCharacter om ψ pi m Ψ l v (c * h * c⁻¹) = LocalTypeCharacter om ψ pi m Ψ l' v h)
    (h : IsCuspidalEigenform D sq A φ) (t : TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ l) φ) :
    IsCuspidalEigenform D sq A (fun g => φ (g * Pi.mulSingle v c⁻¹)) ∧ TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ l') fun g => φ (g * Pi.mulSingle v c⁻¹) := by
  have ad := ad_single v c⁻¹
  have hd : ∀ V ∉ D.T, (Pi.mulSingle v c⁻¹ : Fam ka K _) V = 1 := fun V hV => Pi.mulSingle_eq_of_ne (fun e : V = v => hV (by rw [e]; exact E.ty.1)) _
  have t' : TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ l') fun g => φ (g * Pi.mulSingle v c⁻¹) := fun x hx g hg u hu => by
    by_cases e : x = v
    · subst e
      obtain ⟨a, b⟩ := hc u (E.iv.1 hu)
      rw [← b, ← t x hx _ (ad_mul hg ad) _ (E.iv.2 a)]
      simp only [mul_assoc, ← Pi.mulSingle_mul, inv_mul_cancel_left]
    · have := t x hx _ (ad_mul hg ad) u hu
      simp only [LocalTypeCharacter, if_neg e] at this ⊢
      rw [← this, mul_assoc, mul_assoc, (Pi.mulSingle_commute (f := fun _ => GL (Fin (k + 1)) K) e u c⁻¹).eq]
  exact ⟨⟨E.lev h.1 (fun _ => E.n0.2) hd t', fun g hg => h.2.1 _ fun e => hg ((ad_iff ad).1 e), fun g => by simpa only [mul_assoc] using h.2.2.1 _,
    fun V hV => heckeEigenAt_translate_of_apply_eq_one (h.2.2.2 V hV) ad (hd V (E.n0.1 hV))⟩, t'⟩

theorem tor (e : ∏ i, l i = ∏ i, l' i) : ∃ d : Fam ka K (k + 1), IsDeg d 0 ∧ ∀ φ, IsCuspidalEigenform D sq A φ → TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ l) φ →
    IsCuspidalEigenform D sq A (fun g => φ (g * d)) ∧ TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ l') fun g => φ (g * d) := by
  obtain ⟨c, d, H⟩ := exists_torus_conj_affineSimpleCoord (π := pi v) l l' e
  exact ⟨_, by simpa using isDeg_mulSingle_inv (n := 0) (E.un v) (d.trans (zpow_zero _).symm), fun φ => E.tr fun h hh => ⟨(H h hh).1, by simp [LocalTypeCharacter, (H h hh).2]⟩⟩

theorem rot (l : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ) : ∃ d : Fam ka K (k + 1), IsDeg d (-v.deg) ∧ ∀ φ, IsCuspidalEigenform D sq A φ → TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ l) φ →
    IsCuspidalEigenform D sq A (fun g => φ (g * d)) ∧ TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ fun i => l (i - 1)) fun g => φ (g * d) := by
  obtain ⟨c, d, H⟩ := exists_conj_rotate_affineSimpleCoord (k := k) v (pi v)
  refine ⟨_, by simpa using isDeg_mulSingle_inv (n := 1) (E.un v) (d.trans (zpow_one _).symm), fun φ => E.tr fun h hh => ⟨(H h hh).1, ?_⟩⟩
  simp only [LocalTypeCharacter, if_true, (H h hh).2]
  exact congrArg Ψ (Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => by simp)

theorem eig (h : IsCuspidalEigenform D sq A φ) {g} (h0 : φ g ≠ 0) : Eig sq (Pl' D.T) φ A :=
  ⟨D.N, isFiniteOrderCuspForm_of_central_invariant E.fr E.un h.1 E.ok.2.1 E.ok.2.2.1 h.2.1 (az_one_eq_centralElementAtPlace (D := D) ▸ h.2.2.1), ⟨g, by_contra fun e => h0 (h.2.1 g e), h0⟩,
    fun V hV => have := E.n0.2 fun e => hV ⟨V, e, rfl⟩; ⟨this, h.2.2.2 V this⟩⟩
end AffineGenericHypotheses
theorem prod_lastCoordUnit (a : (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ) : ∏ i, LastCoordUnit k a i = a := by simp [LastCoordUnit]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
