import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.LatticeConjugation

namespace AbsoluteGrothendieck.W80.Ps
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ps_chi_one : chi p 1 = 1 := by simp [chi]

theorem ps_chi_ne (τ : padicAbsGaloisGroup p) : chi p τ ≠ 0 :=
  ((padicCyclotomicChar τ).isUnit.map (GaussFieldAbelConverse.zc p)).ne_zero

theorem ps_tate (hp : p ≠ 2) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (c : ℂ_[p])
    (hc : ∀ τ ∈ H, chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • c = c) : c = 0 := by
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  refine AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.eq_zero_of_tateTwist_invariant hp3 H hH (m := 1) one_ne_zero c fun u hu => ?_
  rw [zpow_one]
  exact hc u hu

theorem ps_orbit {Γ Y : Type*} [Group Γ] (St : Subgroup Γ) (g : Γ) (T : Finset Y) (R : ℕ) (hT : T.card ≤ R)
    (f : ℕ → Y) (hf : ∀ n, f n ∈ T) (h : ∀ m n, f m = f n → (g ^ m)⁻¹ * g ^ n ∈ St) : g ^ R.factorial ∈ St := by
  have key : ∀ m n, m < n → n ≤ R → f m = f n → g ^ R.factorial ∈ St := by
    intro m n hmn hn e
    have h1 := h m n e
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
    rw [pow_add, inv_mul_cancel_left] at h1
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (m := d) (n := R) (by omega) (by omega)
    rw [hc, pow_mul]
    exact St.pow_mem h1 c
  obtain ⟨m, hm, n, hn, hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (R + 1)) (t := T) (by rw [Finset.card_range]; omega) (f := f) fun n _ => hf n
  rw [Finset.mem_range] at hm hn
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key m n h1 (by omega) e
  · exact key n m h1 (by omega) e.symm

section
variable {g : ℕ} (G : GaussField₂ p g)
def ps_Th (a : Fin g → ℂ_[p]) : G.CC := ∑ j, G.θ j * G.io (a j)

theorem ps_Th_add (a b : Fin g → ℂ_[p]) : ps_Th G (a + b) = ps_Th G a + ps_Th G b := by
  simp [ps_Th, mul_add, Finset.sum_add_distrib]

theorem ps_Th_map (γ : RingAut G.CC) (N : Matrix (Fin g) (Fin g) ℂ_[p]) (hio : ∀ a, γ (G.io a) = G.io a)
    (hθ : ∀ j, γ (G.θ j) = ∑ l, G.θ l * G.io (N l j)) (a : Fin g → ℂ_[p]) :
    γ (ps_Th G a) = ps_Th G (N.mulVec a) := by
  simp only [ps_Th, map_sum, map_mul, hio, hθ, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

theorem ps_Th_one (j : Fin g) : ∑ l, G.θ l * G.io ((1 : Matrix (Fin g) (Fin g) ℂ_[p]) l j) = G.θ j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [Matrix.one_apply_ne hl]
  · simp

theorem ps_fix (γ : RingAut G.CC) (hn : ∀ a, ‖γ a‖ = ‖a‖) (hio : ∀ a, γ (G.io a) = G.io a)
    (hθ : ∀ j, γ (G.θ j) = G.θ j) : ∀ a ∈ G.FF, γ a = a := by
  intro a ha
  have hc : Continuous γ := (AddMonoidHomClass.isometry_of_norm γ hn).continuous
  have h1 : Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ) ≤
      RingHom.eqLocusField γ.toRingHom (RingHom.id _) := by
    refine Subfield.closure_le.mpr ?_
    rintro x (hx | ⟨j, rfl⟩)
    · obtain ⟨b, rfl⟩ := (G.memIffMemRangeEmbedding x).mp hx
      exact hio b
    · exact hθ j
  have h2 : (G.FF : Set G.CC) ⊆ {x | γ x = x} := by
    rw [G.FF_eq]
    exact closure_minimal (fun x hx => h1 hx) (isClosed_eq hc continuous_id)
  exact h2 ha
end

section
variable {X : Ctx p} {M : Mod X} (z : Pt M)
def ps_f (w : X.F) : Fin (M.d + 1) → ℂ_[p] := fun j => form (z.c j) (M.ab w)

theorem ps_f_mul {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : ps_f z (v * w) = ps_f z v + ps_f z w := by
  funext j
  simp only [ps_f, Sex.isHom_apply_mul (Sex.isHom_and_surjective_abelianisation M).1 hv hw, Eta.et_form_add, Pi.add_apply]

theorem ps_f_conj {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : ps_f z (v * w * v⁻¹) = ps_f z w := by
  funext j
  simp only [ps_f, Sex.isHom_apply_conj₂ (Sex.isHom_and_surjective_abelianisation M).1 hv hw]

theorem ps_beta (w : X.F) : z.β (M.ab w) = ps_Th z.G (ps_f z w) := rfl

theorem ps_ind (la : Fin (M.d + 1) → ℂ_[p]) (h : ∀ w ∈ M.V, ∑ j, la j * ps_f z w j = 0) : la = 0 := by
  funext j
  refine Fintype.linearIndependent_iff.mp z.c_ind la ?_ j
  funext i
  obtain ⟨w, hw, e⟩ := (Sex.isHom_and_surjective_abelianisation M).2 (Pi.single i 1)
  have h1 := h w hw
  have h2 : ∀ j, ps_f z w j = z.c j i := by
    intro j
    simp only [ps_f, e, form]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  simpa [h2, Finset.sum_apply] using h1

theorem ps_uniq {N N' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]} (l : Fin (M.d + 1))
    (h : ∀ w ∈ M.V, N.mulVec (ps_f z w) l = N'.mulVec (ps_f z w) l) (j : Fin (M.d + 1)) : N l j = N' l j := by
  have h1 := ps_ind z (fun j => N l j - N' l j) fun w hw => by
    have h2 := h w hw
    simp only [Matrix.mulVec, dotProduct] at h2
    simp only [sub_mul, Finset.sum_sub_distrib, h2, sub_self]
  exact sub_eq_zero.mp (congrFun h1 j)
end

end
end AbsoluteGrothendieck.W80.Ps
