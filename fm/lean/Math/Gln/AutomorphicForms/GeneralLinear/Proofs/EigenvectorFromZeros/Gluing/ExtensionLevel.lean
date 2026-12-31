import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AutomorphicGluing
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.AutomorphicExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem off_ex (A : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (x : G k n) :
    ∃ o : G k n, glInfiniteComponent o = glInfiniteComponent x ∧ ∀ u, gv u o = if u ∈ S then 1 else gv u x := by
  refine A.ex _ _ ?_
  filter_upwards [A.ae x] with u hu
  split_ifs
  · exact one_mem _
  · exact hu

def off (A : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (x : G k n) : G k n := (off_ex A S x).choose

variable (A : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {M : (Ad k)ˣ}

theorem off_inf (x : G k n) : glInfiniteComponent (off A S x) = glInfiniteComponent x := (off_ex A S x).choose_spec.1
theorem off_in {u : Pl k} (hu : u ∈ S) (x : G k n) : gv u (off A S x) = 1 := by
  rw [off, (off_ex A S x).choose_spec.2 u, if_pos hu]
theorem off_out {u : Pl k} (hu : u ∉ S) (x : G k n) : gv u (off A S x) = gv u x := by
  rw [off, (off_ex A S x).choose_spec.2 u, if_neg hu]
theorem offPart_trivial_on (x : G k n) : Ofs S (off A S x) := fun _ hu => off_in A hu x
theorem off_mul (x y : G k n) : off A S (x * y) = off A S x * off A S y := by
  apply A.ext
  · simp only [map_mul, off_inf]
  · intro u
    by_cases hu : u ∈ S
    · simp only [map_mul, off_in A hu, mul_one]
    · simp only [map_mul, off_out A hu]
theorem off_id {x : G k n} (hx : Ofs S x) : off A S x = x := by
  apply A.ext
  · exact off_inf A x
  · intro u
    by_cases hu : u ∈ S
    · rw [off_in A hu, hx u hu]
    · exact off_out A hu x
theorem offPart_archEmbed (y : GL (Fin n) (EE k)) : off A S (jE y) = jE y := off_id A fun u _ => (A.jE y).2 u
theorem offPart_finEmbed {u : Pl k} (hu : u ∉ S) (y : GL (Fin n) (u.adicCompletion k)) : off A S (finitePlaceEmbedding u y) = finitePlaceEmbedding u y :=
  off_id A fun w hw => (A.jF u y).2.2 w fun e => hu (e ▸ hw)

theorem near_mk {T : Set (Pl k)} {y : G k n} (h1 : glInfiniteComponent y = 1) (h2 : ∀ v ∉ T, gv v y = 1)
    (h3 : ∀ v, gv v y ∈ KO v n ∧ ∀ a b, ‖((gv v y).val - 1) a b‖ ≤ ‖pv v M.val‖) : Near T 0 M y := by
  refine ⟨?_, h2, h3⟩
  rw [h1]; simp

theorem c1 (v : Pl k) : (1 : GL (Fin n) (v.adicCompletion k)) ∈ KO v n ∧
    ∀ a b, ‖((1 : GL (Fin n) (v.adicCompletion k)).val - 1) a b‖ ≤ ‖pv v M.val‖ :=
  ⟨one_mem _, fun a b => by simp⟩

theorem congruent_of_trivial_on {x : G k n} (hx : Ofs S x) : Cong S M x := fun v hv => by rw [hx v hv]; exact c1 v

theorem near_offPart_inv_mul {x : G k n} (hx : Cong S M x) : Near (S : Set (Pl k)) 0 M ((off A S x)⁻¹ * x) := by
  refine near_mk ?_ ?_ ?_
  · simp only [map_mul, map_inv, off_inf, inv_mul_cancel]
  · intro v hv
    have hv' : v ∉ S := by simpa using hv
    simp only [map_mul, map_inv, off_out A hv', inv_mul_cancel]
  · intro v
    by_cases hv : v ∈ S
    · simp only [map_mul, map_inv, off_in A hv, inv_one, one_mul]; exact hx v hv
    · simp only [map_mul, map_inv, off_out A hv, inv_mul_cancel]; exact c1 v

theorem mem_YH_of_ofs {m : ℕ} {x : G k (m + 1)} (hx : Ofs S x) : x ∈ SmallerGroupLocus S := fun u hu => ⟨1, by rw [hx u hu, map_one]⟩

section
variable {m : ℕ} (A : AdelicGLComponentProperties k (m + 1)) (X : Dat k m)

theorem u_inv (H : ∀ γ (g₁ g₂ κ : G k (m + 1)), Ofs X.S g₁ → Ofs X.S g₂ → Near X.S 0 X.M κ → rat γ * g₁ = g₂ * κ → X.B g₁ = X.B g₂)
    (δ : GL (Fin (m + 1)) k) (hδ : Cong X.S X.M (rat δ : G k (m + 1))) (x : G k (m + 1)) :
    X.B (off A X.S (rat δ * x)) = X.B (off A X.S x) := by
  refine (H δ _ _ _ (offPart_trivial_on A x) (offPart_trivial_on A _) (near_offPart_inv_mul A hδ) ?_).symm
  apply A.ext
  · simp only [map_mul, map_inv, off_inf]; group
  · intro u
    by_cases hu : u ∈ X.S
    · simp only [map_mul, map_inv, off_in A hu]; group
    · simp only [map_mul, map_inv, off_out A hu]; group

variable (hw : CongruenceSubgroupWeakApproximation) {Φ' : G k (m + 1) → ℂ}
  (hΦ : ∀ g γ, Cong X.S X.M (rat γ * g) → Φ' g = X.B (off A X.S (rat γ * g)))
include hw hΦ

theorem tr (g : G k (m + 1)) : ∃ o, Ofs X.S o ∧ ∀ z, Cong X.S X.M z → Φ' (g * z) = X.B (o * off A X.S z) := by
  obtain ⟨γ, hγ⟩ := ((hw k (m + 1) X.S X.M).2.2 g).1
  refine ⟨off A X.S (rat γ * g), offPart_trivial_on A _, fun z hz => ?_⟩
  rw [hΦ (g * z) γ (by rw [← mul_assoc]; exact (((hw k (m + 1) X.S X.M).2.2 _).2 hγ).2 _ hz), ← mul_assoc, off_mul]

theorem extension_eq_of_trivial_on (g : G k (m + 1)) (hg : Ofs X.S g) : Φ' g = X.B g := by
  have := hΦ g 1 (by simpa using congruent_of_trivial_on hg)
  rwa [map_one, one_mul, off_id A hg] at this

variable (hb : X.Bas) (hI : ∀ x : G k (m + 1), gv X.v x = 1 → (∀ g, X.Φ (g * x) = X.Φ g) → ∀ g, X.B (g * x) = X.B g)
omit hw hΦ in
include hb hI in
theorem B_off {y : G k (m + 1)} (h3 : ∀ v, gv v y ∈ KO v (m + 1) ∧ ∀ a b, ‖((gv v y).val - 1) a b‖ ≤ ‖pv v X.M.val‖)
    (o : G k (m + 1)) : X.B (o * off A X.S y) = X.B (o * jE (glInfiniteComponent y)) := by
  have e : o * off A X.S y = o * jE (glInfiniteComponent y) * ((jE (glInfiniteComponent y))⁻¹ * off A X.S y) := by group
  rw [e]
  refine hI _ ?_ (fun g => hb.lev _ g (near_mk ?_ (fun v hv => absurd (Set.mem_univ v) hv) fun v => ?_)) _
  · simp only [map_mul, map_inv, (A.jE _).2, off_in A hb.mem, inv_one, one_mul]
  · simp only [map_mul, map_inv, (A.jE _).1, off_inf, inv_mul_cancel]
  · simp only [map_mul, map_inv, (A.jE _).2, inv_one, one_mul]
    by_cases hv : v ∈ X.S
    · rw [off_in A hv]; exact c1 v
    · rw [off_out A hv]; exact h3 v

include hb hI
theorem lev : Lev Set.univ X.M Φ' := by
  intro y g hy
  obtain ⟨o, ho, h⟩ := tr A X hw hΦ g
  have h1 : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
  have e0 := h 1 (hw k (m + 1) X.S X.M).2.1
  rw [mul_one, off_id A (fun u _ => map_one _), mul_one] at e0
  rw [h y (fun v _ => hy.2.2 v), B_off A X hb hI hy.2.2, h1, map_one, mul_one, e0]

end

end GeneralLinearForms.Proofs₂.GluingExtension
