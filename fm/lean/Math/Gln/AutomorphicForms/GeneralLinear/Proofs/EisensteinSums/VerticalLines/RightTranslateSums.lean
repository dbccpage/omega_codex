import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffFiniteExpansion
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicStability
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicMeanGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.LocalRayVector (act_def orbit_fin cont_act inv_act)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1)
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (map_up)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem act_smul (s : ℂ) (μ : G k n →₀ ℂ) (φ : G k n → ℂ) (g : G k n) : act (s • μ) φ g = act μ φ g * s := by
  unfold act
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem sat_act (hc : St_cmp) (hcos : St_cos) {w : Pl k} (μ : G k n →₀ ℂ)
    (hμ : ∀ y ∈ μ.support, gv w y = 1) {φ : G k n → ℂ} {a : Multiset ℂ} (h : Sat w φ a) : Sat w (act μ φ) a := by
  refine ⟨h.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [act_def, act_def]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [mul_assoc, ← comm1 hc (hμ y hy), ← mul_assoc, h.2.1 κ hκ]
  · have hf := orbit_fin hcos w i ϖ hϖ hi
    simp only [hecke, act_def]
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have := h.2.2 ϖ hϖ i hi (g * y)
    simp only [hecke] at this
    rw [finsum_mem_eq_finite_toFinset_sum _ hf] at this
    rw [mul_left_comm, ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc g, ← comm1 hc (hμ y hy), ← mul_assoc]

theorem sat_mul (hc : St_cmp) (hcos : St_cos) {w : Pl k} (μ : G k n →₀ ℂ)
    (hμ : ∀ y ∈ μ.support, gv w y = 1) {φ : G k n → ℂ} {a : Multiset ℂ} (h : Sat w φ a) (s : ℂ) :
    Sat w (fun g => act μ φ g * s) a := by
  have : (fun g => act μ φ g * s) = act (s • μ) φ := by funext g; rw [act_smul]
  rw [this]
  exact sat_act hc hcos _ (fun y hy => hμ y (Finsupp.support_smul hy)) h

theorem archComponent_eq_one_of_norm_sub_le_zero {y : G k n} (h : ‖(glInfiniteComponent y).val - 1‖ ≤ 0) : glInfiniteComponent y = 1 :=
  Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h))

theorem archEmbed_mul_comm (hc : AdelicGLComponentProperties k n) {η : G k n} (h : glInfiniteComponent η = 1) (y : GL (Fin n) (EE k)) : jE y * η = η * jE y := by
  refine hc.ext _ _ ?_ fun v => ?_
  · rw [map_mul, map_mul, h, one_mul, mul_one]
  · rw [map_mul, map_mul, (hc.jE y).2 v, one_mul, mul_one]

theorem lev_act (hc : AdelicGLComponentProperties k n) {c : k} {S : Finset (Pl k)} {M₀ M : (Ad k)ˣ} {l₀ l : ℕ} {μ : G k n →₀ ℂ} {U : Set (G k n)}
    (D : UnipotentCutoffData c S M₀ l₀ l μ M U) {Φ : G k n → ℂ} (cΦ : Continuous Φ) (lΦ : Lev Set.univ M₀ Φ) : Lev Set.univ M (act μ Φ) := by
  refine hc.lev _ _ _ (cont_act μ cΦ) fun v _ => ?_
  by_cases hv : v ∈ S
  · have h1 : Lev (S : Set (Pl k)) M (act μ Φ) :=
      D.lev Φ fun y g hy => lΦ y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩
    exact fun y g hy => h1 y g ⟨hy.1, fun u hu => hy.2.1 u (fun e => hu (by rw [Set.mem_singleton_iff.1 e]; exact hv)), hy.2.2⟩
  · intro y g hy
    rw [act_def, act_def]
    refine Finset.sum_congr rfl fun η hη => ?_
    have cm : y * η = η * y := by
      refine hc.ext _ _ ?_ fun u => ?_
      · rw [map_mul, map_mul, archComponent_eq_one_of_norm_sub_le_zero hy.1, (D.supp η hη).1.1]
      · rw [map_mul, map_mul]
        by_cases hu : u = v
        · subst hu; rw [(D.supp η hη).1.2 u (by simpa using hv), one_mul, mul_one]
        · rw [hy.2.1 u (by simpa using hu), one_mul, mul_one]
    rw [mul_assoc, cm, ← mul_assoc, lΦ y _ ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu,
      fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans (D.le u)⟩⟩]

theorem norm_act_le_height_pow (ht : AdelicHeightRules k n) (μ : G k n →₀ ℂ) {Φ : G k n → ℂ} {K : ℝ} {r : ℕ} (h : ∀ g, ‖Φ g‖ ≤ K * hh g ^ r) (g : G k n) :
    ‖act μ Φ g‖ ≤ |K| * (∑ η ∈ μ.support, ‖μ η‖ * hh η ^ r) * hh g ^ r := by
  have p : ∀ x : G k n, 0 ≤ hh x := fun x => zero_le_one.trans (ht.one x).1
  rw [act_def, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ => ?_)
  rw [norm_mul]
  have h1 : ‖Φ (g * η)‖ ≤ |K| * (hh g ^ r * hh η ^ r) := by
    refine (h _).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg (p _) r)).trans ?_
    rw [← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p _) ((ht.one g).2.2.2 η) r) (abs_nonneg K)
  calc ‖μ η‖ * ‖Φ (g * η)‖ ≤ ‖μ η‖ * (|K| * (hh g ^ r * hh η ^ r)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring

theorem norm_act_mul_sub_le_of_near (hc : AdelicGLComponentProperties k n) (ht : AdelicHeightRules k n) (μ : G k n →₀ ℂ) (hμ : ∀ y ∈ μ.support, glInfiniteComponent y = 1) {Φ : G k n → ℂ} {M : (Ad k)ˣ}
    (lv : Lev Set.univ M (act μ Φ)) {K : ℝ} {r : ℕ}
    (h : ∀ g y, ‖y.val - 1‖ ≤ 1 / 2 → ‖Φ (g * jE y) - Φ g‖ ≤ K * hh g ^ r * ‖y.val - 1‖) (g₀ y : G k n) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hy : Near Set.univ δ M y) : ‖act μ Φ (g₀ * y) - act μ Φ g₀‖ ≤ |K| * (∑ η ∈ μ.support, ‖μ η‖ * hh (g₀ * η) ^ r) * δ := by
  have p : ∀ x : G k n, 0 ≤ hh x := fun x => zero_le_one.trans (ht.one x).1
  have e1 : act μ Φ (g₀ * y) = act μ Φ (g₀ * jE (glInfiniteComponent y)) := by
    have : g₀ * y = g₀ * jE (glInfiniteComponent y) * ((jE (glInfiniteComponent y))⁻¹ * y) := by group
    rw [this]
    refine lv _ _ ⟨?_, fun u hu => absurd (Set.mem_univ u) hu, fun u => ?_⟩
    · rw [map_mul, map_inv, (hc.jE _).1, inv_mul_cancel]; simp
    · rw [map_mul, map_inv, (hc.jE _).2 u, inv_one, one_mul]; exact hy.2.2 u
  rw [e1, act_def, act_def, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun η hη => ?_)
  rw [← mul_sub, norm_mul, mul_assoc g₀, archEmbed_mul_comm hc (hμ η hη), ← mul_assoc]
  have h1 : ‖Φ (g₀ * η * jE (glInfiniteComponent y)) - Φ (g₀ * η)‖ ≤ |K| * hh (g₀ * η) ^ r * δ := by
    refine (h _ _ (hy.1.trans hδ)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg (p _) r)) hy.1 (norm_nonneg _)
      (mul_nonneg (abs_nonneg K) (pow_nonneg (p _) r))
  calc _ ≤ ‖μ η‖ * (|K| * hh (g₀ * η) ^ r * δ) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring

theorem cen_act (μ : G k n →₀ ℂ) {Φ : G k n → ℂ} {t : G k n} {w : ℂ} (h : ∀ g, Φ (t * g) = w * Φ g) (g : G k n) :
    act μ Φ (t * g) = w * act μ Φ g := by
  rw [act_def, act_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [mul_assoc, h]; ring

theorem trivialOn_partAway (S : Finset (Pl k)) (g : G k n) : IsTrivialAtInfinityAndOn S (cO S g) := by
  unfold cO
  split_ifs with h
  · exact ⟨h.choose_spec.1, fun v hv => by rw [h.choose_spec.2 v, if_pos hv]⟩
  · exact ⟨map_one _, fun v _ => map_one _⟩

theorem off_up (S : Finset (Pl k)) (h : G k m) {x : G k (m + 1)} (hx : IsTrivialAtInfinityAndOn S x) : IsTrivialAtInfinityAndOn S (up m.le_succ (cO S h) * x) := by
  have e1 : glInfiniteComponent (up m.le_succ (cO S h)) = up m.le_succ (glInfiniteComponent (cO S h)) := map_up _ _ _
  have e2 : ∀ v, gv v (up m.le_succ (cO S h)) = up m.le_succ (gv v (cO S h)) := fun v => map_up _ _ _
  refine ⟨?_, fun v hv => ?_⟩
  · rw [map_mul, e1, (trivialOn_partAway S h).1, hx.1, map_one, one_mul]
  · rw [map_mul, e2, (trivialOn_partAway S h).2 v hv, hx.2 v hv, map_one, one_mul]

end GeneralLinearForms.Proofs₂.HolomorphicMeanGluing
