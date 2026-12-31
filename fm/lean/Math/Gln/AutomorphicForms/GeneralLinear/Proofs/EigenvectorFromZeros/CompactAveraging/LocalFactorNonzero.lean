import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.CompactAveraging.CharacterCompatibility
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.CoefficientFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactAveragingTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_on near_mono near_one comm_on co_lev)
open GeneralLinearForms.Proofs₂.OneRowCutoff (near_mul near_inv)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

abbrev MixedLevelQuotient (C : AdelicGLComponentProperties k m) (S T : Finset (Pl k)) (u₀ : Pl k) (J : Subgroup (GL (Fin m) (u₀.adicCompletion k)))
    (M : (Ad k)ˣ) : Type := MixedLevelSubgroup T u₀ J ⧸ (NN C S M).subgroupOf (MixedLevelSubgroup T u₀ J)

def rp {C : AdelicGLComponentProperties k m} {S T : Finset (Pl k)} {u₀ : Pl k} {J : Subgroup (GL (Fin m) (u₀.adicCompletion k))}
    {M : (Ad k)ˣ} (q : MixedLevelQuotient C S T u₀ J M) : G k m := ((q.out : MixedLevelSubgroup T u₀ J) : G k m)

theorem representative_mem_mixedLevelSubgroup {C : AdelicGLComponentProperties k m} {S T : Finset (Pl k)} {u₀ : Pl k} {J : Subgroup (GL (Fin m) (u₀.adicCompletion k))}
    {M : (Ad k)ˣ} (q : MixedLevelQuotient C S T u₀ J M) : rp q ∈ MixedLevelSubgroup T u₀ J := (q.out : MixedLevelSubgroup T u₀ J).2

theorem near_representative_one {C : AdelicGLComponentProperties k m} {S T : Finset (Pl k)} {u₀ : Pl k} {J : Subgroup (GL (Fin m) (u₀.adicCompletion k))}
    {M : (Ad k)ˣ} : Near S 0 M (rp (((1 : MixedLevelSubgroup T u₀ J) : MixedLevelQuotient C S T u₀ J M))) := by
  have h : ((((1 : MixedLevelSubgroup T u₀ J) : MixedLevelQuotient C S T u₀ J M)).out : MixedLevelQuotient C S T u₀ J M) = ((1 : MixedLevelSubgroup T u₀ J) : MixedLevelQuotient C S T u₀ J M) :=
    QuotientGroup.out_eq' _
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
  have h2 := (NN C S M).inv_mem h
  have h3 : rp (((1 : MixedLevelSubgroup T u₀ J) : MixedLevelQuotient C S T u₀ J M)) ∈ NN C S M := by simpa [rp] using h2
  exact h3

theorem on_of_mem_KK {S T : Finset (Pl k)} {u₀ : Pl k} {J : Subgroup (GL (Fin m) (u₀.adicCompletion k))} (hT : T ⊆ S)
    (h0 : u₀ ∈ S) {κ : G k m} (h : κ ∈ MixedLevelSubgroup T u₀ J) : IsTrivialOffPlaces S κ :=
  ⟨h.1, fun v hv => h.2.2.2 v (fun e => hv (by simpa [e] using h0)) fun e => hv (by simpa using hT e)⟩

theorem supportedOn_adelicBlockEmbed₂ {S : Finset (Pl k)} {κ : G k m} (h : IsTrivialOffPlaces S κ) : IsTrivialOffPlaces S (uh κ : G k (m + 1)) :=
  ⟨by rw [archComponent_adelicBlockEmbed, h.1, map_one], fun v hv => by rw [localComponent_adelicBlockEmbed₂, h.2 v hv, map_one]⟩

section ty
variable {c : k} {S T : Finset (Pl k)} {u₀ : Pl k} {δ ϖ₀ : (u₀.adicCompletion k)ˣ}
    {J : Subgroup (GL (Fin m) (u₀.adicCompletion k))} {χ : GL (Fin m) (u₀.adicCompletion k) → ℂ}
    {g₀ : GL (Fin m) (u₀.adicCompletion k)} {M₀ M₁ : (Ad k)ˣ}

theorem chi_one (Ty : SimpleSupercuspidalTypeProps u₀ δ ϖ₀ J χ g₀) : χ 1 = 1 := by
  have h1 := (Ty.mul 1 (one_mem _)).2.2 1 (one_mem _)
  have h2 := (Ty.mul 1 (one_mem _)).1
  rw [mul_one] at h1
  have h3 : χ 1 ≠ 0 := fun e => by rw [e, norm_zero] at h2; exact zero_ne_one h2
  exact (mul_right_cancel₀ h3 (by rw [one_mul]; exact h1)).symm

theorem nn_chi (Ty : SimpleSupercuspidalTypeProps u₀ δ ϖ₀ J χ g₀) (hD : Deep c S u₀ δ ϖ₀ m M₀) (hM : ∀ u, ‖pv u M₁.val‖ ≤ ‖pv u M₀.val‖)
    {n : G k m} (hn : Near S 0 M₁ n) : gv u₀ n ∈ J ∧ χ (gv u₀ n) = 1 := by
  obtain ⟨i1, i2⟩ := hD.2.2 (gv u₀ n) (hn.2.2 u₀).1 fun a b => ((hn.2.2 u₀).2 a b).trans (hM u₀)
  exact ⟨(Ty.mem _).2 ⟨1, i1⟩, by rw [Ty.val 1 _ i1, i2]⟩

theorem twisted_level_sum_equivariant (Ty : SimpleSupercuspidalTypeProps u₀ δ ϖ₀ J χ g₀) (hD : Deep c S u₀ δ ϖ₀ m M₀) (hM : ∀ u, ‖pv u M₁.val‖ ≤ ‖pv u M₀.val‖)
    (C : AdelicGLComponentProperties k m) [Fintype (MixedLevelQuotient C S T u₀ J M₁)] (F : G k (m + 1) → ℂ)
    (hF : ∀ n, Near S 0 M₁ n → ∀ g, F (g * uh n) = F g) {x : G k m} (hx : x ∈ MixedLevelSubgroup T u₀ J) (g : G k (m + 1)) :
    ∑ q : MixedLevelQuotient C S T u₀ J M₁, conj (χ (gv u₀ (rp q))) * F (g * uh x * uh (rp q)) =
      χ (gv u₀ x) * ∑ q : MixedLevelQuotient C S T u₀ J M₁, conj (χ (gv u₀ (rp q))) * F (g * uh (rp q)) := by
  have h := mean_eq (MixedLevelSubgroup T u₀ J) (NN C S M₁) (fun h => conj (χ (gv u₀ h)) * F (g * uh h)) (fun y hy n hn => by
    obtain ⟨j1, j2⟩ := nn_chi Ty hD hM hn
    show conj (χ (gv u₀ (y * n))) * F (g * uh (y * n)) = _
    rw [map_mul, (Ty.mul _ hy.2.1).2.2 _ j1, j2, mul_one, map_mul, ← mul_assoc, hF n hn]) x hx
  have h' : ∑ q : MixedLevelQuotient C S T u₀ J M₁, conj (χ (gv u₀ (x * rp q))) * F (g * uh (x * rp q)) =
      ∑ q : MixedLevelQuotient C S T u₀ J M₁, conj (χ (gv u₀ (rp q))) * F (g * uh (rp q)) := h
  rw [← h', Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, (Ty.mul _ hx.2.1).2.2 _ (representative_mem_mixedLevelSubgroup q).2.1, map_mul, map_mul, ← mul_assoc g, ← mul_assoc, ← mul_assoc,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, (Ty.mul _ hx.2.1).1]
  simp

end ty

theorem aS_val {c : k} {U : Set (G k (m + 1))} {h : G k m} (hne : aS c U h ≠ 0) :
    ∃ b η, Uni b ∧ η ∈ U ∧ uh h = b * η ∧ aS c U h = psi (algebraMap k (Ad k) c * sup 0 b) := by
  by_cases E : ∃ b : G k (m + 1), Uni b ∧ ∃ η ∈ U, uh h = b * η
  · obtain ⟨hb, η, hη, e⟩ := E.choose_spec
    exact ⟨_, η, hb, hη, e, by rw [aS, dif_pos E]⟩
  · exact absurd (by rw [aS, dif_neg E]) hne

theorem aS_ne (P : St_psi) {c : k} {U : Set (G k (m + 1))} {h : G k m}
    (E : ∃ b : G k (m + 1), Uni b ∧ ∃ η ∈ U, uh h = b * η) : aS c U h ≠ 0 := by
  rw [aS, dif_pos E]
  intro e
  have := (P k).2.1 (algebraMap k (Ad k) c * sup 0 E.choose)
  rw [e, norm_zero] at this
  exact zero_ne_one this

end GeneralLinearForms.Proofs₂.CompactAveragingTheorem
