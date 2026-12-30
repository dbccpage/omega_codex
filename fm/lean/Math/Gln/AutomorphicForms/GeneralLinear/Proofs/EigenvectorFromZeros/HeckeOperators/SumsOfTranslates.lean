import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.ModulusProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.Closure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeSumsOfTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.TestVectorExistence GeneralLinearForms.Proofs₂.ClosurePreservation

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def Rep (S' : Finset (Pl k)) (T : (G k (m + 1) → ℂ) → G k (m + 1) → ℂ) : Prop :=
  ∃ μ : G k (m + 1) →₀ ℂ, IsSupportedOnEmbeddedSubgroup S' μ ∧ ∀ F, (∀ u ∈ S', IsSmallerCompactInvariant u F) → (∀ u ∈ S', IsSmallerCompactInvariant u (T F)) ∧ T F = act μ F

theorem rep_id (S' : Finset (Pl k)) : Rep (m := m) S' id :=
  ⟨Finsupp.single 1 1, fun y hy => ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by simpa using Finsupp.support_single_subset hy⟩,
    fun F hF => ⟨hF, by funext g; rw [TestVectorExistence.act_single, mul_one, one_mul]; rfl⟩⟩

theorem rep_comp {S' : Finset (Pl k)} {T T' : (G k (m + 1) → ℂ) → G k (m + 1) → ℂ} (h : Rep S' T) (h' : Rep S' T') : Rep S' (T ∘ T') := by
  obtain ⟨μ, hs, hμ⟩ := h
  obtain ⟨μ', hs', hμ'⟩ := h'
  refine ⟨cv μ μ', supportedInBlock_convolution_of_subset hs hs' (Finset.Subset.refl _) (Finset.Subset.refl _), fun F hF => ?_⟩
  have h1 := hμ' F hF
  have h2 := hμ (T' F) h1.1
  exact ⟨h2.1, by rw [act_convolution_eq_act_act, ← h1.2]; exact h2.2⟩

theorem rep_iter {S' : Finset (Pl k)} {T : (G k (m + 1) → ℂ) → G k (m + 1) → ℂ} (h : Rep S' T) (n : ℕ) : Rep S' T^[n] := by
  induction n with
  | zero => exact rep_id S'
  | succ n ih => rw [Function.iterate_succ]; exact rep_comp ih h

theorem rep_foldr {ι : Type} {S' : Finset (Pl k)} (e : ι → (G k (m + 1) → ℂ) → G k (m + 1) → ℂ) (n : ι → ℕ) (L : List ι) (h : ∀ i ∈ L, Rep S' (e i)) :
    Rep S' fun F => L.foldr (fun i G => (e i)^[n i] G) F := by
  induction L with
  | nil => exact rep_id S'
  | cons i L ih =>
    exact rep_comp (rep_iter (h i (List.mem_cons_self)) (n i)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem rep_sum {κ : Type} {S' : Finset (Pl k)} (s : Finset κ) (c : κ → ℂ) (T : κ → (G k (m + 1) → ℂ) → G k (m + 1) → ℂ) (h : ∀ i, Rep S' (T i)) :
    Rep S' fun F g => ∑ i ∈ s, c i * T i F g := by
  choose μ hs hμ using h
  refine ⟨∑ i ∈ s, cv (Finsupp.single 1 (c i)) (μ i), fun y hy => ?_, fun F hF => ⟨fun u hu κ hκ g => ?_, ?_⟩⟩
  · have h1 := Finsupp.support_finsetSum hy
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, _, h1⟩ := h1
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_convolution h1
    have : a = 1 := by simpa using Finsupp.support_single_subset ha
    rw [this, one_mul]; exact hs i b hb
  · exact Finset.sum_congr rfl fun i _ => by rw [((hμ i F hF).1 u hu) κ hκ g]
  · funext g
    rw [act_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_convolution_eq_act_act, TestVectorExistence.act_single, mul_one, (hμ i F hF).2]

theorem rep_mono (c : St_cmp) {S₁ S' : Finset (Pl k)} {T : (G k (m + 1) → ℂ) → G k (m + 1) → ℂ} (h : Rep S₁ T) (s : S₁ ⊆ S') : Rep S' T := by
  obtain ⟨μ, hs, hμ⟩ := h
  refine ⟨μ, supportedInBlock_mono hs s, fun F hF => ?_⟩
  have h1 := hμ F fun u hu => hF u (s hu)
  refine ⟨fun u hu => ?_, h1.2⟩
  by_cases hu1 : u ∈ S₁
  · exact h1.1 u hu1
  · rw [h1.2]; exact localCompactInvariance_act c hs hu1 (hF u hu)

theorem elementaryHecke_eq_sum_translates (c : St_cmp) (hE : HeckeSumsFiniteRepresentatives) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (hϖ : Unif u ϖ) (i : ℕ) (hi : i ≤ m) : Rep (m := m) {u} (ep u ϖ i) := by
  obtain ⟨s, _, -, -, h⟩ := hE k m u ϖ i hϖ hi
  refine ⟨∑ x ∈ s, Finsupp.single (uh (finitePlaceEmbedding u x)) (((√(q u) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹), fun y hy => ?_, fun F hF => ?_⟩
  · have h1 := Finsupp.support_finsetSum hy
    rw [Finset.mem_biUnion] at h1
    obtain ⟨x, _, h1⟩ := h1
    exact ⟨finitePlaceEmbedding u x, ⟨((c k m).jF u x).1, fun w hw => ((c k m).jF u x).2.2 w (by simpa using hw)⟩, by simpa using Finsupp.support_single_subset h1⟩
  · have hK := hF u (Finset.mem_singleton_self u)
    refine ⟨fun w hw => by rw [Finset.mem_singleton] at hw; subst hw; exact (h F hK).1, ?_⟩
    funext g
    rw [act_sum_apply]
    unfold ep
    rw [((h F hK).2.2 g).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => (TestVectorExistence.act_single _ _ _ _).symm

theorem main : AdelicBasicFactsHold → HeckeSumsFiniteRepresentatives → HeckePolynomialsAreTranslateSums := by
  intro kit hE k _ _ m u u' ϖ ϖ' hϖ hϖ' _
  have c := kit.cmp
  refine ⟨fun P => ?_, fun P => ?_⟩
  · obtain ⟨μ, hs, hμ⟩ := rep_sum (S' := {u}) P.support (fun n => P.coeff n)
      (fun n F => (List.finRange m).foldr (fun i G => (ep u ϖ (i.val + 1))^[n i] G) F)
      (fun n => rep_foldr (fun i : Fin m => ep u ϖ (i.val + 1)) n _ fun i _ => elementaryHecke_eq_sum_translates c hE u ϖ hϖ _ i.isLt)
    exact ⟨μ, hs, fun F hF => ⟨(hμ F fun w hw => by rw [Finset.mem_singleton] at hw; exact hw ▸ hF).1 u (Finset.mem_singleton_self u),
      (hμ F fun w hw => by rw [Finset.mem_singleton] at hw; exact hw ▸ hF).2⟩⟩
  · have s1 : ({u} : Finset (Pl k)) ⊆ {u, u'} := by intro x hx; rw [Finset.mem_singleton] at hx; simp [hx]
    have s2 : ({u'} : Finset (Pl k)) ⊆ {u, u'} := by intro x hx; rw [Finset.mem_singleton] at hx; simp [hx]
    obtain ⟨μ, hs, hμ⟩ := rep_sum (S' := {u, u'}) P.support (fun n => P.coeff n)
      (fun n F => (L2 m).foldr (fun i G => (Sum.elim (fun i : Fin m => ep u ϖ (i.val + 1)) (fun i : Fin m => ep u' ϖ' (i.val + 1)) i)^[n i] G) F)
      (fun n => rep_foldr _ n _ fun i _ => by
        rcases i with i | i
        · exact rep_mono c (elementaryHecke_eq_sum_translates c hE u ϖ hϖ _ i.isLt) s1
        · exact rep_mono c (elementaryHecke_eq_sum_translates c hE u' ϖ' hϖ' _ i.isLt) s2)
    refine ⟨μ, hs, fun F hF hF' => ?_⟩
    have h := hμ F fun w hw => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hF
      · exact hF'
    exact ⟨h.1 u (by simp), h.1 u' (by simp), h.2⟩

end GeneralLinearForms.Proofs₂.HeckeSumsOfTranslates
