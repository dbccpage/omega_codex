import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.Grading
set_option autoImplicit false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading
open ArtinGalois.AW ArtinGalois.AW.Places

instance grpBorelF (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩
instance grpCpt (n : ℕ) (sp : Prop) : CompactSpace (grp n sp) := ArtinGaloisProofs.A6Grp.cpt n sp
instance matrixSecondCountable (n : ℕ) : SecondCountableTopology (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin (2 * n + 1) → Fin (2 * n + 1) → ℂ))
instance secondCountableTopology_unitary (n : ℕ) : SecondCountableTopology (OddUnitaryGroup n) :=
  TopologicalSpace.Subtype.secondCountableTopology (OddUnitaryGroup n : Set (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ))
instance secondCountableTopology_grp (n : ℕ) (sp : Prop) : SecondCountableTopology (grp n sp) :=
  TopologicalSpace.Subtype.secondCountableTopology (grp n sp : Set (OddUnitaryGroup n))

theorem basis (n : ℕ) (sp : Prop) (μ : Measure (grp n sp)) (hp : IsProbabilityMeasure μ)
    (hi : μ.IsMulLeftInvariant) (L : ℕ) :
    ∃ (d : ℕ) (e : Fin d → grp n sp → ℂ) (j : Fin d → ℕ), (∀ a, j a ≤ L ∧ e a ∈ ArtinGalois.BalanceStatements.Deg n sp (j a)) ∧
      (∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0) ∧
      (∀ k ≤ L, ArtinGalois.BalanceStatements.Deg n sp k = Submodule.span ℂ (e '' {a | j a ≤ k})) ∧
      (∀ k x, ∑ a ∈ Finset.univ.filter (j · = k), ‖e a x‖ ^ 2 = (Finset.univ.filter (j · = k)).card) := by
  obtain ⟨K, hK⟩ := ArtinGalois.MeanValueTheory.kernLoc_holds (Fintype.card (EntryConjugateIndex n)) 1 one_pos
  obtain ⟨d, e, j, h1, h2, h3, h4, -⟩ :=
    hK (grp n sp) μ 2 (ArtinGalois.BalanceStatements.Deg n sp) (fun _ => 1) (graded (n := n) (sp := sp) 2 le_rfl) L
  exact ⟨d, e, j, h1, h2, h3, h4⟩

variable {n : ℕ} {sp : Prop}

lemma entry_mem (a b : Fin (2 * n + 1)) : (fun g : grp n sp => g.val.val a b) ∈ PS n sp 1 := by
  simpa [cf] using entryCoordinate_mem_polynomialSpace (n := n) (sp := sp) (a, b, false)

lemma pow_entry_mem (m : ℕ) (a b : Fin (2 * n + 1)) : (fun g : grp n sp => (g.val.val ^ m) a b) ∈ PS n sp m := by
  induction m generalizing a b with
  | zero =>
    by_cases h : a = b
    · subst h; convert one_mem_polynomialSpace (n := n) (sp := sp) 0 using 1; funext g; simp
    · convert Submodule.zero_mem (PS n sp 0) using 1; funext g; simp [Matrix.one_apply_ne h]
  | succ m ih =>
    have : (fun g : grp n sp => (g.val.val ^ (m + 1)) a b) =
        ∑ k, (fun g : grp n sp => (g.val.val ^ m) a k) * (fun g : grp n sp => g.val.val k b) := by
      funext g; simp [pow_succ, Matrix.mul_apply, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => mul_mem_polynomialSpace (ih a k) (entry_mem k b)

lemma trace_pow_mem (c : ℂ) (m : ℕ) : (fun g : grp n sp => ((c • g.val.val) ^ m).trace) ∈ PS n sp m := by
  have : (fun g : grp n sp => ((c • g.val.val) ^ m).trace) =
      ∑ a, (c ^ m) • (fun g : grp n sp => (g.val.val ^ m) a a) := by
    funext g; simp [smul_pow, Matrix.trace, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (pow_entry_mem m a a)

lemma trace_pow_mem' (m : ℕ) : (fun g : grp n sp => (g.val.val ^ m).trace) ∈ PS n sp m := by
  simpa using trace_pow_mem (n := n) (sp := sp) 1 m

lemma conj_trace_pow_mem (c : ℂ) (m : ℕ) :
    (fun g : grp n sp => conj (((c • g.val.val) ^ m).trace)) ∈ PS n sp m :=
  star_mem_polynomialSpace (trace_pow_mem c m)

variable {B : Base} (W : TowerWithFamilies B)

def xl (i : W.Fam) (p : B.P) (z : grp W.n (B.split (pl p))) : ℂ := W.x i p (Function.update 1 (pl p) z)

lemma coordinate_eq_localCoordinate (i : W.Fam) (p : B.P) (g : W.K) : W.x i p g = xl W i p (g (pl p)) := by
  unfold xl TowerWithFamilies.x TowerWithFamilies.tracePowerAtPrime
  simp

lemma xl_mem_PS (i : W.Fam) (p : B.P) : xl W i p ∈ PS W.n (B.split (pl p)) (deg p) := by
  have hd : 1 ≤ deg p := p.1.2.2.pos
  have hc : (fun _ : grp W.n (B.split (pl p)) => mu p) ∈ PS W.n (B.split (pl p)) (deg p) := by
    convert Submodule.smul_mem _ (mu p) (one_mem_polynomialSpace (n := W.n) (sp := B.split (pl p)) (deg p)) using 1
    funext z; simp
  have ht : (fun z : grp W.n (B.split (pl p)) => W.tracePowerAtPrime i p (Function.update 1 (pl p) z)) ∈
      PS W.n (B.split (pl p)) (deg p) := by
    unfold TowerWithFamilies.tracePowerAtPrime
    simp only [Function.update_self]
    by_cases hs : B.split (pl p)
    · simp only [hs, if_true]
      by_cases hb : p.1.2.1 = true
      · simp only [hb, if_true]; exact conj_trace_pow_mem _ _
      · simp only [hb]; exact trace_pow_mem _ _
    · simp only [hs, if_false]; exact trace_pow_mem' _
  have : xl W i p = ((Real.sqrt (deg p) : ℂ))⁻¹ • ((fun z : grp W.n (B.split (pl p)) =>
      W.tracePowerAtPrime i p (Function.update 1 (pl p) z)) - fun _ => mu p) := by
    funext z; simp [xl, TowerWithFamilies.x, div_eq_inv_mul]
  rw [this]
  exact Submodule.smul_mem _ _ (sub_mem ht hc)

end ArtinGaloisProofs.CompactGroupHaarGrading
