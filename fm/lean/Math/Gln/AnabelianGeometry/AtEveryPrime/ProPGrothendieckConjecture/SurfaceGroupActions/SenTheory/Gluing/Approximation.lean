import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.Approximation
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

private theorem mvPolynomialX_map_eval_entries {C : Type} [CommRing C] {n : ℕ} (T : Matrix (Fin n) (Fin n) C) :
    (Matrix.mvPolynomialX (Fin n) (Fin n) C).map (MvPolynomial.eval fun i => T i.1 i.2) = T := by ext i j; simp [Matrix.mvPolynomialX]

private theorem exists_mvPolynomial_eval_eq_charpoly_coeff {C : Type} [CommRing C] {n : ℕ} (k : ℕ) : ∃ Φ : MvPolynomial (Fin n × Fin n) C, ∀ T : Matrix (Fin n) (Fin n) C, (Φ.eval fun i => T i.1 i.2) = T.charpoly.coeff k :=
  ⟨(Matrix.mvPolynomialX (Fin n) (Fin n) C).charpoly.coeff k, fun T => by rw [← coeff_map, ← Matrix.charpoly_map, mvPolynomialX_map_eval_entries]⟩

private theorem exists_mvPolynomial_eval_eq_aeval_entry {C : Type} [Field C] [CharZero C] {n : ℕ} (f : ℚ[X]) (a b : Fin n) : ∃ Φ : MvPolynomial (Fin n × Fin n) C, ∀ T : Matrix (Fin n) (Fin n) C, (Φ.eval fun i => T i.1 i.2) = aeval T f a b :=
  ⟨aeval (Matrix.mvPolynomialX (Fin n) (Fin n) C) f a b, fun T => by
    have := aeval_algHom_apply (MvPolynomial.eval fun i : Fin n × Fin n => T i.1 i.2).mapMatrix.toRatAlgHom (Matrix.mvPolynomialX (Fin n) (Fin n) C) f
    rw [RingHom.toRatAlgHom_apply, RingHom.toRatAlgHom_apply, RingHom.mapMatrix_apply, mvPolynomialX_map_eval_entries] at this
    rw [this]; rfl⟩

theorem wi_of_ev_la_un_sn_cv_s1_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → LA → SenOperatorUniqueAtEveryPrime → SenOperatorsOnChartAtEveryPrime → ChartCoverExistsAtEveryPrime → S1AtEveryPrime → ShiftInvarianceOverLineAtEveryPrime := by
  intro _ la un sn cv s1 p _ X hp d S ρ t B rp tr fB ur
  obtain ⟨n, c, co⟩ := cv p X hp t B tr fB
  have cov : ∀ V, V ∈ X.PP t Bᶜ ↔ ∃ i, V ∈ (c i).Y0 := fun V => by rw [← co.2.2.2.1, Set.mem_iUnion]
  have u2 : ∀ i, X.IsUnramifiedAtPlaces S ρ ((c i).τ 0) (c i).Y0 := fun i V m s hs => ur V ((cov V).2 ⟨i, m⟩) s (by
    obtain ⟨a, b, e⟩ := co.2.1 i
    obtain ⟨h1, h2⟩ := mem_Fx_insert_Cs_iff.1 hs
    refine mem_Fx_insert_Cs_iff.2 ⟨?_, h2⟩
    rcases e with e | e <;> rw [e] <;> simp [h1, h2])
  have s2 := fun i => sn p X hp (c i) d S ρ rp (u2 i)
  clear sn cv
  choose Θ θ h0 using s2
  have ap := fun i => (h0 i).1
  have h := fun i => (h0 i).2
  have uq := fun V (m : V ∈ X.PP t Bᶜ) => un p X hp d S ρ V rp m.1
  have key : ∀ Φ : MvPolynomial (Fin d × Fin d) ℂ_[p], (∀ i, ∀ V ∈ (c i).Y0, ∀ β : ℂ_[p], (Φ.eval fun j => (Θ i V + β • θ i V) j.1 j.2) = Φ.eval fun j => Θ i V j.1 j.2) →
      ∀ V ∈ X.PP t Bᶜ, ∀ W ∈ X.PP t Bᶜ, ∀ T U, X.IsSenOperatorAtValuationAtEveryPrime ρ V T → X.IsSenOperatorAtValuationAtEveryPrime ρ W U → (Φ.eval fun j => T j.1 j.2) = Φ.eval fun j => U j.1 j.2 := fun Φ q V hV W hW T U hT hU => by
    obtain ⟨F, ep⟩ : ∃ F : X.ValuationRings → Matrix (Fin d) (Fin d) ℂ_[p], ∀ V ∈ X.PP t Bᶜ, ∀ T, X.IsSenOperatorAtValuationAtEveryPrime ρ V T → F V = T :=
      ⟨fun V => Classical.epsilon (X.IsSenOperatorAtValuationAtEveryPrime ρ V), fun V m T a => (uq V m).1 _ _ (Classical.epsilon_spec ⟨T, a⟩) a⟩
    rw [← sub_eq_zero, ← norm_le_zero_iff, ← ep V hV T hT, ← ep W hW U hU]
    refine le_of_forall_pos_le_add fun η hη => ?_
    rw [zero_add]
    apply s1 p X hp t B n c (fun V => Φ.eval fun j => F V j.1 j.2) η co (fun i => ?_) V hV W hW
    obtain ⟨f, f1, f2⟩ := exists_approx_mvPolynomial_eval_on_chart (c i) (fun (j : Fin d × Fin d) V => Θ i V j.1 j.2) (fun j => ap i j.1 j.2) Φ η hη
    refine ⟨f, f1, fun V m => ?_⟩
    obtain ⟨β, hβ⟩ := (h i V m).2.1
    beta_reduce
    rw [ep V ((cov V).2 ⟨i, m⟩) _ hβ, q i V m]
    exact f2 V m
  obtain ⟨l1, l2⟩ := la ℂ_[p] d
  have ch : ∀ V ∈ X.PP t Bᶜ, ∀ W ∈ X.PP t Bᶜ, ∀ T U, X.IsSenOperatorAtValuationAtEveryPrime ρ V T → X.IsSenOperatorAtValuationAtEveryPrime ρ W U → T.charpoly = U.charpoly := fun V hV W hW T U hT hU => by
    ext k
    obtain ⟨Φ, e⟩ := exists_mvPolynomial_eval_eq_charpoly_coeff (C := ℂ_[p]) (n := d) k
    exact (e T).symm.trans ((key Φ (fun i V m β => (e _).trans ((congrArg (coeff · k) (l1 _ _ β (h i V m).1).2).trans (e _).symm)) V hV W hW T U hT hU).trans (e U))
  have ch2 : ∀ V ∈ X.PP t Bᶜ, ∀ T, X.IsSenOperatorAtValuationAtEveryPrime ρ V T → ∀ i, ∀ W ∈ (c i).Y0, (Θ i W).charpoly = T.charpoly := fun V hV T hT i W m => by
    obtain ⟨β, hβ⟩ := (h i W m).2.1
    rw [ch V hV W ((cov W).2 ⟨i, m⟩) T _ hT hβ, (l1 _ _ β (h i W m).1).2]
  have ex : ∀ V ∈ X.PP t Bᶜ, ∃ T, X.IsSenOperatorAtValuationAtEveryPrime ρ V T := fun V hV => by
    obtain ⟨i, m⟩ := (cov V).1 hV
    exact ⟨_, (h i V m).2.1.choose_spec⟩
  refine fun V hV => ⟨existsUnique_of_exists_of_unique (ex V hV) (uq V hV).1, fun W hW => ⟨fun T U hT hU => ⟨ch V hV W hW T U hT hU, fun 𝒞 Φ hC iv => ?_⟩, fun w hw => ?_⟩⟩
  · refine key Φ (fun i Z m β => iv _ _ (fun C a => ⟨((h i Z m).2.2 C (hC C a)).1, ((h i Z m).2.2 C (hC C a)).2.smul_right β⟩) (ch2 V hV T hT i Z m) ?_) V hV W hW T U hT hU
    rw [mul_smul_comm, (h i Z m).1, smul_add, smul_mul_assoc]
  · obtain ⟨T, hT, P, hP⟩ := ((uq V hV).2 w).1 hw
    obtain ⟨U, hU⟩ := ex W hW
    obtain ⟨f, hf⟩ := l2 w
    have c1 : T.charpoly = ∏ i, (Polynomial.X - (w i : ℂ_[p][X])) := by
      rw [← Units.eq_mul_inv_iff_mul_eq] at hP
      rw [hP, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]; simp
    refine ((uq W hW).2 w).2 ⟨U, hU, (hf U ((ch V hV W hW T U hT hU).symm.trans c1)).1.1 (Eq.trans (Matrix.ext fun a b => ?_) ((hf T c1).1.2 ⟨P, hP⟩))⟩
    obtain ⟨Φ, e⟩ := exists_mvPolynomial_eval_eq_aeval_entry (C := ℂ_[p]) f a b
    exact (e U).symm.trans ((key Φ (fun i Z m β => (e _).trans ((congrFun (congrFun ((hf _ ((ch2 V hV T hT i Z m).trans c1)).2 _ β (h i Z m).1) a) b).trans (e _).symm)) V hV W hW T U hT hU).symm.trans (e T))

end ProPGrothendieck.SenTheoryCharts
