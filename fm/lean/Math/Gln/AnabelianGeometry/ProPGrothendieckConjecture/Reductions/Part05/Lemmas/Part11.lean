import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Statements.Part01

noncomputable section
open NumberField Matrix
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (Qb ComplexAutomorphismsOver Fix AutomorphismCondition₂ IsInDecompositionGroup)
theorem exists_local_aut_inducing (xa : XA) (is : IS) {p : ℕ} [Fact p.Prime] {K : Subfield (PadicAlgCl p)} (κ : ℂ ≃+* PadicAlgCl p) {F : IntermediateField ℚ Qb} {e : Qb →+* ℂ_[p]}
    (he : ∀ x, e x = algebraMap _ _ (κ x)) (m : ∀ x, x ∈ F ↔ κ x ∈ K) (su : ∀ y ∈ K, ∃ x : Qb, κ x = y) (σ : ComplexAutomorphismsOver F) (h : ∀ x y : Qb, (y : ℂ) = σ x → ‖e x‖ ≤ 1 → ‖e y‖ ≤ 1) :
    ∃ g : Gp p, (∀ x : Qb, g (κ x) = κ (σ x)) ∧ ∀ y ∈ K, g y = y := by
  obtain ⟨⟨ν, -, hν⟩, -⟩ := xa F
  have n : ∀ x, ‖e x‖ = ‖κ x‖ := fun x => (congrArg norm (he x)).trans (PadicComplex.norm_extends p _)
  obtain ⟨g, hg⟩ := is p Qb (κ.toRingHom.comp (algebraMap Qb ℂ)) ((κ.toRingHom.comp (algebraMap Qb ℂ)).comp (ν σ).toRingHom) fun x a =>
    (n _).ge.trans (h x (ν σ x) (hν σ x) ((n x).trans_le a))
  have k : ∀ x : Qb, g (κ x) = κ (σ x) := fun x => (hg x).trans (congrArg κ (hν σ x))
  refine ⟨g, k, fun y a => ?_⟩
  obtain ⟨x, rfl⟩ := su y a
  exact (k x).trans (congrArg κ (σ.commutes ⟨x, (m x).2 a⟩))
theorem varietyOfPlaneOverNumberField_of (sy : SY0) (mb : MB) (rs : RS) (kf : KF) (xa : XA) (is : IS) : VarietyOfPlaneOverNumberField := by
  intro p _ _ K _ _ r κ F _ s e p2 od lt hK rq pc ht hs he hF
  obtain ⟨F₀, _, i, s₀, m, su, h₀⟩ := kf p K κ
  have : IsTotallyReal F₀ := .ofRingEquiv i.symm
  have d := Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl ℚ) i (Subsingleton.elim _ _)
  have a := mb F₀ p e _ ⟨this, d ▸ od, d ▸ lt⟩ (sy p K r κ F₀ s₀.toMonoidHom e p2 hK rq pc ht h₀ he m)
  have k : ∀ σ x, s₀.symm (s σ) x = σ x := fun σ x => κ.injective (by rw [← h₀, s₀.apply_symm_apply, hs])
  let u : ComplexAutomorphismsOver F →* ComplexAutomorphismsOver F₀ := MonoidHom.mk' (fun σ => s₀.symm (s σ)) fun σ τ => AlgEquiv.ext fun x => by simp only [AlgEquiv.mul_apply, k]
  have b := rs F₀ F p e _ u k (fun σ o => by
    obtain ⟨g, g1, g2⟩ := exists_local_aut_inducing xa is κ he m su σ fun x y w l => by
      simpa using (IsUltrametricDist.norm_add_le_max (e y - e x) (e x)).trans (max_le (o x y w l).le l)
    exact ⟨.ofRingEquiv (f := σ.toRingEquiv) fun x => κ.injective ((g1 x).symm.trans (hF g g2 x x.2)), AlgEquiv.ext fun x => k _ x⟩) a
  rwa [show up (r.comp s₀.toMonoidHom) ∘ u = fun σ => (r (s σ)).map (algebraMap _ ℂ_[p]) from funext fun σ => congrArg (fun τ => (r τ).map _) (s₀.apply_symm_apply _)] at b
end ProPGrothendieck.GrothendieckReductions.S
