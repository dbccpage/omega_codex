import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Blocks
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Goursat
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.LieAutomorphisms
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Filter Matrix ProP.Count

def IsTwist {G k : Type} [Field k] {r : ℕ} (F : Filter G) (ρ ρ' : G → Mat r k) : Prop :=
  ∃ u : Mat r k, IsUnit u ∧ ∀ᶠ σ in F, ∃ c : k, c ≠ 0 ∧ u * ρ σ = c • (ρ' σ * u)

namespace Lie

section algebra
variable {G k : Type} [Field k] {r : ℕ} {F : Filter G} {ρ ρ' : G → Mat r k} {f : Mat r k ≃ₗ[k] Mat r k}
  {A A' B B' : Mat r k}

variable (f A A') in
def Matches : Prop := A'.trace = A.trace ∧ ∀ X, f (ad A X) = ad A' (f X)

theorem Matches.add (hA : Matches f A A') (hB : Matches f B B') : Matches f (A + B) (A' + B') := by
  have (A B X : Mat r k) : ad (A + B) X = ad A X + ad B X := by
    simp only [ad_apply]
    noncomm_ring
  simp [Matches, this, hA.1, hA.2, hB.1, hB.2]

theorem Matches.smul (h : Matches f A A') (c : k) : Matches f (c • A) (c • A') := by
  have (A X : Mat r k) : ad (c • A) X = c • ad A X := by simp [ad_apply, smul_sub]
  simp [Matches, this, h.1, h.2]

theorem Matches.bracket (hA : Matches f A A') (hB : Matches f B B') : Matches f (ad A B) (ad A' B') := by
  have jacobi (A B X : Mat r k) : ad (ad A B) X = ad A (ad B X) - ad B (ad A X) := by
    simp only [ad_apply]
    noncomm_ring
  simp [Matches, jacobi, trace_ad, hA.2, hB.2]

theorem Matches.conj (h : Matches f A A') {u u' : Mat r k} (hu : IsUnit u) (hu' : IsUnit u')
    (hf : ∀ X, f (u * X * u⁻¹) = u' * f X * u'⁻¹) : Matches f (u * A * u⁻¹) (u' * A' * u'⁻¹) := by
  have {u : Mat r k} (hu : IsUnit u) (A X) : ad (u * A * u⁻¹) (u * X * u⁻¹) = u * ad A X * u⁻¹ := by
    have := hu.invertible
    simp [ad_apply, mul_assoc, mul_sub, sub_mul]
  refine ⟨by rw [trace_conj hu, trace_conj hu', h.1], (Germs.adjoint hu).surjective.forall.2 fun X => ?_⟩
  rw [Germs.adjoint_apply, this hu, hf, hf, this hu', h.2]

variable [NeZero r]

theorem exists_eq_smul_of_conj {a b : Mat r k} (ha : IsUnit a) (hb : IsUnit b)
    (h : ∀ X, a * X * a⁻¹ = b * X * b⁻¹) : ∃ c : k, c ≠ 0 ∧ a = c • b := by
  have := ha.invertible
  have := hb.invertible
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := b⁻¹ * a) fun i j _ => by
    simpa [commute_iff_eq, mul_assoc] using congr(b⁻¹ * $((h (single i j 1)).symm) * a)
  have eq : a = c • b := by rw [smul_eq_mul_diagonal, ← scalar_apply, hc, mul_inv_cancel_left_of_invertible]
  exact ⟨c, fun zero => ha.ne_zero (by rw [eq, zero, zero_smul]), eq⟩

variable [CharZero k]

theorem Matches.unique (h : Matches f A A') (h' : Matches f A B') : A' = B' :=
  eq_of_ad_eq (h.1.trans h'.1.symm) (f.surjective.forall.2 fun X => (h.2 X).symm.trans (h'.2 X))

theorem isTwist_of_ad (hr : r ≠ 1) (full : IsFull F ρ)
    (hf : ∀ᶠ σ in F, IsUnit (ρ σ) ∧ IsUnit (ρ' σ) ∧ ∀ X, f (ρ σ * X * (ρ σ)⁻¹) = ρ' σ * f X * (ρ' σ)⁻¹)
    (ne : Dense.traceless A ≠ 0) (h : ∀ X, f (ad A X) = ad A' (f X)) :
    IsTwist F ρ ρ' ∨ IsTwist F (fun σ => (ρ σ)⁻¹ᵀ) ρ' := by
  have hr' := NeZero.ne (r : k)
  let U : Submodule k (Mat r k) :=
    { carrier := {A | ∃ A', Matches f A A'}
      zero_mem' := ⟨0, rfl, by simp [ad_apply]⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
      smul_mem' := fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩ }
  have top : U = ⊤ := Dense.eq_top_of_isFull hr' full ⟨1, rfl, by simp [ad_apply]⟩
    (hf.mono fun σ ⟨hu, hu', hf⟩ => ⟨hu, fun _ ⟨_, h⟩ => ⟨_, h.conj hu hu' hf⟩⟩)
    ⟨A' + ((A.trace - A'.trace) / r) • 1, by simp [hr'], fun X =>
      (h X).trans (by simp [ad_apply, add_mul, mul_add])⟩ ne
  obtain ⟨φ, hφ⟩ : ∃ φ : Mat r k ≃ₗ[k] Mat r k, ∀ A, Matches f A (φ A) := by
    choose φ hφ using (Submodule.eq_top_iff'.1 top : ∀ A, ∃ A', Matches f A A')
    exact ⟨.ofInjectiveEndo ⟨⟨φ, fun A B => (hφ _).unique ((hφ A).add (hφ B))⟩,
      fun c A => (hφ _).unique ((hφ A).smul c)⟩ fun A B (e : φ A = φ B) =>
        eq_of_ad_eq (by rw [← (hφ A).1, e, (hφ B).1]) fun X => f.injective (by rw [(hφ A).2, e, (hφ B).2]), hφ⟩
  have auto : IsAutomorphism φ := ⟨fun A B => (hφ _).unique ((hφ A).bracket (hφ B)), fun A => (hφ A).1⟩
  refine (auto.jacobson_exists_conj_or_chevalley hr).imp ?_ ?_ <;> rintro ⟨u, hu, eq⟩ <;>
    refine ⟨u, hu, hf.mono fun σ ⟨unit, unit', hf⟩ =>
      exists_eq_smul_of_conj (hu.mul (by simpa)) (unit'.mul hu) fun X => ?_⟩ <;>
    rw [← Germs.adjoint_mul, ← Germs.adjoint_mul, ← eq, ← eq]
  · exact (hφ _).unique ((hφ _).conj unit unit' hf)
  · rw [chevalley_conj unit]
    exact (hφ _).unique ((hφ _).conj unit unit' hf)

end algebra

section logarithm
variable {l r : ℕ} {K Γ : Type} [NormedField K] [Group Γ] {u : ℕ → Mat r K} {A B : Mat r K}

theorem slopes_unique (h : Dense.HasSlopes l u A) (h' : Dense.HasSlopes l u B) : A = B :=
  Matrix.ext fun a b => (h a b).unique (h' a b)

theorem hasSlopes_map (h : Dense.HasSlopes l u A) (f : Mat r K ≃ₗ[K] Mat r K) :
    Dense.HasSlopes l (fun n => f (u n)) (f A) := fun x y => by
  obtain ⟨c, hc⟩ : ∃ c : Fin r → Fin r → K, ∀ X, f X x y = ∑ a, ∑ b, c a b * X a b := by
    refine ⟨fun a b => f (single a b 1) x y, fun X => ?_⟩
    have : X = ∑ a, ∑ b, X a b • single a b (1 : K) := by simpa using matrix_eq_sum_single X
    conv_lhs => rw [this]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  simp only [hc]
  exact .sum _ fun a => .sum _ fun b => (h a b).const_mul _

variable [Fact l.Prime] [Algebra ℤ_[l] K] [NormSMulClass ℤ_[l] K]

theorem hasSlopes_conj_ad_log {ρ : Γ →* Mat r K} (h : Dense.IsCongruence l ρ) (γ : Γ) (X : Mat r K) :
    Dense.HasSlopes l (fun n => ρ (γ ^ n) * X * (ρ (γ ^ n))⁻¹) (ad (Dense.log l (ρ γ)) X) := by
  have inv : Dense.log l (ρ γ⁻¹) = -Dense.log l (ρ γ) := by
    refine eq_neg_of_add_eq_zero_right (slopes_unique (l := l) ?_ (Dense.hasSlopes_const 1))
    simpa [-map_pow, -map_mul, ← ρ.map_pow, ← ρ.map_mul] using (h.hasSlopes γ).mul (h.hasSlopes γ⁻¹)
  simp only [Dense.inv_map_eq, ← inv_pow]
  simpa [-inv_pow, inv, ad_apply, sub_eq_add_neg] using
    ((h.hasSlopes γ).mul (Dense.hasSlopes_const X)).mul (h.hasSlopes γ⁻¹)

end logarithm
end Lie

variable {p g r : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} {Ω : Mat g ℂ}

theorem isTwist_of_isLinked (hp : p ≠ 2) (hr : 2 ≤ r) (hΩ : IsVarietyOver ∅ Ω) {R W : Summand Ω r} {τ : ℂ ≃+* ℂ}
    {i j : ℕ} (full : IsFull numberGalois (W.rep ι))
    (link : IsLinked numberGalois (shift τ i (R.rep ι)) (shift τ j (W.rep ι))) :
    IsTwist numberGalois (shift τ i (R.rep ι)) (shift τ j (W.rep ι)) ∨
      IsTwist numberGalois (fun σ => (shift τ i (R.rep ι) σ)⁻¹ᵀ) (shift τ j (W.rep ι)) := by
  have := Dense.uniformContinuousConstSMul p
  have := Dense.normSMulClass p
  have : NeZero r := ⟨by omega⟩
  have congruence (R : Summand Ω r) (i : ℕ) : ∃ U ∈ numberGalois, ∀ H : Subgroup (ℂ ≃+* ℂ), (∀ σ ∈ H, σ ∈ U) →
      ∃ π : H →* Mat r ℂ_[p], Dense.IsCongruence p π ∧ ∀ σ : H, shift τ i (R.rep ι) σ = π σ := by
    obtain ⟨U, hU, h⟩ := Dense.exists_hom_congruent R ι Family.Varieties.tateFacts hp hΩ τ i
    exact ⟨U, hU, fun H le => (h H le).elim fun t ht =>
      ⟨_, Dense.isCongruence_blockHom R ι hp t, fun σ => congrArg (R.block ι) (ht σ)⟩⟩
  replace full := link.symm.isFull (((normalises_numberGalois τ).isFull_shift j).2 full)
  obtain ⟨U, hU, first⟩ := congruence R i
  obtain ⟨U', hU', second⟩ := congruence W j
  generalize shift τ i (R.rep ι) = ρ, shift τ j (W.rep ι) = ρ' at full link first second
  obtain ⟨f, hf⟩ := link
  obtain ⟨H, hH, le⟩ := exists_subgroup_subset (inter_mem hf (inter_mem hU hU'))
  obtain ⟨π, hπ, eq⟩ := first H fun σ h => (le h).2.1
  obtain ⟨π', hπ', eq'⟩ := second H fun σ h => (le h).2.2
  have link (σ : H) (X) : f (π σ * X * (π σ)⁻¹) = π' σ * f X * (π' σ)⁻¹ := by
    rw [← eq, ← eq', (le σ.2).1 X]
  obtain ⟨σ, diagonal, hσ⟩ := ((Dense.frequently_not_isDiag hr full).and_eventually hH).exists
  lift σ to H using hσ
  refine Lie.isTwist_of_ad (f := f) (A := Dense.log p (π σ)) (A' := Dense.log p (π' σ)) (by omega) full ?_
    (fun zero => diagonal fun a b hab => ?_) fun X => ?_
  · filter_upwards [hH] with σ hσ
    lift σ to H using hσ
    rw [eq, eq']
    exact ⟨(Group.isUnit σ).map π, (Group.isUnit σ).map π', link σ⟩
  · obtain ⟨C, hC⟩ := hπ.eventually_norm_le_log.exists
    obtain ⟨c, hcb, hc⟩ := hC σ a b hab
    have : Dense.log p (π σ) c b = 0 := by simpa [Dense.traceless, hcb] using congrFun₂ zero c b
    simpa [this, eq] using hc
  · refine Lie.slopes_unique (Lie.hasSlopes_map (Lie.hasSlopes_conj_ad_log hπ σ X) f) ?_
    simpa only [link] using Lie.hasSlopes_conj_ad_log hπ' σ (f X)

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
