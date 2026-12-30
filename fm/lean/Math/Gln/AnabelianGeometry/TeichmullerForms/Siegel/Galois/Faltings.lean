import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.TateModule
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Moduli

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
open Matrix Filter Topology

open AbelianUniformBounds (ProfiniteIntegerRing FixingAutomorphisms)

variable {p : ℕ} [hp : Fact p.Prime] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {τ : Matrix n n ℂ} {τ' : Matrix n' n' ℂ}

theorem dvd_of_dvd_toPadic {x : ProfiniteIntegerRing} {j : ℕ} (h : ((p ^ j : ℕ) : ℤ_[p]) ∣ toPadic p x) : ((p ^ j : ℕ) : ProfiniteIntegerRing) ∣ x := by
  obtain ⟨k, hk⟩ := exists_int x (pow_pos hp.out.pos j)
  have h₁ := map_dvd (toPadic p) hk
  rw [map_natCast, map_sub, map_intCast, dvd_sub_right h, Nat.cast_pow, PadicInt.pow_p_dvd_int_iff] at h₁
  exact (dvd_sub_left (by simpa using Int.cast_dvd_cast (α := ProfiniteIntegerRing) _ _ h₁)).1 hk

theorem mem_span_of_congr {φ : Matrix (n' ⊕ n') (n ⊕ n) ℤ_[p]} {N : ℕ} (hN : 0 < N)
    (h : ∀ j B, Congr (p ^ j) (ofInt ℤ_[p] B) φ → ∃ A, IsHom τ τ' A ∧ Congr (p ^ j) A (N • B)) :
    φ ∈ Submodule.span ℤ_[p] (ofInt ℤ_[p] '' {A | IsHom τ τ' A}) := by
  obtain ⟨l, M, hM, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' p hp.out.ne_one
  have hu : IsUnit (M : ℤ_[p]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 hM))
  refine (Submodule.smul_mem_iff_of_isUnit _ hu).1 <|
    closure_minimal Submodule.subset_span (Submodule.isCompact_of_fg (IsNoetherian.noetherian _)).isClosed <|
      (mem_closure_iff_nhds_basis (hasBasis_congr _)).2 fun j _ => ?_
  obtain ⟨B, hB⟩ : ∃ B, Congr (p ^ (l + j)) (ofInt ℤ_[p] B) φ :=
    ⟨of fun a b => (φ a b).appr (l + j), .symm fun a b => by
      simpa using Ideal.mem_span_singleton.1 (PadicInt.appr_spec (l + j) (φ a b))⟩
  obtain ⟨A, hA, hC⟩ := h _ B hB
  choose C hC using hC
  obtain rfl : A = (p : ℤ) ^ l • of fun a b => M * B a b + p ^ j * C a b := Matrix.ext fun a b => by
    have := hC a b
    simp at this ⊢
    linear_combination this
  refine ⟨_, ⟨_, hA.of_smul (by simp [hp.out.ne_zero]), rfl⟩, fun a b => ?_⟩
  obtain ⟨d, hd⟩ := hB a b
  exact ⟨M * p ^ l * d + C a b, by simp at hd ⊢; linear_combination M * hd⟩

variable {ι : AlgebraicClosure ℚ →+* ℂ} {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → AlgebraicClosure ℚ}
  {w : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}

theorem apply_eq_of_mem {k : IntermediateField ℚ ℂ} (α : FixingAutomorphisms k) {x : ℂ} (hx : x ∈ k) : α.1 x = x := α.2 ⟨x, hx⟩

theorem exists_finiteDimensional_of_eventually {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra K M] (f : L →ₐ[K] M) {P : (L ≃ₐ[K] L) → Prop} (h : ∀ᶠ σ in 𝓝 1, P σ) :
    ∃ l : IntermediateField K M, FiniteDimensional K l ∧ ∀ σ : L ≃ₐ[K] L, (∀ x, f x ∈ l → σ x = x) → P σ := by
  obtain ⟨E, hE, hP⟩ := (krullTopology_mem_nhds_one_iff K L {σ | P σ}).1 h
  exact ⟨E.map f, (E.equivMap f).toLinearEquiv.finiteDimensional, fun σ hσ =>
    hP ((IntermediateField.mem_fixingSubgroup_iff E σ).2 fun x hx => hσ x ⟨x, hx, rfl⟩)⟩

theorem exists_numberField_of_eventually (ι : AlgebraicClosure ℚ →+* ℂ)
    {P : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → Prop} (h : ∀ᶠ σ in 𝓝 1, P σ) :
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ (∃ c : FixingAutomorphisms k →* FixingAutomorphisms k, AbelianUniformBounds.IsBar c) ∧
      ∀ α : FixingAutomorphisms k, ∃ σ, P σ ∧ ∀ x, α.1 (ι x) = ι (σ x) := by
  obtain ⟨l, hl, hP⟩ := exists_finiteDimensional_of_eventually ι.toRatAlgHom h
  obtain ⟨k, hle, -, hk, -, hc⟩ := AbelianUniformBounds.P.fld l l hl hl
  refine ⟨k, hk, hc, fun α => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_restriction ι α.1
  refine ⟨σ, hP σ fun x hx => ι.injective ?_, hσ⟩
  rw [← hσ]
  exact apply_eq_of_mem α (hle hx)

theorem eventually_isConjugate (H : HasPeriod ψ (ι ∘ ϑ) τ w) (h0 : ϑ ≠ 0) {ρ} (hρ : IsTateRepresentation ϑ ρ) :
    ∀ᶠ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ in 𝓝 1, ∀ α : ℂ ≃+* ℂ, (∀ x, α (ι x) = ι (σ x)) →
      (∃ u, IsConjugate α τ τ u ∧ Congr (p ^ 2) u 1) ∧
        ∀ u, IsConjugate α τ τ u → Congr (p ^ 2) u 1 → ρ σ = w⁻¹ * u.map (toPadic p) * w := by
  replace h0 : ι ∘ ϑ ≠ 0 := by simpa [funext_iff] using h0
  obtain ⟨T, hT, hmod, hfix⟩ := exists_moduli H.mem (pow_pos hp.out.pos 2)
  have (t) (ht : t ∈ T) : ∃ x, ι x = t := by
    have : IsAlgebraic (algebraicClosure ℚ ℂ) t :=
      (hmod t ht).isAlgebraic H h0 (K := (algebraicClosure ℚ ℂ).toSubfield)
        ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype
        fun y => mem_algebraicClosure_iff.2 ((isAlgebraic_iff_mem_range ι).2 ⟨_, rfl⟩)
    have _ : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
    exact (isAlgebraic_iff_mem_range ι).1 (this.restrictScalars ℚ)
  choose! x hx using this
  filter_upwards [hT.eventually_all.2 fun t _ => eventually_fixed (x t), hρ.apply,
    (hasBasis_congr 1).tendsto_right_iff.1 hρ.tendsto 2 trivial] with σ h₁ h₂ h₃ α hα
  refine ⟨hfix α fun t ht => by rw [← hx t ht, hα, h₁ t ht], fun u hu hu₁ => ?_⟩
  obtain ⟨c, hc⟩ := hu.act_eq H h0
  exact eq_of_act ⟨_, _, H⟩ h0 (hu₁.conj (isUnit_of_hasPeriod H)) h₃ (c := c) fun y => by
    rw [← hc, Function.comp_apply, Function.comp_apply, hα, h₂]

variable (p n n') in
theorem faltings_of_lattices (lat : AbelianUniformBounds.LatticeUniformBounds) : Faltings p n n' := by
  intro ι ψ ψ' ϑ ϑ' τ w τ' w' ρ ρ' φ h0 h0' H H' hρ hρ' hφ
  obtain ⟨k, hk, ⟨c, hc⟩, h⟩ := exists_numberField_of_eventually ι
    (hφ.and ((eventually_isConjugate H h0 hρ).and (eventually_isConjugate H' h0' hρ')))
  choose σ h hσ using h
  have h3 : 3 ≤ p ^ 2 := by nlinarith [hp.out.two_le]
  obtain ⟨r, hr, hr₁⟩ := exists_representation h3 fun α => ((h α).2.1 _ (hσ α)).1
  obtain ⟨r', hr', hr₁'⟩ := exists_representation h3 fun α => ((h α).2.2 _ (hσ α)).1
  obtain ⟨N, hN, key⟩ := exists_hom_congr hr hr' lat hk hc
  refine mem_span_of_congr hN fun j B hB => key _ (pow_pos hp.out.pos j) B fun α => ?_
  have comm : w' * φ * w⁻¹ * (r α).map (toPadic p) = (r' α).map (toPadic p) * (w' * φ * w⁻¹) := by
    have := congrArg (w' * · * w⁻¹) (h α).1
    rw [((h α).2.1 _ (hσ α)).2 _ (hr α) (hr₁ α), ((h α).2.2 _ (hσ α)).2 _ (hr' α) (hr₁' α)] at this
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (isUnit_of_hasPeriod H)),
      mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (isUnit_of_hasPeriod H')), mul_one] using this
  have : Congr (p ^ j) ((ofInt ProfiniteIntegerRing B * r α).map (toPadic p)) ((r' α * ofInt ProfiniteIntegerRing B).map (toPadic p)) := by
    rw [Matrix.map_mul, Matrix.map_mul, ofInt_map]
    exact (hB.mul (.refl _)).trans (comm ▸ (Congr.refl _).mul hB.symm)
  exact fun a b => dvd_of_dvd_toPadic (by rw [map_sub]; exact this a b)

end MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
