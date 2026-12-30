import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.SecondCohomologyVanishing.FiniteCoefficients
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath.FiniteModuleSecondCohomology
open ArtinSoluble IsLocalRing Topology

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CA.IsCNL R]

theorem finite_quot (h : Finite (R ⧸ maximalIdeal R)) (n : ℕ) : Finite (R ⧸ maximalIdeal R ^ n) :=
  Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n

theorem lc_mk {T : Type} [TopologicalSpace T] {f : T → R} (hf : IsCont R f) (n : ℕ) :
    IsLocallyConstant fun t => Ideal.Quotient.mk (maximalIdeal R ^ n) (f t) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
  filter_upwards [hf.eventually_mem_top n t] with s hs
  rw [Ideal.Quotient.eq]
  simpa [ringJacobson_eq_maximalIdeal, smul_eq_mul] using hs

theorem sol_map {L M M' : Type} [Group L] [TopologicalSpace L] [AddCommGroup M] [AddCommGroup M'] (f : M →+ M')
    {act : L → M →+ M} {act' : L → M' →+ M'} (hc : ∀ g x, f (act g x) = act' g (f x)) {σ : L → L → M} {τ : L → M}
    (h : τ ∈ Sol act σ) : (fun g => f (τ g)) ∈ Sol act' fun a b => f (σ a b) :=
  ⟨h.1.comp f, fun a b => by show f (σ a b) = _; rw [h.2 a b, map_add, map_sub, hc]⟩

def characterQuotientAction {L : Type} (χ : L → R) (n : ℕ) (g : L) : R ⧸ maximalIdeal R ^ n →+ R ⧸ maximalIdeal R ^ n :=
  AddMonoidHom.mulLeft (Ideal.Quotient.mk _ (χ g))

theorem characterQuotientAction_apply {L : Type} (χ : L → R) (n : ℕ) (g : L) (x : R ⧸ maximalIdeal R ^ n) :
    characterQuotientAction χ n g x = Ideal.Quotient.mk _ (χ g) * x := rfl

variable {L : Type} [Group L] [TopologicalSpace L]

theorem lim (χ : L → R) (σ : L → L → R)
    (h : ∀ n, (Sol (characterQuotientAction χ n) fun a b => Ideal.Quotient.mk (maximalIdeal R ^ n) (σ a b)).Finite ∧
      (Sol (characterQuotientAction χ n) fun a b => Ideal.Quotient.mk (maximalIdeal R ^ n) (σ a b)).Nonempty) :
    ∃ τ : L → R, IsCont R τ ∧ ∀ a b, σ a b = χ a * τ b - τ (a * b) + τ a := by
  let α : ℕ → Type := fun n => ↥(Sol (characterQuotientAction χ n) fun a b => Ideal.Quotient.mk (maximalIdeal R ^ n) (σ a b))
  have fα : ∀ n, Finite (α n) := fun n => (h n).1.to_subtype
  have nα : ∀ n, Nonempty (α n) := fun n => (h n).2.to_subtype
  let π : ∀ {i j : ℕ}, i ≤ j → α j → α i := fun {i j} hij x =>
    ⟨fun g => Ideal.Quotient.factor (Ideal.pow_le_pow_right hij) (x.1 g),
      by
      simpa using sol_map (act' := characterQuotientAction χ i) (Ideal.Quotient.factor (Ideal.pow_le_pow_right hij)).toAddMonoidHom
        (fun g y => (by simp [characterQuotientAction_apply, map_mul])) x.2⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := α) π
    (fun i x => Subtype.ext (funext fun g => by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.1 g)
      simp [π, ← hy]))
    (fun i j k hij hjk x => Subtype.ext (funext fun g => by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.1 g)
      simp [π, ← hy]))
    (fun _ _ => Set.toFinite _)
  choose x hx using fun g n => Ideal.Quotient.mk_surjective ((f n).1 g)
  have cx : ∀ g {m n : ℕ}, m ≤ n → x g m ≡ x g n [SMOD (maximalIdeal R ^ m • ⊤ : Submodule R R)] := fun g m n hmn => by
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, ← Ideal.Quotient.eq, hx, ← hf hmn]
    show Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) ((f n).1 g) = _
    rw [← hx g n, Ideal.Quotient.factor_mk]
  choose τ hτ using fun g => IsPrecomplete.prec (I := maximalIdeal R) inferInstance (cx g)
  have eτ : ∀ n g, Ideal.Quotient.mk (maximalIdeal R ^ n) (τ g) = (f n).1 g := fun n g => by
    have := hτ g n
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, ← Ideal.Quotient.eq, hx] at this
    exact this.symm
  refine ⟨τ, ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun n t => ?_⟩, fun a b => ?_⟩
  · filter_upwards [(f n).2.1.eventually_eq t] with s hs
    rw [← eτ, ← eτ, Ideal.Quotient.eq] at hs
    simpa [ringJacobson_eq_maximalIdeal, smul_eq_mul] using hs
  · refine sub_eq_zero.1 (IsHausdorff.haus (I := maximalIdeal R) inferInstance _ fun n => ?_)
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, ← Ideal.Quotient.eq_zero_iff_mem]
    have e := (f n).2.2 a b
    rw [characterQuotientAction_apply] at e
    simp only [map_sub, map_add, map_mul, eτ, e, sub_self]

theorem pTors (hp : (p : R) ∈ maximalIdeal R) (n : ℕ) : IsTorsionKilledByPow p (R ⧸ maximalIdeal R ^ n) := ⟨n, fun x => by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul, Nat.cast_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp n)⟩

theorem pmul_quot (hp : (p : R) ∈ maximalIdeal R) (i : ℤ_[p] →+* R) (n : ℕ) (u : ℤ_[p]) (x : R ⧸ maximalIdeal R ^ n) :
    pmul u x = Ideal.Quotient.mk _ (i u) * x := by
  let _ := Module.compHom (R ⧸ maximalIdeal R ^ n) ((Ideal.Quotient.mk (maximalIdeal R ^ n)).comp i)
  exact (pmul_eq_smul (pTors hp n) u x).trans rfl

variable {K : LimitField p} {w : Place p}

theorem kills (hres : Finite (R ⧸ maximalIdeal R)) (hp : (p : R) ∈ maximalIdeal R) (i : ℤ_[p] →+* R)
    (χ : Tate.Loc K.toSubgroup w →* R) (hχ : IsCont R χ) (g₀ : Tate.Loc K.toSubgroup w) (c : R)
    (hg : χ g₀ = i (ArtinSoluble.eps p g₀ : ℤ_[p]) * (1 + c))
    (σ : Tate.Loc K.toSubgroup w → Tate.Loc K.toSubgroup w → R)
    (hσ : IsCont R fun q : Tate.Loc K.toSubgroup w × Tate.Loc K.toSubgroup w => σ q.1 q.2)
    (hz : ∀ a b d, χ a * σ b d - σ (a * b) d + σ a (b * d) - σ a b = 0) :
    ∃ τ, IsCont R τ ∧ ∀ a b, c * σ a b = χ a * τ b - τ (a * b) + τ a := by
  refine lim χ (fun a b => c * σ a b) fun n => ?_
  have := finite_quot hres n
  refine level (pTors hp n) (characterQuotientAction χ n) ((lc_mk hχ n).comp fun r => AddMonoidHom.mulLeft r) (fun x => ?_)
    (fun a b x => ?_) _ ((lc_mk (hσ.const_smul c) n).comp id) (fun a b d => ?_) fun A _ tA φ hφ a b => ?_
  · simp [characterQuotientAction_apply]
  · simp [characterQuotientAction_apply, mul_assoc]
  · simp only [characterQuotientAction_apply, ← map_mul, ← map_sub, ← map_add]
    rw [show χ a * (c * σ b d) - c * σ (a * b) d + c * σ a (b * d) - c * σ a b =
      c * (χ a * σ b d - σ (a * b) d + σ a (b * d) - σ a b) by ring, hz, mul_zero, map_zero]
  · obtain ⟨u, hu⟩ := (ArtinSoluble.eps p (g₀ : 𝔾 p)).isUnit.map i
    have key : ∀ r : R, φ (Ideal.Quotient.mk _ (i (ArtinSoluble.eps p g₀ : ℤ_[p]) * (c * r))) = 0 := fun r => by
      have := hφ g₀ (Ideal.Quotient.mk _ r)
      rw [← map_pmul (pTors hp n) tA φ, pmul_quot hp i, characterQuotientAction_apply, hg, ← map_mul, ← map_mul] at this
      rw [mul_add, mul_one, add_mul, map_add, map_add, add_eq_left, mul_assoc] at this
      exact this
    show φ (Ideal.Quotient.mk _ (c * σ a b)) = 0
    have := key ((↑u⁻¹ : R) * σ a b)
    rwa [← hu, mul_left_comm c, Units.mul_inv_cancel_left] at this

end ArtinAllFieldsProofs.CrystallinePath.FiniteModuleSecondCohomology
end
