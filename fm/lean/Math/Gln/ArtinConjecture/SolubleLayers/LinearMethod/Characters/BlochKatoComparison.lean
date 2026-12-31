import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.BoundaryScales
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.PeriodRings.PolarPart
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open L.Loc Filter
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝔈 : Curve p} {F : Loc.Model 𝔈 K}
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {E : Edge p 𝒢} {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p}

theorem ofGal_isExp (hp : p ≠ 2) (Fr : Blk.Frame K) {z : P.Roots p} {T m σ} (hT : PeriodRingComparison.IsCyclotomicPeriod z T) (hm : T = Fr.pt σ • Fr.l σ * m) {g : K.fixingSubgroup}
    (μ : K.fixingSubgroup →ₜ* (PadicAlgCl p)ˣ) {χ : PadicAbsoluteGaloisGroup₂ p → PadicAlgCl p} {δ : Kˣ →ₜ* ℂ_[p]ˣ} {k h} (hχ : ∀ g : K.fixingSubgroup, χ g = μ g)
    (hδ : ∀ w, ((μ (Blk.weilToGalois w) : PadicAlgCl p) : ℂ_[p]) = δ (Blk.recip w)) (e : C.Rec.IsExp K z χ (Blk.gal (Fr.pt σ) * g) k h) :
    wt δ σ = k ∧ Blk.ofGal (Blk.ofChar δ) (fun g _ => h g.1) = ((χ g : ℂ_[p]) * (Blk.fontaineMap m)⁻¹ ^ k) • Fr.exp δ σ := by
  obtain ⟨T₀, (t : PeriodRingComparison.IsT₀ T₀)⟩ := PeriodRingComparison.exists_t p
  have o := P.DeRhamPeriods₂.omC_ne_zero z
  rw [(PeriodRingComparison.exists_isT Fr hp z).unique hT (t.isT z), ← eq_inv_smul_iff₀ o, ← mul_smul_comm] at hm
  obtain ⟨k1, ν, c, Ω, hν, w, e, hh⟩ := e
  obtain ⟨n, b, w', Q⟩ := (P.DeRhamPeriods₂.isExpAt_iff z).1 e
  obtain rfl : k = n := by exact_mod_cast w.symm.trans w'
  have Q := Q.mul (inv_mem g.2)
  have i : (ν (g : PadicAbsoluteGaloisGroup₂ p)⁻¹ : PadicAlgCl p) = (χ g)⁻¹ := by rw [hν, ← Subgroup.coe_inv, hχ, hχ, map_inv, Units.val_inv_eq_inv_val]
  have g0 : P.toPadicComplex₂ (χ g) ≠ 0 := (map_ne_zero _).2 (hχ g ▸ Units.ne_zero _)
  rw [mul_inv_cancel_right, i] at Q
  obtain ⟨S, pol, v⟩ := t.polar Fr hp hm Q (δ := δ) fun w => by rw [← hδ, ← hχ, hν]; rfl
  have s0 := right_ne_zero_of_mul (v.trans_ne Q.ne)
  have W : wt δ σ = n := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 (by omega : 0 < n)
    exact PeriodRingComparison.wt_of_polar Fr hp pol s0
  refine ⟨mod_cast W, (Fr.cls_isPolar hp W (s := (P.toPadicComplex₂ (χ g) / Ω) • S) fun w => ?_).trans (congrArg (fun a : ℂ_[p] => a • Fr.exp δ σ) ?_)⟩
  · rw [smul_comm w.1, smul_comm _ (P.toPadicComplex₂ (χ g) / Ω), ← smul_sub, ← pol w, ← mul_smul_comm, Algebra.smul_def, ← map_mul]
    refine congrArg (_ * algebraMap ℂ_[p] _ ·) ((hh _ w.2).trans ?_)
    change P.toPadicComplex₂ (c (Blk.gal w.1)) / Ω = _ * P.toPadicComplex₂ ((χ g)⁻¹ * c (Blk.gal w.1))
    rw [map_mul, map_inv₀]; field_simp
  · change _ = P.toPadicComplex₂ (χ g) * _
    rw [smul_comm, ← (eq_div_iff (pow_ne_zero n o)).1 v]
    simp only [map_smul, smul_eq_mul, zpow_natCast, mul_pow, inv_pow]
    field_simp

theorem scales (hp : p ≠ 2) (Fr : Blk.Frame K) {z : P.Roots p} {T} (hT : PeriodRingComparison.IsCyclotomicPeriod z T) {κ : Emb p K → ℂ_[p]ˣ}
    (h : ∀ σ, ∃ m, T = Fr.pt σ • Fr.l σ * m ∧ (κ σ : ℂ_[p]) * Blk.fontaineMap m = 1) : Scales Fr z κ := fun s => by
  obtain ⟨m, hm, v⟩ := h (s.toAlgHom.comp K.val)
  obtain ⟨g, e⟩ : ∃ g : K.fixingSubgroup, Blk.gal (Fr.pt (s.toAlgHom.comp K.val)) * g = s :=
    ⟨⟨(Blk.gal (Fr.pt (s.toAlgHom.comp K.val)))⁻¹ * s, fun x => (AlgEquiv.symm_apply_eq _).2 (Fr.gal_pt (s.toAlgHom.comp K.val) x).symm⟩, mul_inv_cancel_left _ _⟩
  refine ⟨g, 1, fun μ χ δ k h a b c => ?_⟩
  rw [← e] at c
  rw [(ofGal_isExp hp Fr hT hm μ a b c).2, eq_inv_of_mul_eq_one_left v, Units.val_one, Int.cast_one, one_mul]

theorem exists_scales (hp : p ≠ 2) (Fr : Blk.Frame K) (z : P.Roots p) : ∃ κ, Scales Fr z κ := by
  obtain ⟨T, (h : PeriodRingComparison.IsT₀ T)⟩ := PeriodRingComparison.exists_t p
  choose m n e using h.factor Fr hp
  exact ⟨fun σ => (Units.mk0 _ (mul_ne_zero (P.DeRhamPeriods₂.omC_ne_zero z) (n σ)))⁻¹, scales hp Fr (h.isT z) fun σ =>
    ⟨P.DeRhamPeriods₂.omC z • m σ, by rw [mul_smul_comm, ← e], Units.inv_mul_eq_one.2 (map_smul Blk.fontaineMap (P.DeRhamPeriods₂.omC z) (m σ)).symm⟩⟩

variable (K) in
theorem exists_normal (hp : p ≠ 2) (z : P.Roots p) : ∃ Fr : Blk.Frame K, Scales Fr z 1 := by
  obtain ⟨Fr⟩ := Blk.nonempty_frame K hp
  obtain ⟨T, (h : PeriodRingComparison.IsT₀ T)⟩ := PeriodRingComparison.exists_t p
  choose m n e using h.factor Fr hp
  refine ⟨⟨Fr.pt, Fr.gal_pt, fun σ => (P.DeRhamPeriods₂.omC z * Blk.fontaineMap (m σ)) • Fr.l σ, fun σ => smul_ne_zero (mul_ne_zero (P.DeRhamPeriods₂.omC_ne_zero z) (n σ)) (Fr.l_ne σ),
    fun σ w => by rw [smul_comm, Fr.smul_l, smul_comm]⟩, scales hp _ (h.isT z) fun σ => ⟨(Blk.fontaineMap (m σ))⁻¹ • m σ, ?_, by simp [n]⟩⟩
  dsimp only
  rw [smul_comm (Fr.pt σ), smul_mul_smul_comm, mul_inv_cancel_right₀ (n σ), ← e]

end ArtinSoluble.L.CharacterCase
