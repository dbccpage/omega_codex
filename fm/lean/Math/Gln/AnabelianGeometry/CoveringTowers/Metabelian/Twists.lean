import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Basic
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Roots

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Existence

open Matrix Symplectic

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (ρ : FullRepresentation p (n + 1) G)

def fixer (M : Submodule ℤ_[p] (Index (n + 1) → ℤ_[p])) : Subgroup G where
  carrier := {γ | ∀ x, ρ.hom γ *ᵥ x - x ∈ M}
  one_mem' := by simp
  mul_mem' {a b} ha hb x := by simpa using M.add_mem (ha (ρ.hom b *ᵥ x)) (hb x)
  inv_mem' {a} ha x := by simpa [← map_mul] using M.neg_mem (ha (ρ.hom a⁻¹ *ᵥ x))

def mass (γ : G) : ℤ_[p] := (ρ.hom γ).trace - 1 - ρ.multiplier γ

theorem form_hom_mulVec (γ : G) (v w : Index (n + 1) → ℤ_[p]) :
    form (ρ.hom γ *ᵥ v) (ρ.hom γ *ᵥ w) = ρ.multiplier γ * form v w := by
  have i : ρ.hom γ⁻¹ * ρ.hom γ = 1 := by simp [← map_mul]
  have h := congr(J _ _ * (ρ.hom γ⁻¹ * $(ρ.similitude γ)) * J _ _ * ρ.hom γ)
  rw [← mul_assoc (ρ.hom γ⁻¹), ← mul_assoc (ρ.hom γ⁻¹), i, one_mul, ← mul_assoc, J_squared] at h
  have : (ρ.hom γ)ᵀ * (J _ _ * ρ.hom γ) = ρ.multiplier γ • J (Fin (n + 1)) ℤ_[p] := by
    simpa [mul_assoc, J_squared, i] using h
  rw [form, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec w, mulVec_mulVec, this]
  simp [form, smul_mulVec]

theorem trace_mul_transvection (A : Matrix (Index n) (Index n) ℤ_[p]) (v : Index n → ℤ_[p])
    (a : ℤ_[p]) : (A * transvection v a).trace = A.trace + a * form v (A *ᵥ v) := by
  rw [form, dotProduct_mulVec, dotProduct_comm]
  simp [Symplectic.transvection, mul_add, mul_vecMulVec]

theorem exists_transvection (v : Index (n + 1) → ℤ_[p]) (a : ℤ_[p]) :
    ∃ u, ρ.hom u = transvection v a ∧ mass ρ u = (2 * n : ℕ) ∧ (∀ M, v ∈ M → u ∈ fixer ρ M) ∧
      ∀ γ, mass ρ (γ * u) = mass ρ γ + a * form v (ρ.hom γ *ᵥ v) := by
  obtain ⟨u, hu⟩ := ρ.full _ (transvection_mem v a)
  have hc := multiplier_eq_one_of_mem (hu ▸ transvection_mem v a)
  have key (γ) : mass ρ (γ * u) = mass ρ γ + a * form v (ρ.hom γ *ᵥ v) := by
    simp only [mass, map_mul, hu, hc, trace_mul_transvection]
    ring
  refine ⟨u, hu, ?_, fun M hv x => by simpa [hu, transvection_mulVec] using M.smul_mem _ hv, key⟩
  rw [← one_mul u, key]
  simp [mass, form_self]
  ring

variable {ρ}

theorem eq_one_of_isUnit_mass (hr : IsUnit ((2 * n : ℕ) : ℤ_[p]))
    {M : Submodule ℤ_[p] (Index (n + 1) → ℤ_[p])} (hM : ∃ v ∈ M, ∃ w ∈ M, IsUnit (form v w))
    {R : Type*} [Monoid R] (μ : fixer ρ M →* R) (h : ∀ γ : fixer ρ M, IsUnit (mass ρ γ) → μ γ = 1)
    (γ : fixer ρ M) : μ γ = 1 := by
  let π := IsLocalRing.residue ℤ_[p]
  have unit (a : ℤ_[p]) : IsUnit a ↔ π a ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit a).symm
  have zero (γ : fixer ρ M) (hγ : μ γ ≠ 1) : π (mass ρ γ) = 0 :=
    by_contra fun c => hγ (h γ ((unit _).2 c))
  have step (γ : fixer ρ M) (hγ : μ γ ≠ 1) (v) (hv : v ∈ M) : π (form v (ρ.hom γ *ᵥ v)) = 0 ∧
      ∃ δ, μ δ ≠ 1 ∧ ρ.hom δ = ρ.hom γ * transvection v 1 := by
    obtain ⟨u, hu, hm, hf, key⟩ := exists_transvection ρ v 1
    have : μ (γ * ⟨u, hf M hv⟩) ≠ 1 := by rwa [map_mul, h ⟨u, _⟩ (hm ▸ hr), mul_one]
    exact ⟨by simpa [key, zero γ hγ] using zero _ this, _, this, by simp [hu]⟩
  by_contra hγ
  obtain ⟨v, hv, w, hw, hvw⟩ := hM
  obtain ⟨δ, hδ, e⟩ := (step γ hγ v hv).2
  have key (x) (hx : x ∈ M) : π (form v x) * π (form x (ρ.hom γ *ᵥ v)) = 0 := by
    simpa only [e, ← mulVec_mulVec, transvection_mulVec, mulVec_add, mulVec_smul, form_add_right,
      form_smul_right, map_add, map_mul, (step γ hγ x hx).1, zero_add, one_mul] using (step δ hδ x hx).1
  have hw' : ρ.hom γ *ᵥ w ∈ M := by simpa using M.add_mem (γ.2 w) hw
  have h₁ := (unit _).1 hvw
  have h₂ : π (form (ρ.hom γ *ᵥ w) (ρ.hom γ *ᵥ v)) ≠ 0 := by
    rw [← unit, form_hom_mulVec, form_swap]
    exact ((Group.isUnit _).map ρ.multiplier).mul hvw.neg
  have := key _ (M.add_mem hw hw')
  rw [form_add_left, form_add_right, map_add, map_add, (mul_eq_zero.1 (key w hw)).resolve_left h₁,
    (mul_eq_zero.1 (key _ hw')).resolve_right h₂, add_zero, zero_add] at this
  exact mul_ne_zero h₁ h₂ this

theorem exists_hyperbolic_pair (hn : 1 ≤ n) {M : Submodule ℤ_[p] (Index (n + 1) → ℤ_[p])}
    (y : Index (n + 1) → ℤ_[p]) (h : ∀ x, ∃ a : ℤ_[p], x + a • y ∈ M) :
    ∃ v ∈ M, ∃ w ∈ M, IsUnit (form v w) := by
  by_contra! hM
  choose m hm using fun i => h (Pi.single i 1)
  let π := IsLocalRing.residue ℤ_[p]
  have key (i j) : π (J _ _ i j) =
      π (m j) * π (form y (Pi.single i 1)) - π (m i) * π (form y (Pi.single j 1)) := by
    have := (IsLocalRing.residue_eq_zero_iff _).2 (hM _ (hm i) _ (hm j))
    have e : form (Pi.single i 1) (Pi.single j 1) = J _ ℤ_[p] i j := by simp [form]
    simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, form_self, e,
      form_swap y (Pi.single i 1), map_add, map_mul, map_neg, map_zero] at this
    linear_combination this
  have pluecker (a b c d : Index (n + 1)) : π (J _ _ a b) * π (J _ _ c d) + π (J _ _ a d) * π (J _ _ b c) =
      π (J _ _ a c) * π (J _ _ b d) := by
    simp only [key]
    ring
  have ne : (0 : Fin (n + 1)) ≠ .last n := Fin.ne_of_val_ne (by simp; omega)
  simpa [J, one_apply_ne ne] using pluecker (.inl 0) (.inr 0) (.inl (.last n)) (.inr (.last n))

def orthogonal (t : Index n → ℤ_[p]) : Submodule ℤ_[p] (Index n → ℤ_[p]) :=
  LinearMap.ker (⟨⟨form t, form_add_right t⟩, fun a => form_smul_right a t⟩ : _ →ₗ[ℤ_[p]] ℤ_[p])

theorem mem_fixer_orthogonal {t : Index (n + 1) → ℤ_[p]} {γ : G} :
    γ ∈ fixer ρ (orthogonal t) ↔ ∀ x, form t (ρ.hom γ *ᵥ x) = form t x :=
  forall_congr' fun _ => LinearMap.sub_mem_ker_iff

theorem eq_one_of_fixes_form (hn : 1 ≤ n) (hr : IsUnit ((2 * n : ℕ) : ℤ_[p])) {R : Type*} [Monoid R]
    (ε : G →* R) (h : ∀ t ≠ 0, ∀ γ ∈ fixer ρ (orthogonal t), IsUnit (mass ρ γ) → ε γ = 1) (γ : G) :
    ε γ = 1 := by
  obtain ⟨y, hy⟩ := exists_form_eq_one (v := (1 : Index (n + 1) → ℤ_[p])) ⟨.inl 0, isUnit_one⟩
  have hy₀ : y ≠ 0 := by rintro rfl; simp [form] at hy
  have move {v w : Index (n + 1) → ℤ_[p]} (hvw : IsUnit (form w v)) :
      ∃ u, ε u = 1 ∧ ∀ x, form w (ρ.hom u *ᵥ x) = form v x := by
    obtain ⟨z, a, rfl⟩ : ∃ (z : Index (n + 1) → ℤ_[p]) (a : ℤ_[p]),
        Symplectic.transvection z a *ᵥ v = w := ⟨w - v, exists_transvection_mulVec_eq hvw⟩
    obtain ⟨u, hu, hm, hf, -⟩ := exists_transvection ρ z a
    refine ⟨u, ?_, fun x => by rw [hu, form_mulVec (transvection_mem z a)]⟩
    by_cases hz : z = 0
    · exact h y hy₀ u (hf _ (hz ▸ zero_mem _)) (hm ▸ hr)
    · exact h z hz u (hf _ (form_self z)) (hm ▸ hr)
  have primitive {v x : Index (n + 1) → ℤ_[p]} (hv : form v x = 1) : ∃ i, IsUnit (v i) := by
    have : IsUnit (form v x) := hv ▸ isUnit_one
    rw [form, dotProduct] at this
    obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum this
    exact ⟨i, isUnit_of_mul_isUnit_left hi⟩
  obtain ⟨y', hy'⟩ := exists_form_eq_dotProduct (y ᵥ* J _ _ ᵥ* ρ.hom γ)
  replace hy' (x) : form y' x = form y (ρ.hom γ *ᵥ x) := by
    rw [hy', form, dotProduct_mulVec, dotProduct_mulVec]
  obtain ⟨z, hz, hz'⟩ := exists_isUnit_form (primitive hy)
    (primitive (v := y') (x := ρ.hom γ⁻¹ *ᵥ 1) (by simpa [hy', ← map_mul] using hy))
  obtain ⟨u, hu, e⟩ := move hz
  obtain ⟨u', hu', e'⟩ := move (v := z) (w := y') (form_swap z y' ▸ hz'.neg)
  have := eq_one_of_isUnit_mass hr (exists_hyperbolic_pair (M := orthogonal y) hn 1 fun x =>
    ⟨-form y x, show form y _ = 0 by rw [form_add_right, form_smul_right, hy]; ring⟩)
    (ε.comp (fixer ρ _).subtype) (fun δ => h y hy₀ δ δ.2) ⟨γ * u' * u, mem_fixer_orthogonal.2 fun x => by
      simp only [map_mul, ← mulVec_mulVec, ← hy', e', e]⟩
  simpa [hu, hu'] using this

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] (F : TraceFamily ρ T)

theorem exists_eq_fixer {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) :
    ∃ M : Submodule ℤ_[p] (Index (n + 1) → ℤ_[p]), (∃ v ∈ M, ∃ w ∈ M, IsUnit (form v w)) ∧
      ∀ γ, γ ∈ fixer ρ M ↔ ∀ x, χ (F.act γ x) = χ x := by
  have := IsFree.of_equiv_pi F.equiv
  have := IsFree.compactSpace p T
  have := χ.ker.quotient_finite_of_isOpen hχ
  let M : Submodule ℤ_[p] (Index (n + 1) → ℤ_[p]) :=
    { carrier := {v | F.equiv.symm (.ofAdd v) ∈ χ.ker}
      zero_mem' := by simp
      add_mem' := by simp +contextual
      smul_mem' a v hv := PadicInt.denseRange_natCast.induction_on a
        ((χ.ker.isClosed_of_isOpen hχ).preimage (F.equiv.symm.continuous.comp
          (continuous_ofAdd.comp (continuous_id.smul continuous_const)))) fun k => by
          rw [Set.mem_ofPred, Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow]
          exact χ.ker.pow_mem hv k }
  have mem (x y : T) : (F.equiv x).toAdd - (F.equiv y).toAdd ∈ M ↔ χ x = χ y := by
    rw [← χ.div_mem_ker_iff]
    change F.equiv.symm (F.equiv x / F.equiv y) ∈ χ.ker ↔ _
    rw [← map_div, F.equiv.symm_apply_apply]
  have surj := Multiplicative.toAdd.surjective.comp F.equiv.surjective
  refine ⟨M, ?_, fun γ => surj.forall.trans (forall_congr' fun x => by rw [← mem, F.equiv_act]; rfl)⟩
  have := isCyclic_of_injective_ringHom (QuotientGroup.lift χ.ker χ le_rfl)
    ((QuotientGroup.injective_lift_iff ..).2 rfl)
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective.exists.1 (IsCyclic.exists_monoid_generator (α := T ⧸ χ.ker))
  refine exists_hyperbolic_pair F.genus (F.equiv y).toAdd (surj.forall.2 fun x => ?_)
  obtain ⟨k, hk⟩ := hy x
  have := (mem x (y ^ k)).2 (congrArg (QuotientGroup.lift χ.ker χ le_rfl) hk.symm)
  rw [map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul ℤ_[p], sub_eq_add_neg, ← neg_smul] at this
  exact ⟨_, this⟩

omit [IsTopologicalGroup T] in
theorem augmentation_eq_of_eval_eq {t : Index (n + 1) → ℤ_[p]} (ht : t ≠ 0) {γ : G}
    (hγ : γ ∈ fixer ρ (orthogonal t)) {a b : Iwasawa p T}
    (h : ∀ (χ : T →* PadicAlgCl p) hχ, χ ≠ 1 → (∀ x, χ (F.act γ x) = χ x) →
      Iwasawa.eval p χ hχ a = Iwasawa.eval p χ hχ b) :
    Iwasawa.augmentation p T a = Iwasawa.augmentation p T b := by
  let l : T →ₜ* Multiplicative ℤ_[p] :=
    ⟨.mk' (fun x => .ofAdd (form t (F.equiv x).toAdd)) fun x y => by
        simp only [map_mul, toAdd_mul, form_add_right, ofAdd_add],
      continuous_ofAdd.comp <| continuous_const.dotProduct <| continuous_const.matrix_mulVec <|
        continuous_toAdd.comp F.equiv.continuous⟩
  have hl (x) : l x = .ofAdd (form t (F.equiv x).toAdd) := rfl
  obtain ⟨x, hx⟩ : ∃ x, l x ≠ 1 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
    obtain ⟨u, hu⟩ := exists_form_eq_dotProduct (Pi.single i (1 : ℤ_[p]))
    exact ⟨F.equiv.symm (.ofAdd u), by simpa [hl, form_swap u t, hu] using hi⟩
  rw [← Iwasawa.augmentation_map l, ← Iwasawa.augmentation_map l]
  refine congrArg _ (Iwasawa.ext_eval_generic {l x} (by simpa using hx.symm) fun χ hχ hS => ?_)
  rw [Iwasawa.eval_map, Iwasawa.eval_map]
  refine h _ _ (fun e => hS _ (Finset.mem_singleton_self _) congr($e x)) fun y => congrArg χ ?_
  change l _ = l _
  rw [hl, hl, F.equiv_act, mem_fixer_orthogonal.1 hγ]

theorem eval_eq_of_twist (hr : IsUnit ((2 * n : ℕ) : ℤ_[p])) {t : G → Iwasawa p T}
    (ht : ∀ γ, Iwasawa.augmentation p T (t γ) = mass ρ γ) (ε : G →* ℤ_[p])
    (h : ∀ (χ : T →* PadicAlgCl p) hχ (H : Subgroup G), χ ≠ 1 → (∀ γ, γ ∈ H ↔ ∀ x, χ (F.act γ x) = χ x) →
      ∃ μ : H →* PadicAlgCl p, ∀ γ : H, μ γ ^ (2 * n) = algebraMap ℤ_[p] _ (ε γ) ∧
        Iwasawa.eval p χ hχ (F.trace γ) = μ γ * Iwasawa.eval p χ hχ (t γ))
    {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) (hne : χ ≠ 1) {γ : G}
    (hγ : ∀ x, χ (F.act γ x) = χ x) : Iwasawa.eval p χ hχ (F.trace γ) = Iwasawa.eval p χ hχ (t γ) := by
  have := IsFree.of_equiv_pi F.equiv
  have hF (γ) : Iwasawa.augmentation p T (F.trace γ) = mass ρ γ := F.augmentation_trace γ
  have hε := eq_one_of_fixes_form (ρ := ρ) F.genus hr ε fun v hv δ hδ hm => by
    have := augmentation_eq_of_eval_eq F hv hδ (a := F.trace δ ^ (2 * n))
      (b := algebraMap _ _ (ε δ) * t δ ^ (2 * n)) fun χ hχ hne hfix => by
      obtain ⟨M, -, hM⟩ := exists_eq_fixer F hχ
      obtain ⟨μ, hμ⟩ := h χ hχ _ hne hM
      obtain ⟨e, e'⟩ := hμ ⟨δ, (hM δ).2 hfix⟩
      rw [map_pow, e', mul_pow, e, map_mul, map_pow, AlgHom.commutes]
    exact (hm.pow (2 * n)).mul_eq_right.1 (by simpa [hF, ht] using this.symm)
  obtain ⟨M, pair, hM⟩ := exists_eq_fixer F hχ
  obtain ⟨μ, hμ⟩ := h χ hχ _ hne hM
  rw [(hμ ⟨γ, (hM γ).2 hγ⟩).2, eq_one_of_isUnit_mass hr pair μ fun δ hm => ?_, one_mul]
  obtain ⟨u, hu⟩ := (IsUnit.of_map (Iwasawa.augmentation p T) (t δ) (ht δ ▸ hm)).exists_right_inv
  have e : Iwasawa.eval p χ hχ (F.trace δ * u) = μ δ := by
    rw [map_mul, (hμ δ).2, mul_assoc, ← map_mul, hu, map_one, mul_one]
  refine e ▸ map_eq_one_of_pow_eq_one (Iwasawa.eval p χ hχ).toRingHom hr ?_ ?_
  · rw [map_mul, hF, ← ht, ← map_mul, hu, map_one]
  · exact congr($e ^ (2 * n)).trans (by rw [(hμ δ).1, hε, map_one])

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Existence
