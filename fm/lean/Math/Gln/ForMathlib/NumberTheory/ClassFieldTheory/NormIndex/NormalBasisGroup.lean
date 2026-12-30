import Mathlib

noncomputable section
namespace ClassFieldTheory
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem exists_normalBasis_trace_eq_one : ∃ θ θ' : L, Algebra.trace K L θ' = 1 ∧
    ∀ l : L, l = ∑ τ : Gal(L/K), algebraMap K L (Algebra.trace K L (θ' * τ⁻¹ l)) * τ θ := by
  let b := IsGalois.normalBasis K L
  have hb : ∀ τ : Gal(L/K), b τ = τ (b 1) := fun τ => IsGalois.normalBasis_apply τ
  have hco : ∀ (τ : Gal(L/K)) (l : L), b.repr (τ⁻¹ l) 1 = b.repr l τ := by
    intro τ l
    have : (b.coord 1) ∘ₗ (τ⁻¹).toLinearMap = b.coord τ := by
      refine b.ext fun ρ => ?_
      have h1 : (τ⁻¹) (b ρ) = b (τ⁻¹ * ρ) := by rw [hb ρ, hb (τ⁻¹ * ρ)]; rfl
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, h1, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, inv_mul_eq_one, eq_comm]
    exact LinearMap.congr_fun this l
  set t := Algebra.trace K L (b 1) with ht
  have hsum : algebraMap K L t = ∑ τ, b τ := by
    rw [ht, trace_eq_sum_automorphisms]
    exact Finset.sum_congr rfl fun τ _ => (hb τ).symm
  have h1 : t * b.repr 1 1 = 1 := by
    have : b.repr (t • (1 : L)) 1 = 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, hsum, map_sum, Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    simpa using this
  have ht0 : t ≠ 0 := left_ne_zero_of_mul_eq_one h1
  obtain ⟨θ', hθ'⟩ := (LinearMap.BilinForm.toDual (Algebra.traceForm K L)
    (traceForm_nondegenerate K L)).surjective (t • b.coord 1)
  have hθ : ∀ l, Algebra.trace K L (θ' * l) = t * b.repr l 1 := by
    intro l
    have := LinearMap.congr_fun hθ' l
    rw [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply] at this
    simpa using this
  refine ⟨t⁻¹ • b 1, θ', by simpa [h1] using hθ 1, fun l => ?_⟩
  conv_lhs => rw [← b.sum_repr l]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hθ, hco, map_smul, ← hb, ← Algebra.smul_def, smul_smul]
  congr 1
  field_simp

def coordLattice (S : Subring L) (ε : L →ₗ[K] K) : AddSubgroup L where
  carrier := {l | ∀ τ : Gal(L/K), algebraMap K L (ε (τ l)) ∈ S}
  add_mem' := fun {a b} ha hb τ => by
    rw [map_add, map_add, map_add]; exact S.add_mem (ha τ) (hb τ)
  zero_mem' := fun τ => by simp
  neg_mem' := fun {a} ha τ => by
    rw [map_neg, map_neg, map_neg]; exact S.neg_mem (ha τ)

structure NormalBasisData (S : Subring L) (ε : L →ₗ[K] K) (θ : L) (d f : ℕ) : Prop where
  stab : ∀ (τ : Gal(L/K)), ∀ s ∈ S, τ s ∈ S
  d0 : (d : L) ≠ 0
  f0 : (f : L) ≠ 0
  inv : ∀ s ∈ S, ∃ w ∈ S, (1 + ((d : L) ^ 3 * f) * s) * w = 1
  one : ε 1 = 1
  exp : ∀ l : L, l = ∑ τ : Gal(L/K), algebraMap K L (ε (τ⁻¹ l)) * τ θ
  dθ : (d : L) * θ ∈ S
  dε : ∀ s ∈ S, (d : L) * algebraMap K L (ε s) ∈ S

variable {S : Subring L} {ε : L →ₗ[K] K} {θ : L} {d f : ℕ}

omit [FiniteDimensional K L] [IsGalois K L] in
theorem apply_mem_coordLattice {l : L} (hl : l ∈ coordLattice S ε) (ρ : Gal(L/K)) : ρ l ∈ coordLattice S ε :=
  fun τ => hl (τ * ρ)

omit [FiniteDimensional K L] [IsGalois K L] in
theorem algebraMap_linear_natCast_mul (n : ℕ) (l : L) : algebraMap K L (ε (n * l)) = n * algebraMap K L (ε l) := by
  rw [← nsmul_eq_mul, map_nsmul, map_nsmul, nsmul_eq_mul]

omit [IsGalois K L] in
theorem NormalBasisData.mul_mem_coordLattice (h : NormalBasisData S ε θ d f) {s : L} (hs : s ∈ S) : (d : L) * s ∈ coordLattice S ε := by
  intro τ
  rw [map_mul, map_natCast, algebraMap_linear_natCast_mul]
  exact h.dε _ (h.stab τ s hs)

omit [IsGalois K L] in
theorem NormalBasisData.mul_mem_of_mem_coordLattice (h : NormalBasisData S ε θ d f) {l : L} (hl : l ∈ coordLattice S ε) : (d : L) * l ∈ S := by
  rw [h.exp l, Finset.mul_sum]
  refine S.sum_mem fun τ _ => ?_
  have := h.stab τ _ h.dθ
  rw [map_mul, map_natCast] at this
  rw [mul_left_comm]
  exact S.mul_mem (hl _) this

def NormalBasisData.unitGroup (h : NormalBasisData S ε θ d f) : Subgroup Lˣ where
  carrier := {x | ∃ l ∈ coordLattice S ε, (x : L) = 1 + ((d : L) ^ 3 * f) ^ 2 * l}
  one_mem' := ⟨0, zero_mem _, by simp⟩
  mul_mem' := by
    rintro x y ⟨l, hl, hx⟩ ⟨m, hm, hy⟩
    refine ⟨l + m + d * ((d ^ 3 * f ^ 2) * ((d * l) * (d * m))), ?_, ?_⟩
    · refine add_mem (add_mem hl hm) (h.mul_mem_coordLattice ?_)
      exact S.mul_mem (S.mul_mem (S.pow_mem (natCast_mem S d) _) (S.pow_mem (natCast_mem S f) _))
        (S.mul_mem (h.mul_mem_of_mem_coordLattice hl) (h.mul_mem_of_mem_coordLattice hm))
    · rw [Units.val_mul, hx, hy]; ring
  inv_mem' := by
    rintro x ⟨l, hl, hx⟩
    have hd := natCast_mem S d
    have hf := natCast_mem S f
    obtain ⟨w, hw, hw1⟩ := h.inv (d ^ 2 * f * (d * l))
      (S.mul_mem (S.mul_mem (S.pow_mem hd _) hf) (h.mul_mem_of_mem_coordLattice hl))
    refine ⟨-l + d * ((d ^ 3 * f ^ 2) * ((d * l) * (d * l)) * w), ?_, ?_⟩
    · refine add_mem (neg_mem hl) (h.mul_mem_coordLattice ?_)
      exact S.mul_mem (S.mul_mem (S.mul_mem (S.pow_mem hd _) (S.pow_mem hf _))
        (S.mul_mem (h.mul_mem_of_mem_coordLattice hl) (h.mul_mem_of_mem_coordLattice hl))) hw
    · rw [Units.val_inv_eq_inv_val]
      apply inv_eq_of_mul_eq_one_right
      rw [hx]
      linear_combination (((d : L) ^ 3 * f) ^ 2 * l) ^ 2 * hw1

omit [IsGalois K L] in
theorem NormalBasisData.mem_unitGroup (h : NormalBasisData S ε θ d f) (x : Lˣ) :
    x ∈ h.unitGroup ↔ ∃ l ∈ coordLattice S ε, (x : L) = 1 + ((d : L) ^ 3 * f) ^ 2 * l := Iff.rfl

omit [IsGalois K L] in
theorem NormalBasisData.map_mem_unitGroup (h : NormalBasisData S ε θ d f) (τ : Gal(L/K)) {x : Lˣ} (hx : x ∈ h.unitGroup) :
    Units.map (τ : L →* L) x ∈ h.unitGroup := by
  obtain ⟨l, hl, hx⟩ := hx
  refine ⟨τ l, apply_mem_coordLattice hl τ, ?_⟩
  simp [hx]

omit [IsGalois K L] in
theorem NormalBasisData.exists_eq_one_add_of_mem_unitGroup (h : NormalBasisData S ε θ d f) {x : Lˣ} (hx : x ∈ h.unitGroup) :
    ∃ s ∈ S, (x : L) = 1 + ((d : L) ^ 3 * f) * s := by
  obtain ⟨l, hl, hx⟩ := hx
  refine ⟨d ^ 2 * f * (d * l), S.mul_mem (S.mul_mem (S.pow_mem (natCast_mem S d) _)
    (natCast_mem S f)) (h.mul_mem_of_mem_coordLattice hl), ?_⟩
  rw [hx]; ring

omit [IsGalois K L] in
theorem NormalBasisData.mem_unitGroup_of_eq_one_add (h : NormalBasisData S ε θ d f) {x : Lˣ} {s : L} (hs : s ∈ S)
    (hx : (x : L) = 1 + ((d : L) ^ 3 * f) ^ 3 * s) : x ∈ h.unitGroup := by
  refine ⟨d * (d ^ 2 * f * s), h.mul_mem_coordLattice (S.mul_mem (S.mul_mem (S.pow_mem (natCast_mem S d) _)
    (natCast_mem S f)) hs), ?_⟩
  rw [hx]; ring

omit [IsGalois K L] in
theorem NormalBasisData.sum_conj_eq_one (h : NormalBasisData S ε θ d f) : ∑ τ : Gal(L/K), τ θ = 1 := by
  have := h.exp 1
  simpa [h.one] using this.symm

theorem NormalBasisData.exists_eq_mul_one_add_mem (h : NormalBasisData S ε θ d f) (x : L) (hx0 : x ≠ 0)
    (hx : ∀ τ : Gal(L/K), ∃ l ∈ coordLattice S ε, τ x = x * (1 + ((d : L) ^ 3 * f) ^ 2 * l)) :
    ∃ z : K, z ≠ 0 ∧ ∃ s ∈ S, x = algebraMap K L z * (1 + (d : L) ^ 4 * f ^ 2 * s) := by
  choose l hl hx using hx
  have hd := natCast_mem S d
  have hf := natCast_mem S f
  set s : L := ∑ τ : Gal(L/K), (d * τ θ) * (d * l τ) with hs
  have hsS : s ∈ S := S.sum_mem fun τ _ => S.mul_mem
    (by simpa using h.stab τ _ h.dθ) (h.mul_mem_of_mem_coordLattice (hl τ))
  have hz : algebraMap K L (Algebra.trace K L (θ * x)) = x * (1 + (d : L) ^ 4 * f ^ 2 * s) := by
    rw [trace_eq_sum_automorphisms, hs, ← h.sum_conj_eq_one, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_mul, hx τ]; ring
  obtain ⟨w, hw, hw1⟩ := h.inv (d * f * s) (S.mul_mem (S.mul_mem hd hf) hsS)
  refine ⟨Algebra.trace K L (θ * x), fun h0 => ?_, -(s * w), S.neg_mem (S.mul_mem hsS hw), ?_⟩
  · rw [h0, map_zero] at hz
    apply hx0
    linear_combination (-w) * hz - x * hw1
  · rw [hz]
    linear_combination (x * (d : L) ^ 4 * f ^ 2 * s) * hw1

omit [IsGalois K L] in
theorem NormalBasisData.exists_eq_mul_one_add_coordLattice (h : NormalBasisData S ε θ d f) (x s : L) (hs : s ∈ S)
    (hxs : x = 1 + (d : L) ^ 4 * f ^ 2 * s)
    (hx : ∀ τ : Gal(L/K), ∃ l ∈ coordLattice S ε, τ x = x * (1 + ((d : L) ^ 3 * f) ^ 2 * l)) :
    ∃ z : K, z ≠ 0 ∧ ∃ l ∈ coordLattice S ε,
      x = algebraMap K L z * (1 + ((d : L) ^ 3 * f) ^ 2 * l) := by
  have hd := natCast_mem S d
  have hf := natCast_mem S f
  have hC : ((d : L) ^ 3 * f) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h.d0) h.f0)
  have hz : algebraMap K L (ε x) = 1 + (d : L) ^ 4 * f ^ 2 * algebraMap K L (ε s) := by
    have := algebraMap_linear_natCast_mul (ε := ε) (d ^ 4 * f ^ 2) s
    push_cast at this
    rw [hxs, map_add, map_add, h.one, map_one, this]
  obtain ⟨w, hw, hw1⟩ := h.inv (f * (d * algebraMap K L (ε s))) (S.mul_mem hf (h.dε s hs))
  have hzw : algebraMap K L (ε x) * w = 1 := by rw [hz]; linear_combination hw1
  have hz0 : algebraMap K L (ε x) ≠ 0 := left_ne_zero_of_mul_eq_one hzw
  have hz0' : ε x ≠ 0 := fun h0 => hz0 (by rw [h0, map_zero])
  have hwz : w = algebraMap K L (ε x)⁻¹ := by
    rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right hzw
  set c : K := ((d : K) ^ 3 * f) ^ 2 with hc
  have hcL : algebraMap K L c = ((d : L) ^ 3 * f) ^ 2 := by simp [hc]
  have hc0 : c ≠ 0 := fun h0 => hC (by rw [← hcL, h0, map_zero])
  refine ⟨ε x, hz0', c⁻¹ • ((ε x)⁻¹ • x - 1), fun τ => ?_, ?_⟩
  · obtain ⟨l, hl, hτ⟩ := hx τ
    set ν : L := l + d * (d ^ 2 * f ^ 2 * s * (d * l)) with hν
    have hνL : ν ∈ coordLattice S ε := add_mem hl (h.mul_mem_coordLattice (S.mul_mem (S.mul_mem
      (S.mul_mem (S.pow_mem hd _) (S.pow_mem hf _)) hs) (h.mul_mem_of_mem_coordLattice hl)))
    have h1 : τ x = x + c • ν := by
      rw [Algebra.smul_def, hcL, hτ, hν, hxs]; ring
    have h2 : ε (τ (c⁻¹ • ((ε x)⁻¹ • x - 1))) = (ε x)⁻¹ * ε ν := by
      simp only [map_smul, map_sub, map_one, h1, map_add, h.one, smul_eq_mul]
      field_simp
      ring
    rw [h2, map_mul, ← hwz]
    exact S.mul_mem hw (hνL 1)
  · rw [← hcL, Algebra.smul_def, Algebra.smul_def, map_inv₀, map_inv₀]
    have : algebraMap K L c ≠ 0 := hcL ▸ hC
    field_simp
    ring

theorem NormalBasisData.exists_div_mem_unitGroup (h : NormalBasisData S ε θ d f) (x : Lˣ)
    (hx : ∀ τ : Gal(L/K), Units.map (τ : L →* L) x / x ∈ h.unitGroup) :
    ∃ z : Kˣ, x / Units.map (algebraMap K L : K →* L) z ∈ h.unitGroup := by
  have hx' : ∀ τ : Gal(L/K), ∃ l ∈ coordLattice S ε,
      τ (x : L) = x * (1 + ((d : L) ^ 3 * f) ^ 2 * l) := by
    intro τ
    obtain ⟨l, hl, h1⟩ := hx τ
    refine ⟨l, hl, ?_⟩
    rw [← h1]
    simp [mul_div_cancel₀]
  obtain ⟨z, hz, s, hs, h1⟩ := h.exists_eq_mul_one_add_mem x x.ne_zero hx'
  have hzL : algebraMap K L z ≠ 0 := by simpa using hz
  obtain ⟨z', hz', l, hl, h2⟩ := h.exists_eq_mul_one_add_coordLattice _ s hs rfl (fun τ => by
    obtain ⟨l, hl, h3⟩ := hx' τ
    refine ⟨l, hl, ?_⟩
    rw [h1, map_mul, AlgEquiv.commutes, mul_assoc (algebraMap K L z)] at h3
    exact mul_left_cancel₀ hzL h3)
  have hzL' : algebraMap K L z' ≠ 0 := by simpa using hz'
  refine ⟨Units.mk0 (z * z') (mul_ne_zero hz hz'), l, hl, ?_⟩
  rw [Units.val_div_eq_div_val, h1, h2]
  simp only [Units.coe_map, Units.val_mk0, MonoidHom.coe_coe, map_mul]
  field_simp

omit [IsGalois K L] in
theorem map_div_mem_of_generator {A : Subgroup Lˣ} (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (hA : ∀ x ∈ A, Units.map (σ : L →* L) x ∈ A) (x : Lˣ)
    (hx : Units.map (σ : L →* L) x / x ∈ A) (τ : Gal(L/K)) :
    Units.map (τ : L →* L) x / x ∈ A := by
  obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers.mpr (hσ τ))
  induction n with
  | zero =>
    have : Units.map ((σ ^ 0 : Gal(L/K)) : L →* L) x = x := by ext; simp
    simp only [this, div_self']
    exact A.one_mem
  | succ n ih =>
    have : Units.map ((σ ^ (n + 1) : Gal(L/K)) : L →* L) x / x =
        Units.map (σ : L →* L) (Units.map ((σ ^ n : Gal(L/K)) : L →* L) x / x) *
          (Units.map (σ : L →* L) x / x) := by
      rw [map_div, div_mul_div_cancel]
      congr 1
      ext
      simp [pow_succ']
    simp only [this]
    exact A.mul_mem (hA _ ih) hx

end ClassFieldTheory
