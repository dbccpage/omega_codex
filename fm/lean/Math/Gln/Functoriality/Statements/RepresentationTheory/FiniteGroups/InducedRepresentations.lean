import Gln.Functoriality.Statements.Statements.Cuspidality.ArtinMackeyStatements
section
open scoped Classical
noncomputable section
namespace TransferCuspidality.InducedRepBlockMatrices
variable {G H : Type} [Group G] [Group H] (i : H →* G) {N : ℕ} (ρ : H →* GL (Fin N) ℂ)

def extendByZero₆ (x : G) : Matrix (Fin N) (Fin N) ℂ := if h : ∃ y, i y = x then (ρ h.choose).val else 0

theorem extendByZero_apply (hi : Function.Injective i) (y : H) : extendByZero₆ i ρ (i y) = (ρ y).val := by
  have h : ∃ y', i y' = i y := ⟨y, rfl⟩
  rw [extendByZero₆, dif_pos h, hi h.choose_spec]

theorem extendByZero_of_not_mem_range {x : G} (h : x ∉ i.range) : extendByZero₆ i ρ x = 0 := by
  rw [extendByZero₆, dif_neg]
  exact fun ⟨y, hy⟩ => h ⟨y, hy⟩

theorem extendByZero_one (hi : Function.Injective i) : extendByZero₆ i ρ 1 = 1 := by
  have := extendByZero_apply i ρ hi 1
  simpa using this

theorem extendByZero_mul_of_left_mem (hi : Function.Injective i) {a : G} (b : G) (ha : a ∈ i.range) :
    extendByZero₆ i ρ a * extendByZero₆ i ρ b = extendByZero₆ i ρ (a * b) := by
  obtain ⟨y, rfl⟩ := ha
  by_cases hb : b ∈ i.range
  · obtain ⟨y', rfl⟩ := hb
    rw [← map_mul, extendByZero_apply i ρ hi, extendByZero_apply i ρ hi, extendByZero_apply i ρ hi, map_mul]
    rfl
  · have : i y * b ∉ i.range := fun h => hb (by
      have := i.range.mul_mem (i.range.inv_mem ⟨y, rfl⟩) h
      simpa using this)
    rw [extendByZero_of_not_mem_range i ρ hb, extendByZero_of_not_mem_range i ρ this, mul_zero]

theorem extendByZero_mul_of_right_mem (hi : Function.Injective i) (a : G) {b : G} (hb : b ∈ i.range) :
    extendByZero₆ i ρ a * extendByZero₆ i ρ b = extendByZero₆ i ρ (a * b) := by
  by_cases ha : a ∈ i.range
  · exact extendByZero_mul_of_left_mem i ρ hi b ha
  · have : a * b ∉ i.range := fun h => ha (by
      have := i.range.mul_mem h (i.range.inv_mem hb)
      simpa using this)
    rw [extendByZero_of_not_mem_range i ρ ha, extendByZero_of_not_mem_range i ρ this, zero_mul]

theorem trace_extendByZero_conj (hi : Function.Injective i) (w : G) {z : G} (hz : z ∈ i.range) :
    (extendByZero₆ i ρ (z⁻¹ * w * z)).trace = (extendByZero₆ i ρ w).trace := by
  have hz' := i.range.inv_mem hz
  rw [← extendByZero_mul_of_right_mem i ρ hi _ hz, ← extendByZero_mul_of_left_mem i ρ hi _ hz', Matrix.trace_mul_comm, ← mul_assoc,
    extendByZero_mul_of_left_mem i ρ hi _ hz, mul_inv_cancel, extendByZero_one i ρ hi, one_mul]

section
variable [Fintype (G ⧸ i.range)]

def blk (g : G) : Matrix (G ⧸ i.range) (G ⧸ i.range) (Matrix (Fin N) (Fin N) ℂ) :=
  fun u v => extendByZero₆ i ρ (u.out⁻¹ * g * v.out)

omit [Fintype (G ⧸ i.range)] in
theorem out_mem_iff (u v : G ⧸ i.range) : u.out⁻¹ * v.out ∈ i.range ↔ u = v := by
  rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq']

omit [Fintype (G ⧸ i.range)] in
theorem blk_one [DecidableEq (G ⧸ i.range)] (hi : Function.Injective i) : blk i ρ 1 = 1 := by
  ext1 u v
  by_cases h : u = v
  · subst h
    simp [blk, extendByZero_one i ρ hi]
  · rw [Matrix.one_apply_ne h]
    refine extendByZero_of_not_mem_range i ρ fun hm => h ?_
    rw [mul_one] at hm
    exact (out_mem_iff i u v).1 hm

theorem blk_mul (hi : Function.Injective i) (g g' : G) : blk i ρ (g * g') = blk i ρ g * blk i ρ g' := by
  ext1 u w
  rw [Matrix.mul_apply]
  have key : ∀ v : G ⧸ i.range, u.out⁻¹ * g * v.out ∈ i.range ↔ v = QuotientGroup.mk (g⁻¹ * u.out) := by
    intro v
    rw [eq_comm, ← QuotientGroup.out_eq' v, QuotientGroup.eq, QuotientGroup.out_eq']
    simp [mul_assoc]
  rw [Finset.sum_eq_single (QuotientGroup.mk (g⁻¹ * u.out))]
  · show _ = extendByZero₆ i ρ _ * extendByZero₆ i ρ _
    rw [extendByZero_mul_of_left_mem i ρ hi _ ((key _).2 rfl)]
    simp only [blk]
    congr 1
    group
  · intro v _ hv
    show extendByZero₆ i ρ _ * extendByZero₆ i ρ _ = 0
    rw [extendByZero_of_not_mem_range i ρ (fun h => hv ((key v).1 h)), zero_mul]
  · simp

theorem blk_trace {n : ℕ} (e : (G ⧸ i.range) × Fin N ≃ Fin n)
    (M : Matrix (G ⧸ i.range) (G ⧸ i.range) (Matrix (Fin N) (Fin N) ℂ)) :
    (Matrix.reindex e e (Matrix.comp _ _ _ _ ℂ M)).trace = ∑ u, (M u u).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm fun p => Matrix.comp _ _ _ _ ℂ M p p, Fintype.sum_prod_type]
  rfl

omit [Fintype (G ⧸ i.range)] in
theorem inner_sum [Fintype H] (hi : Function.Injective i) (w : G) :
    (∑ y : H, if i y = w then trc ρ y else 0) = (extendByZero₆ i ρ w).trace := by
  by_cases hw : w ∈ i.range
  · obtain ⟨y₀, rfl⟩ := hw
    rw [Finset.sum_eq_single y₀, if_pos rfl, extendByZero_apply i ρ hi]
    · rfl
    · intro y _ hy
      exact if_neg fun h => hy (hi h)
    · simp
  · rw [extendByZero_of_not_mem_range i ρ hw, Matrix.trace_zero, Finset.sum_eq_zero]
    intro y _
    exact if_neg fun h => hw ⟨y, h⟩

omit [Fintype (G ⧸ i.range)] in
theorem sec_bij (hi : Function.Injective i) :
    Function.Bijective fun p : (G ⧸ i.range) × H => p.1.out * i p.2 := by
  constructor
  · rintro ⟨u, y⟩ ⟨v, y'⟩ h
    simp only at h
    have huv : u = v := (out_mem_iff i u v).1 ⟨y * y'⁻¹, by
      rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul, h]⟩
    subst huv
    rw [hi (mul_left_cancel h)]
  · intro x
    have : (QuotientGroup.mk x : G ⧸ i.range).out⁻¹ * x ∈ i.range := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    obtain ⟨y, hy⟩ := this
    exact ⟨⟨QuotientGroup.mk x, y⟩, by simp [hy]⟩

theorem sum_lem [Fintype G] [Fintype H] (hi : Function.Injective i) (g : G) :
    (∑ x : G, ∑ y : H, if i y = x⁻¹ * g * x then trc ρ y else 0) =
      (Nat.card H : ℂ) * ∑ u : G ⧸ i.range, (extendByZero₆ i ρ (u.out⁻¹ * g * u.out)).trace := by
  simp only [inner_sum i ρ hi]
  rw [← (sec_bij i hi).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have : ∀ y : H, (extendByZero₆ i ρ ((u.out * i y)⁻¹ * g * (u.out * i y))).trace =
      (extendByZero₆ i ρ (u.out⁻¹ * g * u.out)).trace := by
    intro y
    rw [← trace_extendByZero_conj i ρ hi (u.out⁻¹ * g * u.out) (z := i y) ⟨y, rfl⟩]
    congr 2
    group
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

end

theorem induced_representation_exists_aux : InducedRepresentationExists := by
  intro G H _ _ _ _ i N ρ hi
  let _ : Fintype (G ⧸ i.range) := Fintype.ofFinite _
  let e : (G ⧸ i.range) × Fin N ≃ Fin (N * i.range.index) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm, Subgroup.index, Nat.card_eq_fintype_card])
  let B : G →* Matrix (G ⧸ i.range) (G ⧸ i.range) (Matrix (Fin N) (Fin N) ℂ) :=
    { toFun := blk i ρ, map_one' := blk_one i ρ hi, map_mul' := blk_mul i ρ hi }
  let Φ := (Matrix.compRingEquiv (G ⧸ i.range) (Fin N) ℂ).trans (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv
  refine ⟨MonoidHom.toHomUnits ((Φ : _ →* _).comp B), fun g => ?_⟩
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [sum_lem i ρ hi g, inv_mul_cancel_left₀ hH]
  exact blk_trace i e (blk i ρ g)

end TransferCuspidality.InducedRepBlockMatrices
end
end
section
open scoped Classical
noncomputable section
namespace TransferCuspidality.InvariantRepExtension

section core
variable {G H A : Type} [Group G] [Group H] [Group A] (i : H →* G) (ρ : H →* A) (t : G) (X : A)

theorem slide (hn : i.range.Normal) (hX : ∀ y y' : H, i y' = t * i y * t⁻¹ → X * ρ y = ρ y' * X) (l : ℕ) (y : H) :
    ∃ y'', i y * t ^ l = t ^ l * i y'' ∧ ρ y * X ^ l = X ^ l * ρ y'' := by
  induction l with
  | zero => exact ⟨y, by simp, by simp⟩
  | succ l ih =>
    obtain ⟨y₁, h₁, h₂⟩ := ih
    obtain ⟨y₂, hy₂⟩ := hn.conj_mem' (i y₁) ⟨y₁, rfl⟩ t
    have h₃ : i y₁ = t * i y₂ * t⁻¹ := by rw [hy₂]; group
    have h₄ := hX y₂ y₁ h₃
    refine ⟨y₂, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc, h₁, mul_assoc, hy₂, mul_assoc, mul_assoc]
      simp
    · rw [pow_succ, ← mul_assoc, h₂, mul_assoc, ← h₄, mul_assoc]

theorem wd (hi : Function.Injective i) {p : ℕ} (hdiv : ∀ e : ℕ, t ^ e ∈ i.range → p ∣ e) {h₀ : H} (ht : t ^ p = i h₀)
    (hXp : X ^ p = ρ h₀) {k l : ℕ} {y y' : H} (h : t ^ k * i y = t ^ l * i y') : X ^ k * ρ y = X ^ l * ρ y' := by
  wlog hkl : k ≤ l generalizing k l y y'
  · exact (this h.symm (le_of_not_ge hkl)).symm
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [pow_add, mul_assoc] at h
  have h₁ : i y = t ^ e * i y' := mul_left_cancel h
  have h₂ : t ^ e ∈ i.range := ⟨y * y'⁻¹, by rw [map_mul, map_inv, h₁]; simp⟩
  obtain ⟨m, rfl⟩ := hdiv e h₂
  rw [pow_mul, ht, ← map_pow, ← map_mul] at h₁
  rw [hi h₁, pow_add, pow_mul, hXp, map_mul, map_pow, mul_assoc]

theorem core (hi : Function.Injective i) (hn : i.range.Normal) (hX : ∀ y y' : H, i y' = t * i y * t⁻¹ → X * ρ y = ρ y' * X)
    {p : ℕ} (hdiv : ∀ e : ℕ, t ^ e ∈ i.range → p ∣ e) {h₀ : H} (ht : t ^ p = i h₀) (hXp : X ^ p = ρ h₀)
    (hs : ∀ g : G, ∃ (k : ℕ) (y : H), g = t ^ k * i y) : ∃ ρ' : G →* A, ∀ y, ρ' (i y) = ρ y := by
  choose k y hky using hs
  have W := fun {a b c d} => wd i ρ t X hi hdiv ht hXp (k := a) (l := b) (y := c) (y' := d)
  refine ⟨MonoidHom.mk' (fun g => X ^ k g * ρ (y g)) ?_, fun z => ?_⟩
  · intro a b
    obtain ⟨y'', h₁, h₂⟩ := slide i ρ t X hn hX (k b) (y a)
    have e : t ^ k (a * b) * i (y (a * b)) = t ^ (k a + k b) * i (y'' * y b) := by
      rw [← hky, map_mul, pow_add]
      conv_lhs => rw [hky a, hky b]
      rw [mul_assoc, ← mul_assoc (i (y a)), h₁]
      simp only [mul_assoc]
    rw [W e, map_mul, pow_add]
    calc X ^ k a * X ^ k b * (ρ y'' * ρ (y b)) = X ^ k a * (X ^ k b * ρ y'') * ρ (y b) := by simp only [mul_assoc]
      _ = _ := by rw [← h₂]; simp only [mul_assoc]
  · have e : t ^ k (i z) * i (y (i z)) = t ^ 0 * i z := by rw [← hky]; simp
    show X ^ k (i z) * ρ (y (i z)) = _
    rw [W e]
    simp

theorem comm (hi : Function.Injective i) (hn : i.range.Normal) (hX : ∀ y y' : H, i y' = t * i y * t⁻¹ → X * ρ y = ρ y' * X)
    {p : ℕ} {h₀ : H} (ht : t ^ p = i h₀) (y : H) : ((ρ h₀)⁻¹ * X ^ p) * ρ y = ρ y * ((ρ h₀)⁻¹ * X ^ p) := by
  obtain ⟨y'', h₁, h₂⟩ := slide i ρ t X hn hX p (h₀ * y * h₀⁻¹)
  rw [ht, ← map_mul, ← map_mul] at h₁
  have h₃ : y'' = y := by
    have := hi h₁
    simpa using this.symm
  subst h₃
  rw [mul_assoc, ← h₂, map_mul, map_mul, map_inv]
  group

theorem quot_facts [Finite G] (hn : i.range.Normal) (hp : i.range.index.Prime) (hti : t ∉ i.range) :
    (∀ e : ℕ, t ^ e ∈ i.range → i.range.index ∣ e) ∧ t ^ i.range.index ∈ i.range ∧
      ∀ g : G, ∃ (k : ℕ) (y : H), g = t ^ k * i y := by
  have := hn
  have := Fact.mk hp
  have hq : (QuotientGroup.mk t : G ⧸ i.range) ≠ 1 := fun h => hti ((QuotientGroup.eq_one_iff t).1 h)
  have hc : Nat.card (G ⧸ i.range) = i.range.index := rfl
  have h₁ : (QuotientGroup.mk t : G ⧸ i.range) ^ i.range.index = 1 := by
    rw [← hc]; exact pow_card_eq_one'
  have ho := orderOf_eq_prime h₁ hq
  refine ⟨fun e he => ?_, ?_, fun g => ?_⟩
  · rw [← ho]
    apply orderOf_dvd_of_pow_eq_one
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 he
  · apply (QuotientGroup.eq_one_iff _).1
    rw [QuotientGroup.mk_pow]
    exact h₁
  · obtain ⟨k, hk⟩ := mem_powers_of_prime_card hc hq (g' := (QuotientGroup.mk g : G ⧸ i.range))
    simp only at hk
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq] at hk
    obtain ⟨y, hy⟩ := hk
    exact ⟨k, y, by rw [hy]; simp⟩

end core

section schur
variable {H : Type} [Group H] {N : ℕ} (ρ : H →* GL (Fin N) ℂ)

def sc : ℂˣ →* GL (Fin N) ℂ := Units.map (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ)).toMonoidHom

theorem sc_comm (c : ℂˣ) (A : GL (Fin N) ℂ) : sc c * A = A * sc c :=
  Units.ext (Algebra.commutes _ _)

theorem schur (hirr : ∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) → W = ⊥ ∨ W = ⊤)
    (Y : GL (Fin N) ℂ) (hY : ∀ y, Y * ρ y = ρ y * Y) : ∃ c : ℂˣ, Y = sc c := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, Subsingleton.elim _ _⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Y.val)
  have hmem : ∀ v, v ∈ Module.End.eigenspace (Matrix.toLin' Y.val) c ↔ Y.val.mulVec v = c • v := by
    intro v
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  have hst : ∀ g, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' Y.val) c,
      Matrix.mulVec (ρ g).val v ∈ Module.End.eigenspace (Matrix.toLin' Y.val) c := by
    intro g v hv
    rw [hmem] at hv ⊢
    have h₁ : Y.val * (ρ g).val = (ρ g).val * Y.val := congrArg Units.val (hY g)
    rw [Matrix.mulVec_mulVec, h₁, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  have htop := (hirr _ hst).resolve_left hc
  have hall : ∀ v, Y.val.mulVec v = c • v := fun v => (hmem v).1 (htop ▸ Submodule.mem_top)
  have hYc : Y.val = algebraMap ℂ _ c := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hall, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, map_zero] at hYc
    exact Y.ne_zero hYc
  exact ⟨Units.mk0 c hc0, Units.ext hYc⟩

end schur

theorem invariant_irreducible_extends_aux : InvariantIrreducibleExtends := by
  intro G H _ _ _ i N ρ hi hn hp hirr hinv
  obtain ⟨t, hti⟩ : ∃ t, t ∉ i.range := by
    by_contra h
    push Not at h
    have : i.range = ⊤ := (Subgroup.eq_top_iff' _).2 h
    rw [this, Subgroup.index_top] at hp
    exact Nat.not_prime_one hp
  obtain ⟨hdiv, ⟨h₀, ht⟩, hs⟩ := quot_facts i t hn hp hti
  obtain ⟨X, hX⟩ := hinv t
  obtain ⟨c, hc⟩ := schur ρ hirr _ (comm i ρ t X hi hn hX ht.symm)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((c⁻¹ : ℂˣ) : ℂ) hp.pos
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hd
    exact (c⁻¹).ne_zero hd.symm
  have hdu : (Units.mk0 d hd0) ^ i.range.index = c⁻¹ := Units.ext (by simpa using hd)
  refine core i ρ t (sc (Units.mk0 d hd0) * X) hi hn ?_ hdiv ht.symm ?_ hs
  · intro y y' h
    rw [mul_assoc, hX y y' h, ← mul_assoc, ← mul_assoc, sc_comm]
  · have hXp : X ^ i.range.index = ρ h₀ * sc c := by
      rw [← hc]; simp
    rw [(show Commute (sc (Units.mk0 d hd0)) X from sc_comm _ _).mul_pow, hXp, ← map_pow, hdu, ← mul_assoc, sc_comm, mul_assoc,
      ← map_mul]
    simp

end TransferCuspidality.InvariantRepExtension
end
end
section
noncomputable section
namespace TransferCuspidality

theorem invariant_irreducible_extends : InvariantIrreducibleExtends := InvariantRepExtension.invariant_irreducible_extends_aux

theorem induced_representation_exists : InducedRepresentationExists := InducedRepBlockMatrices.induced_representation_exists_aux

end TransferCuspidality
end
end
