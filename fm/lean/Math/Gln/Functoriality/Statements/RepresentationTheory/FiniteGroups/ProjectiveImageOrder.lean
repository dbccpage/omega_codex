import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.ClassFunctions
import Gln.Functoriality.Statements.Statements.Cuspidality.FamilyStatements
section
open scoped Kronecker
noncomputable section
namespace TransferCuspidality.ProjectiveImageCharacters
variable {G : Type} [Group G]

theorem trace_reindex {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix m m ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag_apply]
  exact Equiv.sum_comp e.symm (fun j => A j j)

theorem trace_inv_eq_conj [Finite G] {N : ℕ} (ρ : G →* GL (Fin N) ℂ) (g : G) :
    trc ρ g⁻¹ = (starRingEnd ℂ) (trc ρ g) := by
  have hn : 0 < orderOf g := orderOf_pos g
  have hg : g ^ orderOf g = 1 := pow_orderOf_eq_one g
  have hz := ClassFunctionFamilies.finOrdAt ρ _ g (ClassFunctionFamilies.repTrace_pow_eq_sum_roots ρ g) hg
  have e : g⁻¹ = g ^ (orderOf g - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel hn, hg]
  have e1 := ClassFunctionFamilies.repTrace_pow_eq_sum_roots ρ g 1
  rw [pow_one] at e1
  rw [e, ClassFunctionFamilies.repTrace_pow_eq_sum_roots, e1, map_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun z hz' => ?_)
  have h1 := hz z hz'
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 hn.ne'
  have hzc : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  have h2 : z ^ (orderOf g - 1) * z = 1 := by rw [← pow_succ, Nat.sub_add_cancel hn, h1]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hnorm
  simp only [Function.comp, pow_one]
  exact mul_right_cancel₀ hz0 (by rw [h2, mul_comm _ z, hzc])

def IsChar (θ : G → ℂ) : Prop := ∃ (N : ℕ) (ρ : G →* GL (Fin N) ℂ), θ = trc ρ

theorem isChar_one : IsChar (1 : G → ℂ) :=
  ⟨1, 1, by funext g; simp [trc]⟩

theorem IsChar.mul {θ θ' : G → ℂ} (h : IsChar θ) (h' : IsChar θ') : IsChar (θ * θ') := by
  obtain ⟨N, ρ, rfl⟩ := h
  obtain ⟨N', ρ', rfl⟩ := h'
  let fm : G →* Matrix (Fin (N * N')) (Fin (N * N')) ℂ :=
    { toFun := fun g => Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv ((ρ g).val ⊗ₖ (ρ' g).val)
      map_one' := by simp
      map_mul' := fun g h => by
        rw [← map_mul, ← Matrix.mul_kronecker_mul, map_mul, map_mul, Units.val_mul, Units.val_mul] }
  refine ⟨_, fm.toHomUnits, ?_⟩
  funext g
  show _ = (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv _).trace
  rw [Matrix.coe_reindexAlgEquiv, trace_reindex, Matrix.trace_kronecker]
  rfl

theorem IsChar.add {θ θ' : G → ℂ} (h : IsChar θ) (h' : IsChar θ') : IsChar (θ + θ') := by
  obtain ⟨N, ρ, rfl⟩ := h
  obtain ⟨N', ρ', rfl⟩ := h'
  let fm : G →* Matrix (Fin (N + N')) (Fin (N + N')) ℂ :=
    { toFun := fun g => Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv
        (Matrix.fromBlocks (ρ g).val 0 0 (ρ' g).val)
      map_one' := by simp
      map_mul' := fun g h => by
        rw [← map_mul, Matrix.fromBlocks_multiply]
        simp }
  refine ⟨_, fm.toHomUnits, ?_⟩
  funext g
  show _ = (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv _).trace
  rw [Matrix.coe_reindexAlgEquiv, trace_reindex]
  simp [Matrix.trace, Fintype.sum_sum_type, trc]

theorem IsChar.dual {N : ℕ} (ρ : G →* GL (Fin N) ℂ) : IsChar fun g => trc ρ g⁻¹ := by
  let fm : G →* Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun g => (ρ g⁻¹).val.transpose
      map_one' := by simp
      map_mul' := fun g h => by
        rw [mul_inv_rev, map_mul, Units.val_mul, Matrix.transpose_mul] }
  refine ⟨_, fm.toHomUnits, ?_⟩
  funext g
  show _ = (ρ g⁻¹).val.transpose.trace
  rw [Matrix.trace_transpose]
  rfl

theorem sq_pow {R : Type} [Ring R] (a : R) (h : a * a = 0) (k : ℕ) : (1 + a) ^ k = 1 + (k : R) * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    calc (1 + (k : R) * a) * (1 + a) = 1 + ((k : R) + 1) * a + (k : R) * (a * a) := by noncomm_ring
      _ = _ := by rw [h]; simp

theorem eq_of_sum {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : (x + y) * (starRingEnd ℂ) (x + y) = 4) : x = y := by
  have hxc : x * (starRingEnd ℂ) x = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]; simp
  have hyc : y * (starRingEnd ℂ) y = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hy]; simp
  have e : (x - y) * (starRingEnd ℂ) (x - y) = 0 := by
    rw [map_add] at h
    rw [map_sub]
    linear_combination 2 * hxc + 2 * hyc - h
  rw [Complex.mul_conj] at e
  have : Complex.normSq (x - y) = 0 := by exact_mod_cast e
  exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 this)

theorem scal_of [Finite G] (ρ : G →* GL (Fin 2) ℂ) (g : G) (h : trc ρ g * trc ρ g⁻¹ = 4) :
    ∃ x : ℂ, Matrix.scalar (Fin 2) x = (ρ g).val := by
  have hn : 0 < orderOf g := orderOf_pos g
  have hg : g ^ orderOf g = 1 := pow_orderOf_eq_one g
  have hz := ClassFunctionFamilies.finOrdAt ρ _ g (ClassFunctionFamilies.repTrace_pow_eq_sum_roots ρ g) hg
  set M := (ρ g).val with hM
  have hc : M.charpoly.roots.card = 2 := by
    rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim]
    simp
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 hc
  have ht : M.trace = x + y := by
    rw [Matrix.trace_eq_sum_roots_charpoly, hxy]; simp
  have hd : M.det = x * y := by
    rw [Matrix.det_eq_prod_roots_charpoly, hxy]; simp
  have hx : x ^ orderOf g = 1 := hz x (by rw [hxy]; simp)
  have hy : y ^ orderOf g = 1 := hz y (by rw [hxy]; simp)
  have hnx := Complex.norm_eq_one_of_pow_eq_one hx hn.ne'
  have hny := Complex.norm_eq_one_of_pow_eq_one hy hn.ne'
  have hxy' : x = y := by
    refine eq_of_sum hnx hny ?_
    rw [trace_inv_eq_conj] at h
    rw [← ht]
    exact h
  subst hxy'
  have hx0 : x ≠ 0 := fun e => by simp [e] at hnx
  have hch := Matrix.aeval_self_charpoly M
  rw [Matrix.charpoly_fin_two, ht, hd] at hch
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hch
  set a : Matrix (Fin 2) (Fin 2) ℂ := x⁻¹ • M - 1 with ha
  have hMa : M = x • (1 + a) := by
    rw [ha, add_sub_cancel, smul_smul, mul_inv_cancel₀ hx0, one_smul]
  have haa : a * a = 0 := by
    have e1 : M ^ 2 - (x • 1 + x • 1) * M + x • 1 * x • 1 = M * M - (x + x) • M + (x * x) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp [pow_two, add_mul, add_smul, smul_smul]
    rw [Algebra.algebraMap_eq_smul_one, e1] at hch
    have e2 : M * M = (x + x) • M - (x * x) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have : M * M = (M * M - (x + x) • M + (x * x) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) + (x + x) • M -
          (x * x) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by abel
      rw [this, hch, zero_add]
    have c1 : x⁻¹ * (x⁻¹ * (x + x)) = x⁻¹ + x⁻¹ := by field_simp
    have c2 : x⁻¹ * (x⁻¹ * (x * x)) = 1 := by field_simp
    rw [ha]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, e2, smul_sub, smul_smul, c1, c2]
    rw [add_smul, one_smul]
    abel
  have hpow : M ^ orderOf g = 1 := by
    rw [hM, ← Units.val_pow_eq_pow_val, ← map_pow, hg, map_one, Units.val_one]
  have h1 : (1 + a) ^ orderOf g = 1 := by
    rw [hMa, smul_pow, hx, one_smul] at hpow
    exact hpow
  rw [sq_pow a haa] at h1
  have hn' : ((orderOf g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have ha0 : a = 0 := by
    have : (orderOf g : ℂ) • a = 0 := by
      have e : ((orderOf g : ℕ) : Matrix (Fin 2) (Fin 2) ℂ) * a = 0 := by
        simpa using h1
      rw [← e, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    exact (smul_eq_zero.1 this).resolve_left hn'
  refine ⟨x, ?_⟩
  rw [hMa, ha0, add_zero, Matrix.smul_one_eq_diagonal]
  rfl

theorem trace_mul_trace_inv_of_mem_center (ρ : G →* GL (Fin 2) ℂ) (g : G) (hc : ρ g ∈ Subgroup.center (GL (Fin 2) ℂ)) :
    trc ρ g * trc ρ g⁻¹ = 4 := by
  obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hc
  have hc' : ρ g⁻¹ ∈ Subgroup.center (GL (Fin 2) ℂ) := by
    rw [map_inv]; exact Subgroup.inv_mem _ hc
  obtain ⟨b, hb⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hc'
  have hab : Matrix.scalar (Fin 2) (a * b) = 1 := by
    rw [map_mul, ha, hb, ← Units.val_mul, ← map_mul]; simp
  have h1 : a * b = 1 := by
    have := congrFun (congrFun hab 0) 0
    simpa using this
  simp only [trc, ← ha, ← hb, Matrix.trace_fin_two]
  simp
  linear_combination 4 * h1

theorem projCard_congr {G' : Type} [Group G'] (ρ : G →* GL (Fin 2) ℂ) (ρ' : G' →* GL (Fin 2) ℂ)
    (h : ρ.range = ρ'.range) : projCard ρ = projCard ρ' := by
  unfold projCard
  rw [MonoidHom.range_comp, MonoidHom.range_comp, h]

theorem count [Fintype G] (ρ : G →* GL (Fin 2) ℂ) (P : ℂ → ℂ) (c : ℕ) (hP : P 3 = c)
    (h : ∀ g, (trc ρ g * trc ρ g⁻¹ - 1 - 3) * P (trc ρ g * trc ρ g⁻¹ - 1) = 0)
    (hs : ∑ g, P (trc ρ g * trc ρ g⁻¹ - 1) = Nat.card G) : projCard ρ = c := by
  classical
  set φ := (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) ℂ))).comp ρ with hφ
  have hk : ∀ g, g ∈ φ.ker ↔ ρ g ∈ Subgroup.center (GL (Fin 2) ℂ) := fun g => by
    rw [MonoidHom.mem_ker, hφ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hv : ∀ g, P (trc ρ g * trc ρ g⁻¹ - 1) = if g ∈ φ.ker then (c : ℂ) else 0 := fun g => by
    by_cases hg : g ∈ φ.ker
    · rw [if_pos hg, trace_mul_trace_inv_of_mem_center ρ g ((hk g).1 hg), ← hP]
      norm_num
    · rw [if_neg hg]
      rcases mul_eq_zero.1 (h g) with e | e
      · exfalso
        obtain ⟨x, hx⟩ := scal_of ρ g (by linear_combination e)
        exact hg ((hk g).2 (Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 ⟨x, hx⟩))
      · exact e
  simp_rw [hv] at hs
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hs
  have hcard : (Finset.univ.filter fun g => g ∈ φ.ker).card = Nat.card φ.ker := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hK := Subgroup.card_mul_index φ.ker
  rw [Subgroup.index_ker] at hK
  rw [hcard] at hs
  have hpos : 0 < Nat.card φ.ker := Nat.card_pos
  have e : Nat.card φ.ker * c = Nat.card φ.ker * Nat.card φ.range := by
    have : ((Nat.card φ.ker * c : ℕ) : ℂ) = ((Nat.card G : ℕ) : ℂ) := by
      push_cast; exact hs
    rw [hK]
    exact_mod_cast this
  exact (Nat.eq_of_mul_eq_mul_left hpos e).symm
end TransferCuspidality.ProjectiveImageCharacters
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.VirtualCharacterFamilies
open TransferCuspidality.ProjectiveImageCharacters

structure Env (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] : Prop where
  m0 : ClassFunctionMatchingOver F L
  ch : ∀ (N N' : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ) (ρ' : Gal(L/F) →* GL (Fin N') ℂ) (b : Fam F),
    Aut b → MatchesFrobeniusPowers (trc ρ) b → MatchesFrobeniusPowers (trc ρ') b → trc ρ = trc ρ'
  ap : ∀ (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ) (x : Fam F) (m : ℕ),
    MatchesFrobeniusPowers (trc ρ) x → Pole x m → (Nat.card Gal(L/F) : ℂ) * m = ∑ g, trc ρ g
  l0 : SatakeFamilyIdentities₂ F
  dc : DecompositionFacts F
  pr : Pairing F
  tn : ∀ a b : Fam F, IsTemperedAutomorphic a → IsTemperedAutomorphic b → IsTemperedAutomorphic (tensorSatake a b)

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem tAdd (E : Env F L) {a b : Fam F} (ha : IsTemperedAutomorphic a) (hb : IsTemperedAutomorphic b) : IsTemperedAutomorphic (a + b) :=
  ⟨E.dc.add _ _ ha.1 hb.1, (E.l0.tempered_add_iff _ _).2 ⟨ha.2, hb.2⟩⟩

def IsTemperedMatchedCharacter (θ : Gal(L/F) → ℂ) (x : Fam F) : Prop := IsChar θ ∧ MatchesFrobeniusPowers θ x ∧ IsTemperedAutomorphic x

theorem IsTemperedMatchedCharacter.add (E : Env F L) {θ θ' : Gal(L/F) → ℂ} {x x' : Fam F} (h : IsTemperedMatchedCharacter θ x) (h' : IsTemperedMatchedCharacter θ' x') : IsTemperedMatchedCharacter (θ + θ') (x + x') :=
  ⟨h.1.add h'.1, E.m0.add _ _ _ _ h.2.1 h'.2.1, tAdd E h.2.2 h'.2.2⟩

theorem IsTemperedMatchedCharacter.mul (E : Env F L) {θ θ' : Gal(L/F) → ℂ} {x x' : Fam F} (h : IsTemperedMatchedCharacter θ x) (h' : IsTemperedMatchedCharacter θ' x') : IsTemperedMatchedCharacter (θ * θ') (tensorSatake x x') :=
  ⟨h.1.mul h'.1, E.m0.mul _ _ _ _ h.2.1 h'.2.1, E.tn _ _ h.2.2 h'.2.2⟩

theorem IsTemperedMatchedCharacter.eq (E : Env F L) {θ φ : Gal(L/F) → ℂ} {x y : Fam F} (h : IsTemperedMatchedCharacter θ x) (h' : IsTemperedMatchedCharacter φ y) (e : Iso x y) : θ = φ := by
  obtain ⟨N, ρ, rfl⟩ := h.1
  obtain ⟨N', ρ', rfl⟩ := h'.1
  exact E.ch N N' ρ ρ' x h.2.2.1 h.2.1 ((E.m0.uniq _ _ _ h'.2.1).2 (E.l0.symm _ _ e))

theorem pole_self (E : Env F L) {x : Fam F} (hx : Aut x) (ht : Aut (triv : Fam F)) : Pole x (homPoleOrder triv x) := by
  have := E.pr.pole x triv hx ht
  rw [E.l0.homE, E.l0.dual1, E.l0.comm, E.l0.oneL, E.pr.symm _ _ hx ht] at this
  exact this

theorem IsTemperedMatchedCharacter.avg (E : Env F L) {θ : Gal(L/F) → ℂ} {x : Fam F} (h : IsTemperedMatchedCharacter θ x) (ht : Aut (triv : Fam F)) :
    (Nat.card Gal(L/F) : ℂ) * homPoleOrder triv x = ∑ g, θ g := by
  obtain ⟨⟨N, ρ, rfl⟩, h1, h2⟩ := h
  exact E.ap N ρ x _ h1 (pole_self E h2.1 ht)

def VirtualCharacterMatch (θ : Gal(L/F) → ℂ) (x : Fam F) : Prop := MatchesFrobeniusPowers θ x ∧ IsTemperedAutomorphic x ∧ ∃ U u, IsTemperedMatchedCharacter U u ∧ IsTemperedMatchedCharacter (θ + U) (x + u)

theorem VirtualCharacterMatch.add (E : Env F L) {θ θ' : Gal(L/F) → ℂ} {x x' : Fam F} (h : VirtualCharacterMatch θ x) (h' : VirtualCharacterMatch θ' x') : VirtualCharacterMatch (θ + θ') (x + x') := by
  obtain ⟨a, b, U, u, c, d⟩ := h
  obtain ⟨a', b', U', u', c', d'⟩ := h'
  refine ⟨E.m0.add _ _ _ _ a a', tAdd E b b', U + U', u + u', c.add E c', ?_⟩
  have := d.add E d'
  have e1 : θ + U + (θ' + U') = θ + θ' + (U + U') := by abel
  have e2 : x + u + (x' + u') = x + x' + (u + u') := by abel
  rwa [e1, e2] at this

theorem VirtualCharacterMatch.mul (E : Env F L) {θ θ' : Gal(L/F) → ℂ} {x x' : Fam F} (h : VirtualCharacterMatch θ x) (h' : VirtualCharacterMatch θ' x') : VirtualCharacterMatch (θ * θ') (tensorSatake x x') := by
  obtain ⟨a, b, U, u, c, d⟩ := h
  obtain ⟨a', b', U', u', c', d'⟩ := h'
  refine ⟨E.m0.mul _ _ _ _ a a', E.tn _ _ b b', (θ + U) * U' + U * (θ' + U'), tensorSatake (x + u) u' + tensorSatake u (x' + u'),
    (d.mul E c').add E (c.mul E d'), ?_⟩
  have := (d.mul E d').add E (c.mul E c')
  have e1 : (θ + U) * (θ' + U') + U * U' = θ * θ' + ((θ + U) * U' + U * (θ' + U')) := by ring
  have e2 : tensorSatake (x + u) (x' + u') + tensorSatake u u' = tensorSatake x x' + (tensorSatake (x + u) u' + tensorSatake u (x' + u')) := by
    simp only [E.l0.addL, E.l0.addR]
    abel
  rwa [e1, e2] at this

theorem VirtualCharacterMatch.eq (E : Env F L) {θ φ : Gal(L/F) → ℂ} {x y : Fam F} (h : VirtualCharacterMatch θ x) (h' : VirtualCharacterMatch φ y) (e : Iso x y) : θ = φ := by
  obtain ⟨_, _, U, u, c, d⟩ := h
  obtain ⟨_, _, U', u', c', d'⟩ := h'
  have k1 := d.add E c'
  have k2 := d'.add E c
  have e1 : φ + U' + U = φ + (U + U') := by abel
  have e2 : θ + U + U' = θ + (U + U') := by abel
  have e3 : y + u' + u = y + (u + u') := by abel
  have e4 : x + u + u' = x + (u + u') := by abel
  rw [e1, e3] at k2
  rw [e2, e4] at k1
  have := k1.eq E k2 (E.l0.addI _ _ _ _ e (E.l0.refl _))
  exact add_right_cancel this

theorem VirtualCharacterMatch.avg (E : Env F L) {θ : Gal(L/F) → ℂ} {x : Fam F} (h : VirtualCharacterMatch θ x) (ht : Aut (triv : Fam F)) :
    (Nat.card Gal(L/F) : ℂ) * homPoleOrder triv x = ∑ g, θ g := by
  obtain ⟨_, hx, U, u, c, d⟩ := h
  have a1 := c.avg E ht
  have a2 := d.avg E ht
  rw [E.pr.addR _ _ _ ht hx.1 c.2.2.1] at a2
  simp only [Pi.add_apply, Finset.sum_add_distrib] at a2
  push_cast at a2
  rw [mul_add, a1] at a2
  exact add_right_cancel a2
end TransferCuspidality.VirtualCharacterFamilies

namespace TransferCuspidality
theorem cheb : TransferCuspidality.ArtinGaloisTypePairing → TransferCuspidality.ChebotarevFamilyDeterminesCharacter := by
  intro hq F L _ _ _ _ _ hG N N' ρ ρ' b hA h h'
  have q := hq F L hG
  have a1 := q N N ρ ρ b b h h hA hA
  have a2 := q N N' ρ ρ' b b h h' hA hA
  have a3 := q N' N ρ' ρ b b h' h hA hA
  have a4 := q N' N' ρ' ρ' b b h' h' hA hA
  simp only [ProjectiveImageCharacters.trace_inv_eq_conj] at a1 a2 a3 a4
  have hs : ∑ g, ((Complex.normSq (trc ρ g - trc ρ' g) : ℝ) : ℂ) = 0 := by
    simp only [← Complex.mul_conj, map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [← a1, ← a2, ← a3, ← a4]
    ring
  have hs' : ∑ g, Complex.normSq (trc ρ g - trc ρ' g) = 0 := by exact_mod_cast hs
  have := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => Complex.normSq_nonneg _).1 hs'
  funext g
  exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 (this g (Finset.mem_univ g)))
end TransferCuspidality
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.ProjectiveImageOrder
open TransferCuspidality.ProjectiveImageCharacters TransferCuspidality.VirtualCharacterFamilies
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

def tt {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℂ) : G → ℂ := fun g => trc ρ g * trc ρ g⁻¹ - 1

theorem match_of_match_add {θ U : Gal(L/F) → ℂ} {x u : Fam F} (h : MatchesFrobeniusPowers (θ + U) (x + u)) (h' : MatchesFrobeniusPowers U u) : MatchesFrobeniusPowers θ x := by
  filter_upwards [h, h'] with v a b σ hσ k
  have := a σ hσ k
  simp only [Pi.add_apply, Multiset.map_add, Multiset.sum_add] at this
  rw [b σ hσ k] at this
  exact add_right_cancel this

theorem virtualCharacterMatch_ad_two (E : Env F L) (ρ : Gal(L/F) →* GL (Fin 2) ℂ) {α β : Pl F → ℂ} (hc : IsCuspidalFamily (two α β))
    (hm : MatchesFrobeniusPowers (trc ρ) (two α β)) (hA : IsTemperedAutomorphic (ad (two α β))) (hT : IsTemperedAutomorphic (triv : Fam F)) :
    VirtualCharacterMatch (tt ρ) (ad (two α β)) := by
  have hAut := E.dc.ofCusp _ hc
  have hnz : ∀ᶠ v in cofinite, 0 ∉ two α β v := by
    filter_upwards [E.dc.nz _ hAut] with v hv using hv.1
  have hr : Rank (two α β) 2 := Eventually.of_forall fun v => by simp [two]
  have hiso := (E.l0.adE _ 2 hr (by norm_num) hnz).1
  have m1 : MatchesFrobeniusPowers (trc ρ * fun g => trc ρ g⁻¹) (hom (two α β) (two α β)) := by
    rw [E.l0.homE]
    exact E.m0.mul _ _ _ _ hm (E.m0.du 2 ρ _ hm).1
  have m2 := (E.m0.uniq _ _ _ m1).2 hiso
  have es : trc ρ * (fun g => trc ρ g⁻¹) = tt ρ + 1 := by
    funext g
    simp [tt]
  rw [es, add_comm triv] at m2
  have c1 : IsTemperedMatchedCharacter (1 : Gal(L/F) → ℂ) triv := ⟨isChar_one, E.m0.one, hT⟩
  have ic : IsChar (tt ρ + 1) := es ▸ (IsChar.mul ⟨2, ρ, rfl⟩ (IsChar.dual ρ))
  exact ⟨match_of_match_add m2 E.m0.one, hA, 1, triv, c1, ic, m2, tAdd E hA hT⟩

variable {A : Fam F} {ρ : Gal(L/F) →* GL (Fin 2) ℂ}

theorem projCard_eq_twelve (E : Env F L) (hT : Aut (triv : Fam F)) (hV : VirtualCharacterMatch (tt ρ) A) (h0 : homPoleOrder triv A = 0)
    (h2 : homPoleOrder triv (tensorSatake A A) = 1) (hi : Iso (tensorSatake (tensorSatake A A) A) (tensorSatake A A + tensorSatake A A + (A + A + A))) :
    projCard ρ = 12 := by
  have v2 := hV.mul E hV
  have v3 := v2.mul E hV
  have e := v3.eq E ((v2.add E v2).add E ((hV.add E hV).add E hV)) hi
  have a1 := hV.avg E hT
  have a2 := v2.avg E hT
  rw [h0] at a1
  rw [h2] at a2
  refine count ρ (fun z => z * z + z) 12 (by norm_num) (fun g => ?_) ?_
  · have := congrFun e g
    simp only [Pi.mul_apply, Pi.add_apply] at this
    change (tt ρ g - 3) * (tt ρ g * tt ρ g + tt ρ g) = 0
    linear_combination this
  · change ∑ g, (tt ρ g * tt ρ g + tt ρ g) = _
    simp only [Pi.mul_apply] at a2
    simp only [Finset.sum_add_distrib]
    rw [← a1, ← a2]
    push_cast
    ring

theorem projCard_eq_twentyFour (E : Env F L) (hT : Aut (triv : Fam F)) (hV : VirtualCharacterMatch (tt ρ) A) (h0 : homPoleOrder triv A = 0)
    (h3 : homPoleOrder triv (tensorSatake (tensorSatake A A) A) = 1)
    (hi : Iso (tensorSatake (tensorSatake (tensorSatake A A) A) A + (A + A + A))
      (tensorSatake (tensorSatake A A) A + tensorSatake (tensorSatake A A) A + tensorSatake (tensorSatake A A) A + tensorSatake A A)) :
    projCard ρ = 24 := by
  have v2 := hV.mul E hV
  have v3 := v2.mul E hV
  have v4 := v3.mul E hV
  have e := (v4.add E ((hV.add E hV).add E hV)).eq E (((v3.add E v3).add E v3).add E v2) hi
  have a1 := hV.avg E hT
  have a3 := v3.avg E hT
  rw [h0] at a1
  rw [h3] at a3
  refine count ρ (fun z => z * z * z - z) 24 (by norm_num) (fun g => ?_) ?_
  · have := congrFun e g
    simp only [Pi.mul_apply, Pi.add_apply] at this
    change (tt ρ g - 3) * (tt ρ g * tt ρ g * tt ρ g - tt ρ g) = 0
    linear_combination this
  · change ∑ g, (tt ρ g * tt ρ g * tt ρ g - tt ρ g) = _
    simp only [Pi.mul_apply] at a3
    simp only [Finset.sum_sub_distrib]
    rw [← a1, ← a3]
    push_cast
    ring

theorem projCard_eq_sixty (E : Env F L) (hT : Aut (triv : Fam F)) (hV : VirtualCharacterMatch (tt ρ) A) (h0 : homPoleOrder triv A = 0)
    (h2 : homPoleOrder triv (tensorSatake A A) = 1) (h4 : homPoleOrder triv (tensorSatake (tensorSatake (tensorSatake A A) A) A) = 3)
    (hi : Iso (tensorSatake (tensorSatake (tensorSatake (tensorSatake A A) A) A) A +
        (tensorSatake A A + tensorSatake A A + tensorSatake A A + tensorSatake A A + tensorSatake A A + (A + A + A)))
      (tensorSatake (tensorSatake (tensorSatake A A) A) A + tensorSatake (tensorSatake (tensorSatake A A) A) A + tensorSatake (tensorSatake (tensorSatake A A) A) A +
        (tensorSatake (tensorSatake A A) A + tensorSatake (tensorSatake A A) A))) :
    projCard ρ = 60 := by
  have v2 := hV.mul E hV
  have v3 := v2.mul E hV
  have v4 := v3.mul E hV
  have v5 := v4.mul E hV
  have e := (v5.add E (((((v2.add E v2).add E v2).add E v2).add E v2).add E ((hV.add E hV).add E hV))).eq E
    (((v4.add E v4).add E v4).add E (v3.add E v3)) hi
  have a1 := hV.avg E hT
  have a2 := v2.avg E hT
  have a4 := v4.avg E hT
  rw [h0] at a1
  rw [h2] at a2
  rw [h4] at a4
  refine count ρ (fun z => z * z * z * z - (z * z + z * z) - z) 60 (by norm_num) (fun g => ?_) ?_
  · have := congrFun e g
    simp only [Pi.mul_apply, Pi.add_apply] at this
    change (tt ρ g - 3) * (tt ρ g * tt ρ g * tt ρ g * tt ρ g - (tt ρ g * tt ρ g + tt ρ g * tt ρ g) - tt ρ g) = 0
    linear_combination this
  · change ∑ g, (tt ρ g * tt ρ g * tt ρ g * tt ρ g - (tt ρ g * tt ρ g + tt ρ g * tt ρ g) - tt ρ g) = _
    simp only [Pi.mul_apply] at a2 a4
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← a1, ← a2, ← a4]
    push_cast
    ring
end TransferCuspidality.ProjectiveImageOrder

namespace TransferCuspidality
open TransferCuspidality.ProjectiveImageCharacters TransferCuspidality.VirtualCharacterFamilies TransferCuspidality.ProjectiveImageOrder in
theorem galOrd : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdmissibleTransfers → TransferCuspidality.ClassFunctionMatching → TransferCuspidality.ArtinPoleOrderFormula → TransferCuspidality.ChebotarevFamilyDeterminesCharacter → TransferCuspidality.FiniteLevelGaloisComparison → TransferCuspidality.AdjointTracePolynomial → TransferCuspidality.GalOrd := by
  intro kit tr h0 hP hC hF hPoly F _ _ hAdm f α β hf ρ hρ
  obtain ⟨hTA, hND, hTe, hOc, hIc⟩ := hPoly F hAdm f α β hf
  obtain ⟨L, hN, hG, ρ', hρρ'⟩ := (hF F 2).1 ρ hρ.1
  obtain ⟨-, hrange, hof⟩ := (hF F 2).2 L ρ ρ' hρρ'
  have hm : MatchesFrobeniusPowers (trc ρ') (two α β) := (hof _).1 hρ
  have E : Env F L :=
    { m0 := h0 F L hG, ch := hC F L hG, ap := hP F L hG, l0 := kit.l0 F, dc := kit.dec F, pr := kit.pr F
      tn := fun a b ha hb => ((kit.tena F (tr.1 F hAdm)).2.1 a b ha hb).1 }
  have hCh : IsUnitaryHeckeCharacter₂ (fun _ : Pl F => (1 : ℂ)) := (kit.ops F).1
  have hT : IsTemperedAutomorphic (triv : Fam F) := by
    refine ⟨(kit.dec F).ofCusp _ hCh, ?_⟩
    exact ((kit.dec F).chr _ hCh).1
  have hV := virtualCharacterMatch_ad_two E ρ' ⟨f, hf⟩ hm hTA hT
  rw [projCard_congr ρ ρ' hrange]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact projCard_eq_twelve E hT.1 hV (hND h.1).1 (hND h.1).2 (hTe h)
  · exact projCard_eq_twentyFour E hT.1 hV (hND h.1).1 (hOc h).2 (hOc h).1
  · exact projCard_eq_sixty E hT.1 hV (hND h.1).1 (hND h.1).2 (hIc h).2 (hIc h).1
end TransferCuspidality

end
end
