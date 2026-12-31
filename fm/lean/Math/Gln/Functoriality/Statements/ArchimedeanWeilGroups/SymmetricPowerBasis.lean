import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
section
open Module
open scoped Classical
noncomputable section
namespace ArchimedeanWeilGroup.SymmetricPowerMonomialBasis
variable {V U : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid U] [Module ℂ U] {k : ℕ}

def pat (k m : ℕ) (i : Fin k) : Fin 2 := if i.val + m < k then 0 else 1
def cnt (r : Fin k → Fin 2) : ℕ := (Finset.univ.filter fun i => r i = 1).card

theorem cnt_le (r : Fin k → Fin 2) : cnt r ≤ k := by
  unfold cnt; simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) fun i => r i = 1

theorem two_ne {a : Fin 2} : ¬ a = 1 ↔ a = 0 := by
  fin_cases a <;> simp

theorem cnt_zero (r : Fin k → Fin 2) : (Finset.univ.filter fun i => r i = 0).card = k - cnt r := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) fun i => r i = 1
  simp only [two_ne, Finset.card_univ, Fintype.card_fin] at h
  unfold cnt; omega

theorem cnt_pat_eq_of_le {m : ℕ} (h : m ≤ k) : cnt (pat k m) = m := by
  have h0 : (Finset.univ.filter fun i => pat k m i = 0).card = k - m := by
    have : (Finset.univ.filter fun i => pat k m i = 0) = Finset.univ.filter fun i : Fin k => i.val < k - m := by
      refine Finset.filter_congr fun i _ => ?_
      by_cases c : i.val + m < k
      · simp only [pat, if_pos c, true_iff]; omega
      · simp only [pat, if_neg c]; simp; omega
    rw [this]
    have := Fin.card_filter_val_lt (n := k) (m := k - m)
    simpa [min_eq_right (Nat.sub_le k m)] using this
  have := cnt_zero (pat k m)
  have := cnt_le (pat k m)
  omega

theorem cnt_rev (r : Fin k → Fin 2) : cnt (fun i => Fin.rev (r i)) = k - cnt r := by
  rw [← cnt_zero]; unfold cnt; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize r i = a; fin_cases a <;> simp [Fin.rev]

theorem perm_ex {r r' : Fin k → Fin 2} (h : cnt r = cnt r') : ∃ σ : Equiv.Perm (Fin k), ∀ i, r' (σ i) = r i := by
  have e : ∀ c, Nonempty ({i // r i = c} ≃ {i // r' i = c}) := by
    intro c
    refine Fintype.card_eq.1 ?_
    rw [Fintype.card_subtype, Fintype.card_subtype]
    fin_cases c
    · simp only [Fin.zero_eta, cnt_zero, h]
    · exact h
  exact ⟨Equiv.ofFiberEquiv fun c => (e c).some, fun i => Equiv.ofFiberEquiv_map _ i⟩

theorem prod_r (d : Fin 2 → ℂ) (r : Fin k → Fin 2) : ∏ i, d (r i) = d 0 ^ (k - cnt r) * d 1 ^ cnt r := by
  have : ∀ i, d (r i) = if r i = 1 then d 1 else d 0 := by
    intro i; generalize r i = a; fin_cases a <;> simp
  simp only [this]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
  simp only [two_ne]
  rw [cnt_zero]; rfl

section
variable (s : MultilinearMap ℂ (fun _ : Fin k => V) U) (b : Fin 2 → V)

def wv (m : ℕ) : U := s fun i => b (pat k m i)

variable {s}
theorem s_eq (hs : ∀ (σ : Equiv.Perm (Fin k)) v, s (v ∘ σ) = s v) {r r' : Fin k → Fin 2} (h : cnt r = cnt r') :
    s (fun i => b (r i)) = s fun i => b (r' i) := by
  obtain ⟨σ, e⟩ := perm_ex h
  rw [← hs σ fun i => b (r' i)]
  congr 1; ext i; simp [e]

theorem symmetric_apply_basis_eq_monomial (hs : ∀ (σ : Equiv.Perm (Fin k)) v, s (v ∘ σ) = s v) (r : Fin k → Fin 2) :
    s (fun i => b (r i)) = wv s b (cnt r) :=
  s_eq b hs (cnt_pat_eq_of_le (cnt_le r)).symm

theorem act {f : U →ₗ[ℂ] U} {A : V →ₗ[ℂ] V} (hf : ∀ v, f (s v) = s fun i => A (v i))
    (d : Fin 2 → ℂ) (π : Fin 2 → Fin 2) (hA : ∀ a, A (b a) = d a • b (π a)) (r : Fin k → Fin 2) :
    f (s fun i => b (r i)) = (d 0 ^ (k - cnt r) * d 1 ^ cnt r) • s fun i => b (π (r i)) := by
  rw [hf, ← prod_r, ← s.map_smul_univ]
  simp only [hA]
end

theorem span_top {s : MultilinearMap ℂ (fun _ : Fin k => V) U} (hs : ∀ (σ : Equiv.Perm (Fin k)) v, s (v ∘ σ) = s v)
    (ht : Submodule.span ℂ (Set.range s) = ⊤) (b : Basis (Fin 2) ℂ V) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun m : Fin (k + 1) => wv s b m) := by
  rw [← ht, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  have e : v = fun i => ∑ c, b.repr (v i) c • b c := by
    ext1 i; exact (b.sum_repr (v i)).symm
  show s v ∈ _
  rw [e, s.map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [s.map_smul_univ]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨cnt r, Nat.lt_succ_of_le (cnt_le r)⟩, ?_⟩)
  exact (symmetric_apply_basis_eq_monomial b hs r).symm

theorem basis_ex {s : MultilinearMap ℂ (fun _ : Fin k => V) U} (hs : ∀ (σ : Equiv.Perm (Fin k)) v, s (v ∘ σ) = s v)
    (ht : Submodule.span ℂ (Set.range s) = ⊤) (b : Basis (Fin 2) ℂ V) (hd : finrank ℂ U = k + 1) :
    ∃ W : Basis (Fin (k + 1)) ℂ U, ∀ m, W m = wv s b m := by
  let _ : AddCommGroup U := Module.addCommMonoidToAddCommGroup ℂ
  refine ⟨basisOfTopLeSpanOfCardEqFinrank (fun m : Fin (k + 1) => wv s b m) (span_top hs ht b) (by simp [hd]), fun m => ?_⟩
  simp

theorem trace_perm (W : Basis (Fin (k + 1)) ℂ U) (f : U →ₗ[ℂ] U) (d : Fin (k + 1) → ℂ) (π : Fin (k + 1) → Fin (k + 1))
    (h : ∀ m, f (W m) = d m • W (π m)) : LinearMap.trace ℂ U f = ∑ m, if π m = m then d m else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ W f, Matrix.trace]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, h, map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
  by_cases c : π m = m <;> simp [c]

theorem core {s : MultilinearMap ℂ (fun _ : Fin k => V) U} (hs : ∀ (σ : Equiv.Perm (Fin k)) v, s (v ∘ σ) = s v)
    (ht : Submodule.span ℂ (Set.range s) = ⊤) (b : Basis (Fin 2) ℂ V) (hd : finrank ℂ U = k + 1) :
    ∃ W : Basis (Fin (k + 1)) ℂ U, ∀ (f : U →ₗ[ℂ] U) (A : V →ₗ[ℂ] V), (∀ v, f (s v) = s fun i => A (v i)) →
      (∀ α β : ℂ, A (b 0) = α • b 0 → A (b 1) = β • b 1 → ∀ m : Fin (k + 1), f (W m) = (α ^ (k - m.val) * β ^ m.val) • W m) ∧
      (∀ c c' : ℂ, A (b 0) = c • b 1 → A (b 1) = c' • b 0 → ∀ m : Fin (k + 1),
        f (W m) = (c ^ (k - m.val) * c' ^ m.val) • W (Fin.rev m)) := by
  obtain ⟨W, hW⟩ := basis_ex hs ht b hd
  refine ⟨W, fun f A hf => ⟨fun α β h0 h1 m => ?_, fun c c' h0 h1 m => ?_⟩⟩
  · have hm : m.val ≤ k := Nat.lt_succ_iff.1 m.2
    have := act b hf ![α, β] id (fun a => by fin_cases a <;> simp [h0, h1]) (pat k m.val)
    simpa [hW, wv, cnt_pat_eq_of_le hm] using this
  · have hm : m.val ≤ k := Nat.lt_succ_iff.1 m.2
    have := act b hf ![c, c'] Fin.rev (fun a => by fin_cases a <;> simp [h0, h1, Fin.rev]) (pat k m.val)
    rw [symmetric_apply_basis_eq_monomial b hs fun i => Fin.rev (pat k m.val i), cnt_rev, cnt_pat_eq_of_le hm] at this
    rw [hW, hW]
    simpa [wv, cnt_pat_eq_of_le hm, Fin.rev] using this

theorem sum_rev (k : ℕ) (g : ℕ → ℂ) : (∑ m : Fin (k + 1), if Fin.rev m = m then g m.val else 0) =
    if Even k then g (k / 2) else 0 := by
  have key : ∀ m : Fin (k + 1), Fin.rev m = m ↔ 2 * m.val = k := by
    intro m; rw [Fin.ext_iff, Fin.val_rev]; omega
  simp only [key]
  split_ifs with c
  · obtain ⟨h, rfl⟩ := c
    rw [Finset.sum_eq_single (⟨h, by omega⟩ : Fin (h + h + 1))]
    · show (if 2 * h = h + h then g h else 0) = _
      rw [if_pos (by omega), show (h + h) / 2 = h by omega]
    · intro m _ hm; rw [if_neg]; intro e; exact hm (Fin.ext (by simp; omega))
    · simp
  · refine Finset.sum_eq_zero fun m _ => if_neg fun e => c ⟨m.val, by omega⟩
end ArchimedeanWeilGroup.SymmetricPowerMonomialBasis
end
end
section
open Module Complex Representation
open scoped Quaternion Classical
noncomputable section
namespace ArchimedeanWeilGroup.SymmetricPowerComplexTrace
open ArchimedeanLanglandsParameter (W IsSym complexQuasiCharacter)
open ArchimedeanWeilGroup.SymmetricPowerMonomialBasis (core trace_perm sum_rev)
open ArchimedeanWeilGroup.WeilGroupStructure
open AutomorphicRepresentationsGL (restrictRealParameterToComplex)

theorem nrm_ne {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ) ≠ 0 := by simpa using hz

theorem complexChar_mul_complexChar₂ {z : ℂ} (hz : z ≠ 0) (l l' : ℤ) (u u' : ℂ) :
    complexQuasiCharacter l u z * complexQuasiCharacter l' u' z = complexQuasiCharacter (l + l') (u + u') z := by
  have h1 : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz (nrm_ne hz)
  unfold ArchimedeanLanglandsParameter.complexQuasiCharacter
  rw [zpow_add₀ h1, mul_add, cpow_add _ _ (nrm_ne hz)]; ring

theorem complexChar_nsmul {z : ℂ} (hz : z ≠ 0) (n : ℕ) (a : ℤ × ℂ) : complexQuasiCharacter (n • a).1 (n • a).2 z = complexQuasiCharacter a.1 a.2 z ^ n := by
  induction n with
  | zero => simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  | succ n ih => rw [succ_nsmul, pow_succ, Prod.fst_add, Prod.snd_add, ← complexChar_mul_complexChar₂ hz, ih]

theorem complexChar_nsmul_add_nsmul {z : ℂ} (hz : z ≠ 0) (n n' : ℕ) (a b : ℤ × ℂ) :
    complexQuasiCharacter (n • a + n' • b).1 (n • a + n' • b).2 z = complexQuasiCharacter a.1 a.2 z ^ n * complexQuasiCharacter b.1 b.2 z ^ n' := by
  rw [Prod.fst_add, Prod.snd_add, ← complexChar_mul_complexChar₂ hz, complexChar_nsmul hz, complexChar_nsmul hz]

theorem cpow_comb {r : ℂ} (hr : r ≠ 0) (n i : ℕ) (u u' : ℂ) :
    r ^ (2 * ((n : ℂ) * u + i * u')) = (r ^ (2 * u)) ^ n * (r ^ (2 * u')) ^ i := by
  rw [show 2 * ((n : ℂ) * u + i * u') = n * (2 * u) + i * (2 * u') by ring, cpow_add _ _ hr, cpow_nat_mul, cpow_nat_mul]

theorem complexChar_zero_eq_norm_cpow (u z : ℂ) : complexQuasiCharacter 0 u z = (‖z‖ : ℂ) ^ (2 * u) := by simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]

theorem neg_toNat (n : ℕ) : (-1 : ℂ) ^ (decide (Odd n)).toNat = (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · simp [h.neg_one_pow, Nat.not_odd_iff_even.2 h]
  · simp [h.neg_one_pow, h]

def symP (k : ℕ) (a b : ℤ × ℂ) : ComplexParameter₄ := (Multiset.range (k + 1)).map fun i : ℕ => (k - i) • a + i • b

theorem complexTrace_symPower_eq_sum (k : ℕ) (a b : ℤ × ℂ) (x : ℍˣ) : trC (symP k a b) x =
    ∑ i ∈ Finset.range (k + 1), complexQuasiCharacter ((k - i) • a + i • b).1 ((k - i) • a + i • b).2 ⟨x.val.re, x.val.imI⟩ := by
  unfold trC symP; rw [Multiset.map_map]; rfl

theorem realTrace_eq_sum_elim {x : ℍˣ} (hx : ¬ InC x) (M : RealParameter₃) : trR M x = (M.map fun a =>
    Sum.elim (fun c : Bool × ℝ => (-1 : ℂ) ^ c.1.toNat * (‖x.val‖ : ℂ) ^ (2 * (a.2 + c.2 * I))) (fun _ => 0) a.1).sum :=
  if_neg hx

section
variable {Γ : Subgroup ℍˣ} {V U : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid U] [Module ℂ U]
  {ρ : Representation ℂ Γ V} {R : Representation ℂ Γ U} {k : ℕ}

theorem ne_of_val (x : Γ) {z : ℂ} (h : x.1.val = z) : z ≠ 0 := by
  rintro rfl; exact x.1.ne_zero (by simp at h)

theorem sym_main (hs : IsSym k ρ R) (hV : finrank ℂ V = 2) (b : Basis (Fin 2) ℂ V) (a0 a1 : ℤ × ℂ)
    (h0 : ∀ (x : Γ) (z : ℂ), x.1.val = z → ρ x (b 0) = complexQuasiCharacter a0.1 a0.2 z • b 0)
    (h1 : ∀ (x : Γ) (z : ℂ), x.1.val = z → ρ x (b 1) = complexQuasiCharacter a1.1 a1.2 z • b 1) :
    Diag R ∧ (∀ x : Γ, InC x.1 → LinearMap.trace ℂ U (R x) = trC (symP k a0 a1) x.1) ∧
    ∀ x : Γ, (∀ α β : ℂ, ρ x (b 0) = α • b 0 → ρ x (b 1) = β • b 1 →
        LinearMap.trace ℂ U (R x) = ∑ i ∈ Finset.range (k + 1), α ^ (k - i) * β ^ i) ∧
      (∀ c c' : ℂ, ρ x (b 0) = c • b 1 → ρ x (b 1) = c' • b 0 →
        LinearMap.trace ℂ U (R x) = if Even k then (c * c') ^ (k / 2) else 0) := by
  obtain ⟨s, hσ, hR, ht, hd⟩ := hs
  have hd' : finrank ℂ U = k + 1 := by
    rw [hd, hV, show 2 + k - 1 = k + 1 by omega]; exact Nat.choose_succ_self_right k
  obtain ⟨W, hW⟩ := core hσ ht b hd'
  have tr : ∀ (x : Γ) (α β : ℂ), ρ x (b 0) = α • b 0 → ρ x (b 1) = β • b 1 →
      LinearMap.trace ℂ U (R x) = ∑ i ∈ Finset.range (k + 1), α ^ (k - i) * β ^ i := by
    intro x α β e0 e1
    rw [trace_perm W (R x) (fun m => α ^ (k - m.val) * β ^ m.val) id ((hW (R x) (ρ x) (hR x)).1 α β e0 e1)]
    simp only [id, if_true]
    exact Fin.sum_univ_eq_sum_range (fun i => α ^ (k - i) * β ^ i) (k + 1)
  refine ⟨⟨Fin (k + 1), inferInstance, W, fun m => ((k - m.val) • a0 + m.val • a1).1,
    fun m => ((k - m.val) • a0 + m.val • a1).2, fun x z m hx => ?_⟩, fun x hx => ?_, fun x => ⟨tr x, fun c c' e0 e1 => ?_⟩⟩
  · rw [complexChar_nsmul_add_nsmul (ne_of_val x hx)]
    exact (hW (R x) (ρ x) (hR x)).1 _ _ (h0 x z hx) (h1 x z hx) m
  · obtain ⟨z, e, e'⟩ := exists_eq_complexUnitToQuat_of_inC hx
    have hz : ((z : ℂ) : ℍ) = x.1.val := by rw [e]; rfl
    rw [tr x _ _ (h0 x z hz.symm) (h1 x z hz.symm), complexTrace_symPower_eq_sum, ← e']
    exact Finset.sum_congr rfl fun i _ => (complexChar_nsmul_add_nsmul z.ne_zero _ _ _ _).symm
  · rw [trace_perm W (R x) (fun m => c ^ (k - m.val) * c' ^ m.val) Fin.rev ((hW (R x) (ρ x) (hR x)).2 c c' e0 e1),
      sum_rev k fun m => c ^ (k - m) * c' ^ m]
    split_ifs with h
    · obtain ⟨q, rfl⟩ := h
      rw [show q + q - (q + q) / 2 = (q + q) / 2 by omega, mul_pow]
    · rfl
end

section
variable {F : Type} [Field F] {τ : F →+* ℂ} {V U : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid U] [Module ℂ U]
  {ρ : Representation ℂ (W τ) V} {R : Representation ℂ (W τ) U} {k : ℕ}

theorem zj {jx : W τ} (hj : jx.1 = quatJUnit) {x : W τ} (hx : InJ x.1) : ∃ z : ℂˣ, x = toW τ z * jx ∧ ‖x.1.val‖ = ‖(z : ℂ)‖ := by
  obtain ⟨z, e⟩ := exists_eq_mul_quatJUnit_of_inJ hx
  refine ⟨z, Subtype.ext (by simp [hj, e]), ?_⟩
  rw [e, Units.val_mul, norm_mul, norm_complexUnitToQuat, norm_j, mul_one]

theorem resRC_map_inl {α : Type} (M : Multiset α) (g : α → Bool × ℝ) (h : α → ℝ) :
    restrictRealParameterToComplex (M.map fun i => ((Sum.inl (g i) : SymmetricPowerDeduction.RI), h i)) = M.map fun i => ((0 : ℤ), ((h i : ℝ) : ℂ) + ((g i).2 : ℝ) * I) := by
  induction M using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex]
  | cons a M ih =>
    have : ∀ N : Multiset (SymmetricPowerDeduction.RI × ℝ), restrictRealParameterToComplex (((Sum.inl (g a) : SymmetricPowerDeduction.RI), h a) ::ₘ N) = ((0 : ℤ), ((h a : ℝ) : ℂ) + ((g a).2 : ℝ) * I) ::ₘ restrictRealParameterToComplex N := by
      intro N; simp [restrictRealParameterToComplex]
    rw [Multiset.map_cons, this, ih, Multiset.map_cons]

theorem class_symPower_of_two_characters (hs : IsSym k ρ R) (hV : finrank ℂ V = 2) (b : Basis (Fin 2) ℂ V) (e e' : Bool) (t t' y y' : ℝ)
    (h0 : ∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b 0) = complexQuasiCharacter 0 (y + t * I) z • b 0)
    (h1 : ∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b 1) = complexQuasiCharacter 0 (y' + t' * I) z • b 1)
    (jx : W τ) (hj : jx.1 = quatJUnit) (j0 : ρ jx (b 0) = (-1 : ℂ) ^ e.toNat • b 0) (j1 : ρ jx (b 1) = (-1 : ℂ) ^ e'.toNat • b 1) :
    Cls R (trR ((Multiset.range (k + 1)).map fun j : ℕ => ((Sum.inl (decide (Odd ((k - j) * e.toNat + j * e'.toNat)),
      ((k : ℝ) - j) * t + j * t') : SymmetricPowerDeduction.RI), ((k : ℝ) - j) * y + j * y'))) := by
  obtain ⟨hD, hC, hT⟩ := sym_main hs hV b (0, y + t * I) (0, y' + t' * I) h0 h1
  refine ⟨hD, fun x => ?_⟩
  rcases cases τ x with hx | hx
  · rw [hC x hx, trR, if_pos hx, resRC_map_inl (Multiset.range (k + 1))]
    unfold symP
    congr 1
    refine Multiset.map_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Multiset.mem_range.1 hi)
    refine Prod.ext (by simp) ?_
    simp [Nat.cast_sub hi']; ring
  · obtain ⟨z, rfl, hn⟩ := zj hj hx
    have tz : ∀ c : Fin 2, ∀ (d : ℂ) (u : ℂ) , ρ jx (b c) = d • b c → (∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b c) = complexQuasiCharacter 0 u z • b c) →
        ρ (toW τ z * jx) (b c) = (d * complexQuasiCharacter 0 u z) • b c := by
      intro c d u a a'
      rw [map_mul, Module.End.mul_apply, a, map_smul, a' (toW τ z) z rfl, smul_smul]
    have hnC : ¬ InC (toW τ z * jx).1 := fun h => not_both h hx
    rw [(hT _).1 _ _ (tz 0 _ _ j0 h0) (tz 1 _ _ j1 h1), realTrace_eq_sum_elim hnC, Multiset.map_map]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [Function.comp, Sum.elim_inl, neg_toNat, hn, complexChar_zero_eq_norm_cpow]
    rw [show (2 * ((((k : ℝ) - i) * y + i * y' : ℝ) + (((k : ℝ) - i) * t + i * t' : ℝ) * I) : ℂ) =
      2 * (((k - i : ℕ) : ℂ) * (y + t * I) + (i : ℂ) * (y' + t' * I)) by
        simp [Nat.cast_sub hi']; ring, cpow_comb (nrm_ne z.ne_zero)]
    rw [pow_add, pow_mul, pow_mul, mul_pow, mul_pow]
    ring
end
end ArchimedeanWeilGroup.SymmetricPowerComplexTrace
end
end
section
open Module Complex Representation
open scoped Quaternion Classical
noncomputable section
namespace ArchimedeanWeilGroup.SymmetricPowerConjTrace
open ArchimedeanLanglandsParameter (W IsSym complexQuasiCharacter)
open ArchimedeanWeilGroup.WeilGroupStructure
open ArchimedeanWeilGroup.SymmetricPowerComplexTrace
open AutomorphicRepresentationsGL (restrictRealParameterToComplex)

theorem sum_pair (k : ℕ) : ∀ g : ℕ → ℂ, ∑ i ∈ Finset.range (k + 1), g i =
    ∑ j ∈ Finset.range ((k + 1) / 2), (g j + g (k - j)) + if Even k then g (k / 2) else 0 := by
  induction k using Nat.twoStepInduction with
  | zero => intro g; simp
  | one => intro g; simp [Finset.sum_range_succ]
  | more k ih _ =>
    intro g
    have e : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
    have hk : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
    have hq : (k + 2) / 2 = k / 2 + 1 := by omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ', ih fun i => g (i + 1), e, Finset.sum_range_succ']
    have : ∑ j ∈ Finset.range ((k + 1) / 2), (g (j + 1) + g (k + 2 - (j + 1))) =
        ∑ j ∈ Finset.range ((k + 1) / 2), (g (j + 1) + g (k - j + 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [show k + 2 - (j + 1) = k - j + 1 by omega]
    rw [this]
    simp only [hk, hq, Nat.sub_zero]
    split_ifs <;> ring

section
variable (Y : ℝ) (x : ℍˣ)
def tq (M : Multiset SymmetricPowerDeduction.RI) : ℂ := trC (restrictRealParameterToComplex (M.map fun c => (c, Y))) x
def tj (M : Multiset SymmetricPowerDeduction.RI) : ℂ := ((M.map fun c => (c, Y)).map fun a =>
    Sum.elim (fun c : Bool × ℝ => (-1 : ℂ) ^ c.1.toNat * (‖x.val‖ : ℂ) ^ (2 * (a.2 + c.2 * I))) (fun _ => 0) a.1).sum

theorem symTrace_zero : tq Y x 0 = 0 := by simp [tq, trC, restrictRealParameterToComplex]
theorem symTraceJ_zero : tj Y x 0 = 0 := by simp [tj]
theorem symTrace_add (M N) : tq Y x (M + N) = tq Y x M + tq Y x N := by
  simp [tq, trC, restrictRealParameterToComplex, Multiset.map_add, Multiset.add_bind]
theorem tj_map_add (M N) : tj Y x (M + N) = tj Y x M + tj Y x N := by
  simp [tj, Multiset.map_add]

theorem tq_bind_eq_sum {α : Type} (M : Multiset α) (f : α → Multiset SymmetricPowerDeduction.RI) : tq Y x (M.bind f) = (M.map fun j => tq Y x (f j)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [symTrace_zero]
  | cons a M ih => simp [symTrace_add, ih]
theorem tj_bind_eq_sum {α : Type} (M : Multiset α) (f : α → Multiset SymmetricPowerDeduction.RI) : tj Y x (M.bind f) = (M.map fun j => tj Y x (f j)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [symTraceJ_zero]
  | cons a M ih => simp [tj_map_add, ih]

theorem tq_D_eq_chC_add_chC {n : ℕ} (h : 0 < n) (t : ℝ) : tq Y x (SymmetricPowerDeduction.RI.D n t) =
    complexQuasiCharacter n (Y + t * I) ⟨x.val.re, x.val.imI⟩ + complexQuasiCharacter (-n) (Y + t * I) ⟨x.val.re, x.val.imI⟩ := by
  simp [tq, trC, restrictRealParameterToComplex, SymmetricPowerDeduction.RI.D, h]
theorem tj_D_eq_zero {n : ℕ} (h : 0 < n) (t : ℝ) : tj Y x (SymmetricPowerDeduction.RI.D n t) = 0 := by
  simp [tj, SymmetricPowerDeduction.RI.D, h]
theorem tq_singleton_inl (e : Bool) (t : ℝ) : tq Y x {Sum.inl (e, t)} = complexQuasiCharacter 0 (Y + t * I) ⟨x.val.re, x.val.imI⟩ := by
  simp [tq, trC, restrictRealParameterToComplex]
theorem tj_singleton_inl (e : Bool) (t : ℝ) : tj Y x {Sum.inl (e, t)} = (-1 : ℂ) ^ e.toNat * (‖x.val‖ : ℂ) ^ (2 * (Y + t * I)) := by
  simp [tj]
end

section
variable {F : Type} [Field F] {τ : F →+* ℂ} {V U : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid U] [Module ℂ U]
  {ρ : Representation ℂ (W τ) V} {R : Representation ℂ (W τ) U} {k : ℕ}

def discreteSeriesSymPower (k m : ℕ) (t : ℝ) : Multiset SymmetricPowerDeduction.RI := ((Multiset.range ((k + 1) / 2)).bind fun j : ℕ => SymmetricPowerDeduction.RI.D (m * (k - 2 * j)) (k * t)) +
      if Even k then {Sum.inl (decide (Odd (m * (k / 2))), k * t)} else 0

theorem complexTrace_discreteSeriesSymPower (k : ℕ) {m : ℕ} (hm : 0 < m) (t y : ℝ) (x : ℍˣ) (hx : InC x) :
    tq (k * y) x (discreteSeriesSymPower k m t) = trC (symP k ((m : ℤ), y + t * I) (-(m : ℤ), y + t * I)) x := by
  obtain ⟨z, -, e'⟩ := exists_eq_complexUnitToQuat_of_inC hx
  set zz : ℂ := ⟨x.val.re, x.val.imI⟩ with hzz
  have hz : zz ≠ 0 := e' ▸ z.ne_zero
  set w : ℂ := y + t * I with hw
  have hK : (((k : ℝ) * y : ℝ) : ℂ) + (((k : ℝ) * t : ℝ) : ℂ) * I = k * w := by rw [hw]; push_cast; ring
  let g : ℕ → ℂ := fun i => complexQuasiCharacter ((k - i) • ((m : ℤ), w) + i • (-(m : ℤ), w)).1 ((k - i) • ((m : ℤ), w) + i • (-(m : ℤ), w)).2 zz
  have gv : ∀ i, i ≤ k → g i = complexQuasiCharacter (((k : ℤ) - 2 * i) * m) (k * w) zz := by
    intro i hi
    simp only [g, Prod.fst_add, Prod.snd_add, Prod.smul_mk]
    simp only [nsmul_eq_mul]
    congr 1
    · push_cast [Nat.cast_sub hi]; ring
    · push_cast [Nat.cast_sub hi]; ring
  rw [complexTrace_symPower_eq_sum, ← hzz]
  show _ = ∑ i ∈ Finset.range (k + 1), g i
  rw [sum_pair k g, discreteSeriesSymPower, symTrace_add, tq_bind_eq_sum]
  congr 1
  · change Finset.sum (Finset.range ((k + 1) / 2)) (fun j => tq (k * y) x (SymmetricPowerDeduction.RI.D (m * (k - 2 * j)) (k * t))) = _
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have h2 : 2 * j < k := by omega
    have c1 : ((m * (k - 2 * j) : ℕ) : ℤ) = ((k : ℤ) - 2 * j) * m := by
      push_cast [Nat.cast_sub h2.le]; ring
    have c2 : -((m * (k - 2 * j) : ℕ) : ℤ) = ((k : ℤ) - 2 * ((k - j : ℕ) : ℤ)) * m := by
      push_cast [Nat.cast_sub h2.le, Nat.cast_sub (show j ≤ k by omega)]; ring
    rw [tq_D_eq_chC_add_chC _ _ (Nat.mul_pos hm (by omega)), ← hzz, gv j (by omega), gv (k - j) (by omega), hK, c2, c1]
  · split_ifs with h
    · obtain ⟨q, rfl⟩ := h
      rw [tq_singleton_inl, ← hzz, gv _ (by omega), hK, show (q + q) / 2 = q by omega]
      congr 1
      push_cast; ring
    · exact symTrace_zero _ _

theorem jTrace_discreteSeriesSymPower (k : ℕ) {m : ℕ} (hm : 0 < m) (t y : ℝ) (x : ℍˣ) :
    tj (k * y) x (discreteSeriesSymPower k m t) = if Even k then
      (-1 : ℂ) ^ (m * (k / 2)) * (‖x.val‖ : ℂ) ^ (2 * ((k : ℂ) * (y + t * I))) else 0 := by
  rw [discreteSeriesSymPower, tj_map_add, tj_bind_eq_sum]
  have : (Multiset.map (fun j => tj (k * y) x (SymmetricPowerDeduction.RI.D (m * (k - 2 * j)) (k * t))) (Multiset.range ((k + 1) / 2))).sum = 0 := by
    refine Multiset.sum_eq_zero fun c hc => ?_
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hc
    have hj' := Multiset.mem_range.1 hj
    exact tj_D_eq_zero _ _ (Nat.mul_pos hm (by omega)) _
  rw [this, zero_add]
  split_ifs with h
  · rw [tj_singleton_inl, neg_toNat]
    congr 3
    push_cast; ring
  · exact symTraceJ_zero _ _

theorem class_symPower_of_discreteSeries (hs : IsSym k ρ R) (hV : finrank ℂ V = 2) (b : Basis (Fin 2) ℂ V) {m : ℕ} (hm : 0 < m) (t y : ℝ)
    (h0 : ∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b 0) = complexQuasiCharacter m (y + t * I) z • b 0)
    (h1 : ∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b 1) = complexQuasiCharacter (-m) (y + t * I) z • b 1)
    (jx : W τ) (hj : jx.1 = quatJUnit) (j0 : ρ jx (b 0) = b 1) (j1 : ρ jx (b 1) = (-1 : ℂ) ^ m • b 0) :
    Cls R (trR ((discreteSeriesSymPower k m t).map fun c => (c, (k : ℝ) * y))) := by
  obtain ⟨hD, hC, hT⟩ := sym_main (k := k) hs hV b ((m : ℤ), y + t * I) (-(m : ℤ), y + t * I) h0 h1
  refine ⟨hD, fun x => ?_⟩
  rcases cases τ x with hx | hx
  · rw [hC x hx, trR, if_pos hx]
    exact (complexTrace_discreteSeriesSymPower k hm t y x.1 hx).symm
  · obtain ⟨z, rfl, hn⟩ := zj hj hx
    have hnC : ¬ InC (toW τ z * jx).1 := fun h => not_both h hx
    have e0 : ρ (toW τ z * jx) (b 0) = complexQuasiCharacter (-m) (y + t * I) z • b 1 := by
      rw [map_mul, Module.End.mul_apply, j0, h1 (toW τ z) z rfl]
    have e1 : ρ (toW τ z * jx) (b 1) = ((-1 : ℂ) ^ m * complexQuasiCharacter m (y + t * I) z) • b 0 := by
      rw [map_mul, Module.End.mul_apply, j1, map_smul, h0 (toW τ z) z rfl, smul_smul]
    rw [(hT _).2 _ _ e0 e1, realTrace_eq_sum_elim hnC]
    refine Eq.trans ?_ (jTrace_discreteSeriesSymPower k hm t y _).symm
    split_ifs with h
    · obtain ⟨q, rfl⟩ := h
      have hr := nrm_ne z.ne_zero
      have c : complexQuasiCharacter (-m) (y + t * I) z * ((-1 : ℂ) ^ m * complexQuasiCharacter m (y + t * I) z) = (-1 : ℂ) ^ m * complexQuasiCharacter 0 (2 * (y + t * I)) z := by
        rw [mul_left_comm, complexChar_mul_complexChar₂ z.ne_zero, neg_add_cancel, two_mul]
      rw [c, complexChar_zero_eq_norm_cpow, hn, show (q + q) / 2 = q by omega, mul_pow, pow_mul]
      congr 1
      rw [← cpow_nat_mul]
      congr 1
      push_cast; ring
    · rfl
end
end ArchimedeanWeilGroup.SymmetricPowerConjTrace
end
end
section
open Module Complex Representation
open scoped Quaternion Classical
noncomputable section
namespace ArchimedeanWeilGroup.SymmetricPowerClass
open ArchimedeanLanglandsParameter (W IsSym complexQuasiCharacter IsOrderedWeightBasis)
open ArchimedeanWeilGroup.WeilGroupStructure
open ArchimedeanWeilGroup.SymmetricPowerComplexTrace
open ArchimedeanWeilGroup.SymmetricPowerConjTrace
open AutomorphicRepresentationsGL (restrictRealParameterToComplex)

theorem pair_ex {α : Type} {a b c d : α} (h : ({a, b} : Multiset α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have m : a ∈ ({c, d} : Multiset α) := h ▸ by simp
  have m' : a = c ∨ a = d := by simpa using m
  rcases m' with rfl | rfl
  · exact .inl ⟨rfl, by simpa using (Multiset.cons_inj_right a).1 (show a ::ₘ {b} = a ::ₘ {d} from h)⟩
  · rw [Multiset.pair_comm c a] at h
    exact .inr ⟨rfl, by simpa using (Multiset.cons_inj_right a).1 (show a ::ₘ {b} = a ::ₘ {c} from h)⟩

theorem map_two {α : Type} (f : Fin 2 → α) : (Finset.univ.val.map f : Multiset α) = {f 0, f 1} := by
  rw [Fin.univ_val_map]; simp [List.ofFn_succ]; rfl

theorem tr_two {V : Type} [AddCommMonoid V] [Module ℂ V] (b : Basis (Fin 2) ℂ V) (f : V →ₗ[ℂ] V) (d0 d1 : ℂ)
    (h0 : f (b 0) = d0 • b 0) (h1 : f (b 1) = d1 • b 1) : LinearMap.trace ℂ V f = d0 + d1 := by
  have := ArchimedeanWeilGroup.SymmetricPowerMonomialBasis.trace_perm (k := 1) b f ![d0, d1] id (fun m => by fin_cases m <;> simp [h0, h1])
  rw [this]; simp [Fin.sum_univ_two]

def swapBasis {V : Type} [AddCommMonoid V] [Module ℂ V] (b : Basis (Fin 2) ℂ V) : Basis (Fin 2) ℂ V := b.reindex (Equiv.swap 0 1)
theorem sw0 {V : Type} [AddCommMonoid V] [Module ℂ V] (b : Basis (Fin 2) ℂ V) : swapBasis b 0 = b 1 := by simp [swapBasis]
theorem sw1 {V : Type} [AddCommMonoid V] [Module ℂ V] (b : Basis (Fin 2) ℂ V) : swapBasis b 1 = b 0 := by simp [swapBasis]

section
variable {F : Type} [Field F] {τ : F →+* ℂ} {V U : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid U] [Module ℂ U]
  {ρ : Representation ℂ (W τ) V} {R : Representation ℂ (W τ) U} {k : ℕ}

theorem exists_weightBasis_of_complexTrace (h3 : W3) (he : W3e) (hτ : ¬ IsRealEmbedding τ) {φ : ComplexParameter₄} (hc : Cls ρ (trC φ)) (n : ℕ) (hn : φ.card = n) :
    ∃ (b : Basis (Fin n) ℂ V) (l : Fin n → ℤ) (u : Fin n → ℂ), IsOrderedWeightBasis ρ b l u ∧ φ = Finset.univ.val.map fun a => (l a, u a) := by
  subst hn
  obtain ⟨b, l, u, hw, -⟩ := ((h3 F τ V ρ φ.card).2 hτ fun _ => True).2 ⟨φ, he.2.1 φ, hc⟩
  exact ⟨b, l, u, hw, (he.2.2.2 F τ V ρ _ b l u hw).2 φ hc⟩

theorem exists_weightBasis_of_realTrace (h3 : W3) (he : W3e) (hτ : IsRealEmbedding τ) {φ : RealParameter₃} (hc : Cls ρ (trR φ)) (n : ℕ) (hn : dimR φ = n) :
    ∃ (b : Basis (Fin n) ℂ V) (l : Fin n → ℤ) (u : Fin n → ℂ) (e : Fin n → ℕ) (x : W τ), x.1 = quatJUnit ∧ IsOrderedWeightBasis ρ b l u ∧
      (∀ a, (l a = 0 → ρ x (b a) = (-1 : ℂ) ^ e a • b a) ∧
        (0 < l a → ∃ a', a'.val = a.val + 1 ∧ ρ x (b a) = b a' ∧ Odd (e a + e a' + l a)) ∧
        (l a < 0 → ∃ a', a.val = a'.val + 1 ∧ 0 < l a')) ∧ restrictRealParameterToComplex φ = Finset.univ.val.map fun a => (l a, u a) := by
  subst hn
  obtain ⟨b, l, u, e, x, hx, hw, hj, -⟩ := ((h3 F τ V ρ (dimR φ)).1 hτ fun _ => True).2 ⟨φ, he.1 φ, hc⟩
  exact ⟨b, l, u, e, x, Units.ext hx, hw, hj, (he.2.2.2 F τ V ρ _ b l u hw).1 φ hc⟩

theorem class_symPower_complexTrace (hτ : ¬ IsRealEmbedding τ) (hs : IsSym k ρ R) (hV : finrank ℂ V = 2) (b : Basis (Fin 2) ℂ V) (a0 a1 : ℤ × ℂ)
    (h0 : ∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b 0) = complexQuasiCharacter a0.1 a0.2 z • b 0)
    (h1 : ∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b 1) = complexQuasiCharacter a1.1 a1.2 z • b 1) : Cls R (trC (symP k a0 a1)) := by
  obtain ⟨hD, hC, -⟩ := sym_main hs hV b a0 a1 h0 h1
  exact ⟨hD, fun x => hC x (inC_of_not_isRealEmbedding hτ x)⟩

theorem idA (hinj : ∀ φ ψ, (∀ x, InC x ∨ InJ x → trR φ x = trR ψ x) → φ = ψ) (hτ : IsRealEmbedding τ) {φ : RealParameter₃} (hc : Cls ρ (trR φ))
    (b : Basis (Fin 2) ℂ V) (n0 n1 : ℕ) (v0 v1 : ℂ)
    (h0 : ∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b 0) = complexQuasiCharacter 0 v0 z • b 0)
    (h1 : ∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b 1) = complexQuasiCharacter 0 v1 z • b 1)
    (jx : W τ) (hj : jx.1 = quatJUnit) (j0 : ρ jx (b 0) = (-1 : ℂ) ^ n0 • b 0) (j1 : ρ jx (b 1) = (-1 : ℂ) ^ n1 • b 1) :
    φ = {((Sum.inl (decide (Odd n0), v0.im) : SymmetricPowerDeduction.RI), v0.re), ((Sum.inl (decide (Odd n1), v1.im) : SymmetricPowerDeduction.RI), v1.re)} := by
  refine hinj _ _ fun x hx => ?_
  let g : W τ := ⟨x, hx.elim (mem_weilGroup_of_inC τ) (mem_weilGroup_of_inJ τ hτ)⟩
  refine (hc.2 g).symm.trans ?_
  rcases hx with hx | hx
  · obtain ⟨z, e, e'⟩ := exists_eq_complexUnitToQuat_of_inC hx
    have hz : ((z : ℂ) : ℍ) = g.1.val := by show _ = x.val; rw [e]; rfl
    rw [tr_two b _ _ _ (h0 g z hz.symm) (h1 g z hz.symm), trR, if_pos hx, e']
    simp [trC, restrictRealParameterToComplex, Complex.re_add_im]
  · obtain ⟨z, e, hn⟩ := zj hj (x := g) hx
    have tz : ∀ (c : Fin 2) (d u : ℂ), ρ jx (b c) = d • b c → (∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b c) = complexQuasiCharacter 0 u z • b c) →
        ρ g (b c) = (d * complexQuasiCharacter 0 u z) • b c := by
      intro c d u a a'
      rw [e, map_mul, Module.End.mul_apply, a, map_smul, a' (toW τ z) z rfl, smul_smul]
    have hn' : ‖x.val‖ = ‖(z : ℂ)‖ := hn
    rw [tr_two b _ _ _ (tz 0 _ _ j0 h0) (tz 1 _ _ j1 h1), realTrace_eq_sum_elim (fun h => not_both h hx), hn']
    simp [complexChar_zero_eq_norm_cpow, Complex.re_add_im, neg_toNat]

theorem class_symPower_of_character_pair (hs : IsSym k ρ R) (hV : finrank ℂ V = 2) (b : Basis (Fin 2) ℂ V) (n0 n1 : ℕ) (v0 v1 : ℂ) (e e' : Bool) (t t' y y' : ℝ)
    (h0 : ∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b 0) = complexQuasiCharacter 0 v0 z • b 0)
    (h1 : ∀ (x : W τ) (z : ℂ), x.1.val = z → ρ x (b 1) = complexQuasiCharacter 0 v1 z • b 1)
    (jx : W τ) (hj : jx.1 = quatJUnit) (j0 : ρ jx (b 0) = (-1 : ℂ) ^ n0 • b 0) (j1 : ρ jx (b 1) = (-1 : ℂ) ^ n1 • b 1)
    (p0 : (((Sum.inl (e, t) : SymmetricPowerDeduction.RI), y) : SymmetricPowerDeduction.RI × ℝ) = ((Sum.inl (decide (Odd n0), v0.im) : SymmetricPowerDeduction.RI), v0.re))
    (p1 : (((Sum.inl (e', t') : SymmetricPowerDeduction.RI), y') : SymmetricPowerDeduction.RI × ℝ) = ((Sum.inl (decide (Odd n1), v1.im) : SymmetricPowerDeduction.RI), v1.re)) :
    Cls R (trR ((Multiset.range (k + 1)).map fun j : ℕ => ((Sum.inl (decide (Odd ((k - j) * e.toNat + j * e'.toNat)),
      ((k : ℝ) - j) * t + j * t') : SymmetricPowerDeduction.RI), ((k : ℝ) - j) * y + j * y'))) := by
  simp only [Prod.mk.injEq, Sum.inl.injEq] at p0 p1
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := p0
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := p1
  refine class_symPower_of_two_characters hs hV b _ _ _ _ _ _ (by simpa only [Complex.re_add_im] using h0) (by simpa only [Complex.re_add_im] using h1) jx hj ?_ ?_
  · rw [neg_toNat, j0]
  · rw [neg_toNat, j1]
end

theorem w4c (h3 : ArchimedeanWeilGroup.W3) (he : ArchimedeanWeilGroup.W3e) (ha : ArchimedeanWeilGroup.W4a) (h5 : ArchimedeanWeilGroup.W5) : ArchimedeanWeilGroup.W4c := by
  intro F _ τ V _ _ ρ U _ _ R k hs
  obtain ⟨-, -, -, hinj, -, -, -, -, -, -, -, -, -, -, -, -, -, hR1, hC1, -⟩ := h5
  refine ⟨fun hτ φ ψ hc hy => ?_, fun hτ φ ψ hc hy => ?_, fun U' _ _ R' ⟨e⟩ => ?_⟩
  · have hfr : (dimR φ : ℂ) = finrank ℂ V := by rw [← hR1]; exact (ha F τ V ρ _ hc).2.1
    have hfr' : finrank ℂ V = dimR φ := by exact_mod_cast hfr.symm
    rcases hy with ⟨e1, e2, t, t', y, y', rfl, rfl⟩ | ⟨m, t, y, rfl, rfl⟩
    · have hd : dimR ({((Sum.inl (e1, t) : SymmetricPowerDeduction.RI), y), ((Sum.inl (e2, t') : SymmetricPowerDeduction.RI), y')} : RealParameter₃) = 2 := by simp [dimR, SymmetricPowerDeduction.RI.dim]
      obtain ⟨b, l, u, e, x, hx, hw, hj, hr⟩ := exists_weightBasis_of_realTrace h3 he hτ hc 2 hd
      rw [map_two] at hr
      have hr' : ({((0 : ℤ), (y : ℂ) + t * I), ((0 : ℤ), (y' : ℂ) + t' * I)} : Multiset (ℤ × ℂ)) = {(l 0, u 0), (l 1, u 1)} := by
        rw [← hr]; simp [restrictRealParameterToComplex]
      have hl : l 0 = 0 ∧ l 1 = 0 := by
        rcases pair_ex hr' with ⟨p, q⟩ | ⟨p, q⟩
        · exact ⟨(congrArg Prod.fst p).symm, (congrArg Prod.fst q).symm⟩
        · exact ⟨(congrArg Prod.fst q).symm, (congrArg Prod.fst p).symm⟩
      have c0 : ∀ (g : W τ) (z : ℂ), g.1.val = z → ρ g (b 0) = complexQuasiCharacter 0 (u 0) z • b 0 := fun g z h => by
        have := hw.1 g z 0 h; rwa [hl.1] at this
      have c1 : ∀ (g : W τ) (z : ℂ), g.1.val = z → ρ g (b 1) = complexQuasiCharacter 0 (u 1) z • b 1 := fun g z h => by
        have := hw.1 g z 1 h; rwa [hl.2] at this
      have j0 := (hj 0).1 hl.1
      have j1 := (hj 1).1 hl.2
      have hV : finrank ℂ V = 2 := hfr'.trans hd
      have hid := idA hinj hτ hc b (e 0) (e 1) (u 0) (u 1) c0 c1 x hx j0 j1
      rcases pair_ex hid with ⟨p, q⟩ | ⟨p, q⟩
      · exact class_symPower_of_character_pair hs hV b _ _ _ _ e1 e2 t t' y y' c0 c1 x hx j0 j1 p q
      · refine class_symPower_of_character_pair hs hV (swapBasis b) (e 1) (e 0) (u 1) (u 0) e1 e2 t t' y y' ?_ ?_ x hx ?_ ?_ p q
        · simpa only [sw0] using c1
        · simpa only [sw1] using c0
        · rw [sw0]; exact j1
        · rw [sw1]; exact j0
    · have hd : dimR ({((Sum.inr (m, t) : SymmetricPowerDeduction.RI), y)} : RealParameter₃) = 2 := by simp [dimR, SymmetricPowerDeduction.RI.dim]
      obtain ⟨b, l, u, e, x, hx, hw, hj, hr⟩ := exists_weightBasis_of_realTrace h3 he hτ hc 2 hd
      rw [map_two] at hr
      have hr' : ({(((m : ℕ) : ℤ), (y : ℂ) + t * I), (-((m : ℕ) : ℤ), (y : ℂ) + t * I)} : Multiset (ℤ × ℂ)) = {(l 0, u 0), (l 1, u 1)} := by
        rw [← hr]; simp [restrictRealParameterToComplex]
      have hm : 0 < (m : ℕ) := m.pos
      have hmz : (0 : ℤ) < ((m : ℕ) : ℤ) := by exact_mod_cast hm
      rcases pair_ex hr' with ⟨p, q⟩ | ⟨p, q⟩
      · simp only [Prod.mk.injEq] at p q
        obtain ⟨pl, pu⟩ := p
        obtain ⟨ql, qu⟩ := q
        have c0 : ∀ (g : W τ) (z : ℂ), g.1.val = z → ρ g (b 0) = complexQuasiCharacter (m : ℕ) (y + t * I) z • b 0 := fun g z h => by
          have := hw.1 g z 0 h; rwa [← pl, ← pu] at this
        have c1 : ∀ (g : W τ) (z : ℂ), g.1.val = z → ρ g (b 1) = complexQuasiCharacter (-((m : ℕ) : ℤ)) (y + t * I) z • b 1 := fun g z h => by
          have := hw.1 g z 1 h; rwa [← ql, ← qu] at this
        obtain ⟨a', ha', j0, -⟩ := (hj 0).2.1 (pl ▸ hmz)
        have ha1 : a' = 1 := Fin.ext (by simpa using ha')
        rw [ha1] at j0
        have sq : x * x = toW τ (-1) := Subtype.ext (by simp [hx, j_sq])
        have j1 : ρ x (b 1) = (-1 : ℂ) ^ (m : ℕ) • b 0 := by
          rw [← j0, ← Module.End.mul_apply, ← map_mul, sq, c0 (toW τ (-1)) ((-1 : ℂˣ) : ℂ) rfl]
          congr 1
          simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
        exact class_symPower_of_discreteSeries hs (hfr'.trans hd) b hm t y c0 c1 x hx j0 j1
      · simp only [Prod.mk.injEq] at p q
        obtain ⟨a', ha', -⟩ := (hj 0).2.2 (by rw [← q.1]; omega)
        simp at ha'
  · have hfr : (φ.card : ℂ) = finrank ℂ V := by rw [← hC1]; exact (ha F τ V ρ _ hc).2.1
    have hfr' : finrank ℂ V = φ.card := by exact_mod_cast hfr.symm
    obtain ⟨a, a', rfl, rfl⟩ := hy
    have hd : ({a, a'} : ComplexParameter₄).card = 2 := by simp
    obtain ⟨b, l, u, hw, hr⟩ := exists_weightBasis_of_complexTrace h3 he hτ hc 2 hd
    rw [map_two] at hr
    have hV : finrank ℂ V = 2 := hfr'.trans hd
    rcases pair_ex hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact class_symPower_complexTrace hτ hs hV b _ _ (fun g z h => hw.1 g z 0 h) (fun g z h => hw.1 g z 1 h)
    · refine class_symPower_complexTrace hτ hs hV (swapBasis b) _ _ (fun g z h => ?_) (fun g z h => ?_)
      · rw [sw0]; exact hw.1 g z 1 h
      · rw [sw1]; exact hw.1 g z 0 h
  · obtain ⟨s, hσ, hR, ht, hd⟩ := hs
    let E : U ≃ₗ[ℂ] U' := e.toLinearEquiv
    refine ⟨E.toLinearMap.compMultilinearMap s, fun σ v => ?_, fun x v => ?_, ?_, ?_⟩
    · simp [hσ]
    · have := LinearMap.congr_fun (e.1.2 x) (s v)
      show R' x (E (s v)) = E (s fun i => ρ x (v i))
      rw [← hR]; exact this.symm
    · have e2 : Set.range (E.toLinearMap.compMultilinearMap s) = E.toLinearMap '' Set.range s := by
        rw [LinearMap.coe_compMultilinearMap, Set.range_comp]
      rw [e2, ← Submodule.map_span, ht, Submodule.map_top]
      exact LinearEquiv.range E
    · rw [← hd]; exact E.finrank_eq.symm
end ArchimedeanWeilGroup.SymmetricPowerClass
theorem ArchimedeanWeilGroup.w4c (h3 : ArchimedeanWeilGroup.W3) (he : ArchimedeanWeilGroup.W3e) (ha : ArchimedeanWeilGroup.W4a) (h5 : ArchimedeanWeilGroup.W5) : ArchimedeanWeilGroup.W4c := ArchimedeanWeilGroup.SymmetricPowerClass.w4c h3 he ha h5
end
end
