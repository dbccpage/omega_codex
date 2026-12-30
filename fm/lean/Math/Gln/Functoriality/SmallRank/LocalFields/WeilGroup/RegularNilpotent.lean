import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
section
open scoped Matrix
open Module
namespace WeilDeligneTheory
variable {E : Type} [Field E]

section
variable {V : Type} [AddCommGroup V] [Module E V]
lemma shift {Z N : End E V} {Q μ : E} (h : Z * N = Q • (N * Z)) {v : V}
    (hv : v ∈ Z.maxGenEigenspace μ) : N v ∈ Z.maxGenEigenspace (Q * μ) := by
  rw [End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  have h1 : (Z - (Q * μ) • 1) * N = Q • (N * (Z - μ • 1)) := by
    rw [sub_mul, h, mul_sub, smul_sub]; simp [smul_smul]
  have h2 : ∀ k : ℕ, (Z - (Q * μ) • 1) ^ k * N = Q ^ k • (N * (Z - μ • 1) ^ k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h1, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_succ', ← pow_succ]
  exact ⟨k, by rw [← End.mul_apply, h2]; simp [hk]⟩
lemma gen_ne {Z : End E V} (hZ : IsUnit Z) {μ : E} {v : V} (hv : v ∈ Z.maxGenEigenspace μ)
    (h0 : v ≠ 0) : μ ≠ 0 := by
  rintro rfl
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hv
  rw [zero_smul, sub_zero] at hk
  exact h0 (((End.isUnit_iff _).1 (hZ.pow k)).1 (hk.trans (map_zero _).symm))
variable [IsAlgClosed E] [FiniteDimensional E V]
lemma ext_gen (Z : End E V) {A B : End E V} (h : ∀ μ, ∀ v ∈ Z.maxGenEigenspace μ, A v = B v) :
    A = B := by
  have : ⨆ μ, Z.maxGenEigenspace μ ≤ LinearMap.eqLocus A B := iSup_le h
  rw [End.iSup_maxGenEigenspace_eq_top] at this
  exact LinearMap.ext fun v => this trivial
lemma exists_fun (Z : End E V) (f : E → E) :
    ∃ Y : End E V, ∀ μ, ∀ v ∈ Z.maxGenEigenspace μ, Y v = f μ • v := by
  classical
  have h : Function.Bijective (DirectSum.coeLinearMap Z.maxGenEigenspace) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    Z.independent_maxGenEigenspace Z.iSup_maxGenEigenspace_eq_top
  refine ⟨(DirectSum.toModule E E V fun μ => f μ • (Z.maxGenEigenspace μ).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) h).symm.toLinearMap, fun μ v hv => ?_⟩
  have : v = DirectSum.coeLinearMap Z.maxGenEigenspace (DirectSum.of _ μ ⟨v, hv⟩) := by
    rw [DirectSum.coeLinearMap_of]
  conv_lhs => rw [this]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofBijective_symm_apply_apply,
    ← DirectSum.lof_eq_of E, DirectSum.toModule_lof]
  rfl
omit [IsAlgClosed E] in
lemma exists_scale (Q c : Eˣ) (hQ : ∀ n : ℤ, Q ^ n = 1 → n = 0) :
    ∃ f : E → Eˣ, ∀ μ ≠ 0, f (Q * μ) = c * f μ := by
  classical
  have : ∀ μ : Eˣ, ∃ n : ℤ, Q ^ n = (μ : Eˣ ⧸ Subgroup.zpowers Q).out⁻¹ * μ := fun μ =>
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (μ : Eˣ ⧸ Subgroup.zpowers Q))
  choose a ha using this
  have h : ∀ μ, a (Q * μ) = a μ + 1 := fun μ => by
    have e : ((Q * μ : Eˣ) : Eˣ ⧸ Subgroup.zpowers Q) = μ := QuotientGroup.eq.2 (by simp)
    have := ha (Q * μ)
    rw [e, mul_left_comm, ← ha] at this
    have := hQ (a (Q * μ) - (a μ + 1)) (by rw [zpow_sub, this]; group)
    omega
  refine ⟨fun μ => if h : μ = 0 then 1 else c ^ a (Units.mk0 μ h), fun μ h0 => ?_⟩
  have h1 : (Q : E) * μ ≠ 0 := mul_ne_zero Q.ne_zero h0
  simp only [dif_neg h0, dif_neg h1]
  rw [show Units.mk0 _ h1 = Q * Units.mk0 μ h0 from Units.ext rfl, h, zpow_add_one, mul_comm]
lemma scale_End {Z N : End E V} (hZ : IsUnit Z) (Q c : Eˣ) (hQ : ∀ n : ℤ, Q ^ n = 1 → n = 0)
    (h : Z * N = (Q : E) • (N * Z)) : ∃ Y : End E V, IsUnit Y ∧ Y * N = (c : E) • (N * Y) ∧
      ∀ A, Z * A = A * Z → Y * A = A * Y := by
  obtain ⟨f, hf⟩ := exists_scale Q c hQ
  obtain ⟨Y, hY⟩ := exists_fun Z fun μ => f μ
  obtain ⟨Y', hY'⟩ := exists_fun Z fun μ => (f μ)⁻¹
  refine ⟨Y, IsUnit.of_mul_eq_one Y' (ext_gen Z fun μ v hv => ?_), ext_gen Z fun μ v hv => ?_,
    fun A hA => ext_gen Z fun μ v hv => ?_⟩
  · simp [hY' μ v hv, hY μ v hv, smul_smul]
  · by_cases h0 : v = 0
    · simp [h0]
    simp [hY _ _ (shift h hv), hY μ v hv, hf μ (gen_ne hZ hv h0), smul_smul]
  · have := shift (Q := 1) (by rw [hA, one_smul]) hv
    rw [one_mul] at this
    simp [hY _ _ this, hY μ v hv]

lemma exists_cyc {A N : End E V} (hA : IsUnit A) {Q : E} (Q0 : Q ≠ 0) (hQ : ∀ n : ℕ, Q ^ n = 1 → n = 0)
    (h : A * N = Q • (N * A)) {m : ℕ} (hm : finrank E V = m + 1) (hN : N ^ m ≠ 0) :
    ∃ (v : V) (a : E), a ≠ 0 ∧ A v = a • v ∧ LinearIndependent E fun i : Fin (m + 1) => (N ^ i.val) v := by
  obtain ⟨a, v, hv, h0⟩ : ∃ a, ∃ v ∈ A.maxGenEigenspace a, (N ^ m) v ≠ 0 := by
    by_contra! c
    exact hN (ext_gen A c)
  have h1 : ∀ i : Fin (m + 1), (N ^ i.val) v ≠ 0 := fun i c => h0 (by
    rw [← Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2), pow_add, End.mul_apply, c, map_zero])
  have v0 : v ≠ 0 := by simpa using h1 0
  have a0 := gen_ne hA hv v0
  have h2 : ∀ i : ℕ, (N ^ i) v ∈ A.maxGenEigenspace (Q ^ i * a) := fun i => by
    induction i with
    | zero => simpa using hv
    | succ i ih => rw [pow_succ', pow_succ', mul_assoc]; exact shift h ih
  have inj : Function.Injective fun i : Fin (m + 1) => Q ^ i.val * a := fun i j e' => by
    have e := mul_right_cancel₀ a0 e'
    clear e'
    wlog hij : i.val ≤ j.val generalizing i j
    · exact (this j i e.symm (by omega)).symm
    have := hQ (j - i) (mul_right_cancel₀ (pow_ne_zero i.val Q0) (by
      rw [← pow_add, Nat.sub_add_cancel hij, one_mul, e]))
    exact Fin.ext (by omega)
  have li := (A.independent_maxGenEigenspace.comp inj).linearIndependent _ (fun i => h2 i) h1
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp [hm])
  have hb : ∀ i, b i = (N ^ i.val) v := fun i => by simp [b]
  have e := b.sum_repr (A v)
  rw [Fin.sum_univ_succ, hb] at e
  simp only [Fin.val_zero, pow_zero, End.one_apply] at e
  have h3 : A v - b.repr (A v) 0 • v = 0 := by
    refine Submodule.disjoint_def.1 (A.independent_maxGenEigenspace a) _
      (sub_mem ?_ (Submodule.smul_mem _ _ hv)) ?_
    · simpa using shift (Q := 1) (N := A) (by simp) hv
    · rw [sub_eq_of_eq_add' e.symm]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      refine Submodule.mem_iSup_of_mem (Q ^ i.succ.val * a) (Submodule.mem_iSup_of_mem
        (fun c => ?_) (hb _ ▸ h2 _))
      exact Fin.succ_ne_zero i (inj (by simpa using c))
  refine ⟨v, _, fun c => v0 ?_, sub_eq_zero.1 h3, li⟩
  rw [c, zero_smul, sub_zero] at h3
  exact ((End.isUnit_iff _).1 hA).1 (h3.trans (map_zero _).symm)
end

variable [IsAlgClosed E] {n : ℕ}
lemma scale_Mat {Z N : Mat n E} (hZ : IsUnit Z) (Q c : Eˣ) (hQ : ∀ n : ℤ, Q ^ n = 1 → n = 0)
    (h : Z * N = (Q : E) • (N * Z)) : ∃ Y : GL (Fin n) E, Y.val * N = (c : E) • (N * Y.val) ∧
      ∀ A, Z * A = A * Z → Y.val * A = A * Y.val := by
  let e := Matrix.toLinAlgEquiv' (R := E) (n := Fin n)
  obtain ⟨Y, h1, h2, h3⟩ := scale_End (N := e N) (hZ.map e) Q c hQ (by
    rw [← map_mul, h, map_smul, map_mul])
  refine ⟨(h1.map e.symm).unit, e.injective ?_, fun A hA => e.injective ?_⟩
  · simpa using h2
  · simpa using h3 (e A) (by rw [← map_mul, hA, map_mul])

omit [IsAlgClosed E] in
lemma nil_pow {N : Mat n E} (h : IsNilpotent N) : N ^ n = 0 := by
  have := N.aeval_self_charpoly
  rwa [← Matrix.charpoly_toLin', IsNilpotent.charpoly_eq_X_pow_finrank (φ := Matrix.toLin' N)
    (h.map Matrix.toLinAlgEquiv'),
    finrank_fin_fun, map_pow, Polynomial.aeval_X] at this

lemma regular_form {A N : Mat n E} (hn : 0 < n) (hA : IsUnit A) {Q : E} (Q0 : Q ≠ 0)
    (hQ : ∀ n : ℕ, Q ^ n = 1 → n = 0) (h : A * N = Q • (N * A)) (hN' : IsNilpotent N)
    (hN : N ^ (n - 1) ≠ 0) : ∃ (a : E) (X : GL (Fin n) E), a ≠ 0 ∧
      X.val * N * X⁻¹.val = Matrix.of (fun i j : Fin n => if j.val = i.val + 1 then (1 : E) else 0) ∧
      X.val * A * X⁻¹.val = Matrix.diagonal fun j : Fin n => a * Q⁻¹ ^ j.val := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let e := Matrix.toLinAlgEquiv' (R := E) (n := Fin (m + 1))
  obtain ⟨v, a, a0, hv, li⟩ := exists_cyc (N := e N) (hA.map e) Q0 hQ (by
    rw [← map_mul, h, map_smul, map_mul]) (m := m) (by simp) (by
      rw [← map_pow]; exact fun c => hN (e.injective (c.trans (map_zero e).symm)))
  simp only [← map_pow] at li
  replace hv : A *ᵥ v = a • v := hv
  let Y : Mat (m + 1) E := Matrix.of fun i j => (N ^ j.rev.val *ᵥ v) i
  have hY : IsUnit Y := Matrix.linearIndependent_cols_iff_isUnit.1 (li.comp _ Fin.rev_injective)
  have h1 : ∀ i : ℕ, A *ᵥ (N ^ i *ᵥ v) = (Q ^ i * a) • (N ^ i *ᵥ v) := fun i => by
    induction i with
    | zero => simpa using hv
    | succ i ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ A, h, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, smul_smul, pow_succ', mul_assoc]
  refine ⟨a * Q ^ m, hY.unit⁻¹, mul_ne_zero a0 (pow_ne_zero _ Q0), ?_, ?_⟩
  all_goals rw [inv_inv, mul_assoc, Units.inv_mul_eq_iff_eq_mul, hY.unit_spec]; ext i j
  · change (N *ᵥ (N ^ j.rev.val *ᵥ v)) i = _
    rw [Matrix.mulVec_mulVec, ← pow_succ', Matrix.mul_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [nil_pow hN']
    · rw [Finset.sum_eq_single j.castSucc (fun b _ hb => by
        rw [Matrix.of_apply (fun i j : Fin (m + 1) => ite _ _ _), if_neg fun c => hb (Fin.ext (by simpa using c.symm)),
          mul_zero]) (by simp)]
      simp only [Y, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, if_true, mul_one, Fin.val_rev]
      congr 3; omega
  · change (A *ᵥ (N ^ j.rev.val *ᵥ v)) i = _
    rw [h1, Matrix.mul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    rw [Fin.val_rev, inv_pow, mul_assoc, ← pow_sub₀ _ Q0 (Nat.lt_succ_iff.1 j.2), mul_comm]
    congr 2; omega
end WeilDeligneTheory
end
section
open scoped NumberField Pointwise Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison
open IsNilpotent hiding pow_succ
namespace WeilDeligneTheory
variable {l : ℕ} [hl : Fact l.Prime] {k : Fld} {P : Ideal Zb} {n : ℕ}
  [FiniteDimensional ℚ k] [hP : P.IsMaximal]

section
variable {E : Type} [Field E]
omit hl in
lemma semi_all {M : Type} [Monoid M] {ρ ρ' : WW k P →* M} {X : M} {F : WW k P} (hF : IsFrob k P (F : G)⁻¹)
    (h1 : X * ρ F = ρ' F * X) (h2 : ∀ σ : WW k P, (σ : G) ∈ LocalInertiaGroup k P → X * ρ σ = ρ' σ * X) (w) :
    X * ρ w = ρ' w * X := by
  let S : Subgroup (WW k P) :=
    { carrier := {w | X * ρ w = ρ' w * X}
      mul_mem' := fun {a b} ha hb => by
        change X * _ = _ * X
        rw [map_mul, map_mul]; exact SemiconjBy.mul_right ha hb
      one_mem' := by simp
      inv_mem' := fun {a} (ha : X * _ = _ * X) => by
        change X * _ = _ * X
        rw [← one_mul (X * _), ← map_one ρ', ← inv_mul_cancel a, map_mul, mul_assoc, ← mul_assoc _ X,
          ← ha, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] }
  have : F⁻¹ ^ deg k P w * ((F⁻¹ ^ deg k P w)⁻¹ * w) ∈ S :=
    mul_mem (zpow_mem (inv_mem h1) _) (h2 _ (frob_dec hF w.2))
  rwa [mul_inv_cancel_left] at this
omit hl in
lemma eq_zero_of_qq_zpow_eq_one [CharZero E] {a : ℤ} (h : (qq k P : E) ^ a = 1) : a = 0 := by
  have h' : (qq k P : ℚ) ^ a = 1 := by exact_mod_cast (show (((qq k P : ℚ) ^ a : ℚ) : E) = 1 by simpa using h)
  exact (zpow_eq_one_iff_right₀ (by positivity) (by exact_mod_cast (one_lt_residueCard₁₃ k P).ne')).1 h'
omit hl in
lemma residueCard_cast_ne_zero₆ [CharZero E] : (qq k P : E) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (one_lt_residueCard₁₃ k P)).ne'
omit hl in
lemma exists_normal_trivial_on_inertia_of_smooth {ρ : WW k P →* Mat n E} (h : Smooth ρ) : ∃ N : Fld, FiniteDimensional ℚ N ∧ k ≤ N ∧
    IsGaloisOverRat₂ N ∧ ∀ g : WW k P, (g : G) ∈ LocalInertiaGroup N P → ρ g = 1 := by
  obtain ⟨N, _, h⟩ := h
  obtain ⟨N', a, b, c⟩ := exists_normal (k ⊔ N)
  exact ⟨N', a, le_sup_left.trans b, c, fun g hg => h g (inertia_le_of_le (le_sup_left.trans b) hg)
    (Gal_anti (le_sup_right.trans b) (mem_gal_of_mem_localInertiaGroup hg))⟩
omit hl in
lemma central {ρ : WW k P →* Mat n E} (h : Smooth ρ) :
    ∃ z : WW k P, deg k P z ≠ 0 ∧ ∀ w, ρ z * ρ w = ρ w * ρ z := by
  obtain ⟨N, _, -, hN, h⟩ := exists_normal_trivial_on_inertia_of_smooth h
  obtain ⟨φ, hφ⟩ := ex_frob k P
  obtain ⟨a, a0, ha⟩ := exists_pow_Gal N φ
  let F : WW k P := ⟨φ, mem_weilGroup_of_isFrob hφ⟩
  refine ⟨F ^ a, ?_, semi_all (F := F⁻¹) (by simpa using hφ) ?_ fun σ hσ => ?_⟩
  · have := deg_zpow (mem_weilGroup_of_isFrob hφ) a
    rw [zpow_natCast, deg_frob hφ] at this
    change deg k P (φ ^ a) ≠ 0
    omega
  · rw [← map_mul, ← map_mul, ((Commute.refl F).inv_right.pow_left a).eq]
  · have := h (F ^ a * σ * (F ^ a)⁻¹ * σ⁻¹) ⟨mem_inertia_of_mem_localInertiaGroup (mul_mem (conj_II' (pow_mem (frob_loc hφ) a) hσ)
      (inv_mem hσ)), by
        have := (Gal N).mul_mem ha (hN σ _ (inv_mem ha))
        simpa [mul_assoc] using this⟩
    rw [← map_mul, ← map_mul, ← one_mul (ρ (σ * _)), ← this, ← map_mul]
    congr 1; group
omit hl in
lemma WeilDeligneRep₂.comm (V : WeilDeligneRep₂ k P E n) {σ : WW k P} (h : (σ : G) ∈ LocalInertiaGroup k P) : V.ρ σ * V.N = V.N * V.ρ σ := by
  simpa [deg_eq_zero_of_mem_localInertiaGroup h] using V.rel σ
end

lemma eps_W (h : (l : Zb) ∉ P) {w : G} (hw : w ∈ WW k P) : eps l w = (qq k P : Ql l) ^ deg k P w := by
  obtain ⟨φ, hφ⟩ := ex_frob k P
  have h1 := epsH_eq_one_of_mem_inertia h (mem_inertia_of_mem_localInertiaGroup (frob_dec hφ hw))
  rw [map_mul, map_inv, inv_mul_eq_one, map_zpow] at h1
  have := map_zpow ((Units.map (iQ l).toMonoidHom)) (padicCyclotomicCharacter₃ l φ) (deg k P w)
  rw [h1] at this
  have h2 := congrArg Units.val this
  rw [Units.val_zpow_eq_zpow_val] at h2
  refine h2.trans ?_
  change iQ l _ ^ _ = _
  rw [padicCyclotomicCharacter_frobenius₂ h hφ, map_natCast]

theorem exists_isAttachedWeilDeligne (h : (l : Zb) ∉ P) {r : G → Mat n (Ql l)} (hr : IsHom (AutomorphyLiftingStatement.loc k P) r) (r1 : r 1 = 1)
    (hc : ContinuousOn r (AutomorphyLiftingStatement.loc k P)) : ∃ V, IsAttachedWeilDeligne k P r V := by
  obtain ⟨t, ht⟩ := exists_kummer_character₃ h
  obtain ⟨N, _, hk, hN, hs⟩ := exists_normal_field_matrixNorm_sub_one_lt r1 hc (norm_l_pos (l := l)) k
  obtain ⟨M, hM, h1, h2⟩ := ht.mono h hk hN hr r1 hc hs
  obtain ⟨φ, hφ⟩ := ex_frob k P
  let c : G → Ql l := fun w => iQ l (t ((φ ^ deg k P w)⁻¹ * w))
  have cI : ∀ σ ∈ LocalInertiaGroup k P, c σ = iQ l (t σ) := fun σ hσ => by simp [c, deg_eq_zero_of_mem_localInertiaGroup hσ]
  have coc : ∀ a ∈ WW k P, ∀ b ∈ WW k P, c (a * b) = c a * (eps l b)⁻¹ + c b := fun a ha b hb => by
    have e : (φ ^ deg k P (a * b))⁻¹ * (a * b) = (φ ^ deg k P b)⁻¹ * ((φ ^ deg k P a)⁻¹ * a) *
        (φ ^ deg k P b)⁻¹⁻¹ * ((φ ^ deg k P b)⁻¹ * b) := by rw [deg_mul ha hb]; group
    have hb' := inv_mem (zpow_mem (mem_weilGroup_of_isFrob hφ) (deg k P b))
    simp only [c]
    rw [e, ht.add h (mem_inertia_of_mem_localInertiaGroup (conj_II' (weilGroup_le_loc hb') (frob_dec hφ ha))),
      ht.conj h _ (mem_inertia_of_mem_localInertiaGroup (frob_dec hφ ha)), map_add, map_mul, ← eps_eq, eps_W h hb', eps_W h hb,
      deg_inv (inv_mem_iff.1 hb'), deg_zpow (mem_weilGroup_of_isFrob hφ), deg_frob hφ, mul_one, zpow_neg, mul_comm]
  let ρ : WW k P →* Mat n (Ql l) :=
    { toFun := fun w => r w * exp (-c w • M)
      map_one' := by simp [r1, cI 1 (one_mem _), ht.one]
      map_mul' := fun a b => by
        have e : r b * (-(c a * (eps l b)⁻¹) • M) = (-c a • M) * r b := by
          rw [mul_smul_comm, h2 _ (weilGroup_le_loc b.2), smul_smul, neg_mul, inv_mul_cancel_right₀ (eps_ne _),
            smul_mul_assoc]
        rw [Subgroup.coe_mul, hr _ (weilGroup_le_loc a.2) _ (weilGroup_le_loc b.2), coc _ a.2 _ b.2, neg_add, add_smul,
          exp_add_of_commute (((Commute.refl M).smul_left _).smul_right _) (hM.smul _) (hM.smul _),
          mul_assoc, ← mul_assoc (r b), exp_semi e (hM.smul _) (hM.smul _)]
        simp only [mul_assoc] }
  have key : ∀ w : WW k P, r w = ρ w * exp (c w • M) := fun w => by
    change _ = r w * _ * _
    rw [mul_assoc, neg_smul, exp_neg_mul_exp_self (hM.smul _), mul_one]
  refine ⟨⟨ρ, M, ⟨N, inferInstance, fun g a b => ?_⟩, hM, fun w => ?_⟩, φ⁻¹, _, by simpa using hφ,
    ht.isT h, fun a σ hσ w e => ?_⟩
  · change r g * _ = 1
    rw [h1 g ⟨a.1, b⟩, cI g a, neg_smul, exp_mul_exp_neg_self (hM.smul _)]
  · change r w * _ * M = _ • (M * (r w * _))
    rw [mul_assoc, ← (TensorProductLifting.ST.commute_exp ((Commute.refl M).smul_right _)).eq, ← mul_assoc,
      h2 _ (weilGroup_le_loc w.2), eps_W h w.2, smul_mul_assoc, mul_assoc]
  · have : deg k P w = -a := ((isDeg_iff hφ).2 (by rw [e]; simpa using hσ)).deg_eq
    rw [key w]
    simp only [c]
    rw [this, e]; simp

theorem iso_of_isAttachedWeilDeligne (h : (l : Zb) ∉ P) {r : G → Mat n (Ql l)} {V V' : WeilDeligneRep₂ k P (Ql l) n}
    (hV : IsAttachedWeilDeligne k P r V) (hV' : IsAttachedWeilDeligne k P r V') : V.Iso V' := by
  obtain ⟨t, ht⟩ := exists_kummer_character₃ h
  obtain ⟨F, f, hF, hf, e⟩ := hV
  obtain ⟨F', f', hF', hf', e'⟩ := hV'
  obtain ⟨c, c0, hc⟩ := ht.prop h hf
  obtain ⟨c', c0', hc'⟩ := ht.prop h hf'
  have eI := fun (σ : WW k P) hσ => e 0 σ hσ σ (by simp)
  have eI' := fun (σ : WW k P) hσ => e' 0 σ hσ σ (by simp)
  have h1 : c • V.N = c' • V'.N := by
    obtain ⟨N, _, hk, -, a⟩ := exists_normal_trivial_on_inertia_of_smooth V.smooth
    obtain ⟨N', _, -, -, a'⟩ := exists_normal_trivial_on_inertia_of_smooth V'.smooth
    obtain ⟨σ, hσ, h0⟩ := ht.ne (N ⊔ N') inferInstance
    have s1 := inertia_le_of_le le_sup_left hσ
    have s2 := inertia_le_of_le hk s1
    have b := (eI ⟨σ, localInertiaGroup_le_weilGroup s2⟩ s2).symm.trans (eI' ⟨σ, localInertiaGroup_le_weilGroup s2⟩ s2)
    rw [a _ s1, a' _ (inertia_le_of_le le_sup_right hσ), one_mul, one_mul] at b
    have := exp_inj (V.nil.smul _) (V'.nil.smul _) b
    rw [hc _ s2, hc' _ s2, mul_comm c, mul_comm c', mul_smul, mul_smul] at this
    exact smul_right_injective _ (iQ_ne_zero h0) this
  have h2 : ∀ σ : WW k P, (σ : G) ∈ LocalInertiaGroup k P → V.ρ σ = V'.ρ σ := fun σ hσ => by
    have b := (eI σ hσ).symm.trans (eI' σ hσ)
    rw [hc _ hσ, hc' _ hσ, mul_comm c, mul_comm c', mul_smul, mul_smul, h1] at b
    exact (isUnit_exp ((V'.nil.smul _).smul _)).mul_right_cancel b
  have w1 : F ∈ WW k P := inv_mem_iff.1 (mem_weilGroup_of_isFrob hF)
  have w2 : F' ∈ WW k P := inv_mem_iff.1 (mem_weilGroup_of_isFrob hF')
  have d2 : deg k P F' = -1 := by have := deg_inv w2; rw [deg_frob hF'] at this; omega
  have hτ : F⁻¹ * F' ∈ LocalInertiaGroup k P := (deg_eq_zero (mul_mem (inv_mem w1) w2)).1 (by
    rw [deg_mul (inv_mem w1) w2, deg_frob hF, d2]; rfl)
  have q0 : (qq k P : Ql l) ≠ 0 := residueCard_cast_ne_zero₆
  have q1 : (qq k P : Ql l) - 1 ≠ 0 := fun c =>
    one_ne_zero (eq_zero_of_qq_zpow_eq_one (E := Ql l) (k := k) (P := P) (a := 1) (by rw [zpow_one]; exact sub_eq_zero.1 c))
  set β := f (F⁻¹ * F') / (qq k P - 1) with hβ
  have cm : ∀ a b : Ql l, Commute (a • V.N) (b • V.N) := fun a b =>
    ((Commute.refl _).smul_left _).smul_right _
  have h3 := semi_all (ρ := V.ρ) (ρ' := V'.ρ) (X := exp (β • V.N)) (F := ⟨F', w2⟩) hF' (by
    have a := e 1 _ hτ ⟨F', w2⟩ (by simp)
    have b := e' 1 1 (one_mem _) ⟨F', w2⟩ (by simp)
    rw [hc' 1 (one_mem _), ht.one, map_zero, mul_zero, zero_smul, exp_zero, mul_one] at b
    have d : V.ρ ⟨F', w2⟩ * ((f (F⁻¹ * F') + β) • V.N) = (β • V.N) * V.ρ ⟨F', w2⟩ := by
      rw [mul_smul_comm, V.rel, smul_smul, smul_mul_assoc]
      congr 1
      change _ * _ ^ deg k P F' = _
      rw [d2, hβ]; field_simp; ring
    rw [← b, a, mul_assoc, ← exp_add_of_commute (cm _ _) (V.nil.smul _) (V.nil.smul _), ← add_smul,
      exp_semi d (V.nil.smul _) (V.nil.smul _)]) fun σ hσ => by
    rw [← h2 σ hσ]
    exact (TensorProductLifting.ST.commute_exp (Commute.smul_right (V.comm hσ) β)).eq.symm
  obtain ⟨z, z0, hz⟩ := central V'.smooth
  obtain ⟨Y, y1, y2⟩ := scale_Mat (N := V'.N) ((Group.isUnit z).map V'.ρ)
    (Units.mk0 _ (zpow_ne_zero (deg k P z) q0)) (Units.mk0 _ (div_ne_zero c0 c0')) (fun a ha => by
      have := congrArg Units.val ha
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_mul] at this
      exact (mul_eq_zero.1 (eq_zero_of_qq_zpow_eq_one this)).resolve_left z0) (V'.rel z)
  refine ⟨Y * (isUnit_exp (V.nil.smul β)).unit, ?_, fun w => ?_⟩
  · have : V.N = (c' / c) • V'.N := by
      rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ c0]
    rw [Units.val_mul, IsUnit.unit_spec, mul_assoc,
      ← (TensorProductLifting.ST.commute_exp ((Commute.refl V.N).smul_right β)).eq, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [this, mul_smul_comm, y1, smul_smul, Units.val_mk0, div_mul_div_cancel₀ c0, div_self c0', one_smul]
  · rw [Units.val_mul, IsUnit.unit_spec, mul_assoc, h3, ← mul_assoc, y2 _ (hz w), mul_assoc]

theorem groth : T.GrothendieckMonodromyTheorem := fun _ _ _ x _ h hr r1 hc =>
  haveI := x.fd; haveI := x.max
  ⟨exists_isAttachedWeilDeligne h hr r1 hc, fun _ _ a b => iso_of_isAttachedWeilDeligne h a b⟩
end WeilDeligneTheory
end
section
open scoped NumberField Pointwise Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison
open IsNilpotent hiding pow_succ
namespace WeilDeligneTheory
variable {l : ℕ} [hl : Fact l.Prime] {k : Fld} {P : Ideal Zb} {m : ℕ} {H : Subgroup G}

section
variable {E : Type} [Field E]
abbrev JordanBlock₄ (m : ℕ) (E : Type) [Field E] : Mat m E :=
  Matrix.of fun i j : Fin m => if j.val = i.val + 1 then (1 : E) else 0
lemma jordanBlock_pow_apply (i : ℕ) (a b : Fin m) : (JordanBlock₄ m E ^ i) a b = if b.val = a.val + i then 1 else 0 := by
  induction i generalizing b with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ i ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, Matrix.of_apply]
    by_cases h : a.val + i < m
    · rw [Finset.sum_eq_single ⟨_, h⟩ (fun c _ hc => by
        rw [if_neg fun e => hc (Fin.ext e), zero_mul]) (by simp)]
      simp [add_assoc]
    · rw [Finset.sum_eq_zero fun c _ => by rw [if_neg (by omega), zero_mul], if_neg (by omega)]
lemma jordanBlock_pow_eq_zero : JordanBlock₄ m E ^ m = 0 := by ext a b; rw [jordanBlock_pow_apply, if_neg (by omega)]; rfl
lemma exp_smul_jordanBlock_apply_of_le [CharZero E] (hm : 0 < m) (c : E) {a b : Fin m} (h : b ≤ a) :
    exp (c • JordanBlock₄ m E) a b = if a = b then 1 else 0 := by
  rw [exp_eq_sum (k := m) (by rw [smul_pow, jordanBlock_pow_eq_zero, smul_zero]), Matrix.sum_apply,
    Finset.sum_eq_single 0 (fun i _ hi => by
      rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, jordanBlock_pow_apply, if_neg (by omega)]; simp)
      (by simp [hm.ne'])]
  simp [Matrix.one_apply]
lemma conj_eq {X : GL (Fin m) E} {A B : Mat m E} : X.val * A * X⁻¹.val = B ↔ X.val * A = B * X.val :=
  Units.mul_inv_eq_iff_eq_mul X
lemma isSemisimple_of_conj_eq_diagonal {X : GL (Fin m) E} {A : Mat m E} {d : Fin m → E}
    (h : X.val * A * X⁻¹.val = Matrix.diagonal d) : Module.End.IsSemisimple A.mulVecLin := by
  classical
  let φ : (Fin m → E) →ₐ[E] Module.End E (Fin m → E) := Matrix.toLinAlgEquiv'.toAlgHom.comp
    ((MulSemiringAction.toAlgHom E (Mat m E) (ConjAct.toConjAct X⁻¹)).comp (Matrix.diagonalAlgHom E))
  have e : A.mulVecLin = φ d := by
    change _ = (X⁻¹.val * Matrix.diagonal d * X⁻¹⁻¹.val).mulVecLin
    rw [← h]; simp [mul_assoc]
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ a ∈ Finset.univ.image d, (Polynomial.X - Polynomial.C a))
    (Polynomial.separable_prod_X_sub_C_iff'.2 fun _ _ _ _ e => e).squarefree ?_
  rw [e, Polynomial.aeval_algHom_apply, ← map_zero φ]
  congr 1
  funext i
  simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
end

lemma gen_hom {ρ : Rep m (Ol l)} (h : IsHom H ρ) : IsHom H fun g => (gen ρ g).val :=
  fun a ha b hb => by simp [gen, h a ha b hb]
omit hl in
lemma hom_one {M : Type} [Group M] {ρ : G → M} (h : IsHom H ρ) : ρ 1 = 1 := by
  simpa using h 1 (one_mem _) 1 (one_mem _)
lemma gen_one {ρ : Rep m (Ol l)} (h : IsHom H ρ) : (gen ρ 1).val = 1 := by simp [gen, hom_one h]

lemma inertia_unipotent_regular_of_sp (hm : 0 < m) {ρ : Rep m (Ol l)} (h : (l : Zb) ∉ P) (hs : sp l k P ρ) :
    (∀ σ ∈ LocalInertiaGroup k P, IsNilpotent ((gen ρ σ).val - 1)) ∧ ∀ k' : Fld, k ≤ k' → FiniteDimensional ℚ k' →
      ∃ σ ∈ LocalInertiaGroup k' P, ((gen ρ σ).val - 1) ^ (m - 1) ≠ 0 := by
  obtain ⟨_, _, -, V, V', ⟨F, f, -, hf, e⟩, ⟨hN, -, u, -, -, -, -, hu⟩, α, X, h1, h2⟩ := hs
  have key : ∀ σ ∈ LocalInertiaGroup k P, (gen ρ σ).val = exp (f σ • V.N) := fun σ hσ => by
    have a := h2 ⟨σ, localInertiaGroup_le_weilGroup hσ⟩
    rw [hu, conj_eq] at a
    simp only [deg_eq_zero_of_mem_localInertiaGroup hσ, zpow_zero, Units.val_one, mul_one, neg_zero, zero_mul, Matrix.diagonal_one,
      one_mul] at a
    have b := e 0 σ hσ ⟨σ, localInertiaGroup_le_weilGroup hσ⟩ (by simp)
    rwa [X.isUnit.mul_left_cancel (a.trans (mul_one _).symm), one_mul] at b
  refine ⟨fun σ hσ => key σ hσ ▸ isNilpotent_exp_sub_one (V.nil.smul _), fun k' hk _ => ?_⟩
  obtain ⟨t, ht⟩ := exists_kummer_character₃ h
  obtain ⟨c, c0, hc⟩ := ht.prop h hf
  obtain ⟨σ, hσ, h0⟩ := ht.ne k' inferInstance
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨j, hj⟩ := V.nil.smul (f σ)
  rw [key σ (inertia_le_of_le hk hσ)]
  refine TensorProductLifting.ST.exp_sub_one_pow hj fun z => ?_
  rw [smul_pow, smul_eq_zero_iff_right (pow_ne_zero _ (by
    rw [hc σ (inertia_le_of_le hk hσ)]; exact mul_ne_zero c0 (iQ_ne_zero h0))), ← hN] at z
  have := congrFun (congrFun (conj_eq.2 (SemiconjBy.pow_right (conj_eq.1 h1) (m - 1))) ⟨0, hm⟩)
    ⟨m - 1, by omega⟩
  rw [z, jordanBlock_pow_apply] at this
  simp at this

variable [FiniteDimensional ℚ k] [hP : P.IsMaximal]
lemma exists_special_isAttachedWeilDeligne (hm : 0 < m) {r : G → Mat m (Ql l)} (h : (l : Zb) ∉ P) (hr : IsHom (AutomorphyLiftingStatement.loc k P) r)
    (r1 : r 1 = 1) (hc : ContinuousOn r (AutomorphyLiftingStatement.loc k P)) (h1 : ∀ σ ∈ LocalInertiaGroup k P, IsNilpotent (r σ - 1))
    (h2 : ∃ σ ∈ LocalInertiaGroup k P, (r σ - 1) ^ (m - 1) ≠ 0) : ∃ V, IsAttachedWeilDeligne k P r V ∧ V.IsFrobeniusSemisimplification V ∧ V.IsSpecialUnramifiedTwist := by
  obtain ⟨V, hV⟩ := exists_isAttachedWeilDeligne h hr r1 hc
  refine ⟨V, hV, ?_⟩
  obtain ⟨F, f, hF, -, e⟩ := hV
  have eI := fun (σ : WW k P) hσ => e 0 σ hσ σ (by simp)
  have triv : ∀ σ : WW k P, (σ : G) ∈ LocalInertiaGroup k P → V.ρ σ = 1 := fun σ hσ => by
    obtain ⟨N, _, h3⟩ := V.smooth
    obtain ⟨a, a0, ha⟩ := exists_pow_Gal N σ
    refine unip_fin ?_ a0.ne' (by rw [← map_pow]; exact h3 _ (pow_mem hσ a) ha)
    have n := (V.nil.smul (f σ)).neg
    have c : Commute (r σ) (exp (-(f σ • V.N))) := TensorProductLifting.ST.commute_exp (Commute.neg_right (by
      rw [eI σ hσ]
      exact (Commute.smul_right (V.comm hσ) _).mul_left (TensorProductLifting.ST.commute_exp (.refl _)).symm))
    have : V.ρ σ - 1 = (r σ - 1) * exp (-(f σ • V.N)) + (exp (-(f σ • V.N)) - 1) := by
      rw [sub_mul, eI σ hσ, mul_assoc, exp_mul_exp_neg_self (V.nil.smul _)]; simp
    rw [this]
    have c' := c.sub_left (Commute.one_left _)
    exact ((c'.mul_left (.refl _)).sub_right (.one_right _)).isNilpotent_add
      (c'.isNilpotent_mul_right (h1 σ hσ)) (isNilpotent_exp_sub_one n)
  have hN : V.N ^ (m - 1) ≠ 0 := fun z => by
    obtain ⟨σ, hσ, h2⟩ := h2
    have := eI ⟨σ, localInertiaGroup_le_weilGroup hσ⟩ hσ
    rw [triv _ hσ, one_mul] at this
    exact pow_ne_of_exp (V.nil.smul (f σ)) (this ▸ h2) (by rw [smul_pow, z, smul_zero])
  have w1 : F ∈ WW k P := inv_mem_iff.1 (mem_weilGroup_of_isFrob hF)
  have d1 : deg k P F = -1 := by have := deg_inv w1; rw [deg_frob hF] at this; omega
  have q0 : (qq k P : Ql l) ≠ 0 := residueCard_cast_ne_zero₆
  obtain ⟨a, X, a0, x1, x2⟩ := regular_form hm ((Group.isUnit ⟨F, w1⟩).map V.ρ)
    (zpow_ne_zero (deg k P F) q0) (fun n hn => by
      rw [← zpow_natCast, ← zpow_mul, d1] at hn
      have := eq_zero_of_qq_zpow_eq_one hn; omega) (V.rel ⟨F, w1⟩) V.nil hN
  refine ⟨⟨rfl, ⟨F, w1⟩, 1, hF, by simp, by simp, isSemisimple_of_conj_eq_diagonal x2, by simp⟩, Units.mk0 a a0, X, x1,
    fun w => conj_eq.2 ?_⟩
  let ρ' : WW k P →* Mat m (Ql l) :=
    { toFun := fun w => Matrix.diagonal fun j : Fin m =>
        ((Units.mk0 a a0 ^ (-deg k P w) : (Ql l)ˣ) : Ql l) * (qq k P : Ql l) ^ (-(deg k P w * j.val))
      map_one' := by simp [deg_eq_zero_of_mem_localInertiaGroup (one_mem (LocalInertiaGroup k P))]
      map_mul' := fun x y => by
        rw [Matrix.diagonal_mul_diagonal, Subgroup.coe_mul, deg_mul x.2 y.2]
        simp only [neg_add, add_mul, zpow_add₀ q0, zpow_add, Units.val_mul, mul_mul_mul_comm] }
  refine semi_all (ρ' := ρ') (F := ⟨F, w1⟩) hF (conj_eq.1 (x2.trans ?_)) (fun σ hσ => ?_) w
  · simp [ρ', d1]
  · simp [ρ', deg_eq_zero_of_mem_localInertiaGroup hσ, triv σ hσ]

lemma special_of_regular_unipotent_inertia (hm : 0 < m) {ρ : Rep m (Ol l)} (h : (l : Zb) ∉ P) (hr : IsRep (AutomorphyLiftingStatement.loc k P) ρ)
    (h1 : ∀ σ ∈ LocalInertiaGroup k P, IsNilpotent ((gen ρ σ).val - 1))
    (h2 : ∃ σ ∈ LocalInertiaGroup k P, ((gen ρ σ).val - 1) ^ (m - 1) ≠ 0) : sp l k P ρ := by
  obtain ⟨V, a, b⟩ := exists_special_isAttachedWeilDeligne hm h (gen_hom hr.1) (gen_one hr.1) hr.2 h1 h2
  exact ⟨inferInstance, hP, hr, V, V, a, b⟩

omit hl in
lemma W_closure : (AutomorphyLiftingStatement.loc k P : Set G) ⊆ closure (WW k P) := fun d hd => by
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  have : (fun s => d * s) ⁻¹' U ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨E, _, e⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  obtain ⟨w, a, b⟩ := exists_mem_weilGroup_inv_mul_mem_gal E hd
  exact ⟨w, by simpa using e ((Gal E).inv_mem b), a⟩
lemma eps_cont : Continuous (eps l) :=
  continuous_iQ.comp (Units.continuous_val.comp (cyclotomicCharacter.continuous l ℚ Qb))

lemma exists_flag_unramified_of_sp (hm : 0 < m) {ρ : Rep m (Ol l)} (h : (l : Zb) ∉ P) (hs : sp l k P ρ) :
    ∃ χ, Flag (AutomorphyLiftingStatement.loc k P) ρ χ ∧ ∀ g ∈ LocalInertiaGroup k P, χ g = 1 := by
  classical
  have hr := hs.2.2.1
  obtain ⟨u1, u2⟩ := inertia_unipotent_regular_of_sp hm h hs
  obtain ⟨V, ⟨F, f, hF, -, e⟩, -, α, X, x1, x2⟩ :=
    exists_special_isAttachedWeilDeligne hm h (gen_hom hr.1) (gen_one hr.1) hr.2 u1 (u2 k le_rfl inferInstance)
  let s : G → Mat m (Ql l) := fun g => X.val * (gen ρ g).val * X⁻¹.val
  let o : Fin m := ⟨0, hm⟩
  have sc : ∀ i j, ContinuousOn (fun g => s g i j) (AutomorphyLiftingStatement.loc k P) := fun i j =>
    (continuous_apply_apply i j).comp_continuousOn
      ((continuousOn_const.mul hr.2).mul continuousOn_const)
  have key : ∀ w ∈ WW k P, ∀ i j, j ≤ i → s w i j = if i = j then
      ((α ^ (-deg k P w) : (Ql l)ˣ) : Ql l) * (qq k P : Ql l) ^ (-(deg k P w * i.val)) else 0 := by
    intro w hw i j hij
    have a := e (-deg k P w) _ (frob_dec hF hw) ⟨w, hw⟩ (by simp)
    have b := exp_semi (g := X.val) (M := f ((F⁻¹ ^ deg k P w)⁻¹ * w) • V.N)
      (M' := f ((F⁻¹ ^ deg k P w)⁻¹ * w) • JordanBlock₄ m (Ql l))
      (by rw [mul_smul_comm, conj_eq.1 x1, smul_mul_assoc]) (V.nil.smul _)
      (IsNilpotent.smul ⟨_, jordanBlock_pow_eq_zero⟩ _)
    have c : s w = _ := conj_eq.2 (by
      rw [show (gen ρ w).val = _ from a, ← mul_assoc, conj_eq.1 (x2 _), mul_assoc, b, ← mul_assoc])
    rw [c, Matrix.diagonal_mul, exp_smul_jordanBlock_apply_of_le hm _ hij]; simp
  have tri : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∀ i j, j < i → s g i j = 0 := fun g hg i j hij =>
    Set.EqOn.of_subset_closure (f := fun g => s g i j) (g := fun _ => 0) (fun w hw => by
      simp only [key w hw i j hij.le, if_neg hij.ne']) (sc i j) continuousOn_const weilGroup_le_loc W_closure hg
  have dia : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∀ i, s g i i * eps l g ^ i.val = s g o o := fun g hg i =>
    Set.EqOn.of_subset_closure (f := fun g => s g i i * eps l g ^ i.val) (g := fun g => s g o o)
      (fun w hw => by
        simp only [key w hw _ _ le_rfl, if_true, eps_W h hw, o]
        rw [mul_assoc, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ residueCard_cast_ne_zero₆]; simp)
      ((sc i i).mul (eps_cont.pow _).continuousOn) (sc o o) weilGroup_le_loc W_closure hg
  have mul : ∀ a ∈ AutomorphyLiftingStatement.loc k P, ∀ b ∈ AutomorphyLiftingStatement.loc k P, s (a * b) o o = s a o o * s b o o := fun a ha b hb => by
    have : s (a * b) = s a * s b := by simp only [s, gen_hom hr.1 a ha b hb]; simp [mul_assoc]
    rw [this, Matrix.mul_apply, Finset.sum_eq_single o (fun c _ hc => by
      rw [tri b hb c o (Fin.lt_def.2 (Nat.pos_of_ne_zero fun z => hc (Fin.ext z))), mul_zero]) (by simp)]
  have ne : ∀ g ∈ AutomorphyLiftingStatement.loc k P, s g o o ≠ 0 := fun g hg z => by
    have := mul g hg _ (inv_mem hg)
    rw [z, mul_inv_cancel] at this
    simp [s, gen_one hr.1] at this
  let χ : G → (Ql l)ˣ := fun g => if h : s g o o = 0 then 1 else Units.mk0 _ h
  have hχ : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (χ g : Ql l) = s g o o := fun g hg => by simp [χ, ne g hg]
  refine ⟨χ, ⟨fun a ha b hb => Units.ext ?_, X, fun g hg => ⟨fun i j hij => tri g hg i j hij,
    fun i => ?_⟩⟩, fun g hg => Units.ext ?_⟩
  · rw [Units.val_mul, hχ _ (mul_mem ha hb), hχ _ ha, hχ _ hb, mul a ha b hb]
  · rw [hχ g hg, ← dia g hg i, mul_inv_cancel_right₀ (pow_ne_zero _ (eps_ne g))]; rfl
  · rw [hχ g (localInertiaGroup_le_loc hg), key g (localInertiaGroup_le_weilGroup hg) o o le_rfl]; simp [deg_eq_zero_of_mem_localInertiaGroup hg]

omit [FiniteDimensional ℚ k] hP hl in
theorem spFacts (m : ℕ) (hm : 0 < m) : T.SteinbergProperties m where
  reg l _ k P ρ h hs := by
    obtain ⟨a, b⟩ := inertia_unipotent_regular_of_sp hm h hs
    obtain ⟨σ, c, d⟩ := b k le_rfl hs.1
    exact ⟨σ, c, a σ c, d⟩
  of l _ k P ρ _ _ h hr h1 h2 := special_of_regular_unipotent_inertia hm h hr h1 h2
  stable l _ k k' P ρ ρ' h hk _ := fun ⟨X, hX⟩ hs => by
    obtain ⟨a, b⟩ := inertia_unipotent_regular_of_sp hm h hs
    obtain ⟨_, _, hr, -⟩ := hs
    have e : ∀ g ∈ AutomorphyLiftingStatement.loc k' P, X.val * ((gen ρ g).val - 1) = ((gen ρ' g).val - 1) * X.val :=
      fun g hg => by rw [hX g hg]; simp [mul_sub, sub_mul]
    refine special_of_regular_unipotent_inertia hm h ⟨fun x hx y hy => ?_, ?_⟩ (fun σ hσ => ?_) ?_
    · have : gen ρ' (x * y) = gen ρ' x * gen ρ' y := by
        rw [hX _ hx, hX _ hy, hX _ (mul_mem hx hy), gen, hr.1 _ (loc_mono hk hx) _ (loc_mono hk hy)]
        simp [gen, mul_assoc]
      refine Units.ext (Matrix.ext fun i j => Subtype.ext ?_)
      have := congrArg (fun A : GL (Fin m) (Ql l) => A.val i j) this
      simp only [gen, ← map_mul] at this
      exact this
    · exact ((continuousOn_const.mul (hr.2.mono (loc_mono hk))).mul continuousOn_const).congr
        fun g hg => congrArg Units.val (hX g hg)
    · obtain ⟨j, hj⟩ := a σ (inertia_le_of_le hk hσ)
      exact ⟨j, by rw [← conj_eq.2 (SemiconjBy.pow_right (e σ (localInertiaGroup_le_loc hσ)) j), hj]; simp⟩
    · obtain ⟨σ, c, d⟩ := b k' hk inferInstance
      refine ⟨σ, c, fun z => d ?_⟩
      have := (SemiconjBy.pow_right (e σ (localInertiaGroup_le_loc c)) (m - 1)).eq
      rwa [z, zero_mul, Units.mul_right_eq_zero] at this
  l71 l _ k P ρ h hs := haveI := hs.1; haveI := hs.2.1; exists_flag_unramified_of_sp hm h hs
end WeilDeligneTheory
end
section
open scoped NumberField Pointwise Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison IntermediateField NumberField IsDedekindDomain
namespace WeilDeligneTheory
variable {l : ℕ} [hl : Fact l.Prime] {k : Fld} {P : Ideal Zb} {m : ℕ} {H : Subgroup G}

omit hl in
lemma cont_of_lc {X : Type} [TopologicalSpace X] {f : G → X} (N : Fld) [FiniteDimensional ℚ N]
    (h : ∀ g ∈ H, ∀ s ∈ H, g⁻¹ * s ∈ Gal N → f s = f g) : ContinuousOn f H := fun g hg => by
  have ho : IsOpen ((fun s => g⁻¹ * s) ⁻¹' (Gal N : Set G)) :=
    (isOpen_Gal _).preimage (continuous_const.mul continuous_id)
  refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => f g) ?_ rfl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (by simp))] with s a b
  exact h g hg s a b
lemma root_unit {x : Ql l} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) : ∃ u : (Ol l)ˣ, ((u : Ol l) : Ql l) = x := by
  have h1 : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).1 (by rw [← norm_pow, h, norm_one])
  exact ⟨Units.ofPowEqOne ⟨x, mem_padicClosureIntegers_iff_norm_le_one₂.2 h1.le⟩ n (Subtype.ext h) hn, rfl⟩
omit hl in
lemma ord_bot [hP : P.IsMaximal] {q : ℕ} (hq : q.Prime) (hqP : (q : Zb) ∈ P) [NumberField (⊥ : Fld)]
    (u : (⊥ : Fld)ˣ) (hu : (u : (⊥ : Fld)) = q) : ord (placeUnderMaximalIdeal₃ ⊥ P) u = 1 := by
  let e : 𝓞 (⊥ : Fld) ≃+* ℤ :=
    (RingOfIntegers.mapRingEquiv (botEquiv ℚ Qb).toRingEquiv).trans Rat.ringOfIntegersEquiv
  have hp : Prime (q : 𝓞 (⊥ : Fld)) := by
    rw [← MulEquiv.prime_iff e.toMulEquiv]
    change Prime (e q)
    rw [map_natCast]; exact Nat.prime_iff_prime_int.1 hq
  have h2 : (placeUnderMaximalIdeal₃ ⊥ P).asIdeal = Ideal.span {(q : 𝓞 (⊥ : Fld))} :=
    (((Ideal.span_singleton_prime hp.ne_zero).2 hp).isMaximal (by simpa using hp.ne_zero)).eq_of_le
      (placeUnderMaximalIdeal₃ ⊥ P).isPrime.ne_top (by
        rw [Ideal.span_singleton_le_iff_mem]; exact (nat_mem_under ⊥ P q).2 hqP) |>.symm
  have h3 : (placeUnderMaximalIdeal₃ ⊥ P).valuation (⊥ : Fld) (u : (⊥ : Fld)) = WithZero.exp (-1 : ℤ) := by
    rw [← HeightOneSpectrum.intValuation_singleton _ hp.ne_zero h2,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := (⊥ : Fld)), hu]
    rfl
  rw [ord, h3, WithZero.log_exp, neg_neg]

lemma gen_diagonal_eq (θ : G → (Ol l)ˣ) (g : G) :
    (gen (TensorProductLifting.dg (n := m) fun _ => θ) g).val = Matrix.diagonal fun _ => ((θ g : Ol l) : Ql l) := by
  ext i j
  by_cases h : i = j <;> simp [gen, TensorProductLifting.dg, Matrix.diagonal, h]

omit hl in
theorem tame' (m : ℕ) : T.Tame' m := by
  intro l _ s P hs hsl hP hsP hD
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) hs.pos
  have hq0 : (p : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hα0 : α ≠ 0 := by rintro rfl; exact hq0 (by rw [← hα, zero_pow hs.ne_zero])
  have hr : ∀ g : G, (g α / α) ^ s = 1 := fun g => by
    rw [div_pow, ← map_pow, hα, map_natCast, div_self hq0]
  let φ : Qb →+* Ql l := (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql l).toRingHom
  choose ψ hψ using fun g : G => root_unit (x := φ (g α / α)) hs.ne_zero (by rw [← map_pow, hr, map_one])
  have := fd_adjoin α
  refine ⟨ψ, ⟨fun a ha b _ => ?_, cont_of_lc ℚ⟮α⟯ fun a _ b _ e => ?_⟩, ?_⟩
  · have : ψ (a * b) = ψ a * ψ b := Units.ext (Subtype.ext (by
      change _ = ((ψ a : Ol l) : Ql l) * ((ψ b : Ol l) : Ql l)
      rw [hψ, hψ, hψ, ← map_mul, ← mem_Gal_cyc.1 (hD ha) _ (hr b), map_div₀ a, AlgEquiv.mul_apply]
      have : a α ≠ 0 := by simpa using hα0
      congr 1; field_simp))
    exact Units.ext (by simp [TensorProductLifting.dg, this, Matrix.diagonal_mul_diagonal])
  · have : b α = a α := by
      have := congrArg a (mem_Gal_adjoin.1 e)
      rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
    simp only [gen_diagonal_eq, hψ, this]
  · by_contra! h
    have := nf ⊥
    let u : (⊥ : Fld)ˣ := Units.mk0 p (by exact_mod_cast hp.ne_zero)
    have h1 := dvd_ord_root hsP u (α := α) (by simpa [u] using hα) fun g hg => by
      by_contra hne
      have h2 : (ψ g : Ol l) ≠ 1 := fun c => hne ((div_eq_one_iff_eq hα0).1 (φ.injective (by
        rw [← hψ, c, map_one]; rfl)))
      have h3 : (ψ g : Ol l) ^ s = 1 := Subtype.ext (by
        change ((ψ g : Ol l) : Ql l) ^ s = 1
        rw [hψ, ← map_pow, hr, map_one])
      have h4 := geom_sum_mul (ψ g : Ol l) s
      rw [h3, sub_self, mul_eq_zero, sub_eq_zero, or_iff_left h2] at h4
      have h5 := congrArg (IsLocalRing.residue (Ol l)) h4
      simp only [map_sum, map_pow, h g hg.1, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, map_zero] at h5
      exact hsl ((Nat.prime_dvd_prime_iff_eq Fact.out hs).1
        ((CharP.cast_eq_zero_iff (kl l) l s).1 h5)).symm
    rw [ord_bot hp hpP u rfl] at h1
    exact hs.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)

omit hl in
theorem chrFin {m : ℕ} (hm : 0 < m) : T.ChrFin m := by
  intro l _ k θ _ hr
  obtain ⟨N, hN, hk, hn, hs⟩ := exists_normal_field_matrixNorm_sub_one_lt (gen_one hr.1) hr.2 (norm_l_pos (l := l)) k
  refine ⟨N, hN, fun P hP h g hg => ?_⟩
  obtain ⟨t, ht⟩ := exists_kummer_character₃ h
  obtain ⟨j, hj⟩ := ht.unip h hk hn (fun a ha b hb => gen_hom hr.1 a (loc_le ha) b (loc_le hb))
    (gen_one hr.1) (hr.2.mono loc_le) (fun g a => hs g (loc_le a)) hg
  rw [gen_diagonal_eq, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_pow] at hj
  have := congrFun (congrFun hj ⟨0, hm⟩) ⟨0, hm⟩
  simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply] at this
  exact Units.ext (Subtype.ext (sub_eq_zero.1 (IsNilpotent.eq_zero ⟨j, this⟩)))
end WeilDeligneTheory
end
