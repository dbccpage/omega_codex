import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
section
open scoped Matrix Classical
noncomputable section
namespace WeilDeligneTheory
variable {E H : Type} [Field E] [Group H] {n n' a b : ℕ}

def Coef (A : Subalgebra E (H → E)) (ρ : H →* Mat n E) : Prop := ∀ i j, (fun g => ρ g i j) ∈ A
def IsCharacterWithCoeffsIn (A : Subalgebra E (H → E)) (n : ℕ) (θ : H → E) : Prop :=
  ∃ ρ : H →* Mat n E, Coef A ρ ∧ θ = trc ρ
def IsIrreducibleCharacterWithCoeffsIn (A : Subalgebra E (H → E)) (θ : H → E) : Prop :=
  ∃ (n : ℕ) (ρ : H →* Mat n E), Coef A ρ ∧ Irred ρ ∧ θ = trc ρ
def Stab (X : Mat n E) (U : Submodule E (Fin n → E)) : Prop := ∀ v ∈ U, X *ᵥ v ∈ U

lemma ext_mv {X Y : Matrix (Fin a) (Fin b) E} (h : ∀ v, X *ᵥ v = Y *ᵥ v) : X = Y :=
  Matrix.toLin'.injective (LinearMap.ext h)

def cmp (ρ : H →* Mat n E) (R : Matrix (Fin a) (Fin n) E) (I : Matrix (Fin n) (Fin a) E)
    (h1 : R * I = 1) (h : ∀ g g', R * ρ g * (I * R) * ρ g' * I = R * ρ g * ρ g' * I) : H →* Mat a E where
  toFun g := R * ρ g * I
  map_one' := by simp [h1]
  map_mul' g g' := by
    have := h g g'
    simp only [Matrix.mul_assoc, map_mul] at this ⊢
    exact this.symm

lemma Coef.mul_mul_apply_mem_of_coef {A : Subalgebra E (H → E)} {ρ : H →* Mat n E} (hA : Coef A ρ)
    (R : Matrix (Fin a) (Fin n) E) (I : Matrix (Fin n) (Fin b) E) (i j) :
    (fun g => (R * ρ g * I) i j) ∈ A := by
  have : (fun g => (R * ρ g * I) i j) = ∑ k, ∑ l, (R i l * I k j) • fun g => ρ g l k := by
    funext g
    simp only [Matrix.mul_apply, Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  exact A.sum_mem fun _ _ => A.sum_mem fun _ _ => A.smul_mem (hA _ _) _

lemma exists_split (U : Submodule E (Fin n → E)) : ∃ (a b : ℕ) (R₁ : Matrix (Fin a) (Fin n) E)
    (I₁ : Matrix (Fin n) (Fin a) E) (R₂ : Matrix (Fin b) (Fin n) E) (I₂ : Matrix (Fin n) (Fin b) E),
    a = Module.finrank E U ∧ a + b = n ∧ R₁ * I₁ = 1 ∧ R₂ * I₂ = 1 ∧ I₁ * R₁ + I₂ * R₂ = 1 ∧
      LinearMap.range I₁.mulVecLin = U ∧ ∀ v ∈ U, R₂ *ᵥ v = 0 := by
  obtain ⟨W, hW⟩ := U.exists_isCompl
  let e := (Module.finBasis E U).equivFun
  let f := (Module.finBasis E W).equivFun
  refine ⟨_, _, LinearMap.toMatrix' (e.toLinearMap ∘ₗ U.projectionOnto W hW),
    LinearMap.toMatrix' (U.subtype ∘ₗ e.symm.toLinearMap),
    LinearMap.toMatrix' (f.toLinearMap ∘ₗ W.projectionOnto U hW.symm),
    LinearMap.toMatrix' (W.subtype ∘ₗ f.symm.toLinearMap), rfl, ?_, ext_mv fun v => ?_, ext_mv fun v => ?_,
    ext_mv fun v => ?_, ?_, fun v hv => ?_⟩
  · simpa using Submodule.finrank_add_eq_of_isCompl hW
  · simp [← Matrix.mulVec_mulVec]
  · simp [← Matrix.mulVec_mulVec]
  · simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
    simpa using Submodule.projection_add_projection_eq_self hW v
  · rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', LinearMap.range_comp]; simp
  · rw [LinearMap.toMatrix'_mulVec]
    simp [Submodule.projectionOnto_apply_of_mem_right hW.symm hv]

lemma Stab.mul_eq {X : Mat n E} {R : Matrix (Fin a) (Fin n) E} {I : Matrix (Fin n) (Fin a) E}
    (h1 : R * I = 1) (h : Stab X (LinearMap.range I.mulVecLin)) : I * R * X * I = X * I :=
  ext_mv fun v => by
    obtain ⟨w, hw⟩ := h (I *ᵥ v) ⟨v, rfl⟩
    simp only [Matrix.mulVecLin_apply] at hw
    simp only [← Matrix.mulVec_mulVec, ← hw]
    rw [Matrix.mulVec_mulVec w, h1, Matrix.one_mulVec]

lemma trOn_eq {X : Mat n E} {R : Matrix (Fin a) (Fin n) E} {I : Matrix (Fin n) (Fin a) E}
    (h1 : R * I = 1) (h : Stab X (LinearMap.range I.mulVecLin)) :
    trOn X (LinearMap.range I.mulVecLin) = (R * X * I).trace := by
  have hi : Function.Injective I.mulVecLin := fun v w e => by
    have := congrArg (R *ᵥ ·) e
    simpa [h1] using this
  rw [trOn, dif_pos (show ∀ v ∈ _, X.mulVecLin v ∈ _ from h), ← LinearMap.trace_conj' _ (LinearEquiv.ofInjective _ hi).symm,
    ← Matrix.trace_toLin'_eq]
  congr 1
  refine LinearMap.ext fun v => hi ?_
  rw [LinearEquiv.conj_apply_apply]
  have := congrArg Subtype.val ((LinearEquiv.ofInjective _ hi).apply_symm_apply
    (X.mulVecLin.restrict h ((LinearEquiv.ofInjective _ hi) v)))
  refine Eq.trans this ?_
  show X *ᵥ (I *ᵥ v) = I *ᵥ ((R * X * I) *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← h.mul_eq h1]; simp only [Matrix.mul_assoc]

lemma split (ρ : H →* Mat n E) (U : Submodule E (Fin n → E)) (hU : ∀ g, Stab (ρ g) U) :
    ∃ (a b : ℕ) (ρ₁ : H →* Mat a E) (ρ₂ : H →* Mat b E) (R : Matrix (Fin a) (Fin n) E)
      (I : Matrix (Fin n) (Fin a) E), a = Module.finrank E U ∧ a + b = n ∧ R * I = 1 ∧
      LinearMap.range I.mulVecLin = U ∧ (∀ g, ρ₁ g = R * ρ g * I) ∧ trc ρ = trc ρ₁ + trc ρ₂ ∧
      ∀ A, Coef A ρ → Coef A ρ₁ ∧ Coef A ρ₂ := by
  obtain ⟨a, b, R₁, I₁, R₂, I₂, ha, hab, h1, h2, h3, h4, h5⟩ := exists_split U
  have h6 : ∀ g, R₂ * ρ g * I₁ = 0 := fun g => ext_mv fun v => by
    simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact h5 _ (hU g _ (h4 ▸ ⟨v, rfl⟩))
  refine ⟨a, b, cmp ρ R₁ I₁ h1 fun g g' => ?_, cmp ρ R₂ I₂ h2 fun g g' => ?_, R₁, I₁, ha, hab, h1, h4,
    fun _ => rfl, funext fun g => ?_, fun A hA => ⟨hA.mul_mul_apply_mem_of_coef _ _, hA.mul_mul_apply_mem_of_coef _ _⟩⟩
  · have := Stab.mul_eq h1 (h4 ▸ hU g')
    simp only [Matrix.mul_assoc] at this ⊢
    rw [this]
  · rw [eq_sub_of_add_eq' h3, Matrix.mul_sub, ← Matrix.mul_assoc _ I₁, h6]; simp
  · show (ρ g).trace = (R₁ * ρ g * I₁).trace + (R₂ * ρ g * I₂).trace
    rw [Matrix.trace_mul_cycle R₁, Matrix.trace_mul_cycle R₂, ← Matrix.trace_add, ← add_mul, h3, one_mul]

lemma exists_chA_subquotient {A : Subalgebra E (H → E)} {ρ : H →* Mat n E} (hA : Coef A ρ)
    {U U' : Submodule E (Fin n → E)} (hU : ∀ g, Stab (ρ g) U) (hU' : ∀ g, Stab (ρ g) U') (hle : U ≤ U') :
    ∃ m, IsCharacterWithCoeffsIn A m fun g => trOn (ρ g) U' - trOn (ρ g) U := by
  obtain ⟨a, b, ρ₁, ρ₂, R, I, -, -, h1, rfl, h3, -, h5⟩ := split ρ U' hU'
  have hs : ∀ g, I * ρ₁ g = ρ g * I := fun g => by
    rw [h3, ← (hU' g).mul_eq h1]; simp only [Matrix.mul_assoc]
  obtain ⟨a', b', σ₁, σ₂, R', I', -, -, k1, k2, k3, k4, k5⟩ := split ρ₁ (U.comap I.mulVecLin)
    fun g v hv => by
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, hs, ← Matrix.mulVec_mulVec]; exact hU g _ hv
  have hr : LinearMap.range (I * I').mulVecLin = U := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, k2, Submodule.map_comap_eq, inf_eq_right.2 hle]
  refine ⟨b', σ₂, (k5 A (h5 A hA).1).2, funext fun g => ?_⟩
  have e := congrFun k4 g
  have h11 : R' * R * (I * I') = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h1]; simp [k1]
  rw [trOn_eq h1 (hU' g), ← hr, trOn_eq h11 (hr ▸ hU g), ← h3]
  simp only [trc, Pi.add_apply, k3, h3, Matrix.mul_assoc] at e ⊢
  rw [e]; ring

theorem IsCharacterWithCoeffsIn.dec {A : Subalgebra E (H → E)} : ∀ (n : ℕ) (θ : H → E), IsCharacterWithCoeffsIn A n θ →
    ∃ M : Multiset (H → E), (∀ a ∈ M, IsIrreducibleCharacterWithCoeffsIn A a) ∧ M.sum = θ ∧ (0 < n → M ≠ 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro _ ⟨ρ, hA, rfl⟩
  by_cases hn : n = 0
  · subst hn
    exact ⟨0, by simp, funext fun g => by simp [trc, Matrix.trace], by simp⟩
  by_cases hi : Irred ρ
  · exact ⟨{trc ρ}, fun a ha => ⟨n, ρ, hA, hi, Multiset.mem_singleton.1 ha⟩, by simp, by simp⟩
  simp only [Irred, not_and, not_forall, not_or] at hi
  obtain ⟨U, hU, h0, h1⟩ := hi (Nat.pos_of_ne_zero hn)
  obtain ⟨a, b, ρ₁, ρ₂, R, I, ha, hab, -, -, -, h4, h5⟩ := split ρ U hU
  have ha0 : 0 < a := ha ▸ Nat.pos_of_ne_zero fun e => h0 (Submodule.finrank_eq_zero.1 e)
  have ha1 : a < n := by simpa [ha] using Submodule.finrank_lt h1
  obtain ⟨M, m1, m2, m3⟩ := ih a ha1 _ ⟨ρ₁, (h5 A hA).1, rfl⟩
  obtain ⟨M', m1', m2', -⟩ := ih b (by omega) _ ⟨ρ₂, (h5 A hA).2, rfl⟩
  refine ⟨M + M', fun x hx => (Multiset.mem_add.1 hx).elim (m1 x) (m1' x), by simp [m2, m2', h4], fun _ e => ?_⟩
  exact m3 ha0 (add_eq_zero.1 e).1

lemma IsIrreducibleCharacterWithCoeffsIn.mem_irreducibleCharacters {A : Subalgebra E (H → E)} {θ} (h : IsIrreducibleCharacterWithCoeffsIn A θ) : θ ∈ IrreducibleCharacters E H :=
  let ⟨n, ρ, _, h1, h2⟩ := h; ⟨n, ρ, h1, h2⟩

lemma multiset_eq_of_sum_irreducible_eq [CharZero E] {M M' : Multiset (H → E)} (h : ∀ a ∈ M, a ∈ IrreducibleCharacters E H)
    (h' : ∀ a ∈ M', a ∈ IrreducibleCharacters E H) (e : M.sum = M'.sum) : M = M' := by
  have := multiset_map_sum_injective (linearIndependent_irreducibleCharacters (E := E) (H := H)) (a₁ := M.pmap Subtype.mk h) (a₂ := M'.pmap Subtype.mk h')
    (by simpa [Multiset.map_pmap, Multiset.pmap_eq_map] using e)
  simpa [Multiset.map_pmap, Multiset.pmap_eq_map] using congrArg (Multiset.map Subtype.val) this

lemma irred_of_trace_mem_irreducibleCharacters [CharZero E] {ρ : H →* Mat n E} (h : trc ρ ∈ IrreducibleCharacters E H) : Irred ρ := by
  have hn : 0 < n := by
    obtain ⟨m, σ, h1, h2⟩ := h
    have := congrFun h2 1
    simp only [trc, map_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_inj] at this
    exact this ▸ h1.1
  refine ⟨hn, fun U hU => by_contra fun hc => ?_⟩
  obtain ⟨h0, h1⟩ := not_or.1 hc
  obtain ⟨a, b, ρ₁, ρ₂, R, I, ha, hab, -, -, -, h4, -⟩ := split ρ U hU
  have ha0 : 0 < a := ha ▸ Nat.pos_of_ne_zero fun e => h0 (Submodule.finrank_eq_zero.1 e)
  have ha1 : a < n := by simpa [ha] using Submodule.finrank_lt h1
  obtain ⟨M, m1, m2, m3⟩ := IsCharacterWithCoeffsIn.dec (A := ⊤) a _ ⟨ρ₁, fun _ _ => trivial, rfl⟩
  obtain ⟨M', m1', m2', m3'⟩ := IsCharacterWithCoeffsIn.dec (A := ⊤) b _ ⟨ρ₂, fun _ _ => trivial, rfl⟩
  have := multiset_eq_of_sum_irreducible_eq (M := M + M') (M' := {trc ρ})
    (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => (m1 x h).mem_irreducibleCharacters) fun h => (m1' x h).mem_irreducibleCharacters)
    (by simpa using h) (by simp [m2, m2', h4])
  have := congrArg Multiset.card this
  have := Multiset.card_pos.2 (m3 ha0)
  have := Multiset.card_pos.2 (m3' (by omega))
  simp only [Multiset.card_add, Multiset.card_singleton] at *
  omega
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Kronecker
open CharactersWithLocalConditions
noncomputable section
namespace WeilDeligneTheory
section
variable {E H : Type} [Field E] [Group H] {n n' : ℕ}

lemma exists_fin {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι E) {m : ℕ}
    (hm : Fintype.card ι = m) : ∃ (ρ' : H →* Mat m E) (e : Fin m → ι),
    (∀ g i j, ρ' g i j = ρ g (e i) (e j)) ∧ (∀ g, ρ g = 1 → ρ' g = 1) ∧ ∀ g, (ρ' g).trace = (ρ g).trace := by
  let e := Fintype.equivFinOfCardEq hm
  refine ⟨(Matrix.reindexAlgEquiv E E e).toMonoidHom.comp ρ, e.symm, fun _ _ _ => rfl,
    fun g hg => by simp [hg], fun g => ?_⟩
  simp only [Matrix.trace]
  exact Equiv.sum_comp e.symm fun i => ρ g i i

def directSum₃ (ρ : H →* Mat n E) (ρ' : H →* Mat n' E) : H →* Matrix (Fin n ⊕ Fin n') (Fin n ⊕ Fin n') E where
  toFun g := Matrix.fromBlocks (ρ g) 0 0 (ρ' g)
  map_one' := by simp
  map_mul' g h := by simp [Matrix.fromBlocks_multiply]
def kron (ρ : H →* Mat n E) (ρ' : H →* Mat n' E) : H →* Matrix (Fin n × Fin n') (Fin n × Fin n') E where
  toFun g := ρ g ⊗ₖ ρ' g
  map_one' := by simp
  map_mul' g h := by simp [Matrix.mul_kronecker_mul]
def dualMatrixRep₅ (ρ : H →* Mat n E) : H →* Mat n E where
  toFun g := (ρ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by simp
def twR (χ : H →* E) (ρ : H →* Mat n E) : H →* Mat n E where
  toFun g := χ g • ρ g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]
lemma twistRep_apply₅ (χ : H →* E) (ρ : H →* Mat n E) (g : H) : twR χ ρ g = χ g • ρ g := rfl

lemma Irred.tw {ρ : H →* Mat n E} (h : Irred ρ) (χ : H →* E) : Irred (twR χ ρ) :=
  ⟨h.1, fun V hV => h.2 V fun g v hv => by
    have := V.smul_mem (χ g⁻¹) (hV g v hv)
    rwa [twistRep_apply₅, Matrix.smul_mulVec, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at this⟩
lemma Irred.comp {H' : Type} [Group H'] {ρ : H →* Mat n E} (h : Irred ρ) (φ : H' →* H)
    (hφ : Function.Surjective φ) : Irred (ρ.comp φ) :=
  ⟨h.1, fun V hV => h.2 V fun g v hv => by obtain ⟨g, rfl⟩ := hφ g; exact hV g v hv⟩
lemma irred_one (ρ : H →* Mat 1 E) : Irred ρ :=
  ⟨one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩

lemma Irred.dual [CharZero E] {ρ : H →* Mat n E} (h : Irred ρ) : Irred (dualMatrixRep₅ ρ) := by
  refine ⟨h.1, fun U hU => by_contra fun hc => ?_⟩
  obtain ⟨h0, h1⟩ := not_or.1 hc
  obtain ⟨a, b, ρ₁, ρ₂, R, I, ha, hab, -, -, -, h4, -⟩ := split _ U hU
  have ha0 : 0 < a := ha ▸ Nat.pos_of_ne_zero fun e => h0 (Submodule.finrank_eq_zero.1 e)
  have ha1 : a < n := by simpa [ha] using Submodule.finrank_lt h1
  obtain ⟨M, m1, m2, m3⟩ := IsCharacterWithCoeffsIn.dec (A := ⊤) a _ ⟨dualMatrixRep₅ ρ₁, fun _ _ => trivial, rfl⟩
  obtain ⟨M', m1', m2', m3'⟩ := IsCharacterWithCoeffsIn.dec (A := ⊤) b _ ⟨dualMatrixRep₅ ρ₂, fun _ _ => trivial, rfl⟩
  have := multiset_eq_of_sum_irreducible_eq (M := M + M') (M' := {trc ρ})
    (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => (m1 x h).mem_irreducibleCharacters) fun h => (m1' x h).mem_irreducibleCharacters)
    (by simpa using ⟨n, ρ, h, rfl⟩) (by
      funext g
      have := congrFun h4 g⁻¹
      simpa [m2, m2', trc, dualMatrixRep₅] using this.symm)
  have := congrArg Multiset.card this
  have := Multiset.card_pos.2 (m3 ha0)
  have := Multiset.card_pos.2 (m3' (by omega))
  simp only [Multiset.card_add, Multiset.card_singleton] at *
  omega

lemma Irred.eq_one [IsAlgClosed E] {ρ : H →* Mat n E} (h : Irred ρ)
    (hc : ∀ g g', ρ g * ρ g' = ρ g' * ρ g) : n = 1 := by
  have hv : (Pi.single ⟨0, h.1⟩ 1 : Fin n → E) ≠ 0 := by simp
  rcases h.2 (E ∙ Pi.single ⟨0, h.1⟩ 1) (fun g v hv => by
    obtain ⟨c, hc⟩ := h.scalar (ρ g) fun g' => hc g' g
    rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]; exact Submodule.smul_mem _ _ hv) with e | e
  · exact absurd (Submodule.span_singleton_eq_bot.1 e) hv
  · have := finrank_span_singleton (K := E) hv
    rw [e] at this; simpa using this
end

structure Reps {Γ T : Type} [Group Γ] (S U : Subgroup Γ) (r : T → Γ) : Prop where
  mem : ∀ t, r t ∈ S
  ex : ∀ s ∈ S, ∃ t, (r t)⁻¹ * s ∈ U
  inj : ∀ t t', (r t)⁻¹ * r t' ∈ U → t = t'
section
variable {Γ T T' : Type} [Group Γ] {S U : Subgroup Γ} {r : T → Γ} {r' : T' → Γ}
lemma Reps.equiv (h : Reps S U r) (h' : Reps S U r') : ∃ e : T ≃ T', ∀ t, (r' (e t))⁻¹ * r t ∈ U := by
  choose e he using fun t => h'.ex _ (h.mem t)
  refine ⟨Equiv.ofBijective e ⟨fun a b hab => h.inj _ _ ?_, fun t' => ?_⟩, he⟩
  · have := U.mul_mem (U.inv_mem (he a)) (hab ▸ he b)
    simpa [mul_assoc] using this
  · obtain ⟨t, ht⟩ := h.ex _ (h'.mem t')
    exact ⟨t, h'.inj _ _ (by simpa [mul_assoc] using U.mul_mem (he t) ht)⟩
lemma Reps.sum_eq [Fintype T] [Fintype T'] (h : Reps S U r) (h' : Reps S U r') {M : Type} [AddCommMonoid M]
    (F : Γ → M) (hF : ∀ s ∈ S, ∀ u ∈ S, u ∈ U → F (s * u) = F s) : ∑ t, F (r t) = ∑ t, F (r' t) := by
  obtain ⟨e, he⟩ := h.equiv h'
  refine Fintype.sum_equiv e _ _ fun t => ?_
  rw [← hF _ (h'.mem _) _ (S.mul_mem (S.inv_mem (h'.mem _)) (h.mem t)) (he t)]; simp
lemma reps_out (S U : Subgroup Γ) : Reps S U fun x : S ⧸ U.subgroupOf S => (x.out : Γ) where
  mem x := x.out.2
  ex s hs := ⟨((⟨s, hs⟩ : S) : S ⧸ _), Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (Quotient.out_eq _))⟩
  inj x y h := by
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 h)
lemma Reps.card [Fintype T] (h : Reps S U r) : Fintype.card T = U.relIndex S := by
  obtain ⟨e, -⟩ := h.equiv (reps_out S U)
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]; rfl
lemma exists_reps (S U : Subgroup Γ) (h : (U.subgroupOf S).FiniteIndex) :
    ∃ (T : Type) (_ : Fintype T) (r : T → Γ), Reps S U r :=
  ⟨_, Fintype.ofFinite _, _, reps_out S U⟩
lemma Reps.mul_left (h : Reps S U r) {s : Γ} (hs : s ∈ S) : Reps S U fun t => s * r t where
  mem t := S.mul_mem hs (h.mem t)
  ex x hx := by simpa [mul_assoc] using h.ex _ (S.mul_mem (S.inv_mem hs) hx)
  inj t t' e := h.inj t t' (by simpa [mul_assoc] using e)
lemma Reps.inv (h : Reps S U r) [hU : U.Normal] : Reps S U fun t => (r t)⁻¹ where
  mem t := S.inv_mem (h.mem t)
  ex x hx := by
    obtain ⟨t, ht⟩ := h.ex _ (S.inv_mem hx)
    exact ⟨t, by simpa using hU.mem_comm (show x * r t ∈ U by simpa using U.inv_mem ht)⟩
  inj t t' e := (h.inj t' t (by simpa using hU.mem_comm e)).symm
lemma Reps.conj (h : Reps S U r) [hU : U.Normal] {s : Γ} (hs : ∀ x, s⁻¹ * x * s ∈ S ↔ x ∈ S) :
    Reps S U fun t => s⁻¹ * r t * s where
  mem t := (hs _).2 (h.mem t)
  ex x hx := by
    obtain ⟨t, ht⟩ := h.ex (s * x * s⁻¹) ((hs _).1 (by simpa [mul_assoc] using hx))
    exact ⟨t, by simpa [mul_assoc] using hU.conj_mem _ ht s⁻¹⟩
  inj t t' e := h.inj t t' (by simpa [mul_assoc] using hU.conj_mem _ e s)
lemma Reps.sum_sub [Fintype T] [Fintype T'] {S' : Subgroup Γ} (h : Reps S U r) (h' : Reps S' U r')
    (hle : S' ≤ S) (hU : ∀ u ∈ S, u ∈ U → u ∈ S') {M : Type} [AddCommMonoid M]
    (F : Γ → M) (hF : ∀ s ∈ S, ∀ u ∈ S, u ∈ U → F (s * u) = F s) (h0 : ∀ s ∉ S', F s = 0) :
    ∑ t, F (r t) = ∑ t, F (r' t) := by
  have h2 : Reps S' U fun t : {t // r t ∈ S'} => r t :=
    ⟨fun t => t.2, fun s hs => by
      obtain ⟨t, ht⟩ := h.ex s (hle hs)
      have := hU _ (S.mul_mem (S.inv_mem (h.mem t)) (hle hs)) ht
      exact ⟨⟨t, by simpa using S'.mul_mem hs (S'.inv_mem this)⟩, ht⟩,
      fun t t' e => Subtype.ext (h.inj _ _ e)⟩
  rw [← h2.sum_eq h' F fun s hs u hu => hF s (hle hs) u (hle hu),
    ← Finset.sum_subtype (Finset.univ.filter fun t => r t ∈ S') (by simp) fun t => F (r t),
    Finset.sum_filter_of_ne fun t _ e => by_contra fun hc => e (h0 _ hc)]
end

section
variable {A : Type} [Zero A] {H : Subgroup G}
lemma subgroupExtendByZero_of_mem₂ (f : H → A) {g : G} (h : g ∈ H) : subgroupExtendByZero₃ f g = f ⟨g, h⟩ := dif_pos h
@[simp] lemma subgroupExtendByZero_coe (f : H → A) (g : H) : subgroupExtendByZero₃ f (g : G) = f g := dif_pos g.2
lemma subgroupExtendByZero_of_not_mem (f : H → A) {g : G} (h : g ∉ H) : subgroupExtendByZero₃ f g = 0 := dif_neg h
end
variable {E T : Type} [Field E] {n : ℕ} {S U : Subgroup G} {r : T → G}
lemma subgroupExtendByZero_coe_mul (ρ : U →* Mat n E) (u : U) (g : G) : subgroupExtendByZero₃ ρ (u * g) = ρ u * subgroupExtendByZero₃ ρ g := by
  by_cases h : g ∈ U
  · rw [subgroupExtendByZero_of_mem₂ _ h, subgroupExtendByZero_of_mem₂ _ (U.mul_mem u.2 h), ← map_mul]; rfl
  · rw [subgroupExtendByZero_of_not_mem _ h, subgroupExtendByZero_of_not_mem _ fun e => h ((U.mul_mem_cancel_left u.2).1 e), mul_zero]
lemma character_eq_trace_extendByZero₂ (ρ : U →* Mat n E) (g : G) : ch ρ g = (subgroupExtendByZero₃ ρ g).trace := by
  by_cases h : g ∈ U
  · rw [ch, subgroupExtendByZero_of_mem₂ _ h, subgroupExtendByZero_of_mem₂ _ h]
  · rw [ch, subgroupExtendByZero_of_not_mem _ h, subgroupExtendByZero_of_not_mem _ h, Matrix.trace_zero]
lemma character_conj₃ (ρ : U →* Mat n E) {u : G} (hu : u ∈ U) (g : G) : ch ρ (u⁻¹ * g * u) = ch ρ g := by
  by_cases h : g ∈ U
  · have : u⁻¹ * g * u = ((⟨u, hu⟩⁻¹ * ⟨g, h⟩ * ⟨u, hu⟩ : U) : G) := rfl
    rw [this, ch, subgroupExtendByZero_coe, subgroupExtendByZero_of_mem₂ _ h, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul]; simp
  · rw [ch, subgroupExtendByZero_of_not_mem _ h, subgroupExtendByZero_of_not_mem _ fun e => h ?_]
    simpa [mul_assoc] using U.mul_mem (U.mul_mem hu e) (U.inv_mem hu)
def inducedMatrixRep₃ [Fintype T] (h : Reps S U r) (ρ : U →* Mat n E) : S →* Matrix (T × Fin n) (T × Fin n) E where
  toFun g := Matrix.of fun p q => subgroupExtendByZero₃ ρ ((r p.1)⁻¹ * g * r q.1) p.2 q.2
  map_one' := by
    ext ⟨t, i⟩ ⟨t', j⟩
    by_cases e : t = t'
    · subst e; simp [subgroupExtendByZero_of_mem₂ _ U.one_mem, Matrix.one_apply, show (⟨1, U.one_mem⟩ : U) = 1 from rfl]
    · simp [subgroupExtendByZero_of_not_mem _ fun x => e (h.inj _ _ x), Matrix.one_apply, e]
  map_mul' g g' := by
    ext ⟨t, i⟩ ⟨t', j⟩
    obtain ⟨t₀, h0⟩ := h.ex _ (S.mul_mem (S.inv_mem g.2) (h.mem t))
    have h1 : (r t)⁻¹ * g * r t₀ ∈ U := by simpa [mul_assoc] using U.inv_mem h0
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t₀, ← Matrix.mul_apply, subgroupExtendByZero_of_mem₂ _ h1, ← subgroupExtendByZero_coe_mul]
    · simp [mul_assoc]
    · intro b _ hb
      rw [subgroupExtendByZero_of_not_mem]; · simp
      exact fun e => hb (h.inj _ _ (by simpa [mul_assoc] using U.mul_mem h0 e)).symm
    · simp
lemma trace_inducedMatrixRep₂ [Fintype T] (h : Reps S U r) (ρ : U →* Mat n E) (g : S) :
    (inducedMatrixRep₃ h ρ g).trace = ∑ t, ch ρ ((r t)⁻¹ * g * r t) := by
  simp only [character_eq_trace_extendByZero₂, Matrix.trace, Fintype.sum_prod_type]; rfl
lemma induceCharacter_eq_sum [Fintype T] (h : Reps S U r) (θ : G → ℂ) (hθ : ∀ u ∈ S, u ∈ U → ∀ g, θ (u⁻¹ * g * u) = θ g)
    {g : G} (hg : g ∈ S) : induceCharacter S U θ g = ∑ t, θ ((r t)⁻¹ * g * r t) := by
  obtain ⟨e, -⟩ := h.equiv (reps_out S U)
  have := Fintype.ofEquiv _ e
  rw [induceCharacter, subgroupExtendByZero_of_mem₂ _ hg, finsum_eq_sum_of_fintype,
    h.sum_eq (reps_out S U) (fun s => θ (s⁻¹ * g * s)) fun s _ u hu hu' => by
      rw [← hθ u hu hu' (s⁻¹ * g * s)]; simp [mul_assoc]]
  rfl
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Kronecker
noncomputable section
namespace WeilDeligneTheory
variable {E H T : Type} [Field E] [Group H] {n n' : ℕ} [Fintype T] {S U : Subgroup H} {r : T → H}

def LeftInvariantFunctions (E : Type) [Field E] (U : Subgroup H) : Subalgebra E (H → E) where
  carrier := {f | ∀ u ∈ U, ∀ g, f (u * g) = f g}
  mul_mem' := fun h h' u hu g => by simp [h u hu g, h' u hu g]
  add_mem' := fun h h' u hu g => by simp [h u hu g, h' u hu g]
  algebraMap_mem' := fun _ _ _ _ => rfl
lemma coef_leftInvariantFunctions_iff {ρ : H →* Mat n E} : Coef (LeftInvariantFunctions E U) ρ ↔ ∀ u ∈ U, ρ u = 1 :=
  ⟨fun h u hu => by ext i j; simpa using h i j u hu 1, fun h i j u hu g => by simp [h u hu]⟩

lemma avg_irr [IsAlgClosed E] [S.Normal] [U.Normal] (h : Reps S U r) {ρ : H →* Mat n E} (hi : Irred ρ)
    (hU : ∀ u ∈ S, u ∈ U → ρ u = 1) : ∑ t, ρ (r t) = 0 ∨ ∀ s ∈ S, ρ s = 1 := by
  have hF : ∀ s ∈ S, ∀ u ∈ S, u ∈ U → ρ (s * u) = ρ s := fun s _ u hu hu' => by simp [hU u hu hu']
  obtain ⟨c, hc⟩ := hi.scalar (∑ t, ρ (r t)) fun g => by
    conv_lhs => rw [h.sum_eq (h.conj (s := g) fun x => ⟨fun e => by
      simpa [mul_assoc] using Subgroup.Normal.conj_mem ‹S.Normal› _ e g, fun e => by
      simpa using Subgroup.Normal.conj_mem ‹S.Normal› _ e g⁻¹⟩) ρ hF]
    simp only [Finset.mul_sum, Finset.sum_mul, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  by_cases h0 : c = 0
  · left; simp [hc, h0]
  · right; intro s hs
    have := h.sum_eq (h.mul_left hs) ρ hF
    simp only [map_mul, ← Finset.mul_sum, hc, mul_smul_comm, mul_one] at this
    exact (smul_right_injective _ h0 this).symm

lemma orth_aux [U.Normal] (h : Reps ⊤ U r) {ρ : H →* Mat n E} {ρ' : H →* Mat n' E}
    (hU : ∀ u ∈ U, ρ u = 1) (hU' : ∀ u ∈ U, ρ' u = 1) (X : Matrix (Fin n) (Fin n') E) (g : H) :
    ρ g * ∑ t, ρ (r t) * X * ρ' (r t)⁻¹ = (∑ t, ρ (r t) * X * ρ' (r t)⁻¹) * ρ' g := by
  conv_rhs => rw [h.sum_eq (h.mul_left (Subgroup.mem_top g)) (fun s => ρ s * X * ρ' s⁻¹)
    fun s _ u _ hu => by simp [hU u hu, hU' _ (U.inv_mem hu)]]
  simp only [Matrix.mul_sum, Matrix.sum_mul, map_mul, mul_inv_rev, Matrix.mul_assoc]
  simp only [← map_mul, inv_mul_cancel, mul_one]
lemma orth_sum (ρ : H →* Mat n E) (ρ' : H →* Mat n' E) :
    ∑ t, trc ρ (r t) * trc ρ' (r t)⁻¹ =
      ∑ i : Fin n, ∑ k : Fin n', (∑ t, ρ (r t) * Matrix.single i k (1 : E) * ρ' (r t)⁻¹ : Matrix (Fin n) (Fin n') E) i k := by
  simp only [trc, Matrix.trace, Matrix.diag, Finset.sum_mul_sum, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
  simp [Matrix.mul_apply, Matrix.single, ite_and]

theorem orth [IsAlgClosed E] [CharZero E] [U.Normal] (h : Reps ⊤ U r) {θ θ' : H → E}
    (h1 : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions E U) θ) (h2 : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions E U) θ') :
    ∑ t, θ (r t) * θ' (r t)⁻¹ = if θ = θ' then (Fintype.card T : E) else 0 := by
  split_ifs with e
  · subst e
    obtain ⟨n, ρ, hU, hi, rfl⟩ := h1
    rw [coef_leftInvariantFunctions_iff] at hU
    have hn : (n : E) ≠ 0 := Nat.cast_ne_zero.2 hi.1.ne'
    rw [orth_sum]
    have : ∀ i k, (∑ t, ρ (r t) * Matrix.single i k (1 : E) * ρ (r t)⁻¹ : Mat n E) i k =
        if i = k then (Fintype.card T : E) / n else 0 := fun i k => by
      obtain ⟨c, hc⟩ := hi.scalar _ (orth_aux h hU hU (Matrix.single i k 1))
      have h3 := congrArg Matrix.trace hc
      simp only [Matrix.trace_sum, Matrix.trace_mul_cycle (ρ (r _)), ← map_mul, inv_mul_cancel,
        map_one, one_mul] at h3
      rw [hc]
      split_ifs with e
      · subst e
        simp at h3 ⊢
        field_simp; exact h3.symm
      · simp [Matrix.one_apply, e]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp; field_simp
  · obtain ⟨n, ρ, hU, hi, rfl⟩ := h1
    obtain ⟨n', ρ', hU', hi', rfl⟩ := h2
    rw [coef_leftInvariantFunctions_iff] at hU hU'
    rw [orth_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    have h3 := orth_aux h hU hU' (Matrix.single i k 1)
    rw [(hi.schur hi' _ h3).resolve_right fun ⟨B, a, b⟩ => e (trace_eq_of_intertwining_iso a b h3)]; rfl

lemma sum_mul_inv_eq_count_mul_card [IsAlgClosed E] [CharZero E] [U.Normal] (h : Reps ⊤ U r) {m : H → E}
    (h1 : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions E U) m) (M : Multiset (H → E)) (hM : ∀ a ∈ M, IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions E U) a) :
    ∑ t, M.sum (r t) * m (r t)⁻¹ = M.count m * (Fintype.card T : E) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.sum_cons, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ih fun b hb => hM b (Multiset.mem_cons_of_mem hb), orth h (hM a (by simp)) h1,
      Multiset.count_cons]
    by_cases e : a = m
    · simp [e]; ring
    · simp [e, Ne.symm e]

lemma IsIrreducibleCharacterWithCoeffsIn.fin {θ : H → E} (h : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions E U) θ) {u} (hu : u ∈ U) (g : H) :
    θ (g * u) = θ g ∧ θ (g * u)⁻¹ = θ g⁻¹ := by
  obtain ⟨n, ρ, hU, -, rfl⟩ := h
  rw [coef_leftInvariantFunctions_iff] at hU
  simp [trc, hU u hu, hU _ (U.inv_mem hu)]

theorem frob_fin [IsAlgClosed E] [CharZero E] [U.Normal] [U.FiniteIndex] {α β m : H → E}
    (hα : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions E U) α) (hβ : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions E U) β) {M M' : Multiset (H → E)}
    (hM : ∀ a ∈ M, IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions E U) a) (hM' : ∀ a ∈ M', IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions E U) a) (hm : m ∈ M)
    (e : M.sum = α * β) (e' : M'.sum = (fun g => α g⁻¹) * m) : β ∈ M' := by
  obtain ⟨T, _, r, h⟩ := exists_reps ⊤ U inferInstance
  have h1 := sum_mul_inv_eq_count_mul_card h (hM m hm) M hM
  have h2 := sum_mul_inv_eq_count_mul_card h hβ M' hM'
  rw [e] at h1
  rw [e', h.sum_eq h.inv (fun g => ((fun g => α g⁻¹) * m) g * β g⁻¹) fun s _ u _ hu => by
    simp only [Pi.mul_apply, (hα.fin hu s).2, (hβ.fin hu s).2, ((hM m hm).fin hu s).1]] at h2
  have h3 : (M'.count β : E) * Fintype.card T = M.count m * Fintype.card T := by
    rw [← h1, ← h2]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.mul_apply, inv_inv]; ring
  obtain ⟨t, -⟩ := h.ex 1 trivial
  have : (Fintype.card T : E) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨t⟩).ne'
  have h4 := Nat.cast_injective (mul_right_cancel₀ this h3)
  exact Multiset.count_pos.1 (h4 ▸ Multiset.count_pos.2 hm)

lemma IsCharacterWithCoeffsIn.mul {A : Subalgebra E (H → E)} {θ θ' : H → E} (h : IsCharacterWithCoeffsIn A n θ) (h' : IsCharacterWithCoeffsIn A n' θ') :
    IsCharacterWithCoeffsIn A (n * n') (θ * θ') := by
  obtain ⟨ρ, hA, rfl⟩ := h
  obtain ⟨ρ', hA', rfl⟩ := h'
  obtain ⟨σ, e, h1, -, h3⟩ := exists_fin (kron ρ ρ') (m := n * n') (by simp)
  refine ⟨σ, fun i j => ?_, funext fun g => ?_⟩
  · simp only [h1]; exact A.mul_mem (hA _ _) (hA' _ _)
  · rw [trc, h3]; exact (Matrix.trace_kronecker _ _).symm
lemma IsCharacterWithCoeffsIn.add {A : Subalgebra E (H → E)} {θ θ' : H → E} (h : IsCharacterWithCoeffsIn A n θ) (h' : IsCharacterWithCoeffsIn A n' θ') :
    IsCharacterWithCoeffsIn A (n + n') (θ + θ') := by
  obtain ⟨ρ, hA, rfl⟩ := h
  obtain ⟨ρ', hA', rfl⟩ := h'
  obtain ⟨σ, e, h1, -, h3⟩ := exists_fin (directSum₃ ρ ρ') (m := n + n') (by simp)
  refine ⟨σ, fun i j => ?_, funext fun g => ?_⟩
  · simp only [h1]
    rcases e i with a | a <;> rcases e j with b | b
    exacts [hA a b, A.zero_mem, A.zero_mem, hA' a b]
  · rw [trc, h3]; simp [directSum₃, Matrix.trace, trc]
lemma IsCharacterWithCoeffsIn.zero {A : Subalgebra E (H → E)} : IsCharacterWithCoeffsIn A 0 0 :=
  ⟨1, fun i => i.elim0, funext fun g => by simp [trc]⟩
lemma IsIrreducibleCharacterWithCoeffsIn.ch {A : Subalgebra E (H → E)} {θ} (h : IsIrreducibleCharacterWithCoeffsIn A θ) : ∃ n, IsCharacterWithCoeffsIn A n θ :=
  let ⟨n, ρ, h1, _, h2⟩ := h; ⟨n, ρ, h1, h2⟩
lemma IsIrreducibleCharacterWithCoeffsIn.dual_fin [CharZero E] {θ : H → E} (h : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions E U) θ) : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions E U) fun g => θ g⁻¹ := by
  obtain ⟨n, ρ, hU, hi, rfl⟩ := h
  rw [coef_leftInvariantFunctions_iff] at hU
  exact ⟨n, dualMatrixRep₅ ρ, coef_leftInvariantFunctions_iff.2 fun u hu => by simp [dualMatrixRep₅, hU _ (U.inv_mem hu)], hi.dual,
    funext fun g => by simp [trc, dualMatrixRep₅]⟩

lemma norm_one_of_bdd (χ : H →* ℂ) (C : ℝ) (h : ∀ g, ‖χ g‖ ≤ C) (g : H) : ‖χ g‖ = 1 := by
  have key : ∀ g, ‖χ g‖ ≤ 1 := fun g => by
    by_contra hc
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (not_le.1 hc)
    have := h (g ^ m)
    rw [map_pow, norm_pow] at this; linarith
  have h2 : ‖χ g‖ * ‖χ g⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  nlinarith [key g, key g⁻¹, norm_nonneg (χ g), norm_nonneg (χ g⁻¹)]
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace WeilDeligneTheory

lemma exists_big {ι : Type} [Finite ι] (N : ι → Fld) (h : ∀ i, FiniteDimensional ℚ (N i)) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ (Gal N').Normal ∧ ∀ i, Gal N' ≤ Gal (N i) := by
  have : FiniteDimensional ℚ ↥(⨆ i, N i) := IntermediateField.finiteDimensional_iSup_of_finite
  obtain ⟨N', h1, h2, h3⟩ := exists_normal (⨆ i, N i)
  exact ⟨N', h1, ⟨fun a ha g => h3 g a ha⟩, fun i => Gal_anti ((le_iSup N i).trans h2)⟩
lemma exists_normal_gal_le_gal {N₁ N₂ : Fld} (h₁ : FiniteDimensional ℚ N₁) (h₂ : FiniteDimensional ℚ N₂) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ (Gal N').Normal ∧ Gal N' ≤ Gal N₁ ∧ Gal N' ≤ Gal N₂ := by
  obtain ⟨N, a, b, c⟩ := exists_big (fun b : Bool => Bool.rec N₁ N₂ b) (by rintro (_ | _) <;> assumption)
  exact ⟨N, a, b, c false, c true⟩
lemma gal_index (N : Fld) : (Gal N).index = Module.finrank ℚ N :=
  (IntermediateField.finrank_eq_fixingSubgroup_index Qb N).symm
lemma gal_fi {N : Fld} (h : FiniteDimensional ℚ N) : (Gal N).FiniteIndex :=
  ⟨by rw [gal_index]; exact Module.finrank_pos.ne'⟩

variable {k : Fld} {P : Ideal Zb} {n n' : ℕ} {b : Prop}
def AA (b : Prop) (k : Fld) (P : Ideal Zb) : Subalgebra ℂ (WW k P → ℂ) where
  carrier := {f | (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ σ : WW k P, (σ : G) ∈ LocalInertiaGroup k P → (σ : G) ∈ Gal N →
    ∀ g, f (σ * g) = f g) ∧ (b → ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C)}
  mul_mem' := by
    rintro f f' ⟨⟨N, h1, h2⟩, h3⟩ ⟨⟨N', h1', h2'⟩, h3'⟩
    obtain ⟨M, a, -, c, d⟩ := exists_normal_gal_le_gal h1 h1'
    refine ⟨⟨M, a, fun σ x y g => by simp [h2 σ x (c y), h2' σ x (d y)]⟩, fun hb => ?_⟩
    obtain ⟨C, hC⟩ := h3 hb
    obtain ⟨C', hC'⟩ := h3' hb
    exact ⟨C * C', fun g => (norm_mul_le _ _).trans
      (mul_le_mul (hC g) (hC' g) (norm_nonneg _) ((norm_nonneg _).trans (hC g)))⟩
  add_mem' := by
    rintro f f' ⟨⟨N, h1, h2⟩, h3⟩ ⟨⟨N', h1', h2'⟩, h3'⟩
    obtain ⟨M, a, -, c, d⟩ := exists_normal_gal_le_gal h1 h1'
    refine ⟨⟨M, a, fun σ x y g => by simp [h2 σ x (c y), h2' σ x (d y)]⟩, fun hb => ?_⟩
    obtain ⟨C, hC⟩ := h3 hb
    obtain ⟨C', hC'⟩ := h3' hb
    exact ⟨C + C', fun g => (norm_add_le _ _).trans (add_le_add (hC g) (hC' g))⟩
  algebraMap_mem' c := ⟨⟨⊥, inferInstance, fun _ _ _ _ => rfl⟩, fun _ => ⟨‖c‖, fun _ => le_rfl⟩⟩
lemma coef_iff_smooth_and_bounded {ρ : WW k P →* Mat n ℂ} : Coef (AA b k P) ρ ↔ Smooth ρ ∧ (b → Bdd ρ) := by
  constructor
  · intro h
    choose N h1 h2 using fun p : Fin n × Fin n => (h p.1 p.2).1
    obtain ⟨M, a, -, c⟩ := exists_big N h1
    refine ⟨⟨M, a, fun σ x y => ?_⟩, fun hb => ?_⟩
    · ext i j; simpa using h2 (i, j) σ x (c _ y) 1
    · choose C hC using fun p : Fin n × Fin n => (h p.1 p.2).2 hb
      obtain ⟨D, hD⟩ := Finite.exists_le C
      exact ⟨D, fun g i j => (hC (i, j) g).trans (hD _)⟩
  · rintro ⟨⟨N, h1, h2⟩, h3⟩ i j
    exact ⟨⟨N, h1, fun σ x y g => by simp [h2 σ x y]⟩, fun hb => (h3 hb).imp fun C hC g => hC g i j⟩

def IsSmoothCharacterBounded (b : Prop) (k : Fld) (P : Ideal Zb) (n : ℕ) (θ : G → ℂ) : Prop :=
  ∃ ρ : WW k P →* Mat n ℂ, Smooth ρ ∧ (b → Bdd ρ) ∧ θ = ch ρ
lemma isSmoothCharacterBounded_iff {θ} : IsSmoothCharacterBounded b k P n θ ↔ ∃ f, IsCharacterWithCoeffsIn (AA b k P) n f ∧ θ = subgroupExtendByZero₃ f :=
  ⟨fun ⟨ρ, h1, h2, h3⟩ => ⟨_, ⟨ρ, coef_iff_smooth_and_bounded.2 ⟨h1, h2⟩, rfl⟩, h3⟩,
   fun ⟨_, ⟨ρ, h1, h2⟩, h3⟩ => ⟨ρ, (coef_iff_smooth_and_bounded.1 h1).1, (coef_iff_smooth_and_bounded.1 h1).2, by rw [h3, h2]; rfl⟩⟩
lemma isWeilCharacter_iff {θ} : IsCh k P n θ ↔ IsSmoothCharacterBounded False k P n θ :=
  ⟨fun ⟨ρ, h1, h2⟩ => ⟨ρ, h1, False.elim, h2⟩, fun ⟨ρ, h1, _, h2⟩ => ⟨ρ, h1, h2⟩⟩
lemma IsSmoothCharacterBounded.isWeilCharacter₂ {θ} (h : IsSmoothCharacterBounded b k P n θ) : IsCh k P n θ := let ⟨ρ, h1, _, h2⟩ := h; ⟨ρ, h1, h2⟩
lemma BoundedIrreducibleWeilCharacter.isB (a : BoundedIrreducibleWeilCharacter k P) : ∃ n, 0 < n ∧ IsSmoothCharacterBounded b k P n a.1 :=
  let ⟨n, ρ, h1, h2, h3, h4⟩ := a.2; ⟨n, h2.1, ρ, h1, fun _ => h3, h4⟩
section
variable {H : Subgroup G}
lemma subgroupExtendByZero_add (f f' : H → ℂ) : subgroupExtendByZero₃ (f + f') = subgroupExtendByZero₃ f + subgroupExtendByZero₃ f' := by
  funext g; by_cases h : g ∈ H <;> simp [subgroupExtendByZero₃, h]
lemma subgroupExtendByZero_mul (f f' : H → ℂ) : subgroupExtendByZero₃ (f * f') = subgroupExtendByZero₃ f * subgroupExtendByZero₃ f' := by
  funext g; by_cases h : g ∈ H <;> simp [subgroupExtendByZero₃, h]
lemma subgroupExtendByZero_zero : subgroupExtendByZero₃ (0 : H → ℂ) = 0 := by funext g; simp [subgroupExtendByZero₃]
lemma subgroupExtendByZero_sum (M : Multiset (H → ℂ)) : subgroupExtendByZero₃ M.sum = (M.map subgroupExtendByZero₃).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [subgroupExtendByZero_zero]
  | cons a M ih => simp [subgroupExtendByZero_add, ih]
lemma subgroupExtendByZero_inj {f f' : H → ℂ} (h : subgroupExtendByZero₃ f = subgroupExtendByZero₃ f') : f = f' := funext fun g => by
  simpa using congrFun h g
lemma subgroupExtendByZero_inv (f : H → ℂ) : (subgroupExtendByZero₃ fun g => f g⁻¹) = fun g => subgroupExtendByZero₃ f g⁻¹ := by
  funext g
  by_cases h : g ∈ H
  · rw [subgroupExtendByZero_of_mem₂ _ h, subgroupExtendByZero_of_mem₂ _ (H.inv_mem h)]; rfl
  · rw [subgroupExtendByZero_of_not_mem _ h, subgroupExtendByZero_of_not_mem _ (by simpa using h)]
end
lemma IsSmoothCharacterBounded.add {θ θ'} (h : IsSmoothCharacterBounded b k P n θ) (h' : IsSmoothCharacterBounded b k P n' θ') : IsSmoothCharacterBounded b k P (n + n') (θ + θ') := by
  obtain ⟨f, k1, rfl⟩ := isSmoothCharacterBounded_iff.1 h
  obtain ⟨f', k2, rfl⟩ := isSmoothCharacterBounded_iff.1 h'
  exact isSmoothCharacterBounded_iff.2 ⟨_, k1.add k2, (subgroupExtendByZero_add _ _).symm⟩
lemma IsSmoothCharacterBounded.mul {θ θ'} (h : IsSmoothCharacterBounded b k P n θ) (h' : IsSmoothCharacterBounded b k P n' θ') : IsSmoothCharacterBounded b k P (n * n') (θ * θ') := by
  obtain ⟨f, k1, rfl⟩ := isSmoothCharacterBounded_iff.1 h
  obtain ⟨f', k2, rfl⟩ := isSmoothCharacterBounded_iff.1 h'
  exact isSmoothCharacterBounded_iff.2 ⟨_, k1.mul k2, (subgroupExtendByZero_mul _ _).symm⟩
lemma IsSmoothCharacterBounded.zero : IsSmoothCharacterBounded b k P 0 0 := isSmoothCharacterBounded_iff.2 ⟨_, IsCharacterWithCoeffsIn.zero, subgroupExtendByZero_zero.symm⟩
lemma IsSmoothCharacterBounded.one {θ} (h : IsSmoothCharacterBounded b k P n θ) : θ 1 = n := by
  obtain ⟨ρ, -, -, rfl⟩ := h
  exact (subgroupExtendByZero_coe _ (1 : WW k P)).trans (by simp)
lemma IsSmoothCharacterBounded.not_mem {θ} (h : IsSmoothCharacterBounded b k P n θ) {g} (hg : g ∉ WW k P) : θ g = 0 := by
  obtain ⟨ρ, -, -, rfl⟩ := h; exact subgroupExtendByZero_of_not_mem _ hg
lemma Smooth.dual {ρ : WW k P →* Mat n ℂ} (h : Smooth ρ) : Smooth (dualMatrixRep₅ ρ) :=
  h.imp fun N h => ⟨h.1, fun g a b => by simp [dualMatrixRep₅, h.2 g⁻¹ (inv_mem a) (inv_mem b)]⟩
lemma character_dualMatrixRep (ρ : WW k P →* Mat n ℂ) : ch (dualMatrixRep₅ ρ) = fun g => ch ρ g⁻¹ := by
  rw [ch, ch, ← subgroupExtendByZero_inv]; simp [dualMatrixRep₅]
lemma isIrr_dual (a : BoundedIrreducibleWeilCharacter k P) : IsIrr k P fun g => a.1 g⁻¹ := by
  obtain ⟨n, ρ, h1, h2, h3, h4⟩ := a.2
  exact ⟨n, dualMatrixRep₅ ρ, h1.dual, h2.dual, h3.imp fun C h g i j => h _ _ _, by rw [character_dualMatrixRep, h4]⟩
lemma mk0_val {θ} (h : IsIrr k P θ) : (mk0 k P θ).1 = θ := congrArg Subtype.val (dif_pos h)

variable (hW : T.Weil) (x : Pt)
include hW
def dg : x.W →* Multiplicative ℤ :=
  MonoidHom.mk' (fun w => Multiplicative.ofAdd (deg x.k x.P w)) fun a b => by
    simp [hW.mul x a a.2 b b.2, ofAdd_add]
lemma deg_one : deg x.k x.P 1 = 0 := congrArg Multiplicative.toAdd (map_one (dg hW x))
lemma weil_deg_inv₂ {g} (hg : g ∈ x.W) : deg x.k x.P g⁻¹ = -deg x.k x.P g := by
  have := congrArg Multiplicative.toAdd (map_inv (dg hW x) ⟨g, hg⟩)
  exact this
lemma weil_deg_zpow₃ {g} (hg : g ∈ x.W) (j : ℤ) : deg x.k x.P (g ^ j) = j * deg x.k x.P g := by
  have := congrArg Multiplicative.toAdd (map_zpow (dg hW x) ⟨g, hg⟩ j)
  exact this
lemma q_ne : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (hW.phi x).2.2.1; omega)
lemma nrm_add (z z' : ℂ) : nrm x.k x.P (z + z') = nrm x.k x.P z * nrm x.k x.P z' :=
  funext fun g => by simp only [nrm, Pi.mul_apply, mul_add]; exact Complex.cpow_add _ _ (q_ne hW x)
omit hW in
@[simp] lemma nrm_zero : nrm k P 0 = 1 := funext fun g => by simp [nrm]
def weilNormHom (z : ℂ) : x.W →* ℂ where
  toFun w := nrm x.k x.P z w
  map_one' := by simp [nrm, deg_one hW]
  map_mul' a b := by
    simp only [nrm, Subgroup.coe_mul, hW.mul x a a.2 b b.2, Int.cast_add, add_mul]
    exact Complex.cpow_add _ _ (q_ne hW x)
lemma nrm_I (z : ℂ) {g} (hg : g ∈ LocalInertiaGroup x.k x.P) : nrm x.k x.P z g = 1 := by
  simp [nrm, (hW.ker x g ((hW.le x).1 hg)).1.2 hg]
lemma nrm_inv (z : ℂ) {g} (hg : g ∈ x.W) : nrm x.k x.P z g⁻¹ = nrm x.k x.P (-z) g := by
  simp [nrm, weil_deg_inv₂ hW x hg]
lemma norm_nrm (z : ℂ) (g) : ‖nrm x.k x.P z g‖ = (x.q : ℝ) ^ (deg x.k x.P g * z.re) := by
  rw [nrm, Complex.norm_natCast_cpow_of_pos (by have := (hW.phi x).2.2.1; unfold Pt.q at this; omega)]
  simp
lemma character_twist_weilNormHom (ρ : x.W →* Mat n ℂ) (z : ℂ) : ch (twR (weilNormHom hW x z) ρ) = ch ρ * nrm x.k x.P z := by
  funext g
  by_cases h : g ∈ x.W
  · simp [ch, subgroupExtendByZero_of_mem₂ _ h, twR, weilNormHom, mul_comm]
  · simp [ch, subgroupExtendByZero_of_not_mem _ h]
variable {x}
lemma Smooth.tw {ρ : x.W →* Mat n ℂ} (h : Smooth ρ) (z : ℂ) : Smooth (twR (weilNormHom hW x z) ρ) :=
  h.imp fun N h => ⟨h.1, fun g a b => by simp [twR, weilNormHom, h.2 g a b, nrm_I hW x z a]⟩
lemma Bdd.tw {ρ : x.W →* Mat n ℂ} (h : Bdd ρ) {z : ℂ} (hz : z.re = 0) : Bdd (twR (weilNormHom hW x z) ρ) :=
  h.imp fun C h g i j => by simpa [twR, weilNormHom, norm_nrm hW, hz] using h g i j
lemma IsSmoothCharacterBounded.tw {θ} (h : IsSmoothCharacterBounded b x.k x.P n θ) {z : ℂ} (hz : b → z.re = 0) :
    IsSmoothCharacterBounded b x.k x.P n (θ * nrm x.k x.P z) := by
  obtain ⟨ρ, h1, h2, rfl⟩ := h
  exact ⟨_, h1.tw hW z, fun hb => (h2 hb).tw hW (hz hb), (character_twist_weilNormHom hW x ρ z).symm⟩

theorem struct {ρ : x.W →* Mat n ℂ} (h1 : Smooth ρ) (h2 : Irred ρ) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∃ z : ℂ, ∀ g : x.W, (g : G) ∈ Gal N → twR (weilNormHom hW x (-z)) ρ g = 1 := by
  obtain ⟨N₀, a, h1⟩ := h1
  obtain ⟨N, hN, hn, hle, -⟩ := exists_normal_gal_le_gal a a
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (Subgroup.toAddSubgroup' (((Gal N).subgroupOf x.W).map (dg hW x)))
  obtain ⟨w, hw, hwd⟩ : Multiplicative.ofAdd d ∈ ((Gal N).subgroupOf x.W).map (dg hW x) :=
    hd.ge (AddSubgroup.subset_closure rfl)
  have hwd : deg x.k x.P w = d := congrArg Multiplicative.toAdd hwd
  have hw : (w : G) ∈ Gal N := hw
  have hI : ∀ g : x.W, dg hW x g = 1 → (g : G) ∈ LocalInertiaGroup x.k x.P := fun g e =>
    (hW.ker x g g.2).1.1 (congrArg Multiplicative.toAdd e)
  obtain ⟨c, hc⟩ := h2.scalar (ρ w) fun g => by
    have := h1 (g * w * g⁻¹ * w⁻¹) (hI _ (by simp)) (hle (mul_mem (hn.conj_mem _ hw g) (inv_mem hw)))
    rw [← map_mul, ← map_mul, ← one_mul (ρ (w * g)), ← this, ← map_mul]; simp
  have : Nonempty (Fin n) := ⟨⟨0, h2.1⟩⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    have : ρ w * ρ w⁻¹ = 1 := by rw [← map_mul]; simp
    simp [hc] at this
  obtain ⟨z, hz⟩ : ∃ z, nrm x.k x.P z w = c := by
    by_cases h0 : d = 0
    · refine ⟨0, ?_⟩
      have := h1 w ((hW.ker x w w.2).1.1 (hwd.trans h0)) (hle hw)
      rw [hc] at this
      simpa using (congrFun (congrFun this ‹Nonempty (Fin n)›.some) ‹Nonempty (Fin n)›.some).symm
    · refine ⟨Complex.log c / (Complex.log x.q * d), ?_⟩
      have hl : Complex.log x.q ≠ 0 := by
        rw [← Complex.natCast_log, Complex.ofReal_ne_zero]
        exact (Real.log_pos (by exact_mod_cast (hW.phi x).2.2.1)).ne'
      have hd0 : (d : ℂ) ≠ 0 := Int.cast_ne_zero.2 h0
      rw [nrm, Complex.cpow_def_of_ne_zero (q_ne hW x), hwd]
      conv_rhs => rw [← Complex.exp_log hc0]
      congr 1; field_simp
  refine ⟨N, hN, z, fun g hg => ?_⟩
  have e1 : twR (weilNormHom hW x (-z)) ρ w = 1 := by
    have := congrFun (nrm_add hW x (-z) z) w
    simp only [neg_add_cancel, nrm_zero, Pi.one_apply, Pi.mul_apply, hz] at this
    rw [twistRep_apply₅, hc, smul_smul]; exact (congrArg (· • (1 : Mat n ℂ)) this.symm).trans (one_smul _ _)
  obtain ⟨j, hj⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show deg x.k x.P g ∈ _ from ⟨g, hg, rfl⟩))
  have hσ : ((w ^ (-j) * g : x.W) : G) ∈ LocalInertiaGroup x.k x.P := (hW.ker x _ (w ^ (-j) * g).2).1.1 (by
    rw [Subgroup.coe_mul, hW.mul x _ (w ^ (-j)).2 _ g.2, Subgroup.coe_zpow, weil_deg_zpow₃ hW x w.2, hwd, ← hj]
    simp)
  have e2 : twR (weilNormHom hW x (-z)) ρ (w ^ (-j) * g) = 1 := by
    rw [twistRep_apply₅, h1 _ hσ (hle (mul_mem (zpow_mem hw _) hg))]
    simp only [weilNormHom, MonoidHom.coe_mk, OneHom.coe_mk, nrm_I hW x _ hσ, one_smul]
  have e3 : twR (weilNormHom hW x (-z)) ρ (w ^ (-j)) = 1 := congrArg Units.val
    (MonoidHom.mem_ker.1 ((twR (weilNormHom hW x (-z)) ρ).toHomUnits.ker.zpow_mem (x := w) (Units.ext e1) (-j)))
  rwa [map_mul, e3, one_mul] at e2
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace WeilDeligneTheory
variable {n n' : ℕ} {b : Prop}

lemma bdd_fin {H : Type} [Group H] (U : Subgroup H) [U.FiniteIndex] {ρ : H →* Mat n ℂ}
    (h : ∀ u ∈ U, ρ u = 1) : Bdd ρ := by
  obtain ⟨T, _, r, hr⟩ := exists_reps ⊤ U inferInstance
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : T × Fin n × Fin n => ‖ρ (r p.1) p.2.1 p.2.2‖
  refine ⟨C, fun g i j => ?_⟩
  obtain ⟨t, ht⟩ := hr.ex g trivial
  have : ρ g = ρ (r t) := by rw [← mul_one (ρ (r t)), ← h _ ht, ← map_mul]; simp
  rw [this]; exact hC (t, i, j)
lemma Coef.det {E H : Type} [Field E] [Group H] {A : Subalgebra E (H → E)} {ρ : H →* Mat n E}
    (h : Coef A ρ) : (fun g => (ρ g).det) ∈ A := by
  have : (fun g => (ρ g).det) = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : E) •
      ∏ i, fun g => ρ g (σ i) i := by
    funext g; simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact A.sum_mem fun _ _ => A.smul_mem (A.prod_mem fun _ _ => h _ _) _

lemma multiset_map_sum_apply₃ {α X : Type} (M : Multiset α) (f : α → X → ℂ) (g : X) :
    (M.map f).sum g = (M.map fun a => f a g).sum := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons a M ih => simp [ih]

variable (hW : T.Weil) {x : Pt}
include hW
lemma re_zero {ρ : x.W →* Mat n ℂ} {ρ' : x.W →* Mat n' ℂ} (s : Smooth ρ) (s' : Smooth ρ')
    (i : Irred ρ) (i' : Irred ρ') (h : Bdd ρ) (h' : Bdd ρ') {z : ℂ}
    (e : ch ρ = ch ρ' * nrm x.k x.P z) : z.re = 0 := by
  rw [← character_twist_weilNormHom hW] at e
  obtain ⟨A, B, h1, h2, h3⟩ := bn' i (i'.tw _) (subgroupExtendByZero_inj e)
  have c1 : Coef (AA True x.k x.P) (twR (weilNormHom hW x z) ρ') := fun i j => by
    have := (coef_iff_smooth_and_bounded.2 ⟨s, fun _ : True => h⟩).mul_mul_apply_mem_of_coef B A i j
    simpa only [Matrix.mul_assoc, h3, ← Matrix.mul_assoc B, h2, one_mul] using this
  obtain ⟨C, hC⟩ := c1.det.2 trivial
  obtain ⟨C', hC'⟩ := (coef_iff_smooth_and_bounded.2 ⟨s', fun _ : True => h'⟩).det.2 trivial
  have a1 := norm_one_of_bdd (Matrix.detMonoidHom.comp (twR (weilNormHom hW x z) ρ')) C hC ⟨_, (hW.phi x).1⟩
  have a2 := norm_one_of_bdd (Matrix.detMonoidHom.comp ρ') C' hC' ⟨_, (hW.phi x).1⟩
  simp only [MonoidHom.comp_apply, Matrix.coe_detMonoidHom, twistRep_apply₅, Matrix.det_smul, norm_mul,
    norm_pow, Fintype.card_fin] at a1 a2
  rw [a2, mul_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) i'.1.ne'] at a1
  have a3 : (x.q : ℝ) ^ ((deg x.k x.P (Phi x.k x.P) : ℝ) * z.re) = (x.q : ℝ) ^ (0 : ℝ) := by
    rw [← norm_nrm hW, Real.rpow_zero]; exact a1
  have hq : (1 : ℝ) < x.q := by exact_mod_cast (hW.phi x).2.2.1
  rw [Real.rpow_right_inj (by linarith) hq.ne', (hW.phi x).2.1] at a3
  simpa using a3

lemma irr_form {ρ : x.W →* Mat n ℂ} (s : Smooth ρ) (i : Irred ρ) : ∃ (N : Fld) (z : ℂ)
    (ρ₀ : x.W →* Mat n ℂ), FiniteDimensional ℚ N ∧ (∀ g : x.W, (g : G) ∈ Gal N → ρ₀ g = 1) ∧ Irred ρ₀ ∧
    Smooth ρ₀ ∧ Bdd ρ₀ ∧ ch ρ = ch ρ₀ * nrm x.k x.P z := by
  obtain ⟨N, hN, z, h⟩ := struct hW s i
  have := gal_fi hN
  refine ⟨N, z, _, hN, h, i.tw _, s.tw hW _, bdd_fin ((Gal N).subgroupOf x.W) h, ?_⟩
  rw [character_twist_weilNormHom, mul_assoc, ← nrm_add hW]; simp
lemma isIrr_tw (a : BoundedIrreducibleWeilCharacter x.k x.P) {z : ℂ} (hz : z.re = 0) : IsIrr x.k x.P (a.1 * nrm x.k x.P z) := by
  obtain ⟨n, ρ, h1, h2, h3, h4⟩ := a.2
  exact ⟨n, _, h1.tw hW z, h2.tw _, h3.tw hW hz, by rw [character_twist_weilNormHom, h4]⟩
lemma irr_form' {ρ : x.W →* Mat n ℂ} (s : Smooth ρ) (i : Irred ρ) :
    ∃ a : BoundedIrreducibleWeilCharacter x.k x.P × ℝ, ch ρ = a.1.1 * nrm x.k x.P a.2 := by
  obtain ⟨N, z, ρ₀, -, -, h1, h2, h3, h4⟩ := irr_form hW s i
  refine ⟨(⟨_, isIrr_tw hW ⟨_, n, ρ₀, h2, h1, h3, rfl⟩ (z := z.im * Complex.I) (by simp)⟩, z.re), ?_⟩
  rw [h4, mul_assoc, ← nrm_add hW, add_comm, Complex.re_add_im]
lemma BoundedIrreducibleWeilCharacter.fin (a : BoundedIrreducibleWeilCharacter x.k x.P) : ∃ (n : ℕ) (N : Fld) (t : ℝ) (ρ₀ : x.W →* Mat n ℂ),
    FiniteDimensional ℚ N ∧ (∀ g : x.W, (g : G) ∈ Gal N → ρ₀ g = 1) ∧ Irred ρ₀ ∧
    a.1 = ch ρ₀ * nrm x.k x.P (t * Complex.I) := by
  obtain ⟨n, ρ, h1, h2, h3, h4⟩ := a.2
  obtain ⟨N, z, ρ₀, k0, k1, k2, k3, k4, k5⟩ := irr_form hW h1 h2
  refine ⟨n, N, z.im, ρ₀, k0, k1, k2, ?_⟩
  rw [h4, k5]; congr 2
  exact Complex.ext (by simpa using re_zero hW h1 k3 h2 k2 h3 k4 k5) (by simp)

variable (x) in
theorem li0 : LinearIndependent ℂ fun a : BoundedIrreducibleWeilCharacter x.k x.P × ℝ => a.1.1 * nrm x.k x.P a.2 := by
  choose m ρ h1 h2 h3 h4 using fun a : BoundedIrreducibleWeilCharacter x.k x.P => a.2
  let j : BoundedIrreducibleWeilCharacter x.k x.P × ℝ → IrreducibleCharacters ℂ x.W := fun a =>
    ⟨_, m a.1, twR (weilNormHom hW x a.2) (ρ a.1), (h2 _).tw _, rfl⟩
  have hj : ∀ a, subgroupExtendByZero₃ (j a).1 = a.1.1 * nrm x.k x.P a.2 := fun a => by
    rw [h4]; exact character_twist_weilNormHom hW x _ _
  refine LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ (Subtype.val : x.W → G)) ?_
  have hinj : Function.Injective j := fun a a' e => ?_
  · have := linearIndependent_irreducibleCharacters.comp j hinj
    refine (congrArg (fun v => LinearIndependent ℂ v) ?_).mp this
    funext a w; simp [LinearMap.funLeft_apply, ← hj]
  · have e1 := (hj a).symm.trans (e ▸ hj a')
    have e2 : a.1.1 = a'.1.1 * nrm x.k x.P (a'.2 - a.2) := by
      rw [sub_eq_add_neg, nrm_add hW, ← mul_assoc, ← e1, mul_assoc, ← nrm_add hW]; simp
    have e3 := re_zero hW (h1 _) (h1 _) (h2 _) (h2 _) (h3 _) (h3 _) ((h4 a.1).symm.trans (e2.trans (congrArg (· * _) (h4 a'.1))))
    have e4 : a'.2 = a.2 := by simpa [sub_eq_zero] using e3
    exact Prod.ext (Subtype.ext (by simpa [e4] using e2)) e4.symm
variable (x) in
lemma linearIndependent_irreducible_characters : LinearIndependent ℂ fun a : BoundedIrreducibleWeilCharacter x.k x.P => a.1 := by
  simpa [Function.comp_def] using (li0 hW x).comp (fun a => (a, 0)) fun a b e => congrArg Prod.fst e

omit hW in
lemma exists_multiset_map_eq₂ {α β : Type} (f : α → β) (M : Multiset β) (h : ∀ b ∈ M, ∃ a, b = f a) :
    ∃ M' : Multiset α, M'.map f = M := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons a M ih =>
    obtain ⟨M', rfl⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    obtain ⟨c, rfl⟩ := h a (by simp)
    exact ⟨c ::ₘ M', by simp⟩
omit hW in
lemma IsSmoothCharacterBounded.sum_boundedConstituents {k P θ} (h : IsSmoothCharacterBounded True k P n θ) : ((boundedConstituents k P θ).map fun a => a.1).sum = θ := by
  refine Classical.epsilon_spec (p := fun M : Multiset (BoundedIrreducibleWeilCharacter k P) => (M.map fun a => a.1).sum = θ) ?_
  obtain ⟨f, h0, rfl⟩ := isSmoothCharacterBounded_iff.1 h
  obtain ⟨M, h1, rfl, -⟩ := h0.dec
  obtain ⟨M', e⟩ := exists_multiset_map_eq₂ (fun a : BoundedIrreducibleWeilCharacter k P => a.1) (M.map subgroupExtendByZero₃) fun b hb => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨n, ρ, k1, k2, rfl⟩ := h1 a ha
    exact ⟨⟨_, n, ρ, (coef_iff_smooth_and_bounded.1 k1).1, k2, (coef_iff_smooth_and_bounded.1 k1).2 trivial, rfl⟩, rfl⟩
  exact ⟨M', by rw [e, subgroupExtendByZero_sum]⟩
lemma IsSmoothCharacterBounded.dec {θ} (h : IsSmoothCharacterBounded b x.k x.P n θ) :
    ((dec x.k x.P θ).map fun a => a.1.1 * nrm x.k x.P a.2).sum = θ := by
  refine Classical.epsilon_spec (p := fun M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ) =>
    (M.map fun a => a.1.1 * nrm x.k x.P a.2).sum = θ) ?_
  obtain ⟨f, h0, rfl⟩ := isSmoothCharacterBounded_iff.1 h
  obtain ⟨M, h1, rfl, -⟩ := h0.dec
  obtain ⟨M', e⟩ := exists_multiset_map_eq₂ (fun a : BoundedIrreducibleWeilCharacter x.k x.P × ℝ => a.1.1 * nrm x.k x.P a.2) (M.map subgroupExtendByZero₃) fun b hb => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨n, ρ, k1, k2, rfl⟩ := h1 a ha
    exact irr_form' hW (coef_iff_smooth_and_bounded.1 k1).1 k2
  exact ⟨M', by rw [e, subgroupExtendByZero_sum]⟩
lemma boundedConstituents_eq_of_sum_eq {θ} {M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P)} (h : (M.map fun a => a.1).sum = θ) : boundedConstituents x.k x.P θ = M :=
  multiset_map_sum_injective (linearIndependent_irreducible_characters hW x) ((Classical.epsilon_spec
    (p := fun M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P) => (M.map fun a => a.1).sum = θ) ⟨M, h⟩).trans h.symm)

lemma conj_D {d : G} (hd : d ∈ x.D) (g : G) :
    (d⁻¹ * g * d ∈ x.W ↔ g ∈ x.W) ∧ deg x.k x.P (d⁻¹ * g * d) = deg x.k x.P g := by
  have := hW.conj x d g hd.2
  rw [mem_Dec.1 hd.1] at this
  exact ⟨this.1.symm, this.2.symm⟩
lemma extend {N : Fld} (hN : FiniteDimensional ℚ N) (ρ : x.W →* Mat n ℂ)
    (h : ∀ g : x.W, (g : G) ∈ Gal N → ρ g = 1) : ∃ (ρ' : x.D →* Mat n ℂ) (N' : Fld), FiniteDimensional ℚ N' ∧
    (∀ g : x.D, (g : G) ∈ Gal N' → ρ' g = 1) ∧ ch ρ = restrictConjCharacter x.W 1 (ch ρ') := by
  obtain ⟨N', h1, h2, h3, -⟩ := exists_normal_gal_le_gal hN hN
  choose w hw hw' using fun d : x.D => hW.dense x N' h1 d d.2
  have key : ∀ a b : x.W, (a : G ⧸ Gal N') = (b : G) → ρ a = ρ b := fun a b e => by
    rw [← mul_one (ρ a), ← h (a⁻¹ * b) (h3 (QuotientGroup.eq.1 e)), ← map_mul]; simp
  have hq : ∀ d, (w d : G ⧸ Gal N') = (d : G) := fun d => QuotientGroup.eq.2 (hw' d)
  refine ⟨{ toFun := fun d => ρ ⟨w d, hw d⟩
            map_one' := (key _ 1 (hq 1)).trans (map_one ρ)
            map_mul' := fun a b => (key _ (⟨w a, hw a⟩ * ⟨w b, hw b⟩) ?_).trans (map_mul ρ _ _) },
    N', h1, fun g hg => (key _ 1 ((hq g).trans ?_)).trans (map_one ρ), funext fun g => ?_⟩
  · simp [hq]
  · simpa using hg
  · by_cases hg : g ∈ x.W
    · simp only [restrictConjCharacter, ch, subgroupExtendByZero_of_mem₂ _ hg, inv_one, one_mul, mul_one, subgroupExtendByZero_of_mem₂ _ ((hW.le x).2 hg)]
      exact congrArg Matrix.trace (key _ _ (hq ⟨g, _⟩).symm)
    · simp only [restrictConjCharacter, ch, subgroupExtendByZero_of_not_mem _ hg]
lemma BoundedIrreducibleWeilCharacter.art (a : BoundedIrreducibleWeilCharacter x.k x.P) : ∃ (n : ℕ) (ρ : x.D →* Mat n ℂ) (N : Fld) (t : ℝ),
    FiniteDimensional ℚ N ∧ (∀ g : x.D, (g : G) ∈ Gal N → ρ g = 1) ∧
    a.1 = restrictConjCharacter x.W 1 (ch ρ) * nrm x.k x.P (t * Complex.I) := by
  obtain ⟨n, N, t, ρ, h1, h2, -, h3⟩ := a.fin hW
  obtain ⟨ρ', N', k1, k2, k3⟩ := extend hW h1 ρ h2
  exact ⟨n, ρ', N', t, k1, k2, k3 ▸ h3⟩
lemma nrm_conj (z : ℂ) {d : G} (hd : d ∈ x.D) (g : G) : nrm x.k x.P z (d⁻¹ * g * d) = nrm x.k x.P z g := by
  simp only [nrm, (conj_D hW hd g).2]
lemma BoundedIrreducibleWeilCharacter.cls (a : BoundedIrreducibleWeilCharacter x.k x.P) {d : G} (hd : d ∈ x.D) (g : G) : a.1 (d⁻¹ * g * d) = a.1 g := by
  obtain ⟨n, ρ, N, t, -, -, e⟩ := a.art hW
  rw [e, Pi.mul_apply, Pi.mul_apply, nrm_conj hW _ hd]
  congr 1
  by_cases hg : g ∈ x.W
  · simp only [restrictConjCharacter, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ ((conj_D hW hd g).1.2 hg), inv_one, one_mul, mul_one,
      character_conj₃ ρ hd]
  · simp only [restrictConjCharacter, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ (mt (conj_D hW hd g).1.1 hg)]
lemma IsSmoothCharacterBounded.cls {θ} (h : IsSmoothCharacterBounded b x.k x.P n θ) {d : G} (hd : d ∈ x.D) (g : G) : θ (d⁻¹ * g * d) = θ g := by
  rw [← h.dec hW]
  rw [multiset_map_sum_apply₃, multiset_map_sum_apply₃]
  congr 2; funext a
  rw [Pi.mul_apply, Pi.mul_apply, BoundedIrreducibleWeilCharacter.cls hW _ hd, nrm_conj hW _ hd]
lemma isSmoothCharacterBounded_sum (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ)) :
    ∃ n, IsSmoothCharacterBounded False x.k x.P n (M.map fun a => a.1.1 * nrm x.k x.P a.2).sum := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, IsSmoothCharacterBounded.zero⟩
  | cons a M ih =>
    obtain ⟨n, h⟩ := ih
    obtain ⟨m, -, h'⟩ := a.1.isB (b := False)
    exact ⟨_, by simpa using (h'.tw hW (z := a.2) False.elim).add h⟩

theorem dec' : T.Dec where
  ex _ _ _ h := (isWeilCharacter_iff.1 h).dec hW
  inj x := multiset_map_sum_injective (li0 hW x)
  ex0 _ _ ρ h1 h2 := IsSmoothCharacterBounded.sum_boundedConstituents ⟨ρ, h1, fun _ => h2, rfl⟩
  isCh _ M := (isSmoothCharacterBounded_sum hW M).imp fun _ h => h.isWeilCharacter₂
  cls _ _ _ h d hd g := by simpa using (isWeilCharacter_iff.1 h).cls hW (inv_mem hd) g
  art _ a := a.art hW
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory

def sg (j : ℕ) (t : ℂˣ) : ℂ := ∑ i ∈ Finset.range (j + 1), (t : ℂ) ^ (j - i) * (t⁻¹ : ℂˣ) ^ i
@[simp] lemma symPowTrace_zero (t : ℂˣ) : sg 0 t = 1 := by simp [sg]
lemma symPowTrace_one (j : ℕ) : sg j 1 = j + 1 := by simp [sg]
lemma sg_succ₂ (j : ℕ) (t : ℂˣ) : sg (j + 1) t = t * sg j t + (t⁻¹ : ℂˣ) ^ (j + 1) := by
  rw [sg, Finset.sum_range_succ, sg, Finset.mul_sum, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), pow_succ]; ring
lemma symPowTrace_succ (j : ℕ) (t : ℂˣ) : sg (j + 1) t = (t⁻¹ : ℂˣ) * sg j t + t ^ (j + 1) := by
  rw [sg, Finset.sum_range_succ', sg, Finset.mul_sum, Nat.sub_zero, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_add_right, pow_succ]; ring
lemma sg_add_add_one (m n : ℕ) (t : ℂˣ) :
    sg (m + n + 1) t = t ^ (n + 1) * sg m t + (t⁻¹ : ℂˣ) ^ (m + 1) * sg n t := by
  induction n with
  | zero => simp [sg_succ₂]
  | succ n ih => rw [← add_assoc, sg_succ₂, ih, sg_succ₂ n]; ring
lemma symmetricPowerCharacter_mul (a b : ℕ) (t : ℂˣ) :
    sg a t * sg b t = ∑ i ∈ Finset.range (min a b + 1), sg (a + b - 2 * i) t := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    rcases b with _ | b
    · simp
    rw [Nat.succ_min_succ, Finset.sum_range_succ', show a + 1 + (b + 1) - 2 * 0 = a + (b + 1) + 1 by omega,
      Finset.sum_congr rfl fun i _ => congrArg (sg · t)
        (show a + 1 + (b + 1) - 2 * (i + 1) = a + b - 2 * i by omega), ← ih, sg_add_add_one, sg_succ₂ a, symPowTrace_succ b]
    have := t.mul_inv
    linear_combination sg a t * sg b t * this
lemma linearIndependent_sg : LinearIndependent ℂ sg := by
  let v : ℤ → ℂˣ →* ℂ := fun m => (Units.coeHom ℂ).comp (zpowGroupHom m)
  have hv : Function.Injective v := fun a b e => by
    have := congrArg (fun f : ℂˣ →* ℂ => ‖f (Units.mk0 2 two_ne_zero)‖) e
    simp only [v, MonoidHom.comp_apply, zpowGroupHom_apply, Units.coeHom_apply, Units.val_zpow_eq_zpow_val,
      Units.val_mk0, norm_zpow, Complex.norm_ofNat] at this
    exact zpow_right_injective₀ (by norm_num) (by norm_num) this
  have h := (linearIndependent_monoidHom ℂˣ ℂ).comp v hv
  rw [linearIndependent_iff'] 
  intro s c hc j hj
  have := linearIndependent_iff.1 h (∑ i ∈ s, c i • (Finsupp.single (i + 1 : ℤ) 1 -
    Finsupp.single (-(i + 1) : ℤ) 1)) (by
      funext t
      have h1 := congrFun hc t
      simp only [map_sum, map_smul, map_sub, Finsupp.linearCombination_single, one_smul, Finset.sum_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply, Function.comp] at h1 ⊢
      rw [← mul_zero ((t : ℂ) - (t⁻¹ : ℂˣ)), ← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : v (i + 1) t = t ^ (i + 1) := by simp [v, ← zpow_natCast]
      have e2 : v (-(i + 1)) t = (t⁻¹ : ℂˣ) ^ (i + 1) := by
        simp only [v, MonoidHom.comp_apply, zpowGroupHom_apply, Units.coeHom_apply, zpow_neg, ← inv_zpow]
        norm_cast
      rw [e1, e2]
      linear_combination c i * (sg_succ₂ i t - symPowTrace_succ i t))
  have := congrArg (fun f => f (j + 1 : ℤ)) this
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.sub_apply,
    Finsupp.single_apply, Finsupp.zero_apply] at this
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [if_neg (by omega), if_neg (by omega)]; simp)
    (fun h => absurd hj h), if_pos rfl, if_neg (by omega)] at this
  simpa using this

variable {n : ℕ}
def TwistedIrreducibleInvariant (x : Pt) (a : IrrF x × ℝ) : ℂˣ → G → ℂ :=
  fun t g => (a.1.1.1 * nrm x.k x.P a.2) g * sg a.1.2 t
def Z (x : Pt) : Multiset (IrrF x × ℝ) →+ (ℂˣ → G → ℂ) :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (TwistedIrreducibleInvariant x))
lemma Z_eq (x : Pt) (φ) : Z x φ = (φ.map (TwistedIrreducibleInvariant x)).sum := rfl
lemma Z_apply (x : Pt) (φ t g) : Z x φ t g = (φ.map fun a => TwistedIrreducibleInvariant x a t g).sum := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a M ih => rw [← Multiset.singleton_add, map_add, Pi.add_apply, Pi.add_apply, ih]; simp [Z_eq]
@[simp] lemma Z_single (x : Pt) (a) : Z x {a} = TwistedIrreducibleInvariant x a := by simp [Z_eq]
lemma Z_bind (x : Pt) {α : Type} (M : Multiset α) (f : α → Multiset (IrrF x × ℝ)) (t g) :
    Z x (M.bind f) t g = (M.map fun a => Z x (f a) t g).sum := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons a M ih => simp [ih]
lemma Z_inj (hW : T.Weil) (x : Pt) : Function.Injective (Z x) :=
  multiset_map_sum_injective ((linearIndependent_mul_prod (li0 hW x) linearIndependent_sg).comp (fun a : IrrF x × ℝ => ((a.1.1, a.2), a.1.2)) fun a b e => by
    simp only [Prod.ext_iff] at e ⊢; tauto)
lemma invariant_boundedConstituents (x : Pt) {θ} (h : IsSmoothCharacterBounded True x.k x.P n θ) (j : ℕ) (r : ℝ) (t g) :
    Z x (((boundedConstituents x.k x.P θ).map fun c => (c, j)).map fun c => (c, r)) t g = θ g * nrm x.k x.P r g * sg j t := by
  conv_rhs => rw [← h.sum_boundedConstituents, multiset_map_sum_apply₃]
  simp [Z_apply, TwistedIrreducibleInvariant, Multiset.sum_map_mul_right]
variable (hW : T.Weil) (x : Pt)
include hW
lemma Z_dec {b θ} (h : IsSmoothCharacterBounded b x.k x.P n θ) (j : ℕ) (r : ℝ) (t g) :
    Z x ((dec x.k x.P θ).map fun c => ((c.1, j), c.2 + r)) t g = θ g * nrm x.k x.P r g * sg j t := by
  conv_rhs => rw [← h.dec hW, multiset_map_sum_apply₃]
  simp [Z_apply, TwistedIrreducibleInvariant, ← Multiset.sum_map_mul_right, nrm_add hW, mul_assoc]
lemma invariant_parameterOfCharacter {b θ} (h : IsSmoothCharacterBounded b x.k x.P n θ) (t g) : Z x (parameterOfCharacter x θ) t g = θ g := by
  simpa [parameterOfCharacter] using Z_dec hW x h 0 0 t g
omit hW in
lemma isSmoothCharacterBounded_mul (a b : BoundedIrreducibleWeilCharacter x.k x.P) : ∃ n, IsSmoothCharacterBounded True x.k x.P n (a.1 * b.1) :=
  let ⟨_, _, h⟩ := a.isB; let ⟨_, _, h'⟩ := b.isB; ⟨_, h.mul h'⟩
lemma character_tensor_eq_mul (a b : IrrF x) (r r' : ℝ) (t g) :
    Z x (((locOf x).ten a b).map fun c => (c, r + r')) t g = TwistedIrreducibleInvariant x (a, r) t g * TwistedIrreducibleInvariant x (b, r') t g := by
  obtain ⟨n, h⟩ := isSmoothCharacterBounded_mul x a.1 b.1
  have e := congrFun h.sum_boundedConstituents g
  rw [multiset_map_sum_apply₃] at e
  have : Z x (((locOf x).ten a b).map fun c => (c, r + r')) t g =
      ((boundedConstituents x.k x.P (a.1.1 * b.1.1)).map fun c => c.1 g * (nrm x.k x.P (r + r' : ℝ) g *
        ∑ i ∈ Finset.range (min a.2 b.2 + 1), sg (a.2 + b.2 - 2 * i) t)).sum := by
    refine (congrArg (fun φ => Z x φ t g) (Multiset.map_bind _ _ _)).trans ((Z_bind ..).trans ?_)
    congr 2; funext c
    simp only [Z_apply, Multiset.map_map, Function.comp_def, TwistedIrreducibleInvariant, Pi.mul_apply, Finset.mul_sum, mul_assoc]
    rfl
  rw [this, Multiset.sum_map_mul_right, e, ← symmetricPowerCharacter_mul]
  simp only [TwistedIrreducibleInvariant, Pi.mul_apply, Complex.ofReal_add, nrm_add hW]; ring
lemma z_tenP (φ ψ : Par x) (t g) : Z x (tenP φ ψ) t g = Z x φ t g * Z x ψ t g := by
  refine (Z_bind ..).trans ?_
  rw [Z_apply x φ, ← Multiset.sum_map_mul_right]
  congr 2; funext a
  refine (Z_bind ..).trans ?_
  rw [Z_apply x ψ, ← Multiset.sum_map_mul_left]
  congr 2; funext b
  exact character_tensor_eq_mul hW x a.1 b.1 a.2 b.2 t g
omit hW in
lemma dual_val (a : IrrF x) : ((locOf x).dual a).1.1 = fun g => a.1.1 g⁻¹ := mk0_val (isIrr_dual a.1)
omit hW in
lemma BoundedIrreducibleWeilCharacter.not_mem {k P} (a : BoundedIrreducibleWeilCharacter k P) {g} (h : g ∉ WW k P) : a.1 g = 0 :=
  let ⟨_, _, h'⟩ := a.isB (b := False); h'.not_mem h
lemma Z_dual (φ : Par x) (t g) : Z x (dualP φ) t g = Z x φ t g⁻¹ := by
  rw [Z_apply, Z_apply]
  refine congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))
  show ((locOf x).dual a.1).1.1 g * nrm x.k x.P (-a.2 : ℝ) g * _ = a.1.1.1 g⁻¹ * _ * _
  rw [dual_val]
  by_cases h : g ∈ x.W
  · rw [nrm_inv hW x _ h, Complex.ofReal_neg]; rfl
  · simp only [BoundedIrreducibleWeilCharacter.not_mem _ (mt (inv_mem_iff.1) h), zero_mul]
lemma nrm_ne (z g) : nrm x.k x.P z g ≠ 0 := fun e => q_ne hW x (Complex.cpow_eq_zero_iff _ _ |>.1 e).1
lemma nrm_nat (m : ℕ) (z g) : nrm x.k x.P (m * z) g = nrm x.k x.P z g ^ m := by
  rw [nrm, nrm, ← Complex.cpow_nat_mul]; congr 1; ring
def tau (g : G) : ℂˣ := Units.mk0 _ (nrm_ne hW x (1 / 2) g)
lemma seg_eq (j : ℕ) (s : ℂ) (g) : seg x j s g = nrm x.k x.P s g * sg j (tau hW x g) := by
  have e : (((tau hW x g)⁻¹ : ℂˣ) : ℂ) = nrm x.k x.P (-(1 / 2)) g := by
    rw [Units.val_inv_eq_inv_val]
    refine inv_eq_of_mul_eq_one_right ?_
    exact (congrFun (nrm_add hW x (1 / 2) (-(1 / 2))) g).symm.trans (by simp)
  rw [seg, sg, Finset.sum_apply, Finset.mul_sum, e]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [tau, Units.val_mk0, ← nrm_nat hW, ← nrm_nat hW, ← Pi.mul_apply, ← Pi.mul_apply, ← nrm_add hW,
    ← nrm_add hW, Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  congr 1; ring
lemma parameterCharacter_eq_invariant (φ : Par x) (g) : chP x φ g = Z x φ (tau hW x g) g := by
  rw [chP, multiset_map_sum_apply₃, Z_apply]
  congr 2; funext a
  rw [Pi.mul_apply, seg_eq hW, TwistedIrreducibleInvariant, Pi.mul_apply, mul_assoc]
lemma Z_sup (φ : Par x) (t g) : Z x (sup φ) t g = Z x φ (tau hW x g) g := by
  rw [← parameterCharacter_eq_invariant, chP, multiset_map_sum_apply₃]
  refine (Z_bind ..).trans ?_
  congr 2; funext a
  rw [Z_apply, Pi.mul_apply, seg, Finset.sum_apply, Finset.mul_sum]
  refine congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun i _ => ?_))
  show a.1.1.1 g * nrm x.k x.P (a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - i) : ℝ) g * sg 0 t = _
  rw [symPowTrace_zero, mul_one]; congr 2; push_cast; ring
omit hW in
lemma dim_val (a : IrrF x) : ((locOf x).dim a : ℂ) = a.1.1 1 * (a.2 + 1) := by
  obtain ⟨n, -, h⟩ := a.1.isB (b := False)
  show ((⌊(a.1.1 1).re⌋₊ * (a.2 + 1) : ℕ) : ℂ) = _
  rw [h.one]; simp
lemma Z_dim (φ : Par x) : (parameterDim φ : ℂ) = Z x φ 1 1 := by
  rw [Z_apply, parameterDim, Nat.cast_multiset_sum]
  refine congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))
  refine (dim_val x a.1).trans ?_
  simp [TwistedIrreducibleInvariant, symPowTrace_one, nrm, deg_one hW]
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory
variable {n : ℕ}

lemma IsSmoothCharacterBounded.isIrr {k P θ} (h : IsSmoothCharacterBounded True k P 1 θ) : IsIrr k P θ :=
  let ⟨ρ, h1, h2, h3⟩ := h; ⟨1, ρ, h1, irred_one ρ, h2 trivial, h3⟩
lemma IsUnramifiedIrreducible.isB {k P} {a : BoundedIrreducibleWeilCharacter k P} (h : IsUnramifiedIrreducible a) : IsSmoothCharacterBounded True k P 1 a.1 := by
  obtain ⟨n, -, h'⟩ := a.isB (b := True)
  have : (n : ℂ) = 1 := h'.one.symm.trans (h 1 (one_mem _))
  exact (Nat.cast_eq_one.1 this) ▸ h'
lemma IsSmoothCharacterBounded.hom {k P θ} (h : IsSmoothCharacterBounded True k P 1 θ) : ∃ χ : WW k P →* ℂ, (∀ g, ‖χ g‖ = 1) ∧ θ = subgroupExtendByZero₃ χ := by
  obtain ⟨ρ, h1, h2, rfl⟩ := h
  obtain ⟨C, hC⟩ := h2 trivial
  refine ⟨Matrix.detMonoidHom.comp ρ, norm_one_of_bdd _ C fun g => by simpa using hC g 0 0, ?_⟩
  unfold ch; congr 1; funext g; simp [Matrix.trace]
lemma trivialIrreducibleWeilCharacter_apply {k P g} (h : g ∈ WW k P) : (trivialIrreducibleWeilCharacter k P).1 g = 1 :=
  subgroupExtendByZero_of_mem₂ (fun _ : WW k P => (1 : ℂ)) h
lemma map_pair_inj {α : Type} (r : ℝ) {M M' : Multiset α}
    (h : M.map (fun c => (c, r)) = M'.map fun c => (c, r)) : M = M' :=
  Multiset.map_injective (fun _ _ e => congrArg Prod.fst e) h

variable (hW : T.Weil) (x : Pt)
include hW
lemma IsUnramifiedIrreducible.norm {a : BoundedIrreducibleWeilCharacter x.k x.P} (h : IsUnramifiedIrreducible a) : ‖a.1 (Phi x.k x.P)‖ = 1 := by
  obtain ⟨χ, h1, h2⟩ := h.isB.hom
  rw [h2, subgroupExtendByZero_of_mem₂ _ (hW.phi x).1, h1]
lemma IsUnramifiedIrreducible.val {a : BoundedIrreducibleWeilCharacter x.k x.P} (h : IsUnramifiedIrreducible a) {g} (hg : g ∈ x.W) :
    a.1 g = a.1 (Phi x.k x.P) ^ (-deg x.k x.P g) := by
  obtain ⟨χ, h1, h2⟩ := h.isB.hom
  have hΦ := (hW.phi x).1
  have hσ : Phi x.k x.P ^ deg x.k x.P g * g ∈ LocalInertiaGroup x.k x.P :=
    (hW.ker x _ (mul_mem (zpow_mem hΦ _) hg)).1.1 (by
      rw [hW.mul x _ (zpow_mem hΦ _) _ hg, weil_deg_zpow₃ hW x hΦ, (hW.phi x).2.1]; simp)
  have e := h _ hσ
  rw [h2] at e ⊢
  have e2 : χ ((⟨_, hΦ⟩ : x.W) ^ deg x.k x.P g * ⟨g, hg⟩) = 1 := (subgroupExtendByZero_coe _ _).symm.trans e
  rw [map_mul, map_zpow' _ fun y => eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)] at e2
  rw [subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ hΦ, zpow_neg]
  exact eq_inv_of_mul_eq_one_right e2
lemma zi_one_mul_z (t g) (φ : Par x) : TwistedIrreducibleInvariant x ((locOf x).one, 0) t g * Z x φ t g = Z x φ t g := by
  by_cases h : g ∈ x.W
  · show (trivialIrreducibleWeilCharacter x.k x.P).1 g * nrm x.k x.P (0 : ℝ) g * sg 0 t * _ = _
    simp [trivialIrreducibleWeilCharacter_apply h]
  · simp [Z_apply, TwistedIrreducibleInvariant, BoundedIrreducibleWeilCharacter.not_mem _ h]

lemma frobenius_reciprocity_boundedConstituents {a b c : BoundedIrreducibleWeilCharacter x.k x.P} (h : c ∈ boundedConstituents x.k x.P (a.1 * b.1)) :
    b ∈ boundedConstituents x.k x.P ((fun g => a.1 g⁻¹) * c.1) := by
  obtain ⟨n, N, t, ρ, h1, h2, h3, h4⟩ := a.fin hW
  obtain ⟨n', N', t', ρ', h1', h2', h3', h4'⟩ := b.fin hW
  obtain ⟨L, l1, l2, l3, l4⟩ := exists_normal_gal_le_gal h1 h1'
  have := gal_fi l1
  let U := (Gal L).subgroupOf x.W
  have hα : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions ℂ U) (trc ρ) := ⟨n, ρ, coef_leftInvariantFunctions_iff.2 fun u hu => h2 u (l3 hu), h3, rfl⟩
  have hβ : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions ℂ U) (trc ρ') := ⟨n', ρ', coef_leftInvariantFunctions_iff.2 fun u hu => h2' u (l4 hu), h3', rfl⟩
  have key : ∀ (M : Multiset (x.W → ℂ)) (s : ℝ), (∀ m ∈ M, IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions ℂ U) m) →
      (boundedConstituents x.k x.P (subgroupExtendByZero₃ M.sum * nrm x.k x.P (s * Complex.I))).map (·.1) =
        M.map fun m => subgroupExtendByZero₃ m * nrm x.k x.P (s * Complex.I) := fun M s hM => by
    obtain ⟨M', e⟩ := exists_multiset_map_eq₂ (fun a : BoundedIrreducibleWeilCharacter x.k x.P => a.1)
      (M.map fun m => subgroupExtendByZero₃ m * nrm x.k x.P (s * Complex.I)) fun b hb => by
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hb
        obtain ⟨n, σ, k1, k2, rfl⟩ := hM m hm
        rw [coef_leftInvariantFunctions_iff] at k1
        exact ⟨⟨_, isIrr_tw hW ⟨_, n, σ, ⟨L, l1, fun g _ hg => k1 g hg⟩, k2, bdd_fin U k1, rfl⟩
          (by simp)⟩, rfl⟩
    rw [boundedConstituents_eq_of_sum_eq hW (M := M'), e]
    rw [e, Multiset.sum_map_mul_right, subgroupExtendByZero_sum]
  obtain ⟨_, c1⟩ := hα.ch
  obtain ⟨_, c2⟩ := hβ.ch
  obtain ⟨M, m1, m2, -⟩ := (c1.mul c2).dec
  have e1 : a.1 * b.1 = subgroupExtendByZero₃ M.sum * nrm x.k x.P ((t + t' : ℝ) * Complex.I) := by
    rw [h4, h4', m2, subgroupExtendByZero_mul, Complex.ofReal_add, add_mul, nrm_add hW]; exact mul_mul_mul_comm ..
  obtain ⟨m, hm, e2⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (key M _ m1).le
    (Multiset.mem_map_of_mem (·.1) (e1 ▸ h)))
  obtain ⟨_, c3⟩ := hα.dual_fin.ch
  obtain ⟨_, c4⟩ := (m1 m hm).ch
  obtain ⟨M', m1', m2', -⟩ := (c3.mul c4).dec
  have e3 : (fun g => a.1 g⁻¹) * c.1 = subgroupExtendByZero₃ M'.sum * nrm x.k x.P (t' * Complex.I) := by
    rw [← e2, h4, m2', subgroupExtendByZero_mul, subgroupExtendByZero_inv]
    funext g
    by_cases hg : g ∈ x.W
    · have := congrFun (nrm_add hW x (-(t * Complex.I)) ((t + t' : ℝ) * Complex.I)) g
      rw [show -(t * Complex.I) + (t + t' : ℝ) * Complex.I = t' * Complex.I by push_cast; ring] at this
      simp only [Pi.mul_apply, nrm_inv hW x _ hg, this]
      exact mul_mul_mul_comm ..
    · simp [subgroupExtendByZero_of_not_mem _ hg]
  obtain ⟨b', hb, e4⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (key M' t' m1').ge
    (Multiset.mem_map_of_mem _ (frob_fin hα hβ m1 m1' hm m2 m2')))
  rw [e3, show b = b' from Subtype.ext (h4'.trans e4.symm)]; exact hb

lemma tensor_unramified {a b : IrrF x} (ha : (locOf x).unr a) (hb : (locOf x).unr b) : ∃ c, (locOf x).ten a b = {c} ∧
    (locOf x).unr c ∧ (locOf x).ev c = (locOf x).ev a * (locOf x).ev b := by
  let c : BoundedIrreducibleWeilCharacter x.k x.P := ⟨_, (ha.2.isB.mul hb.2.isB).isIrr⟩
  refine ⟨(c, 0), ?_, ⟨rfl, fun g hg => ?_⟩, rfl⟩
  · show (boundedConstituents x.k x.P (a.1.1 * b.1.1)).bind _ = _
    rw [boundedConstituents_eq_of_sum_eq hW (M := {c}) (by simp [c]), ha.1, hb.1]; simp
  · show a.1.1 g * b.1.1 g = 1
    rw [ha.2 g hg, hb.2 g hg, mul_one]

theorem laws_fin (hE : T.EpsLoc) : (locOf x).Laws where
  tensorComm₂ φ ψ := Z_inj hW x (by funext t g; rw [z_tenP hW, z_tenP hW, mul_comm])
  tensorAssoc₂ φ ψ χ := Z_inj hW x (by funext t g; simp only [z_tenP hW, mul_assoc])
  oneTensor a := map_pair_inj (0 + 0) (Z_inj hW x (by
    funext t g
    refine (character_tensor_eq_mul hW x _ _ 0 0 t g).trans ?_
    rw [Multiset.map_singleton, zero_add, ← Z_single x (a, 0)]; exact zi_one_mul_z hW x t g _))
  dimTensor a b := by
    have h1 := (Z_dim hW x _).trans (character_tensor_eq_mul hW x a b 0 0 1 1)
    have h2 := Z_dim hW x {(a, 0)}
    have h3 := Z_dim hW x {(b, 0)}
    rw [Z_single] at h2 h3
    rw [← h2, ← h3, ← Nat.cast_mul, Nat.cast_inj] at h1
    simpa [parameterDim] using h1
  dim_one := by
    have := dim_val x (locOf x).one
    rw [show (locOf x).one.1.1 1 = 1 from trivialIrreducibleWeilCharacter_apply (one_mem _)] at this
    exact_mod_cast this.trans (show _ = (1 : ℂ) by simp [locOf])
  dual_one := Prod.ext (Subtype.ext ((dual_val x _).trans (subgroupExtendByZero_inv fun _ => 1).symm)) rfl
  dual_dual a := Prod.ext (Subtype.ext (by rw [dual_val, dual_val]; simp)) rfl
  dim_dual a := Nat.cast_injective (R := ℂ) (by rw [dim_val, dim_val, dual_val]; simp only [inv_one]; rfl)
  dual_tensor₂ a b := map_pair_inj (0 + 0) (Z_inj hW x (by
    funext t g
    have h1 := (Z_dual hW x _ t g).trans (character_tensor_eq_mul hW x a b 0 0 t g⁻¹)
    have h2 := Z_dual hW x {(a, 0)} t g
    have h3 := Z_dual hW x {(b, 0)} t g
    rw [Z_single] at h2 h3
    rw [← h2, ← h3] at h1
    refine Eq.trans ?_ (character_tensor_eq_mul hW x _ _ 0 0 t g).symm
    rw [← Z_single, ← Z_single]
    simp only [dualP, Multiset.map_map, Function.comp_def, Multiset.map_singleton, add_zero, neg_zero] at h1 ⊢
    exact h1))
  frob a b c h := by
    obtain ⟨c₀, h1, h2⟩ := Multiset.mem_bind.1 h
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 h2
    rw [Multiset.mem_range] at hi
    refine Multiset.mem_bind.2 ⟨b.1, ?_, Multiset.mem_map.2 ⟨a.2 - i, Multiset.mem_range.2 ?_, ?_⟩⟩
    · rw [dual_val]; exact frobenius_reciprocity_boundedConstituents hW x h1
    · show _ < min a.2 (a.2 + b.2 - 2 * i) + 1; omega
    · refine Prod.ext rfl ?_
      show a.2 + (a.2 + b.2 - 2 * i) - 2 * (a.2 - i) = b.2; omega
  len_pos a := Nat.le_add_left _ _
  len_le a := by
    obtain ⟨n, h0, h⟩ := a.1.isB (b := False)
    show a.2 + 1 ≤ ⌊(a.1.1 1).re⌋₊ * (a.2 + 1)
    rw [h.one]; simpa using Nat.succ_le_of_lt h0
  length_cuspidalPart _ := rfl
  cuspidalPart_eq_self a h := Prod.ext rfl (by have : a.2 + 1 = 1 := h; show 0 = a.2; omega)
  supTensor φ ψ := Z_inj hW x (by funext t g; simp only [z_tenP hW, Z_sup hW])
  sup_dual φ := Z_inj hW x (by
    funext t g
    simp only [Z_dual hW, Z_sup hW]
    by_cases hg : g ∈ x.W
    · have : tau hW x g⁻¹ = (tau hW x g)⁻¹ := eq_inv_of_mul_eq_one_left (Units.ext (by
        have := map_mul (weilNormHom hW x (1 / 2)) ⟨g, hg⟩⁻¹ ⟨g, hg⟩
        rw [inv_mul_cancel, map_one] at this
        exact this.symm))
      have e : ∀ j t, sg j t⁻¹ = sg j t := fun j t => by
        rw [sg, sg, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [inv_inv, mul_comm, show j + 1 - 1 - i = j - i by omega, show j - (j - i) = i by omega]
      simp only [this, Z_apply, TwistedIrreducibleInvariant, e]
    · simp [Z_apply, TwistedIrreducibleInvariant, BoundedIrreducibleWeilCharacter.not_mem _ (mt inv_mem_iff.1 hg)])
  L_diff a := by
    by_cases h : IsUnramifiedIrreducible a.1
    · have e : (locOf x).Linv a = fun s => 1 - a.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 : ℂ) / 2)) :=
        funext fun s => if_pos h
      rw [e]
      refine ⟨fun s => (((differentiableAt_id.add_const _).neg.const_cpow
        (.inl (q_ne hW x))).const_mul _).const_sub _, 1 - a.2 / 2, fun e => ?_⟩
      have := congrArg norm (sub_eq_zero.1 e)
      simp only [sub_add_cancel, norm_one, norm_mul, h.norm hW x, one_mul, Complex.cpow_neg_one, norm_inv,
        Complex.norm_natCast, eq_comm (a := (1 : ℝ)), inv_eq_one, Nat.cast_eq_one] at this
      exact (hW.phi x).2.2.1.ne' this
    · have e : (locOf x).Linv a = fun s => 1 := funext fun s => if_neg h
      rw [e]; exact ⟨differentiable_const _, 0, one_ne_zero⟩
  eps_diff a := by
    obtain ⟨c, A, h1, h2, h3⟩ := hE.shape x a
    have hA : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
    rw [funext h3]
    exact ⟨fun s => (differentiableAt_id.const_cpow (.inl hA)).const_mul _,
      fun s => mul_ne_zero h1 fun e => hA ((Complex.cpow_eq_zero_iff _ _).1 e).1⟩
  gam := hE.gam x
  unr_dim a h := ⟨Nat.cast_injective (R := ℂ) (by rw [dim_val, h.2 1 (one_mem _), h.1]; simp),
    h.2.norm hW x⟩
  unramifiedTensor₂ _ _ := tensor_unramified hW x
  unr_dual a h := by
    refine ⟨⟨h.1, fun g hg => by rw [dual_val]; exact h.2 _ (inv_mem hg)⟩, ?_⟩
    show ((locOf x).dual a).1.1 _ = (a.1.1 _)⁻¹
    rw [dual_val]; beta_reduce
    rw [h.2.val hW x (inv_mem (hW.phi x).1), weil_deg_inv₂ hW x (hW.phi x).1, (hW.phi x).2.1]; simp

theorem localShape_world (hE : T.EpsLoc) (R : Rest) : AutomorphicComparison.LocalFactorShape (world R) where
  fin K v a := by
    have hq : (SymmetricPowerDeduction.qv v : ℂ) = (pt K v).q := congrArg _ (hW.phi (pt K v)).2.2.2.symm
    by_cases h : IsUnramifiedIrreducible a.1
    · refine ⟨{a.1.1 (Phi (pt K v).k (pt K v).P) * ((pt K v).q : ℂ) ^ (-((a.2 : ℂ) / 2))}, fun α hα => ?_, fun s => ?_⟩
      · have h1 := (hW.phi (pt K v)).2.2.1
        rw [Multiset.mem_singleton.1 hα, norm_mul, h.norm hW, one_mul,
          Complex.norm_natCast_cpow_of_pos (by omega)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h1.le) (by simp; positivity)
      · refine (if_pos h).trans ?_
        rw [hq, neg_add, Complex.cpow_add _ _ (q_ne hW _)]; simp; ring
    · exact ⟨0, by simp, fun s => if_neg h⟩
  unr K v a h s := by
    refine (if_pos h.2).trans ?_
    rw [h.1, show (SymmetricPowerDeduction.qv v : ℂ) = (pt K v).q from congrArg _ (hW.phi (pt K v)).2.2.2.symm]
    simp; left; rfl
  eps K v a := by
    rcases v with v | v
    · obtain ⟨c, A, -, h2, h3⟩ := hE.shape (pt K v) a
      exact ⟨c, A, h2, h3⟩
    · exact ⟨realEpsilon a 0, 1, one_pos, fun s => by rcases a with a | a <;> simp [world, loc, locR, realEpsilon]⟩
end WeilDeligneTheory
end
end
section
open scoped Matrix Classical Pointwise NumberField
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneTheory

lemma tenP_comm_of_ten_comm {l : Loc} (h : ∀ a b, l.ten a b = l.ten b a) (φ ψ : l.Par) : tenP φ ψ = tenP ψ φ := by
  unfold tenP; rw [Multiset.bind_bind]; simp only [h, add_comm]
lemma tenP_assoc_of_ten_assoc {l : Loc} (h : ∀ a b c, (l.ten a b).bind (l.ten · c) = (l.ten b c).bind (l.ten a ·))
    (φ ψ χ : l.Par) : tenP (tenP φ ψ) χ = tenP φ (tenP ψ χ) := by
  simp only [tenP, Multiset.bind_assoc, Multiset.bind_map]
  refine Multiset.bind_congr fun a _ => Multiset.bind_congr fun b _ => ?_
  rw [Multiset.bind_bind]
  refine Multiset.bind_congr fun c _ => ?_
  rw [← Multiset.map_bind, ← Multiset.map_bind, h, add_assoc]
lemma sup_triv {l : Loc} (h : ∀ a, l.len a = 1) (h' : ∀ a, l.cu a = a) (φ : l.Par) : sup φ = φ := by
  simp [sup, h, h']; exact (Multiset.bind_singleton φ id).trans (Multiset.map_id _)

def DiscreteParameterInt (m : ℤ) (t : ℝ) : Multiset RI := RI.D m.natAbs t
lemma dz_neg_eq (m t) : DiscreteParameterInt (-m) t = DiscreteParameterInt m t := by simp [DiscreteParameterInt]
lemma D_pos (k : ℕ+) (t) : RI.D k t = {.inr (k, t)} := dif_pos k.pos
lemma real_tensor_inr_inr (a b : ℕ+ × ℝ) : RI.realWeilTensorDecomposition (.inr a) (.inr b) =
    DiscreteParameterInt ((a.1 : ℕ) + (b.1 : ℕ)) (a.2 + b.2) + DiscreteParameterInt ((a.1 : ℕ) - (b.1 : ℕ)) (a.2 + b.2) := rfl
lemma real_tensor_comm (a b : RI) : a.realWeilTensorDecomposition b = b.realWeilTensorDecomposition a := by
  rcases a with a | a <;> rcases b with b | b
  · simp [RI.realWeilTensorDecomposition, add_comm, Bool.xor_comm]
  · simp [RI.realWeilTensorDecomposition, add_comm]
  · simp [RI.realWeilTensorDecomposition, add_comm]
  · rw [real_tensor_inr_inr, real_tensor_inr_inr, ← dz_neg_eq (_ - _), neg_sub, add_comm a.2, add_comm ((a.1 : ℕ) : ℤ)]
lemma dz_bind_ten_inl (m t) (c : Bool × ℝ) : (DiscreteParameterInt m t).bind (RI.realWeilTensorDecomposition · (.inl c)) = DiscreteParameterInt m (t + c.2) := by
  unfold DiscreteParameterInt RI.D
  split_ifs
  · simp [RI.realWeilTensorDecomposition]
  · rcases c with ⟨_ | _, c⟩
    · simp [RI.realWeilTensorDecomposition]
    · simp [RI.realWeilTensorDecomposition]; exact Multiset.cons_swap _ _ 0
lemma dz_bind_ten_inr (m t) (c : ℕ+ × ℝ) : (DiscreteParameterInt m t).bind (RI.realWeilTensorDecomposition · (.inr c)) =
    DiscreteParameterInt (m + (c.1 : ℕ)) (t + c.2) + DiscreteParameterInt (m - (c.1 : ℕ)) (t + c.2) := by
  have key : ∀ k : ℕ, (DiscreteParameterInt k t).bind (RI.realWeilTensorDecomposition · (.inr c)) =
      DiscreteParameterInt (k + (c.1 : ℕ)) (t + c.2) + DiscreteParameterInt (k - (c.1 : ℕ)) (t + c.2) := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [DiscreteParameterInt, D_pos, RI.realWeilTensorDecomposition]; simp [RI.D, RI.realWeilTensorDecomposition]
    · rw [show DiscreteParameterInt k t = {.inr (⟨k, hk⟩, t)} from D_pos ⟨k, hk⟩ t, Multiset.singleton_bind, real_tensor_inr_inr]; rfl
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · exact key k
  · rw [dz_neg_eq, key, add_comm, ← dz_neg_eq (_ - _), ← dz_neg_eq (k + _)]; congr 2 <;> ring
lemma real_tensor_assoc (a b c : RI) : (a.realWeilTensorDecomposition b).bind (RI.realWeilTensorDecomposition · c) = (b.realWeilTensorDecomposition c).bind (a.realWeilTensorDecomposition ·) := by
  simp only [real_tensor_comm a]
  rw [real_tensor_comm b a]
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · simp [RI.realWeilTensorDecomposition, add_comm, add_left_comm, Bool.xor_comm, Bool.xor_left_comm]
  · simp [RI.realWeilTensorDecomposition, add_comm, add_left_comm]
  · simp [RI.realWeilTensorDecomposition, add_comm, add_left_comm]
  · rw [real_tensor_inr_inr, Multiset.add_bind, dz_bind_ten_inl, dz_bind_ten_inl]; simp [RI.realWeilTensorDecomposition, DiscreteParameterInt, add_comm, add_left_comm]; rfl
  · simp [RI.realWeilTensorDecomposition, add_comm, add_left_comm]
  · rw [RI.realWeilTensorDecomposition, RI.realWeilTensorDecomposition, Multiset.singleton_bind, Multiset.singleton_bind, real_tensor_comm]
    simp only [real_tensor_inr_inr, add_comm, add_left_comm]
  · rw [real_tensor_inr_inr, Multiset.add_bind, dz_bind_ten_inl, dz_bind_ten_inl, RI.realWeilTensorDecomposition, Multiset.singleton_bind, real_tensor_comm]
    simp only [real_tensor_inr_inr, add_assoc]
  · simp only [real_tensor_inr_inr, Multiset.add_bind, dz_bind_ten_inr]
    generalize ((a.1 : ℕ) : ℤ) = x, ((b.1 : ℕ) : ℤ) = y, ((c.1 : ℕ) : ℤ) = z
    rw [show b.2 + c.2 + a.2 = a.2 + b.2 + c.2 by ring, show y + z + x = x + y + z by ring,
      show y + z - x = -(x - y - z) by ring, show y - z + x = x + y - z by ring,
      show y - z - x = -(x - y + z) by ring, dz_neg_eq, dz_neg_eq]
    abel
lemma D_dim (k t) : ((RI.D k t).map RI.dim).sum = 2 := by
  unfold RI.D; split_ifs <;> simp [RI.dim]
lemma D_dual (k t) : (RI.D k t).map RI.dual = RI.D k (-t) := by
  unfold RI.D; split_ifs <;> simp [RI.dual]
lemma mem_D {k t} {c : RI} : c ∈ RI.D k t ↔
    (∃ e, k = 0 ∧ c = .inl (e, t)) ∨ ∃ j : ℕ+, k = j ∧ c = .inr (j, t) := by
  unfold RI.D; split_ifs with h
  · rw [Multiset.mem_singleton]
    refine ⟨fun e => .inr ⟨⟨k, h⟩, rfl, e⟩, ?_⟩
    rintro (⟨_, e, _⟩ | ⟨j, rfl, rfl⟩)
    · omega
    · rfl
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    refine ⟨fun e => .inl (e.elim (⟨_, by omega, ·⟩) (⟨_, by omega, ·⟩)), ?_⟩
    rintro (⟨_ | _, -, e⟩ | ⟨j, rfl, rfl⟩)
    exacts [.inl e, .inr e, absurd j.pos h]
lemma real_tensor_frobenius_reciprocity (a b c : RI) (h : c ∈ a.realWeilTensorDecomposition b) : b ∈ a.dual.realWeilTensorDecomposition c := by
  rcases a with ⟨e, t⟩ | ⟨k, t⟩ <;> rcases b with ⟨e', t'⟩ | ⟨k', t'⟩
  · rw [Multiset.mem_singleton.1 h]; simp [RI.realWeilTensorDecomposition, RI.dual]
  · rw [Multiset.mem_singleton.1 h]; simp [RI.realWeilTensorDecomposition, RI.dual]
  · rw [Multiset.mem_singleton.1 h]; simp [RI.realWeilTensorDecomposition, RI.dual, mem_D]
  · have := k.pos
    have := k'.pos
    rcases Multiset.mem_add.1 h with h | h <;> rcases mem_D.1 h with ⟨e, h2, rfl⟩ | ⟨j, h2, rfl⟩ <;>
      dsimp only at h2
    · omega
    · simp [RI.realWeilTensorDecomposition, RI.dual, mem_D]; omega
    · simp [RI.realWeilTensorDecomposition, RI.dual]; exact PNat.eq (by omega)
    · simp [RI.realWeilTensorDecomposition, RI.dual, mem_D]; omega

theorem laws_real : locR.Laws where
  tensorComm₂ := tenP_comm_of_ten_comm real_tensor_comm
  tensorAssoc₂ := tenP_assoc_of_ten_assoc real_tensor_assoc
  oneTensor a := by rcases a with a | a <;> simp [locR, RI.realWeilTensorDecomposition]
  dimTensor a b := by
    rcases a with a | a <;> rcases b with b | b <;> simp [locR, RI.realWeilTensorDecomposition, D_dim] <;> rfl
  dim_one := rfl
  dual_one := by simp [locR, RI.dual]
  dual_dual a := by rcases a with a | a <;> simp [locR, RI.dual]
  dim_dual a := by rcases a with a | a <;> rfl
  dual_tensor₂ a b := by
    rcases a with a | a <;> rcases b with b | b <;> simp [locR, RI.realWeilTensorDecomposition, D_dual] <;>
      simp [RI.dual, RI.realWeilTensorDecomposition, add_comm]
  frob := real_tensor_frobenius_reciprocity
  len_pos _ := le_rfl
  len_le a := by rcases a with a | a <;> simp [locR, RI.dim]
  length_cuspidalPart _ := rfl
  cuspidalPart_eq_self _ _ := rfl
  supTensor φ ψ := by simp only [sup_triv (l := locR) (fun _ => rfl) fun _ => rfl]
  sup_dual φ := by simp only [sup_triv (l := locR) (fun _ => rfl) fun _ => rfl]
  L_diff a := by
    rcases a with a | a
    · refine ⟨Complex.differentiable_Gammaℝ_inv.comp (f := fun s => s + a.2 * Complex.I + a.1.toNat)
        (by fun_prop), 1, inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)⟩
      simp; positivity
    · refine ⟨Complex.differentiable_Gammaℂ_inv.comp
        (f := fun s => s + a.2 * Complex.I + ((a.1 : ℕ) : ℂ) / 2) (by fun_prop), 1, inv_ne_zero ?_⟩
      rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
      refine mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_) (Complex.Gammaℝ_ne_zero_of_re_pos ?_) <;>
        simp <;> positivity
  eps_diff a := by
    rcases a with a | a <;> exact ⟨differentiable_const _, fun _ => pow_ne_zero _ Complex.I_ne_zero⟩
  gam φ s := by simp only [sup_triv (l := locR) (fun _ => rfl) fun _ => rfl]
  unr_dim _ h := h.elim
  unramifiedTensor₂ _ _ h := h.elim
  unr_dual _ h := h.elim
end WeilDeligneTheory
end
end
