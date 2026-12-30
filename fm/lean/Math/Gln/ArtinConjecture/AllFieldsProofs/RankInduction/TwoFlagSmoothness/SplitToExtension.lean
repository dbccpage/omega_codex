import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagSmoothness.ExchangedCondition
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ExchangeFrameAlgebra
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open scoped Classical
variable {n : ℕ} {R : Type} [CommRing R] {c m : ℕ}

theorem cont_div [IsNoetherianRing R] {T : Type} [TopologicalSpace T] {u : R} (hu : ∀ x, u * x = 0 → x = 0) {x : T → R}
    (h : IsCont R fun g => u * x g) : IsCont R x := by
  obtain ⟨N, -, -, hN⟩ := h
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (M := R) (Ring.jacobson R) (Ideal.span {u})
  refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun a g => ?_⟩
  filter_upwards [hN (a + k) g] with g' hg
  have h1 : u * x g' - u * x g ∈ Ring.jacobson R ^ (a + k) • (⊤ : Submodule R R) ⊓ Ideal.span {u} :=
    ⟨Submodule.smul_mono le_rfl le_top hg, Ideal.mem_span_singleton.2 ⟨x g' - x g, by ring⟩⟩
  rw [hk _ (by omega), Nat.add_sub_cancel] at h1
  have h2 := Submodule.smul_mono le_rfl (inf_le_right (b := Ideal.span {u})) h1
  rw [Ideal.smul_eq_mul, mul_comm, Ideal.mem_span_singleton_mul] at h2
  obtain ⟨w, hw, e⟩ := h2
  have : x g' - x g = w := sub_eq_zero.1 (hu _ (by linear_combination -e))
  rw [this, Ideal.smul_eq_mul, Ideal.mul_top]; exact hw

def dl (c m : ℕ) (b : Bool) (y : Mat n R) : Mat n R :=
  .of fun i k => if InFrameInterval c m b i ∧ InFrameInterval c m (!b) k then y (exchangeIndexMap c m i) k - y i (exchangeIndexMap c m k) else 0

theorem eq_commutator_selection (h : c + 2 * m + 1 ≤ n) (b : Bool) {y : Mat n R} (s : ∀ b' i k, (InFrameInterval c m b' i ↔ ¬ InFrameInterval c m b' k) → y i k = 0) :
    dl c m b y = sel c m b * y - y * sel c m b := by
  ext i k
  rw [Matrix.sub_apply, selection_mul_apply_indexMap, mul_selection_apply_indexMap h, dl, Matrix.of_apply]
  by_cases a : InFrameInterval c m b i <;> by_cases a' : InFrameInterval c m (!b) k <;> simp only [a, a', if_true, if_false, and_self, and_false, false_and]
  · rw [s (!b) _ _ (by rw [in_exchangeIndexMap_iff h, Bool.not_not]; simp [a, a']), sub_zero]
  · rw [s b _ _ (by rw [in_exchangeIndexMap_iff h]; simp [a, a']), sub_zero]
  · simp

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W : Set (WildPrime F)}

def er (Z : WildPrime F → Set ℕ) (P : Loc F n R) : Loc F n R :=
  { P with c := fun v g => ⟨.of fun i k => if Across (Z v) i k then 0 else (P.c v g).y i k, (P.c v g).e⟩ }
theorem map_eraseEntries {R' : Type} [CommRing R'] (f : R →+* R') (Z : WildPrime F → Set ℕ) (P : Loc F n R) : (er Z P).map f = er Z (P.map f) := by
  refine Loc.ext rfl rfl rfl (funext fun v => funext fun g => El.ext ?_ rfl)
  ext i k
  simp [er, apply_ite f]
theorem er_co_eq_or_eq_zero (Z : WildPrime F → Set ℕ) (P : Loc F n R) (a : LCo F n) : (er Z P).co a = P.co a ∨
    (er Z P).co a = 0 ∧ ∃ (v : WildPrime F) (g : Dec v.1) (i k : Fin (n + 1)), a = .c v g (.y i k) ∧ Across (Z v) i k := by
  rcases a with a | j | ⟨v, g, ⟨i, k⟩ | j⟩
  · exact .inl rfl
  · exact .inl rfl
  · by_cases hik : Across (Z v) i k
    · have : i ≠ k := fun e => FlaggedLoci.across_ne hik (congrArg _ e)
      exact .inr ⟨by simp [er, Loc.co, ElementCoordinate.val, hik, this], v, g, i, k, rfl, hik⟩
    · exact .inl (by simp [er, Loc.co, ElementCoordinate.val, hik])
  · exact .inl rfl

def addX (P : Loc F n R) (X : ∀ v : WildPrime F, Dec v.1 → Mat n R) : Loc F n R :=
  { P with c := fun v g => ⟨(P.c v g).y + X v g, (P.c v g).e⟩ }

def intervalBoundary (c m : ℕ) (W : Set (WildPrime F)) (v : WildPrime F) : Set ℕ := {j | v ∈ W ∧ j = c + m}

variable {O : Type} [CommRing O] [IsScal p O]

theorem map_erase (Z : WildPrime F → Set ℕ) : (uL O F n).map (erase O n Z) = er Z (uL O F n) := Loc.map_hom (P := er Z (uL O F n)) fun a => by
  rcases er_co_eq_or_eq_zero Z (uL O F n) a with e | ⟨e, -⟩
  · rw [e]; exact universalLocal_coord_mem_maximalIdeal a
  · rw [e]; exact zero_mem _

section
variable [Algebra O R] (h : c + 2 * m + 1 ≤ n) {𝔠 : Cond F} (ht : ∀ v ∈ W, v ∉ 𝔠.tie)
  (hc : ∀ v ∈ W, ∀ j ∈ 𝔠.cut v, j < c ∨ c + 2 * m < j) (hb : ∀ v ∈ W, ∀ j, j + 1 = c ∨ j = c + 2 * m + 1 → j ∈ 𝔠.cut v)
  {ζ : R} {P : Loc F n R} (hP : IsLoc P)
  (hE : ∀ r, Cond.Eqn O { 𝔠 with cut := 𝔠.cut ⊔ intervalBoundary c m W } P r → r = 0) (hu : ∀ x, xU c m ζ P.t * x = 0 → x = 0)
  {X : ∀ v : WildPrime F, Dec v.1 → Mat n R}
  (hX : ∀ v g i k, xU c m ζ P.t * X v g i k = if v ∈ W then dl c m (up v.1) (P.c v g).y i k else 0)

include hu hX in
theorem X_supp {v g i k} (ne : X v g i k ≠ 0) : v ∈ W ∧ InFrameInterval c m (up v.1) i ∧ InFrameInterval c m (!up v.1) k := by
  by_contra a
  refine ne (hu _ ?_)
  rw [hX]
  split_ifs with hv
  · rw [dl, Matrix.of_apply, if_neg fun e => a ⟨hv, e⟩]
  · rfl

include hb hE in
theorem split_zero {v : WildPrime F} (hv : v ∈ W) (g) (b' : Bool) (i k : Fin (n + 1)) (a : InFrameInterval c m b' i ↔ ¬ InFrameInterval c m b' k) : (P.c v g).y i k = 0 := by
  refine hE _ (.cut v g i k ?_)
  have m0 : c + m ∈ (𝔠.cut ⊔ intervalBoundary c m W) v := .inr ⟨hv, rfl⟩
  have m1 : c + 2 * m + 1 ∈ (𝔠.cut ⊔ intervalBoundary c m W) v := .inl (hb v hv _ (.inr rfl))
  by_cases q0 : (i.1 ≤ c + m ↔ c + m < k.1)
  · exact ⟨_, m0, q0⟩
  by_cases q1 : (i.1 ≤ c + 2 * m + 1 ↔ c + 2 * m + 1 < k.1)
  · exact ⟨_, m1, q1⟩
  have c0 : 0 < c := by cases b' <;> simp only [in_t, in_f] at a <;> omega
  exact ⟨c - 1, .inl (hb v hv _ (.inl (by omega))), by cases b' <;> simp only [in_t, in_f] at a <;> omega⟩

include hu hX in
theorem X_out {v g i k} (o : Out (up v.1) i k ∨ i = k) : X v g i k = 0 := by_contra fun ne => by
  obtain ⟨-, a, a'⟩ := X_supp hu hX ne
  simp only [Fin.ext_iff] at o
  generalize up v.1 = b at *
  cases b <;> simp only [in_t, in_f, out_t, out_f, Bool.not_true, Bool.not_false] at * <;> omega

include h hb hE hu hX in
theorem X_mul {v g g'} (e : (P.c v (g * g')).y = (P.c v g).y * (P.c v g').y) :
    (P.c v (g * g')).y + X v (g * g') = ((P.c v g).y + X v g) * ((P.c v g').y + X v g') := by
  have XX : X v g * X v g' = 0 := by
    ext i k
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases z : X v g' a k = 0
    · simp [z]
    by_cases z' : X v g i a = 0
    · simp [z']
    exact absurd (X_supp hu hX z').2.2 (not_in_both (X_supp hu hX z).2.1)
  by_cases hv : v ∈ W
  · have D (g) : xU c m ζ P.t • X v g = sel c m (up v.1) * (P.c v g).y - (P.c v g).y * sel c m (up v.1) := by
      rw [← eq_commutator_selection h _ (split_zero hb hE hv g)]
      ext i k
      rw [Matrix.smul_apply, smul_eq_mul, hX, if_pos hv]
    have K : xU c m ζ P.t • (X v (g * g') - ((P.c v g).y * X v g' + X v g * (P.c v g').y)) = 0 := by
      rw [smul_sub, smul_add, ← Matrix.mul_smul, ← Matrix.smul_mul, D, D, D, e]; noncomm_ring
    have K' : X v (g * g') = (P.c v g).y * X v g' + X v g * (P.c v g').y := by
      rw [← sub_eq_zero]
      ext i k
      exact hu _ (congrFun₂ K i k)
    rw [K', e, add_mul, mul_add, mul_add, XX]; abel
  · have z (g) : X v g = 0 := by
      ext i k
      exact by_contra fun ne => hv (X_supp hu hX ne).1
    simp [z, e]

include h hb hP hE hu hX in
theorem isLoc_addX [IsNoetherianRing R] : IsLoc (addX P X) := by
  have tr (v g) : (P.c v g).y ∈ tri n R (up v.1) := fun i k o => hE _ (.tri v g i k o)
  have tr' (v g) : (P.c v g).y + X v g ∈ tri n R (up v.1) := add_mem (tr v g) fun i k o => X_out hu hX (.inl o)
  have dg (v g i) : ((P.c v g).y + X v g) i i = (P.c v g).y i i := by rw [Matrix.add_apply, X_out hu hX (.inr rfl), add_zero]
  have mn (v g j) : minor P.t j ((P.c v g).y + X v g) = minor P.t j (P.c v g).y := by
    simp only [minor_tri P.t (tr v g), minor_tri P.t (tr' v g), dg]
  refine ⟨hP.chr, fun v => ⟨?_, fun g g' => ?_, fun a => ?_⟩, fun v g hg => ⟨?_, fun j => ?_⟩⟩
  · have : X v 1 = 0 := by
      ext i k
      refine hu _ ?_
      rw [hX, (hP.comp v).one]
      split_ifs with hv
      · simp only [dl, Matrix.of_apply, El.one_y, Matrix.one_apply]
        split_ifs with a b1 b2 b2
        · simp
        · exact absurd (by rw [← b1, exchange_exchange_eq_self h]) b2
        · exact absurd (by rw [b2, exchange_exchange_eq_self h]) b1
        · simp
        · rfl
      · rfl
    simp only [addX, this, (hP.comp v).one, add_zero]
  · have e := (hP.comp v).mul g g'
    refine El.ext ?_ (funext fun j => ?_)
    · simp only [addX, groupMul_y_eq_algebraMul]
      rw [triangularAlgebraMul_eq_mul_of_triangular _ (tr' v g) (tr' v g')]
      exact X_mul h hb hE hu hX (by rw [e, groupMul_y_eq_algebraMul, triangularAlgebraMul_eq_mul_of_triangular _ (tr v g) (tr v g')])
    · simp only [addX, groupLaw₂, e, mn, defect_tri P.t (tr v g) (tr v g'), defect_tri P.t (tr' v g) (tr' v g')]
  · have cy (i k) : IsCont R fun g => (P.c v g).y i k := by
      simpa [ElementCoordinate.val] using ((hP.comp v).cont (.y i k)).add (IsCont.const ((1 : Mat n R) i k))
    rcases a with ⟨i, k⟩ | j
    · have cx : IsCont R fun g => X v g i k := cont_div hu (by
        simp only [hX, dl, Matrix.of_apply]
        split_ifs
        exacts [(cy _ _).sub (cy _ _), .const _, .const _])
      have := ((hP.comp v).cont (.y i k)).add cx
      convert this using 2
      simp only [addX, ElementCoordinate.val, Matrix.sub_apply, Matrix.add_apply]; ring
    · exact (hP.comp v).cont (.e j)
  · rw [← (hP.tors v g hg).1, Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff]
    simp only [addX]
    rw [charpoly_tri _ (tr v g), charpoly_tri _ (tr' v g)]
    simp only [dg]
  · rw [← (hP.tors v g hg).2 j]
    simp only [addX, El.a, mn]

include ht hc hE hu hX in
theorem eqn_addX (r) (e : 𝔠.Eqn O (addX P X) r) : r = 0 := by
  have z (v) (hv : v ∈ 𝔠.tie) (g i k) : X v g i k = 0 := by_contra fun ne => ht v (X_supp hu hX ne).1 hv
  cases e with
  | w => exact hE _ .w
  | tri v g i k o => simp only [addX, Matrix.add_apply, X_out hu hX (.inl o), add_zero]; exact hE _ (.tri v g i k o)
  | chr v g i => simp only [addX, Matrix.add_apply, X_out hu hX (.inr rfl), add_zero]; exact hE _ (.chr v g i)
  | tors v g j hg => exact hE _ (.tors v g j hg)
  | wt v g i k e hg => exact hE _ (.wt v g i k e hg)
  | zero j e => exact hE _ (.zero j e)
  | cut v g i k a =>
    have : X v g i k = 0 := by_contra fun ne => by
      obtain ⟨hv, a1, a2⟩ := X_supp hu hX ne
      obtain ⟨j, hj, e⟩ := a
      have := hc v hv j hj
      generalize up v.1 = b at *
      cases b <;> simp only [in_t, in_f, Bool.not_true, Bool.not_false] at * <;> omega
    simp only [addX, Matrix.add_apply, this, add_zero]
    obtain ⟨j, hj, e⟩ := a
    exact hE _ (.cut v g i k ⟨j, .inl hj, e⟩)
  | half v g i k hv a => simp only [addX, Matrix.add_apply, z v hv, add_zero]; exact hE _ (.half v g i k hv a)
  | tie v g i k hv => simp only [addX, Matrix.add_apply, z v hv, add_zero]; exact hE _ (.tie v g i k hv)
  | modp a e e' => exact hE _ (.modp a e e')

include h hb hE hu hX in
theorem rel_addX (r) (e : r ∈ relSet c m W ζ (addX P X)) : r = 0 := by
  obtain ⟨v, hv, g, i, k, a, a', rfl⟩ := e
  have b : InFrameInterval c m (!up v.1) (exchangeIndexMap c m k) := by rw [in_exchangeIndexMap_iff h, Bool.not_not]; exact a'
  have z1 : X v g i k = 0 := by_contra fun ne => not_in_both a' (X_supp hu hX ne).2.2
  have z2 : X v g (exchangeIndexMap c m i) (exchangeIndexMap c m k) = 0 := by_contra fun ne => not_in_both a ((in_exchangeIndexMap_iff h _ _).1 (X_supp hu hX ne).2.1)
  have z3 : (P.c v g).y i (exchangeIndexMap c m k) = 0 := split_zero hb hE hv g (up v.1) _ _ (by rw [in_exchangeIndexMap_iff h]; simp [a, not_in_both a'])
  have := hX v g i (exchangeIndexMap c m k)
  rw [if_pos hv, dl, Matrix.of_apply, if_pos ⟨a, b⟩, exchange_exchange_eq_self h] at this
  simp only [rel, addX, Matrix.add_apply, z1, z2, z3]
  linear_combination -this

include hE hu hX in
theorem er_midZ_addX_cancel : er (intervalBoundary c m W) (addX P X) = P := by
  refine Loc.ext rfl rfl rfl (funext fun v => funext fun g => El.ext ?_ rfl)
  ext i k
  simp only [er, addX, Matrix.of_apply, Matrix.add_apply]
  split_ifs with a
  · obtain ⟨j, hj, e⟩ := a
    exact (hE _ (.cut v g i k ⟨j, .inr hj, e⟩)).symm
  · rw [show X v g i k = 0 from by_contra fun ne => a ?_, add_zero]
    obtain ⟨hv, a1, a2⟩ := X_supp hu hX ne
    refine ⟨c + m, ⟨hv, rfl⟩, ?_⟩
    generalize up v.1 = b at *
    cases b <;> simp only [in_t, in_f, Bool.not_true, Bool.not_false] at * <;> omega
end

end ArtinAllFieldsProofs.ExchangeFrameAlgebra
