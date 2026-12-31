import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.FreeIndexP.WreathProduct

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.FreeIndexP
open AbsoluteGrothendieck.SecondMomentDistributions Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable {U U' : Subgroup F} {P : Type} [Group P]

lemma mem_iff_toAdd_character_eq_zero (e : U →* Multiplicative (ZMod p)) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (g : U) : (g : F) ∈ U' ↔ Multiplicative.toAdd (e g) = 0 := by
  rw [hmem]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Multiplicative.toAdd.injective (by rw [h]; rfl)

lemma toAdd_character_pow_eq_natCast (e : U →* Multiplicative (ZMod p)) (a : U) (ha : e a = Multiplicative.ofAdd 1)
    (n : ℕ) : Multiplicative.toAdd (e (a ^ n)) = (n : ZMod p) := by
  rw [map_pow e, ha, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]

lemma toAdd_char_pow_mul_mul_pow_inv (e : U →* Multiplicative (ZMod p)) (a : U) (ha : e a = Multiplicative.ofAdd 1)
    (g : U) (n m : ℕ) :
    Multiplicative.toAdd (e (a ^ n * g * (a ^ m)⁻¹)) = (n : ZMod p) + Multiplicative.toAdd (e g) - m := by
  rw [map_mul e, map_mul e, map_inv e, toAdd_mul, toAdd_mul, toAdd_inv,
    toAdd_character_pow_eq_natCast e a ha, toAdd_character_pow_eq_natCast e a ha, sub_eq_add_neg]

lemma schreierElement_mem (e : U →* Multiplicative (ZMod p)) (a : U) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (ha : e a = Multiplicative.ofAdd 1) (g : U) (j : ZMod p) :
    ((a ^ j.val * g * (a ^ (j + Multiplicative.toAdd (e g)).val)⁻¹ : U) : F) ∈ U' := by
  rw [mem_iff_toAdd_character_eq_zero e hmem, toAdd_char_pow_mul_mul_pow_inv e a ha, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]

lemma monoidHom_mk_eq_of_coe_eq (t : U' →* P) {x : F} (hx : x ∈ U') {y : U'} (h : x = y) : t ⟨x, hx⟩ = t y := by
  obtain ⟨y, hy⟩ := y
  subst h
  rfl

lemma schreierElement_mul (e : U →* Multiplicative (ZMod p)) (a g h : U) (j : ZMod p) :
    a ^ j.val * (g * h) * (a ^ (j + Multiplicative.toAdd (e (g * h))).val)⁻¹ =
      (a ^ j.val * g * (a ^ (j + Multiplicative.toAdd (e g)).val)⁻¹) *
      (a ^ (j + Multiplicative.toAdd (e g)).val * h *
        (a ^ (j + Multiplicative.toAdd (e g) + Multiplicative.toAdd (e h)).val)⁻¹) := by
  rw [map_mul e, toAdd_mul, ← add_assoc]
  simp only [mul_assoc, inv_mul_cancel_left]

def extendByOne₂ (t : U' →* P) (g : U) : P := by
  classical
  exact if h : (g : F) ∈ U' then t ⟨g, h⟩ else 1

lemma extendByOne_of_mem (t : U' →* P) (g : U) (h : (g : F) ∈ U') : extendByOne₂ t g = t ⟨g, h⟩ := by
  unfold extendByOne₂
  rw [dif_pos h]

lemma extendByOne_of_not_mem (t : U' →* P) (g : U) (h : (g : F) ∉ U') : extendByOne₂ t g = 1 := by
  unfold extendByOne₂
  rw [dif_neg h]

lemma isLocallyConstant_extendByOne (e : U →* Multiplicative (ZMod p)) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (t : U' →* P) (ht : IsLocallyConstant t) (he : IsLocallyConstant e) :
    IsLocallyConstant (extendByOne₂ (U := U) t) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hK := (IsLocallyConstant.iff_eventually_eq _).1 he x
  by_cases hx : (x : F) ∈ U'
  · have h1 := (IsLocallyConstant.iff_eventually_eq _).1 ht ⟨x, hx⟩
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h1
    have h2 : ∀ᶠ y : U in 𝓝 x, ∀ w : U', (w : F) = (y : F) → t w = t ⟨x, hx⟩ := by
      rw [Topology.IsInducing.subtypeVal.nhds_eq_comap x]
      exact h1.comap _
    filter_upwards [hK, h2] with y hy hy2
    have hyU : (y : F) ∈ U' := (hmem y).2 (hy.trans ((hmem x).1 hx))
    rw [extendByOne_of_mem t y hyU, extendByOne_of_mem t x hx]
    exact hy2 _ rfl
  · filter_upwards [hK] with y hy
    have hyU : (y : F) ∉ U' := fun h => hx ((hmem x).2 (hy.symm.trans ((hmem y).1 h)))
    rw [extendByOne_of_not_mem t y hyU, extendByOne_of_not_mem t x hx]

def cyclicWreathInducedFun (e : U →* Multiplicative (ZMod p)) (a : U) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (ha : e a = Multiplicative.ofAdd 1) (t : U' →* P) (g : U) : cyclicWreath p P :=
  ((fun j => t ⟨_, schreierElement_mem e a hmem ha g j⟩), Multiplicative.toAdd (e g))

def cyclicWreathInducedHom (e : U →* Multiplicative (ZMod p)) (a : U) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (ha : e a = Multiplicative.ofAdd 1) (t : U' →* P) : U →* cyclicWreath p P where
  toFun := cyclicWreathInducedFun e a hmem ha t
  map_one' := cyclicWreath_ext (fun j => by
      show t ⟨_, schreierElement_mem e a hmem ha 1 j⟩ = 1
      exact (monoidHom_mk_eq_of_coe_eq t _ (by simp)).trans (map_one t)) (by
      show Multiplicative.toAdd (e 1) = 0
      rw [map_one]; rfl)
  map_mul' g h := cyclicWreath_ext (fun j => by
      show t ⟨_, schreierElement_mem e a hmem ha (g * h) j⟩ =
        t ⟨_, schreierElement_mem e a hmem ha g j⟩ *
          t ⟨_, schreierElement_mem e a hmem ha h (j + Multiplicative.toAdd (e g))⟩
      rw [← map_mul]
      exact monoidHom_mk_eq_of_coe_eq t _ (congrArg Subtype.val (schreierElement_mul e a g h j))) (by
      show Multiplicative.toAdd (e (g * h)) = Multiplicative.toAdd (e g) + Multiplicative.toAdd (e h)
      rw [map_mul e, toAdd_mul])

lemma Ind_fst (e : U →* Multiplicative (ZMod p)) (a : U) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (ha : e a = Multiplicative.ofAdd 1) (t : U' →* P) (g : U) (j : ZMod p) :
    (cyclicWreathInducedHom e a hmem ha t g).1 j = t ⟨_, schreierElement_mem e a hmem ha g j⟩ := rfl

lemma Ind_snd (e : U →* Multiplicative (ZMod p)) (a : U) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (ha : e a = Multiplicative.ofAdd 1) (t : U' →* P) (g : U) :
    (cyclicWreathInducedHom e a hmem ha t g).2 = Multiplicative.toAdd (e g) := rfl

lemma Ind_fst_th (e : U →* Multiplicative (ZMod p)) (a : U) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (ha : e a = Multiplicative.ofAdd 1) (t : U' →* P) (g : U) (j : ZMod p) :
    (cyclicWreathInducedHom e a hmem ha t g).1 j =
      extendByOne₂ t (a ^ j.val * g * (a ^ (j + Multiplicative.toAdd (e g)).val)⁻¹) := by
  rw [Ind_fst, extendByOne_of_mem t _ (schreierElement_mem e a hmem ha g j)]

lemma isLocallyConstant_cyclicWreathInducedHom (e : U →* Multiplicative (ZMod p)) (a : U) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (ha : e a = Multiplicative.ofAdd 1) (t : U' →* P) (ht : IsLocallyConstant t)
    (he : IsLocallyConstant e) : IsLocallyConstant (cyclicWreathInducedHom e a hmem ha t) := by
  have hθ := isLocallyConstant_extendByOne e hmem t ht he
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hK := (IsLocallyConstant.iff_eventually_eq _).1 he x
  have hj : ∀ j : ZMod p, ∀ᶠ y in 𝓝 x,
      extendByOne₂ t (a ^ j.val * y * (a ^ (j + Multiplicative.toAdd (e x)).val)⁻¹) =
      extendByOne₂ t (a ^ j.val * x * (a ^ (j + Multiplicative.toAdd (e x)).val)⁻¹) := fun j =>
    (IsLocallyConstant.iff_eventually_eq _).1 (IsLocallyConstant.comp_continuous hθ
      (show Continuous (fun y : U => a ^ j.val * y * (a ^ (j + Multiplicative.toAdd (e x)).val)⁻¹)
        from (continuous_const.mul continuous_id).mul continuous_const)) x
  filter_upwards [hK, Filter.eventually_all.2 hj] with y hy hy2
  refine cyclicWreath_ext (fun j => ?_) ?_
  · rw [Ind_fst_th, Ind_fst_th, hy]
    exact hy2 j
  · rw [Ind_snd, Ind_snd, hy]

lemma cyclicWreathInducedHom_fst_zero (e : U →* Multiplicative (ZMod p)) (a : U) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (ha : e a = Multiplicative.ofAdd 1) (hle : U' ≤ U) (t : U' →* P) (w : U') :
    (cyclicWreathInducedHom e a hmem ha t ⟨w, hle w.2⟩).1 0 = t w := by
  have hw : Multiplicative.toAdd (e ⟨w, hle w.2⟩) = 0 := (mem_iff_toAdd_character_eq_zero e hmem _).1 w.2
  rw [Ind_fst]
  apply monoidHom_mk_eq_of_coe_eq
  rw [hw, add_zero, ZMod.val_zero, pow_zero, one_mul, inv_one, mul_one]

def cyclicWreathRestriction (e : U →* Multiplicative (ZMod p)) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (hle : U' ≤ U) (T : U →* cyclicWreath p P) (hT : ∀ g, (T g).2 = Multiplicative.toAdd (e g)) :
    U' →* P where
  toFun w := (T ⟨w, hle w.2⟩).1 0
  map_one' := by
    show (T 1).1 0 = 1
    rw [map_one]; rfl
  map_mul' v w := by
    show (T (⟨v, hle v.2⟩ * ⟨w, hle w.2⟩)).1 0 = _
    rw [map_mul, cyclicWreath_mul_fst, hT, (mem_iff_toAdd_character_eq_zero e hmem ⟨v, hle v.2⟩).1 v.2, zero_add]

lemma isLocallyConstant_cyclicWreathRestriction (e : U →* Multiplicative (ZMod p)) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1)
    (hle : U' ≤ U) (T : U →* cyclicWreath p P) (hT : ∀ g, (T g).2 = Multiplicative.toAdd (e g))
    (hTl : IsLocallyConstant T) : IsLocallyConstant (cyclicWreathRestriction e hmem hle T hT) :=
  (IsLocallyConstant.comp_continuous hTl (continuous_subtype_val.subtype_mk _)).comp
    (fun z : cyclicWreath p P => z.1 0)

lemma ne_neg_one (k : ℕ) (hk : k + 1 < p) : (k : ZMod p) ≠ -1 := by
  intro h
  have h0 : ((k + 1 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_succ, h, neg_add_cancel]
  have := ZMod.val_natCast_of_lt hk
  rw [h0, ZMod.val_zero] at this
  omega

lemma zmod_val_add_one_of_ne_neg_one (j : ZMod p) (hj : j ≠ -1) : (j + 1).val = j.val + 1 := by
  have e1 : j + 1 = ((j.val + 1 : ℕ) : ZMod p) := by rw [Nat.cast_succ, ZMod.natCast_zmod_val]
  have hlt := ZMod.val_lt j
  have h2 : j.val + 1 < p := by
    rcases Nat.lt_or_ge (j.val + 1) p with h | h
    · exact h
    · exfalso
      apply hj
      have h3 : j.val + 1 = p := by omega
      rw [h3, ZMod.natCast_self] at e1
      exact eq_neg_of_add_eq_zero_left e1
  rw [e1, ZMod.val_natCast_of_lt h2]

lemma schreierElement_self_eq_one (e : U →* Multiplicative (ZMod p)) (a : U) (ha : e a = Multiplicative.ofAdd 1)
    (j : ZMod p) (hj : j ≠ -1) :
    a ^ j.val * a * (a ^ (j + Multiplicative.toAdd (e a)).val)⁻¹ = 1 := by
  rw [ha, toAdd_ofAdd, zmod_val_add_one_of_ne_neg_one j hj, pow_succ, mul_inv_cancel]

lemma cyclicWreath_hom_pow_fst (e : U →* Multiplicative (ZMod p)) (a : U) (ha : e a = Multiplicative.ofAdd 1)
    (T : U →* cyclicWreath p P) (hT : ∀ g, (T g).2 = Multiplicative.toAdd (e g))
    (h1 : ∀ k : ℕ, k + 1 < p → (T a).1 k = 1) : ∀ k : ℕ, k < p → (T (a ^ k)).1 0 = 1
  | 0, _ => by rw [pow_zero, map_one]; rfl
  | k + 1, hk => by
    rw [pow_succ, map_mul, cyclicWreath_mul_fst, cyclicWreath_hom_pow_fst e a ha T hT h1 k (by omega), hT, toAdd_character_pow_eq_natCast e a ha,
      one_mul, zero_add]
    exact h1 k hk

theorem freeP_indexP_kernel_of_generator {h : ℕ} (x : Fin h → U) (hx : FreeSys p U h x) (e : U →* Multiplicative (ZMod p))
    (he : IsLocallyConstant e) (hmem : ∀ g : U, (g : F) ∈ U' ↔ e g = 1) (hle : U' ≤ U)
    (i0 : Fin h) (ha : e (x i0) = Multiplicative.ofAdd 1) : IsFreeProP p U' := by
  classical
  let ι := {q : Fin h × ZMod p // q.1 ≠ i0 ∨ q.2 = -1}
  let y : ι → U' := fun q => ⟨_, schreierElement_mem e (x i0) hmem ha (x q.1.1) q.1.2⟩
  suffices H : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : ι → P,
      ∃! t : U' →* P, IsLocallyConstant t ∧ ∀ q, t (y q) = α q by
    let σ := Fintype.equivFin ι
    refine ⟨Fintype.card ι, fun i => y (σ.symm i), fun P _ _ hP α => ?_⟩
    obtain ⟨t, ⟨htl, hty⟩, hu⟩ := H P hP (fun q => α (σ q))
    refine ⟨t, ⟨htl, fun i => by simpa using hty (σ.symm i)⟩, fun t' ht' => ?_⟩
    exact hu t' ⟨ht'.1, fun q => by simpa using ht'.2 (σ q)⟩
  intro P _ _ hP α
  have hEq : ∀ t1 t2 : U' →* P, IsLocallyConstant t1 → IsLocallyConstant t2 →
      (∀ q, t1 (y q) = t2 (y q)) → t1 = t2 := by
    intro t1 t2 h1 h2 h12
    have hIx : ∀ i, cyclicWreathInducedHom e (x i0) hmem ha t1 (x i) = cyclicWreathInducedHom e (x i0) hmem ha t2 (x i) := by
      intro i
      refine cyclicWreath_ext (fun j => ?_) rfl
      rw [Ind_fst, Ind_fst]
      by_cases hq : i ≠ i0 ∨ j = -1
      · exact h12 ⟨(i, j), hq⟩
      · push Not at hq
        obtain ⟨hi, hj⟩ := hq
        have hz : ((x i0 ^ j.val * x i * (x i0 ^ (j + Multiplicative.toAdd (e (x i))).val)⁻¹ : U) : F)
            = ((1 : U') : F) := by
          rw [hi, schreierElement_self_eq_one e (x i0) ha j hj]; rfl
        rw [monoidHom_mk_eq_of_coe_eq t1 _ hz, monoidHom_mk_eq_of_coe_eq t2 _ hz, map_one, map_one]
    have hI : cyclicWreathInducedHom e (x i0) hmem ha t1 = cyclicWreathInducedHom e (x i0) hmem ha t2 :=
      (hx (cyclicWreath p P) (isPGroup_cyclicWreath hP) (fun i => cyclicWreathInducedHom e (x i0) hmem ha t1 (x i))).unique
        ⟨isLocallyConstant_cyclicWreathInducedHom e (x i0) hmem ha t1 h1 he, fun i => rfl⟩
        ⟨isLocallyConstant_cyclicWreathInducedHom e (x i0) hmem ha t2 h2 he, fun i => (hIx i).symm⟩
    ext w
    rw [← cyclicWreathInducedHom_fst_zero e (x i0) hmem ha hle t1 w, ← cyclicWreathInducedHom_fst_zero e (x i0) hmem ha hle t2 w, hI]
  let β : Fin h → ZMod p → P := fun i j => if hq : i ≠ i0 ∨ j = -1 then α ⟨(i, j), hq⟩ else 1
  let γ : Fin h → cyclicWreath p P := fun i => (β i, Multiplicative.toAdd (e (x i)))
  obtain ⟨T, ⟨hTl, hTx⟩, -⟩ := hx (cyclicWreath p P) (isPGroup_cyclicWreath hP) γ
  have hT2 : ∀ g, (T g).2 = Multiplicative.toAdd (e g) := by
    have h3 : cyclicWreathSnd.comp T = e :=
      (hx (Multiplicative (ZMod p)) isPGroup_Z (fun i => e (x i))).unique
        ⟨by rw [MonoidHom.coe_comp]; exact hTl.comp _, fun i => by
          show Multiplicative.ofAdd (T (x i)).2 = e (x i)
          rw [hTx]; rfl⟩ ⟨he, fun i => rfl⟩
    intro g
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h3 g)
  have hpow : ∀ k : ℕ, k < p → (T (x i0 ^ k)).1 0 = 1 :=
    cyclicWreath_hom_pow_fst e (x i0) ha T hT2 (fun k hk => by
      rw [hTx]
      show β i0 (k : ZMod p) = 1
      simp [β, ne_neg_one k hk])
  obtain ⟨t, htl, hty⟩ : ∃ t : U' →* P, IsLocallyConstant t ∧ ∀ q, t (y q) = α q := by
    refine ⟨cyclicWreathRestriction e hmem hle T hT2, isLocallyConstant_cyclicWreathRestriction e hmem hle T hT2 hTl, fun q => ?_⟩
    obtain ⟨⟨i, j⟩, hq⟩ := q
    have hzm : Multiplicative.toAdd
        (e (x i0 ^ j.val * x i * (x i0 ^ (j + Multiplicative.toAdd (e (x i))).val)⁻¹)) = 0 :=
      (mem_iff_toAdd_character_eq_zero e hmem _).1 (schreierElement_mem e (x i0) hmem ha (x i) j)
    have key : T (x i0 ^ j.val * x i * (x i0 ^ (j + Multiplicative.toAdd (e (x i))).val)⁻¹) *
        T (x i0 ^ (j + Multiplicative.toAdd (e (x i))).val) = T (x i0 ^ j.val) * T (x i) := by
      rw [← map_mul, ← map_mul, inv_mul_cancel_right]
    have k1 := congrArg (fun w : cyclicWreath p P => w.1 0) key
    simp only [cyclicWreath_mul_fst] at k1
    rw [hT2, hzm, zero_add, hpow _ (ZMod.val_lt _), mul_one, hT2, toAdd_character_pow_eq_natCast e (x i0) ha,
      ZMod.natCast_zmod_val, zero_add, hpow _ (ZMod.val_lt _), one_mul, hTx] at k1
    show (T (x i0 ^ j.val * x i * (x i0 ^ (j + Multiplicative.toAdd (e (x i))).val)⁻¹)).1 0 = _
    rw [k1]
    show β i j = _
    simp only [β, dif_pos hq]
  exact ⟨t, ⟨htl, hty⟩, fun t' ht' => hEq t' t ht'.1 htl (fun q => (ht'.2 q).trans (hty q).symm)⟩

theorem freeIndexPStep_holds : AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.FreeStep_Cut p := by
  intro F _ _ _ _ _ _ U U' _ hIdx hfree
  obtain ⟨hle, ch, hchl, hchs, hchm⟩ := hIdx
  obtain ⟨h, x, hx⟩ := hfree
  have hex : ∃ i0, ch (x i0) ≠ 1 := by
    by_contra hc
    push Not at hc
    have h1 : ch = 1 := (hx (Multiplicative (ZMod p)) isPGroup_Z (fun _ => 1)).unique
      ⟨hchl, hc⟩ ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
    obtain ⟨g, hg⟩ := hchs (Multiplicative.ofAdd 1)
    rw [h1, MonoidHom.one_apply] at hg
    have h2 := congrArg Multiplicative.toAdd hg
    rw [toAdd_one, toAdd_ofAdd] at h2
    exact zero_ne_one h2
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨c, hcdef⟩ : ∃ c, c = Multiplicative.toAdd (ch (x i0)) := ⟨_, rfl⟩
  have hc : c ≠ 0 := by
    rintro rfl
    apply hi0
    rw [← ofAdd_toAdd (ch (x i0)), ← hcdef]
    rfl
  let e : U →* Multiplicative (ZMod p) := (powMonoidHom (c⁻¹).val).comp ch
  have he_apply : ∀ g, Multiplicative.toAdd (e g) = c⁻¹ * Multiplicative.toAdd (ch g) := by
    intro g
    show Multiplicative.toAdd (ch g ^ (c⁻¹).val) = _
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  refine freeP_indexP_kernel_of_generator x hx e (hchl.comp _) (fun g => ?_) hle i0 ?_
  · rw [hchm g]
    constructor
    · intro h1
      apply Multiplicative.toAdd.injective
      rw [he_apply, h1, toAdd_one, mul_zero]
    · intro h1
      have h2 := congrArg Multiplicative.toAdd h1
      rw [he_apply, toAdd_one] at h2
      have h3 : Multiplicative.toAdd (ch g) = 0 := (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hc)
      apply Multiplicative.toAdd.injective
      rw [h3]; rfl
  · apply Multiplicative.toAdd.injective
    rw [he_apply, toAdd_ofAdd, ← hcdef, inv_mul_cancel₀ hc]

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.FreeIndexP
