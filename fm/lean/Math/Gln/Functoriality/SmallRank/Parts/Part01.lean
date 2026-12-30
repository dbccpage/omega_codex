import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.RepresentationTheory.BrauerInduction.NilpotentSubgroups
section
open scoped Classical
noncomputable section
namespace CMBaseChange.BrauerQuasiElementary
variable {Γ : Type} [Group Γ]

lemma norm_aux {A P : Type} [CommGroup A] [Group P] [Fintype P] (act : P →* MulAut A)
    (l : A →* ℂˣ) (hl : ∀ x a, l (act x a) = l a) (c : A) :
    ∃ n, (∀ x, act x n = n) ∧ l n = l c ^ Fintype.card P := by
  refine ⟨∏ x : P, act x c, fun y => ?_, ?_⟩
  · rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft y) _ _ fun x => ?_
    simp [map_mul]
  · rw [map_prod]; simp [hl]

variable [Finite Γ]

lemma quasiElementary_core (h : WeilDeligneTheory.Br.IsAbelianByPGroup (⊤ : Subgroup Γ)) : ∃ (p m : ℕ) (C : Subgroup Γ), p.Prime ∧ ¬ p ∣ m ∧
    C.Normal ∧ (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) ∧ (∀ a ∈ C, a ^ m = 1) ∧
    ∀ g : Γ, ∃ k, g ^ p ^ k ∈ C := by
  obtain ⟨p, C0, hp, hc, hn, ht⟩ := h
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := C0)).ne' p hp.ne_one
  let C : Subgroup Γ :=
    { carrier := {x | ∃ y ∈ C0, y ^ p ^ a = x}
      one_mem' := ⟨1, one_mem _, one_pow _⟩
      mul_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
        exact ⟨y * z, mul_mem hy hz, (show Commute y z from hc _ hy _ hz).mul_pow _⟩
      inv_mem' := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨y⁻¹, inv_mem hy, inv_pow _ _⟩ }
  have hCC : C ≤ C0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact pow_mem hy _
  refine ⟨p, m, C, hp, hm, ⟨?_⟩, fun a ha b hb => hc _ (hCC ha) _ (hCC hb), ?_, fun g => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ g
    exact ⟨g * y * g⁻¹, hn g trivial y hy, conj_pow⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [← pow_mul, ← e]
    have := pow_card_eq_one' (x := (⟨y, hy⟩ : C0))
    exact congrArg Subtype.val this
  · obtain ⟨k, hk⟩ := ht g trivial
    exact ⟨k + a, g ^ p ^ k, hk, by rw [← pow_mul, ← pow_add]⟩

lemma sylow_supp {p : ℕ} [Fact p.Prime] (C : Subgroup Γ) [C.Normal] (hP : IsPGroup p (Γ ⧸ C))
    (P : Sylow p Γ) (g : Γ) : ∃ c ∈ C, ∃ u ∈ (P : Subgroup Γ), g = c * u := by
  have hs := QuotientGroup.mk'_surjective C
  let T : Subgroup (Γ ⧸ C) := (P : Subgroup Γ).map (QuotientGroup.mk' C)
  have hd : T.index ∣ (P : Subgroup Γ).index := P.index_map_dvd hs
  obtain ⟨n, hn⟩ := hP.index T
  have hT : T = ⊤ := by
    rw [← Subgroup.index_eq_one, hn]
    rcases n with _ | n
    · rfl
    · exact absurd ((dvd_pow_self p n.succ_ne_zero).trans (hn ▸ hd)) P.not_dvd_index
  obtain ⟨u, hu, e⟩ : (QuotientGroup.mk' C g) ∈ T := hT ▸ Subgroup.mem_top _
  refine ⟨g * u⁻¹, ?_, u, hu, by simp⟩
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, e, mul_inv_cancel]

lemma quasiElementary_structure (h : WeilDeligneTheory.Br.IsAbelianByPGroup (⊤ : Subgroup Γ)) : ∃ (C E : Subgroup Γ) (_ : C.Normal),
    (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) ∧ Group.IsNilpotent E ∧
    (∀ g : Γ, ∃ c ∈ C, ∃ e ∈ E, g = c * e) ∧
    ∀ l : C →* ℂˣ, (∀ (x : Γ) c, l (MulAut.conjNormal x c) = l c) → l ≠ 1 →
      ∃ z : C, l z ≠ 1 ∧ ∀ x : Γ, x⁻¹ * z * x ∈ E := by
  obtain ⟨p, m, C, hp, hm, hn, hc, ht, hk⟩ := quasiElementary_core h
  have := Fact.mk hp
  let P : Sylow p Γ := default
  have hpg : IsPGroup p (Γ ⧸ C) := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, e⟩ := hk g
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact e⟩
  have hd := sylow_supp C hpg P
  have hint : ∀ u ∈ C, u ∈ (P : Subgroup Γ) → u = 1 := fun u h1 h2 => by
    obtain ⟨k, e⟩ := P.isPGroup' ⟨u, h2⟩
    have e' : u ^ p ^ k = 1 := congrArg Subtype.val e
    have : orderOf u ∣ Nat.gcd (p ^ k) m :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one e') (orderOf_dvd_of_pow_eq_one (ht u h1))
    rw [((Nat.Prime.coprime_iff_not_dvd hp).2 hm).pow_left k, Nat.dvd_one] at this
    exact orderOf_eq_one_iff.1 this
  let E : Subgroup Γ := Subgroup.normalizer ((P : Subgroup Γ) : Set Γ)
  have hPE : (P : Subgroup Γ) ≤ E := Subgroup.le_normalizer
  have hcomm : ∀ z ∈ C, z ∈ E → ∀ u ∈ (P : Subgroup Γ), z * u = u * z := fun z h1 h2 u hu => by
    have a1 : z * u * z⁻¹ * u⁻¹ ∈ (P : Subgroup Γ) :=
      mul_mem ((Subgroup.mem_normalizer_iff.1 h2 u).1 hu) (inv_mem hu)
    have a2 : z * u * z⁻¹ * u⁻¹ ∈ C := by
      have := C.mul_mem h1 (hn.conj_mem _ (C.inv_mem h1) u)
      simpa [mul_assoc] using this
    have := hint _ a2 a1
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  have hnil : Group.IsNilpotent E := by
    have := hpg.isNilpotent
    refine Subgroup.isNilpotent_of_ker_le_center ((QuotientGroup.mk' C).comp E.subtype) ?_
    intro z hz
    have hzC : (z : Γ) ∈ C := (QuotientGroup.eq_one_iff _).1 hz
    refine Subgroup.mem_center_iff.2 fun e => Subtype.ext ?_
    obtain ⟨c, h1, u, h2, h3⟩ := hd e
    have hc' : Commute (z : Γ) c := hc _ hzC _ h1
    have hu' : Commute (z : Γ) u := hcomm _ hzC z.2 _ h2
    show (e : Γ) * z = z * e
    rw [h3]
    exact ((hc'.mul_right hu').eq).symm
  refine ⟨C, E, hn, hc, hnil, fun g => ?_, fun l hl h1 => ?_⟩
  · obtain ⟨c, h1, u, h2, h3⟩ := hd g
    exact ⟨c, h1, u, hPE h2, h3⟩
  obtain ⟨c, hlc⟩ : ∃ c, l c ≠ 1 := by
    by_contra hcon
    exact h1 (MonoidHom.ext fun a => by_contra fun e => hcon ⟨a, e⟩)
  have := Fintype.ofFinite (P : Subgroup Γ)
  let _ : CommGroup C := { mul_comm := fun a b => Subtype.ext (hc _ a.2 _ b.2) }
  let act : (P : Subgroup Γ) →* MulAut C := MulAut.conjNormal.comp (P : Subgroup Γ).subtype
  obtain ⟨z, hz, e⟩ := norm_aux act l (fun x a => hl x a) c
  have hzP : ∀ u ∈ (P : Subgroup Γ), Commute (z : Γ) u := fun u hu => by
    have : u * z * u⁻¹ = z := by simpa [act] using congrArg Subtype.val (hz ⟨u, hu⟩)
    exact (mul_inv_eq_iff_eq_mul.1 this).symm
  have hzE : (z : Γ) ∈ E := Subgroup.mem_normalizer_fintype fun h hh => by
    rw [(hzP h hh).eq, mul_inv_cancel_right]; exact hh
  refine ⟨z, fun h0 => hlc ?_, fun x => ?_⟩
  · obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 P.isPGroup'
    have e1 : l c ^ p ^ k = 1 := by
      rw [← hk, Nat.card_eq_fintype_card, ← e, h0]
    have e2 : l c ^ m = 1 := by
      rw [← map_pow, show c ^ m = 1 from Subtype.ext (ht _ c.2), map_one]
    have : orderOf (l c) ∣ Nat.gcd (p ^ k) m :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one e1) (orderOf_dvd_of_pow_eq_one e2)
    rw [((Nat.Prime.coprime_iff_not_dvd hp).2 hm).pow_left k, Nat.dvd_one] at this
    exact orderOf_eq_one_iff.1 this
  · obtain ⟨c', h1, u, h2, h3⟩ := hd x
    have hx : Commute (z : Γ) x := h3 ▸ (show Commute (z : Γ) c' from hc _ z.2 _ h1).mul_right (hzP u h2)
    rw [mul_assoc, hx.eq, inv_mul_cancel_left]; exact hzE

end CMBaseChange.BrauerQuasiElementary
end
end
section
open scoped Classical
open SymmetricPowerDeduction SymmetricPowerDeduction.GlobalParameters₂ MulAction WeilDeligneTheory.Br
noncomputable section
namespace CMBaseChange.BrauerQuasiElementary
attribute [local instance] WeilDeligneTheory.Br.act
variable {Γ : Type} [Group Γ]

abbrev NilpotentMonomialSpan (Γ : Type) [Group Γ] : AddSubgroup (Γ → ℂ) := MonomialCharacterSpan Γ fun H => Group.IsNilpotent H

section perm
variable {X : Type} [MulAction Γ X] {d : ℕ} (e : X ≃ Fin d)

def pm (g : Γ) : Matrix (Fin d) (Fin d) ℂ := fun i j => if g • e.symm j = e.symm i then 1 else 0

lemma permMatrix_mul_apply₄ (g : Γ) (M : Matrix (Fin d) (Fin d) ℂ) (i j) :
    (pm e g * M) i j = M (e (g⁻¹ • e.symm i)) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e (g⁻¹ • e.symm i))]
  · simp [pm]
  · intro k _ hk
    rw [pm, if_neg, zero_mul]
    intro h
    exact hk (by rw [← h]; simp)
  · simp

lemma mul_permMatrix_apply₄ (g : Γ) (M : Matrix (Fin d) (Fin d) ℂ) (i j) :
    (M * pm e g) i j = M i (e (g • e.symm j)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e (g • e.symm j))]
  · simp [pm]
  · intro k _ hk
    rw [pm, if_neg, mul_zero]
    intro h
    exact hk (by rw [h]; simp)
  · simp

lemma permMatrix_map_mul (a b : Γ) : pm e (a * b) = pm e a * pm e b := by
  ext i j
  rw [permMatrix_mul_apply₄]
  simp only [pm, mul_smul, Equiv.symm_apply_apply, smul_eq_iff_eq_inv_smul a]

lemma pm_eq_one_of_trivial_action (g : Γ) (h : ∀ x : X, g • x = x) : pm e g = 1 := by
  ext i j
  simp only [pm, h, Matrix.one_apply, e.symm.injective.eq_iff, eq_comm]

lemma sum_pm_column_eq_one (g : Γ) (j) : ∑ i, pm e g i j = 1 := by
  simp only [pm]
  rw [Finset.sum_eq_single (e (g • e.symm j))]
  · simp
  · intro i _ hi
    exact if_neg fun h => hi (by rw [h]; simp)
  · simp

lemma sum_pm_row_eq_one (g : Γ) (i) : ∑ j, pm e g i j = 1 := by
  simp only [pm]
  rw [Finset.sum_eq_single (e (g⁻¹ • e.symm i))]
  · simp
  · intro j _ hj
    exact if_neg fun h => hj (by rw [← h]; simp)
  · simp

lemma trace_permMatrix_eq_sum_fixed [Fintype X] (g : Γ) : (pm e g).trace = ∑ x : X, if g • x = x then 1 else 0 := by
  rw [Matrix.trace, ← e.sum_comp]
  simp [pm]

lemma tr_one (A : Subgroup Γ) [A.Normal] [Fintype A] [Nonempty X]
    (ht : ∀ x y : X, ∃ a ∈ A, a • x = y) (g : Γ) : (pm e g * pr A (pm e) 1).trace = 1 := by
  have hσ : ∀ a b : Γ, pm e (a * b) = pm e a * pm e b := permMatrix_map_mul e
  set M := pr A (pm e) 1 with hM
  have h1 : ∀ a ∈ A, pm e a * M = M := fun a ha => by
    have := mul_isotypicProjector hσ (1 : A →* ℂˣ) ⟨a, ha⟩
    exact (by simpa using this : pm e a * pr A (pm e) 1 = pr A (pm e) 1)
  have hfix : ∀ x : Γ, x • (1 : A →* ℂˣ) = 1 := fun x => by
    ext a; simp [act_apply]
  have h2 : ∀ a ∈ A, M * pm e a = M := fun a ha => by
    have := isotypicProjector_conj hσ (1 : A →* ℂˣ) a
    rw [hfix] at this
    exact this.symm.trans (h1 a ha)
  have hr : ∀ i i' j, M i j = M i' j := fun i i' j => by
    obtain ⟨a, ha, e1⟩ := ht (e.symm i) (e.symm i')
    have := congrFun (congrFun (h1 a ha) i') j
    rw [permMatrix_mul_apply₄, ← e1] at this
    simpa using this
  have hc : ∀ i j j', M i j = M i j' := fun i j j' => by
    obtain ⟨a, ha, e1⟩ := ht (e.symm j) (e.symm j')
    have := congrFun (congrFun (h2 a ha) i) j
    rw [mul_permMatrix_apply₄, e1] at this
    simpa using this.symm
  obtain ⟨x0⟩ := ‹Nonempty X›
  let j0 := e x0
  have hcard : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : ∑ i, M i j0 = 1 := by
    simp only [hM, pr, Matrix.smul_apply, Matrix.sum_apply, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp [sum_pm_column_eq_one, hcard]
  rw [Matrix.trace, ← hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun k _ => by rw [hc k i j0, hr k i j0], ← Finset.sum_mul, sum_pm_row_eq_one, one_mul]
end perm

lemma induced_mem_nilpotentMonomialSpan [Finite Γ] (H : Subgroup Γ) (F : Γ → ℂ) (h0 : ∀ g ∉ H, F g = 0)
    (h : (fun g : H => F g) ∈ NilpotentMonomialSpan H) : cs H F ∈ NilpotentMonomialSpan Γ := by
  have := Fintype.ofFinite Γ
  let Φ : (H → ℂ) →+ (Γ → ℂ) := AddMonoidHom.mk' (fun f => cs H (ex H f)) fun a b => by
    funext g
    simp only [cs, finsum_eq_sum_of_fintype, Pi.add_apply, ← Finset.sum_add_distrib, ex]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have h1 : NilpotentMonomialSpan H ≤ (NilpotentMonomialSpan Γ).comap Φ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨K, χ, hK, rfl⟩
    obtain ⟨χ', e⟩ := ind_trans H K χ
    exact AddSubgroup.subset_closure ⟨_, χ',
      @Group.nilpotent_of_mulEquiv _ _ _ _ hK (K.equivMapOfInjective H.subtype H.subtype_injective), e⟩)
  have : F = ex H fun g : H => F g := funext fun g => by
    by_cases hg : g ∈ H <;> simp [ex, hg, h0]
  rw [this]; exact h1 h

lemma twist [Finite Γ] (t : Γ →* ℂˣ) {f : Γ → ℂ} (h : f ∈ NilpotentMonomialSpan Γ) :
    (fun g => (t g : ℂ) * f g) ∈ NilpotentMonomialSpan Γ := by
  let Φ : (Γ → ℂ) →+ (Γ → ℂ) := AddMonoidHom.mk' (fun f g => (t g : ℂ) * f g) fun a b => by
    funext g; simp [mul_add]
  have h1 : NilpotentMonomialSpan Γ ≤ (NilpotentMonomialSpan Γ).comap Φ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨K, χ, hK, rfl⟩
    refine AddSubgroup.subset_closure ⟨K, χ * t.comp K.subtype, hK, funext fun g => ?_⟩
    have := Fintype.ofFinite (Γ ⧸ K)
    show (t g : ℂ) * indChar K χ g = _
    rw [indChar_eq, indChar_eq, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.out⁻¹ * g * x.out ∈ K
    · have e : t (x.out⁻¹ * g * x.out) = t g := by
        rw [map_mul, map_mul, map_inv, mul_comm (t x.out)⁻¹, inv_mul_cancel_right]
      simp only [extendCharacterByZero, dif_pos hx, MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
        Units.val_mul, e]
      ring
    · simp [extendCharacterByZero, dif_neg hx])
  exact h1 h

lemma mon_le [Finite Γ] (hB : ∀ K : Subgroup Γ, (fun _ => 1 : K → ℂ) ∈ NilpotentMonomialSpan K) : Mon Γ ≤ NilpotentMonomialSpan Γ :=
  (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨K, χ, -, rfl⟩
    have h1 := twist χ (hB K)
    have e : indChar K χ = cs K (extendCharacterByZero K χ) := funext (indChar_eq K χ)
    show _ ∈ NilpotentMonomialSpan Γ
    rw [e]
    refine induced_mem_nilpotentMonomialSpan K _ (fun g hg => dif_neg hg) ?_
    convert h1 using 1
    funext g
    simp [extendCharacterByZero])

lemma clifford_trace_sub_mem_nilpotentMonomialSpan [Finite Γ] {d : ℕ} (A : Subgroup Γ) [A.Normal] [Fintype A]
    (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (σ : Γ → Matrix (Fin d) (Fin d) ℂ) (hσ : ∀ a b, σ (a * b) = σ a * σ b)
    (hz : ∀ l : A →* ℂˣ, stabilizer Γ l = ⊤ → l ≠ 1 → pr A σ l = 0)
    (ih : ∀ S : Subgroup Γ, S ≠ ⊤ → ∀ (τ : S → Matrix (Fin d) (Fin d) ℂ),
      (∀ a b, τ (a * b) = τ a * τ b) → (fun g => (τ g).trace) ∈ NilpotentMonomialSpan S) :
    (fun g => (σ g).trace - (σ g * pr A σ 1).trace) ∈ NilpotentMonomialSpan Γ := by
  obtain ⟨hf, hs⟩ := finsum_isotypicProjector (σ := σ) hc
  have := Fintype.ofFinite (A →* ℂˣ)
  have hm : ∀ l : A →* ℂˣ, ∀ a, ∀ b ∈ stabilizer Γ l,
      σ (a * b) * pr A σ l = σ a * pr A σ l * (σ b * pr A σ l) := fun l a b hb => by
    have := isotypicProjector_conj hσ l b
    rw [mem_stabilizer_iff.1 hb] at this
    rw [mul_assoc, ← mul_assoc (pr A σ l), ← this, mul_assoc, isotypicProjector_mul_isotypicProjector hσ, if_pos rfl, hσ, mul_assoc]
  have hfix : ∀ x : Γ, x • (1 : A →* ℂˣ) = 1 := fun x => by
    ext a; simp [act_apply]
  let t : (A →* ℂˣ) → Γ → ℂ := fun l g => if l = 1 then 0 else (σ g * pr A σ l).trace
  have key := orbit_mem (NilpotentMonomialSpan Γ) t (fun x l g => by
    by_cases hl : l = 1
    · subst hl; simp [t, hfix]
    have hl' : x • l ≠ 1 := fun e => hl (by rw [← inv_smul_smul x l, e, hfix])
    simp only [t, if_neg hl, if_neg hl']
    rw [← tr_conj hσ, isotypicProjector_conj hσ l x, mul_assoc (pr _ _ _), ← hσ, mul_inv_cancel, isotypicProjector_mul_one hσ]) fun l => by
    have h0 : cs (stabilizer Γ l) (fun _ => 0) = 0 := by funext g; simp [cs]
    by_cases hl : l = 1
    · have : t l = fun _ => 0 := funext fun g => if_pos hl
      rw [this, h0]; exact zero_mem _
    by_cases hst : stabilizer Γ l = ⊤
    · have : t l = fun _ => 0 := funext fun g => by simp [t, hz l hst hl]
      rw [this, h0]; exact zero_mem _
    have hee : pr A σ l * pr A σ l = pr A σ l := by rw [isotypicProjector_mul_isotypicProjector hσ, if_pos rfl]
    refine induced_mem_nilpotentMonomialSpan _ _ (fun g hg => ?_) ?_
    · simp only [t, if_neg hl]
      rw [← hee, ← mul_assoc, isotypicProjector_conj hσ, mul_assoc, Matrix.trace_mul_comm, mul_assoc, isotypicProjector_mul_isotypicProjector hσ,
        if_neg fun e => hg e.symm]; simp
    · convert ih _ hst (fun g => σ g * pr A σ l) (fun a b => hm l a b b.2) using 1
      funext g
      simp [t, hl]
  convert key using 1
  funext g
  rw [finsum_eq_sum_of_fintype] at hs ⊢
  have e1 : (σ g).trace = ∑ l, (σ g * pr A σ l).trace := by
    rw [← Matrix.trace_sum, ← Finset.mul_sum, hs, ← hσ, mul_one]
  have e2 : ∀ l, (σ g * pr A σ l).trace = t l g + if l = 1 then (σ g * pr A σ 1).trace else 0 := fun l => by
    by_cases hl : l = 1
    · subst hl; simp [t]
    · simp [t, hl]
  rw [e1, Finset.sum_congr rfl fun l _ => e2 l, Finset.sum_add_distrib]
  simp

theorem one_mem_nilpotentMonomialSpan_of_quasiElementary [Finite Γ] (hQ : IsAbelianByPGroup (⊤ : Subgroup Γ))
    (ih : ∀ S : Subgroup Γ, S ≠ ⊤ → ∀ (d : ℕ) (τ : S → Matrix (Fin d) (Fin d) ℂ),
      (∀ a b, τ (a * b) = τ a * τ b) → (fun g => (τ g).trace) ∈ NilpotentMonomialSpan S) :
    (fun _ => 1 : Γ → ℂ) ∈ NilpotentMonomialSpan Γ := by
  obtain ⟨A, E, hA, hc, hE, hAE, hinv⟩ := quasiElementary_structure hQ
  have := Fintype.ofFinite (Γ ⧸ E)
  have := Fintype.ofFinite A
  obtain ⟨d, ⟨e⟩⟩ : ∃ d, Nonempty ((Γ ⧸ E) ≃ Fin d) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  have hσ : ∀ a b : Γ, pm e (a * b) = pm e a * pm e b := permMatrix_map_mul e
  have hz : ∀ l : A →* ℂˣ, stabilizer Γ l = ⊤ → l ≠ 1 → pr A (pm e) l = 0 := fun l hst hl => by
    have hall : ∀ g, g ∈ stabilizer Γ l := fun g => hst ▸ Subgroup.mem_top g
    obtain ⟨z, h1, h2⟩ := hinv l (fun g b => by
      have := act_apply g⁻¹ l b
      rw [inv_inv, mem_stabilizer_iff.1 (hall _)] at this; exact this.symm) hl
    have h3 : pm e (z : Γ) = 1 := pm_eq_one_of_trivial_action e _ fun y => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      refine Eq.symm (QuotientGroup.eq.2 ?_)
      have := h2 x
      simpa [mul_assoc] using this
    have h4 := mul_isotypicProjector hσ l z
    rw [h3, one_mul] at h4
    have h5 : (1 - (l z : ℂ)) • pr A (pm e) l = 0 := by
      rw [sub_smul, one_smul, ← h4, sub_self]
    refine (smul_eq_zero.1 h5).resolve_left fun h6 => h1 (Units.ext ?_)
    simpa using (sub_eq_zero.1 h6).symm
  have h1 := clifford_trace_sub_mem_nilpotentMonomialSpan A hc (pm e) hσ hz fun S hS τ hτ => ih S hS d τ hτ
  have h2 : indChar E 1 ∈ NilpotentMonomialSpan Γ := AddSubgroup.subset_closure ⟨E, 1, hE, rfl⟩
  have ht : ∀ x y : Γ ⧸ E, ∃ a ∈ A, a • x = y := fun x y => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨c1, h3, e1, h4, rfl⟩ := hAE y
    obtain ⟨c2, h5, e2, h6, rfl⟩ := hAE x
    refine ⟨c1 * c2⁻¹, mul_mem h3 (inv_mem h5), ?_⟩
    show ((c1 * c2⁻¹ * (c2 * e2) : Γ) : Γ ⧸ E) = _
    refine QuotientGroup.eq.2 ?_
    have := mul_mem (inv_mem h6) h4
    simpa [mul_assoc] using this
  have hne : Nonempty (Γ ⧸ E) := ⟨((1 : Γ) : Γ ⧸ E)⟩
  have h3 : (fun _ => 1 : Γ → ℂ) = indChar E 1 - fun g =>
      (pm e g).trace - (pm e g * pr A (pm e) 1).trace := by
    funext g
    have hfx : ∀ x : Γ ⧸ E, g • x = x ↔ x.out⁻¹ * g * x.out ∈ E := fun x => by
      have hy := QuotientGroup.out_eq' x
      generalize x.out = y at hy ⊢
      subst hy
      rw [eq_comm]
      show ((y : Γ ⧸ E) = ((g * y : Γ) : Γ ⧸ E)) ↔ _
      rw [QuotientGroup.eq, mul_assoc]
    have h4 : indChar E 1 g = (pm e g).trace := by
      rw [trace_permMatrix_eq_sum_fixed, indChar_eq, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : g • x = x
      · simp [extendCharacterByZero, hx, (hfx x).1 hx]
      · simp [extendCharacterByZero, hx, mt (hfx x).2 hx]
    simp [h4, tr_one e A ht g]
  rw [h3]
  exact sub_mem h2 h1

theorem one_mem (n : ℕ) : ∀ (Γ : Type) [Group Γ] [Finite Γ], Nat.card Γ = n →
    (fun _ => 1 : Γ → ℂ) ∈ NilpotentMonomialSpan Γ := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro Γ _ _ hn
  have lt : ∀ H : Subgroup Γ, H ≠ ⊤ → Nat.card H < n := fun H hH => hn ▸
    lt_of_le_of_ne H.card_le_card_group fun e => hH (H.eq_top_of_card_eq e)
  by_cases hQ : IsAbelianByPGroup (⊤ : Subgroup Γ)
  · refine one_mem_nilpotentMonomialSpan_of_quasiElementary hQ fun S hS d τ hτ => ?_
    have hK : ∀ K : Subgroup S, (fun _ => 1 : K → ℂ) ∈ NilpotentMonomialSpan K := fun K =>
      ih _ (lt_of_le_of_lt K.card_le_card_group (lt S hS)) K rfl
    exact mon_le hK (tr_mem _ S rfl τ hτ)
  · refine solomon _ _ (fun _ _ => rfl) fun H hH => induced_mem_nilpotentMonomialSpan H _ (fun g hg => if_neg hg) ?_
    simpa using ih _ (lt H fun e => hQ (e ▸ hH)) H rfl

end CMBaseChange.BrauerQuasiElementary

namespace CMBaseChange
theorem brauer_induction_nilpotent : BrN := fun Γ _ _ => by
  obtain ⟨I, i, m, H, χ, h, e⟩ := unpack (BrauerQuasiElementary.one_mem _ Γ rfl)
  exact ⟨I, i, m, H, χ, h, e⟩
end CMBaseChange
end
end
