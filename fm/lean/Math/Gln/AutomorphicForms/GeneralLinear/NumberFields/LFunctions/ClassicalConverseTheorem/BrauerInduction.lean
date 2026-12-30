import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Statement

open MulAction Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Brauer
variable {G : Type} [Group G] [Fintype G]

def Ind (G : Type) [Group G] [Fintype G] : Set (G → ℂ) :=
  {F | ∃ (H : Subgroup G) (l : H →* ℂ), ∀ g, Nat.card H * F g = ∑ x : G, if h : x⁻¹ * g * x ∈ H then l ⟨_, h⟩ else 0}

theorem fibre {X : Type} [MulAction G X] [Fintype X] (x : X) (φ : X → ℂ) :
    ∑ h : G, φ (h • x) = Nat.card (stabilizer G x) * ∑ y with y ∈ orbit G x, φ y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.filter (· ∈ orbit G x)) (g := (· • x)) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨k, rfl⟩ := (Finset.mem_filter.1 hy).2
  rw [Finset.sum_congr rfl (g := fun _ => φ (k • x)) (fun h hh => by rw [(Finset.mem_filter.1 hh).2]), Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun h _ => k⁻¹ * h) (fun h hh => ?_) (fun a _ b _ => by simp) fun h hh => ⟨k * h, ?_, by simp⟩
  · have := (Finset.mem_filter.1 hh).2
    simp only at this
    simp [mul_smul, this]
  · have : h • x = x := by simpa using hh
    simp [mul_smul, this]

theorem fixed_mem {X : Type} [MulAction G X] [Fintype X] [DecidableEq X] (l : G → X → ℂ) (one : ∀ x, l 1 x = 1)
    (mul : ∀ g h x, g • x = x → h • x = x → l (g * h) x = l g x * l h x) (cj : ∀ g h x, l g (h • x) = l (h⁻¹ * g * h) x) :
    (fun g => ∑ x with g • x = x, l g x) ∈ AddSubgroup.closure (Ind G) := by
  have : (fun g => ∑ x with g • x = x, l g x) = ∑ o : orbitRel.Quotient G X, fun g => ∑ y with y ∈ orbit G o.out, if g • y = y then l g y else 0 := by
    funext g
    rw [Finset.sum_apply, Finset.sum_filter, ← Finset.sum_fiberwise (g := Quotient.mk (orbitRel G X))]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← orbitRel_apply, ← Quotient.eq (r := orbitRel G X), Quotient.out_eq]
  rw [this]
  refine sum_mem fun o _ => AddSubgroup.subset_closure ⟨stabilizer G o.out, ⟨⟨fun h => l h o.out, one _⟩, fun a b => mul _ _ _ a.2 b.2⟩, fun g => ?_⟩
  rw [← fibre]
  refine Finset.sum_congr rfl fun h _ => ?_
  have : g • h • o.out = h • o.out ↔ h⁻¹ * g * h ∈ stabilizer G o.out := by rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  by_cases c : g • h • o.out = h • o.out
  · rw [if_pos c, dif_pos (this.1 c), cj]; rfl
  · rw [if_neg c, dif_neg (mt this.2 c)]

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def Inv (S : M) : Prop := S * S = 1 ∧ S.trace = 0

theorem span {S A : M} (h : Inv S) (c : A * S = S * A) : A = (A.trace / 2) • 1 + ((A * S).trace / 2) • S := by
  have t : S 1 1 = -S 0 0 := by have := h.2; rw [trace_fin_two] at this; linear_combination this
  have s := congrFun (congrFun h.1 0) 0
  have c0 := congrFun (congrFun c 0) 0
  have c1 := congrFun (congrFun c 0) 1
  have c2 := congrFun (congrFun c 1) 0
  simp only [mul_apply, Fin.sum_univ_two, one_apply_eq, t] at s c0 c1 c2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two, mul_apply, t]
  · linear_combination -(A 0 0 - A 1 1) / 2 * s + S 1 0 / 4 * c1 - S 0 1 / 4 * c2
  · linear_combination -A 0 1 * s - S 0 0 / 2 * c1 + S 0 1 / 2 * c0
  · linear_combination -A 1 0 * s + S 0 0 / 2 * c2 - S 1 0 / 2 * c0
  · linear_combination (A 0 0 - A 1 1) / 2 * s - S 1 0 / 4 * c1 + S 0 1 / 4 * c2

theorem exists_inv {A : M} {n : ℕ} (hn : A ^ (n + 1) = 1) (ns : A ≠ (A.trace / 2) • 1) : ∃ S, Inv S ∧ ∀ T, Inv T ∧ A * T = T * A ↔ T = S ∨ T = -S := by
  set a := A.trace / 2 with ha
  obtain ⟨B, hB⟩ : ∃ B, B = A - a • 1 := ⟨_, rfl⟩
  have e : A = a • 1 + B := by rw [hB]; abel
  have tB : B.trace = 0 := by simp [hB, ha]
  have B0 : B ≠ 0 := fun h => ns (by rw [h, add_zero] at e; exact e)
  have sq : B * B = (-B.det) • 1 := by
    have t : B 1 1 = -B 0 0 := by rw [trace_fin_two] at tB; linear_combination tB
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, det_fin_two, t] <;> ring
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c * c = -B.det := (IsAlgClosed.exists_eq_mul_self _).imp fun _ => Eq.symm
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [← hc, zero_mul, zero_smul] at sq
    have p (m : ℕ) : A ^ (m + 1) = a ^ (m + 1) • 1 + (((m + 1 : ℕ) : ℂ) * a ^ m) • B := by
      induction m with
      | zero => simpa using e
      | succ m ih =>
        rw [pow_succ, ih, e]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, one_mul, mul_one, smul_zero, add_zero]
        push_cast
        module
    have q := p n
    rw [hn] at q
    have t := congrArg trace q
    simp only [trace_add, trace_smul, tB, trace_one, smul_eq_mul, Fintype.card_fin] at t
    have a1 : a ^ (n + 1) = 1 := by push_cast at t; linear_combination -t / 2
    have a0 : a ≠ 0 := by rintro h; simp [h] at a1
    rw [a1, one_smul, left_eq_add, smul_eq_zero] at q
    exact q.elim (mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero) (pow_ne_zero _ a0)) B0
  have iS : Inv (c⁻¹ • B) := ⟨by rw [smul_mul_assoc, mul_smul_comm, sq, ← hc, smul_smul, smul_smul]; field_simp; simp, by simp [tB]⟩
  have cS : A * (c⁻¹ • B) = (c⁻¹ • B) * A := by rw [e]; simp [add_mul, mul_add, smul_comm a]
  refine ⟨_, iS, fun T => ⟨fun ⟨i, h⟩ => ?_, ?_⟩⟩
  · have k : T * (c⁻¹ • B) = (c⁻¹ • B) * T := by rw [hB]; simp [sub_mul, mul_sub, h]
    have s := span iS k
    generalize (T * c⁻¹ • B).trace / 2 = x at s
    rw [i.2, zero_div, zero_smul, zero_add] at s
    have := i.1
    rw [s, smul_mul_assoc, mul_smul_comm, iS.1, smul_smul] at this
    have x1 : x * x = 1 := by simpa using congrFun (congrFun this 0) 0
    rcases mul_self_eq_one_iff.1 x1 with rfl | rfl
    · exact .inl (by rw [s, one_smul])
    · exact .inr (by rw [s, neg_one_smul])
  · rintro (rfl | rfl)
    · exact ⟨iS, cS⟩
    · exact ⟨⟨by rw [neg_mul_neg, iS.1], by rw [trace_neg, iS.2, neg_zero]⟩, by rw [mul_neg, neg_mul, cS]⟩

variable (r : G →* M)
theorem tr_conj (h : G) (A : M) : (r h * A * r h⁻¹).trace = A.trace := by rw [trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
def ScalarActingElements : Subgroup G where
  carrier := {g | r g = ((r g).trace / 2) • 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have : r (a * b) = ((r a).trace / 2 * ((r b).trace / 2)) • 1 := by rw [map_mul, ← smul_smul, ← hb]; nth_rw 1 [ha]; simp
    show _ = _
    rw [this]; simp
  inv_mem' {a} ha := by
    have h : r a⁻¹ * r a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [ha, mul_smul_comm, mul_one] at h
    generalize (r a).trace / 2 = x at h
    have x0 : x ≠ 0 := by rintro rfl; simp at h
    have : r a⁻¹ = x⁻¹ • 1 := by rw [← h, smul_smul, inv_mul_cancel₀ x0, one_smul]
    show _ = _
    rw [this]; simp
theorem Sc_conj {g : G} (h : G) (c : g ∈ ScalarActingElements r) : h * g * h⁻¹ ∈ ScalarActingElements r := by
  have : r (h * g * h⁻¹) = r g := by rw [map_mul, map_mul, c]; simp [← map_mul]
  show _ = _
  rw [this]; exact c
abbrev X : Type := {S : M // Inv S ∧ ∃ g, g ∉ ScalarActingElements r ∧ r g * S = S * r g}
instance : MulAction G (X r) where
  smul h S := ⟨r h * S.1 * r h⁻¹, ⟨by
      rw [mul_assoc, ← mul_assoc (r h⁻¹), ← mul_assoc (r h⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul, ← mul_assoc, mul_assoc (r h) S.1, S.2.1.1, mul_one, ← map_mul,
        mul_inv_cancel, map_one], by rw [tr_conj, S.2.1.2]⟩, by
      obtain ⟨g, a, b⟩ := S.2.2
      refine ⟨h * g * h⁻¹, fun c => a (by simpa [mul_assoc] using Sc_conj r h⁻¹ c), ?_⟩
      rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc _ (r h⁻¹), ← map_mul, inv_mul_cancel_right, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, map_mul, map_mul,
        mul_assoc (r h), b]
      simp only [mul_assoc]⟩
  one_smul S := Subtype.ext (show r 1 * S.1 * r 1⁻¹ = _ by simp)
  mul_smul a b S := Subtype.ext (show r (a * b) * S.1 * r (a * b)⁻¹ = r a * (r b * S.1 * r b⁻¹) * r a⁻¹ by simp [mul_assoc])
theorem fix_iff (g : G) (S : X r) : g • S = S ↔ r g * S.1 = S.1 * r g := by
  rw [Subtype.ext_iff]
  show r g * S.1 * r g⁻¹ = _ ↔ _
  exact ⟨fun h => by nth_rw 2 [← h]; simp [mul_assoc, ← map_mul], fun h => by simp [h, mul_assoc, ← map_mul]⟩
theorem two {g : G} (hg : g ∉ ScalarActingElements r) : ∃ S T : X r, T.1 = -S.1 ∧ S ≠ T ∧ ∀ U, g • U = U ↔ U = S ∨ U = T := by
  obtain ⟨S, i, h⟩ := exists_inv (A := r g) (n := orderOf g - 1) (by rw [Nat.sub_add_cancel (orderOf_pos g), ← map_pow, pow_orderOf_eq_one, map_one]) hg
  refine ⟨⟨S, i, g, hg, ((h _).2 (.inl rfl)).2⟩, ⟨-S, ((h _).2 (.inr rfl)).1, g, hg, ((h _).2 (.inr rfl)).2⟩, rfl, fun e => ?_, fun U => ?_⟩
  · have e : S = -S := congrArg Subtype.val e
    have := i.1
    nth_rw 1 [e] at this
    rw [neg_mul, i.1] at this
    have := congrFun (congrFun this 0) 0
    norm_num at this
  · rw [fix_iff, Subtype.ext_iff, Subtype.ext_iff, ← h, and_iff_right U.2.1]
instance : Finite (X r) := by
  refine Set.finite_univ_iff.1 ((Set.finite_iUnion (f := fun g : G => {U : X r | g ∉ ScalarActingElements r ∧ g • U = U}) fun g => ?_).subset fun U _ => ?_)
  · by_cases hg : g ∈ ScalarActingElements r
    · simp [hg]
    · obtain ⟨S, T, -, -, h⟩ := two r hg
      exact (Set.toFinite {S, T}).subset fun U u => (h U).1 u.2
  · obtain ⟨g, a, b⟩ := U.2.2
    exact Set.mem_iUnion.2 ⟨g, a, (fix_iff r g U).2 b⟩

theorem main : (fun g => (r g).trace) ∈ AddSubgroup.closure (Ind G) := by
  have := Fintype.ofFinite (X r)
  have all {g} (hg : g ∈ ScalarActingElements r) : (Finset.univ.filter fun U : X r => g • U = U) = Finset.univ :=
    Finset.filter_true_of_mem fun U _ => (fix_iff r g U).2 (by rw [hg]; simp)
  have off {g} (hg : g ∉ ScalarActingElements r) : ∃ S T : X r, T.1 = -S.1 ∧ S ≠ T ∧ (Finset.univ.filter fun U : X r => g • U = U) = {S, T} :=
    let ⟨S, T, a, b, h⟩ := two r hg; ⟨S, T, a, b, by ext; simp [h]⟩
  have A := fixed_mem (fun g (U : X r) => (r g).trace / 2 + (r g * U.1).trace / 2) (fun U => by simp [U.2.1.2]) (fun g h U a b => by
    have a := span U.2.1 ((fix_iff r g U).1 a)
    have b := span U.2.1 ((fix_iff r h U).1 b)
    generalize (r g).trace / 2 = x, (r g * U.1).trace / 2 = y, (r h).trace / 2 = z, (r h * U.1).trace / 2 = w at a b
    rw [map_mul, a, b]
    simp [add_mul, mul_add, U.2.1.1, U.2.1.2]
    ring) fun g h U => by
    show _ + (r g * (r h * U.1 * r h⁻¹)).trace / 2 = _
    rw [← tr_conj r h (r (h⁻¹ * g * h)), ← tr_conj r h (r (h⁻¹ * g * h) * _), ← mul_assoc (r h), ← map_mul, ← map_mul]
    simp [mul_assoc]
  have cn : ((ScalarActingElements r).index : ℂ) * Nat.card (ScalarActingElements r) = Fintype.card G := by rw [← Nat.cast_mul, Subgroup.index_mul_card, Nat.card_eq_fintype_card]
  have B : (fun g => if g ∈ ScalarActingElements r then (ScalarActingElements r).index * ((r g).trace / 2) else 0) ∈ AddSubgroup.closure (Ind G) := by
    refine AddSubgroup.subset_closure ⟨ScalarActingElements r, ⟨⟨fun g => (r g).trace / 2, by simp⟩, fun a b => ?_⟩, fun g => ?_⟩
    · simp only [Subgroup.coe_mul, map_mul]
      nth_rw 1 [a.2]
      simp; ring
    · by_cases hg : g ∈ ScalarActingElements r
      · have m (x : G) : x⁻¹ * g * x ∈ ScalarActingElements r := by simpa using Sc_conj r x⁻¹ hg
        have t (x : G) : (r (x⁻¹ * g * x)).trace = (r g).trace := by simpa using tr_conj r x⁻¹ (r g)
        simp only [hg, m, if_true, dif_pos, MonoidHom.coe_mk, OneHom.coe_mk, t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← cn]
        ring
      · have m (x : G) : x⁻¹ * g * x ∉ ScalarActingElements r := fun c => hg (by simpa [mul_assoc] using Sc_conj r x c)
        simp [hg, m]
  have bu := congrArg (Nat.cast : ℕ → ℂ) (sum_card_fixedBy_eq_card_orbits_mul_card_group G (X r))
  have f (g : G) : (Fintype.card (fixedBy (X r) g) : ℂ) = 2 + if g ∈ ScalarActingElements r then (Fintype.card (X r) : ℂ) - 2 else 0 := by
    rw [Fintype.card_subtype]
    show ((Finset.univ.filter fun U : X r => g • U = U).card : ℂ) = _
    split_ifs with hg
    · rw [all hg]; simp
    · obtain ⟨S, T, -, b, h⟩ := off hg
      rw [h, Finset.card_pair b]; simp
  push_cast at bu
  simp only [f, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card (α := ScalarActingElements r), ← cn] at bu
  generalize Fintype.card (Quotient (orbitRel G (X r))) = h at bu
  have c0 : (Nat.card (ScalarActingElements r) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have k : (Fintype.card (X r) : ℂ) - 2 = (h - 2) * (ScalarActingElements r).index := mul_left_cancel₀ c0 (by linear_combination bu)
  convert sub_mem A (zsmul_mem B ((h : ℤ) - 2)) using 1
  funext g
  rw [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul]
  split_ifs with hg
  · have z (U : X r) : (r g * U.1).trace = 0 := by rw [hg]; simp [U.2.1.2]
    simp only [all hg, z, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linear_combination -(r g).trace / 2 * k
  · obtain ⟨S, T, a, b, e⟩ := off hg
    rw [e, Finset.sum_pair b, a]
    simp
    ring

end GeneralLinearForms.ClassicalNewforms.Brauer

theorem GeneralLinearForms.ClassicalNewforms.s_brauer : GeneralLinearForms.ClassicalNewforms.St_brauer := fun _ _ _ r => GeneralLinearForms.ClassicalNewforms.Brauer.main ((Units.coeHom _).comp r)
