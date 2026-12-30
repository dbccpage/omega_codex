import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.KoszulCochains.Divisors

noncomputable section
namespace ArtinSoluble.C.Zeta.KoszulCochains
open WithZero Filter
variable {K : Type} [Field K] [NumberField K] (Cn Mx : Set (Pl K)) (N : ℕ) {V T : Set (Pl K)} {A Y Λ : Type}
  [CommGroup A] [CommRing Λ] {a b : Pl K →₀ ℤ} {v : Pl K}

def IsBoundedByDivisor (V : Set (Pl K)) (a : Pl K →₀ ℤ) (x : K) : Prop := ∀ v ∈ V, v.valuation K x ≤ exp (a v)

theorem IsBoundedByDivisor.mono (h : a ≤ b) {x : K} (hx : IsBoundedByDivisor V a x) : IsBoundedByDivisor V b x := fun v hv => (hx v hv).trans (exp_le_exp.2 (h v))

theorem le_mul {g : Kˣ} {x : K} : IsBoundedByDivisor V a (g * x) ↔ IsBoundedByDivisor V (a - lv g) x := forall₂_congr fun v _ => by
  rw [map_mul, val_eq, Finsupp.sub_apply, exp_sub, le_div_iff₀' exp_pos]

def Rel (a : Pl K →₀ ℤ) (w : (K × UnitsAt Cn) × K × UnitsAt Cn) : Prop :=
  IsBoundedByDivisor Cnᶜ a (w.1.1 - w.2.1) ∧
    (IsBoundedByDivisor Cn a (w.1.2.1 - w.2.2.1) ∨ ∃ t : UnitsAt Cn, IsBoundedByDivisor (Cn \ Mx) a (t.1 - 1) ∧ w.1.2 = w.2.2 * t ^ N)

theorem Rel.mono (h : a ≤ b) {w} : Rel Cn Mx N a w → Rel Cn Mx N b w :=
  .imp (.mono h) (.imp (.mono h) (.imp fun _ => .imp_left (.mono h)))

def unif : Filter ((K × UnitsAt Cn) × K × UnitsAt Cn) where
  sets := {s | ∃ a, ∀ w, Rel Cn Mx N a w → w ∈ s}
  univ_sets := ⟨0, by simp⟩
  sets_of_superset := fun ⟨a, h⟩ s => ⟨a, fun w r => s (h w r)⟩
  inter_sets := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a ⊓ b, fun w r => ⟨h w (r.mono _ _ _ inf_le_left), k w (r.mono _ _ _ inf_le_right)⟩⟩

def IsCongruencePeriodic (φ : K × UnitsAt Cn → Y) : Prop := ∀ᶠ w in unif Cn Mx N, φ w.1 = φ w.2

structure IsPeriodicBoundedSupport [Zero Y] (V : Set (Pl K)) (φ : K × UnitsAt Cn → Y) : Prop where
  sm : IsCongruencePeriodic Cn Mx N φ
  bdd : ∃ a, ∀ z, φ z ≠ 0 → IsBoundedByDivisor V a z.1

variable {Cn Mx N}

theorem smul_eq (g : UnitsAt Cn) (z : K × UnitsAt Cn) : g • z = (g.1 * z.1, g * z.2) := rfl

section
variable [Zero Y] {φ φ' : K × UnitsAt Cn → Y} {Z : Type} [Zero Z]

theorem IsPeriodicBoundedSupport.isTest (h : IsPeriodicBoundedSupport Cn Mx N V φ) (hV : Cnᶜ ⊆ V) : IsTest Cn Mx N φ := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  obtain ⟨M, h0, hM⟩ := exists_nat (a ⊓ -b)
  have {V} {x y : K} (h : Near V M x y) : IsBoundedByDivisor V a (x - y) := .mono inf_le_left fun v hv => (h v hv).trans (hM v)
  refine ⟨M, h0, fun x y h v hv => ?_, fun x x' y y' h h' => ha ((x, y), x', y') ⟨this h, .inl (this h')⟩,
    fun x y z h => ha ((x, _), x, y) ⟨by simp [IsBoundedByDivisor], .inr ⟨z, this h, rfl⟩⟩⟩
  rw [sub_zero, map_mul, Nat.cast_one, map_one]
  refine (mul_le_mul' (hM v) (hb _ h v (hV hv))).trans ?_
  rw [← exp_add, ← exp_zero, exp_le_exp, Finsupp.inf_apply, Finsupp.neg_apply]; omega

theorem IsPeriodicBoundedSupport.smul (h : IsPeriodicBoundedSupport Cn Mx N V φ) (g : UnitsAt Cn) : IsPeriodicBoundedSupport Cn Mx N V fun z => φ (g • z) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  simp only [smul_eq]
  refine ⟨⟨a - lv g.1, fun w r => ha ((g.1 * w.1.1, g * w.1.2), g.1 * w.2.1, g * w.2.2) ⟨?_, r.2.imp (fun h => ?_) ?_⟩⟩,
    b - lv g.1, fun z h => le_mul.1 (hb _ h)⟩
  · simpa [smul_eq, mul_sub] using le_mul.2 r.1
  · simpa [smul_eq, mul_sub] using le_mul.2 h
  · exact fun ⟨t, h, e⟩ => ⟨t, fun v hv => by simpa [mem_unitsAt.1 g.2 v hv.1] using h v hv, by simp [e, mul_assoc]⟩

theorem IsPeriodicBoundedSupport.map₂ (h : IsPeriodicBoundedSupport Cn Mx N V φ) (h' : IsPeriodicBoundedSupport Cn Mx N V φ') (f : Y → Y → Z) (hf : f 0 0 = 0) :
    IsPeriodicBoundedSupport Cn Mx N V fun z => f (φ z) (φ' z) := by
  obtain ⟨a, ha⟩ := h.bdd; obtain ⟨b, hb⟩ := h'.bdd
  refine ⟨(h.sm.and h'.sm).mono fun w h => congrArg₂ f h.1 h.2, a ⊔ b, fun z hz => ?_⟩
  by_cases e : φ z = 0
  exacts [(hb z fun e' => hz (by rw [e, e', hf])).mono le_sup_right, (ha z e).mono le_sup_left]

theorem IsPeriodicBoundedSupport.map (h : IsPeriodicBoundedSupport Cn Mx N V φ) (f : Y → Z) (hf : f 0 = 0) : IsPeriodicBoundedSupport Cn Mx N V fun z => f (φ z) :=
  h.map₂ h (fun _ => f) hf
end

open Classical in
theorem IsPeriodicBoundedSupport.mul {φ φ' : K × UnitsAt Cn → Λ} {W : Finset (Pl K)} (h : IsPeriodicBoundedSupport Cn Mx N {v} φ) (h' : IsPeriodicBoundedSupport Cn Mx N (V ∪ W) φ') :
    IsPeriodicBoundedSupport Cn Mx N (V ∪ ↑(insert v W)) fun z => φ z * φ' z := by
  obtain ⟨a, ha⟩ := h.bdd; obtain ⟨b, hb⟩ := h'.bdd
  rw [Finset.coe_insert, Set.union_insert]
  exact ⟨(h.sm.and h'.sm).mono fun w h => congrArg₂ (· * ·) h.1 h.2, a ⊔ b, fun z hz w hw => hw.elim
    ((ha z (left_ne_zero_of_mul hz)).mono le_sup_left w) ((hb z (right_ne_zero_of_mul hz)).mono le_sup_right w)⟩

variable (χ : Ray T A) (e : A →* Λ)

theorem loc_near (v : Pl K) : ∃ k < (0 : ℤ), ∀ x y : Kˣ,
    v.valuation K (x - y) ≤ exp (k + lv y v) → χ.loc v x = χ.loc v y := by
  obtain ⟨M, h0, h⟩ := χ.smooth v
  obtain ⟨m, hm⟩ : ∃ m, v.valuation K M = exp m := ⟨_, val_eq (.mk0 (M : K) (mod_cast h0.ne')) v⟩
  refine ⟨min m (-1), by omega, fun x y hx => ?_⟩
  rw [← div_eq_one, ← map_div]
  refine h _ fun w (hw : w = v) => ?_
  rw [hw, Units.val_div_eq_div_val, div_sub_one y.ne_zero, map_div₀, val_eq, div_le_iff₀ exp_pos, hm, ← exp_add]
  exact hx.trans (exp_le_exp.2 (by omega))

theorem isPeriodicBoundedSupport_local [Zero Y] (hv : v ∉ Cn) (f : K → Y) (F : ℤ → A → Y) (hf : ∀ x : Kˣ, f x = F (lv x v) (χ.loc v x)) (i j : ℤ)
    (h0 : ∀ n ≤ i, ∀ a, F n a = f 0) (h1 : ∀ n > j, ∀ a, F n a = 0) : IsPeriodicBoundedSupport Cn Mx N {v} fun z => f z.1 := by
  obtain ⟨k, k0, hk⟩ := loc_near χ v
  have z (x) (h : v.valuation K x ≤ exp i) : f x = f 0 := by
    obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
    · rfl
    · rw [hf, h0 _ (by rwa [val_eq, exp_le_exp] at h)]
  refine ⟨⟨.single v (k + i), ?_⟩, .single v j, ?_⟩
  · rintro ⟨⟨x, _⟩, y, _⟩ r
    replace r : v.valuation K (x - y) ≤ exp (k + i) := by simpa using r.1 v hv
    change f x = f y
    obtain h | h := le_or_gt (v.valuation K y) (exp i)
    · rw [z y h, z x (by simpa using Valuation.map_add_le _ (r.trans (exp_le_exp.2 (by omega))) h)]
    have e := Valuation.map_eq_of_sub_lt _ ((r.trans (exp_le_exp.2 (by omega))).trans_lt h)
    obtain rfl | ⟨y, rfl⟩ := GroupWithZero.eq_zero_or_unit y
    · simp at h
    obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
    · simp [← e] at h
    simp only [val_eq, exp_inj, exp_lt_exp] at e h
    rw [hf, hf, e, hk x y (r.trans (exp_le_exp.2 (by omega)))]
  · rintro ⟨x, _⟩ (h : f x ≠ 0) w rfl
    obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
    · simp
    · contrapose! h; rw [hf, h1 _ (by simpa [val_eq] using h)]

variable (Cn Mx N) in
abbrev IsSmoothCharComponent : Prop := IsCongruencePeriodic Cn Mx N fun z => ∏ᶠ v ∈ Cn, χ.loc v z.2

theorem smCon (hC : Cn.Finite) (hN : ∀ v ∈ Mx, ∀ x ∈ UnitsAt Cn, χ.loc v x ^ N = 1) : IsSmoothCharComponent Cn Mx N χ := by
  have (v) (hv : v ∈ Cn) : IsCongruencePeriodic Cn Mx N fun z => χ.loc v z.2 := by
    obtain ⟨k, -, hk⟩ := loc_near χ v
    refine ⟨.single v k, fun w r => ?_⟩
    obtain h | ⟨t, h, e⟩ := r.2
    · exact hk _ _ (by simpa [mem_unitsAt.1 w.2.2.2 v hv] using h v hv)
    by_cases m : v ∈ Mx
    · simp [e, hN v m t t.2]
    · simp [e, hk t 1 (by simpa using h v ⟨hv, m⟩)]
  exact (hC.eventually_all.2 this).mono fun w h => finprod_mem_congr rfl h

open Classical

def inv (v : Pl K) (x : K) : A := if h : x = 0 then 1 else (χ.loc v (.mk0 x h))⁻¹

def ind (v : Pl K) (x : K) : Λ := if v.valuation K x ≤ exp 0 then 1 else 0

def shell (v : Pl K) (j : ℤ) (x : K) : Λ := if v.valuation K x = exp j then e (inv χ v x) else 0

def box (V : Set (Pl K)) (a : Pl K →₀ ℤ) (x : K) : Λ := if IsBoundedByDivisor V a x then 1 else 0

def negLocalCoboundary (v : Pl K) (g : Kˣ) (x : K) : Λ :=
  ind v x * (e (inv χ v x) - 1) - ind v (g * x) * (e (inv χ v x) - e (χ.loc v g))

def phi (W : Finset (Pl K)) (a : Pl K →₀ ℤ) (z : K × UnitsAt Cn) : Λ :=
  (∏ v ∈ W, shell χ e v (a v) z.1) * (box Tᶜ a z.1 * e ((∏ᶠ v ∈ Tᶜ, χ.frob v ^ a v) / ∏ᶠ v ∈ Cn, χ.loc v z.2))

theorem inv_unit (x : Kˣ) : inv χ v x = (χ.loc v x)⁻¹ := by simp [inv]

theorem ind_unit (x : Kˣ) : ind v x = if lv x v ≤ 0 then (1 : Λ) else 0 := by simp only [ind, val_eq, exp_le_exp]

theorem shell_unit (j) (x : Kˣ) : shell χ e v j x = if lv x v = j then e (χ.loc v x)⁻¹ else 0 := by
  simp only [shell, val_eq, exp_inj, inv_unit]

@[simp] theorem ind_zero : ind v 0 = (1 : Λ) := by simp [ind]

@[simp] theorem shell_zero (j) : shell χ e v j 0 = 0 := if_neg (by rw [map_zero]; exact exp_ne_zero.symm)

@[simp] theorem localCocycle_zero (g) : negLocalCoboundary χ e v g 0 = e (χ.loc v g) - 1 := by simp [negLocalCoboundary]

theorem localCocycle_mul (g h : Kˣ) (x : K) : negLocalCoboundary χ e v (h * g) x = negLocalCoboundary χ e v g x + e (χ.loc v g) * negLocalCoboundary χ e v h (g * x) := by
  obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
  · simp; ring
  have : inv χ v x = χ.loc v g * inv χ v (g * x) := by rw [← Units.val_mul, inv_unit, inv_unit]; simp
  simp only [negLocalCoboundary, this, map_mul, Units.val_mul, mul_assoc]; ring

theorem isPeriodicBoundedSupport_box (h : V ⊆ Cnᶜ) (a) : IsPeriodicBoundedSupport Cn Mx N V fun z => (box V a z.1 : Λ) := by
  refine ⟨⟨a, fun w r => if_congr (forall₂_congr fun v hv => ⟨fun k => ?_, fun k => ?_⟩) rfl rfl⟩, a,
    fun z h => by_contra fun k => h (if_neg k)⟩
  · simpa using Valuation.map_sub_le _ k (r.1 v (h hv))
  · simpa using Valuation.map_add_le _ k (r.1 v (h hv))

theorem isPeriodicBoundedSupport_ind (h : v ∉ Cn) : IsPeriodicBoundedSupport Cn Mx N {v} fun z => (ind v z.1 : Λ) := by
  have (x : K) : (ind v x : Λ) = box {v} 0 x := if_congr (by simp [IsBoundedByDivisor]) rfl rfl
  simp only [this]; exact isPeriodicBoundedSupport_box (by simpa) 0

theorem te_singleton_coc_of_not_mem (h : v ∉ Cn) (g) : IsPeriodicBoundedSupport Cn Mx N {v} fun z => negLocalCoboundary χ e v g z.1 :=
  isPeriodicBoundedSupport_local χ h _ (fun n a => (if n ≤ 0 then 1 else 0) * (e a⁻¹ - 1) - (if lv g v + n ≤ 0 then 1 else 0) * (e a⁻¹ - e (χ.loc v g)))
    (fun x => by simp only [negLocalCoboundary, ← Units.val_mul, ind_unit, inv_unit, principalDivisor_mul₄, Finsupp.add_apply])
    (min 0 (-lv g v)) (max 0 (-lv g v)) (fun n h a => by rw [if_pos (by omega), if_pos (by omega)]; simp)
    fun n h a => by rw [if_neg (by omega), if_neg (by omega)]; simp

variable {W : Finset (Pl K)}

theorem isPeriodicBoundedSupport_phi (hC : Cn ⊆ T) (hχ : IsSmoothCharComponent Cn Mx N χ) (hW : ∀ v ∈ W, v ∉ Cn) (a) : IsPeriodicBoundedSupport Cn Mx N (Tᶜ ∪ W) (phi χ e W a) := by
  unfold phi
  induction W using Finset.induction with
  | empty =>
    obtain ⟨h, b, hb⟩ := isPeriodicBoundedSupport_box (Mx := Mx) (N := N) (Λ := Λ) (Set.compl_subset_compl.2 hC) a
    exact ⟨(h.and hχ).mono fun w h => by simp only [Finset.prod_empty, h.1, h.2], b,
      fun z h => by simpa using hb z (left_ne_zero_of_mul (right_ne_zero_of_mul h))⟩
  | insert v W hv ih =>
    simp only [Finset.prod_insert hv, mul_assoc]
    exact (isPeriodicBoundedSupport_local χ (hW v (by simp)) _ (fun n b => if n = a v then e b⁻¹ else 0) (shell_unit χ e _) (a v - 1) (a v)
      (fun n h _ => by rw [if_neg (by omega)]; simp) fun n h _ => if_neg h.ne').mul (ih fun w h => hW w (by simp [h]))

theorem phi_zero (hW : W.Nonempty) (a) (y : UnitsAt Cn) : phi χ e W a (0, y) = 0 := by
  simp [phi, hW.ne_empty]

theorem phi_smul (hC : Cn.Finite) {g : UnitsAt Cn} (hg : g.1 ∈ UnitsAt (Tᶜ ∪ W)) (a) (z : K × UnitsAt Cn) :
    e ((∏ v ∈ W, χ.loc v g) * ∏ᶠ v ∈ Cn, χ.loc v g) * phi χ e W a (g • z) = phi χ e W a z := by
  obtain ⟨x, y⟩ := z
  have h1 (v) (hv : v ∈ W) : shell χ e v (a v) x = e (χ.loc v g) * shell χ e v (a v) (g.1 * x) := by
    obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
    · simp
    rw [← Units.val_mul, shell_unit, shell_unit, mul_ite, ← map_mul e, map_mul (χ.loc v), mul_inv, mul_inv_cancel_left]
    simp [mem_unitsAt.1 hg v (.inr hv)]
  have h2 : (box Tᶜ a (g.1 * x) : Λ) = box Tᶜ a x :=
    if_congr (forall₂_congr fun v hv => by simp [hg v (.inl hv)]) rfl rfl
  have h3 (c : A) : c / ∏ᶠ v ∈ Cn, χ.loc v y = (∏ᶠ v ∈ Cn, χ.loc v g) * (c / ∏ᶠ v ∈ Cn, χ.loc v ↑(g * y)) := by
    simp only [Subgroup.coe_mul, map_mul, finprod_mem_mul_distrib hC, mul_div_assoc', mul_div_mul_left_eq_div]
  simp only [phi, smul_eq, Finset.prod_congr rfl h1, h2, h3, map_mul e, map_prod e, Finset.prod_mul_distrib]
  ring

theorem sum_phi (hv : v ∉ W) (hT : v ∈ T) (ha : a v = 0) {g : Kˣ} (hg : 0 < lv g v) (z : K × UnitsAt Cn) :
    ∑ j ∈ Finset.Ioc (-lv g v) 0, phi χ e (insert v W) (a + .single v j) z =
      (ind v z.1 - ind v (g * z.1)) * e (inv χ v z.1) * phi χ e W a z := by
  have (j : ℤ) : phi χ e (insert v W) (a + .single v j) z = shell χ e v j z.1 * phi χ e W a z := by
    have h (w) (h : w ≠ v) : (a + .single v j : Pl K →₀ ℤ) w = a w := by simp [h]
    rw [phi, Finset.prod_insert hv, mul_assoc, phi]
    congrm ?_ * (?_ * (?_ * e (?_ / _)))
    · simp [ha]
    · exact Finset.prod_congr rfl fun w hw => by rw [h w (by grind)]
    · exact if_congr (forall₂_congr fun w hw => by rw [h w (by grind)]) rfl rfl
    · exact finprod_mem_congr rfl fun w hw => by rw [h w (by grind)]
  simp only [this, ← Finset.sum_mul]
  congr 1
  obtain h | ⟨x, h⟩ := GroupWithZero.eq_zero_or_unit z.1
  · simp [h]
  simp only [h, ← Units.val_mul, shell_unit, ind_unit, inv_unit, principalDivisor_mul₄, Finsupp.add_apply, Finset.sum_ite_eq, Finset.mem_Ioc]
  split_ifs <;> first | omega | simp

theorem test_eq [Zero Y] (hC : Cn ⊆ T) (hW : ↑W = T \ Cn) (ne : W.Nonempty) {f : A → Y} (l : Λ → Y) (h0 : l 0 = 0)
    (h1 : ∀ b, l (e b) = f b) (a) : χ.test Cn f a = fun z => l (phi χ e W a z) := by
  ext ⟨x, y⟩
  obtain rfl | ⟨x, rfl⟩ := GroupWithZero.eq_zero_or_unit x
  · simp [Ray.test, phi_zero χ e ne, h0]
  have : (∀ v ∉ Cn, 0 ≤ ord v x + a v ∧ (v ∈ T → ord v x + a v = 0)) ↔ (∀ v ∈ W, lv x v = a v) ∧ IsBoundedByDivisor Tᶜ a x := by
    simp only [IsBoundedByDivisor, val_eq, exp_le_exp, ord_eq, ← forall_and, ← Finset.mem_coe, hW]
    exact forall_congr' fun v => by grind
  simp only [Ray.test, this, Units.mk0_val, ne_eq, x.ne_zero, not_false_eq_true, true_and, phi, shell_unit,
    Finset.prod_ite_zero, box, ← mul_assoc, ite_zero_mul_ite_zero, ← hW, finprod_mem_coe_finset]
  split_ifs
  · rw [mul_one, ← map_prod e, ← map_mul, h1, Finset.prod_inv_distrib, div_right_comm, inv_mul_eq_div]
  · simp [h0]

theorem prod_loc (hT : T.Finite) (hC : Cn ⊆ T) {g : Kˣ} (hg : g ∈ UnitsAt Tᶜ) :
    (∏ᶠ v ∈ T \ Cn, χ.loc v g) * ∏ᶠ v ∈ Cn, χ.loc v g = 1 := by
  rw [mul_comm, finprod_mem_mul_diff hC hT, ← χ.prod g]
  refine finprod_congr fun v => ?_
  by_cases h : v ∈ T
  · simp [h]
  · simp [h, χ.unr v h, ord_eq, mem_unitsAt.1 hg v h]

end ArtinSoluble.C.Zeta.KoszulCochains
