import Mathlib
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
section

open scoped commutatorElement

namespace DworkFamily.M.PerfectSubgroupSoluble

section grp
variable {G : Type*} [Group G]

theorem mem_mul_of_sup {A T : Subgroup G} (hTn : ∀ b ∈ T, ∀ a ∈ A, b * a * b⁻¹ ∈ A) {w : G}
    (hw : w ∈ A ⊔ T) : ∃ a ∈ A, ∃ b ∈ T, w = a * b := by
  rw [Subgroup.sup_eq_closure] at hw
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, 1, T.one_mem, by simp⟩
    · exact ⟨1, A.one_mem, x, hx, by simp⟩
  | one => exact ⟨1, A.one_mem, 1, T.one_mem, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a * (b * a' * b⁻¹), A.mul_mem ha (hTn b hb a' ha'), b * b', T.mul_mem hb hb', by group⟩
  | inv x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b⁻¹ * a⁻¹ * b⁻¹⁻¹, hTn _ (T.inv_mem hb) _ (A.inv_mem ha), b⁻¹, T.inv_mem hb, by group⟩

theorem comm_central {g g' z z' : G} (hz : z ∈ Subgroup.center G) (hz' : z' ∈ Subgroup.center G) :
    ⁅g * z, g' * z'⁆ = ⁅g, g'⁆ := by
  have c : ∀ w, z * w = w * z := fun w => (Subgroup.mem_center_iff.1 hz w).symm
  have c' : ∀ w, z' * w = w * z' := fun w => (Subgroup.mem_center_iff.1 hz' w).symm
  have e1 : g * z * (g' * z') = g * g' * (z * z') := by
    rw [mul_assoc g z, ← mul_assoc z g', c g']; group
  have e2 : g' * z' * (g * z) = g' * g * (z * z') := by
    rw [mul_assoc g' z', ← mul_assoc z' g, c' g, mul_assoc g z', c' z, c z']; group
  have e3 : ∀ a b : G, ⁅a, b⁆ = a * b * (b * a)⁻¹ := fun a b => by
    rw [commutatorElement_def]; group
  rw [e3, e3, e1, e2]; group

theorem perfect_le {Γ Γg T Y : Subgroup G} (hgΓ : Γg ≤ Γ) (hn : ∀ g ∈ Γ, ∀ h ∈ Γg, g * h * g⁻¹ ∈ Γg)
    (hT : T ≤ Γ) (hs : Group.IsSolvable T) (hΓ : Γ ≤ Γg ⊔ T) (hY : ⁅Y, Y⁆ = Y)
    (hYZ : Y ≤ Γ ⊔ Subgroup.center G) : Y ≤ Γg := by
  have hYΓ : Y ≤ Γ := by
    rw [← hY, Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨g, hg, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hYZ ha)
    obtain ⟨g', hg', z', hz', rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hYZ hb)
    rw [comm_central hz hz', commutatorElement_def]
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hg hg') (Γ.inv_mem hg)) (Γ.inv_mem hg')
  let N : Subgroup Γ := Γg.subgroupOf Γ
  have hNn : N.Normal := ⟨fun a ha g => by
    rw [Subgroup.mem_subgroupOf] at ha ⊢
    exact hn g g.2 a ha⟩
  let π : Γ →* Γ ⧸ N := QuotientGroup.mk' N
  let f : T →* Γ ⧸ N := π.comp (Subgroup.inclusion hT)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨a, ha, b, hb, e⟩ := mem_mul_of_sup
      (fun b hb a ha => hn b (hT hb) a ha) (hΓ γ.2)
    refine ⟨⟨b, hb⟩, ?_⟩
    have haΓ : a ∈ Γ := hgΓ ha
    have e' : γ = ⟨a, haΓ⟩ * Subgroup.inclusion hT ⟨b, hb⟩ := Subtype.ext e
    have h1 : π ⟨a, haΓ⟩ = 1 := by
      show ((⟨a, haΓ⟩ : Γ) : Γ ⧸ N) = 1
      rw [QuotientGroup.eq_one_iff]; exact ha
    show π _ = π γ
    rw [e', map_mul, h1, one_mul]
  have : Group.IsSolvable (Γ ⧸ N) := Group.isSolvable_of_surjective hf
  let Y' : Subgroup Γ := Y.subgroupOf Γ
  have hmap : Y'.map Γ.subtype = Y := by
    rw [Subgroup.subgroupOf_map_subtype]; exact inf_eq_left.2 hYΓ
  have hY' : ⁅Y', Y'⁆ = Y' := by
    apply Subgroup.map_injective Γ.subtype_injective
    rw [Subgroup.map_commutator, hmap, hY]
  let P : Subgroup (Γ ⧸ N) := Y'.map π
  have hP : ⁅P, P⁆ = P := by
    show ⁅Y'.map π, Y'.map π⁆ = Y'.map π
    rw [← Subgroup.map_commutator, hY']
  have hd : ∀ d, P ≤ derivedSeries (Γ ⧸ N) d := by
    intro d
    induction d with
    | zero => exact le_top
    | succ d ih =>
      rw [derivedSeries_succ, ← hP]
      exact (hP.symm ▸ Subgroup.commutator_mono ih ih)
  obtain ⟨d, hd0⟩ := Group.IsSolvable.solvable (G := Γ ⧸ N)
  intro y hy
  have h1 : π ⟨y, hYΓ hy⟩ ∈ P := ⟨⟨y, hYΓ hy⟩, hy, rfl⟩
  have h2 := hd d h1
  rw [hd0, Subgroup.mem_bot] at h2
  have h3 : (⟨y, hYΓ hy⟩ : Γ) ∈ N := (QuotientGroup.eq_one_iff _).1 h2
  exact h3
end grp

theorem no_refl {n t u : ℕ} (hn : n.Prime) (h2 : n ≠ 2) (ht : t.Prime) (hnt : n < t) (h2t : 2 < t)
    (hu : orderOf (u : ZMod t) = n) {k : Type*} [Field k] {ζ : k} (hζ : IsPrimitiveRoot ζ t) (w : k)
    (h : ∀ j : Fin n, ∃ i : Fin n, ζ ^ u ^ i.val * ζ ^ u ^ j.val = w) : False := by
  have : Fact t.Prime := ⟨ht⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  set U : ZMod t := (u : ZMod t) with hUdef
  have hUn : U ^ n = 1 := hu ▸ pow_orderOf_eq_one U
  have hUne : U ≠ 1 := fun e => hn.one_lt.ne' (by rw [← hu, e, orderOf_one])
  have hfin : IsOfFinOrder U := orderOf_pos_iff.1 (hu ▸ hn.pos)
  have hζfin : IsOfFinOrder ζ := orderOf_pos_iff.1 (by rw [← hζ.eq_orderOf]; exact ht.pos)
  choose π hπ using h
  let o : Fin n := ⟨0, hn.pos⟩
  have hc : ∀ j, U ^ (π j).val + U ^ j.val = U ^ (π o).val + 1 := by
    intro j
    have e : ζ ^ (u ^ (π j).val + u ^ j.val) = ζ ^ (u ^ (π o).val + u ^ o.val) := by
      rw [pow_add, pow_add, hπ, hπ]
    rw [hζfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at e
    simpa [o, hUdef] using e
  have hv : ∀ a b : Fin n, U ^ a.val = U ^ b.val → a = b := by
    intro a b e
    rw [hfin.pow_inj_mod, hu, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at e
    exact Fin.ext e
  have hinj : Function.Injective π := by
    intro a b e
    apply hv
    have := hc a
    rw [← hc b, e] at this
    exact add_left_cancel this
  have hbij := Finite.injective_iff_bijective.1 hinj
  have hS : ∑ j : Fin n, U ^ j.val = 0 := by
    have e1 := Fin.sum_univ_eq_sum_range (fun i => U ^ i) n
    have e2 := geom_sum_mul U n
    rw [hUn, sub_self] at e2
    rw [e1]
    exact (mul_eq_zero.1 e2).resolve_right (sub_ne_zero.2 hUne)
  have hS' : ∑ j : Fin n, U ^ (π j).val = 0 := by
    rw [← hS]; exact hbij.sum_comp (fun j : Fin n => U ^ j.val)
  have hsum : (n : ZMod t) * (U ^ (π o).val + 1) = 0 := by
    have := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hc j)
    rw [Finset.sum_add_distrib, hS, hS', add_zero] at this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this.symm
  have hn0 : (n : ZMod t) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact absurd (Nat.le_of_dvd hn.pos hd) (by omega)
  have ha := (mul_eq_zero.1 hsum).resolve_left hn0
  have hneg : U ^ (π o).val = -1 := eq_neg_of_add_eq_zero_left ha
  have hsq : U ^ (2 * (π o).val) = 1 := by
    rw [mul_comm, pow_mul, hneg]; simp
  have hdvd : n ∣ 2 * (π o).val := by
    have := orderOf_dvd_of_pow_eq_one hsq
    rwa [hu] at this
  have hi : (π o).val = 0 := by
    rcases (Nat.Prime.dvd_mul hn).1 hdvd with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hn Nat.prime_two).1 h) h2
    · exact Nat.eq_zero_of_dvd_of_lt h (π o).2
  rw [hi, pow_zero] at hneg
  have h20 : ((2 : ℕ) : ZMod t) = 0 := by
    push_cast
    linear_combination hneg
  rw [ZMod.natCast_eq_zero_iff] at h20
  exact absurd (Nat.le_of_dvd (by norm_num) h20) (by omega)

end DworkFamily.M.PerfectSubgroupSoluble
end
section

open scoped Matrix MatrixGroups

noncomputable section
namespace DworkFamily.M.PerfectSubgroupSoluble

variable {n : ℕ} {k : Type} [Field k]

theorem col_ne (Y : GL (Fin n) k) (j : Fin n) : ∃ i, Y.val i j ≠ 0 := by
  by_contra h
  push Not at h
  have e : (Y⁻¹ * Y).val j j = 1 := by simp
  rw [Units.val_mul, Matrix.mul_apply] at e
  simp [h] at e

theorem inv_diag (x : GL (Fin n) k) (l : Fin n → k) (hl : ∀ j, l j ≠ 0)
    (hx : x.val = Matrix.diagonal l) : (x⁻¹).val = Matrix.diagonal (fun j => (l j)⁻¹) := by
  have h1 : x.val * Matrix.diagonal (fun j => (l j)⁻¹) = 1 := by
    rw [hx, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext j; exact mul_inv_cancel₀ (hl j)
  calc (x⁻¹).val = (x⁻¹).val * (x.val * Matrix.diagonal (fun j => (l j)⁻¹)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, ← Units.val_mul]; simp

theorem refl_of_conj (x Y : GL (Fin n) k) (w : k) (l : Fin n → k) (hl : ∀ j, l j ≠ 0)
    (hx : x.val = Matrix.diagonal l)
    (e : x.val * Matrix.diagonal (fun _ => w) * Y.val = Y.val * (x⁻¹).val) :
    ∀ j, ∃ i, l i * l j = w⁻¹ := by
  intro j
  obtain ⟨i, hi⟩ := col_ne Y j
  refine ⟨i, ?_⟩
  have h := congrFun (congrFun e i) j
  rw [hx, inv_diag x l hl hx, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
    Matrix.mul_diagonal] at h
  have h1 : l i * w = (l j)⁻¹ := by
    have : (l i * w) * Y.val i j = (l j)⁻¹ * Y.val i j := by rw [h]; ring
    exact mul_right_cancel₀ hi this
  have hw : w ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h1
    exact inv_ne_zero (hl j) h1.symm
  have hj := hl j
  field_simp
  rw [mul_comm]
  field_simp at h1
  linear_combination h1

theorem not_conj_mem_unitary_fixed_sup_center {t u p f : ℕ} [CharP k p] (hn : n.Prime) (h2 : n ≠ 2) (ht : t.Prime) (hnt : n < t)
    (h2t : 2 < t) (hu : orderOf (u : ZMod t) = n) (hp : p.Prime) (hpt : p ≡ 1 [MOD t]) {ζ : k}
    (hζ : IsPrimitiveRoot ζ t) (x X : GL (Fin n) k)
    (hx : x.val = Matrix.diagonal (fun j => ζ ^ u ^ j.val)) (F' : GL (Fin n) k →* GL (Fin n) k)
    (hF : ∀ g, (F' g).val = (g⁻¹.val.map (· ^ p ^ f))ᵀ)
    (h : X * x * X⁻¹ ∈ LarsenPink.fix F' ⊔ Subgroup.center _) : False := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero ht.ne_zero
  have hζfin : IsOfFinOrder ζ := orderOf_pos_iff.1 (by rw [← hζ.eq_orderOf]; exact ht.pos)
  have hq0 : p ^ f ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hζq : ζ ^ p ^ f = ζ := by
    have e : p ^ f ≡ 1 [MOD t] := by simpa using hpt.pow f
    have := hζfin.pow_eq_pow_iff_modEq (n := p ^ f) (m := 1)
    rw [← hζ.eq_orderOf] at this
    simpa using this.2 e
  set l : Fin n → k := fun j => ζ ^ u ^ j.val with hldef
  have hl : ∀ j, l j ≠ 0 := fun j => pow_ne_zero _ hζ0
  have hlq : ∀ j, (l j)⁻¹ ^ p ^ f = (l j)⁻¹ := by
    intro j
    rw [inv_pow, hldef]
    show ((ζ ^ u ^ j.val) ^ p ^ f)⁻¹ = _
    rw [← pow_mul, mul_comm, pow_mul, hζq]
  have hxi := inv_diag x l hl hx
  have hFx : F' x = x⁻¹ := by
    apply Units.ext
    rw [hF, hxi]
    ext i j
    by_cases e : i = j
    · subst e; simp [hlq]
    · simp [Matrix.diagonal, e, Ne.symm e, hp.ne_zero]
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.1 h
  have hyF : F' y = y := hy
  obtain ⟨s, hs⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1
    (Subgroup.inv_mem _ hz)
  have hzi : (z⁻¹).val = Matrix.diagonal (fun _ => s) := by rw [← hs]; rfl
  have hFz : (F' z).val = Matrix.diagonal (fun _ => s ^ p ^ f) := by
    rw [hF, hzi]
    ext i j
    by_cases e : i = j
    · subst e; simp
    · simp [Matrix.diagonal, e, Ne.symm e, hp.ne_zero]
  set c : GL (Fin n) k := z⁻¹ * F' z with hc
  have hcv : c.val = Matrix.diagonal (fun _ => s * s ^ p ^ f) := by
    rw [hc, Units.val_mul, hzi, hFz, Matrix.diagonal_mul_diagonal]
  have hcc : c ∈ Subgroup.center (GL (Fin n) k) :=
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2
      ⟨s * s ^ p ^ f, by rw [hcv]; rfl⟩
  have e2 : y * F' z = F' X * x⁻¹ * (F' X)⁻¹ := by
    have := congrArg F' e
    rwa [map_mul, map_mul, map_mul, map_inv, hFx, hyF] at this
  have hyz : y = X * x * X⁻¹ * z⁻¹ := by rw [← e]; group
  have e3 : X * x * X⁻¹ * c = F' X * x⁻¹ * (F' X)⁻¹ := by
    rw [← e2, hyz, hc]; group
  set Y : GL (Fin n) k := X⁻¹ * F' X with hY
  have cX : c * X = X * c := (Subgroup.mem_center_iff.1 hcc X).symm ▸ rfl
  have e4 : x * c * Y = Y * x⁻¹ := by
    have : X * (x * c * Y) = X * (Y * x⁻¹) := by
      calc X * (x * c * Y) = (X * x * X⁻¹ * (X * c)) * (X⁻¹ * F' X) := by rw [hY]; group
        _ = (X * x * X⁻¹ * c) * X * (X⁻¹ * F' X) := by rw [← cX]; group
        _ = F' X * x⁻¹ * (F' X)⁻¹ * F' X := by rw [e3]; group
        _ = X * (Y * x⁻¹) := by rw [hY]; group
    exact mul_left_cancel this
  have e5 : x.val * Matrix.diagonal (fun _ => s * s ^ p ^ f) * Y.val = Y.val * (x⁻¹).val := by
    have h6 : (x * c * Y).val = (Y * x⁻¹).val := by rw [e4]
    have h7 : (x * c * Y).val = x.val * c.val * Y.val := rfl
    rw [h7, hcv] at h6
    exact h6
  exact no_refl hn h2 ht hnt h2t hu hζ _ (refl_of_conj x Y _ l hl hx e5)

theorem f_eq_one [IsAlgClosed k] {p f : ℕ} [CharP k p] (hp : p.Prime) (hp3 : 3 ≤ p) (hf : f ≠ 0)
    (h : ∀ a : k, a ≠ 0 → a ^ p ^ f = a → (a + a⁻¹) ^ p = a + a⁻¹) : f = 1 := by
  by_contra hf1
  have : Fact p.Prime := ⟨hp⟩
  have hf2 : 2 ≤ f := by omega
  have hpp : p ^ 2 ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf2
  set N := p ^ f - 1 with hN
  have hNq : N + 1 = p ^ f := by
    have : 0 < p ^ f := pow_pos hp.pos f
    omega
  have norms_le_uniformBound : p + 1 < N := by nlinarith
  have hNk : NeZero (N : k) := by
    refine ⟨fun e => ?_⟩
    have e1 : ((N + 1 : ℕ) : k) = 1 := by push_cast; rw [e, zero_add]
    rw [hNq, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hf, eq_comm] at e1
    exact one_ne_zero e1
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  obtain ⟨a, ha⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k N
  have ha0 : a ≠ 0 := ha.ne_zero hN0
  have haq : a ^ p ^ f = a := by rw [← hNq, pow_succ, ha.pow_eq_one, one_mul]
  have h1 := h a ha0 haq
  rw [add_pow_char, inv_pow] at h1
  set b := a ^ p with hb
  have hb0 : b ≠ 0 := pow_ne_zero _ ha0
  have h3 : (b - a) * (a * b - 1) = 0 := by
    field_simp at h1
    linear_combination h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have h5 : a ^ (p - 1) = 1 := by
      have : a ^ (p - 1) * a = 1 * a := by
        rw [← pow_succ, one_mul, Nat.sub_add_cancel hp.pos]; exact sub_eq_zero.1 h4
      exact mul_right_cancel₀ ha0 this
    have := Nat.le_of_dvd (by omega) (ha.dvd_of_pow_eq_one _ h5)
    omega
  · have h5 : a ^ (p + 1) = 1 := by
      rw [pow_succ, mul_comm]; exact sub_eq_zero.1 h4
    have := Nat.le_of_dvd (by omega) (ha.dvd_of_pow_eq_one _ h5)
    omega

theorem diag_trace {p q : ℕ} [CharP k p] (hp : p.Prime) (hq : q ≠ 0) (hn : 2 ≤ n)
    (h : ∀ d : GL (Fin n) k, (∀ i j, d.val i j ^ q = d.val i j) → d.val.det = 1 →
      d.val.trace ^ p = d.val.trace) :
    ∀ a : k, a ≠ 0 → a ^ q = a → (a + a⁻¹) ^ p = a + a⁻¹ := by
  intro a ha haq
  have : Fact p.Prime := ⟨hp⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let v : Fin n → k := fun j => if j = i0 then a else if j = i1 then a⁻¹ else 1
  let v' : Fin n → k := fun j => if j = i0 then a⁻¹ else if j = i1 then a else 1
  have hvv : ∀ j, v j * v' j = 1 := by
    intro j; simp only [v, v']; split_ifs <;> simp [ha]
  have hvv' : ∀ j, v' j * v j = 1 := fun j => by rw [mul_comm]; exact hvv j
  let d : GL (Fin n) k := ⟨Matrix.diagonal v, Matrix.diagonal v',
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext j; exact hvv j,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext j; exact hvv' j⟩
  have hv0 : v i0 = a := by simp [v]
  have hv1 : v i1 = a⁻¹ := by simp [v, Ne.symm h01]
  have hentry : ∀ i j, d.val i j ^ q = d.val i j := by
    intro i j
    show (Matrix.diagonal v i j) ^ q = Matrix.diagonal v i j
    by_cases e : i = j
    · subst e
      simp only [Matrix.diagonal_apply_eq, v]
      split_ifs
      · exact haq
      · rw [inv_pow, haq]
      · simp
    · simp [Matrix.diagonal_apply_ne _ e, hq]
  have hdet : d.val.det = 1 := by
    show (Matrix.diagonal v).det = 1
    rw [Matrix.det_diagonal, Fintype.prod_eq_mul i0 i1 h01, hv0, hv1, mul_inv_cancel₀ ha]
    intro x hx
    simp [v, hx.1, hx.2]
  have htr : d.val.trace = ((n - 2 : ℕ) : k) + (a + a⁻¹) := by
    show (Matrix.diagonal v).trace = _
    have e : ∀ j, v j = 1 + (if j = i0 then a - 1 else 0) + (if j = i1 then a⁻¹ - 1 else 0) := by
      intro j
      by_cases e0 : j = i0
      · subst e0; simp [hv0, h01]
      · by_cases e1 : j = i1
        · subst e1; simp [hv1, e0]
        · simp [v, e0, e1]
    rw [Matrix.trace_diagonal, Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Nat.cast_sub hn]
    push_cast
    ring
  have h1 := h d hentry hdet
  rw [htr, add_pow_char] at h1
  have hc : (((n - 2 : ℕ) : k)) ^ p = ((n - 2 : ℕ) : k) := by
    rw [← frobenius_def p, map_natCast]
  rw [hc] at h1
  exact add_left_cancel h1

end DworkFamily.M.PerfectSubgroupSoluble
end
end
section

open scoped Matrix MatrixGroups

noncomputable section
namespace DworkFamily.M.PerfectSubgroupSoluble
open LarsenPink (Mono)

variable {n : ℕ} {k : Type} [Field k]

theorem mono_unique {g : GL (Fin n) k} {τ τ' : Equiv.Perm (Fin n)} (h : Mono g τ) (h' : Mono g τ') :
    τ = τ' := by
  refine Equiv.ext fun j => ?_
  obtain ⟨i, hi⟩ := col_ne g j
  have a : i = τ j := by_contra fun e => hi (h i j e)
  have b : i = τ' j := by_contra fun e => hi (h' i j e)
  rw [← a, ← b]

theorem mono_mul {g h : GL (Fin n) k} {τ τ' : Equiv.Perm (Fin n)} (h1 : Mono g τ) (h2 : Mono h τ') :
    Mono (g * h) (τ * τ') := by
  intro i j hij
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases e : l = τ' j
  · subst e
    rw [h1 i _ hij, zero_mul]
  · rw [h2 l j e, mul_zero]

theorem mono_one : Mono (1 : GL (Fin n) k) 1 := by
  intro i j hij
  exact Matrix.one_apply_ne hij

theorem mono_inv {g : GL (Fin n) k} {τ τ' : Equiv.Perm (Fin n)} (h : Mono g τ) (h' : Mono g⁻¹ τ') :
    τ' = τ⁻¹ := by
  have h1 := mono_mul h' h
  rw [inv_mul_cancel] at h1
  exact eq_inv_of_mul_eq_one_left (mono_unique h1 mono_one)

theorem shift {t u : ℕ} (hn : n.Prime) (ht : t.Prime) (hu : orderOf (u : ZMod t) = n) {ζ : k}
    (hζ : IsPrimitiveRoot ζ t) {x φ : GL (Fin n) k} {σ : Equiv.Perm (Fin n)}
    (hx : x.val = Matrix.diagonal (fun j => ζ ^ u ^ j.val)) (hφ : Mono φ σ)
    (hφx : φ * x * φ⁻¹ = x ^ u) (j : Fin n) : (σ j).val + 1 ≡ j.val [MOD n] := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero ht.ne_zero
  have hζfin : IsOfFinOrder ζ := orderOf_pos_iff.1 (by rw [← hζ.eq_orderOf]; exact ht.pos)
  have hfin : IsOfFinOrder (u : ZMod t) := orderOf_pos_iff.1 (hu ▸ hn.pos)
  have e1 : φ * x = x ^ u * φ := by rw [← hφx]; group
  have e2 : φ.val * x.val = (x ^ u).val * φ.val := congrArg Units.val e1
  have e3 : (x ^ u).val = Matrix.diagonal (fun j => (ζ ^ u ^ j.val) ^ u) := by
    rw [Units.val_pow_eq_pow_val, hx, Matrix.diagonal_pow]; rfl
  rw [e3, hx] at e2
  have h := congrFun (congrFun e2 (σ j)) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  obtain ⟨i, hi⟩ := col_ne φ j
  have a : i = σ j := by_contra fun e => hi (hφ i j e)
  subst a
  have h1 : ζ ^ u ^ j.val = ζ ^ u ^ ((σ j).val + 1) := by
    have := mul_left_cancel₀ hi (by rw [h, mul_comm] : φ.val (σ j) j * ζ ^ u ^ j.val =
      φ.val (σ j) j * (ζ ^ u ^ (σ j).val) ^ u)
    rw [this, ← pow_mul, pow_succ]
  rw [hζfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at h1
  push_cast at h1
  rw [hfin.pow_eq_pow_iff_modEq, hu] at h1
  exact h1.symm

theorem mono_case (hn : n.Prime) (Γ Γg : Subgroup (GL (Fin n) k)) (hgΓ : Γg ≤ Γ)
    (hnorm : ∀ g ∈ Γ, ∀ h ∈ Γg, g * h * g⁻¹ ∈ Γg) (hall : ∀ g ∈ Γ, ∃ τ, Mono g τ)
    {φ : GL (Fin n) k} {σ : Equiv.Perm (Fin n)} (hφΓ : φ ∈ Γ) (hφ : Mono φ σ)
    (hσ : ∀ j, (σ j).val + 1 ≡ j.val [MOD n]) :
    (∀ g ∈ Γg, ∀ i j, i ≠ j → g.val i j = 0) ∨
    ((∀ g ∈ Γg, ∃ τ, Mono g τ) ∧ ∀ i j : Fin n, ∃ g ∈ Γg, ∃ τ, Mono g τ ∧ τ i = j) := by
  let R : Fin n → Fin n → Prop := fun i j => ∃ g ∈ Γg, ∃ τ, Mono g τ ∧ τ i = j
  have Rrefl : ∀ i, R i i := fun i => ⟨1, Γg.one_mem, 1, mono_one, rfl⟩
  have Rsymm : ∀ {i j}, R i j → R j i := by
    rintro i j ⟨g, hg, τ, hτ, rfl⟩
    obtain ⟨τ', hτ'⟩ := hall _ (hgΓ (Γg.inv_mem hg))
    refine ⟨g⁻¹, Γg.inv_mem hg, τ', hτ', ?_⟩
    rw [mono_inv hτ hτ']; simp
  have Rtrans : ∀ {i j l}, R i j → R j l → R i l := by
    rintro i j l ⟨g, hg, τ, hτ, rfl⟩ ⟨g', hg', τ', hτ', rfl⟩
    exact ⟨g' * g, Γg.mul_mem hg' hg, τ' * τ, mono_mul hτ' hτ, rfl⟩
  have Rsh : ∀ {i j}, R i j → R (σ i) (σ j) := by
    rintro i j ⟨g, hg, τ, hτ, rfl⟩
    obtain ⟨σ', hσ'⟩ := hall _ (Γ.inv_mem hφΓ)
    refine ⟨φ * g * φ⁻¹, hnorm φ hφΓ g hg, σ * τ * σ', mono_mul (mono_mul hφ hτ) hσ', ?_⟩
    rw [mono_inv hφ hσ']; simp
  have hn0 : 0 < n := hn.pos
  let a : ℕ → Fin n := fun c => ⟨c % n, Nat.mod_lt _ hn0⟩
  have hs : ∀ c, σ (a (c + 1)) = a c := by
    intro c
    apply Fin.ext
    have h1 : (σ (a (c + 1))).val + 1 ≡ c + 1 [MOD n] := (hσ (a (c + 1))).trans (Nat.mod_modEq _ _)
    have h2 := Nat.ModEq.add_right_cancel' 1 h1
    have h3 : (σ (a (c + 1))).val % n = c % n := h2
    rwa [Nat.mod_eq_of_lt (σ (a (c + 1))).2] at h3
  have ha : ∀ i : Fin n, a i.val = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.2)
  by_cases htriv : ∀ i j, R i j → i = j
  · left
    intro g hg i j hij
    obtain ⟨τ, hτ⟩ := hall g (hgΓ hg)
    have h1 : ∀ j, τ j = j := fun j => (htriv j (τ j) ⟨g, hg, τ, hτ, rfl⟩).symm
    exact hτ i j (by rw [h1]; exact hij)
  right
  refine ⟨fun g hg => hall g (hgΓ hg), ?_⟩
  push Not at htriv
  obtain ⟨i₀, j₀, hR, hne⟩ := htriv
  have hdown : ∀ m c d, R (a (c + m)) (a (d + m)) → R (a c) (a d) := by
    intro m
    induction m with
    | zero => exact fun c d h => h
    | succ m ih =>
      intro c d h
      apply ih
      have := Rsh h
      rwa [← add_assoc, ← add_assoc, hs, hs] at this
  have hper : ∀ c m, a (c + n * m) = a c := fun c m => Fin.ext (Nat.add_mul_mod_self_left c n m)
  obtain ⟨c₀, e, he0, hen, hc₀⟩ : ∃ c₀ e, 0 < e ∧ e < n ∧ R (a c₀) (a (c₀ + e)) := by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : i₀.val ≠ j₀.val) with h | h
    · refine ⟨i₀.val, j₀.val - i₀.val, by omega, by have := j₀.2; omega, ?_⟩
      rw [show i₀.val + (j₀.val - i₀.val) = j₀.val by omega, ha, ha]; exact hR
    · refine ⟨j₀.val, i₀.val - j₀.val, by omega, by have := i₀.2; omega, ?_⟩
      rw [show j₀.val + (i₀.val - j₀.val) = i₀.val by omega, ha, ha]; exact Rsymm hR
  have hstep : ∀ c, R (a c) (a (c + e)) := by
    intro c
    have h1 : c + 1 ≤ n * (c + 1) := Nat.le_mul_of_pos_left _ hn0
    apply hdown (c₀ + n * (c + 1) - c)
    rw [show c + (c₀ + n * (c + 1) - c) = c₀ + n * (c + 1) by omega,
      show c + e + (c₀ + n * (c + 1) - c) = (c₀ + e) + n * (c + 1) by omega, hper, hper]
    exact hc₀
  have hmul : ∀ s c, R (a c) (a (c + e * s)) := by
    intro s
    induction s with
    | zero => exact fun c => Rrefl _
    | succ s ih =>
      intro c
      have := hstep (c + e * s)
      rw [add_assoc, ← Nat.mul_succ] at this
      exact Rtrans (ih c) this
  have hcop : Nat.Coprime e n :=
    ((Nat.Prime.coprime_iff_not_dvd hn).2 (Nat.not_dvd_of_pos_of_lt he0 hen)).symm
  obtain ⟨s₀, hs₀⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hn.one_lt
  intro i j
  have h1 : e * s₀ ≡ 1 [MOD n] := by
    show e * s₀ % n = 1 % n
    rw [hs₀.2, Nat.mod_eq_of_lt hn.one_lt]
  have h2 : i.val + e * (s₀ * (j.val + n - i.val)) ≡ j.val [MOD n] := by
    have h3 := (h1.mul_right (j.val + n - i.val)).add_left i.val
    rw [one_mul, show i.val + (j.val + n - i.val) = j.val + n by have := i.2; omega, mul_assoc] at h3
    exact h3.trans (by simp [Nat.ModEq])
  have h4 := hmul (s₀ * (j.val + n - i.val)) i.val
  have h5 : a (i.val + e * (s₀ * (j.val + n - i.val))) = j := by
    apply Fin.ext
    have : (i.val + e * (s₀ * (j.val + n - i.val))) % n = j.val % n := h2
    show _ % n = _
    rw [this, Nat.mod_eq_of_lt j.2]
  rw [h5, ha] at h4
  exact h4

end DworkFamily.M.PerfectSubgroupSoluble
end
end
section

open scoped Matrix MatrixGroups

noncomputable section
namespace DworkFamily.F.DiagonalTraceField
open DworkFamily.M.PerfectSubgroupSoluble

variable {n : ℕ} {k : Type} [Field k]

theorem scale_eq {t u A : ℕ} (hn : n.Prime) (ht : t.Prime) (hnt : n < t)
    (hu : orderOf (u : ZMod t) = n) {ζ : k} (hζ : IsPrimitiveRoot ζ t) (w : k)
    (hA : (A : ZMod t) ≠ 0)
    (h : ∀ j : Fin n, ∃ i : Fin n, ζ ^ u ^ i.val * w = ζ ^ (A * u ^ j.val)) :
    ∃ m : ℕ, (A : ZMod t) = (u : ZMod t) ^ m := by
  have : Fact t.Prime := ⟨ht⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  set U : ZMod t := (u : ZMod t) with hUdef
  have hUn : U ^ n = 1 := hu ▸ pow_orderOf_eq_one U
  have hUne : U ≠ 1 := fun e => hn.one_lt.ne' (by rw [← hu, e, orderOf_one])
  have hfin : IsOfFinOrder U := orderOf_pos_iff.1 (hu ▸ hn.pos)
  have hζfin : IsOfFinOrder ζ := orderOf_pos_iff.1 (by rw [← hζ.eq_orderOf]; exact ht.pos)
  choose π hπ using h
  let o : Fin n := ⟨0, hn.pos⟩
  have hc : ∀ j, U ^ (π j).val + A = A * U ^ j.val + U ^ (π o).val := by
    intro j
    have e : ζ ^ (u ^ (π j).val + A) = ζ ^ (A * u ^ j.val + u ^ (π o).val) := by
      have ho : ζ ^ u ^ (π o).val * w = ζ ^ A := by simpa [o] using hπ o
      rw [pow_add, pow_add, ← ho, ← hπ j]; ring
    rw [hζfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at e
    simpa [hUdef] using e
  have hv : ∀ a b : Fin n, U ^ a.val = U ^ b.val → a = b := by
    intro a b e
    rw [hfin.pow_inj_mod, hu, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at e
    exact Fin.ext e
  have hinj : Function.Injective π := by
    intro a b e
    apply hv
    have h1 := hc a
    rw [e, hc b] at h1
    exact (mul_left_cancel₀ hA (add_right_cancel h1)).symm
  have hbij := Finite.injective_iff_bijective.1 hinj
  have hS : ∑ j : Fin n, U ^ j.val = 0 := by
    have e1 := Fin.sum_univ_eq_sum_range (fun i => U ^ i) n
    have e2 := geom_sum_mul U n
    rw [hUn, sub_self] at e2
    rw [e1]
    exact (mul_eq_zero.1 e2).resolve_right (sub_ne_zero.2 hUne)
  have hS' : ∑ j : Fin n, U ^ (π j).val = 0 := by
    rw [← hS]; exact hbij.sum_comp (fun j : Fin n => U ^ j.val)
  have hsum : (n : ZMod t) * ((A : ZMod t) - U ^ (π o).val) = 0 := by
    have := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hc j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hS, hS'] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linear_combination this
  have hn0 : (n : ZMod t) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact absurd (Nat.le_of_dvd hn.pos hd) (by omega)
  exact ⟨_, sub_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_left hn0)⟩

theorem eig (F' : GL (Fin n) k →* GL (Fin n) k) (X x z y : GL (Fin n) k) (l m : Fin n → k) (w : k)
    (hx : x.val = Matrix.diagonal l) (hFx : (F' x).val = Matrix.diagonal m) (hyF : F' y = y)
    (e : y * z = X * x * X⁻¹) (hcv : (z⁻¹ * F' z).val = Matrix.diagonal (fun _ => w)) :
    ∀ j, ∃ i, l i * w = m j := by
  set c : GL (Fin n) k := z⁻¹ * F' z with hc
  have hcc : c ∈ Subgroup.center (GL (Fin n) k) :=
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 ⟨w, by rw [hcv]; rfl⟩
  have e2 : y * F' z = F' X * F' x * (F' X)⁻¹ := by
    have := congrArg F' e
    rwa [map_mul, map_mul, map_mul, map_inv, hyF] at this
  have hyz : y = X * x * X⁻¹ * z⁻¹ := by rw [← e]; group
  have e3 : X * x * X⁻¹ * c = F' X * F' x * (F' X)⁻¹ := by
    rw [← e2, hyz, hc]; group
  set Y : GL (Fin n) k := X⁻¹ * F' X with hY
  have cX : c * X = X * c := (Subgroup.mem_center_iff.1 hcc X).symm ▸ rfl
  have e4 : x * c * Y = Y * F' x := by
    have : X * (x * c * Y) = X * (Y * F' x) := by
      calc X * (x * c * Y) = (X * x * X⁻¹ * (X * c)) * (X⁻¹ * F' X) := by rw [hY]; group
        _ = (X * x * X⁻¹ * c) * X * (X⁻¹ * F' X) := by rw [← cX]; group
        _ = F' X * F' x * (F' X)⁻¹ * F' X := by rw [e3]; group
        _ = X * (Y * F' x) := by rw [hY]; group
    exact mul_left_cancel this
  have e5 : x.val * Matrix.diagonal (fun _ => w) * Y.val = Y.val * Matrix.diagonal m := by
    have h6 : (x * c * Y).val = (Y * F' x).val := by rw [e4]
    have h7 : (x * c * Y).val = x.val * c.val * Y.val := rfl
    have h8 : (Y * F' x).val = Y.val * (F' x).val := rfl
    rw [h7, h8, hcv, hFx] at h6
    exact h6
  intro j
  obtain ⟨i, hi⟩ := col_ne Y j
  refine ⟨i, ?_⟩
  have h := congrFun (congrFun e5 i) j
  rw [hx, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  exact mul_right_cancel₀ hi (by rw [h]; ring)

theorem p_ne {p t : ℕ} [CharP k p] (hp : p.Prime) (ht : t.Prime) {ζ : k}
    (hζ : IsPrimitiveRoot ζ t) : (p : ZMod t) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro e
  rw [ZMod.natCast_eq_zero_iff] at e
  have e1 : p = t := (Nat.prime_dvd_prime_iff_eq hp ht).1 (by
    exact (Nat.prime_dvd_prime_iff_eq ht hp).1 e ▸ dvd_rfl)
  subst e1
  have h1 : (ζ - 1) ^ p = 0 := by rw [sub_pow_char, hζ.pow_eq_one, one_pow, sub_self]
  exact hζ.ne_one ht.one_lt (sub_eq_zero.1 ((pow_eq_zero_iff ht.ne_zero).1 h1))

theorem dmap {Q : ℕ} (hQ : Q ≠ 0) (v : Fin n → k) :
    (Matrix.diagonal v).map (fun a : k => a ^ Q) = Matrix.diagonal (fun j => v j ^ Q) := by
  ext i j
  by_cases e : i = j
  · subst e; simp
  · simp [Matrix.diagonal_apply_ne _ e, hQ]

theorem kind_pos {t u p ff : ℕ} [CharP k p] (hn : n.Prime) (ht : t.Prime) (hnt : n < t)
    (hu : orderOf (u : ZMod t) = n) (hp : p.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ t)
    (hne : ∀ a b : ℕ, (p : ZMod t) ^ a * (u : ZMod t) ^ b ≠ -1)
    (hin : ∀ a b : ℕ, (p : ZMod t) ^ a = (u : ZMod t) ^ b → (p : ZMod t) ^ a = 1)
    (x X : GL (Fin n) k) (hx : x.val = Matrix.diagonal (fun j => ζ ^ u ^ j.val))
    (F' : GL (Fin n) k →* GL (Fin n) k) (hK : LarsenPink.Kind (p ^ ff) F')
    (h : X * x * X⁻¹ ∈ LarsenPink.fix F' ⊔ Subgroup.center _) :
    (∀ g, (F' g).val = g.val.map (· ^ p ^ ff)) ∧ (p : ZMod t) ^ ff = 1 := by
  have : Fact t.Prime := ⟨ht⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero ht.ne_zero
  have hq0 : p ^ ff ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hp0 := p_ne hp ht hζ
  set l : Fin n → k := fun j => ζ ^ u ^ j.val with hldef
  have hl : ∀ j, l j ≠ 0 := fun j => pow_ne_zero _ hζ0
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.1 h
  have hyF : F' y = y := hy
  obtain ⟨s, hs⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1
    (Subgroup.inv_mem _ hz)
  obtain ⟨s', hs'⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  have hzi : (z⁻¹).val = Matrix.diagonal (fun _ => s) := by rw [← hs]; rfl
  have hzv : z.val = Matrix.diagonal (fun _ => s') := by rw [← hs']; rfl
  rcases hK with hK | hK
  · refine ⟨hK, ?_⟩
    have hFx : (F' x).val = Matrix.diagonal (fun j => l j ^ p ^ ff) := by
      rw [hK, hx, dmap hq0]
    have hFz : (F' z).val = Matrix.diagonal (fun _ => s' ^ p ^ ff) := by
      rw [hK, hzv, dmap hq0]
    have hcv : (z⁻¹ * F' z).val = Matrix.diagonal (fun _ => s * s' ^ p ^ ff) := by
      rw [Units.val_mul, hzi, hFz, Matrix.diagonal_mul_diagonal]
    have h1 := eig F' X x z y l _ _ hx hFx hyF e hcv
    obtain ⟨m, hm⟩ := scale_eq (A := p ^ ff) hn ht hnt hu hζ (s * s' ^ p ^ ff)
      (by push_cast; exact pow_ne_zero _ hp0) (fun j => by
        obtain ⟨i, hi⟩ := h1 j
        refine ⟨i, ?_⟩
        have e1 : ζ ^ u ^ i.val * (s * s' ^ p ^ ff) = l j ^ p ^ ff := hi
        rw [e1, hldef]
        show (ζ ^ u ^ j.val) ^ p ^ ff = _
        rw [← pow_mul, mul_comm])
    exact hin ff m (by push_cast at hm; exact hm)
  · exfalso
    have hxi := inv_diag x l hl hx
    have hFx : (F' x).val = Matrix.diagonal (fun j => (l j)⁻¹ ^ p ^ ff) := by
      rw [hK, hxi, dmap hq0, Matrix.diagonal_transpose]
    have hFz : (F' z).val = Matrix.diagonal (fun _ => s ^ p ^ ff) := by
      rw [hK, hzi, dmap hq0, Matrix.diagonal_transpose]
    have hcv : (z⁻¹ * F' z).val = Matrix.diagonal (fun _ => s * s ^ p ^ ff) := by
      rw [Units.val_mul, hzi, hFz, Matrix.diagonal_mul_diagonal]
    have h1 := eig F' X x z y l _ _ hx hFx hyF e hcv
    have hA : (((t - 1) * p ^ ff : ℕ) : ZMod t) = -(p : ZMod t) ^ ff := by
      rw [Nat.cast_mul, Nat.cast_sub ht.one_lt.le]
      simp
    obtain ⟨m, hm⟩ := scale_eq (A := (t - 1) * p ^ ff) hn ht hnt hu hζ (s * s ^ p ^ ff)
      (by rw [hA]; exact neg_ne_zero.2 (pow_ne_zero _ hp0)) (fun j => by
        obtain ⟨i, hi⟩ := h1 j
        refine ⟨i, ?_⟩
        have e1 : ζ ^ u ^ i.val * (s * s ^ p ^ ff) = (l j)⁻¹ ^ p ^ ff := hi
        have e2 : (l j)⁻¹ = l j ^ (t - 1) := by
          have e3 : l j ^ (t - 1) * l j = 1 := by
            rw [← pow_succ, Nat.sub_add_cancel ht.one_lt.le]
            show (ζ ^ u ^ j.val) ^ t = 1
            rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          exact (eq_inv_of_mul_eq_one_left e3).symm
        rw [e1, e2]
        show ((ζ ^ u ^ j.val) ^ (t - 1)) ^ p ^ ff = _
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring)
    rw [hA] at hm
    have hUn : (u : ZMod t) ^ n = 1 := hu ▸ pow_orderOf_eq_one _
    refine hne ff ((n - 1) * m) ?_
    have e3 : (u : ZMod t) ^ m * (u : ZMod t) ^ ((n - 1) * m) = 1 := by
      rw [← pow_add, show m + (n - 1) * m = n * m by
        obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by have := hn.pos; omega⟩
        simp; ring, pow_mul, hUn, one_pow]
    linear_combination (-(u : ZMod t) ^ ((n - 1) * m)) * hm - e3

end DworkFamily.F.DiagonalTraceField
end
end
