import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {K : Type} [Field K] {n k : ℕ}

def PartialUnipotentSubgroup (n j : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n) K) where
  carrier := {γ | ∀ a b : Fin n, j ≤ a → b ≤ a → γ.val a b = if a = b then 1 else 0}
  one_mem' := fun a b _ _ => by simp [Matrix.one_apply]
  mul_mem' := by
    intro x y hx hy a b ha hb
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [hx a a ha le_rfl, hy a b ha hb]; simp
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h | h
      · rw [hx a c ha h.le, if_neg hc.symm, zero_mul]
      · rw [hy c b (ha.trans h.le) (hb.trans h.le), if_neg (hb.trans_lt h).ne', mul_zero]
    · simp
  inv_mem' := by
    intro x hx a
    induction a using WellFoundedGT.induction with
    | ind a ih =>
      intro b ha hb
      have := congrFun (congrFun x.mul_inv a) b
      rw [Matrix.mul_apply, Finset.sum_eq_single a, hx a a ha le_rfl, if_pos rfl, one_mul, Matrix.one_apply] at this
      · exact this
      · intro c _ hc
        rcases lt_or_gt_of_ne hc with h | h
        · rw [hx a c ha h.le, if_neg hc.symm, zero_mul]
        · rw [ih c h b (ha.trans h.le) (hb.trans h.le), if_neg (hb.trans_lt h).ne', mul_zero]
      · simp

theorem unipotent_eq_partialUnipotentSubgroup_zero : UpperUnitriangularSubgroup₂ n K = PartialUnipotentSubgroup n 0 K := by
  rw [← Subgroup.closure_eq (PartialUnipotentSubgroup n 0 K), UpperUnitriangularSubgroup₂]
  congr 1
  ext x
  exact ⟨fun h a b _ => h a b, fun h a b => h a b (Nat.zero_le _)⟩

theorem partialUnipotentSubgroup_mono {i j : ℕ} (h : i ≤ j) : PartialUnipotentSubgroup n i K ≤ PartialUnipotentSubgroup n j K := fun _ hx a b ha => hx a b (h.trans ha)

theorem isMirabolicMatrix_iff_mem_partialUnipotentSubgroup (x : GL (Fin (k + 1)) K) : IsMirabolicMatrix x ↔ x ∈ PartialUnipotentSubgroup (k + 1) k K := by
  refine ⟨fun h a b ha _ => ?_, fun h b => ?_⟩
  · obtain rfl : a = Fin.last k := Fin.last_le_iff.1 ha
    rw [h b]; simp only [eq_comm]
  · rw [h _ b le_rfl (Fin.le_last b)]; simp only [eq_comm]

theorem conj_mem_partialUnipotentSubgroup_zero {j : ℕ} {x u : GL (Fin n) K} (hx : x ∈ PartialUnipotentSubgroup n j K) (hu : u ∈ PartialUnipotentSubgroup n 0 K)
    (h : ∀ a b : Fin n, a ≠ b → (b : ℕ) < j → u.val a b = 0) : x * u * x⁻¹ ∈ PartialUnipotentSubgroup n 0 K := by
  intro a b _ hb
  by_cases ha : j ≤ a
  · exact mul_mem (mul_mem hx (partialUnipotentSubgroup_mono (Nat.zero_le j) hu)) (inv_mem hx) a b ha hb
  have e : (x * u * x⁻¹).val = 1 + x.val * (u.val - 1) * x⁻¹.val := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]; abel
  rw [e, Matrix.add_apply, Matrix.one_apply, add_eq_left, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  have hb' : (b : ℕ) ≤ a := hb
  by_cases hd : j ≤ d
  · have : b < d := by show (b : ℕ) < d; omega
    rw [inv_mem hx d b hd this.le, if_neg this.ne', mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
    intro c _
    rw [Matrix.sub_apply, Matrix.one_apply]
    by_cases hc : c = d
    · subst hc; rw [hu c c (Nat.zero_le _) le_rfl]; simp
    · rw [h c d hc (by omega)]; simp [hc]

theorem exists_gl_val_eq_one_add_single (b c : Fin n) (h : b ≠ c) (y : K) : ∃ u : GL (Fin n) K, u.val = 1 + Matrix.single b c y :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection b c y) (by rw [Matrix.det_transvection_of_ne _ _ h]; simp), rfl⟩

theorem superdiagonal_sum_conj_elementary (j : Fin k) {x u : GL (Fin (k + 1)) K} (hx : x ∈ PartialUnipotentSubgroup (k + 1) (j + 1) K) (b : Fin (k + 1)) (hb : b ≤ j.castSucc) (y : K)
    (hu : u.val = 1 + Matrix.single b j.succ y) : ∑ i : Fin k, (x * u * x⁻¹).val i.castSucc i.succ = x.val j.castSucc b * y := by
  have e : ∀ p q, (x * u * x⁻¹).val p q = (if p = q then 1 else 0) + x.val p b * y * x⁻¹.val j.succ q := by
    intro p q
    rw [Units.val_mul, Units.val_mul, hu, mul_add, add_mul, mul_one, Units.mul_inv, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Finset.sum_eq_single j.succ, Matrix.mul_single_apply_same]
    · intro d _ hd
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hd, zero_mul]
    · simp
  have hb' : (b : ℕ) ≤ j := hb
  rw [Finset.sum_eq_single j]
  · rw [e, if_neg (Fin.castSucc_lt_succ).ne, inv_mem hx j.succ j.succ le_rfl le_rfl]; simp
  · intro i _ hi
    rw [e, if_neg (Fin.castSucc_lt_succ).ne, zero_add]
    rcases lt_or_gt_of_ne hi with h | h
    · rw [inv_mem hx j.succ i.succ le_rfl (Fin.succ_le_succ_iff.2 h.le), if_neg (by simpa using hi.symm), mul_zero]
    · have : b < i.castSucc := by show (b : ℕ) < i; have : (j : ℕ) < i := h; omega
      rw [hx i.castSucc b h this.le, if_neg this.ne']; simp
  · simp

variable {ka : Type} [Field ka] [Algebra ka K] {Om : Type} [Field Om]

theorem exists_local_character_ne_one (f1 : F1) (f2 : F2) {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) :
    ∃ (V : P ka K) (y : K), ψ (om (Pi.single V y)) ≠ 1 := by
  obtain ⟨V⟩ : Nonempty (P ka K) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨a, b⟩ := (f2 ka K Om gen K0 om ψ 0 fr Unit).1 1
    have := (f1 ka K Om gen K0 om ψ 0 fr Unit _ a).2.2.1 1 (fun u _ => by
      unfold pr
      rw [Subsingleton.elim (fun V => _) (0 : P ka K → K)]; simp)
    rw [this] at b
    simp at b
  have w := fr.2.2.2.2.1.2.2.2.2.2.1
  have h1 := mt (w (K0 + Finsupp.single V 1)).1 (fun h => by have := h V; simp at this)
  push Not at h1
  obtain ⟨a, ha, h0⟩ := h1
  have h2 := (w K0).2 le_rfl (a - Pi.single V (a V)) (fun V' t ht => by
    by_cases e : V' = V
    · subst e; simp
    · have := ha V' t ht
      simpa [e, Ne.symm e] using this)
  rw [map_sub, sub_eq_zero] at h2
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 fr.2.2.2.2.2
  refine ⟨V, (c / om a) • a V, ?_⟩
  rwa [Pi.single_smul, map_smul, ← h2, smul_eq_mul, div_mul_cancel₀ _ h0]

theorem exists_uc_psN_conj_ne_of_not_mem {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (V : P ka K) (y : K) (hy : ψ (om (Pi.single V y)) ≠ 1) {j : ℕ} (hj : j < k)
    {x : GL (Fin (k + 1)) K} (hx : x ∈ PartialUnipotentSubgroup (k + 1) (j + 1) K) (hx' : x ∉ PartialUnipotentSubgroup (k + 1) j K) :
    ∃ u : Fam ka K (k + 1), IsUnipotentTrivialColumns₃ (j + 1) u ∧ psN om ψ (cst x * u * (cst x)⁻¹) ≠ psN om ψ u := by
  lift j to Fin k using hj
  obtain ⟨b, hb, hne⟩ : ∃ b ≤ j.castSucc, x.val j.castSucc b - (1 : GL (Fin (k + 1)) K).val j.castSucc b ≠ 0 := by
    by_contra h
    push Not at h
    refine hx' fun a b ha hb => ?_
    rcases ha.eq_or_lt with e | e
    · obtain rfl : a = j.castSucc := Fin.ext e.symm
      exact (sub_eq_zero.1 (h b hb)).trans (Matrix.one_apply)
    · exact hx a b e hb
  have hbj : b < j.succ := hb.trans_lt Fin.castSucc_lt_succ
  set z := y / (x.val j.castSucc b - (1 : GL (Fin (k + 1)) K).val j.castSucc b) with hz
  choose u hu using fun V' : P ka K => exists_gl_val_eq_one_add_single b j.succ hbj.ne ((Pi.single V z : P ka K → K) V')
  refine ⟨u, ⟨⟨(Set.finite_singleton V).subset fun V' h => ?_, fun V' p q h => ?_⟩, fun V' p q h hq => ?_⟩, fun h => hy ?_⟩
  · by_contra e
    have : u V' = 1 := Units.ext (by rw [hu, Pi.single_eq_of_ne e]; simp)
    exact h (this ▸ one_mem _)
  · rw [hu, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply_of_ne, add_zero]
    rintro ⟨rfl, rfl⟩; exact absurd hbj h.not_gt
  · rw [hu, Matrix.add_apply, Matrix.one_apply_ne h, Matrix.single_apply_of_ne, add_zero]
    rintro ⟨rfl, rfl⟩; simp at hq
  · have e : psN om ψ (cst x * u * (cst x)⁻¹) = ψ (om (Pi.single V y)) * psN om ψ u := by
      unfold psN
      rw [← AddChar.map_add_eq_mul, ← map_add]
      congr 2
      funext V'
      have a := superdiagonal_sum_conj_elementary j hx b hb _ (hu V')
      have a' := superdiagonal_sum_conj_elementary j (one_mem _) b hb _ (hu V')
      rw [one_mul, inv_one, mul_one] at a'
      rw [Pi.add_apply, a']
      refine a.trans ?_
      by_cases e : V' = V
      · subst e
        simp only [Pi.single_eq_same]
        have := mul_div_cancel₀ y hne
        rw [← hz] at this
        linear_combination this
      · simp only [Pi.single_eq_of_ne e, mul_zero, add_zero]
    rw [h] at e
    exact (mul_eq_right₀ (ψ.val_isUnit _).ne_zero).1 e.symm

theorem isDeg_unipotent_mul_mul_integral_iff {u g h : Fam ka K n} (hu : Up u) (hh : ∀ V, h V ∈ Kx n V) (d : ℤ) : IsDeg (u * g * h) d ↔ IsDeg g d := by
  have : ∀ V : P ka K, V.1.valuation ((u * g * h) V).val.det = V.1.valuation (g V).val.det := by
    intro V
    have a : (u V).val.det = 1 := by
      rw [Matrix.det_of_upperTriangular (fun p q h => by
        have h' : q < p := h
        rw [hu.2 V p q h'.le, if_neg h'.ne'])]
      exact Finset.prod_eq_one fun p _ => by rw [hu.2 V p p le_rfl, if_pos rfl]
    obtain ⟨w, hw⟩ := hh V
    have b : V.1.valuation (h V).val.det = 1 := by
      have : (h V).val.det = ((w.val.det : V.1) : K) := by
        rw [← hw]; exact (V.1.subtype.map_det w.val).symm
      rw [this]
      exact (V.1.valuation_eq_one_iff _).1 ((Matrix.isUnit_iff_isUnit_det _).1 w.isUnit)
    simp only [Pi.mul_apply, Units.val_mul, Matrix.det_mul, map_mul, a, b, one_mul, mul_one]
  simp only [IsDeg, this]

theorem mem_maximalCompact_of_mem_congruence {N : B.HDiv ka K} {h : Fam ka K n} (hh : IsInPrincipalCongruenceLevel N h) : IsInPrincipalCongruenceLevel 0 h := fun V => ⟨(hh V).1, fun t _ i j => by
  obtain ⟨w, hw⟩ := (hh V).1
  have : ((h V).val - 1) i j ∈ V.1 := by
    rw [← hw, Matrix.sub_apply, Matrix.one_apply]
    refine sub_mem (w.val i j).2 ?_
    split_ifs
    exacts [one_mem _, zero_mem _]
  simpa using (V.1.valuation_le_one_iff _).2 this⟩
end PadicSections.G.FunctionFieldLanglands.B2
