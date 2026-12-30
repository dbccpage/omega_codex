import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.Weight
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.TameLevel.TameControl
open Top Top.InductionDescent₂ Classicality₂ Classicality₂.ClassicalControl
open ArtinAllFieldsLemmas.TriangularLevelData (IsCongruentOneModPrimePower exists_ldu_of_congruent_one glue conj_diag contract eq_offDiagScaling_of_components conj_up conj_low off_place p_ne norm_p)
open ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups (lowerUnitriangular)
section
variable {K : Type} [Field K] [NumberField K] {p N b : ℕ} {v w : Pl K} {S : Finset (Pl K)} {P : Pl K → Prop} {g : GLa K N}

theorem diag_conj_mem_principal {x} (m : x ∈ principalCongruenceSubgroup₁₁ N b w) {t : Fin N → (Fv K w)ˣ} (h : ∀ i j, x.1 i j ≠ 0 → ‖(t i).1‖ ≤ ‖(t j).1‖) : Loc.diag t * x * (Loc.diag t)⁻¹ ∈ principalCongruenceSubgroup₁₁ N b w := by
  simp only [mem_principalCongruenceSubgroup_iff₃, IsCongruentOneModPrimePower, ball_iff, ← map_inv, Units.val_mul, val_diag, Matrix.mul_diagonal, Matrix.diagonal_mul] at m ⊢
  intro i j
  specialize m i j
  rw [mul_right_comm]
  split_ifs at m ⊢ with e
  · simpa [e] using m
  by_cases z : x.1 i j = 0
  · simp [z]
  rw [mem_closedBall_zero_iff] at m ⊢
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa [mul_inv_le_iff₀] using h i j z)).trans m

variable (N b w) in
def big : Subgroup (GL (Fin N) (Fv K w)) := .ofDiv {x | ∃ t : Fin N → (Fv K w)ˣ, (∀ i, ‖(t i).1‖ = 1) ∧ x * Loc.diag t ∈ principalCongruenceSubgroup₁₁ N b w} ⟨1, 1, by simp, by simp⟩
  fun x ⟨s, hs, a⟩ y ⟨t, ht, c⟩ => ⟨t⁻¹ * s, by simp [hs, ht], by
    convert mul_mem a (diag_conj_mem_principal (inv_mem c) (t := s⁻¹ * t) (by simp [hs, ht])) using 1
    simp [mul_assoc]⟩

theorem principal_le_big : principalCongruenceSubgroup₁₁ N b w ≤ big N b w := fun _ m => ⟨1, by simp, by simpa⟩

theorem diag_max {t : Fin N → (Fv K w)ˣ} : Loc.diag t ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ↔ ∀ i, ‖(t i).1‖ = 1 := by
  rw [integralGL_eq_maxCompact, Loc.mem_maxCompact, ← map_inv, val_diag, val_diag]
  exact forall_congr' fun i => ⟨fun h => le_antisymm_iff.2 (by simpa [inv_le_one₀] using h i), fun h j => by obtain rfl | ne := eq_or_ne i j <;> simp [*]⟩

theorem big_le : big N b w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := fun _ ⟨_, h, m⟩ => (mul_mem_cancel_right (diag_max.2 h)).1 (exists_ldu_of_congruent_one b.succ_pos (residueChar_mem_asIdeal₂ w) (mem_principalCongruenceSubgroup_iff₃.1 m)).1

theorem diag_big {t : Fin N → (Fv K w)ˣ} : Loc.diag t ∈ big N b w ↔ ∀ i, ‖(t i).1‖ = 1 := ⟨fun m => diag_max.1 (big_le m), fun h => ⟨t⁻¹, by simpa, by simp⟩⟩

theorem isOpen_principal₂ : IsOpen (principalCongruenceSubgroup₁₁ N b w : Set (GL (Fin N) (Fv K w))) := lev_on (Finset.mem_singleton_self w) ▸ (isLev.1 w).1

theorem diag_conj_mem_upU_iff (t : Fin N → (Fv K w)ˣ) (x) : Loc.diag t * x * (Loc.diag t)⁻¹ ∈ upU ↔ x ∈ upU := by simpa only [mem_upperUnipotent_iff₂] using conj_diag _ x _ (val_diag t)

theorem exists_ldu_of_mem_principal {x} (m : x ∈ principalCongruenceSubgroup₁₁ N b w) : ∃ L ∈ lowerUnitriangular _ N ⊓ principalCongruenceSubgroup₁₁ N b w, ∃ D ∈ Loc.diag.range ⊓ principalCongruenceSubgroup₁₁ N b w, ∃ U ∈ upU ⊓ principalCongruenceSubgroup₁₁ N b w, x = L * D * U :=
  let ⟨L, D, U, e, l0, l1, lI, dd, dI, u0, u1, uI⟩ := (exists_ldu_of_congruent_one b.succ_pos (residueChar_mem_asIdeal₂ w) (mem_principalCongruenceSubgroup_iff₃.1 m)).2
  ⟨L, ⟨⟨l0, l1⟩, mem_principalCongruenceSubgroup_iff₃.2 lI⟩, D, ⟨mem_diag.2 dd, mem_principalCongruenceSubgroup_iff₃.2 dI⟩, U, ⟨mem_upperUnipotent_iff₂.2 ⟨u0, u1⟩, mem_principalCongruenceSubgroup_iff₃.2 uI⟩, e⟩

theorem exists_ldu_decomposition_of_mem_big {x} (m : x ∈ big N b w) : ∃ L ∈ lowerUnitriangular _ N ⊓ principalCongruenceSubgroup₁₁ N b w, ∃ D ∈ Loc.diag.range ⊓ big N b w, ∃ U ∈ upU ⊓ principalCongruenceSubgroup₁₁ N b w, x = L * D * U := by
  obtain ⟨t, h, m⟩ := m
  obtain ⟨L, l, D, d, U, u, e⟩ := exists_ldu_of_mem_principal m
  exact ⟨L, l, D * Loc.diag t⁻¹, mul_mem ⟨d.1, principal_le_big d.2⟩ ⟨⟨_, rfl⟩, diag_big.2 (by simpa)⟩, _, ⟨(diag_conj_mem_upU_iff t U).2 u.1, diag_conj_mem_principal u.2 (by simp [h])⟩, by simp [eq_mul_inv_of_mul_eq e, mul_assoc]⟩

section
variable (p N b S P)
def tor (w : Pl K) : Subgroup (Fv K w)ˣ := if (p : 𝓞 K) ∈ w.asIdeal then ones b w else Loc.units _
def grp (w : Pl K) : Subgroup (GL (Fin N) (Fv K w)) := if (p : 𝓞 K) ∈ w.asIdeal then principalCongruenceSubgroup₁₁ N b w else big N b w
def lev' (w : Pl K) : Subgroup (GL (Fin N) (Fv K w)) := if w ∈ S then grp p N b w else SymplecticTransfer.IntegralGLSubgroup w (Fin N)
def Lev' : Subgroup (GLa K N) := ArithmeticGroupCohomology.prodGL (lev' p N b S)
def Di' : Subgroup (GLa K N) := split N P (fun w => Loc.diag.range ⊓ grp p N b w) (lev' p N b S)
def Off' : Subgroup (GLa K N) := split N P (fun _ => ⊥) (lev' p N b S)
end

theorem grp_wild (h : (p : 𝓞 K) ∈ w.asIdeal) : grp p N b w = principalCongruenceSubgroup₁₁ N b w := if_pos h
theorem le_grp : principalCongruenceSubgroup₁₁ N b w ≤ grp p N b w := by unfold grp; split_ifs; exacts [le_rfl, principal_le_big]
theorem grp_le : grp p N b w ≤ big N b w := by unfold grp; split_ifs; exacts [principal_le_big, le_rfl]
theorem diag_grp {t} : Loc.diag t ∈ grp p N b w ↔ ∀ i, t i ∈ tor p b w := by
  unfold grp tor; split_ifs; exacts [diag_mem_principal_iff, by simp only [diag_big, Loc.IwahoriGroup₂.mem_units]]
theorem exists_ldu_decomposition_of_mem_grp {x} : x ∈ grp p N b w → ∃ L ∈ lowerUnitriangular _ N ⊓ principalCongruenceSubgroup₁₁ N b w, ∃ D ∈ Loc.diag.range ⊓ grp p N b w, ∃ U ∈ upU ⊓ principalCongruenceSubgroup₁₁ N b w, x = L * D * U := by
  unfold grp; split_ifs; exacts [exists_ldu_of_mem_principal, exists_ldu_decomposition_of_mem_big]

theorem mem_Lev' : g ∈ Lev' p N b S ↔ ∀ w, localComponentGL w g ∈ lev' p N b S w := Subgroup.mem_iInf
theorem lev_on' (h : w ∈ S) : lev' p N b S w = grp p N b w := if_pos h
theorem lev_off' (h : w ∉ S) : lev' p N b S w = Loc.maxCompact _ _ := (if_neg h).trans integralGL_eq_maxCompact
theorem lev_tame (h : w ∈ S) (t : (p : 𝓞 K) ∉ w.asIdeal) : lev' p N b S w = big N b w := (if_pos h).trans (if_neg t)

theorem isLev' : ArithmeticGroupCohomology.IsLev (lev' p N b S) := by
  refine ⟨fun w => ?_, S.finite_toSet.subset fun w h => by_contra fun k => h (if_neg k)⟩
  unfold lev'; split_ifs
  exacts [⟨Subgroup.isOpen_mono le_grp isOpen_principal₂, grp_le.trans big_le⟩, ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩]

theorem tame_Di_le_Lev (h : ∀ w, P w → w ∈ S) : Di' p N b S P ≤ Lev' p N b S := fun _ m => mem_Lev'.2 fun w =>
  (em _).elim (fun k => (lev_on' (h w k)).ge ((mem_split.1 m w).1 k).2) (mem_split.1 m w).2

theorem Lo_le' (h : ∀ w, P w → w ∈ S) : Lo N b P ≤ Lev' p N b S := fun _ m => mem_Lev'.2 fun w =>
  (em _).elim (fun k => (lev_on' (h w k)).ge (le_grp ((mem_split.1 m w).1 k).2)) fun k => bot_le (a := lev' p N b S w) ((mem_split.1 m w).2 k)

theorem exists_hypG' (co : IsCompact (Lev' p N b S : Set (GLa K N)) ∧ IsOpen (Lev' p N b S : Set (GLa K N))) :
    ∃ t, (∀ w ∈ S, localComponentGL w t ∈ Loc.diag.range) ∧ (∀ w ∉ S, localComponentGL w t = 1) ∧ SchwartzLifting.IwahoriGroupHypotheses (Up N (· ∈ S)) (Lev' p N b S) (Lo N b (· ∈ S)) (Di' p N b S (· ∈ S)) t := by
  obtain ⟨t, t1, t2⟩ := glue (N := N) S fun w => Loc.diag fun j => Units.mk0 _ (p_ne (p := ch w) w) ^ (j.1 + 1)
  have tv {w} (h : w ∈ S) : (localComponentGL w t).1 = .diagonal fun j : Fin N => (ch w : Fv K w) ^ (j.1 + 1) := by rw [t1 w h, val_diag]; simp
  obtain ⟨x, tx, hx⟩ := exists_nil S
  have conj {a : GLa K N} (h : ∀ w ∈ S, localComponentGL w a ∈ Loc.diag.range) (n) : n ∈ Up N (· ∈ S) ↔ a * n * a⁻¹ ∈ Up N (· ∈ S) := by
    simp only [Up, mem_split, mem_upperUnipotent_iff₂, map_mul, map_inv, Subgroup.mem_bot, conj_eq_one_iff]
    exact forall_congr' fun w => and_congr (imp_congr_right fun m => (conj_diag _ _ _ (mem_diag.1 (h w m)).diagonal_diag.symm).symm) .rfl
  refine ⟨t, fun w m => ⟨_, (t1 w m).symm⟩, t2, closed_Up, co.1, co.2, fun g m => ?_, conj fun w m => ⟨_, (t1 w m).symm⟩,
    fun a m n => (conj (fun w h => ((mem_split.1 m w).1 h).1) n).1, fun a m => gl_ext fun w => ?_, fun U hU => ?_, fun C le cC U hU => ?_⟩
  · choose! L hL D hD U hU e using fun w (h : w ∈ S) => exists_ldu_decomposition_of_mem_grp ((lev_on' h).le (mem_Lev'.1 m w))
    obtain ⟨a, a1, a2⟩ := glue S L
    obtain ⟨n, n1, n2⟩ := glue S U
    have ha : a ∈ Lo N b (· ∈ S) := mem_split.2 fun w => ⟨fun h => by rw [a1 w h]; exact hL w h, a2 w⟩
    have hd : a⁻¹ * g * n⁻¹ ∈ Di' p N b S (· ∈ S) := mem_split.2 fun w => ⟨fun h => by
      rw [show localComponentGL w (a⁻¹ * g * n⁻¹) = D w by simp [a1 w h, n1 w h, e w h, mul_assoc]]
      exact hD w h, fun h => by simpa [a2 w h, n2 w h] using mem_Lev'.1 m w⟩
    refine ⟨a, ha, _, hd, n, Subgroup.mem_inf.2 ⟨?_, mem_split.2 fun w => ⟨fun h => by rw [n1 w h]; exact (hU w h).1, n2 w⟩⟩, by group⟩
    exact inv_mem_iff.1 ((mul_mem_cancel_left (mul_mem (inv_mem (Lo_le' (fun _ => id) ha)) m)).1 (tame_Di_le_Lev (fun _ => id) hd))
  · by_cases h : w ∈ S
    · obtain ⟨d, e⟩ := ((mem_split.1 m w).1 h).1
      rw [map_mul, map_mul, t1 w h, ← e, ← map_mul, mul_comm, map_mul]
    · simp [t2 w h]
  · refine (contract x tx (fun l => (MulAut.conj (t ^ l)).toMonoidHom) (Lo N b (· ∈ S)) (fun l c m => eq_offDiagScaling_of_components _ _ _ fun w i j => ?_) _ co.1 U hU).mono
      fun l h y m => by simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using h y (Lo_le' (fun _ => id) m) m
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    simp only [map_mul, map_inv, map_pow]
    by_cases h : w ∈ S
    · have k := ((mem_split.1 m w).1 h).1
      rw [hx w h]; exact conj_low _ _ _ (p_ne w) (tv h) k.1 k.2 l i j
    · exact (off_place _ _ _ (by rw [t2 w h, one_pow]) ((mem_split.1 m w).2 h) i j).1
  · refine (contract x tx (fun l => (MulAut.conj (t ^ l)⁻¹).toMonoidHom) (Up N (· ∈ S)) (fun l c m => eq_offDiagScaling_of_components _ _ _ fun w i j => ?_) C cC U hU).mono
      fun l h y m => by simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using h y m (le m)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    simp only [map_mul, map_inv, map_pow]
    by_cases h : w ∈ S
    · have k := mem_upperUnipotent_iff₂.1 ((mem_split.1 m w).1 h)
      rw [hx w h]; exact conj_up _ _ _ (p_ne w) (tv h) k.1 k.2 l i j
    · exact (off_place _ _ _ (by rw [t2 w h, one_pow]) ((mem_split.1 m w).2 h) i j).2

theorem ind_eq' {O : Type} [CommRing O] {c : Chr K N O} (cp : IsCompact (Lev' p N b c.S : Set (GLa K N))) (hA : ∀ w ∈ c.S, c.A w = tor p b w)
    {lam : Di' p N b c.S (· ∈ c.S) →* Oˣ} (key : ∀ (d : Di' p N b c.S (· ∈ c.S)) t, c.IsBorelAt d t → (∏ v ∈ c.S, ∏ i, c.χ v i (t v i)) * lam d = 1)
    (M : Type) [AddCommGroup M] [Module O M] : c.ind M = SchwartzModule.sub M (Up N (· ∈ c.S)) _ lam := by
  have up {n} (m : n ∈ Up N (· ∈ c.S)) : c.IsBorelAt n 1 :=
    have k {w} (h : w ∈ c.S) := mem_upperUnipotent_iff₂.1 ((mem_split.1 m w).1 h)
    ⟨fun w h => bot_le (a := Loc.maxCompact _ _) ((mem_split.1 m w).2 h), fun _ h _ _ lt => (k h).1 lt, fun _ h i => ⟨(k h).2 i, one_mem _⟩⟩
  have dec {h t} (H : c.IsBorelAt h t) : ∃ d ∈ Di' p N b c.S (· ∈ c.S), c.IsBorelAt d t ∧ ∃ n ∈ Up N (· ∈ c.S), d * n = h := by
    obtain ⟨n, n1, n2⟩ := glue c.S fun w => (Loc.diag (t w))⁻¹ * localComponentGL w h
    have hn : n ∈ Up N (· ∈ c.S) := mem_split.2 fun w => ⟨fun m => by
      rw [n1 w m, mem_upperUnipotent_iff₂, ← map_inv, Units.val_mul, val_diag]
      exact ⟨fun i j lt => by simp [H.tri w m i j lt], fun j => by simp [(H.diag w m j).1]⟩, n2 w⟩
    have B : c.IsBorelAt (h * n⁻¹) t := by simpa using isBorelAt_mul H (up (inv_mem hn))
    refine ⟨_, mem_split.2 fun w => ⟨fun m => ?_, fun m => (lev_off' m).ge (B.off w m)⟩, B, n, hn, by simp⟩
    rw [show localComponentGL w (h * n⁻¹) = Loc.diag (t w) by simp [n1 w m]]
    exact ⟨⟨_, rfl⟩, diag_grp.2 fun i => (hA w m).le (H.diag w m i).2⟩
  refine le_antisymm (fun f ⟨lc, eq, C, cC, sup⟩ => ⟨fun x n m => ?_, fun x d => ?_, lc, _, cC.mul cp, fun x ne => ?_⟩)
    fun f ⟨fn, fd, lc, C, cC, sup⟩ => ⟨lc, fun h t H x => ?_, C, cC, fun x ne => ?_⟩
  rotate_left 2
  · have := key 1 1 isBorelAt_one_one
    rw [map_one, Units.val_one, mul_one] at this
    rw [← eq n 1 (up m) x, this, one_smul]
  · have m := mem_split.1 d.2
    choose! t ht using fun w h => MonoidHom.mem_range.1 ((m w).1 h).1
    have B : c.IsBorelAt d t := ⟨fun w h => (lev_off' h).le ((m w).2 h), fun w h i j lt => mem_diag.1 ((m w).1 h).1 lt.ne',
      fun w h i => ⟨by rw [← ht w h, val_diag, Matrix.diagonal_apply_eq], (hA w h).ge (diag_grp.1 ((ht w h).symm ▸ ((m w).1 h).2) i)⟩⟩
    rw [← eq d t B x, smul_smul, mul_comm (lam d).1, key d t B, one_smul]
  · obtain ⟨h, t, H, m⟩ := sup x ne
    obtain ⟨d, hd, -, n, hn, e⟩ := dec (isBorelAt_inv H)
    exact ⟨_, Set.mul_mem_mul m (tame_Di_le_Lev (fun _ => id) hd), n, hn, by simp [mul_assoc, e]⟩
  · obtain ⟨d, hd, B, n, hn, rfl⟩ := dec H
    rw [← mul_assoc, fn _ n hn, fd x ⟨d, hd⟩, smul_smul, key ⟨d, hd⟩ t B, one_smul]
  · obtain ⟨y, m, n, hn, rfl⟩ := sup x ne
    exact ⟨_, _, up (inv_mem hn), by simpa using m⟩

end

variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {O : Type} [CommRing O] {N b p : ℕ} [Fact p.Prime] {S : Finset (Pl K)}

theorem isJt' (g : GLa K N) : g ∈ Off' p N b S (Wild p) ↔ IntegralWeightHeckeData.IsInTameLevel p (lev' p N b S) g := mem_split

theorem mem_tameDiagonal_iff_isT1 (g : GLa K N) : g ∈ Di' p N b S (Wild p) ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p (b + 1) (lev' p N b S) g := by
  refine mem_split.trans (forall_congr' fun w => and_congr (imp_congr_right fun h => ?_) .rfl)
  rw [Subgroup.mem_inf, grp_wild h, mem_principalCongruenceSubgroup_iff₃, residueChar_eq_of_mem h, mem_diag]
  refine and_congr_right fun d => ⟨fun h => h.entry, fun h i j => ?_⟩
  split_ifs with e
  exacts [e ▸ h i, ⟨0, zero_mem _, by rw [d e, mul_zero, add_zero]⟩]

variable (le : ∀ w, Wild p w → w ∈ S)
include le

theorem mem_tameLevel_iff_isJ (g : GLa K N) : g ∈ Lev' p N b S ↔ GLIwahoriLevelData.IsInCongruenceLevel p (b + 1) (lev' p N b S) g := by
  have on {w} (h : Wild p w) : localComponentGL w g ∈ lev' p N b S w ↔ ArtinAllFieldsLemmas.TriangularLevelData.IsCongruentOneModPrimePower p (b + 1) w (localComponentGL w g).1 := by rw [lev_on' (le w h), grp_wild h, mem_principalCongruenceSubgroup_iff₃, residueChar_eq_of_mem h]
  exact mem_Lev'.trans (forall_congr' fun w => ⟨fun m => ⟨fun h => (on h).1 m, fun _ => m⟩, fun m => (em _).elim (fun h => (on h).2 (m.1 h)) m.2⟩)

variable {ι : O →+* ℂ} (inj : Function.Injective ι) {k : (K →+* ℂ) → Fin N → ℤ} {ext : (K →+* ℂ) → Σ w : Pl K, Fv K w →+* ℂ} (e1 : ∀ τ, Wild p (ext τ).1)
  (e3 : ∀ τ, ∀ y ∈ (ext τ).1.adicCompletionIntegers K, ∃ o, ι o = (ext τ).2 y)
include inj e1 e3

theorem exists_hypV' [IsTotallyComplex K] [IsDomain O] [Algebra ℤ_[p] O] (pos : 0 < N) (anti : ∀ τ, StrictAnti (k τ))
    (e2 : ∀ τ x, (ext τ).2 (algebraMap K _ x) = τ x) {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GLq K N) W} (wt : ArtinGalois.RCt.IsWt (IntegralWeightHeckeData.wtW k) ρ) :
    ∀ᶠ b in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module O V) (σ : Representation O (Lev' p N b S) V), ∃ lam v ell σℂ B, Module.Free O V ∧ Module.Finite O V ∧
      SchwartzLifting.IwahoriModuleHypotheses p (Up N (· ∈ S)) _ (Lo N b (· ∈ S)) (Di' p N b S (· ∈ S)) σ (Lo_le' fun _ => id) (tame_Di_le_Lev fun _ => id) lam v ell ∧ IntegralWeightHeckeData.IsContragredientLattice p ι σ ρ σℂ B ∧
      IntegralWeightHeckeData.BorelWeilMatchWeights ι lam k ext := by
  obtain ⟨S₀, h₀⟩ : ∃ S₀ : Finset (Pl K), ∀ w, w ∈ S₀ ↔ Wild p w := ⟨S.filter (Wild p), by simpa using le⟩
  have le₀ (w) := (h₀ w).2
  obtain ⟨b₀, H⟩ := p2LinkH2_holds borelWeil K N pos p (lev N 0 S₀) isLev O ι inj k anti ext e1 e2 e3 W ρ wt
  filter_upwards [eventually_ge_atTop b₀] with b lb
  obtain ⟨lam, hl⟩ := exists_lam (b := b) (S := S₀) (k := k) inj e1 e3
  have same (g : GLa K N) {Q : Pl K → Prop} :
      (∀ w, Q w ∧ (¬ Wild p w → localComponentGL w g ∈ lev N b S₀ w)) ↔ ∀ w, Q w ∧ (¬ Wild p w → localComponentGL w g ∈ lev N 0 S₀ w) := by simp +contextual only [← h₀, lev, if_false]
  obtain ⟨V, _, _, σ, v, ell, σℂ, B, fr, fin, hV, hB⟩ := H (b + 1) (by omega) _ _ _ _ (Di_le_Lev le₀) (Lo_le le₀) mem_Up_iff_isUnipotentAboveP (fun g => (mem_diagonalLevelFactor_wild_iff g).trans (same g))
    (fun g => (isJ le₀ g).trans (same g)) mem_Lo_iff_isJm lam hl
  have lJ : Lev' p N b S ≤ Lev N b S₀ := iInf_mono fun w => Subgroup.comap_mono (by
    by_cases h : w ∈ S₀
    · rw [lev_on h, lev_on' (le w ((h₀ w).1 h)), grp_wild ((h₀ w).1 h)]
    · rw [lev_off h, ← integralGL_eq_maxCompact]; exact (isLev'.1 w).2)
  have lD : Di' p N b S (· ∈ S) ≤ DiagonalLevelFactor N b S₀ (Wild p) := fun _ m => mem_split.2 fun w =>
    ⟨fun k => by rw [← grp_wild k]; exact (mem_split.1 m w).1 (le w k), fun _ => mem_Lev.1 (lJ (tame_Di_le_Lev (fun _ => id) m)) w⟩
  have part {H} (j : Lev N b S₀) (m : j.1 ∈ split N (· ∈ S) H fun _ => ⊥) : ∃ a : Lev N b S₀, σ a = σ j ∧ a.1 ∈ split N (Wild p) H fun _ => ⊥ := by
    obtain ⟨a, a1, a2⟩ := ArtinAllFieldsLemmas.TriangularLevelData.glue S₀ (localComponentGL · j.1)
    simp only [h₀] at a1 a2
    obtain ⟨a, rfl⟩ : ∃ x : Lev N b S₀, x.1 = a := ⟨⟨a, mem_Lev.2 fun w => by
      by_cases h : Wild p w
      · rw [a1 w h]; exact mem_Lev.1 j.2 w
      · rw [a2 w h]; exact one_mem _⟩, rfl⟩
    refine ⟨a, ?_, mem_split.2 fun w => ⟨fun h => by rw [a1 w h]; exact (mem_split.1 m w).1 (le w h), a2 w⟩⟩
    rw [← mul_inv_cancel_left j a, map_mul, ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation.contragredientLattice_act_eq_one inj hB (j⁻¹ * a) fun w h => by simp [a1 w h], mul_one]
  exact ⟨V, _, _, _, _, v, ell, σℂ, B, fr, fin, coefficientHypothesis_restrict hV lJ lD (Lo_le' fun _ => id) (tame_Di_le_Lev fun _ => id) (U' := Up N (· ∈ S)) (by rw [Lo, Lo]; exact part)
    (by rw [Up, Up]; exact part), link_res hB lJ, match_res hl lD⟩

end ArtinAllFields.GaloisLifts.TameLevel.TameControl
