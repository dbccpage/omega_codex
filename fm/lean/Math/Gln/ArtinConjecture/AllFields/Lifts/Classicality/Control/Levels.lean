import Gln.ArtinConjecture.AllFields.Assembly.Induction.Descent
import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.Main
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.CongruenceSubgroups
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
open Top Top.InductionDescent₂
open ArtinAllFieldsLemmas.TriangularLevelData (IsCongruentOneModPrimePower exists_ldu_of_congruent_one glue conj_diag contract eq_offDiagScaling_of_components conj_up conj_low off_place p_ne norm_p)
open ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups (lowerUnitriangular)
variable {K F : Type} [Field K] [NumberField K] [NormedField F] {N b p : ℕ} [Fact p.Prime] {v w : Pl K} {S : Finset (Pl K)} {P : Pl K → Prop} {g : GLa K N}

def it : GL (Fin N) F →* GL (Fin N) F := .mk' (fun x => ⟨x⁻¹.val.transpose, x.val.transpose,
  by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one], by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩)
  fun _ _ => Units.ext (Matrix.transpose_mul ..)

theorem it_diag_eq_inv (t : Fin N → Fˣ) : it (Loc.diag t) = (Loc.diag t)⁻¹ := Units.ext (Matrix.diagonal_transpose _)
theorem val_diag (t : Fin N → Fˣ) : (Loc.diag t).1 = .diagonal fun i => t i := rfl

def upU : Subgroup (GL (Fin N) F) := (lowerUnitriangular F N).comap it

theorem mem_upperUnipotent_iff₂ {x : GL (Fin N) F} : x ∈ upU ↔ x.1.BlockTriangular id ∧ ∀ j, x.1 j j = 1 :=
  ((lowerUnitriangular F N).inv_mem_iff (x := it x)).symm.trans (and_congr ⟨fun h i j => h j i, fun h _ _ k => h k⟩ .rfl)

theorem mem_diag {x : GL (Fin N) F} : x ∈ Loc.diag.range ↔ x.1.IsDiag := by
  refine ⟨by rintro ⟨t, rfl⟩; exact Matrix.isDiag_diagonal _, fun h => ?_⟩
  have := Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 (h.diagonal_diag.symm ▸ x.isUnit))
  exact ⟨fun i => (this i).unit, Units.ext h.diagonal_diag⟩

def ch (w : Pl K) : ℕ := ringChar (𝓞 K ⧸ w.asIdeal)

instance instFactPrimeCh : Fact (ch w).Prime :=
  have := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  ⟨CharP.char_is_prime (𝓞 K ⧸ w.asIdeal) (ringChar (𝓞 K ⧸ w.asIdeal))⟩

theorem residueChar_mem_asIdeal₂ (w : Pl K) : (ch w : 𝓞 K) ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 (ringChar.Nat.cast_ringChar (R := 𝓞 K ⧸ w.asIdeal))

theorem residueChar_eq_of_mem (h : (p : 𝓞 K) ∈ w.asIdeal) : ch w = p := CharP.ringChar_of_prime_eq_zero Fact.out (Ideal.Quotient.eq_zero_iff_mem.2 h)

variable (N b w) in
def principalCongruenceSubgroup₁₁ : Subgroup (GL (Fin N) (Fv K w)) := ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups.cong N w (ch w ^ (b + 1))

theorem mem_principalCongruenceSubgroup_iff₃ {x} : x ∈ principalCongruenceSubgroup₁₁ N b w ↔ IsCongruentOneModPrimePower (ch w) (b + 1) w x.1 := ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups.mem_cong _ _ b.succ_pos w (residueChar_mem_asIdeal₂ w) x

theorem ball_iff {x a : Fv K w} :
    (∃ y ∈ w.adicCompletionIntegers K, x = a + (ch w : Fv K w) ^ b * y) ↔ x ∈ Metric.closedBall a ‖(ch w : Fv K w) ^ b‖ := by
  have ne := pow_ne_zero b (p_ne (p := ch w) w)
  rw [mem_closedBall_iff_norm, ← div_le_one (norm_pos_iff.2 ne), ← norm_div, Valued.toNormedField.norm_le_one_iff]
  exact ⟨by rintro ⟨y, h, rfl⟩; rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ ne], fun h => ⟨_, h, by rw [mul_div_cancel₀ _ ne, add_sub_cancel]⟩⟩

theorem open_ball (a : Fv K w) : IsOpen (Metric.closedBall a ‖(ch w : Fv K w) ^ b‖) :=
  IsUltrametricDist.isOpen_closedBall _ (norm_ne_zero_iff.2 (pow_ne_zero b (p_ne w)))

variable (b w) in
def ones : Subgroup (Fv K w)ˣ := (principalCongruenceSubgroup₁₁ 1 b w).comap (Loc.diag.comp (Pi.constMonoidHom _ _))

theorem mem_ones {u} : u ∈ ones b w ↔ u.1 ∈ Metric.closedBall 1 ‖(ch w : Fv K w) ^ (b + 1)‖ := by
  simp only [ones, Subgroup.mem_comap, mem_principalCongruenceSubgroup_iff₃, IsCongruentOneModPrimePower, ball_iff, Fin.forall_fin_one]; rfl

theorem diag_mem_principal_iff {t} : Loc.diag t ∈ principalCongruenceSubgroup₁₁ N b w ↔ ∀ i, t i ∈ ones b w := by
  simp only [mem_ones, mem_principalCongruenceSubgroup_iff₃, IsCongruentOneModPrimePower, ball_iff, val_diag, Matrix.diagonal_apply]
  exact forall_congr' fun i => ⟨fun h => by simpa using h i, fun h j => by split_ifs; exacts [h, Metric.mem_closedBall_self (norm_nonneg _)]⟩

theorem open_ones : IsOpen (ones b w : Set (Fv K w)ˣ) := by
  convert (open_ball (b := b + 1) (1 : Fv K w)).preimage Units.continuous_val
  exact Set.ext fun _ => mem_ones

theorem ones_le {A : Subgroup (Fv K w)ˣ} (h : IsOpen (A : Set (Fv K w)ˣ)) : ∀ᶠ b in atTop, ones b w ≤ A := by
  have m := Units.isOpenMap_val.image_mem_nhds (h.mem_nhds A.one_mem)
  have t := tendsto_norm_zero.comp ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p (residueChar_mem_asIdeal₂ w))).comp (tendsto_add_atTop_nat 1))
  filter_upwards [t.eventually (eventually_closedBall_subset m)] with b h u hu
  exact Units.val_injective.mem_set_image.1 (h (mem_ones.1 hu))

section
variable (N b S P)
def split (H H' : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w))) : Subgroup (GLa K N) := ArithmeticGroupCohomology.prodGL fun w => if P w then H w else H' w
def lev (w : Pl K) : Subgroup (GL (Fin N) (Fv K w)) := if w ∈ S then principalCongruenceSubgroup₁₁ N b w else SymplecticTransfer.IntegralGLSubgroup w (Fin N)
def Lev : Subgroup (GLa K N) := ArithmeticGroupCohomology.prodGL (lev N b S)
def Up : Subgroup (GLa K N) := split N P (fun _ => upU) fun _ => ⊥
def Lo : Subgroup (GLa K N) := split N P (fun w => lowerUnitriangular _ N ⊓ principalCongruenceSubgroup₁₁ N b w) fun _ => ⊥
def DiagonalLevelFactor : Subgroup (GLa K N) := split N P (fun w => Loc.diag.range ⊓ principalCongruenceSubgroup₁₁ N b w) (lev N b S)
def Off : Subgroup (GLa K N) := split N P (fun _ => ⊥) (lev N b S)
end

theorem mem_Lev : g ∈ Lev N b S ↔ ∀ w, localComponentGL w g ∈ lev N b S w := Subgroup.mem_iInf

theorem mem_split {H H'} : g ∈ split N P H H' ↔ ∀ w, (P w → localComponentGL w g ∈ H w) ∧ (¬ P w → localComponentGL w g ∈ H' w) :=
  Subgroup.mem_iInf.trans (forall_congr' fun w => by by_cases h : P w <;> simp [h])

theorem lev_on (h : w ∈ S) : lev N b S w = principalCongruenceSubgroup₁₁ N b w := if_pos h

theorem integralGL_eq_maxCompact : SymplecticTransfer.IntegralGLSubgroup w (Fin N) = Loc.maxCompact _ _ := congrArg Subgroup.closure (Set.ext fun _ => by simp only [SymplecticTransfer.IsIntegralMatrix₃, forall_and])

theorem lev_off (h : w ∉ S) : lev N b S w = Loc.maxCompact _ _ := (if_neg h).trans integralGL_eq_maxCompact

theorem isLev : ArithmeticGroupCohomology.IsLev (lev N b S) := by
  refine ⟨fun w => ?_, S.finite_toSet.subset fun w h => by_contra fun k => h (if_neg k)⟩
  unfold lev; split_ifs
  · refine ⟨?_, fun x h => (exists_ldu_of_congruent_one b.succ_pos (residueChar_mem_asIdeal₂ w) (mem_principalCongruenceSubgroup_iff₃.1 h)).1⟩
    change IsOpen {x | x ∈ principalCongruenceSubgroup₁₁ N b w}
    simp only [mem_principalCongruenceSubgroup_iff₃, IsCongruentOneModPrimePower, ball_iff, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (open_ball _).preimage (Units.continuous_val.matrix_elem i j)
  · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩

theorem Di_le_Lev (h : ∀ w, P w → w ∈ S) : DiagonalLevelFactor N b S P ≤ Lev N b S := fun _ m => mem_Lev.2 fun w =>
  (em _).elim (fun k => (lev_on (h w k)).ge ((mem_split.1 m w).1 k).2) (mem_split.1 m w).2

theorem Lo_le (h : ∀ w, P w → w ∈ S) : Lo N b P ≤ Lev N b S := fun _ m => mem_Lev.2 fun w =>
  (em _).elim (fun k => (lev_on (h w k)).ge ((mem_split.1 m w).1 k).2) fun k => bot_le (a := lev N b S w) ((mem_split.1 m w).2 k)

theorem Di_mem_le_Di (h : ∀ w, P w → w ∈ S) : DiagonalLevelFactor N b S (· ∈ S) ≤ DiagonalLevelFactor N b S P := fun _ m => mem_split.2 fun w =>
  ⟨fun k => (mem_split.1 m w).1 (h w k), fun _ => mem_Lev.1 (Di_le_Lev (fun _ => id) m) w⟩

variable (S) in
theorem exists_nil : ∃ x : AutomorphicRepresentationsGL.FiniteAdeles₄ K, Tendsto (fun l : ℕ => x ^ l) atTop (𝓝 0) ∧ ∀ w ∈ S, AutomorphicRepresentationsGL.ev w x = (ch w : Fv K w) := by
  induction S using Finset.induction with
  | empty => exact ⟨0, IsTopologicallyNilpotent.zero, by simp⟩
  | insert v S _ ih =>
    obtain ⟨x, tx, hx⟩ := ih
    obtain ⟨y, ty, hy⟩ := ArtinAllFieldsLemmas.TriangularLevelData.exists_small (E := K) (p := ch v)
    obtain ⟨e, he⟩ : ∃ e : AutomorphicRepresentationsGL.FiniteAdeles₄ K, ∀ w, AutomorphicRepresentationsGL.ev w e = if w = v then 1 else 0 :=
      ⟨⟨fun w => if w = v then 1 else 0, .of_forall fun w => by dsimp only; split_ifs; exacts [one_mem _, zero_mem _]⟩, fun _ => rfl⟩
    have ext (a c : AutomorphicRepresentationsGL.FiniteAdeles₄ K) (h : ∀ w, AutomorphicRepresentationsGL.ev w a = AutomorphicRepresentationsGL.ev w c) : a = c := Subtype.ext (funext h)
    refine ⟨x * (1 - e) + y * e, ?_, fun w m => ?_⟩
    · have := (tx.mul_const (1 - e)).add (ty.mul_const e)
      rw [zero_mul, zero_mul, add_zero] at this
      exact this.congr fun l => ext _ _ fun w => by by_cases h : w = v <;> simp [he, h]
    · obtain rfl | ne := eq_or_ne w v
      exacts [by simp [he, hy w (residueChar_mem_asIdeal₂ w)], by simp [he, ne, hx w (Finset.mem_of_mem_insert_of_ne m ne)]]

theorem closed_Up : IsClosed (Up N P : Set (GLa K N)) := by
  rw [Up, split, ArithmeticGroupCohomology.prodGL, Subgroup.coe_iInf]
  refine isClosed_iInter fun w => IsClosed.preimage (continuous_cmp w) ?_
  split_ifs
  · change IsClosed {x : GL (Fin N) (Fv K w) | x ∈ upU}
    simp only [mem_upperUnipotent_iff₂, Matrix.BlockTriangular, Set.setOf_and, Set.setOf_forall]
    have c (i j a) : IsClosed {x : GL (Fin N) (Fv K w) | x.1 i j = a} := isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => c ..).inter (isClosed_iInter fun _ => c ..)
  · have : T2Space (GL (Fin N) (Fv K w)) := Units.instT2Space
    exact isCompact_singleton.isClosed

theorem exists_groupHypothesis_iwahoriFactors (co : IsCompact (Lev N b S : Set (GLa K N)) ∧ IsOpen (Lev N b S : Set (GLa K N))) :
    ∃ t, (∀ w ∉ S, localComponentGL w t = 1) ∧ SchwartzLifting.IwahoriGroupHypotheses (Up N (· ∈ S)) (Lev N b S) (Lo N b (· ∈ S)) (DiagonalLevelFactor N b S (· ∈ S)) t := by
  obtain ⟨t, t1, t2⟩ := glue (N := N) S fun w => Loc.diag fun j => Units.mk0 _ (p_ne (p := ch w) w) ^ (j.1 + 1)
  have tv {w} (h : w ∈ S) : (localComponentGL w t).1 = .diagonal fun j : Fin N => (ch w : Fv K w) ^ (j.1 + 1) := by rw [t1 w h, val_diag]; simp
  obtain ⟨x, tx, hx⟩ := exists_nil S
  have conj {a : GLa K N} (h : ∀ w ∈ S, localComponentGL w a ∈ Loc.diag.range) (n) : n ∈ Up N (· ∈ S) ↔ a * n * a⁻¹ ∈ Up N (· ∈ S) := by
    simp only [Up, mem_split, mem_upperUnipotent_iff₂, map_mul, map_inv, Subgroup.mem_bot, conj_eq_one_iff]
    exact forall_congr' fun w => and_congr (imp_congr_right fun m => (conj_diag _ _ _ (mem_diag.1 (h w m)).diagonal_diag.symm).symm) .rfl
  refine ⟨t, t2, closed_Up, co.1, co.2, fun g m => ?_, conj fun w m => ⟨_, (t1 w m).symm⟩,
    fun a m n => (conj (fun w h => ((mem_split.1 m w).1 h).1) n).1, fun a m => gl_ext fun w => ?_, fun U hU => ?_, fun C le cC U hU => ?_⟩
  · choose! L D U e l0 l1 lI dd dI u0 u1 uI using fun w (h : w ∈ S) => (exists_ldu_of_congruent_one b.succ_pos (residueChar_mem_asIdeal₂ w) (mem_principalCongruenceSubgroup_iff₃.1 ((lev_on h).le (mem_Lev.1 m w)))).2
    obtain ⟨a, a1, a2⟩ := glue S L
    obtain ⟨n, n1, n2⟩ := glue S U
    have ha : a ∈ Lo N b (· ∈ S) := mem_split.2 fun w => ⟨fun h => by rw [a1 w h]; exact ⟨⟨l0 w h, l1 w h⟩, mem_principalCongruenceSubgroup_iff₃.2 (lI w h)⟩, a2 w⟩
    have hd : a⁻¹ * g * n⁻¹ ∈ DiagonalLevelFactor N b S (· ∈ S) := mem_split.2 fun w => ⟨fun h => by
      rw [show localComponentGL w (a⁻¹ * g * n⁻¹) = D w by simp [a1 w h, n1 w h, e w h, mul_assoc]]
      exact ⟨mem_diag.2 (dd w h), mem_principalCongruenceSubgroup_iff₃.2 (dI w h)⟩, fun h => by simpa [a2 w h, n2 w h] using mem_Lev.1 m w⟩
    refine ⟨a, ha, _, hd, n, Subgroup.mem_inf.2 ⟨?_, mem_split.2 fun w => ⟨fun h => by rw [n1 w h]; exact mem_upperUnipotent_iff₂.2 ⟨u0 w h, u1 w h⟩, n2 w⟩⟩, by group⟩
    exact inv_mem_iff.1 ((mul_mem_cancel_left (mul_mem (inv_mem (Lo_le (fun _ => id) ha)) m)).1 (Di_le_Lev (fun _ => id) hd))
  · by_cases h : w ∈ S
    · obtain ⟨d, e⟩ := ((mem_split.1 m w).1 h).1
      rw [map_mul, map_mul, t1 w h, ← e, ← map_mul, mul_comm, map_mul]
    · simp [t2 w h]
  · refine (contract x tx (fun l => (MulAut.conj (t ^ l)).toMonoidHom) (Lo N b (· ∈ S)) (fun l c m => eq_offDiagScaling_of_components _ _ _ fun w i j => ?_) _ co.1 U hU).mono
      fun l h y m => by simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using h y (Lo_le (fun _ => id) m) m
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

theorem ind_eq {O : Type} [CommRing O] {c : Chr K N O} (cp : IsCompact (Lev N b c.S : Set (GLa K N))) (hA : ∀ w ∈ c.S, c.A w = ones b w)
    {lam : DiagonalLevelFactor N b c.S (· ∈ c.S) →* Oˣ} (key : ∀ (d : DiagonalLevelFactor N b c.S (· ∈ c.S)) t, c.IsBorelAt d t → (∏ v ∈ c.S, ∏ i, c.χ v i (t v i)) * lam d = 1)
    (M : Type) [AddCommGroup M] [Module O M] : c.ind M = SchwartzModule.sub M (Up N (· ∈ c.S)) _ lam := by
  have up {n} (m : n ∈ Up N (· ∈ c.S)) : c.IsBorelAt n 1 :=
    have k {w} (h : w ∈ c.S) := mem_upperUnipotent_iff₂.1 ((mem_split.1 m w).1 h)
    ⟨fun w h => bot_le (a := Loc.maxCompact _ _) ((mem_split.1 m w).2 h), fun _ h _ _ lt => (k h).1 lt, fun _ h i => ⟨(k h).2 i, one_mem _⟩⟩
  have dec {h t} (H : c.IsBorelAt h t) : ∃ d ∈ DiagonalLevelFactor N b c.S (· ∈ c.S), c.IsBorelAt d t ∧ ∃ n ∈ Up N (· ∈ c.S), d * n = h := by
    obtain ⟨n, n1, n2⟩ := glue c.S fun w => (Loc.diag (t w))⁻¹ * localComponentGL w h
    have hn : n ∈ Up N (· ∈ c.S) := mem_split.2 fun w => ⟨fun m => by
      rw [n1 w m, mem_upperUnipotent_iff₂, ← map_inv, Units.val_mul, val_diag]
      exact ⟨fun i j lt => by simp [H.tri w m i j lt], fun j => by simp [(H.diag w m j).1]⟩, n2 w⟩
    have B : c.IsBorelAt (h * n⁻¹) t := by simpa using isBorelAt_mul H (up (inv_mem hn))
    refine ⟨_, mem_split.2 fun w => ⟨fun m => ?_, fun m => (lev_off m).ge (B.off w m)⟩, B, n, hn, by simp⟩
    rw [show localComponentGL w (h * n⁻¹) = Loc.diag (t w) by simp [n1 w m]]
    exact ⟨⟨_, rfl⟩, diag_mem_principal_iff.2 fun i => (hA w m).le (H.diag w m i).2⟩
  refine le_antisymm (fun f ⟨lc, eq, C, cC, sup⟩ => ⟨fun x n m => ?_, fun x d => ?_, lc, _, cC.mul cp, fun x ne => ?_⟩)
    fun f ⟨fn, fd, lc, C, cC, sup⟩ => ⟨lc, fun h t H x => ?_, C, cC, fun x ne => ?_⟩
  rotate_left 2
  · have := key 1 1 isBorelAt_one_one
    rw [map_one, Units.val_one, mul_one] at this
    rw [← eq n 1 (up m) x, this, one_smul]
  · have m := mem_split.1 d.2
    choose! t ht using fun w h => MonoidHom.mem_range.1 ((m w).1 h).1
    have B : c.IsBorelAt d t := ⟨fun w h => (lev_off h).le ((m w).2 h), fun w h i j lt => mem_diag.1 ((m w).1 h).1 lt.ne',
      fun w h i => ⟨by rw [← ht w h, val_diag, Matrix.diagonal_apply_eq], (hA w h).ge (diag_mem_principal_iff.1 ((ht w h).symm ▸ ((m w).1 h).2) i)⟩⟩
    rw [← eq d t B x, smul_smul, mul_comm (lam d).1, key d t B, one_smul]
  · obtain ⟨h, t, H, m⟩ := sup x ne
    obtain ⟨d, hd, -, n, hn, e⟩ := dec (isBorelAt_inv H)
    exact ⟨_, Set.mul_mem_mul m (Di_le_Lev (fun _ => id) hd), n, hn, by simp [mul_assoc, e]⟩
  · obtain ⟨d, hd, B, n, hn, rfl⟩ := dec H
    rw [← mul_assoc, fn _ n hn, fd x ⟨d, hd⟩, smul_smul, key ⟨d, hd⟩ t B, one_smul]
  · obtain ⟨y, m, n, hn, rfl⟩ := sup x ne
    exact ⟨_, _, up (inv_mem hn), by simpa using m⟩

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
