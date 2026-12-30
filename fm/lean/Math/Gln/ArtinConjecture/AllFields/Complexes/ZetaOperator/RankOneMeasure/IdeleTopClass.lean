import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.EulerFactors
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.KuhnCube
noncomputable section
open scoped Classical Pointwise
open NumberField
namespace ArtinAllFields.Zeta.RankOneMeasure
open Matrix Ch ArtinAllFields.Cx Lc
open Kron (kuhn)
open ArtinSoluble.Z.K.Ad (val val_eq)
variable {p n : ℕ} (K : Type) {R : Type} [Field K] [NumberField K] [CommRing R]

def powers : Multiplicative (Fin (Units.rank K) → ℤ) →* (𝓞 K)ˣ :=
  .mk' (fun e => ∏ i, Units.fundSystem K i ^ e.toAdd i) (by simp [_root_.zpow_add, Finset.prod_mul_distrib])

theorem powers_bij : Function.Bijective fun x : Units.torsion K × _ => x.1.1 * powers K x.2 :=
  (Function.bijective_iff_existsUnique _).2 fun u =>
    let ⟨x, a, b⟩ := Units.exist_unique_eq_mul_prod K u
    ⟨x, a.symm, fun y e => b y e.symm⟩

def tor : Multiplicative (Fin (Units.rank K) → ℤ) →* GeneralLinearOver K 1 := un.comp (powers K)

theorem tor_inj : Function.Injective (tor K) := fun a b e =>
  congrArg Prod.snd ((powers_bij K).1 (a₁ := (1, a)) (a₂ := (1, b)) (congrArg (1 * ·) (un_injective₂ e)))

theorem tor_free (u : Units.torsion K) (h : un u.1 ∈ (tor K).range) : u = 1 :=
  let ⟨a, e⟩ := h
  congrArg Prod.fst ((powers_bij K).1 (a₁ := (u, 1)) (a₂ := (1, a)) (by simp [un_injective₂ e]))

theorem isNeat_tor_range : IsNeat (tor K).range := by
  have : Finite (_ ⧸ (tor K).range.comap un) := .of_surjective (fun u : Units.torsion K => QuotientGroup.mk u.1) <|
    QuotientGroup.mk_surjective.forall.2 <| (powers_bij K).2.forall.2 fun x => ⟨x.1, (QuotientGroup.mk_mul_of_mem _ (by exact ⟨x.2, rfl⟩)).symm⟩
  exact isNeat_of_finite_index_torsion_free (fun _ ⟨_, e⟩ => ⟨_, e⟩) Subgroup.index_ne_zero_of_finite fun u h => congrArg Subtype.val (tor_free K u h)

def corner (T : Finset (Fin (Units.rank K + 1))) : FibreVertex₂ K 1 :=
  ⟨tor K (.ofAdd fun i => if i.succ ∈ T then -1 else 0), {if 0 ∈ T then (⊥, 1) else (⊤, 0)}, Set.subsingleton_singleton.isChain⟩

variable {K} {S : Set (Pl K)} {la : (Af K)ˣ → R}

theorem unitCube_eq (P : Set (Pl K)) (c : _ → _ → R) : unitCube c (fundUnit K) = fun U => kuhn (ek P c · U) (corner K) := funext fun U => by
  simp only [ek, ac, List.map_map]
  rw [Kron.kuhn_map _ _ (c · _), unitCube]
  refine congrArg _ (funext fun T => Prod.ext (Prod.ext (congrArg (GeneralLinearGroup.scalar J1) ?_) ?_) rfl)
  · simp only [fx, corner, tor, un, MonoidHom.comp_apply, det_scalar₂]
    rw [powers, MonoidHom.mk'_apply, map_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => by by_cases m : i.succ ∈ T <;> simp [m, fundUnit]
  · by_cases m : 0 ∈ T <;> simp [av, fx, corner, m]

theorem ideal_eq {x a : (Af K)ˣ} : (x : Ray (K := K) 0 ∅) = a ↔ ∀ v, val v x.val = val v a.val := by
  simp [QuotientGroup.eq, mem_lvl, inv_mul_eq_one₀]

theorem finite_ideal (n) (fin : S.Finite) (a : Ray (K := K) 0 ∅) : {g : Ray n S | (g.out : Ray (K := K) 0 ∅) = a}.Finite := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  exact (finite_ray fin ((isCompact_lvl (n := 0) Set.finite_empty).smul a)).subset fun g e =>
    ⟨g.out, Set.mem_smul_set_iff_inv_smul_mem.2 (QuotientGroup.eq.1 (Eq.symm e)), g.out_eq⟩

theorem integ_shell {μ : Set (Af K) → R} (h : Kron.IsDist .univ μ) (fin : S.Finite) (inv : ∀ x, ∀ u ∈ lvl n S, la (x * u) = la x) (a : (Af K)ˣ) :
    integ μ ((shell S a).indicator fun y => la (glue S a y)) = ∑ g ∈ (finite_ideal n fin a).toFinset, la g.out * μ (g.out • ball n S ∅) := by
  have := integ_spread (a := a) (n := n) (F := fun x => if (x : Ray (K := K) 0 ∅) = a then la x else 0) h fin
    (fun x u m => by simp only [inv x u m, QuotientGroup.mk_mul_of_mem x (lvl_le m)]) (finite_ideal n fin a).toFinset (by simp +contextual)
  refine (congrArg (integ μ) (funext fun y => ?_)).trans (this.trans (Finset.sum_congr rfl fun g m => ?_))
  · rw [Set.indicator_apply, spread, ← ite_and]
    refine if_congr ?_ rfl rfl
    by_cases u : IsUnit (idem S * y + idem Sᶜ * a.val)
    · simp only [u, true_and, ideal_eq, ← forall_and]
      exact forall_congr' fun v => by by_cases m : v ∈ S <;> simp +contextual [val_eq, ev_glue u, m]
    · exact iff_of_false (fun h => u (isUnit_glue a fun v => (h v).2)) (by simp [u])
  · rw [Set.Finite.mem_toFinset, Set.mem_setOf] at m
    rw [if_pos (isSUnit_div.2 fun v _ => ideal_eq.1 m v), if_pos m]

variable [Fact p.Prime] (X : Side p K)

theorem exists_isCocompactLabelling : ∃ ℓ, IsCocompactLabelling (X.latAct (N := 1)) X.good (MulAction.toPermHom _ (_ ⧸ (tor K).range)) ℓ := by
  obtain ⟨v, -⟩ := X.nonempty.1
  obtain ⟨O, e⟩ : ∃ O : Subgroup _, O.comap (io X.P) = (tor K).range := ⟨_, Subgroup.comap_map_eq_self_of_injective
    ((injective_iff_map_eq_one (io X.P)).2 fun γ h => eq_one_of_evU_io_eq_one (v := v) (P := X.P) (by rw [h, map_one])) _⟩
  have k (γ δ : GeneralLinearOver K 1) : lat O (io X.P γ) = lat O (io X.P δ) ↔ (δ : _ ⧸ (tor K).range) = γ := by rw [lat_eq, QuotientGroup.eq, ← e]; simp
  refine ⟨fun c => lat O (io X.P c.out), fun _ => lat_good.2 (e ▸ isNeat_tor_range K), fun γ c => ?_,
    fun _ => Set.Subsingleton.finite fun c a c' b => by simpa using (k _ _).1 (b.trans a.symm), {QuotientGroup.mk 1}, fun c => ?_⟩
  · rw [latAct_lat, ← map_mul, k, QuotientGroup.out_eq']; exact MulAction.Quotient.mk_smul_out _ γ c
  · exact (MulAction.exists_smul_eq (GeneralLinearOver K 1) c _).imp fun _ => Finset.mem_singleton.2

theorem top_corner {ℓ} (h : IsCocompactLabelling (X.latAct (N := 1)) X.good (MulAction.toPermHom _ (_ ⧸ (tor K).range)) ℓ) :
    ∃ u : ℤˣ, ∀ (M : Type) [AddCommGroup M] (η : _ ⧸ (tor K).range → _ → M), IsCoc (fib K 1 1) (MulAction.toPermHom _ _) η →
      top (fib K 1 1) (X.fund 1 1) ℓ η = (u : ℤ) • kuhn (η (QuotientGroup.mk 1)) (corner K) := by
  have hf := X.isFund 1 1
  rw [show dimX K 1 = Units.rank K + 1 by simp [dimX, Units.rank, Nat.sub_add_cancel Fintype.card_pos]] at hf
  obtain ⟨fr, e⟩ : ∃ fr : FibreVertex₂ K 1 → _, ∀ a v, fr (tor K a • v) = a * fr v := ((Cut.valid hf.valid Cut.triv).res _ (tor_inj K)).exists_coord
  have st (γ : GeneralLinearOver K 1) : MulAction.toPermHom _ (_ ⧸ (tor K).range) γ (QuotientGroup.mk 1) = QuotientGroup.mk 1 ↔ γ ∈ (tor K).range :=
    SetLike.ext_iff.1 (MulAction.stabilizer_quotient _) γ
  let x : Fin (Units.rank K + 1) → FibreVertex₂ K 1 → ℤ := Fin.cons (fun v => if (⊤, 0) ∈ v.fl then 0 else 1) fun i v => -(fr (v.g • .plain 1)).toAdd i
  have m : x 0 ∈ List.ofFn x := List.mem_ofFn.2 ⟨0, rfl⟩
  refine top_kuhn hf fib_rank_one_ok h _ (fun c => MulAction.exists_smul_eq (GeneralLinearOver K 1) c _) _ (fun M _ b bd inv => ?_) (vol (.ofFn x))
    (vol_const m 0 (by simp)) (fun s b => ?_) (fun γ k => vol_map _ (List.forall_mem_ofFn_iff.2 ?_)) (vol_closed _) (kuhn_vol _ _ ?_)
  · rw [Kron.kuhn_cob]
    refine Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    cases i using Fin.cases with
    | zero =>
      refine (Kron.kuhn_eq_zero fun s _ k => bd s ⟨⊥, .inr ⟨bot_ne_top, fun v m => ?_⟩⟩).trans
        (Kron.kuhn_eq_zero fun s _ k => bd s ⟨⊤, .inl ⟨top_ne_bot, fun v m => ?_⟩⟩).symm <;> obtain ⟨T, rfl⟩ := k v m <;> simp [corner]
    | succ i =>
      have (T) (n : i.succ ∉ T) : corner K (insert i.succ T) = tor K (.ofAdd (Pi.single i (-1))) • corner K T := by
        refine Vx.ext (Eq.trans (congrArg (tor K) ?_) (map_mul _ _ _)) (by simp [corner, (Fin.succ_ne_zero i).symm])
        ext j; by_cases e : j = i <;> simp [e, n]
      rw [← Kron.kuhn_congr (v := fun T => corner K (T.image i.succ.succAbove)) fun s _ _ => inv _ ((st _).2 ⟨.ofAdd (Pi.single i (-1)), rfl⟩) s,
        Kron.kuhn_map]
      exact congrArg _ (funext fun T => this _ (by simp))
  · exact (of_bd b).elim (fun k => vol_const m 0 (by simpa [x] using k)) fun k => vol_const m 1 (by simpa [x] using k)
  · obtain ⟨a, rfl⟩ := (st γ).1 k
    exact Fin.cases ⟨0, by simp [x, fib]⟩ fun i => ⟨-a.toAdd i, by simp [x, fib, mul_smul, e, add_comm]⟩
  · exact Fin.cases ⟨0, fun T => by by_cases m : 0 ∈ T <;> simp [x, corner, m]⟩
      fun i => ⟨-(fr (.plain 1)).toAdd i, fun T => by by_cases m : i.succ ∈ T <;> simp [x, corner, m, e, add_comm]⟩

theorem ideal_out (γ : GeneralLinearOver K 1) : toIdeleQuotient X (lvl 0 ∅) (γ : _ ⧸ (tor K).range).out = toIdeleQuotient X _ γ := by
  obtain ⟨⟨_, a, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (tor K).range γ
  rw [e, map_mul, mul_eq_left]
  exact (QuotientGroup.eq_one_iff _).2 (io_mem_lvl_iff.2 ⟨_, rfl⟩)

theorem exists_gens (z : Ray (K := K) 0 ∅) : ∃ A : Finset (_ ⧸ (tor K).range), (∀ c, c ∈ A ↔ toIdeleQuotient X _ c.out = z) ∧
    A.card = if ∃ γ, toIdeleQuotient X _ γ = z then Units.torsionOrder K else 0 := by
  split_ifs with h
  swap
  · exact ⟨∅, fun c => iff_of_false (by simp) fun e => h ⟨_, e⟩, rfl⟩
  obtain ⟨γ, rfl⟩ := h
  have := Fintype.ofFinite (Units.torsion K)
  have k (δ) : toIdeleQuotient X (lvl 0 ∅) (γ * δ) = toIdeleQuotient X _ γ ↔ δ ∈ un.range := by rw [map_mul, mul_eq_left]; exact (QuotientGroup.eq_one_iff _).trans io_mem_lvl_iff
  refine ⟨Finset.univ.image fun u : Units.torsion K => QuotientGroup.mk (γ * un u.1), fun c => Finset.mem_image.trans ⟨?_, fun e => ?_⟩, ?_⟩
  · rintro ⟨u, -, rfl⟩; rw [ideal_out, k]; exact ⟨_, rfl⟩
  · obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨δ, rfl⟩ := mul_left_surjective γ δ
    rw [ideal_out, k] at e
    obtain ⟨u, rfl⟩ := e
    obtain ⟨⟨u, a⟩, rfl⟩ := (powers_bij K).2 u
    exact ⟨u, by simp, QuotientGroup.eq.2 ⟨a, by simp [tor, mul_assoc]⟩⟩
  · rw [Finset.card_image_of_injective _ fun u w e => inv_mul_eq_one.1 (tor_free K _ (by simpa [mul_assoc] using QuotientGroup.eq.1 e))]
    simp only [Finset.card_univ, Units.torsionOrder, Fintype.card_eq_nat_card]

theorem top_classes : ∃ u : ℤˣ, ∀ (M : Type) [AddCommGroup M] (S : Set (Pl K)) (fin : S.Finite) (n ℓ) (η : Ray n S → _ → M),
    IsCocompactLabelling X.latAct X.good (translationAction₂ (toIdeleQuotient X _)) ℓ → IsCoc (fib K 1 1) (translationAction₂ (toIdeleQuotient X _)) η → ∀ (ι : Type) [Fintype ι] (a : ι → Ray (K := K) 0 ∅),
    (∀ x, ∃! i, ∃ γ, toIdeleQuotient X _ γ = x / a i) → Units.torsionOrder K • top (fib K 1 1) (X.fund 1 1) ℓ η =
      (u : ℤ) • ∑ i, ∑ g ∈ (finite_ideal n fin (a i)).toFinset, kuhn (η g) (corner K) := by
  obtain ⟨ℓ', h'⟩ := exists_isCocompactLabelling X
  refine (top_corner X h').imp fun u hu M _ S fin n ℓ η h c ι _ a ha => ?_
  choose A hA card using exists_gens X
  have o (x : (Af K)ˣ) : ((x : Ray n S).out : Ray (K := K) 0 ∅) = x := out_mk _ (fun x _ m => QuotientGroup.mk_mul_of_mem x (lvl_le m)) x
  have e (i) : (u : ℤ) • ∑ g ∈ (finite_ideal n fin (a i)).toFinset, kuhn (η g) (corner K) =
      top (fib K 1 1) (X.fund 1 1) ℓ fun g t => (A (g.out / a i)).card • η g t := by
    obtain ⟨c', e⟩ := top_rel (isFam_fund_rank_one X) h h' (fun g c => toIdeleQuotient X (lvl 0 ∅) c.out = QuotientGroup.mk g.out / a i)
      (fun γ => QuotientGroup.mk_surjective.forall.2 fun x => QuotientGroup.mk_surjective.forall.2 fun δ => by
        simp only [translationAction_toIdeleQuotient_mk, o, MulAction.toPermHom_apply, MulAction.toPerm_apply, MulAction.Quotient.smul_mk, ideal_out]
        simp [mul_div_assoc])
      (fun g => A (g.out / a i)) (fun c => (finite_ideal n fin (toIdeleQuotient X _ c.out * a i)).toFinset) (fun _ _ => hA _ _)
      (fun _ _ => by rw [Set.Finite.mem_toFinset, eq_div_iff_mul_eq']; exact eq_comm) c
    rw [e, hu M _ c', ideal_out, map_one, one_mul]
    refine congrArg _ ?_
    simp only [kuhn, Finset.smul_sum]
    exact Finset.sum_comm
  rw [Finset.smul_sum]
  simp only [e, ← h.top_sum (isFam_fund_rank_one X), ← Finset.sum_smul, card]
  refine (h.map_top (isFam_fund_rank_one X) (nsmulAddMonoidHom (Units.torsionOrder K)) η).trans (congrArg _ (funext₂ fun g t => ?_))
  obtain ⟨i, x, y⟩ := ha g.out
  rw [Fintype.sum_eq_single i fun j ne => if_neg (ne <| y j ·), if_pos x]; rfl

end ArtinAllFields.Zeta.RankOneMeasure
