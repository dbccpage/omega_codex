import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf)
structure NilpotentMulFiltration {R : Type} [Ring R] (F : ℕ → AddSubgroup R) : Prop where
  anti : Antitone F
  mul : ∀ {m n a b}, a ∈ F m → b ∈ F n → a * b ∈ F (m + n)
  bot : ∃ K, F K = ⊥
section
variable (p : ℕ) [Fact p.Prime] {R : Type} [Ring R] [CharP R p] {F : ℕ → AddSubgroup R} (h : NilpotentMulFiltration F)
include h
theorem NilpotentMulFiltration.pw : ∃ K, ∀ u : Rˣ, u.1 - 1 ∈ F 1 → u ^ p ^ K = 1 := by
  obtain ⟨K, e⟩ := h.bot
  refine ⟨K, fun u m => Units.ext ?_⟩
  have a : ∀ n, (u.1 - 1) ^ (n + 1) ∈ F (n + 1) := fun n => by
    induction n with
    | zero => simpa using m
    | succ n i => rw [pow_succ]; exact h.mul i m
  obtain ⟨n, b⟩ := Nat.exists_eq_add_of_lt (Nat.lt_pow_self (n := K) (Fact.out : p.Prime).one_lt)
  have := h.anti (show K ≤ K + n + 1 by omega) (a (K + n))
  rw [e, ← b, sub_pow_char_pow_of_commute p K (Commute.one_right _)] at this
  simpa [sub_eq_zero] using this
omit [CharP R p] in
theorem NilpotentMulFiltration.two {u v : R} (a : u - 1 ∈ F 1) (b : v - 1 ∈ F 1) : u * v - 1 - ((u - 1) + (v - 1)) ∈ F 2 := by
  have : u * v - 1 - ((u - 1) + (v - 1)) = (u - 1) * (v - 1) := by noncomm_ring
  exact this ▸ h.mul a b
def NilpotentMulFiltration.M : Submonoid Rˣ where
  carrier := {u | u.1 - 1 ∈ F 1}
  one_mem' := by simp
  mul_mem' a b := by simpa using add_mem (h.anti one_le_two (h.two a b)) (add_mem a b)
def NilpotentMulFiltration.U : Subgroup Rˣ := ⟨h.M, fun {u} m => by
  obtain ⟨K, e⟩ := h.pw p
  have := h.M.pow_mem m (p ^ K - 1)
  rwa [eq_inv_of_mul_eq_one_left ((pow_sub_one_mul (pow_ne_zero K (Fact.out : p.Prime).ne_zero) u).trans (e u m))] at this⟩
theorem NilpotentMulFiltration.pg : IsPGroup p (h.U p) := fun u => (h.pw p).imp fun _ e => Subtype.ext (e u u.2)
def NilpotentMulFiltration.ld : h.U p →* Multiplicative (R ⧸ F 2) := MonoidHom.mk' (fun u => ofAdd (QuotientAddGroup.mk (u.1.1 - 1))) fun u v => by
  rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
  exact congrArg ofAdd (QuotientAddGroup.eq_iff_sub_mem.2 (h.two u.2 v.2))
omit [CharP R p] in
theorem NilpotentMulFiltration.pr : NilpotentMulFiltration fun m => (F m).comap (AddMonoidHom.fst R R) ⊓ (F (m + 1)).comap (AddMonoidHom.fst R R - AddMonoidHom.snd R R) where
  anti _ _ l := inf_le_inf (AddSubgroup.comap_mono (h.anti l)) (AddSubgroup.comap_mono (h.anti (Nat.succ_le_succ l)))
  mul {m n a b} x y := ⟨h.mul x.1 y.1, by
    have : a.2 ∈ F m := by simpa using sub_mem (show a.1 ∈ F m from x.1) (h.anti m.le_succ (show a.1 - a.2 ∈ _ from x.2))
    have := add_mem (Nat.add_right_comm m 1 n ▸ h.mul (show a.1 - a.2 ∈ _ from x.2) (show b.1 ∈ _ from y.1)) (h.mul this (show b.1 - b.2 ∈ _ from y.2))
    simpa [sub_mul, mul_sub, Nat.add_assoc] using this⟩
  bot := h.bot.imp fun K e => eq_bot_iff.2 fun a x => by
    have u : a.1 ∈ F K := x.1
    have v : a.1 - a.2 ∈ F K := h.anti K.le_succ x.2
    rw [e, AddSubgroup.mem_bot] at u v
    exact Prod.ext u (by simpa [u] using v)
end
theorem exists_nilpotent_filtration_of_isPGroup (p : ℕ) [Fact p.Prime] (D V : Type) [Group D] [AddCommGroup V] [Module (ZMod p) V] [Finite V] (ρ : Representation (ZMod p) D V) (d : IsPGroup p D) :
    ∃ F : ℕ → AddSubgroup (Module.End (ZMod p) V), NilpotentMulFiltration F ∧ ∀ g, ρ g - 1 ∈ F 1 := by
  let W : ℕ → Submodule (ZMod p) V := fun n => (fun A => A ⊔ ⨅ g, A.comap (ρ g - 1))^[n] ⊥
  have s : ∀ n, W (n + 1) = W n ⊔ ⨅ g, (W n).comap (ρ g - 1) := fun n => Function.iterate_succ_apply' _ _ _
  have mo : Monotone W := monotone_nat_of_le_succ fun n => (s n).symm ▸ le_sup_left
  have dn : ∀ g n, W n ≤ (W (n - 1)).comap (ρ g - 1) := fun g n => by
    induction n with
    | zero => exact bot_le
    | succ n i => exact s n ▸ sup_le (i.trans (Submodule.comap_mono (mo (Nat.sub_le _ _)))) (iInf_le _ g)
  obtain ⟨K, e⟩ := WellFoundedGT.monotone_chain_condition (⟨W, mo⟩ : ℕ →o _)
  have tp : W K = ⊤ := by
    by_contra n
    have st : ∀ g, W K ≤ (W K).comap (ρ g) := fun g v m => by simpa using add_mem (mo (K.sub_le 1) (dn g K m)) m
    let _ : MulAction D (V ⧸ W K) := MulAction.compHom _ (ρ.quotient (W K) st)
    have := Submodule.Quotient.nontrivial_iff.2 n
    have : Finite (V ⧸ W K) := Finite.of_surjective _ (W K).mkQ_surjective
    obtain ⟨b, u, v⟩ := d.exists_fixed_point_of_prime_dvd_card_of_fixed_point (V ⧸ W K) (a := 0) (by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]; exact dvd_pow_self _ Module.finrank_pos.ne') fun g => map_zero (ρ.quotient (W K) st g)
    obtain ⟨b, rfl⟩ := (W K).mkQ_surjective b
    refine v ((Submodule.Quotient.mk_eq_zero _).2 ?_).symm
    rw [show W K = W (K + 1) from e _ K.le_succ, s]
    exact Submodule.mem_sup_right ((Submodule.mem_iInf _).2 fun g => (Submodule.Quotient.eq _).1 (u g))
  refine ⟨fun m => ⟨⟨⟨{φ | ∀ n, ∀ v ∈ W n, φ v ∈ W (n - m)}, fun a b n v x => add_mem (a n v x) (b n v x)⟩, fun _ _ _ => zero_mem _⟩, fun a n v x => neg_mem (a n v x)⟩,
    ⟨fun _ _ l _ a n v x => mo (Nat.sub_le_sub_left l n) (a n v x), fun {m n a b} x y i v z => ?_, K, eq_bot_iff.2 fun a x => LinearMap.ext fun v => ?_⟩, fun g n v x => dn g n x⟩
  · rw [Nat.add_comm, Nat.sub_add_eq]; exact x _ _ (y i v z)
  · have := x K v (tp ▸ trivial)
    rwa [Nat.sub_self] at this
theorem tj_holds₂ : TowerIntersectionTrivial := by
  classical
  intro p _ P _ _ _ g 𝓞 pro ⟨O₀, o₀⟩ H
  have B : ∀ k, ∀ O (o : O ∈ 𝓞) (R : Type) [Ring R] [CharP R p] [Finite R] (F : ℕ → AddSubgroup R) (h : NilpotentMulFiltration F) (ρ : O →* h.U p), IsLocallyConstant ρ → (ρ ⟨g, (H O o).1⟩).1.1 - 1 ∈ F k := by
    intro k
    induction k with
    | zero => exact fun O o R _ _ _ F h ρ _ => h.anti zero_le_one (ρ _).2
    | succ k ih =>
      intro O o R _ _ _ F h
      obtain ⟨I, _, x, ⟨xm, fe⟩, nx⟩ := (H O o).2
      have := Fintype.ofFinite I
      suffices ∀ (s : Finset I) (ρ : O →* h.U p), (∀ i ∉ s, ρ ⟨x i, xm i⟩ = 1) → IsLocallyConstant ρ → (ρ ⟨g, (H O o).1⟩).1.1 - 1 ∈ F (k + 1) from fun ρ => this .univ ρ (by simp)
      intro s
      induction s using Finset.induction with
      | empty =>
        intro ρ a l
        rw [(fe _ (h.pg p) 1).unique ⟨l, fun i y e => by rw [show y = ⟨x i, xm i⟩ from Subtype.ext e, a i (by simp)]; rfl⟩ (⟨.const _, fun _ _ _ => rfl⟩ : IsLocallyConstant (1 : O →* h.U p) ∧ _)]
        simp
      | insert i s n j =>
        intro ρ a l
        obtain ⟨σ, ⟨l', b⟩, -⟩ := fe _ (h.pg p) fun j => if j = i then 1 else ρ ⟨x j, xm j⟩
        obtain ⟨N, m, le, kl⟩ := nx i
        obtain ⟨t, ⟨lt, c⟩, -⟩ := fe (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) fun j => ofAdd (if j = i then 1 else 0)
        have z : ∀ y : R ⧸ F 2, p • y = 0 := fun y => by
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
          rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]; rfl
        let φ := AddMonoidHom.toMultiplicative (ZMod.lift p ⟨zmultiplesHom _ (h.ld p (ρ ⟨x i, xm i⟩)).toAdd, by simpa using z _⟩)
        have φ1 : φ (ofAdd 1) = h.ld p (ρ ⟨x i, xm i⟩) := congrArg ofAdd ((congrArg _ Int.cast_one.symm).trans ((ZMod.lift_coe p _ 1).trans (one_zsmul _)))
        have q : (h.ld p).comp ρ = φ.comp t * (h.ld p).comp σ := (fe (Multiplicative (R ⧸ F 2)) (fun y => ⟨1, by rw [pow_one]; exact z y.toAdd⟩) fun j => h.ld p (ρ ⟨x j, xm j⟩)).unique
          ⟨l.comp (h.ld p), fun j y e => by rw [show y = ⟨x j, xm j⟩ from Subtype.ext e]; rfl⟩ ⟨(lt.comp φ).mul (l'.comp (h.ld p)), fun j y e => by
            simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, b j y e, c j y e]
            split_ifs with w
            · rw [φ1, w, map_one, mul_one]
            · rw [ofAdd_zero, map_one, one_mul]⟩
        have : CharP (R × R) p := Prod.charP R R p
        let τ : N →* h.pr.U p := ((MulEquiv.prodUnits.symm.toMonoidHom.comp (((h.U p).subtype.comp ρ).prod ((h.U p).subtype.comp σ))).comp (Subgroup.inclusion le)).codRestrict _ fun y => ⟨(ρ _).2, by
          have := DFunLike.congr_fun q (Subgroup.inclusion le y)
          rw [MonoidHom.mul_apply, MonoidHom.comp_apply φ, kl t lt (fun j w y e => by rw [c j y e, if_neg w]; rfl) _ y.2, map_one, one_mul] at this
          exact (QuotientAddGroup.eq_iff_sub_mem (N := F 2)).1 (ofAdd.injective this)⟩
        have := (ih N m _ _ h.pr τ (.desc _ Subtype.val ((((l.prodMk l').comp fun z => MulEquiv.prodUnits.symm (z.1.1, z.2.1))).comp_continuous (continuous_subtype_val.subtype_mk fun y : N => le y.2)) Subtype.val_injective)).2
        have w := j σ (fun y e => by
          rw [b y _ rfl]
          split_ifs with w
          exacts [rfl, a y (by simp [w, e])]) l'
        exact sub_add_cancel ((ρ ⟨g, (H O o).1⟩).1.1 - 1) ((σ ⟨g, (H O o).1⟩).1.1 - 1) ▸ add_mem this w
  by_contra n
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := g)) (Ne.symm n)
  obtain ⟨e, i⟩ := pro U.toOpenSubgroup
  let ρ : Representation (ZMod p) (P ⧸ U.toSubgroup) (P ⧸ U.toSubgroup → ZMod p) := ⟨⟨fun x => LinearMap.funLeft _ _ (· * x), by ext; simp⟩, fun x y => by ext; simp [mul_assoc]⟩
  obtain ⟨F, h, f⟩ := exists_nilpotent_filtration_of_isPGroup p _ _ ρ (.of_card i)
  have : CharP (Module.End (ZMod p) (P ⧸ U.toSubgroup → ZMod p)) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have : Finite (Module.End (ZMod p) (P ⧸ U.toSubgroup → ZMod p)) := DFunLike.finite _
  obtain ⟨K, k⟩ := h.bot
  have := B K O₀ o₀ _ F h ((ρ.toHomUnits.codRestrict _ f).comp ((QuotientGroup.mk' _).comp O₀.subtype))
    (((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)).comp (ρ.toHomUnits.codRestrict (h.U p) f))
  rw [k, AddSubgroup.mem_bot, sub_eq_zero] at this
  have : (Pi.single 1 1 : P ⧸ U.toSubgroup → ZMod p) (1 * g) = (Pi.single 1 1 : P ⧸ U.toSubgroup → ZMod p) 1 := congrFun (DFunLike.congr_fun this (Pi.single 1 1)) 1
  rw [one_mul, Pi.single_eq_same, Pi.single_eq_of_ne fun e => u ((QuotientGroup.eq_one_iff _).1 e) rfl] at this
  exact zero_ne_one this
end ProPGrothendieck.AbsoluteGenusZero
