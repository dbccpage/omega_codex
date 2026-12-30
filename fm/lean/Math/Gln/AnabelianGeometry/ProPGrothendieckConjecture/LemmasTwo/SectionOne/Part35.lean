import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.TowerLemmas

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative
open ProPGrothendieck.AbsoluteGenusZero (NilpotentMulFiltration)
theorem exists_nilpotentMulFiltration_of_pGroup_rep (p : ℕ) [Fact p.Prime] (D V : Type) [Group D] [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Nontrivial V] (ρ : Representation (ZMod p) D V) (d : IsPGroup p D) :
    ∃ F : ℕ → AddSubgroup (Module.End (ZMod p) V), NilpotentMulFiltration F ∧ (∀ g, ρ g - 1 ∈ F 1) ∧ ∀ v, ∃ w ∈ F 0, (∃ x, w x = v) ∧ ∀ x, ∃ c : ZMod p, w x = c • v := by
  classical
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
    ⟨fun _ _ l _ a n v x => mo (Nat.sub_le_sub_left l n) (a n v x), fun {m n a b} x y i v z => ?_, K, eq_bot_iff.2 fun a x => LinearMap.ext fun v => ?_⟩, fun g n v x => dn g n x, fun v => ?_⟩
  · rw [Nat.add_comm, Nat.sub_add_eq]; exact x _ _ (y i v z)
  · have := x K v (tp ▸ trivial)
    rwa [Nat.sub_self] at this
  · have ex : ∃ n, W n = ⊤ := ⟨K, tp⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun z => bot_ne_top (z ▸ Nat.find_spec ex : W 0 = ⊤)
    obtain ⟨l, l0, lk⟩ := (W k).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 (Nat.find_min ex (by omega)))
    obtain ⟨x, hx⟩ := LinearMap.surjective l0 1
    refine ⟨l.smulRight v, fun n y m => ?_, ⟨x, by simp [hx]⟩, fun y => ⟨l y, rfl⟩⟩
    rcases le_or_gt n k with a | a
    · rw [LinearMap.smulRight_apply, show l y = 0 from lk (mo a m), zero_smul]; exact zero_mem _
    · exact mo (show Nat.find ex ≤ n - 0 by omega) ((Nat.find_spec ex).ge trivial)
theorem tr_holds : TowersMeetInSubgroup := by
  classical
  intro p _ P _ _ _ g D 𝓞 pro cl ⟨O₀, o₀⟩ H
  have B : ∀ k, ∀ O (o : O ∈ 𝓞) (R : Type) [Ring R] [CharP R p] [Finite R] (F : ℕ → AddSubgroup R) (h : NilpotentMulFiltration F) (w : R), w ∈ F 0 → ∀ ρ : O →* h.U p, IsLocallyConstant ρ → (∀ y : O, y.1 ∈ D → (ρ y).1.1 * w = w) →
      ((ρ ⟨g, (H O o).1⟩).1.1 - 1) * w ∈ F k := by
    intro k
    induction k with
    | zero => exact fun O o R _ _ _ F h w m ρ _ _ => h.anti zero_le_one (h.mul (ρ _).2 m)
    | succ k ih =>
      intro O o R _ _ _ F h w w0
      obtain ⟨op, I, _, x, ⟨xm, fe⟩, hD, nx⟩ := (H O o).2
      have := Fintype.ofFinite I
      let A : Subgroup (h.U p) := (MulAction.stabilizer Rˣ w).comap (h.U p).subtype
      have dd : ∀ σ : O →* h.U p, IsLocallyConstant σ → (∀ i, x i ∈ D → σ ⟨x i, xm i⟩ ∈ A) → ∀ y : O, y.1 ∈ D → (σ y).1.1 * w = w := fun σ l a y m => by
        have c : IsClosed (((A.comap σ).map O.subtype : Subgroup P) : Set P) := Subgroup.isClosed_of_isOpen _ (op.isOpenMap_subtype_val _ (l (A : Set (h.U p))))
        obtain ⟨z, u, v⟩ := closure_minimal ((Subgroup.closure_le ((A.comap σ).map O.subtype)).2 (by rintro _ ⟨⟨i, rfl⟩, b⟩; exact ⟨_, a i b, rfl⟩)) c (hD.le m)
        exact (Subtype.ext v : z = y) ▸ u
      suffices ∀ (s : Finset I) (ρ : O →* h.U p), (∀ i ∉ s, ρ ⟨x i, xm i⟩ ∈ A) → IsLocallyConstant ρ → (∀ y : O, y.1 ∈ D → (ρ y).1.1 * w = w) → ((ρ ⟨g, (H O o).1⟩).1.1 - 1) * w ∈ F (k + 1) from fun ρ => this .univ ρ (by simp)
      intro s
      induction s using Finset.induction with
      | empty =>
        intro ρ a l _
        obtain ⟨σ, ⟨l', b⟩, -⟩ := fe A ((h.pg p).to_subgroup A) fun j => ⟨_, a j (by simp)⟩
        rw [(fe _ (h.pg p) fun j => ρ ⟨x j, xm j⟩).unique ⟨l, fun i y e => by rw [show y = ⟨x i, xm i⟩ from Subtype.ext e]⟩
          (⟨l'.comp A.subtype, fun i y e => congrArg Subtype.val (b i y e)⟩ : IsLocallyConstant (A.subtype.comp σ) ∧ _), sub_mul, one_mul]
        exact (sub_eq_zero.2 (σ ⟨g, (H O o).1⟩).2 : ((σ ⟨g, (H O o).1⟩).1.1.1 * w - w) = 0) ▸ zero_mem (F (k + 1))
      | insert i s n j =>
        intro ρ a l d
        by_cases iD : x i ∈ D
        · exact j ρ (fun y e => if w : y = i then w ▸ d _ iD else a y (by simp [w, e])) l d
        obtain ⟨σ, ⟨l', b⟩, -⟩ := fe _ (h.pg p) fun j => if j = i then 1 else ρ ⟨x j, xm j⟩
        obtain ⟨N, m, le, kl⟩ := nx i iD
        have d' := dd σ l' fun y e => by
          rw [b y _ rfl]
          split_ifs
          exacts [one_mem _, d _ e]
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
        have := (ih N m _ _ h.pr (w, w) ⟨w0, by simp⟩ τ (.desc _ Subtype.val ((((l.prodMk l').comp fun z => MulEquiv.prodUnits.symm (z.1.1, z.2.1))).comp_continuous (continuous_subtype_val.subtype_mk fun y : N => le y.2)) Subtype.val_injective)
          fun y e => Prod.ext (d _ e) (d' _ e)).2
        have w' := j σ (fun y e => by
          rw [b y _ rfl]
          split_ifs with w
          exacts [one_mem _, a y (by simp [w, e])]) l' d'
        exact sub_add_cancel (((ρ ⟨g, (H O o).1⟩).1.1 - 1) * w) (((σ ⟨g, (H O o).1⟩).1.1 - 1) * w) ▸ add_mem this w'
  by_contra n
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (cl.isOpen_compl.preimage (continuous_const.mul continuous_id : Continuous fun y => g * y)) (by simpa using n)
  obtain ⟨e, i⟩ := pro U.toOpenSubgroup
  let ρ : Representation (ZMod p) (P ⧸ U.toSubgroup) (P ⧸ U.toSubgroup → ZMod p) := ⟨⟨fun x => LinearMap.funLeft _ _ (· * x), by ext; simp⟩, fun x y => by ext; simp [mul_assoc]⟩
  obtain ⟨F, h, f, f'⟩ := exists_nilpotentMulFiltration_of_pGroup_rep p _ _ ρ (.of_card i)
  have : CharP (Module.End (ZMod p) (P ⧸ U.toSubgroup → ZMod p)) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have : Finite (Module.End (ZMod p) (P ⧸ U.toSubgroup → ZMod p)) := DFunLike.finite _
  obtain ⟨K, k⟩ := h.bot
  let D' := D.map (QuotientGroup.mk' U.toSubgroup)
  obtain ⟨w, w0, ⟨x, hx⟩, wv⟩ := f' fun y => if y ∈ D' then 1 else 0
  have := B K O₀ o₀ _ F h w w0 ((ρ.toHomUnits.codRestrict _ f).comp ((QuotientGroup.mk' _).comp O₀.subtype))
    (((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp continuous_subtype_val)).comp (ρ.toHomUnits.codRestrict (h.U p) f)) fun y m => LinearMap.ext fun v => funext fun z => by
      obtain ⟨c, hc⟩ := wv v
      show w v (z * y.1) = w v z
      simp only [hc, Pi.smul_apply, mul_mem_cancel_right (show (y.1 : P ⧸ U.toSubgroup) ∈ D' from ⟨_, m, rfl⟩)]
  rw [k, AddSubgroup.mem_bot, sub_mul, one_mul, sub_eq_zero] at this
  have : w x (1 * g) = w x 1 := congrFun (DFunLike.congr_fun this x) 1
  simp only [hx, one_mul, one_mem, if_true, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at this
  obtain ⟨y, m, e⟩ := this
  exact u (QuotientGroup.eq.1 e.symm) (by simpa using m)
theorem genusClaim_zero_of_lemmas (lm : FirstCurveClaim) (vl : ThirdCurveClaim) (lf : LF) (l3 : L3) (co : CoveringsClaim) (nf : NoLeafExists) (z0 : ∀ (p : ℕ) [Fact p.Prime], AbsoluteGenusZero.Z0 p) : MotivesAndWeightsGiveCurveOfGenus 0 := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 h e l w
  subst e
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨ι, c | ⟨k, D, _, _, _, Y, a, c⟩⟩ := lf p m K Ω P E X p2 w
  · exact z0 p m K Ω P E X _ p2 rfl (lm p 0 _ K Ω P E X p2 h l) (vl p m K Ω P E X p2 ι c)
  · obtain ⟨k', D', _, _, _, Y', O, f, a', b, d, e, n⟩ := l3 p m P X.S k D Y ⊤ a
    exact (nf p m k' K Ω P E D' X Y' O ι p2 a' (d ▸ e ▸ co p 0 _ K Ω P E X p2 h D D' Y.i.toMonoidHom f _ ι Y.i.continuous Y.inj b n c) (z0 p) l).elim
end ProPGrothendieck.MotivicMarkedExtensions
