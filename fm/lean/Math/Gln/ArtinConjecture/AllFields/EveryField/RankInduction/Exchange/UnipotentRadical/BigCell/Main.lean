import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.BigCell.TraceAndPeriods
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.BigCell.Orientation
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
open Topology Filter Function Sh _root_.ArtinAllFields.Cx Lc
open CategoryTheory Par
open ArtinSoluble.Z.K.Ad (ev_idem ev_ext)
variable {p n M : ℕ} [hp : Fact p.Prime] {K R : Type} [Field K] [NumberField K] (X : Side p K) {B B' : Blk (n + n) M K} [CommRing R] [Algebra ℤ_[p] R]
  {δ δ' : Fin (n + n) → (Af K)ˣ →* Rˣ} {V : Set (Pl K)} {v : Pl K}

theorem locDeg_ne (h : v ∈ wild p K) : locDeg p v ≠ 0 := by
  have : WithZero.log (v.valuation K p) < 0 := (WithZero.log_lt_iff_lt_exp (by simp [hp.out.ne_zero])).2 (mem_wild.1 h)
  refine mul_ne_zero (by omega) ((dvd_iff_padicValNat_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)).1 (hp.out.dvd_iff_not_coprime.2 fun c => ?_))
  obtain ⟨a, b, e⟩ := c.cast (R := NumberField.RingOfIntegers K)
  exact v.asIdeal.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ a h) (Ideal.mul_mem_left _ b v.asIdeal.absNorm_mem))

theorem big_iff (a) : Big B a ↔ IsBig B.V a := forall₂_congr fun v _ => by
  rw [RingHom.map_det, ← Matrix.det_submatrix_equiv_self (finCongr (show n = (n + n) / 2 by omega))]
  exact .of_eq (congrArg (Matrix.det · ≠ 0) (Matrix.ext fun i j => congrArg (fun i => ev v (a.val i (j.castAdd n))) (Fin.ext (show (n + n) / 2 + i = n + i by omega))))

theorem tri_conj {i j : Fin (n + n)} (lt : i < j) (same : v ∈ V → (i.1 < n ↔ j.1 < n)) {u : GA K (n + n)} {t} (e : u.val = 1 + Matrix.single i j (idem {v} * t)) :
    X.IsTri (yy n V * (u * yy n V)) 1 := fun a b le => ev_ext fun w => by
  rw [ev_nat]
  by_cases m : w ∈ V
  · have k : ∀ a b, (evG w (yy n V * (u * yy n V))).val a b = (evG w u).val (finAddFlip a) (finAddFlip b) := finSumFinEquiv.surjective.forall₂.2 fun a b => by
      obtain ⟨A, B, C, D, e⟩ := exists_blocks w u
      simp only [finAddFlip, Equiv.trans_apply, Equiv.symm_apply_apply, ← Face.toBlockMatrix_apply]
      cases a <;> cases b <;> simp [bl_evG_yy_eq_fromBlocks m, e, Matrix.fromBlocks_multiply]
    have : i = finAddFlip a → j = finAddFlip b → w ≠ v := fun x y z => by have := same (z ▸ m); have := val_flip a; have := val_flip b; omega
    refine (k a b).trans ?_
    simp [val_evalGL, e, Matrix.one_apply, Matrix.single_apply, apply_ite (ev w), ev_idem]; tauto
  · change (evG w _).val a b = _
    simp [evG_yy_of_not_mem m, val_evalGL, e, Matrix.one_apply, show ¬ (i = a ∧ j = b) by omega]

section
variable (le : V ⊆ wild p K) (o : ∀ v, B.o v + M ≤ n ∨ n ≤ B.o v)
include le o

theorem le_half : (blockParabolicSubgroup₃ B).comap (part (wild p K)) ≤ Half n V := fun a h => mem_up.2 fun v m i j x y => by
  simpa [le m, val_evalGL] using h v (lab_lt_lab_iff.2 ⟨show j < i by omega, fun ⟨⟨_, _⟩, _, _⟩ => by have := o v; omega⟩)

theorem un_mem_parRel (z : Nil n V) : (un z, 1, 1) ∈ parRel X (wild p K) δ B := by
  have k : ∀ i j : Fin (n + n), (i.1 < n → j.1 < n) → (un z).val i j = if i = j then 1 else 0 := finSumFinEquiv.surjective.forall₂.2 fun i j => by
    simp only [← Face.toBlockMatrix_apply, Equiv.apply_eq_iff_eq]
    cases i <;> cases j <;> simp [unipotentEmbedding_apply, Matrix.one_apply]
  refine ⟨1, ?_, by simp⟩
  rw [show part (wild p K) (un z) = un z from ga_ext fun v => by rw [evalGL_part, ite_eq_left_iff]; exact fun h => (evG_un_of_notMem (fun m => h (le m)) z).symm]
  refine ⟨map_one _, fun v _ i j => ?_, by simp, fun v i j l _ => ?_⟩
  · rw [k _ _ (by have := o v; simp only [Blk.idx]; omega)]; simp [(idx_mono B v).injective.eq_iff, Matrix.one_apply]
  · rw [k _ _ (by omega)]; simp [Matrix.one_apply]
end

variable (h : Halves p B B') (ch : IsChar p (wild p K) δ) (ch' : IsChar p (wild p K) δ')

theorem zero_on {T δ₀} (e : B.V = T) (le : T ⊆ wild p K) {Q : Subgroup (GA K (n + n))} (sub : (blockParabolicSubgroup₃ B).comap (part (wild p K)) ≤ Q)
    {f : indSub (parRel X (wild p K) δ B) (ps X T δ₀)} (z : ∀ a ∈ Q, (f.1 a).1 1 = 0) {a} (m : a ∈ Q) : f.1 a = 0 := by
  subst e
  refine ps_gen X (finite_wild p K) le (δ := δ) fun b k => ?_
  rw [← inv_mul_cancel_right a b.1, f.2.1 b k]
  exact z _ (mul_mem m (inv_mem (sub (tri_mem k.choose_spec.1))))

include h in
theorem le_halves : (blockParabolicSubgroup₃ B).comap (part (wild p K)) ≤ Half n B.V ∧ (blockParabolicSubgroup₃ B').comap (part (wild p K)) ≤ Half n B.V := by
  constructor <;> exact le_half h.le fun v => by have := h.fst v; have := h.snd v; omega

include h ch ch'

set_option maxHeartbeats 800000 in
theorem exists_vector_determining_period {δ₀ : Fin M → _ →* Rˣ} (sm : ∀ i, IsLocallyConstant (δ₀ i ∘ part B.V)) : ∃ w₁ : indSub (parRel X (wild p K) δ B) (ps X B.V δ₀), (w₁.1 1).1 1 = 1 ∧
    ∀ P : indSub (parRel X (wild p K) δ B) (ps X B.V δ₀) →ₗ[R] indSub (parRel X (wild p K) δ' B') (ps X B.V δ₀), (∀ w, (∀ a ∈ Half n B.V, w.1 a = 0) → P w = 0) →
      (∀ q : Half n B.V, ∃ z : ℤ, ∀ w, (P w).1 q.1⁻¹ = z • (P (indRho _ _ (flip q) w)).1 1) → ((P w₁).1 1).1 1 = 0 → ∀ w, (P w).1 1 = 0 := by
  have fin := finite_wild p K
  obtain ⟨δ₁, ⟨f₁, one⟩, e, he⟩ := exists_ps X fin ch.nil ch.smooth h.le sm
  obtain ⟨E, su, hE, eqv⟩ : ∃ E : ps X (wild p K) δ₁ →ₗ[R] indSub (parRel X (wild p K) δ B) (ps X B.V δ₀), Surjective E ∧ (∀ f a, ((E f).1 a).1 1 = f.1 a) ∧
      ∀ u f, E ((ps X _ δ₁).ρ u f) = indRho _ _ u (E f) := ⟨e.inv.hom.toLinearMap, fun w => ⟨e.hom.hom w, congrArg (·.hom w) e.hom_inv_id⟩,
    fun f a => (he _ a).symm.trans (congrArg (fun φ => (φ.hom f).1 a) e.inv_hom_id), Rep.hom_comm_apply e.inv⟩
  have tri {b} (t : X.IsTri b 1) : ∀ f : indSub (parRel X (wild p K) δ' B') (ps X B.V δ₀), (f.1 b).1 1 = (f.1 1).1 1 := by
    rw [← h.same] at sm ⊢
    obtain ⟨_, -, e, he⟩ := exists_ps X fin ch.nil ch'.smooth (h.same.trans_subset h.le) sm
    exact fun f => by simpa [he] using ((Par.mem_ps fin).1 (e.hom.hom f).2).eqv t 1
  refine ⟨E f₁, (hE ..).trans one, fun P van act z w => zero_on X h.same h.le (le_halves h).2 (fun a m => ?_) (one_mem _)⟩
  suffices all : ∀ w, ((P w).1 1).1 1 = 0 by
    obtain ⟨z, k⟩ := act ⟨_, inv_mem m⟩
    simpa [all] using congrArg (·.1 1) (k w)
  obtain ⟨L, hL⟩ : ∃ L : ps X (wild p K) δ₁ →ₗ[R] R, ∀ f, L f = ((P (E f)).1 1).1 1 :=
    ⟨⟨⟨fun f => ((P (E f)).1 1).1 1, fun _ _ => by simp⟩, fun _ _ => by simp⟩, fun _ => rfl⟩
  refine su.forall.2 fun f => ?_
  suffices L (f - (f.1 1 : R) • f₁) = 0 by simpa [hL, z]
  refine jacquet (M := n) (T := B.V) ch.nil L (fun f z => ?_) (fun v i j lt same u t hu => ?_) (by simp [one])
  · rw [hL, van _ fun a => zero_on X rfl h.le (le_halves h).1 (by simpa only [hE])]; rfl
  have t := tri_conj X lt same hu
  have m : yy n B.V * (u * yy n B.V) ∈ Half n B.V := borel_le_up fun a b (l : b < a) => (t a b l.le).trans (by simp [l.ne'])
  have m' : u ∈ Half n B.V := borel_le_up fun a b (l : b < a) => by simp [hu, l.ne', show ¬ (i = a ∧ j = b) by omega]
  refine (act ⟨_, inv_mem m⟩).imp fun z k f => ?_
  rw [flip_eq (fin.subset h.le) (by simpa [mul_assoc]), inv_inv] at k
  rw [hL, hL, ← tri t, k, eqv]; simp [mul_assoc]

set_option maxHeartbeats 800000 in
theorem main (sw : IsSwap p B B' δ δ') {c} (hc : radDim p B = c) :
    ∃ t : ∀ π, (Sh.par X (wild p K) δ B).obj π ⟶ (std (c + 1)).obj ((Sh.par X (wild p K) δ' B').obj π),
      (∀ π π' (f : π ⟶ π'), IsSmoothRep π → IsSmoothRep π' → (Sh.par X _ δ B).map f ≫ t π' = t π ≫ (std _).map ((Sh.par X _ δ' B').map f)) ∧
      (∀ π, IsSmoothRep π → SupportedOffBigCell (t π ≫ (dS _).app _)) ∧
      ∀ δ₀ : Fin M → (Af K)ˣ →* Rˣ, (∀ i, IsLocallyConstant (δ₀ i ∘ part B.V)) → ∀ γ, γ ≫ (dS _).app _ = 0 →
        ∃ (r : R) (β : _), SupportedOffBigCell (r • t (Sh.ps X B.V δ₀) - γ - β ≫ (dS c).app _) := by
  have fin := (finite_wild p K).subset h.le
  have : NeZero n := ⟨by have := h.fst h.ne.some; have := h.pos; omega⟩
  have cp := cpt_par X (wild p K) δ fin
  have cp' := cpt_par X (wild p K) δ' (B := B') (h.same ▸ fin)
  have sub : ∀ b ∈ parRel X (wild p K) δ B, b.1 ∈ Half n B.V := fun b ⟨_, t, _⟩ => (le_halves h).1 (tri_mem t)
  have cq : IsClosed ((blockParabolicSubgroup₃ B').comap (part (wild p K)) : Set (GA K (n + n))) := isClosed_parabolic.preimage (continuous_part _)
  have rep (π) := exists_rep X (V := π) (finite_wild p K) ch.nil ch'.smooth (h.same.trans_subset h.le)
  have rel := un_mem_parRel X (B := B') (δ := δ') h.le fun v => by have := h.snd v; omega
  have boundary₂ {π k} {Φ : (Sh.par X (wild p K) δ B).obj π ⟶ (std k).obj ((Sh.par X (wild p K) δ' B').obj π)} (z : ∀ f ∈ opn B.V _ π, ∀ s, atOne Φ f s = 0) : SupportedOffBigCell Φ :=
    fun f m => z f fun a x => m a (mt (big_iff a).1 x)
  obtain ⟨u, cu⟩ := exists_cut n fin h.ne
  obtain ⟨e, L, τ, μ, ad, st, ms, m, hm⟩ := exists_meas (M := n) (V := B.V) (g := c) X ch.nil (by rw [← hc, radDim, show (n + n) / 2 = n by omega])
  obtain ⟨t, nat, ht⟩ := ms.exists_trace (𝔅 := parRel X (wild p K) δ B) cu cp' cq (le_halves h).2 rep fun q x m => by
    rw [adj, MonoidHom.comp_apply, Face.det_ad, if_pos rfl, inv_inv]
    exact rel_swap h sw m (fun _ k => evG_half k q) (fun _ k => flip_on k q) fun _ k => flip_off k q
  refine ⟨t, nat, fun π sm => boundary₂ fun f m s => (atOne_standardDifferential ..).trans (ht π sm f m s).1, fun δ₀ sm γ dγ => ?_⟩
  have md := isMod_ps X fin ch.nil sm
  have := (Sh.isMod_par X (finite_wild p K) ch.nil ch.smooth h.le md).free
  obtain ⟨w, one, probe⟩ := exists_vector_determining_period X h ch ch' sm
  obtain ⟨l, hl⟩ : ∃ l : ps X B.V δ₀ →ₗ[R] R, ∀ f : ps X B.V δ₀, f.1 1 = l f := ⟨⟨⟨(·.1 1), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  suffices key : ∀ π, IsSmoothRep π → Module.Free R (indSub (parRel X (wild p K) δ B) π) → ∀ (l : π →ₗ[R] R) (w : indSub (parRel X (wild p K) δ B) π), l (w.1 1) = 1 →
      (∀ P : indSub (parRel X (wild p K) δ B) π →ₗ[R] indSub (parRel X (wild p K) δ' B') π, (∀ w, (∀ a ∈ Half n B.V, w.1 a = 0) → P w = 0) →
        (∀ q : Half n B.V, ∃ z : ℤ, ∀ w, (P w).1 q.1⁻¹ = z • (P (indRho _ _ (flip q) w)).1 1) → l ((P w).1 1) = 0 → ∀ w, (P w).1 1 = 0) →
      ∀ γ, γ ≫ (dS _).app _ = 0 → ∃ (r : R) (β : _), SupportedOffBigCell (r • t π - γ - β ≫ (dS c).app _) from
    key _ md.smooth this l w ((hl _).symm.trans one) (fun P a b c => probe P a b ((hl _).trans c)) γ dγ
  clear! δ₀
  intro π sm _ l w one probe γ dγ
  obtain ⟨A, rep⟩ := rep π sm
  obtain ⟨b, box⟩ := exists_box π fin cp sub
  obtain ⟨r, hr⟩ : ∃ r, r = m * l ((period γ τ (b L w).1).1 1) := ⟨_, rfl⟩
  have df (f) : atOne (r • t π - γ) f = fun s => r • atOne (t π) f s - atOne γ f s := rfl
  have cl (f) (m : f ∈ opn B.V _ π) (s) : ArtinSoluble.Z.K.cob (atOne (r • t π - γ) f) s = 0 := by
    rw [df, ArtinSoluble.Z.K.cob_sub, ArtinSoluble.Z.K.cob_smul, (ht π sm f m s).1, ← atOne_standardDifferential, dγ, smul_zero]; exact sub_self _
  refine ⟨r, (box.exact fin ad ch.nil st rel cl cu cp sub cp' cq (le_halves h).2 rep (probe (period (r • t π - γ) τ ∘ₗ (opn ..).subtype ∘ₗ b L) (fun w z => ?_)
    (box.period_act fin ad ch.nil st rel cl) ?_)).imp fun β e => boundary₂ fun f m s => sub_eq_zero.2 ((e f m s).trans (atOne_standardDifferential β f s).symm)⟩
  · exact (congrArg (period (r • t π - γ) τ) (opn_ext_of_eq_on_big_cell fin (b L w).2 (zero_mem _) fun n q m => by simp [box _ st.lat w n q m, z q m])).trans (map_zero _)
  have k (s) : atOne (t π) (b L w).1 s = μ s L • w.1 1 := by
    rw [(ht π sm _ (b L w).2 s).2, ← integ_ite (ms.dist s).empty]; simp only [box _ st.lat w _ 1 (one_mem _)]
  rw [period_apply] at hr
  change l ((period (r • t π - γ) τ (b L w).1).1 1) = 0
  rw [period_apply, df]
  simp only [inv_one, map_one, Module.End.one_apply, one_mul, Kron.map_kuhn, df, k, map_sub, map_smul, one,
    smul_eq_mul, mul_one, Kron.kuhn_sub, Kron.kuhn_const_mul] at hr ⊢
  rw [hr, mul_right_comm, hm, one_mul, sub_self]

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
