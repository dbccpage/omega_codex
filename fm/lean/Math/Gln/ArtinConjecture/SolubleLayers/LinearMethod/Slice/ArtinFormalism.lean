import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.EulerFactors.LeadingTerm
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism.ProductFormula
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}
  {y : Gen X} {η : 𝔾 p → y.V.O} {W : ι → PlaceAboveAuxiliaryPrime D} {W' : κ → PlaceAboveAuxiliaryPrime D} {π : κ → ι} {L L' : Fld D} {b : Bool}

structure Above (L L' : LimitField p) (W : ι → PlaceAboveAuxiliaryPrime D) (W' : κ → PlaceAboveAuxiliaryPrime D) (π : κ → ι) : Prop
    extends G.Over L L' (fun i => (W i).w) (fun a => (W' a).w) π where
  fst : ∀ a, (W' a).1 = (W (π a)).1

theorem exists_above (le : L'.U ≤ L.U) (d : Distinct L.U fun i => (W i).w) : ∃ (n : ℕ) (W' : Fin n → PlaceAboveAuxiliaryPrime D) (π : _), Above L.U L'.U W W' π := by
  obtain ⟨n, v, π, o⟩ := G.exists_over d le
  choose V V1 V2 using fun a => SliceEulerFactors.exists_placeAboveAuxiliaryPrime_eq _ (o.mem a)
  exact ⟨n, V, π, by simpa only [V2] using o, V1⟩

theorem Above.sum {ι' κ' : Type} {V : ι' → PlaceAboveAuxiliaryPrime D} {V' : κ' → PlaceAboveAuxiliaryPrime D} {ρ} (o : Above L.U L'.U W W' π) (o' : Above L.U L'.U V V' ρ) (le : L'.U ≤ L.U)
    (d : Distinct L.U fun i => (Sum.elim W V i).w) : Above L.U L'.U (Sum.elim W V) (Sum.elim W' V') (Sum.map π ρ) := by
  have mem : ∀ a, (Sum.elim W' V' a).w ∈ (Sum.elim W V (Sum.map π ρ a)).w.prime L.U := Sum.forall.2 ⟨o.mem, o'.mem⟩
  refine ⟨⟨d, fun a b m => ?_, mem, Sum.forall.2 ⟨fun i v m => Sum.exists.2 (.inl (o.surj i v m)), fun i v m => Sum.exists.2 (.inr (o'.surj i v m))⟩⟩,
    Sum.forall.2 ⟨o.fst, o'.fst⟩⟩
  have e := d _ _ (((SliceEulerFactors.prime_eq (mem b)).symm.trans ((SliceEulerFactors.prime_eq (m.imp fun _ h => ⟨le h.1, h.2⟩)).trans (SliceEulerFactors.prime_eq (mem a)))).le (Place.mem_prime_self ..))
  rcases a with a | a <;> rcases b with b | b
  exacts [congrArg _ (o.upper a b m), (Sum.inl_ne_inr e).elim, (Sum.inr_ne_inl e).elim, congrArg _ (o'.upper a b m)]

theorem Above.at_upper (o : Above L.U L'.U W W' π) (h : At false L y.x η W) (le : L'.U ≤ L.U) (un : UnramOutside D.K L'.U y.x.T.S) : At false L' y.x η W' :=
  ⟨nofun, un, h.fin.res le, fun a => by rw [o.fst, h.thru], o.upper⟩

theorem SliceEulerFactors.exists_dual (y : Gen X) {L L' : LimitField p} (le : L' ≤ L) [(L'.toSubgroup.subgroupOf L).Normal]
    (comm : ∀ a b : _ ⧸ L'.toSubgroup.subgroupOf L, a * b = b * a) {k : ℕ} (e : L'.toSubgroup.relIndex L = p ^ k) :
    ∃ θ : Fin (p ^ k) → 𝔾 p → y.V.O, Dual L L' θ ∧ θ 0 = 1 := by
  classical
  obtain ⟨A, _, _, π, surj, ker, card⟩ : ∃ (A : Type) (_ : CommGroup A) (_ : Finite A) (π : L.toSubgroup →* A),
      Surjective π ∧ (∀ g : L.toSubgroup, g.1 ∈ L' → π g = 1) ∧ Nat.card A = p ^ k :=
    ⟨_ ⧸ L'.toSubgroup.subgroupOf L, ⟨comm⟩, inferInstance, QuotientGroup.mk' (L'.toSubgroup.subgroupOf L), QuotientGroup.mk_surjective, 
      fun g => (QuotientGroup.eq_one_iff (N := L'.toSubgroup.subgroupOf L) g).2, e⟩
  have n0 := Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := A))
  have : HasEnoughRootsOfUnity y.V.O (Monoid.exponent A) := ⟨((G.MkValues.splits_of_closed y.Ω _ (Polynomial.cyclotomic.monic _ y.V.O)).exists_eval_eq_zero
    (Polynomial.degree_cyclotomic_pos _ _ n0).ne').imp fun _ => (Polynomial.isRoot_cyclotomic_iff_charZero n0).1, inferInstance⟩
  have c := (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A y.V.O).trans card
  have E := (Nat.equivFinOfCardPos (c.trans_ne (NeZero.ne _))).trans (finCongr c)
  obtain ⟨E, E0⟩ : ∃ E : Fin (p ^ k) ≃ (A →* y.V.Oˣ), E 0 = 1 := ⟨(Equiv.swap 0 (E 1)).trans E.symm, by simp⟩
  refine ⟨fun s g => if h : g ∈ L then (E s (π ⟨g, h⟩)).1 else 1, ⟨le, ⟨k, by simp⟩, by simp [e], fun s g a h b => ?_, fun s g m => ?_,
    fun s s' h => E.injective (MonoidHom.ext (surj.forall.2 fun g => Units.ext ?_))⟩, funext fun g => by simp [E0]⟩
  · rw [dif_pos a, dif_pos b, dif_pos (mul_mem a b), ← Units.val_mul, ← map_mul, ← map_mul]; rfl
  · rw [dif_pos (le m), ker _ m, map_one]; rfl
  · simpa only [dif_pos (show g.1 ∈ L from g.2)] using h g g.2

theorem exists_dual (y : Gen X) {L L' : LimitField p} (le : L' ≤ L) (comm : ∀ g ∈ L, ∀ h ∈ L, g * h * g⁻¹ * h⁻¹ ∈ L') {k : ℕ}
    (e : L'.toSubgroup.relIndex L = p ^ k) : ∃ θ : Fin (p ^ k) → 𝔾 p → y.V.O, Dual L L' θ ∧ θ 0 = 1 := by
  have : (L'.toSubgroup.subgroupOf L).Normal := ⟨fun n m g => (mul_mem_cancel_right (inv_mem (show n.1 ∈ L' from m))).1 (comm g g.2 n n.2)⟩
  exact SliceEulerFactors.exists_dual y le (QuotientGroup.mk_surjective.forall₂.2 fun a b =>
    commutatorElement_eq_one_iff_mul_comm.1 ((QuotientGroup.eq_one_iff (a * b * a⁻¹ * b⁻¹)).2 (comm a a.2 b b.2))) e

def Dual.toHom {L L' : LimitField p} {θ : σ → 𝔾 p → O} (d : Dual L L' θ) (s : σ) : L.toSubgroup →* Oˣ :=
  MonoidHom.toHomUnits ⟨⟨(θ s ·), d.triv s 1 (one_mem _)⟩, fun a b => d.mul s a a.2 b b.2⟩

theorem Dual.normal {L L' : LimitField p} {θ : σ → 𝔾 p → O} [IsDomain O] (d : Dual L L' θ) : (L'.toSubgroup.subgroupOf L).Normal := by
  have le : L'.toSubgroup.subgroupOf L ≤ ⨅ s, (d.toHom s).ker := le_iInf fun s g m => Units.ext (d.triv s g m)
  have := Subgroup.finiteIndex_of_le le
  rw [le.eq_of_not_lt fun lt => ((G.Artin.card_le_index _ (ψ := d.toHom) (fun s t e => d.inj s t fun g m => congrArg (fun f => (f ⟨g, m⟩).1) e)
    (iInf_le _)).trans_lt (Subgroup.index_strictAnti lt)).ne d.card]
  exact Subgroup.normal_iInf_normal fun _ => inferInstance

theorem Dual.isFin {θ : σ → 𝔾 p → O} [IsDomain O] (d : Dual L.U L'.U θ) {T : SliceModulus D} (u : UnramOutside D.K L'.U T.S) (s) :
    (T.lv.res L.le_K).IsFin (θ s) := by
  obtain ⟨k, e⟩ := d.degree
  have := d.normal
  refine KuriharaNumbers.KuriharaLevel.isFin_of (d.mul s) (k := k) (fun g m => ?_) L'.U (fun g _ => d.triv s g) fun w n g a m => d.triv s g (u w n ⟨a, L.le_K m⟩)
  rw [← e, d.card]
  exact (congrArg Units.val ((d.toHom s).map_pow ⟨g, m⟩ _)).symm.trans (d.triv s _ ((L'.U.toSubgroup.subgroupOf L.U).pow_index_mem ⟨g, m⟩))

structure SliceEulerFactors.Factors (M : Meas X) (t : Bool) (L L' : Fld D) (b : σ → Bool) (θ : σ → 𝔾 p → y.V.O) : Prop where
  le : L'.U ≤ L.U
  normal : (L'.U.toSubgroup.subgroupOf L.U).Normal
  unram : UnramOutside D.K L'.U y.x.T.S
  branch : ∀ s, b s = true → L = .K
  fin : ∀ s, (y.x.T.lv.res L.le_K).IsFin (θ s)
  law : ∀ (O : Type) [CommRing O] [IsDomain O] (j : y.V.O →+* O) (x : KuriharaNumbers.BoundaryTwist D.B L.U X.Λ O), Injective j → Injective x.coef → IsLevel D.K x.T.S →
    y.x.T.S ⊆ x.T.S → Associated (∏ s, (M.sys t (b s) L).val (x.mul (j ∘ θ s))) ((M.sys t false L').val (x.res le))

theorem SliceEulerFactors.to_red (h : (y.x.T.lv.res L.le_K).IsFin η) : (y.x.to L η).map y.V.red = (y.x.tw.res L.le_K).map y.V.red :=
  (KuriharaNumbers.BoundaryTwist.mul_map (x := y.x.tw.res L.le_K) h _).trans ((KuriharaNumbers.BoundaryTwist.mul_congr _ (red_fin h)).trans (KuriharaNumbers.BoundaryTwist.mul_one _))

theorem SliceEulerFactors.isUnit_to {θ : KuriharaNumbers.Sys D.B L.U X.Λ} (h : (y.x.T.lv.res L.le_K).IsFin η) (u : IsUnit (θ.val (y.x.tw.res L.le_K))) : IsUnit (θ.val (y.x.to L η)) :=
  (y.V.isUnit_iff _).2 ((congrArg θ.val (to_red h)).trans_ne ((y.V.isUnit_iff _).1 u))

namespace Meas.Laws
variable (hM : M.Laws) (r : M.Reg y.x) (t : Bool)
include hM r

omit r in
theorem isUnit_step (g : IsGaloisExt L.U.toSubgroup L'.U) (e : L'.U.toSubgroup.relIndex L.U = p) (un : UnramOutside D.K L'.U y.x.T.S)
    (u : IsUnit ((M.sys t false L).val (y.x.tw.res L.le_K))) : IsUnit ((M.sys t false L').val (y.x.tw.res L'.le_K)) := by
  have := G.Fld.normal g
  have : IsCyclic (_ ⧸ L'.U.toSubgroup.subgroupOf L.U) := isCyclic_of_prime_card e
  obtain ⟨θ, d, -⟩ := SliceEulerFactors.exists_dual y (L := L.U) (L' := L'.U) g.le IsCyclic.commGroup.mul_comm (e.trans (pow_one p).symm)
  have := (hM.artin t L L' _ (y.x.tw.res L.le_K) _ θ d (by rw [SliceEulerFactors.coef_res]; exact y.injective) y.x.T.lv.level y.x.T.R_subset un).isUnit
    (IsUnit.prod_univ_iff.2 fun s => SliceEulerFactors.isUnit_to (d.isFin un s) u)
  rwa [SliceEulerFactors.res_res] at this

theorem isUnit (h : At b L y.x η W) : IsUnit ((M.sys t b L).val (y.x.to L η)) := by
  refine SliceEulerFactors.isUnit_to h.fin ?_
  have base : ∀ b, IsUnit ((M.sys t b .K).val (y.x.tw.raise le_rfl)) := fun b => by
    rw [KuriharaNumbers.Sys.NormRel.val_raise (x := y.x.tw) ((hM.normRel t b .K fun _ => rfl).mono y.x.T.ramifiedPlaces_subset_sliceModulus)]
    exact (System.isUnit_eul _ _ fun _ m => (m.2 m.1).elim).mul (r t b)
  obtain ⟨br, un, -, -, -⟩ := h
  cases b
  swap
  · obtain rfl := br rfl; exact base _
  clear br
  obtain ⟨U, hU⟩ := L
  induction hU with
  | K => exact base _
  | Kω => exact ((hM.artinω t y.x.T.lv y.x.T.R_subset).map y.x.f).isUnit (by rw [y.x.f.map_mul]; exact (r t false).mul (r t true))
  | @step U U' hU g e n ih =>
    exact hM.isUnit_step t (L := ⟨U, hU⟩) (L' := ⟨U', hU.step g e n⟩) g e un (ih fun w n => (un w n).trans g.le)

theorem red_A (h : At b L y.x η W) (J : Finset ι) (e : ∀ i ∈ J, η ((W i).mark L.U).φ = 1) :
    y.V.red (M.A t b L y.x η W J) = y.V.red (M.A t b L y.x 1 W J) := by
  have h1 : At b L y.x 1 W := { h with fin := KuriharaNumbers.KuriharaLevel.isFin_one }
  rw [← hM.A_map_on y.near h t (hM.isUnit r t h) _ e, ← hM.A_map_on y.near h1 t (hM.isUnit r t h1) _ fun _ _ => rfl]
  exact congrFun (hM.A_congr (x := y.x.map y.V.red) (fun a n => (y.near a n).map y.V.red) (h1.map _) t
    (fun g m => (SliceEulerFactors.red_fin h.fin g m).trans (SliceEulerFactors.red_fin h1.fin g m).symm) fun i => ⟨rfl, Place.mem_prime_self ..⟩) J

open MvPolynomial (C) in
theorem ev_factors_full {b : σ → Bool} {θ : σ → 𝔾 p → y.V.O} (d : SliceEulerFactors.Factors M t L L' b θ) (h : At false L y.x η W) (o : Above L.U L'.U W W' π) {Z}
    (hZ : IsPrimeSet D.K.toSubgroup Z) (mem : ∀ i, (W i).w ∈ Z) (full : ∀ v ∈ Z, ∃ i, v ∈ (W i).w.prime L.U) :
    G.ev (C ∘ M.A t false L' y.x η W') (fun a => .X (π a)) = ∏ s, G.ev (C ∘ M.A t (b s) L y.x (η * θ s) W) fun i => C (deg L.U L'.U (W i).w : y.V.O) * .X i := by
  obtain ⟨T, le, tame, cov⟩ := SliceEulerFactors.exists_level h hZ mem
  replace cov := fun v m => (cov v m).imp_left (full v)
  let j : y.V.O →+* MvPolynomial ι y.V.O := C
  obtain ⟨F, lev, arc⟩ : ∃ F : KuriharaNumbers.BoundaryTwist D.B L.U X.Λ _, T.S = F.T.S ∧
      ((y.x.to L η).map j).IsArc F (fun i => (W i).mark L.U) (fun i => j (deg L.U L'.U (W i).w) * .X i) fun _ => 1 :=
    ⟨_, by rfl, (tame.exists_arc (x := (y.x.to L η).map j) (fun _ m => le (.inl m)) (fun i => le (.inr (mem i))) _ _).choose_spec⟩
  rw [lev] at cov
  have hs : ∀ s, At (b s) L y.x (η * θ s) W := fun s => ⟨d.branch s, h.2, h.3.mul (d.fin s), h.4, h.5⟩
  have h' := o.at_upper h d.le d.unram
  choose n c c0 low using fun s => SliceEulerFactors.lead hM (hs s) t (hM.isUnit r t (hs s)) j (F.mul (PowerSeries.C.comp j ∘ θ s))
    (fun i => j (deg L.U L'.U (W i).w) * .X i) (fun _ => 1) (fun _ => one_ne_zero) (by
      rw [show y.x.to L (η * θ s) = _ from (KuriharaNumbers.BoundaryTwist.mul_mul (x := y.x.tw.res L.le_K) h.fin (d.fin s)).symm, KuriharaNumbers.BoundaryTwist.mul_map (x := y.x.to L η) (d.fin s)]
      simp only [j.map_one, one_mul]; exact SliceEulerFactors.arc_mul arc h.isDeep ((d.fin s).map j)) cov
  obtain ⟨n', c', c0', up⟩ := SliceEulerFactors.lead hM h' t (hM.isUnit r t h') j (F.res d.le) (fun a => .X (π a)) (fun a => deg L.U L'.U (W (π a)).w)
    (fun _ => Nat.cast_ne_zero.2 (Subgroup.FiniteIndex.index_ne_zero (H := L'.U.toSubgroup.subgroupOf _))) (by
      have := SliceEulerFactors.arc_res (SliceEulerFactors.arc_comp arc π) d.le (d := fun a => deg L.U L'.U (W (π a)).w) (fun a => h.isDeep (π a)) h'.isDeep fun a => by
        obtain ⟨g, m, e⟩ := o.mem a
        refine ⟨g, m, (PlaceAboveAuxiliaryPrime.mark_conj (L.le_K m) (fun x hx => d.normal.conj_mem ⟨x, d.le hx⟩ hx ⟨g, m⟩) (o.fst a) e).trans
          (Marked.ext rfl rfl (congrArg (g * · * g⁻¹) ?_))⟩
        rw [PlaceAboveAuxiliaryPrime.mark, G.Artin.deg_tower L.le_K d.le, pow_mul]; exact conj_pow.symm
      rw [show y.x.to L' η = (y.x.to L η).res d.le by rw [KuriharaNumbers.BoundaryTwist.mul_res (x := y.x.tw.res L.le_K) h.fin, SliceEulerFactors.res_res]]
      simp only [map_natCast, mul_one] at this ⊢; exact this) fun v m => (cov v m).imp_left fun ⟨i, m⟩ => o.surj i v m
  have low := Expansion.Lead.prod .univ fun s _ => low s
  rw [Finset.prod_mul_distrib, ← map_prod] at low
  have inj : Injective (PowerSeries.C.comp j) := PowerSeries.C_injective.comp (MvPolynomial.C_injective ι _)
  have z : ∀ {ι : Type} [Fintype ι] (a : Finset ι → y.V.O), G.ev a (fun _ => 0) = a ∅ := fun a =>
    (Fintype.sum_eq_single ∅ fun J n => by simp [n]).trans (mul_one _)
  refine SliceEulerFactors.eq_of_lead low up (d.law _ _ F inj ?_ (lev ▸ T.level) arc.le) (Finset.prod_ne_zero_iff.2 fun s _ => c0 s) c0' ?_ ?_
  · rw [show ⇑F.coef = PowerSeries.C.comp j ∘ (y.x.to L η).coef from funext arc.arc.alg, h.coef_to]; exact inj.comp y.injective
  · simp [j, SliceEulerFactors.map_ev, z, fun s => hM.A_empty y.near (hs s) t (hM.isUnit r t (hs s))]
  · simp [j, SliceEulerFactors.map_ev, z, hM.A_empty y.near h' t (hM.isUnit r t h')]

omit r in
theorem ev_inl {V : κ → PlaceAboveAuxiliaryPrime D} (h : At b L y.x η (Sum.elim W V)) (j : y.V.O →+* O) {u : ι ⊕ κ → O} (e : ∀ a, u (.inr a) = 0) :
    G.ev (fun J => j (M.A t b L y.x η (Sum.elim W V) J)) u = G.ev (j ∘ M.A t b L y.x η W) (u ∘ .inl) := by
  rw [show M.A t b L y.x η W = _ from hM.A_comp y.near h t Sum.inl_injective, ← SliceEulerFactors.ev_part Sum.inl_injective (by simp [e])]; rfl

theorem ev_factors {b : σ → Bool} {θ : σ → 𝔾 p → y.V.O} (d : SliceEulerFactors.Factors M t L L' b θ) (h : At false L y.x η W) (o : Above L.U L'.U W W' π)
    (j : y.V.O →+* O) (u : ι → O) : G.ev (j ∘ M.A t false L' y.x η W') (u ∘ π) =
      ∏ s, G.ev (j ∘ M.A t (b s) L y.x (η * θ s) W) fun i => deg L.U L'.U (W i).w * u i := by
  obtain ⟨n, V, Z, h, hZ, mem, full⟩ := SliceEulerFactors.exists_full h
  obtain ⟨m, V', ρ, o'⟩ := exists_above (W := V) d.le (h.comp Sum.inr_injective).distinct
  replace o := o.sum o' d.le h.distinct
  have e := congrArg (MvPolynomial.eval₂Hom j (Sum.elim u 0)) (hM.ev_factors_full r t d h o hZ mem full)
  simp only [map_prod, SliceEulerFactors.map_ev, comp_apply, map_mul, map_natCast, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X'] at e
  rw [hM.ev_inl t (o.at_upper h d.le d.unram) j (by simp)] at e
  exact e.trans (Finset.prod_congr rfl fun s _ => hM.ev_inl t ⟨d.branch s, h.2, h.3.mul (d.fin s), h.4, h.5⟩ j (by simp))

theorem ev_artin {θ : σ → 𝔾 p → y.V.O} (d : Dual L.U L'.U θ) (h : At false L y.x η W) (un : UnramOutside D.K L'.U y.x.T.S)
    (o : Above L.U L'.U W W' π) (j : y.V.O →+* O) (u : ι → O) : G.ev (j ∘ M.A t false L' y.x η W') (u ∘ π) =
      ∏ s, G.ev (j ∘ M.A t false L y.x (η * θ s) W) fun i => deg L.U L'.U (W i).w * u i :=
  hM.ev_factors r t (b := fun _ => false) ⟨d.le, d.normal, un, nofun, d.isFin un, fun O _ _ j x inj c lev le =>
    hM.artin t L L' O x σ (fun s => j ∘ θ s) ⟨d.le, d.degree, d.card, fun s g a h b => by simp [d.mul s g a h b], fun s g a => by simp [d.triv s g a],
      fun s s' e => d.inj s s' fun g m => inj (e g m)⟩ c lev (y.x.T.R_subset.trans le) fun w n => un w fun m => n (le m)⟩ h o j u

theorem ev_artinω (h : At false .K y.x η W) (o : Above D.K D.Kω W W' π) (j : y.V.O →+* O) (u : ι → O) :
    G.ev (j ∘ M.A t false .Kω y.x η W') (u ∘ π) = G.ev (j ∘ M.A t false .K y.x η W) u * G.ev (j ∘ M.A t true .K y.x η W) u := by
  have one : ∀ z : PlaceAboveAuxiliaryPrime D, deg D.K D.Kω z.w = 1 := fun z => G.PlaceDescent.deg_eq_one.2 fun _ m => D.K1_le_Kω
    (G.PlaceDescent.split_prime ⟨D.K1_le_K, fun _ h _ => D.conj_mem_K1 (D.K_le_F h)⟩ ⟨_, z.2.2, rfl⟩ z.1.split_K1 m)
  have := hM.ev_factors r t (L := .K) (L' := .Kω) (b := fun b => b) (θ := fun _ => 1) ⟨D.Kω_le_K, Subgroup.normal_of_index_eq_two (G.Fld.relIndex_Kω D.toR),
    fun w _ _ hg => D.K1_le_Kω (D.K1_unram w ⟨hg.1, D.K_le_F hg.2⟩), fun _ _ => rfl, fun _ => KuriharaNumbers.KuriharaLevel.isFin_one, fun O _ _ j x _ _ _ le => by
      rw [map_comp_one, KuriharaNumbers.BoundaryTwist.mul_one, Fintype.prod_bool, mul_comm]
      exact (Associated.of_eq (x.f.map_mul ..).symm).trans ((hM.artinω t x.T (y.x.T.R_subset.trans le)).map x.f)⟩ h o j u
  rw [this, Fintype.prod_bool, mul_comm]
  simp only [one, Nat.cast_one, one_mul, mul_one]

end Meas.Laws
end ArtinSoluble.L.SliceTheory
