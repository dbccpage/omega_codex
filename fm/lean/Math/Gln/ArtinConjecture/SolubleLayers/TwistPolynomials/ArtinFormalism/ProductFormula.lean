import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism.Arcs
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Congruences
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.RichPrimes

namespace ArtinSoluble.G
open R Function
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι ι' σ : Type} [Fintype σ]
  {χ : C.UnitValuedFunctions} {η : σ → C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {π : ι' → ι} {v : Place p} {S T : Set (Place p)}
open Iwasawa System Expansion

namespace Artin

theorem moves_up (hχ : C.IsChar L χ) (hL : L' ≤ D.K) (le : L' ≤ L) (m : C.Moves L χ v) : C.Moves L' χ v := by
  simpa only [mul_one] using (Ctx.IsChar'.moves_iff (.inl hχ) le (Ctx.isFin_one hL)).2 m

theorem point_up {f} (h : C.IsPoint L false S χ f) (le : L' ≤ L) :
    C.IsPoint L' false S χ (f.comp (push C.X.Λ (Cl.map (K := L.toSubgroup) (L := L'.toSubgroup) le (subset_refl S)))) :=
  ⟨h.level.mono le, h.R_subset, nofun, h.small.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩, fun g hg => by
    rw [AlgHom.comp_apply, push_of, Cl.map_cl _ _ (show g ∈ L'.toSubgroup from hg)]; exact h.eq g (le hg)⟩

theorem conj_iff (G : IsGaloisExt L.toSubgroup L') {g} (hg : g ∈ L) (x : 𝔾 p) : g * x * g⁻¹ ∈ L' ↔ x ∈ L' :=
  ⟨fun h => by simpa [mul_assoc] using G.conj_mem g⁻¹ (inv_mem hg) _ h, G.conj_mem g hg x⟩

theorem exists_point (G : IsGaloisExt L.toSubgroup L') (hL : Reached D L) (hχ : C.IsChar L χ) :
    ∃ S f, C.IsPoint L false S χ f ∧ ∀ v, v ∉ S ↔ v ∉ D.pR ∧ v.Unram L L' ∧ C.Unr L χ v := by
  obtain ⟨U, hU, un⟩ := L'.exists_level
  have Z : IsPrimeSet L.toSubgroup {v | ¬ (v.Unram L L' ∧ C.Unr L χ v)} := by
    refine ⟨fun g hg v hv h => hv ⟨fun x hx => ?_, fun x hx hl => ?_⟩, ((Set.Finite.union hχ.bdd) hU.finite).subset ?_⟩
    · exact (conj_iff G hg x).1 (h.1 ⟨Place.conj_mem_I_smul.2 hx.1, (Char.conj_iff hg x).2 hx.2⟩)
    · exact (Char.conj' (.inl hχ) hg hl).symm.trans (h.2 _ (Place.conj_mem_I_smul.2 hx) ((Char.conj_iff hg x).2 hl))
    · rintro _ ⟨v, hv, rfl⟩
      exact (not_and_or.1 hv).symm.imp (fun h => ⟨v, h, rfl⟩) fun h => ⟨v, by_contra fun n => h (inf_le_left.trans (un v n)), rfl⟩
  obtain ⟨_, _, h⟩ := hχ
  obtain ⟨f, hf⟩ := h.exists_level ((C.I.normRel false L hL.le_K hL).level.union Z) (fun _ h => .inl (.inr h))
    fun v hv => (not_not.1 (not_or.1 hv).2).2
  exact ⟨_, f, hf, fun v => not_or.trans (and_congr .rfl not_not)⟩

theorem unit_up (r : C.Reg L' χ) (hχ : C.IsChar L χ) (le : L' ≤ L) (m : C.MovesOn L L' χ) {f} (hf : C.IsPoint L' false S χ f)
    (hS : ∀ v, v ∉ S ↔ v ∉ D.pR ∧ v.Unram L L' ∧ C.Unr L χ v) (e) : IsUnit (f (C.I.Θ e false L' S)) :=
  r.isUnit hf (fun v hv hp u => moves_up hχ r.reached.le_K le ((m v hp).resolve_left fun a =>
    (hS v).2 ⟨hp, a, fun g b c => u g b (a ⟨b, c⟩)⟩ hv)) e

theorem reg_iff (h : C.Dual L L' η) (hχ : C.IsChar L χ) (m : C.MovesOn L L' χ) : C.Reg L' χ ↔ ∀ s, C.Reg L (χ * η s) := by
  obtain ⟨S, f, hf, hS⟩ := exists_point h.isGaloisExt h.lower hχ
  obtain ⟨b, fs, hfs, H⟩ := h.exists_arcs hf fun v hv => ((hS v).1 hv).2.1
  have key : ∀ e, IsUnit (f (push C.X.Λ (Cl.map (K := L.toSubgroup) (L := L'.toSubgroup) h.le (subset_refl S)) (C.I.Θ e false L' S))) ↔
      ∀ s, IsUnit (fs s (C.I.Θ e (b s) L S)) := fun e => by
    obtain ⟨u, hu⟩ := H S subset_rfl hf.level e
    obtain ⟨F, Fs, U, hF, hFs, hU, eq⟩ := hu Empty Empty.elim (fun i => isEmptyElim i) 0 0
    have := congrArg PowerSeries.constantCoeff eq
    simp only [RingHom.map_mul, map_prod, hU, hF.const, (hFs _).const, lower_self] at this
    rw [← IsUnit.prod_univ_iff, ← Units.isUnit_mul_units _ u]
    exact iff_of_eq (congrArg IsUnit this)
  have nd : ∀ s, C.Nondeg L' χ ↔ C.Nondeg L (χ * η s) := fun s => by
    rw [Ctx.IsChar'.nondeg_iff (.inl hχ) le_rfl (h.isFin s), ← Ctx.IsChar'.nondeg_iff (.inl hχ) h.le (Ctx.isFin_one h.upper.le_K), mul_one]
  obtain ⟨o, -⟩ := h.exists_toHom 1 fun _ _ => rfl
  refine ⟨fun r s => ⟨h.lower, (nd s).1 r.nondeg, _, _, _, hfs s, fun e => (key e).1 (unit_up r hχ h.le m (point_up hf h.le) hS e) s⟩,
    fun r => ⟨h.upper, (nd o).2 (r o).nondeg, _, _, _, point_up hf h.le, fun e => (key e).2 fun s => (r s).isUnit (hfs s) (fun v hv hp u => ?_) e⟩⟩
  exact (Ctx.IsChar'.moves_iff (.inl hχ) le_rfl (h.isFin s)).2 ((m v hp).resolve_left fun a =>
    (hS v).2 ⟨hp, a, fun g b c => by simpa [h.triv s g (a ⟨b, c⟩)] using u g b c⟩ hv)

theorem deg_tower (hL : L ≤ D.K) (le : L' ≤ L) (v) : deg D.K L' v = deg D.K L v * deg L L' v := by
  have := Subgroup.relIndex_inf_mul_relIndex L'.toSubgroup L.toSubgroup (v.D ⊓ D.K.toSubgroup)
  rw [inf_left_comm, inf_of_le_left (show L'.toSubgroup ≤ L.toSubgroup from le),
    inf_of_le_left (show L.toSubgroup ≤ D.K.toSubgroup from hL), mul_comm] at this
  exact this.symm

theorem mark_up (hL : L ≤ D.K) (le : L' ≤ L) (v) : (C.mark L' v).φ = (C.mark L v).φ ^ deg L L' v := by
  simp only [Ctx.mark, deg_tower hL le, pow_mul]

theorem card_through (h : C.Dual L L' η) (hχ : C.IsChar L χ) (t : C.Through L' χ v) :
    Nat.card {s // C.Through L (χ * η s) v} * deg L L' v = Fintype.card σ := by
  have u : v.I ≤ L := fun _ a => h.le (t.unram a)
  have hφ : (C.mark L v).φ ∈ L := (Ctx.mark_isDeep h.lower.le_K t.line u).isFrob.1
  rw [← h.card_value hφ (d := deg L L' v) (u := (C.root v ^ deg D.K L v * χ (C.mark L v).φ)⁻¹) (fun n => ?_) ?_]
  · refine congrArg (· * _) (Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_))
    rw [← mul_eq_one_iff_eq_inv', mul_assoc]
    exact ⟨(·.eq), fun e => ⟨t.line, u, fun g a _ => by simp [t.unr g a (t.unram a), h.triv s g (t.unram a)], e⟩⟩
  swap
  · rw [Ctx.mark, ← pow_mul, ← Char.deg_dvd h.upper.le_K t.line t.unram, deg_tower h.lower.le_K h.le]
    exact (mul_dvd_mul_iff_left (Subgroup.FiniteIndex.index_ne_zero (H := L.toSubgroup.subgroupOf _))).symm
  · rw [inv_pow, mul_pow, ← pow_mul, ← deg_tower h.lower.le_K h.le, ← Char.pow' (.inl hχ) hφ, ← mark_up h.lower.le_K h.le, t.eq, inv_one]

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem conj (h : C.Dual L L' η) (hχ : C.IsChar L χ) (r : C.Reg L' χ) (t : ∀ a, C.Through L' χ (w' a)) {g} (hg : g ∈ L) :
    (∀ a, C.Through L' χ (g • w' a)) ∧ C.A L' χ (fun a => g • w' a) = C.A L' χ w' :=
  (r.conj (hχ.mono h.le) (h.lower.le_K hg) (h.isGaloisExt.conj_mem g hg) (fun _ hx => Char.conj' (.inl hχ) hg (h.le hx)) t).2

theorem through_below (h : C.Dual L L' η) (o : Over L L' w w' π) (hχ : C.IsChar L χ) (t : ∀ a, C.Through L' χ (w' a)) (i) : C.Through L' χ (w i) := by
  obtain ⟨a, g, hg, e⟩ := o.surj i _ (Place.mem_prime_self _ _)
  exact e ▸ (t a).smul h.upper.le_K (.inl (hχ.mono h.le)) hg

theorem exists_lead (r : C.Reg L χ) {b f} (h : C.IsPoint L b S χ f) (d : Distinct L w) (t : ∀ i, C.Through L χ (w i)) (hS : ∀ i, w i ∉ S) (e)
    (k : S ⊆ T) (hT : IsLevel L T) (hw : ∀ i, w i ∈ T) (y : ι → C.O) : ∃ c : C.O,
      ((∀ i, y i ≠ 0) → IsUnit (f (C.I.Θ e b L S)) → (∀ v ∈ T \ (S ∪ ⋃ i, (w i).prime L), C.Moves L χ v) → c ≠ 0) ∧
      ∀ (t x : ι → C.O) F, (∀ i, x i = t i * y i) → IsArc (fun i => C.mark L (w i)) f.toRingHom k F x y →
        Lead (Fintype.card ι) (F (C.I.Θ e b L T)) (c * ev (C.A L χ w e) t) := by
  have th : (C.I.sys e b L r.reached.le_K).Through S (fun i => C.mark L (w i)) f.toRingHom :=
    ⟨⟨D.p_ne_two, D.K_complex.mono r.reached.le_K, .mono (S := D.pR) (by
      cases b
      · exact C.I.normRel e L _ r.reached
      · obtain rfl := h.branch rfl
        rw [Measures.sys, C.I.Θ_K, C.I.H_K]; exact C.I.laws.Z1 e true) h.level (Set.union_subset h.level.2 h.R_subset),
      (Char.isRichPrimeClass_moves r.reached r.isChar' r.nondeg).mono h.level fun q d _ hq m => h.isUnit_euler r.reached hq m d.isFrob e⟩,
      fun i => Ctx.mark_isDeep r.reached.le_K (t i).line (t i).unram, hS, fun i j g a b => d i j ⟨g, a, b⟩,
      fun i => (h.line r.reached (hS i) (t i) e).1, fun i => (h.line r.reached (hS i) (t i) e).2⟩
  refine ⟨(∏ i, f.toRingHom ((C.I.sys e b L r.reached.le_K).cofactor S (C.mark L (w i)))) *
    f.toRingHom ((C.I.sys e b L r.reached.le_K).eul S (T \ (S ∪ ⋃ i, (w i).prime L))) * (f (C.I.Θ e b L S) * ∏ i, y i),
    fun hy u m => mul_ne_zero ((IsUnit.prod_univ_iff.2 th.simple).mul (isUnit_eul _ _ fun v hv φ hφ =>
      h.isUnit_euler r.reached (fun a => hv.2 (.inl a)) (m v hv) hφ e)).ne_zero
      (mul_ne_zero u.ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hy i)), fun s x F hx hF => ?_⟩
  have eq : ∀ u : C.O, u * (∏ i, y i) * ev (C.A L χ w e) s = form (fun J => u * C.A L χ w e J) x y := fun u => by
    rw [ev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [Expansion.mono, hx, Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl J y]; ring
  rw [mul_assoc, eq]
  exact ((r.isKurihara_iff h d t hS e _).2 fun _ => rfl).lead th hT hw hF

theorem arc_up (h : C.Dual L L' η) (o : Over L L' w w' π) (t : ∀ i, C.Through L' χ (w i)) (t' : ∀ a, C.Through L' χ (w' a)) {k : S ⊆ T}
    {f : Iwasawa C.X.Λ (Cl L.toSubgroup S) →+* C.O} {F x y} (hF : IsArc (fun i => C.mark L (w i)) f k F x y) (le : L'.toSubgroup ≤ L.toSubgroup) :
    IsArc (fun a => C.mark L' (w' a)) (f.comp (push C.X.Λ (Cl.map le (subset_refl S))).toRingHom) k
      (F.comp (push C.X.Λ (Cl.map le (subset_refl T))).toRingHom) (fun a => x (π a)) fun a => deg L L' (w (π a)) * y (π a) := by
  have e : ∀ a S, Cl.map le (subset_refl S) (cl _ S (C.mark L' (w' a)).τ) = cl _ S (C.mark L (w (π a))).τ ∧
      Cl.map le (subset_refl S) (cl _ S (C.mark L' (w' a)).φ) = cl _ S (C.mark L (w (π a))).φ ^ deg L L' (w (π a)) := fun a S => by
    have d := Ctx.mark_isDeep (C := C) h.upper.le_K (t' a).line (t' a).unram
    have hφ := (Ctx.mark_isDeep (C := C) h.lower.le_K (t (π a)).line ((t (π a)).unram.trans le)).isFrob.1
    obtain ⟨g, hg, e⟩ := o.mem a
    rw [Cl.map_cl _ _ d.isTau.1.2, Cl.map_cl _ _ d.isFrob.1, ← e, (Char.mark_φ_smul h.upper.le_K (t _).line (e ▸ (t' a).line) (t _).unram
      (D.setting_le_conjugationFixedField (h.lower.le_K hg)) (conj_iff h.isGaloisExt hg)).2, System.cl_conj hg, mark_up h.lower.le_K h.le]
    exact ⟨(congrArg _ (C.τ_smul (t _).line g (h.lower.le_K hg))).trans (System.cl_conj hg _), by
      rw [cl_of_mem hφ, cl_of_mem (pow_mem hφ _), ← map_pow]; rfl⟩
  refine ⟨fun r => by simp [hF.const], fun a => by simp [hF.alg], fun a => by simpa [e] using hF.tau (π a), fun a => ?_⟩
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of, e, map_pow, PowerSeries.coeff_one_pow, hF.phi (π a), hF.const,
    System.map_cl]
  cases deg L L' (w (π a)) <;> simp; ring

open Classical in
theorem prod (h : C.Dual L L' η) (o : Over L L' w w' π) (hχ : C.IsChar L χ) (m : C.MovesOn L L' χ) (r : C.Reg L' χ)
    (t' : ∀ a, C.Through L' χ (w' a)) (e) : ∀ t : ι → C.O, ev (C.A L' χ w' e) (fun a => t (π a)) =
      ∏ s, ev (C.A L (χ * η s) w e) fun i => if C.Through L (χ * η s) (w i) then deg L L' (w i) * t i else 0 := by
  have t := through_below h o hχ t'
  have rs := (reg_iff h hχ m).1 r
  obtain ⟨S, f, hf, hS⟩ := exists_point h.isGaloisExt h.lower hχ
  have out : ∀ {v}, C.Through L' χ v → v ∉ S := fun t => (hS _).2 ⟨fun a => a.elim t.line.deep.1.not_mem_pPlaces t.line.notMem,
    inf_le_left.trans t.unram, fun g a _ => t.unr g a (t.unram a)⟩
  obtain ⟨b, fs, hfs, H⟩ := h.exists_arcs hf fun v hv => ((hS v).1 hv).2.1
  obtain ⟨T, hT, sub, mv, fr⟩ := (Char.isRichPrimeClass_moves h.lower (.inl hχ) (r.nondeg.imp fun _ a => ⟨h.le a.1, a.2⟩)).exists_free D.p_ne_two
    (D.K_complex.mono h.lower.le_K) (hf.level.union (System.isPrimeSet_iUnion w))
  have k : S ⊆ T := fun _ a => sub (.inl a)
  have inT : ∀ i, w i ∈ T := fun i => sub (.inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩))
  obtain ⟨u, hu⟩ := H T k hT e
  have fib := fun i => (o.card_fibre h.isGaloisExt i).trans h.card.symm
  have m0 : Fintype.card σ ≠ 0 := h.card.trans_ne (Subgroup.FiniteIndex.index_ne_zero (H := L'.toSubgroup.subgroupOf _))
  obtain ⟨y, hy⟩ : ∃ y : ι → C.O, ∀ i, deg L L' (w i) * y i = Fintype.card σ :=
    ⟨fun i => Nat.card {a // π a = i}, fun i => by rw [← fib i, Nat.cast_mul, mul_comm]⟩
  have cnt : ∑ s, Fintype.card {i // C.Through L (χ * η s) (w i)} = Fintype.card ι' := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv π), Fintype.card_sigma]
    simp only [Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter] using
      mul_right_cancel₀ (right_ne_zero_of_mul ((fib i).trans_ne m0)) ((card_through h hχ (t i)).trans (fib i).symm)
  obtain ⟨c', c0, l'⟩ := exists_lead r (point_up hf h.le) o.upper t' (fun a => out (t' a)) e k (hT.mono h.le)
    (fun a => sub (.inr (Set.mem_iUnion.2 ⟨_, o.mem a⟩))) fun a => deg L L' (w (π a)) * y (π a)
  replace c0 := c0 (fun a => (hy _).trans_ne (Nat.cast_ne_zero.2 m0)) (unit_up r hχ h.le m (point_up hf h.le) hS e) fun v hv => by
    obtain ⟨q, -, -, ⟨g, hg, rfl⟩, mq⟩ := mv v ⟨hv.1, fun a => hv.2 (a.imp id fun a =>
      let ⟨i, hi⟩ := Set.mem_iUnion.1 a; Set.mem_iUnion.2 (o.surj i v hi))⟩
    exact moves_up hχ h.upper.le_K h.le (mq.smul h.lower.le_K (.inl hχ) hg)
  choose c _ l using fun s => exists_lead (w := w ∘ Subtype.val (p := fun i => C.Through L (χ * η s) (w i))) (rs s) (hfs s)
    (fun i j a => Subtype.ext (o.lower _ _ a)) (·.2) (fun i => out (t i)) e k hT (fun i => inT i) (y ·)
  suffices key : ∀ z : ι → C.O, c' * u * ev (C.A L' χ w' e) (fun a => z (π a)) = (∏ s, c s) *
      ∏ s, ev (C.A L (χ * η s) w e) fun i => if C.Through L (χ * η s) (w i) then deg L L' (w i) * z i else 0 by
    have := key 0
    simp only [Pi.zero_apply, mul_zero, ite_self, ← Pi.zero_def, ev_at_zero, r.A_empty, (rs _).A_empty, Finset.prod_const_one, mul_one] at this
    exact fun z => mul_left_cancel₀ (mul_ne_zero c0 u.ne_zero) (by rw [key, this])
  intro z
  obtain ⟨F, Fs, U, hF, hFs, hU, eq⟩ := hu ι _ (fr (fun i => C.mark L (w i)) (fun i => Ctx.mark_isDeep h.lower.le_K (t i).line
    ((t i).unram.trans h.le)) (fun i => .inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩))
    fun i j g hg e => o.lower i j ⟨g, hg, e⟩) (fun i => z i * (deg L L' (w i) * y i)) y
  rw [mul_right_comm, ← hU, ← Finset.prod_mul_distrib]
  refine ((l' (fun a => z (π a)) _ _ (fun _ => rfl) (arc_up h o t t' hF h.le)).mul (Lead.zero U)).unique ?_
  choose B h1 h2 using fun s => l s ((fun i => if C.Through L (χ * η s) (w i) then deg L L' (w i) * z i else 0) ∘ Subtype.val)
    (fun i => z i * (deg L L' (w i) * y i)) (Fs s) (fun i => by simp only [Function.comp, if_pos i.2]; ring)
    ⟨(hFs s).const, (hFs s).alg, fun i => (hFs s).tau i, fun i => (hFs s).phi i⟩
  refine ⟨∏ s, B s, eq.trans ?_, (map_prod ..).trans (Finset.prod_congr rfl fun s _ => ?_)⟩
  · simp only [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, cnt, add_zero]
  · rw [h2, Ctx.A_comp, ev_part Subtype.val_injective]
    exact fun i hi => if_neg fun a => hi ⟨⟨i, a⟩, rfl⟩

end Artin
end ArtinSoluble.G
