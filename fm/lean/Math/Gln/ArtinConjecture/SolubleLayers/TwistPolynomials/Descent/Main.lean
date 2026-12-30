import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.MinorIdentity
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.AbelianExtensions
namespace ArtinSoluble.G.Descent
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' ι'' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {u v x : Place p} {S W Z F : Set (Place p)} {g : 𝔾 p}
open PlaceDescent
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem two_unit (C : Ctx D) : IsUnit (2 : C.O) := by
  rw [C.isUnit_iff, map_ofNat]; exact Ring.two_ne_zero (by rw [ringChar.eq C.κ p]; exact D.p_ne_two)

theorem Univ.descent (U : Univ C L S χ) (h : C.Passes L χ w) (f : FreeInert D L L' w w' π) (un : UnramOutside L L' S) (r : C.Reg L' χ)
    (st : ∀ a e, C.coef L' (χ * C.cyc) e {w' a} ∣ C.ζ - 1) :
    ∃ M, Sol (rk D L') (fun a b a' b' => ∃ g ∈ L, g • w' a ∈ (w' a').prime L' ∧ g • w' b ∈ (w' b').prime L') (C.A L' χ w') M := by
  refine exists_sol (p : C.O) (fun a => exists_root a two_pos) separated fun k => ?_
  obtain ⟨k₀, hk₀⟩ := C.cyc_ker
  have hK := r.reached.le_K
  obtain ⟨L'', mem, Δ, _, _, _, Q, _⟩ := exists_cyclo hK (k + (k₀ + 1))
  have mem1 {g} (hg : g ∈ L') (e : eps p g = 1) : g ∈ L'' := (mem g).2 ⟨hg, by simp [e]⟩
  have sp (a) : (w' a).Split L' L'' := fun g hg => mem1 hg.2 ((f.lines'.line a).deep.2 ⟨hg.1, hK hg.2⟩)
  have re : RealExt D L L'' := ⟨Q.le.trans f.real.le, fun g hg x hx => mem1 (f.real.comm g hg x hx) (by simp), by
    obtain ⟨a, ha⟩ := Q.pPow
    obtain ⟨b, hb⟩ := f.real.pPow
    exact ⟨a + b, by rw [pow_add, ← ha, ← hb]; exact (Subgroup.relIndex_mul_relIndex _ _ _ Q.le f.real.le).symm⟩,
    fun g hg => mem1 (f.real.real g hg) (by simp)⟩
  have ur {v} (hv : v ∉ pPlaces p) (u : v.Unram L L') : v.Unram L L'' := fun g hg => mem1 (u hg) (Place.eps_eq_one_of_mem_I hv hg.1)
  have f' : FreeInert D L L'' w (Q.places w') (π ∘ Prod.fst) := ⟨f.fld, re, fun v hv => (f.ram v hv).imp_left (ur hv), f.lines,
    fun i g hg => mem1 (f.free i hg) ((f.lines.line i).deep.2 ⟨hg.1, f.fld.reached.le_K hg.2⟩),
    over_trans f.above (Q.above f.above.upper sp) f.real.le⟩
  have h' : C.Passes L' χ w' := ⟨h.twist.mono f.real.le, r, f.through h⟩
  have m : C.MovesOn L' L'' χ := fun v hv => .inl fun g hg => mem1 hg.2 (Place.eps_eq_one_of_mem_I (fun h => hv (.inl h)) hg.1)
  obtain ⟨W, _, _, _, g, M, hg, hM, H⟩ := U.ident h f' (fun v hv => ur (fun h => hv (U.deep.level.2 h)) (un v hv))
    (Q.isArtinSituation h' f'.fld'.reached f.above.upper sp m).reg (k := k + (k₀ + 1)) (by omega) fun g hg => ((mem g).1 hg).2
  obtain ⟨ν, hν⟩ := Q.factors (η := C.cyc) (fun a ha b hb => C.cyc_mul a (hK ha) b (hK hb))
    fun g hg => (hk₀ g (hK (Q.le hg))).2.2 ((pow_dvd_pow _ (by omega)).trans ((mem g).1 hg).2)
  have inv (e) : IsInv (M e) := Q.isInv fun g hg => (hM e).2 g (f.real.le hg)
  refine ⟨W, _, inferInstance, inferInstance, g, fun e => push (M e), hg, fun B _ q z => ?_⟩
  simp only [map_natCast] at z
  obtain ⟨H1, H2⟩ := H B q (by rw [pow_add, z, zero_mul])
  have sk (e) : IsSkew id ((push (M e)).map q) := fun a b => (congrArg q ((inv e).skew (hM e).1 a b)).trans (map_neg _ _)
  refine ⟨sk, fun e a b a' b' ⟨x, hx, h1, h2⟩ => congrArg q (Q.push_invariant re f.real.le (hM e).2 x hx _ _ _ _ h1 h2), fun e J => ?_, fun a b => ?_⟩
  · obtain ⟨a, T, ha⟩ := Q.tower h' f'.fld'.reached f.above.upper sp m e
      (fun a => (A_single _ _).trans (coef_inert f.fld' h'.twist r (fun g hg => U.anti f.fld g (f.real.le hg)) (h'.through a) (f.lines'.conj a) e))
      (fun d => by rw [← Q.sec d, ← hν]; exact congrFun C.cyc_pow _) hν fun a => by rw [A_single]; exact st a e
    have T := T.map (q.comp g)
    simp only [RingHom.comp_apply, H1] at T
    rw [← push_map, Tower.pminor_push T ((inv e).map q) Q.pGroup ⟨k, z⟩, aug_map, ha]; · rfl
    intro i
    have := sk e i i
    rw [push_map]
    exact ((two_unit C).map (q.comp g)).mul_right_eq_zero.1 (by rw [map_ofNat]; dsimp only [id] at this; linear_combination this)
  rw [show diff (fun e => (push (M e)).map q) = push ((diff M).map q) by ext; simp [diff, push]]
  have : IsInv (diff M) := fun i j a b c => congrArg₂ (· - ·) (inv false i j a b c) (inv true i j a b c)
  exact fun u => ((this.map q).isUnit Q.pGroup ⟨k, z⟩ u).2 fun n hn => H2 n (by
    rwa [rk_eq hK Q.le, Q.card, mul_comm, ← Fintype.card_fin (rk D L')])

theorem exists_univ' (h : C.Passes L χ' w) (ha : C.Anti L χ') (f : FreeInert D L L' w w' π) :
    ∃ S χ, Univ C L S χ ∧ UnramOutside L L' S ∧ C.Passes L χ w ∧ C.Dominates L (primesOf L (Set.range w)) χ χ' := by
  obtain ⟨S, χ, U, s, H⟩ := exists_univ f.fld f.lines h ha (cSet_ram f.fld f.fld' (gal_real f.real)) fun v hv => by
    by_cases m : v ∈ pPlaces p
    exacts [⟨.inl m, not_inert f.fld.reached.le_K (.inl m)⟩, ((f.ram v m).resolve_left hv).imp_left .inr]
  exact ⟨S, χ, U, fun v hv => not_not.1 fun n => hv (s n), H⟩

theorem spec_alt {K K' : Type} [Field K] [Field K'] [IsAlgClosed K'] (j : B →+* K) {G : Pair ι' B} (hG : ∀ e, IsSkew id (G e) ∧ Invariant L L' w' (G e))
    {a : Bool → Finset ι' → K'} (h : Spec (fun x : Bool × Finset ι' => j (pminor (G x.1) x.2)) a.uncurry) :
    ∃ H : Pair ι' K', (∀ e, IsSkew id (H e) ∧ Invariant L L' w' (H e) ∧ pminor (H e) = a e) ∧ (diff H).rank ≤ ((diff G).map j).rank := by
  simp only [← principalMinor_map₂] at h
  obtain ⟨H, s, sk, eq⟩ := Spec.alt (G := fun e => (G e).map j) (fun e a b => (congrArg j ((hG e).1 a b)).trans (map_neg _ _)) h
  refine ⟨H, fun e => ⟨sk e, fun g hg a b a' b' h1 h2 => ?_, funext fun J => congrFun eq (e, J)⟩, diff_map j G ▸ s.rank_le⟩
  simpa [ents, sub_eq_zero] using s (.X (e, a', b') - .X (e, a, b)) (by simp [ents, (hG e).2 g hg _ _ _ _ h1 h2])

theorem resid_alt (h : C.Passes L χ w) (ha : C.Anti L χ) (f : FreeInert D L L' w w' π) (r : C.Reg L' χ) :
    ∃ M : Pair ι' C.κ, SkewPair id (rk D L') M ∧ ∀ e, Invariant L L' w' (M e) ∧ pminor (M e) = C.P L' C.red χ w' e := by
  obtain ⟨S, ψ, U, un, hψ, d⟩ := exists_univ' h ha f
  obtain ⟨r', -, dom⟩ := d.simple f.real.le r fun a => ⟨mem_primesOf (f.above.mem a), f.through h a⟩
  obtain ⟨W, _, _, _, g, M, hg, hM, H⟩ := U.ident hψ f un r' le_rfl fun g hg => by
    rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simp [D.eps_K g (r.reached.le_K hg)]
  have z (a) : IsLocalRing.residue W (g a) = 0 ↔ C.red a = 0 := not_iff_not.1 <|
    (IsLocalRing.residue_ne_zero_iff_isUnit _).trans (Iff.trans ⟨fun u => isUnit_of_dvd_one (hg _ _ u.dvd), (·.map g)⟩ (C.isUnit_iff a))
  obtain ⟨H1, H2⟩ := H _ (IsLocalRing.residue W) (by simpa only [map_natCast, pow_one] using (z p).2 (by simp))
  obtain ⟨N, hN, le⟩ := spec_alt (IsLocalRing.residue W) hM (a := C.P L' C.red χ w') (by
    simp only [← principalMinor_map₂, ← H1]
    exact (Spec.of_hom ((IsLocalRing.residue W).comp g) C.red (fun a => (z a).1) _).trans (dom.spec C.red))
  refine ⟨N, ⟨fun e => (hN e).1, le.trans (not_lt.1 fun lt => ?_)⟩, fun e => (hN e).2⟩
  obtain ⟨a, b, n⟩ := (le_rank_iff _ _).1 lt
  exact n (H2 _ (Nat.lt_succ_self _) a b)

theorem descent (h : C.Passes L χ w) (ha : C.Anti L χ) (f : FreeInert D L L' w w' π) (r : C.Reg L' χ) (st : ∀ a, C.Steep L L' (w' a)) :
    ∃ M : Pair ι' C.Ω, (∀ e, IsSkew id (M e) ∧ Invariant L L' w' (M e) ∧ pminor (M e) = C.P L' C.inc χ w' e) ∧
      ((∀ H : Pair ι' C.κ, (∀ e, IsSkew id (H e) ∧ Invariant L L' w' (H e) ∧ pminor (H e) = C.P L' C.red χ w' e) → rk D L' ≤ (diff H).rank) →
        (diff M).rank ≤ rk D L') := by
  choose θ t1 t2 t3 t4 t5 using st
  have ps (a e) : C.Passes L (θ a e) w := ⟨t1 a e, t3 a e, fun i => (t2 a e).through (t1 a e) f.fld (f.lines.line i) (f.lines.unram i) (f.lines.conj i)⟩
  obtain ⟨χ₁, tw, -, d₁, an, -⟩ := Ctx.exists_dominates f.fld f.lines (χ := fun s : Option (ι' × Bool) => s.elim χ fun s => θ s.1 s.2)
    (by rintro (_ | s); exacts [⟨h.twist, h.reg.nondeg, h.through⟩, ⟨t1 _ _, (t3 _ _).nondeg, (ps _ _).through⟩]) bdd_empty (by simp) bdd_empty
  obtain ⟨S, ψ, U, un, hψ, d⟩ := exists_univ' (passes_of_dominates (d₁ none) tw h).1 (an (by rintro (_ | s); exacts [ha, t2 _ _])) f
  obtain ⟨r', -, dom⟩ := (d.trans (d₁ none)).simple f.real.le r fun a => ⟨mem_primesOf (f.above.mem a), f.through h a⟩
  obtain ⟨M, s⟩ := U.descent hψ f un r' fun a e => (dvd_of_dominates (d.trans (d₁ (some (a, e)))) f.real.le f.fld' (t4 a e)
    (mem_primesOf (f.above.mem a)) (f.through (ps a e) a) e).trans (t5 a e)
  have hM (e) : IsSkew id (M e) ∧ Invariant L L' w' (M e) := ⟨s.skew e, fun g hg a b a' b' h1 h2 => s.inv e _ _ _ _ ⟨g, hg, h1, h2⟩⟩
  obtain ⟨N, hN, le⟩ := spec_alt C.inc hM (a := C.P L' C.inc χ w') (by simp only [s.poly]; exact dom.spec C.inc)
  obtain ⟨H, hH, le'⟩ := spec_alt C.red hM (a := C.P L' C.red χ w') (by simp only [s.poly]; exact dom.spec C.red)
  refine ⟨N, hN, fun lb => le.trans ?_⟩
  obtain ⟨a, b, n⟩ := (le_rank_iff _ _).1 ((lb H hH).trans le')
  have u : IsUnit ((diff M).submatrix a b).det := by rw [C.isUnit_iff, RingHom.map_det]; exact n
  rw [(defect_eq_zero (N := (diff M).map C.inc) (a := a) (b := b) (by have := u.map C.inc; rwa [RingHom.map_det] at this)).1
    (by rw [defect_map, s.rank a b u]; simp)]
  exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height _).trans (by simp))

end ArtinSoluble.G.Descent
