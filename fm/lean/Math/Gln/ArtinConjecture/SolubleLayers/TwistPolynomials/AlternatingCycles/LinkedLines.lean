import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.AlternatingCycles.Algebra
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Unfolding
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
noncomputable section
namespace ArtinSoluble.G.PlaceDescent
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' ι'' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {u v x : Place p} {S W Z F : Set (Place p)} {g : 𝔾 p}
variable {Y : Set (Place p)} {e : Bool}

structure IsCStableLineSet (D : Setting p) (L : LimitField p) (W : Set (Place p)) : Prop where
  cSet : IsCStablePrimeSet D L W
  line : ∀ v ∈ W, Line D v ∧ v.I ≤ L

structure IsRegularTwistThrough (C : Ctx D) (L : LimitField p) (χ : C.UnitValuedFunctions) (W : Set (Place p)) : Prop where
  twist : C.IsTwist L χ
  reg : C.Reg L χ
  through : ∀ v ∈ W, C.Through L χ v

abbrev primes (L : LimitField p) (w : ι → Place p) : Set (Place p) := primesOf L (Set.range w)

theorem mem_primes : v ∈ primes L w ↔ ∃ i, v ∈ (w i).prime L := Set.exists_range_iff
theorem self_mem (i) : w i ∈ primes L w := mem_primesOf (Place.mem_prime_self _ _)
theorem IsCStableLineSet.mem (h : IsCStableLineSet D L W) (m : v ∈ u.prime L) (hu : u ∈ W) : v ∈ W := let ⟨g, hg, e⟩ := m; e ▸ h.cSet.stable g hg u hu
theorem IsCStableLineSet.bdd (h : IsCStableLineSet D L W) : Bdd W := h.cSet.finite
theorem IsCStableLineSet.union (h : IsCStableLineSet D L W) (h' : IsCStableLineSet D L Z) : IsCStableLineSet D L (W ∪ Z) :=
  ⟨⟨h.cSet.1.union h'.cSet.1, fun v => Or.imp (h.cSet.2 v) (h'.cSet.2 v)⟩, fun v m => m.elim (h.line v) (h'.line v)⟩
theorem IsCStableLineSet.empty : IsCStableLineSet D L ∅ := ⟨⟨isPrimeSet_empty _, fun _ h => h⟩, by simp⟩
theorem IsCStableLineSet.up (h : IsCStableLineSet D L W) (le : L' ≤ L) (un : ∀ v ∈ W, v.I ≤ L') : IsCStableLineSet D L' W :=
  ⟨⟨h.cSet.1.mono le, h.cSet.2⟩, fun v m => ⟨(h.line v m).1, un v m⟩⟩
theorem lSet_primes [Finite ι] (h : Lines D L w c) (hL : IsFld D L) : IsCStableLineSet D L (primes L w) := ⟨h.cSet hL, fun _ m =>
  let ⟨i, m⟩ := mem_primes.1 m; ⟨line_prime hL.reached.le_K m (h.line i), I_le_prime (gal_self L) m (h.unram i)⟩⟩
theorem IsCStableLineSet.list (h : IsCStableLineSet D L W) : ∃ (n : ℕ) (w : Fin n → Place p) (c : _), Lines D L w c ∧ (∀ i, w i ∈ W) ∧ ∀ v ∈ W, ∃ i, v ∈ (w i).prime L := by
  obtain ⟨n, w, c, l, rfl⟩ := h.cSet.exists_lines h.line
  exact ⟨n, w, c, l, self_mem, fun _ => mem_primes.1⟩
theorem new_primes (h : ∀ i, New F (w i)) (m : v ∈ primes L w) : v ∉ F := fun f => let ⟨i, m⟩ := mem_primes.1 m; h i v f (pchar m)

theorem IsRegularTwistThrough.passes (h : IsRegularTwistThrough C L χ W) (m : ∀ i, w i ∈ W) : C.Passes L χ w := ⟨h.1, h.2, fun i => h.3 _ (m i)⟩
theorem IsRegularTwistThrough.mono (h : IsRegularTwistThrough C L χ W) (s : Z ⊆ W) : IsRegularTwistThrough C L χ Z := ⟨h.1, h.2, fun _ m => h.3 _ (s m)⟩
theorem on_of_passes (h : C.Passes L χ w) (s : ∀ v ∈ W, ∃ i, v ∈ (w i).prime L) : IsRegularTwistThrough C L χ W :=
  ⟨h.1, h.2, fun v m => let ⟨i, m⟩ := s v m; through_prime h.reg m (h.through i)⟩
theorem IsRegularTwistThrough.up (h : IsRegularTwistThrough C L χ W) (le : L' ≤ L) (r : C.Reg L' χ) (un : ∀ v ∈ W, v.I ≤ L') : IsRegularTwistThrough C L' χ W :=
  ⟨h.1.mono le, r, fun v m => through_up h.2 le (v.mem_prime_self _) (h.3 v m) (un v m)⟩

theorem IsRegularTwistThrough.spec [Fintype ι] [DecidableEq ι] (h : IsRegularTwistThrough C L χ' W) (d : C.Dominates L W χ χ') (m : ∀ i, w i ∈ W) (j : C.O →+* B) (e) :
    Spec (C.P L j χ w e) (C.P L j χ' w e) := ((d.simple le_rfl h.2 fun i => ⟨m i, h.3 _ (m i)⟩).2.2.spec j).comp fun J => (e, J)

theorem IsCStableLineSet.dominate [Finite σ] [Nonempty σ] (hW : IsCStableLineSet D L W) (hL : IsFld D L) (χ : σ → C.UnitValuedFunctions) (h : ∀ s, IsRegularTwistThrough C L (χ s) W)
    (hF : Bdd F) (sp : ∀ v ∈ F, ¬ Inert D L v ∧ v ∉ W) (hZ : IsCStableLineSet D L Z) :
    ∃ ψ, IsRegularTwistThrough C L ψ W ∧ (∀ s, C.Dominates L W ψ (χ s)) ∧ (∀ v ∈ F, C.Moves L ψ v) ∧ ((∀ s, ∀ z ∈ Z, C.Unr L (χ s) z) → ∀ z ∈ Z, C.Unr L ψ z) := by
  obtain ⟨n, w, c, l, rfl⟩ := hW.cSet.exists_lines hW.line
  obtain ⟨ψ, t, -, d, -, -, m, -, u⟩ := Ctx.exists_dominates hL l (χ := χ) (fun s => ⟨(h s).1, (h s).2.nondeg, fun i => (h s).3 _ (self_mem i)⟩) hF
    (fun v hv => ⟨(sp v hv).1, fun i m => (sp v hv).2 (mem_primesOf m)⟩) hZ.bdd
  obtain ⟨s⟩ := ‹Nonempty σ›
  exact ⟨ψ, on_of_passes (passes_of_dominates (d s) t ((h s).passes self_mem)).1 fun _ => mem_primes.1, d, m, fun H z hz =>
    u z hz (not_or.2 ⟨(hZ.line z hz).1.deep.1.not_mem_pPlaces, (hZ.line z hz).1.notMem⟩) fun s => ⟨H s z hz, H s _ (hZ.cSet.2 z hz)⟩⟩

def reducedBracket (C : Ctx D) (L : LimitField p) (χ : C.UnitValuedFunctions) (e : Bool) (u v : Place p) : C.κ :=
  C.red (C.coef L χ e {u, v} - C.coef L χ e {u} * C.coef L χ e {v})

theorem reducedBracket_comm : reducedBracket C L χ e u v = reducedBracket C L χ e v u := by rw [reducedBracket, reducedBracket, Set.pair_comm, mul_comm]
theorem bracket_eq_reducedBracket [DecidableEq ι] (i j) : br (C.P L C.red χ w e) i j = reducedBracket C L χ e (w i) (w j) := by simp [br, reducedBracket, Ctx.P, Ctx.A, Set.image_pair]
theorem reducedBracket_eq_bracket_of_mem_prime [DecidableEq ι] {i j} (hu : u ∈ (w i).prime L) (hv : v ∈ (w j).prime L) : reducedBracket C L χ e u v = br (C.P L C.red χ w e) i j := by
  have : br (C.P L C.red χ ![u, v] e) 0 1 = br (C.P L C.red χ ![w i, w j] e) 0 1 := by
    unfold Ctx.P; rw [Ctx.A_congr_prime (w := ![w i, w j]) (Fin.forall_fin_two.2 ⟨hu, hv⟩)]
  simpa [bracket_eq_reducedBracket] using this
theorem IsRegularTwistThrough.reducedBracket_ne_zero_of_dominates (h : IsRegularTwistThrough C L χ' W) (d : C.Dominates L W χ χ') (hu : u ∈ W) (hv : v ∈ W) : reducedBracket C L χ' e u v ≠ 0 → reducedBracket C L χ e u v ≠ 0 := by
  simpa [bracket_eq_reducedBracket] using bracket_ne_zero_of_spec (h.spec (w := ![u, v]) d (Fin.forall_fin_two.2 ⟨hu, hv⟩) C.red e) (i := 0) (j := 1)

def Linked (C : Ctx D) (L : LimitField p) (e : Bool) (W : Set (Place p)) : Prop :=
  ∃ χ, IsRegularTwistThrough C L χ W ∧ ∀ u ∈ W, ∀ v ∈ W, v ∉ u.prime L → reducedBracket C L χ e u v ≠ 0

theorem Linked.mono (h : Linked C L e W) (s : Z ⊆ W) : Linked C L e Z := h.imp fun _ h => ⟨h.1.mono s, fun u a v b => h.2 u (s a) v (s b)⟩

theorem linked_of_paths (hL : IsFld D L) (hW : IsCStableLineSet D L W) (hY : IsCStableLineSet D L Y) (sp : ∀ y ∈ Y, y ∉ W ∧ ¬ Inert D L y) (h : IsRegularTwistThrough C L χ (W ∪ Y))
    (H : ∀ u ∈ W, ∀ v ∈ W, reducedBracket C L χ e u v ≠ 0 ∨ ∃ y ∈ Y, reducedBracket C L χ e u y ≠ 0 ∧ reducedBracket C L χ e v y ≠ 0) : Linked C L e W := by
  obtain ⟨n, w, c, l, mem, su⟩ := (hW.union hY).list
  have := Fintype.ofFinite {i // w i ∈ W}
  obtain ⟨ψ, ps, -, -, -, sl, -⟩ := (h.passes mem).unfold False hL l (f := (Subtype.val : {i // w i ∈ W} → _)) (fun i hi => by
    simp only [Subtype.range_coe_subtype, Set.mem_setOf_eq] at hi ⊢
    exact ⟨mt (l.inert_iff i).2 (sp _ ((mem i).resolve_left hi)).2,
      fun m => hi (l.invol hL i ▸ hW.mem (mem_prime_symm (l.conj (c i))) (hW.cSet.2 _ m))⟩) False.elim bdd_empty
  have su' (v) (hv : v ∈ W) : ∃ i : {i // w i ∈ W}, v ∈ ((w ∘ Subtype.val) i).prime L :=
    let ⟨i, m⟩ := su v (.inl hv); ⟨⟨i, hW.mem (mem_prime_symm m) hv⟩, m⟩
  refine ⟨ψ, on_of_passes ps su', fun u hu v hv _ => ?_⟩
  obtain ⟨i, hi⟩ := su' u hu
  obtain ⟨j, hj⟩ := su' v hv
  have one : C.P L C.red χ w e ∅ = 1 := by rw [Ctx.P, h.reg.A_empty, map_one]
  obtain ⟨t, t0, t1, t2⟩ : ∃ t : Fin n → C.κ, (∀ i : {i // w i ∈ W}, t i = 0) ∧ ev (C.P L C.red χ w e) t ≠ 0 ∧
      br (slope (C.P L C.red χ w e) t) i j ≠ 0 := by
    obtain d | ⟨y, hy, a, b⟩ := H u hu v hv
    · exact ⟨0, fun _ => rfl, by simp [ev_at_zero, one], by rwa [slope_zero one, ← reducedBracket_eq_bracket_of_mem_prime (w := w) hi hj]⟩
    obtain ⟨k, hk⟩ := su y (.inr hy)
    have ne (i : {i // w i ∈ W}) : k ≠ i := fun z => (sp y hy).1 (hW.mem hk (z ▸ i.2))
    obtain ⟨s, hs⟩ := exists_slope one (ne i) (ne j) (by rwa [← reducedBracket_eq_bracket_of_mem_prime (w := w) hi hk]) (by rwa [← reducedBracket_eq_bracket_of_mem_prime (w := w) hj hk])
    exact ⟨Pi.single k s, fun i => by simp [(ne i).symm], hs⟩
  rw [reducedBracket_eq_bracket_of_mem_prime hi hj]
  exact bracket_ne_zero_of_spec ((sl t t0 False.elim).comp fun J => (⟨e, t1⟩, J)) (by simpa [br, part] using t2)

theorem Linked.step (h : Linked C L e (W ∪ Y)) (s : Step D L L') (hW : IsCStableLineSet D L W) (hY : IsCStableLineSet D L Y) (sp : ∀ y ∈ Y, y ∉ W ∧ ¬ Inert D L y)
    (un : ∀ v ∈ W ∪ Y, v.I ≤ L') (hx : ∃ x ∈ Y, x.Split L L') (hz : ∃ z ∈ Y, ¬ z.Split L L') : Linked C L' e W := by
  obtain ⟨χ₀, o₀, lk⟩ := h
  obtain ⟨n, w, c, l, mem, su⟩ := (hW.union hY).list
  obtain ⟨χ₁, o₁, r₁⟩ : ∃ χ, IsRegularTwistThrough C L χ (W ∪ Y) ∧ (L = D.K → C.Reg L (χ * C.om)) := by
    obtain rfl | n := eq_or_ne L D.K
    exacts [(C.base_reg l).imp fun χ h => ⟨on_of_passes h.1.1 su, fun _ => h.2⟩, ⟨χ₀, o₀, fun e => (n e).elim⟩]
  obtain ⟨χ, o, d, m, -⟩ := (hW.union hY).dominate s.lower (fun b => cond b χ₁ χ₀) (Bool.forall_bool.2 ⟨o₀, o₁⟩) (cSet_ram s.lower s.upper s.galois).finite
    (fun v hv => ⟨mt (s.unram v) hv, fun m => hv fun g hg => un v m hg.1⟩) .empty
  replace m : C.MovesOn L L' χ := fun v _ => or_iff_not_imp_left.2 (m v)
  obtain ⟨η, -, -, -, du⟩ := s.exists_char C
  have le : L' ≤ L := s.galois.le
  have o' := o.up le (du.reg o.1.isChar m o.2 fun e _ => (d true).reg L le_rfl _ (e ▸ Ctx.isFin_omega) (r₁ e)) un
  obtain ⟨n', w', π, ov⟩ := exists_over l.distinct le
  have H : C.IsArtinFormalismSituation L L' _ χ w w' π := ⟨du, ov, o.1.isChar, m, o'.2, fun a => o'.3 _ ((hW.union hY).mem (ov.mem a) (mem _))⟩
  have pr : (L'.toSubgroup.relIndex L).Prime := by
    obtain ⟨rfl, rfl⟩ | h := s.degree
    · rw [Fld.relIndex_Kω]; decide
    · rw [h]; exact hp.out
  have hub {z x} (hz : z ∈ W ∪ Y) (hx : x ∈ W ∪ Y) (sz : ¬ z.Split L L') (sx : x.Split L L') : reducedBracket C L' χ e z x ≠ 0 := by
    obtain ⟨a, ha⟩ := (su x hx).elim fun i => ov.surj i x
    obtain ⟨b, hb⟩ := (su z hz).elim fun i => ov.surj i z
    have ha' := mem_prime_trans (mem_prime_of_le le ha) (ov.mem a)
    have hb' := mem_prime_trans (mem_prime_of_le le hb) (ov.mem b)
    have sa := split_prime s.galois (mem_prime_symm ha') sx
    have sb := mt (split_prime s.galois hb') sz
    have one : C.P L' C.red χ w' e ∅ = 1 := by rw [Ctx.P, o'.2.A_empty, map_one]
    have := H.hub C.red e 0 (by simp [ev_at_zero, one]) (a := a) (z := b) (fun e => sb (e ▸ sa)) sa
      ((pr.eq_one_or_self_of_dvd _ (Fld.deg_dvd s.galois _)).resolve_left (mt deg_eq_one.1 sb)) (o.3 _ (mem _))
    rw [Pi.zero_comp, slope_zero one, show C.down L L' χ w (0 : Fin n → C.κ) = 0 by ext; simp [Ctx.down],
      slope_zero (by rw [Ctx.P, o.2.A_empty, map_one]), ← reducedBracket_eq_bracket_of_mem_prime hb ha, ← reducedBracket_eq_bracket_of_mem_prime hb' ha'] at this
    exact this ▸ o₀.reducedBracket_ne_zero_of_dominates (d false) hz hx (lk z hz x hx fun m => sz (split_prime s.galois (mem_prime_symm m) sx))
  obtain ⟨x, hx, sx⟩ := hx
  obtain ⟨z, hz, sz⟩ := hz
  refine linked_of_paths s.upper (hW.up le fun v m => un v (.inl m)) (hY.up le fun v m => un v (.inr m))
    (fun y hy => ⟨(sp y hy).1, mt (mem_prime_of_le le) (sp y hy).2⟩) o' fun u hu v hv => ?_
  by_cases a : u.Split L L' <;> by_cases b : v.Split L L'
  · exact .inr ⟨z, hz, reducedBracket_comm.trans_ne (hub (.inr hz) (.inl hu) sz a), reducedBracket_comm.trans_ne (hub (.inr hz) (.inl hv) sz b)⟩
  · exact .inl (reducedBracket_comm.trans_ne (hub (.inl hv) (.inl hu) b a))
  · exact .inl (hub (.inl hu) (.inl hv) a b)
  · exact .inr ⟨x, hx, hub (.inl hu) (.inr hx) a sx, hub (.inl hv) (.inr hx) b sx⟩

theorem good_new (hL : IsFld D L) (gd : ∀ i, D.Good (w i)) (n : ∀ i, New W (w i)) : ∀ y ∈ primes L w, y ∉ W ∧ ¬ Inert D L y := fun _ m =>
  ⟨new_primes n m, let ⟨i, m⟩ := mem_primes.1 m; mt (inert_prime hL (mem_prime_symm m)) (not_inert hL.reached.le_K (.inr (gd i)))⟩

theorem linked_K (hW : IsCStableLineSet D D.K W) : Linked C D.K e W := by
  have hK : IsLayer D D.K := .inl rfl
  obtain ⟨z, lz, hz⟩ := exists_free hK hW.bdd Unit
  have hY := lSet_primes (lz _ hK.isFld le_rfl) hK.isFld
  have sp := good_new hK.isFld (fun i => (hz i).1) fun i => (hz i).2.1
  obtain ⟨n, w, c, l, mem, su⟩ := (hW.union hY).list
  obtain ⟨χ, nice, -, H⟩ := C.base l (f := (Empty.elim : Empty → _)) (fun i => i.elim) (c' := id) (fun i => i.elim) fun i => i.elim
  have inv := l.invol hK.isFld
  obtain ⟨U, hU⟩ := exists_univ (K := C.κ) (Ring.two_ne_zero (by rw [ringChar.eq C.κ p]; exact D.p_ne_two)) inv (rk D D.K)
  have s : Spec (C.P D.K C.red χ w e) (pminor (U e)) :=
    (H U 0 hU.1 ⟨fun _ i => i.elim, (Matrix.rank_le_card_height _).trans (by simp)⟩).comp fun J => .inl (e, J)
  have key (u) (hu : u ∈ W) : reducedBracket C D.K χ e u (z (.inl ())) ≠ 0 := by
    obtain ⟨i, hi⟩ := su u (.inl hu)
    obtain ⟨j, hj⟩ := su (z (.inl ())) (.inr (self_mem _))
    have ne {i} (m : w i ∈ W) : j ≠ i := fun e => (sp _ (self_mem _)).1 (hW.mem hj (e ▸ m))
    have m := hW.mem (mem_prime_symm hi) hu
    have n := ne (hW.mem (mem_prime_symm (l.conj i)) (hW.cSet.2 _ m))
    rw [reducedBracket_eq_bracket_of_mem_prime hi hj]; refine bracket_ne_zero_of_spec s ?_
    rw [bracket_principalMinor _ (ne m).symm, neg_ne_zero]
    exact mul_ne_zero (hU.ne_zero inv e n) (hU.ne_zero inv e fun e => n (by rw [e, inv]))
  exact linked_of_paths hK.isFld hW hY sp (on_of_passes nice.1 su) fun u hu v hv => .inr ⟨_, self_mem _, key u hu, key v hv⟩

theorem linked_layer (C : Ctx D) (e) (hL : IsLayer D L) : ∀ W, IsCStableLineSet D L W → Linked C L e W := by
  refine IsLayer.induction (P := fun L => ∀ W, IsCStableLineSet D L W → Linked C L e W) (.inl rfl) hL hL.isFld.reached.le_K (fun _ => linked_K) ?_
  intro M M' h h' _ _ s ih W₀ h₀
  have le : M' ≤ M := s.galois.le
  have un : ∀ v ∈ primesOf M W₀, v.I ≤ M' := fun v ⟨u, hu, m⟩ => I_le_prime s.galois m (h₀.line u hu).2
  have hW : IsCStableLineSet D M (primesOf M W₀) := ⟨⟨isPrimeSet_primesOf _ h₀.bdd, fun v ⟨u, hu, m⟩ => ⟨_, h₀.cSet.2 u hu, psmul s.lower.conj_mem m⟩⟩,
    fun v ⟨u, hu, m⟩ => ⟨line_prime s.lower.reached.le_K m (h₀.line u hu).1, (un v ⟨u, hu, m⟩).trans le⟩⟩
  obtain ⟨x, lx, hx⟩ := exists_free h' hW.bdd Unit
  obtain ⟨z, lz, hz⟩ := exists_new_split_hubs h h' s hW.bdd Unit
  have hY := (lSet_primes (lx M s.lower le) s.lower).union (lSet_primes (lz M s.lower le) s.lower)
  refine ((ih _ (hW.union hY)).step s hW hY (fun y m => m.elim (good_new s.lower (fun i => (hx i).1) (fun i => (hx i).2.1) y)
    (good_new s.lower (fun i => (hz i).1) (fun i => (hz i).2.1) y)) ?_
    ⟨x (.inl ()), .inl (self_mem _), fun g hg => (hx _).2.2.1 ⟨hg.1, s.lower.reached.le_K hg.2⟩⟩ ⟨z (.inl ()), .inr (self_mem _), ?_⟩).mono
    fun v hv => ⟨v, hv, v.mem_prime_self _⟩
  · rintro v (m | ⟨_, ⟨i, rfl⟩, m⟩ | ⟨_, ⟨i, rfl⟩, m⟩)
    exacts [un v m, I_le_prime s.galois m ((lx _ s.upper le_rfl).unram i), I_le_prime s.galois m ((lz _ s.upper le_rfl).unram i)]
  rw [← deg_eq_one, (hz _).2.2.2]
  obtain ⟨rfl, rfl⟩ | h := s.degree
  · simp [Fld.relIndex_Kω]
  · rw [h]; exact hp.out.ne_one

end ArtinSoluble.G.PlaceDescent
