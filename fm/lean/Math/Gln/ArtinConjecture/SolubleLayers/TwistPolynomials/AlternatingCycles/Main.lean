import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.AlternatingCycles.RealCharacters
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CyclotomicDerivative
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RealTwists
namespace ArtinSoluble.G.PlaceDescent
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' ι'' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {u v x : Place p} {S W Z F : Set (Place p)} {g : 𝔾 p}
variable {H : Set (Place p)} {e : Bool} [Fintype ι] [DecidableEq ι]

theorem lSet_sees (h : C.SeesAll L Z w') : IsCStableLineSet D L Z := ⟨h.cSet, fun z hz => ⟨(h.line z hz).1, (h.line z hz).2.2⟩⟩

theorem sees_mono (h : C.Sees L Z v) (s : Z ⊆ W) : C.Sees L W v := fun e => (h e).imp fun _ h => ⟨s h.1, h.2⟩

theorem RealTwistStep.sees (s : RealTwistStep C L L' η H F) (h : C.SeesAll L Z w') {i} (m : v ∈ (w' i).prime L) (hi : Inert D L' v)
    (k : w' i ∈ H ∧ Z ⊆ F ∨ w' i ∈ F ∧ Z ⊆ H) : C.Sees L' Z v := by
  have hi := inert_prime s.fld (mem_prime_symm m) (mem_prime_of_le s.ext.le hi)
  have := (h.sees i hi).up s.fld hi s.ext s.dual (fun x m => m.elim (s.step.unram x) fun m => s.unram (s.unr x (k.symm.imp (·.2 m) (·.2 m)))) m
  rw [s.index] at this
  obtain k | k := k
  exacts [this.2 (s.deg_eq_prime_of_mem k.1) fun z m => s.split (k.2 m), (this.1 (s.split k.1) fun z m => s.deg_eq_prime_of_mem (k.2 m)).1]

theorem bracket_A_ne_zero_of_bracket_P_ne_zero {j : C.O →+* B} {a b} (h : br (C.P L j χ w e) a b ≠ 0) : br (C.A L χ w e) a b ≠ 0 :=
  bracket_ne_zero_of_spec (Spec.of_inj (.id _) Function.injective_id j _) h

theorem second_step (h : C.Passes L χ w) (hL : IsFld D L) (l : Lines D L w c) (se : C.SeesAll L Z w) (un : ∀ z ∈ Z, C.Unr L χ z) (dj : ∀ i, w i ∉ Z)
    (lk : ∀ i j, i ≠ j → br (C.P L C.red χ w e) i j ≠ 0) (five : 5 ≤ Fintype.card ι) {f : Fin 4 → ι} (hf : Function.Injective f) (hi : ∀ i, c (f i) = f i)
    (di : disc (C.P L C.red χ w e) (f 0) (f 1) (f 2) ≠ 0) : IsDet (C.P L C.inc χ w e) := by
  have hZ := lSet_sees se
  obtain ⟨η, s, m, -⟩ := exists_rChar hL (lSet_primes l hL) hZ (fun z hz m => let ⟨i, m⟩ := mem_primes.1 m; dj i (hZ.mem (mem_prime_symm m) hz))
    ⟨_, self_mem (f 0)⟩ h.reg h.reg
  obtain ⟨L', s⟩ := s.exists_step
  have le := s.ext.le
  have l' : Lines D L' w c := ⟨l.line, fun i => s.I_le (.inl (self_mem i)), fun i j m => l.distinct i j (mem_prime_of_le le m), fun i => s.mem_prime_of_mem_prime_base (self_mem _) (l.conj i)⟩
  have hZ' := hZ.up le fun v m => s.I_le (.inr m)
  choose θ a ps uθ eq sp one using s.partition h l self_mem m hZ.bdd e
  have on (X) : IsRegularTwistThrough C L' (χ * θ X) (primes L' w) := on_of_passes (ps X) fun _ => mem_primes.1
  obtain ⟨ψ, o, d, -, u⟩ := (lSet_primes l' s.fld').dominate s.fld' _ on bdd_empty (by simp) hZ'
  have S (X) : Spec (C.P L' C.inc ψ w e) (scale (p : C.Ω) (a X)) := eq X ▸ (on X).spec (d X) self_mem C.inc e
  have S1 := (one _ rfl).2 ▸ S .univ
  have p0 : (p : C.Ω) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine (recognise' p0 (by rw [Ctx.P, o.reg.A_empty, map_one]) (by rw [Ctx.P, h.reg.A_empty, map_one]) five hf ?_
    (fun X => ⟨_, S X, sp X⟩) lk di).spec (spec_scale p0 S1)
  refine (o.passes self_mem).inert_matrix s.fld' l' (Z := Z) ⟨hZ'.cSet, se.nonempty, fun z m => ⟨(se.line z m).1, (se.line z m).2.1, s.I_le (.inr m)⟩,
    fun i hi => s.sees se (Place.mem_prime_self _ _) hi (.inl ⟨self_mem i, subset_rfl⟩)⟩
    (u fun X z hz g a b => unr_mul (un z hz) (uθ X z hz) g a (le b)) dj e (fun i j _ _ n => bracket_A_ne_zero_of_bracket_P_ne_zero (bracket_ne_zero_of_spec S1 ?_)) hf hi
  rw [show br (scale (p : C.Ω) (C.P L C.inc χ w e)) i j = p ^ 2 * C.inc (br (C.A L χ w e) i j) by simp [br, scale, n, Ctx.P]; ring]
  exact mul_ne_zero (pow_ne_zero _ p0) ((map_ne_zero_iff _ C.inc_injective).2 (bracket_A_ne_zero_of_bracket_P_ne_zero (lk i j n)))

theorem exists_index [Fintype ι'] [DecidableEq ι'] (χ : C.UnitValuedFunctions) (d : Distinct L w') (h : ∀ a, ∃ i, w' a ∈ (w i).prime L) : ∃ f : ι' → ι, Function.Injective f ∧
    (∀ a, w' a ∈ (w (f a)).prime L) ∧ ∀ (B : Type) [CommRing B] (j : C.O →+* B) e, C.P L j χ w' e = part f (C.P L j χ w e) := by
  choose f hf using h
  refine ⟨f, fun a b e => d a b (mem_prime_trans (hf b) (e ▸ mem_prime_symm (hf a))), hf, fun B _ j e => ?_⟩
  rw [← Ctx.P_comp]; unfold Ctx.P; rw [Ctx.A_congr_prime (w := w ∘ f) hf]

theorem of_fibre [Fintype ι'] [DecidableEq ι'] (hL : IsFld D L) (hW : IsCStableLineSet D L W) (se : C.SeesAll L Z ((↑) : W → Place p)) (dj : ∀ v ∈ W, v ∉ Z)
    (lk : Linked C L e (W ∪ Z)) (o : IsRegularTwistThrough C L χ W) (un : ∀ z ∈ Z, C.Unr L χ z) (o' : IsRegularTwistThrough C L χ' (W ∪ Z)) (l' : Lines D L w' id) (m' : ∀ a, w' a ∈ W)
    (five : 5 ≤ Fintype.card ι') (ns : ¬ IsSym (C.P L C.red χ' w' e)) (di : Distinct L w) (m : ∀ i, w i ∈ W) : IsDet (C.P L C.inc χ w e) := by
  obtain ⟨χ'', o'', lk⟩ := lk
  have sub : W ⊆ W ∪ Z := Set.subset_union_left
  obtain ⟨ψ, oψ, d, -, u⟩ := hW.dominate hL ![χ, χ', χ''] (fun s => by fin_cases s; exacts [o, o'.mono sub, o''.mono sub]) bdd_empty (by simp) (lSet_sees se)
  replace u := u fun s z hz => by fin_cases s; exacts [un z hz, (o'.3 z (.inr hz)).unr, (o''.3 z (.inr hz)).unr]
  replace lk {κ : Type} [DecidableEq κ] {y : κ → Place p} (di : Distinct L y) (m : ∀ i, y i ∈ W) (i j) (n : i ≠ j) : br (C.P L C.red ψ y e) i j ≠ 0 :=
    (bracket_eq_reducedBracket i j).trans_ne ((o''.mono sub).reducedBracket_ne_zero_of_dominates (d 2) (m i) (m j) (lk _ (sub (m i)) _ (sub (m j)) (mt (di i j) n)))
  obtain ⟨n, y, c, l, mem, su⟩ := hW.list
  have se : C.SeesAll L Z y := ⟨se.cSet, se.nonempty, se.line, fun i => se.sees ⟨_, mem i⟩⟩
  obtain ⟨f, hf, fm, ef⟩ := exists_index ψ l'.distinct fun a => su _ (m' a)
  have hi (a) : c (f a) = f a := (l.inert_iff _).1 (inert_prime hL (mem_prime_symm (fm a)) (l'.conj a))
  have one : C.P L C.inc ψ y e ∅ = 1 := by rw [Ctx.P, oψ.reg.A_empty, map_one]
  have det := (oψ.passes mem).inert_matrix hL l se u (fun i => dj _ (mem i)) e (fun i j _ _ n => bracket_A_ne_zero_of_bracket_P_ne_zero (lk l.distinct mem i j n)) hf hi 0 (by simp [ev_at_zero, one])
  rw [slope_zero one, ← ef] at det
  have : Nonempty ι' := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i, j, k, n1, n2, n3, ne⟩ : ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ disc (C.P L C.red ψ w' e) i j k ≠ 0 := by
    by_contra! z
    exact ns (((IsDet.spec det (Spec.of_inj C.inc C.inc_injective C.red _)).isSym (lk l'.distinct m') z).spec ((o'.mono sub).spec (d 1) m' C.red e))
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j, k}) (t := .univ) (Finset.card_le_three.trans_lt (by simp; omega))
  have inj : Function.Injective ![i, j, k, a] := List.nodup_ofFn.1 (by simp at ha ⊢; tauto)
  obtain ⟨g, hg, -, eg⟩ := exists_index ψ di fun a => su _ (m a)
  refine IsDet.spec ?_ (o.spec (d 0) m C.inc e)
  rw [eg]; rw [ef] at ne
  exact (second_step (oψ.passes mem) hL l se u (fun i => dj _ (mem i)) (lk l.distinct mem) (five.trans (Fintype.card_le_of_injective f hf))
    (hf.comp inj) (fun _ => hi _) (by simpa [disc, br, tripleBracket, part] using ne)).part hg

theorem exists_matrix (h : C.Passes L χ w) (hL : IsLayer D L) (l : Lines D L w c) (sp : ∀ i, c i = i → (w i).Split D.K L) (e) :
    IsDet (C.P L C.inc χ w e) := by
  have fl := hL.isFld
  have hK := fl.reached.le_K
  have hW := lSet_primes l fl
  obtain ⟨q, lq, hq⟩ : ∃ q : Unit → Place p, Lines D L q id ∧ ∀ i, New (primes L w) (q i) ∧ (q i).Split D.K L ∧ C.Through L χ (q i) :=
    let ⟨q, lq, hq⟩ := exists_new_split_probes_through hL h.1.1 hW.bdd Unit; ⟨_, lq L fl le_rfl, hq⟩
  have hQ := lSet_primes lq fl
  have n₀ : ∀ v ∈ primes L q, v ∉ primes L w := fun _ => new_primes fun i => (hq i).1
  have new {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Place p} {c F} (l : Lines D L w c) (sp : ∀ i, c i = i → (w i).Split D.K L) (hF : IsCStableLineSet D L F) :
      ∃ Z, C.SeesAll L Z w ∧ IsCStableLineSet D L Z ∧ (∀ z ∈ Z, z ∉ F) ∧ ∀ z ∈ Z, C.Unr L χ z :=
    (C.exists_seesAll hL l sp (bdd_union hF.bdd h.1.1.bdd)).imp fun Z h =>
      ⟨h.1, lSet_sees h.1, fun z a b => (h.2 z a).1 z (.inl b) rfl, fun z a => not_not.1 fun b => (h.2 z a).1 z (.inr b) rfl⟩
  obtain ⟨Z₁, s₁, h₁, n₁, u₁⟩ := new lq (fun i _ => (hq i).2.1) (hW.union hQ)
  obtain ⟨Z₂, s₂, h₂, n₂, u₂⟩ := new l sp ((hW.union hQ).union h₁)
  have hA := (hW.union hQ).union (h₁.union h₂)
  obtain ⟨Z₃, s₃, h₃, n₃, -⟩ := new l sp hA
  obtain ⟨Z₄, s₄, h₄, n₄, -⟩ := new l sp (hA.union h₃)
  obtain ⟨ψ, o, an, st⟩ : ∃ ψ, IsRegularTwistThrough C L ψ (primes L w ∪ primes L q ∪ (Z₁ ∪ Z₂)) ∧ C.Anti L ψ ∧ C.coef L (ψ * C.cyc) e {q ()} ∣ C.ζ - 1 := by
    obtain ⟨n, y, c, l, -, su⟩ := hA.list
    obtain ⟨i, hi⟩ := su (q ()) (.inl (.inr (self_mem _)))
    obtain ⟨ψ, a, b, st⟩ := C.exists_steep hL l ((l.inert_iff i).1 (inert_prime fl (mem_prime_symm hi) (lq.conj ())))
      (split_prime ⟨hK, fun g hg => hL.conj_mem g (D.setting_le_conjugationFixedField hg)⟩ (mem_prime_of_le hK (mem_prime_symm hi)) (hq ()).2.1) e
    exact ⟨ψ, on_of_passes a su, b, by rwa [← A_single (w := q), Ctx.A_congr_prime (w₁ := q) (w := fun _ => y i) fun _ => hi, A_single]⟩
  have tq := o.3 (q ()) (.inl (.inr (self_mem _)))
  obtain ⟨η, s, m, m', st⟩ : ∃ η, RealTwistOfOrderP C L η (primes L w ∪ (Z₁ ∪ Z₃)) (primes L q ∪ (Z₂ ∪ Z₄)) ∧ MovesWhereRamified C L η χ ∧ MovesWhereRamified C L η ψ ∧
      C.coef L (ψ * η) e {q ()} ∣ C.ζ - 1 := by
    obtain ⟨η, s, m, m'⟩ := exists_rChar fl (hW.union (h₁.union h₃)) (hQ.union (h₂.union h₄))
      (fun v => by
        have h := And.intro (n₀ v) (And.intro (n₁ v) (And.intro (n₂ v) (And.intro (n₃ v) (n₄ v))))
        simp only [Set.mem_union] at h ⊢; clear * - h; tauto) s₁.nonempty.inl.inr h.reg o.reg
    obtain st | st := s.steep o.reg tq (.inl (self_mem _)) m' (coef_inert fl o.1 o.2 an tq (lq.conj ()) e) st
    exacts [⟨η, s, m, m', st⟩, ⟨_, s.cyc, m.cyc fl, m'.cyc fl, st⟩]
  obtain ⟨L', s⟩ := s.exists_step
  have le := s.ext.le
  obtain ⟨κ, _, _, y, card, ly, my, ns⟩ := s.fibre ⟨o.1, o.2, fun _ => tq⟩ an (lq.conj ()) (.inl (self_mem _)) m' st
  have un : ∀ v ∈ primes L w ∪ primes L q ∪ (Z₁ ∪ Z₂) ∪ (Z₃ ∪ Z₄), v.I ≤ L' := fun v h => s.I_le (by
    simp only [Set.mem_union] at h ⊢; clear * - h; tauto)
  have lk := (linked_layer C e hL _ (hA.union (h₃.union h₄))).step s.step hA (h₃.union h₄)
    (fun v m => m.elim (fun m => ⟨n₃ v m, not_inert hK (.inr (s₃.line v m).2.1)⟩) fun m => ⟨fun a => n₄ v m (.inl a), not_inert hK (.inr (s₄.line v m).2.1)⟩) un
    (s₄.nonempty.imp fun v m => ⟨.inr m, s.split (.inr (.inr m))⟩)
    (s₃.nonempty.imp fun v m => ⟨.inl m, by rw [← deg_eq_one, s.deg_eq_prime_of_mem (.inr (.inr m))]; exact hp.out.ne_one⟩)
  have hZ := (h₁.union h₂).up le fun v m => un v (.inl (.inr m))
  have oχ : IsRegularTwistThrough C L χ (primes L w ∪ primes L q) := ⟨h.1, h.2, by
    rintro v (⟨_, ⟨i, rfl⟩, m⟩ | ⟨_, ⟨i, rfl⟩, m⟩)
    exacts [through_prime h.2 m (h.3 i), through_prime h.2 m (hq i).2.2]⟩
  have det := of_fibre (w := w) s.fld' ((hW.union hQ).up le fun v m => un v (.inl (.inl m)))
    ⟨hZ.cSet, s₁.nonempty.inl, fun z m => ⟨(hZ.line z m).1, m.elim (fun m => (s₁.line z m).2.1) fun m => (s₂.line z m).2.1, (hZ.line z m).2⟩, by
      rintro ⟨v, ⟨_, ⟨i, rfl⟩, m⟩ | ⟨_, ⟨i, rfl⟩, m⟩⟩ hi
      · exact sees_mono (s.sees s₂ m hi (.inl ⟨.inl (self_mem i), fun _ m => .inr (.inl m)⟩)) Set.subset_union_right
      · exact sees_mono (s.sees s₁ m hi (.inr ⟨.inl (self_mem i), fun _ m => .inr (.inl m)⟩)) Set.subset_union_left⟩
    (fun v a b => b.elim (n₁ v · a) (n₂ v · (.inl a))) lk (oχ.up le (s.reg h.1.1 h.2 m) fun v m => un v (.inl (.inl m))) 
    (fun z m g a b => Or.elim m (u₁ z) (u₂ z) g a (le b))
    (o.up le (s.reg o.1.1 o.2 m') fun v m => un v (.inl m)) ly (fun a => .inr (mem_primesOf (my a))) (by have := D.seven_le; omega) ns
    (fun i j m => l.distinct i j (mem_prime_of_le le m)) fun i => .inl (self_mem i)
  obtain ⟨θ, a, -, -, eq, -, one⟩ := s.partition h l (fun i => .inl (self_mem i)) m bdd_empty e .univ
  obtain ⟨rfl, rfl⟩ := one rfl
  rw [mul_one] at eq
  simpa only [eq, scale_inv (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : C.Ω) ≠ 0)] using det.scale (p : C.Ω)⁻¹

end ArtinSoluble.G.PlaceDescent
