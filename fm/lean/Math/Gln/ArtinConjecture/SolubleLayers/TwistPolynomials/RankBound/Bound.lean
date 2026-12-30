import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Separation
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RealTwists
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CyclotomicDerivative
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Pluecker

namespace ArtinSoluble.G.TwistRankBound
open R Charts Ctx PlaceDescent Function

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L : LimitField p} {ι κ σ K : Type} [Field K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {χ η : C.UnitValuedFunctions} {w : ι → Place p} {u v : Place p}

theorem inC_of_suitable (h : C.Ample L) (hL : IsLayer D L) (hw : Lines D L w id) (sp : ∀ i, (w i).Split D.K L)
    (en : enough (rk D L) ≤ Fintype.card ι) {Z} (s : C.SeesAll L Z w) (sZ : ∀ z ∈ Z, z.Split D.K L) (χ ψ k)
    (hχ : C.Passes L χ w) (ha : C.Anti L χ) (hψ : C.Suitable L Z w k ψ) (m : ∀ v ∉ D.pR, C.Unr L ψ v ∨ C.Moves L χ v) :
    InC (rk D L) (C.P L C.inc (χ * ψ) w).uncurry := by
  have hF := hL.isFld
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by unfold enough at en; omega)
  have fin : ∀ j : ℕ, IsPPowerOrderChar₂ C L (ψ ^ j) := fun j => ⟨by simpa using hψ.twist.isChar.zpow j, k, fun g _ => by
    rw [← Pi.pow_apply, pow_right_comm, hψ.pow]; simp⟩
  have un : ∀ {j : ℕ} {v}, C.Unr L ψ v → C.Unr L (ψ ^ j) v := fun a g b c => by simp [a g b c]
  have triv : ∀ (j : ℕ) i, ∀ g ∈ (w i).D, g ∈ L → (ψ ^ j) g = 1 := fun j i g a b => by simp [hψ.triv i g a b]
  have th : ∀ {χ}, C.Passes L χ w → ∀ (j : ℕ) i, C.Through L (χ * ψ ^ j) (w i) := fun a j i =>
    ((a.through i).mul_iff hF.reached.le_K (.inl (fin j).1)).2 (triv j i)
  obtain ⟨z, hz⟩ := s.nonempty
  let σ := {j : Bool → Fin (p ^ k) // j false ≠ j true}
  choose x x1 x2 x3 _ using fun j : σ => separates h hL hw sp en (fun e => fin (j.1 e))
    (fun _ => ⟨un (hψ.hub z hz).1, un (hψ.hub _ (s.cSet.cStable z hz)).1⟩) (fun _ x a => un (hψ.twist.unr x a))
    (fun _ => triv _) (s.line z hz).1 (s.line z hz).2.1 (sZ z hz) fun a => j.2 (Fin.ext
      (pow_injOn_Iio_orderOf (x := ψ (C.mark L z).φ) (by simp [(hψ.hub z hz).2]) (by simp [(hψ.hub z hz).2]) a))
  obtain ⟨χ₀, h0, full⟩ := h _ _ _ hw sp
  have all : ∀ i, C.Passes L (Sum.elim (cond · χ₀ χ) x i) w := Sum.forall.2 ⟨Bool.forall_bool.2 ⟨hχ, h0.1⟩, fun j => (x1 j).1⟩
  obtain ⟨Ψ, t, -, d, a, -⟩ := exists_dominates hF hw (fun i => ⟨(all i).twist, (all i).reg.nondeg, (all i).through⟩)
    bdd_empty nofun bdd_empty
  have mem : ∀ i, w i ∈ primesOf L (Set.range w) := fun i => mem_primesOf (Place.mem_prime_self _ _)
  obtain ⟨r, tΨ, dom⟩ := (d (.inl true)).simple (w := w) le_rfl h0.reg fun i => ⟨mem i, h0.through i⟩
  have hΨ : C.Passes L Ψ w := ⟨t, r, tΨ⟩
  have fΨ : Full id (rk D L) (C.P L C.red Ψ w).uncurry := fun H a => (dom.spec C.red).trans (full H a)
  have mΨ := fun v hv => (m v hv).imp_right ((d (.inl false)).moves v)
  obtain ⟨M, hM, rM⟩ := hΨ.blocks (a (Sum.forall.2 ⟨Bool.forall_bool.2 ⟨ha, h0.anti⟩, fun j => (x1 j).anti⟩)) hF hw s hψ mΨ
  have rg := fun j => (fin j).reg r fun v hv => (mΨ v hv).imp_left un
  choose π hπ using fun e => Connected.perm (fun j : Fin (p ^ k) => by rw [P, (rg j).1.A_empty, map_one])
    (fun _ => by simp) (hM e) fun j => by
      obtain ⟨U, hU⟩ := exists_univ (two_ne C) (hw.invol hF) (rk D L)
      refine Connected.of_spec (a' := C.P L C.red (Ψ * ψ ^ j.1) w e) ?_ (spec_red _)
      rw [(rg j).2 ι w fun i => ⟨tΨ i, th hΨ j i⟩]
      refine Connected.of_spec (a' := pminor (U e)) (connected_of_bracket_ne_zero (by simp) fun X ⟨a, ha⟩ ⟨b, hb⟩ => ?_)
        ((fΨ U hU.1).comp fun J => (e, J))
      rw [Finset.mem_compl] at hb
      have n := ne_of_mem_of_not_mem ha hb
      exact ⟨a, ha, b, hb, by
        rw [bracket_principalMinor _ n, neg_ne_zero]
        exact mul_ne_zero (hU.ne_zero (hw.invol hF) e n.symm) (hU.ne_zero (hw.invol hF) e n)⟩
  obtain ⟨j, j1, hj⟩ : ∃ j : Bool → Fin (p ^ k), (j false).1 = 1 ∧
      InC (rk D L) (fun e => C.P L C.inc (Ψ * ψ ^ (j e).1) w e).uncurry := by
    refine ⟨fun e => (π e).symm (π false ⟨1, Nat.one_lt_pow hψ.pos.ne' (Fact.out : p.Prime).one_lt⟩), by simp, ?_⟩
    simp only [← hπ, Equiv.apply_symm_apply]
    exact inC_polys_of_rank_le (rM en fΨ _)
  have down : ∀ {χ}, C.Dominates L (primesOf L (Set.range w)) Ψ χ → C.Passes L χ w → (∀ e, C.Reg L (χ * ψ ^ (j e).1)) →
      InC (rk D L) (fun e => C.P L C.inc (χ * ψ ^ (j e).1) w e).uncurry := fun d a r =>
    inC_of_spec hj ((d.dom (Bool × Finset ι) (fun _ => L) (fun x => ψ ^ (j x.1).1) (·.1) (w '' ·.2) fun x =>
      ⟨le_rfl, (fin _).isFin, r _, x.2.finite_toSet.image w, fun _ ⟨i, _, e⟩ => e ▸ ⟨mem i, th a _ i⟩⟩).spec C.inc)
  have e : j false = j true := by_contra fun n => x3 ⟨j, n⟩ (down (d (.inr ⟨j, n⟩)) (x1 _).1 (x2 ⟨j, n⟩))
  have j2 : ∀ e, (j e).1 = 1 := Bool.forall_bool.2 ⟨j1, e ▸ j1⟩
  simpa only [j2, pow_one] using @down χ (d (.inl false)) hχ fun _ => ((fin _).reg hχ.reg fun v hv => (m v hv).imp_left un).1

theorem exists_lines_extension_split_passes {c} (hL : IsLayer D L) (hw : Lines D L w c) (sp : ∀ i, (w i).Split D.K L) (hχ : C.Passes L χ w) (n : ℕ) :
    ∃ w' : Fin n ⊕ ι → Place p, w' ∘ .inr = w ∧ Lines D L w' (Sum.map id c) ∧ (∀ i, (w' i).Split D.K L) ∧ C.Passes L χ w' := by
  obtain ⟨q, l, hq⟩ := exists_new_split_probes_through hL hχ.twist.isChar (bdd_range w) (Fin n)
  exact ⟨Sum.elim _ w, rfl, (l L hL.isFld le_rfl).sum hw fun a _ ⟨i, e⟩ => e ▸ ((hq i).1 _ ⟨a, rfl⟩).symm,
    Sum.forall.2 ⟨fun i => (hq i).2.1, sp⟩, hχ.twist, hχ.reg, Sum.forall.2 ⟨fun i => (hq i).2.2, hχ.through⟩⟩

theorem inC_of_passes_of_lines_id (h : C.Ample L) (hL : IsLayer D L) (hw : Lines D L w id) (sp : ∀ i, (w i).Split D.K L)
    (hχ : C.Passes L χ w) : InC (rk D L) (C.P L C.inc χ w).uncurry := by
  obtain ⟨w, rfl, hw, sp, hχ⟩ := exists_lines_extension_split_passes hL hw sp hχ (enough (rk D L) + 1)
  rw [Sum.map_id_id] at hw
  rw [funext (P_comp (L := L) (χ := χ) (w := w) C.inc Sum.inr)]
  refine inC_part (fun f hf => ?_) Sum.inr_injective
  obtain ⟨Z, s, hZ⟩ := C.exists_seesAll hL hw (fun i _ => sp i) hχ.twist.isChar.bdd
  exact hχ.of_suitable hL.isFld hw s (fun z hz => by_contra fun n => (hZ z hz).1 z n rfl) f fun χ' ψ k a b c d =>
    inC_of_suitable h hL hw sp (by simp; omega) s (fun z hz => (hZ z hz).2) χ' ψ k a b c d f hf

theorem inC_of_passes {c} (h : C.Ample L) (hL : IsLayer D L) (hw : Lines D L w c) (sp : ∀ i, (w i).Split D.K L)
    (hχ : C.Passes L χ w) : InC (rk D L) (C.P L C.inc χ w).uncurry := by
  have hF := hL.isFld
  have hc := hw.invol hF
  obtain ⟨n, big⟩ : ∃ n, Large (Fin n) ι (rk D L) := by
    simp only [Large, Fintype.card_fin]; exact ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨w, rfl, hw, sp, hχ⟩ := exists_lines_extension_split_passes hL hw sp hχ n
  obtain ⟨χ₀, h0, full⟩ := h _ _ _ hw sp
  have all : ∀ i, C.Passes L (cond i χ₀ χ) w := Bool.forall_bool.2 ⟨hχ, h0.1⟩
  obtain ⟨Ψ, t, -, d, -⟩ := exists_dominates hF hw (fun i => ⟨(all i).twist, (all i).reg.nondeg, (all i).through⟩)
    bdd_empty nofun bdd_empty
  have k := fun b => (d b).simple (w := w) le_rfl (all b).reg fun i =>
    ⟨mem_primesOf (Place.mem_prime_self _ _), (all b).through i⟩
  have hΨ : C.Passes L Ψ w := ⟨t, (k true).1, (k true).2.1⟩
  obtain ⟨U, hU⟩ := exists_univ (two_ne C) (hw.invol hF) (rk D L)
  rw [funext (P_comp (L := L) (χ := χ) (w := w) C.inc Sum.inr)]
  refine inC_of_spec (inC_of_slopes (two_ne C) hc (even_rk hF.reached.le_K) big hU (hΨ.exists_matrix hL hw fun i _ => sp i)
    ((spec_red _).trans (((k true).2.2.spec C.red).trans (full U hU.1))) fun t ht => ?_)
    (((k false).2.2.spec C.inc).comp fun x : Bool × Finset ι => (x.1, x.2.image .inr))
  let f : {i : Fin n ⊕ ι // Sum.map id c i = i} → Fin n ⊕ ι := Subtype.val
  have hf : Injective f := Subtype.val_injective
  have rf : ∀ i, i ∈ Set.range f ↔ Sum.map id c i = i := fun i => by rw [Subtype.range_val_subtype]; rfl
  obtain ⟨ψ, hψ, -, -, s, -⟩ := hΨ.unfold False hF hw (f := f)
    (fun i a => by rw [rf] at a ⊢; rw [invol_sum hc i]; exact ⟨a, Ne.symm a⟩) False.elim bdd_empty
  have h1 := inC_of_passes_of_lines_id h hL (hw.comp hf (c' := id) fun i => i.2.symm) (fun _ => sp _) hψ
  generalize C.P L C.inc Ψ w = a at s ht ⊢
  let t₁ : Fin n ⊕ ι → C.Ω := Sum.elim 0 fun y => (if c y = y then 0 else 1 : ℤ) * t y
  have n1 : ∀ e, ev (a e) t₁ ≠ 0 := fun e => ht e _
  have n2 : ∀ e, ev (a e) (Sum.elim 0 t) ≠ 0 := fun e => by simpa using ht e 1
  have z : ∀ i ∉ Set.range f, (Sum.elim (0 : Fin n → C.Ω) t - t₁ : _ → C.Ω) i = 0 := by
    simp only [rf]; rintro (i | i) <;> simp +contextual [t₁]
  have h2 : InC (rk D L) (fun e => part f (slope (a e) t₁)).uncurry :=
    inC_of_spec h1 ((s t₁ (by rintro ⟨i | i, a⟩; exacts [rfl, by simp [t₁, f, Sum.inr.inj a]]) False.elim).comp
      fun x : Bool × Finset _ => (⟨x.1, n1 _⟩, x.2))
  have h3 := inC_part (inC_slope h2 (t := (Sum.elim (0 : Fin n → C.Ω) t - t₁) ∘ f) fun e => by simp [ev_part hf _ z, ev_slope, n1, n2])
    (k := fun i => ⟨.inl i, rfl⟩) fun _ _ e => Sum.inl_injective (congrArg f e)
  have e : ∀ e, slope (slope (a e) t₁) (Sum.elim (0 : Fin n → C.Ω) t - t₁) = slope (a e) (Sum.elim 0 t) := fun e => ev_injective fun s => by
    simp only [ev_slope, ← add_assoc, add_sub_cancel]; field_simp [n1 e]
  simp only [slope_part hf _ z, part_part, e] at h3
  exact h3

end ArtinSoluble.G.TwistRankBound
