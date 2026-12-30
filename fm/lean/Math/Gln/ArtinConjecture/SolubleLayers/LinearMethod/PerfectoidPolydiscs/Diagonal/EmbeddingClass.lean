import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.DiagonalEntry
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
open C.Rec Loc SheetPushforward Wall
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ}
variable {χ : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} {σ : LegIndex F N → Emb p K} {B B' : CompactSupportDeRham (InvertibleLocus F N ∩ Tri F N) (dimY F N)}

variable (σ) in
def legRadius (k : Fin N) (i : Fin F.a) (x : Pt p (Hol (EntryDisc F))) : ℝ := x (lA F (σ (k, i)))

variable (Λ χ σ B) in
structure IsEmbeddingClass : Prop where
  inj : (∀ k, Function.Injective fun i => σ (k, i)) → ∃ g : Fin N → _, (∀ k, Bump (base Λ fun i => σ (k, i)) (χ k) (g k) (legRadius σ k)) ∧ HasCls g (legRadius σ) B
  zero : ¬ (∀ k, Function.Injective fun i => σ (k, i)) → B = 0

theorem IsEmbeddingClass.swap {k i i'} (ne : i ≠ i') (h : IsEmbeddingClass Λ χ σ B) (h' : IsEmbeddingClass Λ χ (σ ∘ Equiv.swap (k, i) (k, i')) B') : B' + B = 0 := by
  have ex (l) : ∃ w : Equiv.Perm (Fin F.a), ∀ m, Equiv.swap (k, i) (k, i') (l, m) = (l, w m) := by
    rcases eq_or_ne l k with rfl | n
    exacts [⟨_, (Prod.mk_right_injective l).swap_apply i i'⟩, ⟨1, fun m => Equiv.swap_apply_of_ne_of_ne (by simp [n]) (by simp [n])⟩]
  choose w hw using ex
  have iff : (∀ l, Function.Injective fun m => (σ ∘ Equiv.swap (k, i) (k, i')) (l, m)) ↔ ∀ l, Function.Injective fun m => σ (l, m) := by
    simp only [Function.comp, hw]
    exact forall_congr' fun l => (w l).injective_comp fun m => σ (l, m)
  by_cases c : ∀ l, Function.Injective fun m => σ (l, m)
  · obtain ⟨g, H, a⟩ := h.inj c
    obtain ⟨g', H', a'⟩ := h'.inj (iff.2 c)
    replace a' := a'.change H' (g' := g) fun l => by
      unfold legRadius base
      simp only [Function.comp, hw]
      rw [prod_perm (fun m => Λ.t (σ (l, m))) (w l)]
      exact (H l).perm (w l)
    obtain ⟨b, x, y, pos⟩ := (a'.and ((a.perm H (Equiv.swap (k, i) (k, i'))).and self_mem_nhdsWithin)).exists
    rw [show diagonalRadius (legRadius σ) ∘ Equiv.swap (k, i) (k, i') = diagonalRadius (legRadius (σ ∘ Equiv.swap (k, i) (k, i'))) by
      ext ⟨l, m⟩ x; simp only [diagonalRadius, legRadius, Function.comp, hw]] at y
    rw [(x (fun _ => b) fun _ => ⟨pos, le_rfl⟩).unique y]
    simp [ne]
  · rw [h.zero c, h'.zero (mt iff.1 c), add_zero]

variable (Λ N) in
theorem exists_crit : ∃ c : ℂ_[p]ˣ, ∀ (χ : Fin N → Kˣ →ₜ* ℂ_[p]ˣ) s B, (∀ k, IsLocallyConstant (χ k)) → IsEmbeddingClass Λ χ (fun j => F.emb (s, j.2)) B →
    ∀ᶠ r in 𝓝[>] 0, CompactSupportDeRham.RepresentsClass₃ (AlexanderSpanierDeRhamCochain.prod (fun k => AlexanderSpanierDeRhamCochain.map (entry F k k) (AlexanderSpanierDeRhamCochain.circ F s (unitFn (χ k)) r)) * AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N) ((c : ℂ_[p]) • B) := by
  obtain ⟨w, hw⟩ := exists_order F N
  refine ⟨.mk0 ((w.sign : ℤ) : ℂ_[p]) (by simp), fun χ s B hχ h => ?_⟩
  obtain ⟨g₀, H₀, a⟩ := h.inj fun _ => F.emb.injective.comp (Prod.mk_right_injective s)
  have zs : (EntryDisc F).IsZeros (fun i => F.l (F.emb (s, i))) fun k : K => 𝔈.pt s (F.repr k) := by
    have := (F.isBase s).zeros
    simp only [F.cover_q, F.smul_basePoint] at this
    exact this
  have eo (v : K) : orb F (base Λ fun i => F.emb (s, i)) v = cpt (EntryDisc F) (𝔈.pt s (F.repr v)) := by
    rw [orb, base, Legs.prod, Λ.iso_t]; exact congrArg (cpt (EntryDisc F)) (F.smul_basePoint v s)
  let g (k) := Classical.epsilon (IsTube (spec (EntryDisc F)) (fun i => lA F (F.emb (s, i))) (cpt (EntryDisc F) ∘ fun k : K => 𝔈.pt s (F.repr k)) (ext0 (unitFn (χ k))))
  have H (k) : Bump (base Λ fun i => F.emb (s, i)) (χ k) (g k) (legRadius (fun j => F.emb (s, j.2)) k) := by
    have t : IsTube _ _ _ _ (g k) := Classical.epsilon_spec (exists_isTube zs (isCc_unitFn (hχ k)).1 (isCc_unitFn (hχ k)).2)
    have near (v : K) : ∀ᶠ x in 𝓝 (cpt (EntryDisc F) (𝔈.pt s (F.repr v))), g k x = ext0 (unitFn (χ k)) v :=
      (t.const _ (cpt_mem _ _) ((zeros_eq zs).superset ⟨v, rfl⟩).2).mono fun _ e => e.trans (t.eq v)
    refine ⟨(H₀ k).bdd, t.finite, (H₀ k).cont, fun v hv => ?_, (H₀ k).reg, fun {Q} hQ => ?_⟩
    · rw [eo]
      exact (near v).mono fun _ e => by rw [e, ext0, Units.val_injective.extend_apply, unitFn, if_pos hv]
    · obtain ⟨C, le, c, n⟩ := t.supp
      refine (shrink c (H₀ k).cont (P := fun x => x ∈ tsupport (g k) → Q x) fun x hx z => ?_).mono fun r h x hx m l =>
        h x (not_not.1 fun o => notMem_tsupport_iff_eventuallyEq.2 (n x ⟨hx, o⟩) m) l m
      obtain ⟨v, rfl⟩ := (zeros_eq zs).subset ⟨le hx, fun i => (z i).antisymm (x.nonneg _)⟩
      by_cases hv : ‖v‖ = 1
      · have := hQ (isUnit_of hv).unit hv
        rw [eo] at this
        exact this.mono fun _ h _ => h
      · exact (near v).eventually_nhds.mono fun x h m => absurd m (notMem_tsupport_iff_eventuallyEq.2 (h.mono fun _ e => e.trans (extendZero_unitFn_eq_zero hv)))
  filter_upwards [(a.change H₀ H).perm H w, eventually_all.2 fun k => (H k).const] with r h const
  have e (k) : AlexanderSpanierDeRhamCochain.map (entry F k k) (AlexanderSpanierDeRhamCochain.circ F s (unitFn (χ k)) r) =
      AlexanderSpanierDeRhamCochain.step (fun x => g k (diagonalEntry₂ k x)) * walls (fun i => diagonalRadius (legRadius fun j => F.emb (s, j.2)) (k, i)) fun _ => r := by
    rw [AlexanderSpanierDeRhamCochain.circ, prod_rim_eq_walls, map_mul, map_walls, AlexanderSpanierDeRhamCochain.tube, AlexanderSpanierDeRhamCochain.map_step]; rfl
  simp only [e]
  refine is_of_exact h (exact_of_germ ?_ h.1.deg fun x hx => ?_)
  · rw [← dim_add]
    refine AlexanderSpanierDeRhamCochain.deg_mul ?_ (cocycle_topClass ∅).deg
    rw [Fintype.card_prod, ← Finset.card_univ, ← Finset.length_toList, AlexanderSpanierDeRhamCochain.prod]
    induction (Finset.univ : Finset (Fin N)).toList with
    | nil => simpa using (one_cocycle (Z := Tri F N)).1.deg
    | cons k L ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul, Nat.add_comm, Nat.cast_add, ← zero_add (Fintype.card (Fin F.a) : ℤ)]
      exact AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_mul (step_deg ((H k).finite.subset (Set.range_comp_subset_range _ _))) (walls_cocycle ∅ _ _).deg) ih
  · rw [map_mul, germ_prod _ _ fun k n => (const k _ (mapsTo_entry k k hx.1.1) fun i =>
      (not_imp_comm.1 (walls_zero (fun i => continuous_diagonalRadius H (k, i)) i) n).le).imp fun _ => ((Pt.continuous_comap _).tendsto x).eventually,
      mul_assoc, ← map_mul, ← map_mul]
    exact congrArg (fun φ => germ x (φ * amp g)) (hw fun j => wall {x | diagonalRadius (legRadius fun j => F.emb (s, j.2)) j x ≤ r})

variable (hχ : ∀ k, IsLocallyConstant (χ k))
include 𝔅 hχ
variable (σ) in
theorem exists_isEmbeddingClass : ∃ B, IsEmbeddingClass Λ χ σ B := by
  by_cases h : ∀ k, Function.Injective fun i => σ (k, i)
  · have ex (k) : ∃ g, Bump (base Λ fun i => σ (k, i)) (χ k) g (legRadius σ k) := by
      obtain ⟨c, pos, hs⟩ := exists_isRad_inj Λ Fin.val_injective (h k)
      obtain ⟨g, H⟩ := hs.exists_isBlock 𝔅 (hχ k)
      have := H.bump.scale pos
      simp only [mul_div_cancel₀ _ (pos _).ne'] at this
      exact ⟨g, this⟩
    choose g H using ex
    exact (exists_hasCls H).imp fun B a => ⟨fun _ => ⟨g, H, a⟩, absurd h⟩
  · exact ⟨0, (absurd · h), fun _ => rfl⟩

theorem IsEmbeddingClass.exists_block (h : IsEmbeddingClass Λ χ σ B) (o : LegIndex F N ↪ ℕ) : ∃ (g : Fin N → _) (s : Fin N → _),
    (∀ k, IsBlock Λ (fun i => σ (k, i)) (χ k) (fun i => o (k, i)) (g k) (s k)) ∧ HasCls g s B := by
  have ho (k) : Function.Injective fun i => o (k, i) := o.injective.comp (Prod.mk_right_injective k)
  by_cases n : ∀ k, Function.Injective fun i => σ (k, i)
  · obtain ⟨g₀, H₀, a⟩ := h.inj n
    choose c pos hs using fun k => exists_isRad_inj Λ (ho k) (n k)
    simp only [div_eq_inv_mul] at hs
    choose g H using fun k => (hs k).exists_isBlock 𝔅 (hχ k)
    have pos := fun k i => inv_pos.2 (pos k i)
    exact ⟨g, _, H, (a.scale pos).change (fun k => (H₀ k).scale (pos k)) fun k => (H k).bump⟩
  · choose s hs using fun k => exists_isRad 𝔅 (fun i => σ (k, i)) (ho k)
    choose g H using fun k => (hs k).exists_isBlock 𝔅 (hχ k)
    obtain ⟨k, i, j, e, lt⟩ : ∃ k i j, σ (k, i) = σ (k, j) ∧ o (k, j) < o (k, i) := by
      contrapose! n
      exact fun k i j e => ho k ((n k i j e).antisymm (n k j i e.symm))
    obtain ⟨r, hr, pos⟩ := ((hs k).eq.and self_mem_nhdsWithin).exists
    refine ⟨g, s, H, h.zero n ▸ hasCls_zero (fun k => (H k).bump) k (i := i) (j := j) (by rintro rfl; omega) fun v hv => ?_⟩
    filter_upwards [orb_nhds 𝔅 pos hv] with x m hx
    obtain ⟨q, hq, rfl⟩ := m hx
    rw [hr q hq, hr q hq]
    exact sorted_sort _ _ _ i j e lt
end ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
