import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisRibbon
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GenericSummands
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisDerivations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Loci
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {a k b : ℕ} {𝔜 : Chain O A}

section
variable (I : ℕ → Ideal (𝕋 O D.K n)) (V : ℕ → Ideal (𝔹 O D)) (𝔶 : Ideal (𝒰 O D.K n)) (b : ℕ) (S : D.K.Lev) (m : ℕ)
def Into : Prop := I m ≤ hecke (galois V 𝔶 b S m)
def ErrorRationalFunction (v : DistinguishedWildPrimes D) (g : Dec v.1.1) : 𝒰 O D.K n → 𝒰 O D.K n → Prop :=
  Err (uT O _ n).w I (data O _ n) (galois V 𝔶 b S) m ((uT O _ n).f S v g)
end

variable {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)}
variable (A) in
def Always (Φ : ℕ → ℕ → ℕ → D.K.Lev → Prop) : Prop := ∀ ⦃a n b⦄, IsSeg D a n b → ∀ᶠ S in high A, Φ a n b S

namespace LadderSegmentFamilies
variable (H : LadderSegmentFamilies 𝔜 I)
include H
theorem swap_jet (h : IsSeg D a k b) : ∀ᶠ S in high A, ∀ m, ∀ r ∈ I a (k + k + 1) b S m, swapParameters O D _ r ∈ I a _ (k + 1 + b) S m →
    ∀ α β : ∀ s, (Cut.half k s).𝕋₃ O D.K, (∀ s, let C := Cut.half k s
      Jet (C.in₀ O _ (uT O _ _).w) (fun m => C.prod (I (a + C.c) k b S m) (hecke (Cond.locus {} (𝔜.pt (a + C.c') k) S))) m
        (C.in₀ O _ (bif s then r else swapParameters O D _ r)) (α s) (β s)) →
      Cut.data₃ O _ _ (α true) * Cut.data₃ O _ _ (β false) - Cut.data₃ O _ _ (α false) * Cut.data₃ O _ _ (β true) ∈
        (tied₀ D b k).locus (𝔜.pt a (k + k + 1)) S := by
  have sg := Branches₂.isSegment_half_cut h
  filter_upwards [high_le (𝔜.base a (k + k + 1)).eventually_isUnobstructed, H.exchange h, eventually_all.2 fun s => H.family (sg s).1,
    eventually_all.2 fun s => H.pure h _ (sg s).2.2.1, eventually_all.2 fun s => H.glue (.half k s) (sg s).1 (sg s).2.1] with S U X F P G m r h₁ h₂ α β j
  replace U : IsUnobstructed₃ _ S := U
  have key (s b') (e : (Cut.half k s).c + b = b') (r') (e' : (bif s then r else swapParameters O D _ r) = r') (hr : r' ∈ I a _ b' S m) :
      (∃ x, ∃ y ∉ (tied₀ D b k).locus (𝔜.pt a (k + k + 1)) S, JetOn (uT O _ _).w (I a _ b' S) (data O _ _) ((blk D b').locus (𝔜.pt a _) S) m r' x y ∧
        x * Cut.data₃ O _ _ (β s) - Cut.data₃ O _ _ (α s) * y ∈ (tied₀ D b k).locus (𝔜.pt a _) S) ∧
      DefAt (Jet (uT O _ _).w (I a _ b' S) m r') (hecke ((split D b' k).locus (𝔜.pt a _) S)) := by
    subst e e'
    have q := (Branches₂.nice U (Branches₂.std_blk ((Cut.half k s).c + b))).prime
    have R := (F s).toIsRibbon
    obtain ⟨B, M⟩ := G s
    obtain ⟨x, y, hy, φ, v⟩ := M.jet q (Branches₂.nice_blk U (Branches₂.std_edgeDivisor _ _)).ge hr
    rw [(sg s).2.2.2.2] at hy v
    refine ⟨Branches₂.hartogs U (sg s).2.2.2.1 (Branches₂.tied_half h.le s) (Branches₂.isRat_jetOn (f := (data O D.K _).toRingHom) q R hr) (fun 𝔮 q l l' c t => ?_) hy φ (v _ _ (j s)),
      R.defAt_jet hr (P s).2 ((Branches₂.nice U (Branches₂.std_split _ _)).prime.comap _)⟩
    obtain ⟨x, y, hy, φ⟩ := R.defAt_jet hr ((P s).1 𝔮 q l l' c t) (q.comap _)
    exact ⟨_, _, hy, Branches₂.jetOn (f := (data O D.K _).toRingHom) R hr φ⟩
  obtain ⟨⟨x, y, hy, φ, v⟩, r₁, s₁, n₁, j₁⟩ := key true b (zero_add b) r rfl h₁
  obtain ⟨⟨x', y', hy', φ', v'⟩, r₂, s₂, n₂, j₂⟩ := key false (k + 1 + b) rfl (swapParameters O D _ r) rfl h₂
  rw [← U.hecke_split h.le] at n₂
  refine Branches₂.finish U h.le hy hy' v v' (U.swap_hecke h.le (X.prime.mul_notMem n₁ n₂) ?_ (φ _ _ j₁) (φ' _ _ j₂))
  refine Branches₂.cross X.prime (X.isRat_jet (m := m) (le_sat X.prime (Ideal.mem_sup_left h₁))) (le_sat X.prime (Ideal.mem_sup_left j₁)) (le_sat X.prime (Ideal.mem_sup_right ?_))
  have w : swapParameters O D (k + k + 1) (uT O _ _).w = (uT O _ _).w := congrArg (·.w) (universalHeckeData_map_swap (O := O) (D := D) (n := k + k + 1))
  simpa only [map_sub, map_mul, map_pow, swapHecke_involutive, w] using Ideal.mem_map_of_mem (swapParameters O D _) j₂

variable {V : ℕ → Ideal (𝔹 O D)} (hV : IsLocal V (ordinaryBlockComponent O D)) {m : ℕ} (m0 : 0 < m)
  (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m)
include hV m0 hm
theorem level_err (h : IsSeg D a n b) : ∀ᶠ S in high A, rel₁ O D n S ≤ I a n b S (m + 1) → ∀ᶠ T in high A, ∀ v g α β,
    ErrorRationalFunction (I a n b T) V (𝔜.pt a n) b T m v g α β → ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g α β := by
  filter_upwards [high_le (𝔜.base a n).eventually_isUnobstructed, H.family h, H.level h, hm h, high_le far_isLevel] with S U F L i lv rel
  filter_upwards [high_le (𝔜.base a n).eventually_isUnobstructed, H.family h, high_le far_isLevel, high_le (far_ge lv.1),
    show ∀ᶠ T in high A, T.Large from mem_inf_of_right (mem_principal_self _)] with T U' F' lv' le lg v g α β E
  obtain ⟨fl, e⟩ := L T lv'.1 lg le
  have := F.toIsRibbon.err_map (m := m) (Branches₂.ribbonData (hV.ribbon U h.le)) rfl i (I' := I a n b T) (G' := galois V (𝔜.pt a n) b T) (w' := (uT O _ n).w)
    (f' := (data O D.K n).toRingHom) (.id _) (.id _) (by simp) (by simp) rfl
    (fun r m => (e _).ge (le_sat (F.one ▸ F.prime) (Ideal.mem_sup_left m))) (hV.galois_anti U U' le h.le _) fl
    (F'.one.ge ((Branches₂.nice U' (Branches₂.std_blk b)).ge (Branches₂.f_all _ h.le v g))) E
  have d := Branches₂.f_level (O := O) (n := n) le v g
  exact Branches₂.err_congr this (rel d) (le_sat (Branches₂.nice U (Branches₂.std_blk b)).prime (Ideal.mem_sup_left (rels_le (Ideal.mem_sup_left (Ideal.mem_sup_right d)))))
theorem glue_err (C : Cut n) (h : IsSeg D a n (C.c + b)) (h' : IsSeg D (a + C.c) C.k b) : ∀ᶠ S in high A, ∀ v g,
    ∃ α, ∃ β ∉ (edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S, ErrorRationalFunction (I a n (C.c + b) S) V (𝔜.pt a n) (C.c + b) S m v g α β ∧
      ∀ α' β', ErrorRationalFunction (I (a + C.c) C.k b S) V (𝔜.pt (a + C.c) _) b S m v g α' β' →
        α * C.constituentSubMap O _ β' - C.constituentSubMap O _ α' * β ∈ (edgeDivisor D (C.c + b) C.edge).locus (𝔜.pt a n) S := by
  filter_upwards [high_le (𝔜.base a n).eventually_isUnobstructed, high_le (𝔜.base (a + C.c) C.k).eventually_isUnobstructed, high_le (𝔜.base (a + C.c') C.k').eventually_isUnobstructed, H.family h, H.family h', hm h, hm h',
    H.glue C h h', high_le (𝔜.edgeDivisor_summands a C h'.le)] with S U U₁ U₂ F F₁ i i₁ ⟨B, M⟩ ⟨e₁, e₂⟩ v g
  obtain ⟨G, R, hG⟩ := hV.ribbon_edgeDivisor U C h'.le
  have l₁ (m) : galois V (𝔜.pt (a + C.c) C.k) b S m ≤ (G m).comap (C.constituentSubMap O _) := Branches₂.sat_le_comap R (C.constituentSubMap O D.K).toRingHom (hG m).2.1 e₁.le
  have l₂ (m) : Cond.locus {} (𝔜.pt (a + C.c') C.k') S ≤ (G m).comap (C.other O _) :=
    Branches₂.sat_le_comap R (C.other O D.K).toRingHom (hG m).2.2 (e₂.le.trans (IsUnobstructed₃.locus_le_diag U₂ (IsUnobstructed₃.at_of_std U₂ Branches₂.std_sheet)))
  have l₃ (m) {J} (l : J ≤ hecke (galois V (𝔜.pt (a + C.c) C.k) b S m)) : C.prod J (hecke (Cond.locus {} (𝔜.pt (a + C.c') C.k') S)) ≤ (G m).comap (C.data₃ O _) :=
    (Branches₂.prod_mono C (l.trans (Ideal.comap_mono (l₁ m))) (Ideal.comap_mono (l₂ m))).trans (C.prod_le (le_sup_right.trans (hG m).1))
  have Y := Branches₂.nice U (Branches₂.std_blk (C.c + b))
  obtain ⟨α, β, hβ, E, E'⟩ := M.err Y.prime (Branches₂.nice_blk U (Branches₂.std_edgeDivisor _ _)).ge (hV.ribbon U h.le)
    (Branches₂.flat_at hV U h.le (Branches₂.std_edgeDivisor _ C.edge) (fun _ => rfl) id (j := C.edge) rfl (by have := h'.le; cases c : C.first <;> simp only [Cut.c, Cut.edge, c, cond] <;> omega))
    m0 i R (fun m => le_sup_left.trans (hG m).1) (l₃ m i₁) (F.one.ge (Y.ge (Branches₂.f_all _ h.le v g)))
  refine ⟨α, β, hβ, E, fun α' β' E₁ => ?_⟩
  obtain ⟨u, hu, s, k⟩ := F₁.flat (m + 1) _ (F₁.one.ge ((Branches₂.nice U₁ (Branches₂.std_blk b)).ge (Branches₂.f_all _ h'.le v g)))
  have fit : 0 + 2 * D.b ≤ C.k' := by
    have : 2 * D.b + 1 ≤ _ := Nat.le_of_dvd (by have := C.sum; omega) (Nat.dvd_sub h.len h'.len)
    have := C.sum; omega
  have d₂ : C.in₂ O _ ((uT O _ _).f S v g) ∈ C.prod ⊥ (hecke (Cond.locus {} (𝔜.pt (a + C.c') C.k') S)) :=
    Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ((Branches₂.nice U₂ Branches₂.std_sheet).ge (Branches₂.f_all _ fit v g)))))
  have d := (Submodule.sub_mem_iff_left _ d₂).1 (Branches₂.prod_mono C le_rfl bot_le (Branches₂.f_add (O := O) (S := S) C v g))
  have k' : C.in₁ O D.K _ ∈ C.prod (I (a + C.c) C.k b S (m + 1)) (hecke (Cond.locus {} (𝔜.pt (a + C.c') C.k') S)) :=
    Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem (C.in₁ O D.K) k))
  have k₂ := Branches₂.prod_mono C (bot_le (a := I (a + C.c) C.k b S (m + 1))) le_rfl
    (Ideal.sub_mem _ (Ideal.mul_mem_left _ (C.in₁ O _ u) d) (Ideal.mul_mem_left _ (C.in₁ O _ s) (b := C.in₀ O _ (uT O _ _).w - C.in₁ O _ (uT O _ _).w)
      (Ideal.mem_sup_right (Ideal.subset_span Cut.Eqn.w))))
  have ow : C.constituentSubMap O D.K (uS O _ _).w = (uS O _ _).w :=
    congrArg (·.w) (map_subMap (O := O) (D := D) (n := n) (c := C.c) (k := C.k) (by have := C.sum; cases c : C.first <;> simp only [Cut.c, c, cond] <;> omega))
  simp only [map_sub, map_mul] at k'
  have j := E' (C.in₁ O _ u) (C.in₁ O _ s) (by convert Ideal.add_mem _ k' k₂ using 1; ring)
  have j₁ := l₁ _ (E₁ u s k)
  have j₂ := l₃ (m + 1) bot_le d
  have c := C.data₃_comp (O := O) (D := D)
  simp only [AlgHom.ext_iff, AlgHom.comp_apply] at c
  simp only [Jet, Ideal.mem_comap, map_sub, map_mul, map_pow, c, Branches₂.data_w, ow] at j j₁ j₂
  refine (R.prime.mem_or_mem (x := C.constituentSubMap O _ (data O _ _ u)) (R.one.le ((R.pow_mul m 1 _).1 ?_))).resolve_left fun k => hu (e₁.le k)
  exact LocalRingUniversalProperty.of_eq (Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ β j₁) (Ideal.mul_mem_left _ (C.constituentSubMap O _ β') j))
    (Ideal.mul_mem_left _ (β * C.constituentSubMap O _ β' * C.constituentSubMap O _ (data O _ _ u)) j₂)) (by ring1)
theorem swap_err (h : IsSeg D a k b) : ∀ᶠ S in high A, ∀ v g α β α' β', ErrorRationalFunction (I a k b S) V (𝔜.pt a k) b S m v g α β →
    ErrorRationalFunction (I (a + (k + 1)) k b S) V (𝔜.pt (a + (k + 1)) k) b S m v g α' β' →
      subMap O _ _ 0 k α * subMap O _ _ (k + 1) k β' - subMap O _ _ (k + 1) k α' * subMap O _ _ 0 k β ∈ (tied₀ D b k).locus (𝔜.pt a (k + k + 1)) S := by
  have sg := Branches₂.isSegment_half_cut h
  filter_upwards [high_le (𝔜.base a (k + k + 1)).eventually_isUnobstructed, H.exchange h, eventually_all.2 fun s => H.family (sg s).1, eventually_all.2 fun s => hm (sg s).1,
    eventually_all.2 fun s => H.pure h _ (sg s).2.2.1, eventually_all.2 fun s => H.glue_err hV m0 hm (.half k s) (sg s).1 (sg s).2.1]
    with S U X F i P G v g α β α' β' E E'
  replace U : IsUnobstructed₃ _ S := U
  have key (s b') (e : (Cut.half k s).c + b = b') (α β) (E : ErrorRationalFunction (I (a + (Cut.half k s).c) k b S) V (𝔜.pt (a + (Cut.half k s).c) k) b S m v g α β) :
      (∃ x, ∃ y ∉ (tied₀ D b k).locus (𝔜.pt a (k + k + 1)) S, ErrorRationalFunction (I a _ b' S) V (𝔜.pt a _) b' S m v g x y ∧
        x * (Cut.half k s).constituentSubMap O _ β - (Cut.half k s).constituentSubMap O _ α * y ∈ (tied₀ D b k).locus (𝔜.pt a _) S) ∧ (uT O _ _).f S v g ∈ I a (k + k + 1) b' S 1 ∧
      Into (I a _ b' S) V (𝔜.pt a (k + k + 1)) b' S m ∧ Flat (I a _ b' S) ((split D b' k).locus (𝔜.pt a (k + k + 1)) S) := by
    subst e
    obtain ⟨⟨-, -, -, le⟩, -, -, o, ed⟩ := sg s
    have hr := (Branches₂.nice U (Branches₂.std_blk ((Cut.half k s).c + b))).ge (Branches₂.f_all _ le v g)
    have R := Branches₂.ribbonData (hV.ribbon U le)
    obtain ⟨x, y, hy, φ, e⟩ := G s v g
    rw [ed] at hy e
    refine ⟨Branches₂.hartogs U o (Branches₂.tied_half h.le s) ((F s).toIsRibbon.isRat_err R rfl (i s) hr) (fun 𝔮 q l l' c t => ?_) hy φ (e _ _ E), (F s).one.ge hr, i s, (P s).2⟩
    exact (F s).toIsRibbon.defAt_err R rfl (i s) hr q l ((P s).1 𝔮 q l l' c t)
      (Branches₂.flat ((Branches₂.flat_at hV U le (Branches₂.std_tied₀ o) (fun _ => rfl) id (j := k) rfl o).mono (l'.trans (Branches₂.tied_half h.le s).ge)))
  obtain ⟨⟨x, y, hy, φ, u⟩, r₁, i₁, f₁⟩ := key true b (zero_add b) α β E
  obtain ⟨⟨x', y', hy', φ', u'⟩, r₂, i₂, f₂⟩ := key false (k + 1 + b) rfl α' β' E'
  refine Branches₂.finish U h.le hy hy' u u' (U.swap h.le fun e => ?_)
  obtain ⟨W, R, hW⟩ := hV.ribbon_twoFlags U h.le e
  simp only [sup_le_iff, Ideal.map_le_iff_le_comap] at hW
  have c := U.hecke_twoFlags h.le e
  have l := Branches₂.sat_le_comap (m := m) (J := I a _ b S m ⊔ (I a _ (k + 1 + b) S m).map (swapParameters O D _)) R (data O D.K _).toRingHom
    (sup_le (fun r k => (hW m).1 (i₁ k)) (Ideal.map_le_iff_le_comap.2 fun r k => LocalRingUniversalProperty.of_eq (J := W m) ((hW m).2 (i₂ k)) (turn_data e r).symm)) c.le
  have w : swapParameters O D (k + k + 1) (uT O _ _).w = (uT O _ _).w := congrArg (·.w) (universalHeckeData_map_swap (O := O) (D := D) (n := k + k + 1))
  rw [Flat, ← U.hecke_split h.le] at f₂
  have E₁ := X.err_map (m := m) (Branches₂.ribbonData R) c l (I' := I a _ b S) (G' := galois V (𝔜.pt a _) b S) (w' := (uT O _ _).w) (f' := (data O D.K (k + k + 1)).toRingHom)
    (.id _) (.id _) (by simp) (by simp) rfl (fun r k => le_sat X.prime (Ideal.mem_sup_left k)) (hW _).1 f₁ r₁ φ
  have E₂ := X.err_map (m := m) (Branches₂.ribbonData R) c l (I' := I a _ (k + 1 + b) S) (G' := galois V (𝔜.pt a _) (k + 1 + b) S) (w' := (uT O _ _).w)
    (f' := (data O D.K (k + k + 1)).toRingHom) (swapParameters O D _).toRingHom (turn O D _ e).toRingHom (by simp [turn_data]) (by simp [w]) (by simp [w])
    (fun r k => le_sat X.prime (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ k))) (hW _).2 f₂ r₂ φ'
  rw [show (swapParameters O D (k + k + 1)).toRingHom ((uT O _ _).f S v g) = _ from Branches₂.swapHecke_relation v.1 g] at E₂
  exact Branches₂.cross R.prime (X.isRat_err (Branches₂.ribbonData R) c l (X.one.le (le_sat X.prime (Ideal.mem_sup_left r₁)))) E₁ E₂
end LadderSegmentFamilies
end ArtinAllFields.EF.RankInduction₂
