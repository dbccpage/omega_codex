import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TwoFlags
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonRelations.Algebra
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonRelations.Twist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RibbonRelationsTwist
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ Gal IsLocalRing Ideal.Quotient Filter
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}

theorem exists_marks (S : D.K.Lev) : ∀ {l : ℕ} (f : Fin l → D.K.G),
    ∃ v : Fin l → TamePrime D.K, Function.Injective (fun i => (v i).1) ∧ ∀ i, (Mark.tame (v i) 0 0).IsConjugateAtLevel S (f i)
  | 0, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | l + 1, f => by
    classical
    obtain ⟨v, inj, h⟩ := exists_marks S (Fin.tail f)
    obtain ⟨w, hw, h0⟩ := exists_mark S (f 0) (Finset.univ.image fun i => (v i).1)
    refine ⟨Fin.cons w v, ?_, Fin.cases (by simpa using h0) (fun i => by simpa [Fin.tail] using h i)⟩
    intro i j e
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, by simpa using e.symm⟩) hw
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by simpa using e⟩) hw
      | succ j => exact congrArg Fin.succ (inj (by simpa using e))

theorem heckeSwap_universal_T (g : D.K.G) : swapParameters O D n ((uT O D.K n).T S g) = (uT O D.K n).T S g := by
  unfold Dat.T
  split_ifs
  · exact swapHecke_trace _
  · exact map_zero _

theorem heckeSwap_frobSum {l : ℕ} (G : Fin l → D.K.G) :
    swapParameters O D n (frobSum ((uT O D.K n).T S) l G) = frobSum ((uT O D.K n).T S) l G := by
  refine (frobSum_map (swapParameters O D n).toRingHom G).trans ?_
  rw [show (swapParameters O D n).toRingHom ∘ (uT O D.K n).T S = (uT O D.K n).T S from funext heckeSwap_universal_T]

theorem prod_bot_le (C : Cut n) {PA : Ideal (𝕋 O D.K C.k)} {PB : Ideal (𝕋 O D.K C.k')} : C.prod (O := O) (F := D.K) ⊥ ⊥ ≤ C.prod PA PB :=
  sup_le_sup (sup_le_sup (Ideal.map_mono bot_le) (Ideal.map_mono bot_le)) le_rfl

theorem jet₃ (C : Cut n) {PA : Ideal (𝕋 O D.K C.k)} {PB : Ideal (𝕋 O D.K C.k')} (S : D.K.Lev) {l : ℕ} (G : Fin l → D.K.G) (m : ℕ)
    (big : Finset (Finset (Fin l))) (α : Finset (Fin l) → 𝕋 O D.K C.k) (β : 𝕋 O D.K C.k)
    (hA : ∀ J ∈ big, β * frobSum ((uT O D.K C.k).T S) J.card (G ∘ J.orderEmbOfFin rfl) - α J * (uT O D.K C.k).w ^ m ∈ PA)
    (hB : ∀ J ∉ big, frobSum ((uT O D.K C.k').T S) Jᶜ.card (G ∘ Jᶜ.orderEmbOfFin rfl) ∈ PB) :
    C.in₁ O _ β * C.in₀ O _ (frobSum ((uT O D.K n).T S) l G)
      - (∑ J ∈ big, C.in₁ O _ (α J) * C.in₂ O _ (frobSum ((uT O D.K C.k').T S) Jᶜ.card (G ∘ Jᶜ.orderEmbOfFin rfl)))
        * C.in₀ O _ (uT O D.K n).w ^ m ∈ C.prod PA PB := by
  classical
  let q := Ideal.Quotient.mk (C.prod PA PB)
  let q₀ := q.comp (C.in₀ O D.K).toRingHom
  let q₁ := q.comp (C.in₁ O D.K).toRingHom
  let q₂ := q.comp (C.in₂ O D.K).toRingHom
  have z₁ (r) (h : r ∈ PA) : q₁ r = 0 :=
    eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h)))
  have z₂ (r) (h : r ∈ PB) : q₂ r = 0 :=
    eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ h)))
  have hw : q₀ (uT O D.K n).w = q₁ (uT O D.K C.k).w :=
    Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span Cut.Eqn.w))
  have hT : q₀ ∘ (uT O D.K n).T S = q₁ ∘ (uT O D.K C.k).T S + q₂ ∘ (uT O D.K C.k').T S := funext fun g => by
    simp only [Function.comp_apply, Pi.add_apply]
    unfold Dat.T
    split_ifs with k
    · exact sub_eq_zero.1 (by
        rw [← sub_sub]
        simp only [q₀, q₁, q₂, RingHom.comp_apply, ← map_sub]
        exact eq_zero_iff_mem.2 (prod_bot_le C (C.tr_add _)))
    · simp
  have e : q₀ (frobSum ((uT O D.K n).T S) l G) = ∑ J : Finset (Fin l),
      q₁ (frobSum ((uT O D.K C.k).T S) J.card (G ∘ J.orderEmbOfFin rfl))
        * q₂ (frobSum ((uT O D.K C.k').T S) Jᶜ.card (G ∘ Jᶜ.orderEmbOfFin rfl)) := by
    rw [frobSum_map, hT, frobSum_add]
    simp only [frobSum_map]
  rw [← eq_zero_iff_mem, map_sub, map_mul, map_mul, map_pow, sub_eq_zero]
  show q₁ β * q₀ _ = q _ * q₀ _ ^ m
  rw [e, hw, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_subset (Finset.subset_univ big) fun J _ hJ => by rw [z₂ _ (hB J hJ), mul_zero, mul_zero]).symm.trans
    (Finset.sum_congr rfl fun J hJ => ?_)
  have := z₁ _ (hA J hJ)
  rw [map_sub, map_mul, map_mul, map_pow, sub_eq_zero] at this
  rw [map_mul]
  show _ = q₁ (α J) * q₂ _ * _
  rw [← mul_assoc, this]
  ring

theorem jets {R ι : Type} [CommRing R] {w : R} {I : ℕ → Ideal R} {J : Ideal R} (h : IsRibbon w I J) (m : ℕ) (s : Finset ι) (Φ : ι → R)
    (hΦ : ∀ i ∈ s, Φ i ∈ I m) : ∃ (α : ι → R) (β : R), β ∉ J ∧ ∀ i ∈ s, β * Φ i - α i * w ^ m ∈ I (m + 1) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, 1, h.prime.one_notMem, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨α, β, hβ, e⟩ := ih fun j hj => hΦ j (Finset.mem_insert_of_mem hj)
    obtain ⟨a, b, hb, iff⟩ := h.isRat_jet (hΦ i (Finset.mem_insert_self i s))
    have j : b * Φ i - a * w ^ m ∈ I (m + 1) := (iff a b).2 (by rw [sub_self]; exact zero_mem _)
    refine ⟨fun x => if x = i then β * a else b * α x, β * b, h.prime.mul_notMem hβ hb, fun x hx => ?_⟩
    dsimp only
    split_ifs with ex
    · subst ex
      convert Ideal.mul_mem_left _ β j using 1
      ring
    · convert Ideal.mul_mem_left _ b (e x ((Finset.mem_insert.1 hx).resolve_left ex)) using 1
      ring

theorem reindex {G R : Type} [Mul G] [CommRing R] {T : G → R} {N l : ℕ} {J : Finset (Fin N)} (f : Fin N → G) (h : J.card = l)
    (e : Fin l → Fin N) (he : StrictMono e) (m : ∀ i, e i ∈ J) :
    frobSum T J.card (f ∘ J.orderEmbOfFin rfl) = frobSum T l (f ∘ e) := by
  subst h
  rw [Finset.orderEmbOfFin_unique rfl m he]

theorem weight_eq {N l : ℕ} {J₀ J : Finset (Fin N)} (h : J₀.card = l) (c : Fin N → ℤ) (hc : ∀ i, c i = if i ∈ J₀ then 1 else -1)
    (e : ∑ i ∈ J, c i = l) : J = J₀ := by
  simp only [hc, Finset.sum_ite, Finset.sum_const, Finset.filter_mem_eq_inter] at e
  have a : (J ∩ J₀).card ≤ J₀.card := Finset.card_le_card Finset.inter_subset_right
  have b : (J.filter (· ∉ J₀)).card = 0 := by simp at e; omega
  have sub : J ⊆ J₀ := fun x hx => by_contra fun n => by simpa [Finset.card_eq_zero.1 b] using (Finset.mem_filter (p := fun i => i ∉ J₀)).2 ⟨hx, n⟩
  rw [Finset.card_eq_zero.1 b, Finset.inter_eq_left.2 sub] at e
  simp at e
  exact Finset.eq_of_subset_of_card_le sub (by omega)

theorem weight_le {N : ℕ} {J₀ J : Finset (Fin N)} (c : Fin N → ℤ) (hc : ∀ i, c i = if i ∈ J₀ then 1 else -1) :
    ∑ i ∈ J, c i ≤ J.card := by
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℤ)) fun i _ => by rw [hc]; split <;> norm_num) ?_
  simp

theorem sum_emb {N : ℕ} {M : Type} [AddCommMonoid M] (f : Fin N → M) (J : Finset (Fin N)) :
    ∑ i, f (J.orderEmbOfFin rfl i) = ∑ i ∈ J, f i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ J rfl, Finset.sum_map]
  rfl

variable {𝔜 : Chain O A} {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)}

theorem hi {P : D.K.Lev → Prop} (h : ∀ᶠ S in far A, P S) : ∀ᶠ S in high A, P S := high_le h

theorem hiLarge : ∀ᶠ S in high A, S.Large := mem_inf_of_right (mem_principal_self _)

theorem mem_rels {l : ℕ} (h : n + 2 ≤ l) (G : Fin l → D.K.G) : frobSum ((uT O D.K n).T S) l G ∈ rels O D n S := by
  unfold rels rel₂
  refine Ideal.mem_sup_right ?_
  refine frobSum_mem (n := n + 2) ?_ h G
  exact fun g => Ideal.subset_span (Set.mem_range_self g)

theorem step (H : LadderSegmentFamilies 𝔜 I) (h1 : ∀ m, Always A fun a n b S => rel₁ O D n S ≤ I a n b S m) (m : ℕ)
    (ih : Always A fun a n b S => rels O D n S ≤ I a n b S m) : Always A fun a n b S => rels O D n S ≤ I a n b S (m + 1) := by
  classical
  intro a k b h
  have hA2 : IsSeg D a (k + k + 1) b :=
    ⟨h.start, by rw [show k + k + 1 + 1 = (k + 1) + (k + 1) by omega]; exact dvd_add h.len h.len, h.block, by have := h.le; omega⟩
  have hB2 : IsSeg D a (k + k + 1) (k + 1 + b) :=
    ⟨h.start, hA2.len, dvd_add h.len h.block, by have := h.le; omega⟩
  have hB : IsSeg D (a + (k + 1)) k b := ⟨dvd_add h.start h.len, h.len, h.block, h.le⟩
  filter_upwards [H.family h, H.family hB, H.level h, H.level hB, h1 (m + 1) h, h1 1 hB, hi far_isLevel,
    hi (𝔜.base (a + (k + 1)) k).eventually_isUnobstructed] with S FA FB LA LB RA RB hS US
  refine sup_le (sup_le (le_sup_left.trans (FA.ge _)) RA) (Ideal.span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  let f : Fin (k + 2 + (k + 1)) → D.K.G := Fin.append g fun _ => 1
  obtain ⟨v, inj, hv⟩ := exists_marks S f
  choose x hx using hv
  let μ := fun i => Mark.tame (v i) 0 0
  let G := fun i => x i * (μ i).el * (x i)⁻¹
  let J₀ : Finset (Fin (k + 2 + (k + 1))) := Finset.univ.map (Fin.castAddEmb (k + 1))
  let c : Fin (k + 2 + (k + 1)) → ℤ := fun i => if i ∈ J₀ then 1 else -1
  obtain ⟨ψ₁, u₁, hu₁, val, v0, ev⟩ := far_marks (O := O) (A := A) μ (fun _ => trivial) inj c
  let X := Finset.univ.image fun i => (v i).1
  obtain ⟨T, hT, hTl, hST, hψ₁, FAT, FBT, ihA, ihB, ihA2, ihB2, SJ, TM, TS, U2, UA, UB⟩ :=
    ((hi (far_isLevel (A := A))).and <| (hiLarge (A := A)).and <|
      (hi (far_ge hS.1)).and <| (hi ev).and <| (H.family h).and <| (H.family hB).and <| (ih h).and <| (ih hB).and <|
      (ih hA2).and <| (ih hB2).and <| (H.swap_jet h).and <| (hi ((𝔜.base a (k + k + 1)).tied_move h.le X)).and <|
      (hi (𝔜.tied_summands a h.le)).and <| (hi (𝔜.base a (k + k + 1)).eventually_isUnobstructed).and <| (hi (𝔜.base a k).eventually_isUnobstructed).and
      (hi (𝔜.base (a + (k + 1)) k).eventually_isUnobstructed)).exists
  have hsub : EisensteinLadder.pKer T ≤ EisensteinLadder.pKer S := EisensteinLadder.pKer_anti le_rfl hST
  have st0 : (tied₀ D b k).Std (k + k + 1) b := ⟨fun _ _ _ => rfl, fun v hv => ⟨hv, ⟨k, by omega⟩, id, .inl (by have := h.le; omega)⟩⟩
  let z := (tied₀ D b k).locus (𝔜.pt a (k + k + 1)) T
  have N := U2.nice (U2.at_of_std st0)
  have : z.IsPrime := N.prime
  have : IsCNL (𝒰 O D.K (k + k + 1) ⧸ z) := U2.isCompleteNoetherianLocal_locus (U2.at_of_std st0)
  have sphericalLocalCompatibility₃ := Summands₂.mk_local (I := z) N.prime.ne_top
  have : IsLocalHom (algebraMap O (𝒰 O D.K (k + k + 1) ⧸ z)) :=
    ⟨fun c u => (AnalyticLocalRing.loc (O := O) (B := 𝒰 O D.K (k + k + 1))).1 c (sphericalLocalCompatibility₃.1 _ (by rwa [AlgHom.commutes]))⟩
  have pz : (p : 𝒰 O D.K (k + k + 1)) ∉ z := fun e => (U2.p_mem (U2.at_of_std st0)).1 e
  have : CharZero (𝒰 O D.K (k + k + 1) ⧸ z) := charZero_of_p (p := p) O (by
    rw [← map_natCast (Ideal.Quotient.mk z)]; exact fun e => pz (eq_zero_iff_mem.1 e))
  let Q := 𝒰 O D.K (k + k + 1) ⧸ z
  let mk := mkₐ O z
  have hw : mk (uS O D.K (k + k + 1)).w = 0 := eq_zero_iff_mem.2 (N.ge (Ideal.mem_sup_right (Ideal.subset_span .w)))
  let s₀ := subMap O D.K (k + k + 1) 0 k
  let s₁ := subMap O D.K (k + k + 1) (k + 1) k
  let πA := mk.comp (s₀.comp (data O D.K k))
  let πB := mk.comp (s₁.comp (data O D.K k))
  have : IsLocalHom πA := ⟨fun r u => (sphericalLocalCompatibility₃.1 _ u).of_map (s₀.comp (data O D.K k)) r⟩
  have : IsLocalHom πB := ⟨fun r u => (sphericalLocalCompatibility₃.1 _ u).of_map (s₁.comp (data O D.K k)) r⟩
  have TS0 : RankInduction₂.summand z 0 k = (RankInduction₂.blk D b).locus (𝔜.pt a k) T := by simpa using TS 0 (by simp)
  have TS1 : RankInduction₂.summand z (k + 1) k = (RankInduction₂.blk D b).locus (𝔜.pt (a + (k + 1)) k) T := TS (k + 1) (by simp)
  have kerA (r) : πA r = 0 ↔ r ∈ I a k b T 1 := by
    rw [FAT.one, ← TS0]; exact eq_zero_iff_mem
  have kerB (r) : πB r = 0 ↔ r ∈ I (a + (k + 1)) k b T 1 := by
    rw [FBT.one, ← TS1]; exact eq_zero_iff_mem
  let Φ := fun J : Finset (Fin (k + 2 + (k + 1))) => frobSum ((uT O D.K k).T T) J.card (G ∘ J.orderEmbOfFin rfl)
  let big := Finset.univ.filter fun J : Finset (Fin (k + 2 + (k + 1))) => k + 2 ≤ J.card
  have norms_le_uniformBound {J} : J ∈ big ↔ k + 2 ≤ J.card := by simp [big]
  have hΦ {J : Finset (Fin (k + 2 + (k + 1)))} (hJ : k + 2 ≤ J.card) : Φ J ∈ rels O D k T :=
    mem_rels hJ _
  obtain ⟨αA, βA, hβA, jA⟩ := jets FAT.toIsRibbon m big Φ fun J hJ => ihA (hΦ (norms_le_uniformBound.1 hJ))
  obtain ⟨αB, βB, hβB, jB⟩ := jets FBT.toIsRibbon m big Φ fun J hJ => ihB (hΦ (norms_le_uniformBound.1 hJ))
  let r := frobSum ((uT O D.K (k + k + 1)).T T) (k + 2 + (k + 1)) G
  have hr : r ∈ rels O D (k + k + 1) T := mem_rels (by omega) _
  have sr : swapParameters O D (k + k + 1) r = r := heckeSwap_frobSum _
  have small {a' : ℕ} (U : IsUnobstructed₃ (𝔜.pt a' k) T) {J : Finset (Fin (k + 2 + (k + 1)))} (hJ : J ∉ big) :
      Φ Jᶜ ∈ hecke (Cond.locus {} (𝔜.pt a' k) T) := by
    have hc : k + 2 ≤ Jᶜ.card := by
      have := mt norms_le_uniformBound.2 hJ
      rw [Finset.card_compl, Fintype.card_fin]; omega
    have st : Cond.Std ({} : Cond D.K) k (k + 1) := ⟨fun v i hi => by
      simp [RankInduction₂.blk]; intros; omega, fun v hv => hv.elim⟩
    exact Ideal.comap_mono ((blockTriangularIdeal_le_all _).trans (U.nice (U.at_of_std st)).ge) (RankInduction₂.rels_le (b := b) (hΦ hc))
  let αs : ∀ s, (Cut.half k s).𝕋₃ O D.K := fun s => ∑ J ∈ big,
    (Cut.half k s).in₁ O _ (bif s then αA J else αB J) * (Cut.half k s).in₂ O _ (Φ Jᶜ)
  let βs : ∀ s, (Cut.half k s).𝕋₃ O D.K := fun s => (Cut.half k s).in₁ O _ (bif s then βA else βB)
  have key := SJ m r (ihA2 hr) (by rw [sr]; exact ihB2 hr) αs βs (by
    intro s
    cases s
    · show Jet _ _ m ((Cut.half k false).in₀ O _ (swapParameters O D _ r)) _ _
      rw [sr]
      exact jet₃ (Cut.half k false) T G m big αB βB jB fun J hJ => small (a' := a + 0) (by simpa using UA) hJ
    · exact jet₃ (Cut.half k true) T G m big αA βA jA fun J hJ => small (a' := a + (k + 1)) UB hJ)
  have e₁ (s : Bool) (x) : (Cut.half k s).data₃ O D.K ((Cut.half k s).in₁ O D.K x) = (Cut.half k s).constituentSubMap O _ (data O _ _ x) :=
    AlgHom.congr_fun (Cut.half k s).data₃_comp.2.1 x
  have e₂ (s : Bool) (x) : mk ((Cut.half k s).data₃ O D.K ((Cut.half k s).in₂ O D.K x)) =
      mk (subMap O D.K (k + k + 1) (Cut.half k s).c' k (data O _ _ x)) := by
    rw [show (Cut.half k s).data₃ O D.K ((Cut.half k s).in₂ O D.K x) = _ from AlgHom.congr_fun (Cut.half k s).data₃_comp.2.2 x]
    obtain ⟨q, hq⟩ := (Cut.half k s).other_sub (O := O) (D := D) (data O _ _ x)
    refine sub_eq_zero.1 ?_
    rw [← map_sub]
    refine (congrArg mk hq).trans ?_
    rw [map_mul, hw, zero_mul]
  have key' : ∑ J ∈ big, πA (αA J) * πB (Φ Jᶜ) * πB βB - ∑ J ∈ big, πB (αB J) * πA (Φ Jᶜ) * πA βA = 0 := by
    have : mk _ = 0 := eq_zero_iff_mem.2 key
    simp only [αs, βs, map_sub, map_mul, map_sum, e₁, cond_true, cond_false] at this
    simp only [e₂, Finset.sum_mul] at this
    exact this
  obtain ⟨dtw, hdtw, etw, -, -, stab⟩ := exists_twist (n := k) hψ₁
  obtain ⟨-, stab⟩ := stab (RankInduction₂.blk D b) fun v i _ hw g hg _ => v0 v
    (by_contra fun e => hw (by simp [RankInduction₂.blk, e])) g hg
  have atA : (RankInduction₂.blk D b).At (𝔜.pt a k) := UA.at_of_std ⟨fun _ _ _ => rfl, fun v hv => hv.elim⟩
  let d₁ : 𝒰 O D.K k →ₗ[O] Q := (mk.comp s₀).toLinearMap ∘ₗ dtw
  have hd₁ : d₁ ∈ Tan (mk.comp s₀) (RankInduction₂.summand z 0 k : Set (𝒰 O D.K k)) := ⟨fun x y => by simp [d₁, hdtw.1], fun x hx => by
    rw [SetLike.mem_coe, TS0] at hx
    have := stab _ UA atA _ hx
    rw [← TS0] at this
    exact eq_zero_iff_mem.2 this⟩
  obtain ⟨u, hu, d, hd, ψ₂, hψ₂, z₂, du, dw⟩ := TM z rfl d₁ hd₁ fun v hv g i l => by
    have := ((show Summands₂.IsTwistDerivation (Summands₂.dv hdtw) _ (uS O D.K k) from etw).c v g).y i l
    have e : dtw (((uS O D.K k).c v g).y i l) = _ := this.1
    show mk (s₀ (dtw _)) = 0
    rw [e]
    simp [v0 v hv _ g.2]
  obtain ⟨D₁, hD₁, tD₁⟩ := exists_tw (D := D) (n := k) (ξ := ψ₁)
  have dD : dtw ∘ₗ (data O D.K k).toLinearMap = (data O D.K k).toLinearMap ∘ₗ D₁ := by
    have h2 : dtw ∘ₗ (data O D.K k).toLinearMap ∈ Tan (data O D.K k) ∅ := ⟨fun x y => by simp [hdtw.1], by simp⟩
    refine IsTw.ext h2 (IsTw.push hD₁ tD₁ (data O D.K k)).1 ((isTw_iff h2).2 ?_) (IsTw.push hD₁ tD₁ (data O D.K k)).2
    have := dat_tw (f := AlgHom.id O (𝒰 O D.K k)) hdtw etw
    rw [← map_data] at this
    exact this
  let ηA : D.K.G → Q := (u • (algebraMap O Q ∘ ψ₁) : D.K.G → Q)
  let eA : 𝕋 O D.K k →ₗ[O] Q := d ∘ₗ (s₀.comp (data O D.K k)).toLinearMap
  let eB : 𝕋 O D.K k →ₗ[O] Q := d ∘ₗ (s₁.comp (data O D.K k)).toLinearMap
  have heA : eA ∈ Tan πA ∅ := SerAux.tan_comp hd _
  have heB : eB ∈ Tan πB ∅ := SerAux.tan_comp hd _
  have tA : IsTw πA eA ηA := fun i => by
    show d (s₀ (data O D.K k (Ser.X O i))) = _
    rw [du]
    show u * mk (s₀ (dtw (data O D.K k (Ser.X O i)))) = _
    rw [show dtw (data O D.K k (Ser.X O i)) = _ from LinearMap.congr_fun dD _, twistValue_smul]
    exact congrArg (u * ·) ((IsTw.push hD₁ tD₁ πA).2 i)
  have tB : IsTw πB eB ψ₂ := (isTw_iff heB).2 (by
    have h3 : d ∘ₗ s₁.toLinearMap ∈ Tan (mk.comp s₁) ∅ := SerAux.tan_comp hd _
    have := dat_tw h3 dw
    rw [← map_data] at this
    exact this)
  have gA : ηA ∈ Submodule.span Q ((algebraMap O Q ∘ ·) '' {ξ ∈ T.homs O | ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ξ g = 0}) :=
    Submodule.smul_mem _ u (Submodule.subset_span ⟨ψ₁, ⟨hψ₁, v0⟩, rfl⟩)
  have gB : ψ₂ ∈ Submodule.span Q ((algebraMap O Q ∘ ·) '' {ξ ∈ T.homs O | ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ξ g = 0}) :=
    Submodule.span_mono (Set.image_mono fun ξ hξ => (show ξ ∈ {ξ ∈ T.homs O | ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ξ g = 0} from ⟨hξ.1, fun v hv g hg => hξ.2 g (z₂ v.1 (.inl v.2) g hg)⟩)) (homs_span hψ₂)
  have hψQ {η : D.K.G → Q} (h : η ∈ T.homs Q) (i) : η (G i) = η (μ i).el := by
    have o : η 1 = 0 := by simpa using h.1 1 1
    have iv : η (x i)⁻¹ = -η (x i) := eq_neg_of_add_eq_zero_left (by rw [← h.1, inv_mul_cancel, o])
    simp only [G, h.1, iv]
    ring
  have hηA : ηA ∈ T.homs Q := Submodule.smul_mem _ u ⟨fun x y => by simp [hψ₁.1], fun x hx => by simp [hψ₁.2 x hx]⟩
  have valA (i) : ηA (G i) = u * algebraMap O Q u₁ * (c i : Q) := by
    rw [hψQ hηA]; simp [ηA, val, mul_assoc]
  have valB (i) : ψ₂ (G i) = 0 := by
    rw [hψQ hψ₂]
    refine z₂ (v i).1 (.inr (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)) _ ?_
    simpa [μ, Mark.el] using frob_mem (v i).1
  have sA (J : Finset (Fin (k + 2 + (k + 1)))) : ∑ i, ηA (G (J.orderEmbOfFin rfl i)) = u * algebraMap O Q u₁ * ((∑ i ∈ J, c i : ℤ) : Q) := by
    rw [sum_emb (fun i => ηA (G i)) J, Int.cast_sum, Finset.mul_sum]
    simp only [valA]
  have sB (J : Finset (Fin (k + 2 + (k + 1)))) : ∑ i, ψ₂ (G (J.orderEmbOfFin rfl i)) = 0 := Finset.sum_eq_zero fun i _ => valB _
  have RelA (J) (hJ : J ∈ big) := family_rel (π := πA) FAT (fun r => (kerA r).2) (jA J hJ) gA heA tA
  have RelB (J) (hJ : J ∈ big) := family_rel (π := πB) FBT (fun r => (kerB r).2) (jB J hJ) gB heB tB
  have wA (J : Finset (Fin (k + 2 + (k + 1)))) := frobSum_wt heA tA hηA.1 (homs_pKer hηA) (G ∘ J.orderEmbOfFin rfl)
  have wB (J : Finset (Fin (k + 2 + (k + 1)))) := frobSum_wt heB tB hψ₂.1 (homs_pKer hψ₂) (G ∘ J.orderEmbOfFin rfl)
  simp only [Rel, Function.comp_apply, sA, sB] at RelA RelB wA wB
  let Y : Bool × Finset (Fin (k + 2 + (k + 1))) → 𝒰 O D.K (k + k + 1) := fun i => bif i.1
    then s₀ (data O _ _ (αA i.2)) * s₁ (data O _ _ (Φ i.2ᶜ)) * s₁ (data O _ _ βB)
    else -(s₁ (data O _ _ (αB i.2)) * s₀ (data O _ _ (Φ i.2ᶜ)) * s₀ (data O _ _ βA))
  let cw : Bool × Finset (Fin (k + 2 + (k + 1))) → ℤ := fun i => bif i.1 then ∑ j ∈ i.2, c j else ∑ j ∈ i.2ᶜ, c j
  have J₀c : J₀.card = k + 2 := by simp [J₀]
  have J₀b : J₀ ∈ big := norms_le_uniformBound.2 J₀c.ge
  have hP : mk (s₀ (data O _ _ βA) * s₁ (data O _ _ βB)) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (fun e => hβA (FAT.one ▸ (kerA βA).1 e)) (fun e => hβB (FBT.one ▸ (kerB βB).1 e))
  have hlam : u * algebraMap O Q u₁ ≠ 0 := mul_ne_zero hu fun e => hu₁ (by
    have inj : Function.Injective (algebraMap O Q) := (RingHom.injective_iff_ker_eq_bot _).2 (by_contra fun ne => by
      have mx := IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime (algebraMap O Q)).isMaximal ne)
      have := mx.ge (IsScal.p_mem (p := p) (O := O))
      rw [RingHom.mem_ker, map_natCast, ← map_natCast (Ideal.Quotient.mk z)] at this
      exact pz (eq_zero_iff_mem.1 this))
    exact inj (e.trans (map_zero _).symm))
  have sep0 : mk (Y (true, J₀)) = 0 := by
    refine sep mk.toRingHom d.toAddMonoidHom (fun r hr => hd.2 r (eq_zero_iff_mem.1 hr)) _ hP hlam (Finset.univ ×ˢ big) Y cw
      ?_ ?_ (by simp [J₀b]) ?_
    · rintro ⟨s, J⟩ hJ'
      have hJ : J ∈ big := (Finset.mem_product.1 hJ').2
      cases s
      · have r1 := RelB J hJ
        have r2 := wA Jᶜ
        simp only [eA, eB, πA, πB, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply] at r1 r2
        simp only [Y, cw, cond_false, map_neg, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, LinearMap.toAddMonoidHom_coe, hd.1]
        linear_combination (mk (s₀ (data O _ _ βA)) ^ 2 * mk (s₀ (data O _ _ (Φ Jᶜ)))) * r1
          - (mk (s₀ (data O _ _ βA)) ^ 2 * mk (s₁ (data O _ _ (αB J))) * mk (s₁ (data O _ _ βB))) * r2
      · have r1 := RelA J hJ
        have r2 := wB Jᶜ
        simp only [eA, eB, πA, πB, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply] at r1 r2
        simp only [Y, cw, cond_true, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, LinearMap.toAddMonoidHom_coe, hd.1]
        linear_combination (-(mk (s₁ (data O _ _ βB)) ^ 2 * mk (s₁ (data O _ _ (Φ Jᶜ))))) * r1
          + (mk (s₁ (data O _ _ βB)) ^ 2 * mk (s₀ (data O _ _ (αA J))) * mk (s₀ (data O _ _ βA))) * r2
    · rw [Finset.sum_product, Fintype.sum_bool]
      simp only [Y, cond_true, cond_false, map_neg, map_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      exact key'
    · rintro ⟨s, J⟩ hJ e
      have hJ : k + 2 ≤ J.card := norms_le_uniformBound.1 (Finset.mem_product.1 hJ).2
      have e₀ : ∑ j ∈ J₀, c j = ((k + 2 : ℕ) : ℤ) := by
        rw [Finset.sum_congr rfl fun j hj => if_pos hj]; simp [J₀c]
      simp only [cw, cond_true, e₀] at e
      cases s
      · have := weight_le (J₀ := J₀) (J := Jᶜ) c fun _ => rfl
        simp only [cond_false] at e
        rw [e, Finset.card_compl, Fintype.card_fin] at this
        omega
      · rw [weight_eq J₀c c (fun _ => rfl) e]
  let Ns : Subgroup D.K.G := (EisensteinLadder.pKer S).subgroupOf D.K.G
  have : Ns.Normal := ⟨fun x hx y => EisensteinLadder.conj_mem_pKer y.2 hx⟩
  have eqμ {h : D.K.G} {ν : Mark D.K} (ok : ν.Ok D) (hν : ν.IsConjugateAtLevel S h) {J : Ideal (𝕋 O D.K k)} (hJ : rel₁ O D k S ≤ J) :
      Ideal.Quotient.mk J ((uT O D.K k).T S h) = Ideal.Quotient.mk J (ν.tr (uT O D.K k)) :=
    Ideal.Quotient.eq.2 (hJ (T_sub_tr ok hν))
  have inv {J : Ideal (𝕋 O D.K k)} (hJ : rel₁ O D k S ≤ J) (h) (q) (hq : q ∈ Ns) :
      Ideal.Quotient.mk J ((uT O D.K k).T S (h * q)) = Ideal.Quotient.mk J ((uT O D.K k).T S h) := by
    obtain ⟨w, -, hw'⟩ := exists_mark S h ∅
    refine (eqμ (ν := Mark.tame _ 0 0) trivial ?_ hJ).trans (eqμ (ν := Mark.tame _ 0 0) trivial hw' hJ).symm
    obtain ⟨y, hy⟩ := hw'
    refine ⟨y, ?_⟩
    rw [mul_inv_rev, mul_assoc]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hq) hy
  have lev {J : Ideal (𝕋 O D.K k)} (hJ : rel₁ O D k S ≤ J) :
      Ideal.Quotient.mk J ∘ (uT O D.K k).T T = Ideal.Quotient.mk J ∘ (uT O D.K k).T S := funext fun h => by
    obtain ⟨w, -, hw'⟩ := exists_mark T h ∅
    have ex : ∃ w, (Mark.tame w 0 0).IsConjugateAtLevel T h := ⟨w, hw'⟩
    show Ideal.Quotient.mk J (Dat.T _ T h) = _
    rw [Dat.T, dif_pos ex]
    obtain ⟨y, hy⟩ := ex.choose_spec
    exact (eqμ (ν := Mark.tame _ 0 0) trivial ⟨y, hsub hy⟩ hJ).symm
  have moved {J : Ideal (𝕋 O D.K k)} (hJ : rel₁ O D k S ≤ J) {l : ℕ} (e : Fin l → Fin (k + 2 + (k + 1))) :
      Ideal.Quotient.mk J (frobSum ((uT O D.K k).T T) l (G ∘ e)) = Ideal.Quotient.mk J (frobSum ((uT O D.K k).T S) l (f ∘ e)) := by
    rw [frobSum_map, frobSum_map, lev hJ]
    exact (frobSum_congr Ns (inv hJ) (g := f ∘ e) (g' := G ∘ e) fun i => hx (e i)).symm
  have leA : I a k b T (m + 1) ≤ I a k b S (m + 1) := by
    rw [(LA T hT.1 hTl hST).2 (m + 1)]
    exact le_sup_left.trans (ArtinAllFields.EF.le_sat FA.prime |>.trans_eq (by rw [FA.one]))
  have leB : I (a + (k + 1)) k b T 1 ≤ I (a + (k + 1)) k b S 1 := by
    conv_rhs => rw [(LB T hT.1 hTl hST).2 1]
    exact le_sup_left.trans (ArtinAllFields.EF.le_sat (FB.one.symm ▸ FB.prime))
  have nB : πB (Φ J₀ᶜ) ≠ 0 := fun e => by
    have e := leB ((kerB _).1 e)
    rw [show Φ J₀ᶜ = frobSum ((uT O D.K k).T T) (k + 1) (G ∘ Fin.natAdd (k + 2)) from reindex G
      (by rw [Finset.card_compl, Fintype.card_fin, J₀c]; omega) _ (Fin.strictMono_natAdd _)
      (fun i => by simp [J₀, Fin.ext_iff]; omega), ← eq_zero_iff_mem, moved RB,
      show f ∘ Fin.natAdd (k + 2) = 1 from funext fun i => Fin.append_right .., frobSum_map] at e
    have : (I (a + (k + 1)) k b S 1).IsPrime := FB.one.symm ▸ FB.prime
    have atS : (RankInduction₂.blk D b).At (𝔜.pt (a + (k + 1)) k) := US.at_of_std ⟨fun _ _ _ => rfl, fun v hv => hv.elim⟩
    have : CharZero (𝕋 O D.K k ⧸ I (a + (k + 1)) k b S 1) := charZero_of_p (p := p) O (by
      rw [← map_natCast (Ideal.Quotient.mk _)]
      intro e
      have e := eq_zero_iff_mem.1 e
      rw [FB.one, Ideal.mem_comap, map_natCast] at e
      exact (US.p_mem atS).1 e)
    rw [frobSum_one, Function.comp_apply, Ideal.Quotient.eq.2 (RB (T_one (n := k) (S := S)))] at e
    obtain ⟨i, hi, e⟩ := Finset.prod_eq_zero_iff.1 e
    rw [map_add, map_natCast, map_one, sub_eq_zero] at e
    have e : k + 1 = i := by exact_mod_cast e
    have := Finset.mem_range.1 hi
    omega
  have hα : πA (αA J₀) = 0 := by
    simp only [Y, cond_true, map_mul] at sep0
    exact (mul_eq_zero.1 ((mul_eq_zero.1 sep0).resolve_right fun e => hβB (FBT.one ▸ (kerB βB).1 e))).resolve_right nB
  have hα' : αA J₀ * (uT O D.K k).w ^ m ∈ I a k b T (m + 1) := by
    rw [mul_comm]; exact (FAT.pow_mul m 1 _).2 ((kerA _).1 hα)
  have hΦ₀ : Φ J₀ ∈ I a k b T (m + 1) := FAT.cancel _ _ _ hβA (by simpa using add_mem (jA J₀ J₀b) hα')
  have := leA hΦ₀
  rw [show Φ J₀ = frobSum ((uT O D.K k).T T) (k + 2) (G ∘ Fin.castAdd (k + 1)) from reindex G J₀c _ (Fin.strictMono_castAdd _)
    (fun i => by simp [J₀]), ← eq_zero_iff_mem, moved RA, show f ∘ Fin.castAdd (k + 1) = g from funext fun i => Fin.append_left ..,
    eq_zero_iff_mem] at this
  exact this

theorem rels_le (H : LadderSegmentFamilies 𝔜 I) (h1 : ∀ m, Always A fun a n b S => rel₁ O D n S ≤ I a n b S m) :
    ∀ m, Always A fun a n b S => rels O D n S ≤ I a n b S m
  | 0 => fun _ _ _ h => (H.family h).mono fun _ F => le_top.trans_eq F.zero.symm
  | m + 1 => step H h1 m (rels_le H h1 m)

end ArtinAllFieldsProofs.RibbonRelationsTwist
