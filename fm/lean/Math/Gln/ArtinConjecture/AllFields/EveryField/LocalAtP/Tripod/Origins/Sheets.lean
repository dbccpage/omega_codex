import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Origins.RootGenerisation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.GoodPoints
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.TripodOrigins
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J J' : Type} [Fintype J] [Fintype J'] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)}
  {π : Equiv.Perm (Fin (n + 1))} {a : J}
variable {ω : Ideal (PlainUniversalRing O D J n)} {𝔅 : Bases O A} {𝔜 : Chain O A}

theorem IsOrigin₂.good (o : IsOrigin₂ A d ω) : ∀ᶠ S in far A, ∃ u ∉ ω.comap (toK O D J n), ∀ 𝔮 : Ideal _, 𝔮.IsPrime → plainSolutionIdeal O d D.K.G S ≤ 𝔮 → u ∉ 𝔮 → Good S d 𝔮 :=
  good_open o.ok o.overK.1 o.overK.2.1 (o.char_comap _) o.overK.2.2

theorem IsOrigin₂.regAt (o : IsOrigin₂ A d ω) : ∀ᶠ S in far A, ∀ Z π, (∀ b, .inr b ∈ Z → (uP O D J n).l b ∈ ω) →
    RegAt (fl O S d Z π) (ω.comap (toK O D J n)) ∧ ∀ q ∉ Z, parameters₂ (uP O D J n) q ∉ sat (fl O S d Z π) (ω.comap (toK O D J n)) := by
  filter_upwards [o.good, o.eventually_fl_le_comap_toK_of_mem, o.eventually_conditionSolutionIdeal_le, far_isLevel] with S ⟨u, n, g⟩ f l lev Z π z
  exact (g _ (o.prime.comap _) ((Std.plainSolutionIdeal_le_comap_toK ⟨o.ok, .inr rfl⟩).trans (Ideal.comap_mono (le_sup_left.trans l))) n).regAt o.ok lev.1 (f Z π z)

theorem cond_ideal_iff_flagged {R : Type} [CommRing R] [Algebra O R] {L : Loc D.K n R} (ce : ∀ v g, (L.c v g).e = 0) {Z : Set ℕ} :
    Cond.ideal O { zero := Z } L = ⊥ ↔ (∀ j : Fin n, j.1 ∈ Z → L.t j = 0) ∧ Flagged 1 L := by
  refine Ideal.span_eq_bot.trans ⟨fun z => ⟨fun j m => z _ (.zero j m), z _ .w, fun v g i k o => z _ (.tri v g i k o), fun v g i => sub_eq_zero.1 (z _ (.chr v g i))⟩,
    fun ⟨t, h⟩ r e => ?_⟩
  cases e with
  | w => exact h.w
  | tri v g i k o => exact h.tri v g i k o
  | chr | tors => simp [h.chr, ce]
  | wt _ _ _ _ h => cases h
  | zero j m => exact t j m
  | cut v g i k a => exact a.choose_spec.1.elim
  | _ => exact False.elim ‹_›

theorem fl_edges_le_iff_pall_le {I : Ideal (PlainUniversalRingEmpty O D k)} (q : I.IsPrime) {Z : Set ℕ} : fl O S 0 (edges Z) 1 ≤ I ↔ conditionSolutionIdeal O 0 D.K.G { zero := Z } S ≤ I := by
  by_cases l : plainSolutionIdeal O 0 D.K.G S ≤ I
  swap; · simp only [fl, conditionSolutionIdeal, sup_le_iff, l, false_and]
  obtain ⟨B, _, _, _, _, P, f, _, -, rfl⟩ := exists_is JetLifting.std_zero_G q l
  rw [fl_le_ker_iff, conditionSolutionIdeal, sup_le_iff, Lo.ideal_le_ker, edges, Set.forall_mem_image]
  exact and_congr_right' (cond_ideal_iff_flagged ((JetLifting.std_zero_G.plainSolutionIdeal_le f).1 l).c_e).symm

theorem exists_germ (ok : d.Ok) (r : RegAt (fl O S d Z π) ω) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (_ : IsDomain B) (P : Pl D J n B),
    IsSolutionKernel P (sat (fl O S d Z π) ω) ∧ IsPlainSolution d D.K.G B S P ∧ (∀ q ∈ Z, parameters₂ P q = 0) ∧ Flagged π P.toLoc := by
  obtain ⟨B, _, _, c, dom, P, h⟩ := exists_is (S := S) ⟨ok, .inl rfl⟩ r.isPrime_sat (le_trans (by simp only [fl, sup_assoc]; exact le_sup_left) (le_sat r.1))
  exact ⟨B, _, _, c, dom, P, h, (h.fl_le_iff_isPlainSolution ok).1 (le_sat r.1)⟩

variable (un : 𝔅.Under 𝔜)
include un

theorem chain_locus {x} (o : IsOrigin₂ A 0 x) (le : x ≤ 𝔅.pt 0 k) : ∀ᶠ S in far A, ∀ Z : Set ℕ,
    (Cond.locus { zero := Z } (𝔜.pt 0 k) S).comap (plainToLadder O D k) = sat (fl O S 0 (edges Z) 1) (x.comap (toK O D Empty k)) := by
  filter_upwards [o.regAt, o.eventually_conditionSolutionIdeal_le, Lo.eventually_far_un (𝔅.isBase 0 k), (𝔜.base 0 k).eventually_isUnobstructed, JetLifting.far_based] with S reg l U V b Z
  have c : Cond.ideal O { zero := Z } (uP O D Empty k).toLoc ≤ x := by
    obtain ⟨_, B, _, _, _, _, _, ⟨f, _, rfl, rfl⟩, s, g, -⟩ := o.pt
    exact (Lo.ideal_le_ker f).2 ((cond_ideal_iff_flagged s.c_e).2 ⟨fun j _ => congrFun g.t j, g.isFlaggedInOrder_of_diagonal 1⟩)
  have h := V.at_of_std (𝔠 := { zero := Z }) (b := k + 1) ⟨fun v i h => (if_neg (by omega)).symm, nofun⟩
  obtain ⟨N, li⟩ := JetLifting.nice_par U b V (un 0 k) (par_zero Z) (c.trans le)
  have dg := Lo.diag_le l c
  have q := (V.nice h).prime.comap (plainToLadder O D k)
  have ge := sat_le q ((fl_edges_le_iff_pall_le q).2 ((JetLifting.pall_le_comap_sup_ideal JetLifting.map_plainToLadder plainSolutionIdeal_plainToLadder).trans (Ideal.comap_mono (V.nice h).ge))) ((Ideal.comap_mono N.ge).trans
    (li.le.trans (Ideal.comap_mono ((U.locus_eq (par_zero Z) o.prime dg le o.avoids).trans_le (sat_le o.prime (Lo.pall_le_pall_diag.trans dg) le_rfl)))))
  have pr (Z) := (reg (edges Z) 1 nofun).1.isPrime_sat
  have pa (Z) := (fl_edges_le_iff_pall_le (pr Z)).1 (le_sat (o.prime.comap _))
  obtain ⟨q, e⟩ := b.prime (pr Z) ⟨_, sat_mono (by unfold fl; gcongr; simp [edges]) le_rfl, pr ∅, pa ∅, fun j => (reg (edges ∅) 1 nofun).2 (.inl j) (by simp [edges])⟩
  exact le_antisymm ((Ideal.comap_mono (sat_le q (JetLifting.all_le (pa Z)) ((JetLifting.lifts_le.2 ⟨JetLifting.flag_le.trans (V.nice h).ge, ge⟩).trans (V.locus_le_diag h)))).trans e.le) ge

theorem minimal (k : ℕ) : ∀ᶠ S in far A, ∀ Z : Set ℕ, (Cond.locus { zero := Z } (𝔜.pt 0 k) S).comap (plainToLadder O D k) ∈ (fl O S 0 (edges Z) 1).minimalPrimes := by
  obtain ⟨T, U, lev, -⟩ := ((Lo.eventually_far_un (𝔅.isBase 0 k)).and far_isLevel).exists
  obtain ⟨x, h⟩ : ∃ x, IsLocus (𝔅.pt 0 k) (dC D) T x := ⟨_, U.isLocus (par_zero _).diag (le_sup_right.trans (core_le.trans U.core))⟩
  have o : IsOrigin₂ A 0 x := ⟨isAssociativeExponents_zero, h.min.1.1, h.p_mem.1, ⟨⟨T, lev⟩, h.min.1.2⟩, h.avoids, _, _, 𝔅.isBase 0 k, h.le⟩
  filter_upwards [o.regAt, chain_locus un o h.le] with S reg e Z
  have r := (reg (edges Z) 1 nofun).1
  rw [e]
  exact ⟨⟨r.isPrime_sat, le_sat r.1⟩, fun _ a b => sat_le a.1 a.2 (b.trans (sat_le r.1 r.le le_rfl))⟩

theorem disc_locus {ω} (o : IsOrigin₂ A (disc k) ω) (le : ω ≤ 𝔅.root 0 k) : ∀ᶠ S in far A, ∀ Z : Set ℕ, (Cond.locus { zero := Z } (𝔜.pt 0 k) S).comap (plainToLadder O D k) ≤
    (sat (fl O S (disc k) (Sum.inl '' {j | j.1 ∈ Z}) 1) (ω.comap (toK O D Unit k))).comap (ch O D k) := by
  obtain ⟨𝔯, lr, b, -, -, eq⟩ := 𝔅.of_root 0 k
  obtain ⟨𝔭, o', l, l'⟩ : ∃ 𝔭, IsOrigin₂ A (disc k) 𝔭 ∧ 𝔭 ≤ ω ∧ 𝔭 ≤ 𝔯 := by
    obtain ⟨T, ⟨sm, l⟩, c, lev, -⟩ := (((Lo.far_smooth disc_ok (𝔅.isRoot 0 k)).and o.eventually_conditionSolutionIdeal_le).and ((b.level.elim (Lo.far_core disc_ok)).and far_isLevel)).exists
    have l' := sat_le o.prime l le
    exact ⟨_, ⟨disc_ok, ((smoothAt_dloc_pall sm (l.trans le)).regAt' isRegularLocalRing_quotient_dloc).isPrime_sat, fun m => o.char (l' m), ⟨⟨T, lev⟩, le_sat sm.prime⟩,
      fun v _ _ ne => (o.avoids v ne).imp fun _ => mt (l' ·), _, _, 𝔅.isRoot 0 k, l'.trans le⟩, l', sat_le b.prime (core_le.trans c) lr⟩
  obtain ⟨T, B, _, _, _, _, P, h, s, g, -⟩ := o'.pt
  have le : 𝔭.comap (ch O D k) ≤ 𝔅.pt 0 k := (Ideal.comap_mono l').trans eq.le
  filter_upwards [o.regAt, o'.eventually_fl_le_comap_toK_of_mem, chain_locus un ⟨isAssociativeExponents_zero, h.ch.prime, o'.char_comap _, ⟨T, (h.ch.pall_le_iff_isPl_and_dg isAssociativeExponents_zero).2 ⟨h.isPl_toChain s, g.toChain disc_ok⟩⟩,
    h.ch.avoids.2 (h.avoids.1 o'.avoids), _, _, 𝔅.isBase 0 k, le⟩ le] with S reg f e Z
  obtain ⟨C, _, _, _, _, P', h', s', z, fg⟩ := exists_germ disc_ok (reg (Sum.inl '' {j | j.1 ∈ Z}) 1 (by simp)).1
  rw [e, ← h.toK.ch.unique h.ch.toK (toK_push disc_ok.scale_one ..)]
  exact sat_le h'.ch.prime ((h'.ch.fl_le_iff_isPlainSolution isAssociativeExponents_zero).2 ⟨h'.isPl_toChain s', Set.forall_mem_image.2 fun j m => z (.inl j) ⟨j, m, rfl⟩,
    flagged_push_toLoc (e := id) fg strictMono_id (fun i j => ∏ a, P'.l a ^ disc k a i j) (by simp [disc])⟩)
    (Ideal.comap_mono (sat_le h.toK.prime (f _ _ (by simp)) (Ideal.comap_mono l)))

theorem locus_le (o : IsOrigin d 𝔅.toRoots a ω) : ∀ᶠ S in far A,
    ∀ (k) (e : Fin (k + 1) → _) (Q Z) (π : Equiv.Perm _) (Z' : Set ℕ), IsFigure d Q Z e → StrictMono (π.symm ∘ e) → .inr a ∉ Q → .inr a ∉ Z →
      (∀ j : Fin k, j.1 ∈ Z' → ∃ q ∈ Q, q ∈ Z ∧ 0 < ex d q (e j.castSucc) (e j.succ) + ex d q (e j.succ) (e j.castSucc)) →
      (Cond.locus { zero := Z' } (𝔜.pt 0 k) S).comap (plainToLadder O D k) ≤ (sat (fl O S d Z π) (ω.comap (toK O D J n))).comap (figureAlgHom O D d Q e) := by
  filter_upwards [(org o).regAt, germ_le o, eventually_all.2 fun k : Fin (n + 1) => eventually_all.2 fun e : Fin (k + 1) ↪ Fin (n + 1) =>
    disc_locus un (org_summ_of_isOrigin o e.injective) (summ_le_root o.lt e.injective o.le)] with S reg le dl k e Q Z π Z' fg mo hQ hZ t
  obtain ⟨B, _, _, _, _, P, h, s, z, f⟩ := exists_germ o.ok (reg Z π fun b _ => o.l b).1
  have h' := h.dMap fg a
  rw [comap_figureAlgHom fg o.disc hQ]
  refine (dl ⟨k, Nat.lt_succ_of_le (le_of_inj fg.inj)⟩ ⟨e, fg.inj⟩ Z').trans (Ideal.comap_mono (sat_le h'.prime ((h'.fl_le_iff_isPlainSolution disc_ok).2
    ⟨isPl_unscaledFigure fg o.disc hQ hZ s (o.ok.units h.mem) z (.inl rfl), Set.forall_mem_image.2 fun j m => ?_,
      flagged_push_toLoc f mo (fun i j => mon d Qᶜ _ (e i) (e j)) fun _ => mon_self o.ok _⟩) (le π fg)))
  obtain ⟨q, a, b, c⟩ := t j m
  have := dvd_figureParam (τ := parameters₂ P) a c
  rwa [z q b, zero_dvd_iff] at this

end ArtinAllFields.EF.LocalAtP.TripodSolutions.TripodOrigins
