import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Branch
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisRibbon
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisDerivations
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing LocalRingUniversalProperty
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {m k b : ℕ}
namespace Branches₂

section
variable {R U : Type} [CommRing R] [CommRing U] {J 𝔮 𝔡 : Ideal R} {Y : Ideal U} {w r : R} {I : ℕ → Ideal R} {G : ℕ → Ideal U} {a b a₁ b₁ a₂ b₂ : U}

theorem frac_trans (q : Y.IsPrime) (hb : b ∉ Y) (h : a * b₁ - a₁ * b ∈ Y) (k : a * b₂ - a₂ * b ∈ Y) : a₁ * b₂ - a₂ * b₁ ∈ Y :=
  (q.mem_or_mem (of_eq (sub_mem (Y.mul_mem_left b₁ k) (Y.mul_mem_left b₂ h)))).resolve_left hb
theorem symm (h : a - b ∈ Y) : b - a ∈ Y := sub_mem_comm_iff.1 h

theorem cross {Φ} (q : Y.IsPrime) (h : IsRat Y Φ) (h₁ : Φ a₁ b₁) (h₂ : Φ a₂ b₂) : a₁ * b₂ - a₂ * b₁ ∈ Y :=
  have ⟨_, _, hb, e⟩ := h; frac_trans q hb (symm ((e _ _).1 h₁)) (symm ((e _ _).1 h₂))

theorem sat_le_comap (g : IsRibbon a G Y) (f : R →+* U) (l : J ≤ (G m).comap f) (e : Y.comap f ≤ 𝔮) : sat J 𝔮 ≤ (G m).comap f :=
  Ideal.span_le.2 fun r ⟨u, hu, h⟩ => g.cancel m (f r) (f u) (fun k => hu (e k)) (by rw [← map_mul]; exact l h)

theorem jetOn {f : R →+* U} (h : IsRibbon w I (Y.comap f)) (hr : r ∈ I m) {a b} (j : Jet w I m r a b) : JetOn w I f Y m r (f a) (f b) :=
  fun _ _ k => by simpa using cross h.prime (h.isRat_jet hr) j k

theorem isRat_jetOn {f : R →+* U} (q : Y.IsPrime) (h : IsRibbon w I (Y.comap f)) (hr : r ∈ I m) : IsRat Y (JetOn w I f Y m r) :=
  have ⟨a, b, hb, j⟩ := h.defAt_jet hr h.flat h.prime
  ⟨f a, f b, hb, fun _ _ => ⟨fun k => k _ _ j, fun k _ _ j' => frac_trans q hb (symm k) (jetOn h hr j _ _ j')⟩⟩

theorem err_congr {f : R →+* U} {r'} (h : Err w I f G m r a b) (i : r - r' ∈ I (m + 1)) (g : f (r - r') ∈ G (m + 1)) : Err w I f G m r' a b := fun u s k => by
  have := h u s (of_eq (add_mem k (Ideal.mul_mem_left _ u i)))
  simp only [Jet, map_sub, map_mul] at this g ⊢
  exact of_eq (sub_mem this (Ideal.mul_mem_left _ (b * f u) g))

theorem eq_of_codim (j : J.IsPrime) (d : 𝔡.IsPrime) (q : 𝔮.IsPrime) (lt : J < 𝔡) (le : 𝔡 ≤ 𝔮) (c : codim J 𝔮 ≤ 1) : 𝔡 = 𝔮 := by
  have key {P Q : Ideal R} (_ : P.IsPrime) (_ : Q.IsPrime) (l : J ≤ P) (lt : P < Q) (n : ℕ) (h : codim J Q ≤ n) : codim J P < n := by
    have := Ideal.isPrime_map_quotientMk_of_isPrime (l.trans lt.le)
    exact Ideal.height_le_iff.1 h _ (Ideal.isPrime_map_quotientMk_of_isPrime l) <| lt_of_le_not_ge (Ideal.map_mono lt.le) fun k =>
      lt.not_ge fun x hx => (Ideal.mem_quotient_iff_mem l).1 (k (Ideal.mem_map_of_mem _ hx))
  refine le.eq_of_not_lt fun h => ?_
  simpa using key j d le_rfl lt 0 (ENat.lt_one_iff_eq_zero.1 (key d q lt.le h 1 c)).le
end

variable (O) in
theorem f_eq (S : D.K.Lev) (v : WildPrime D.K) (g : Dec v.1) : ∃ u, (Mark.tame u 0 0).IsConjugateAtLevel S g ∧
    ∀ n, (uT O D.K n).f S v g = (Mark.tame u 0 0).tr (uT O D.K n) - (Mark.wild v g).tr (uT O D.K n) := by
  have h : ∃ u, (Mark.tame u 0 0).IsConjugateAtLevel S g := (exists_mark S g ∅).imp fun _ => And.right
  exact ⟨h.choose, h.choose_spec, fun n => by rw [Dat.f, Dat.T, dif_pos h]; rfl⟩

theorem swapHecke_relation (v g) : swapParameters O D n ((uT O D.K n).f S v g) = (uT O D.K n).f S v g := by
  obtain ⟨u, -, e⟩ := f_eq O S v g
  simp only [e, map_sub, swapHecke_trace]

theorem f_add (C : Cut n) (v g) :
    C.in₀ O _ ((uT O _ _).f S v g) - C.in₁ O _ ((uT O _ _).f S v g) - C.in₂ O _ ((uT O _ _).f S v g) ∈ C.prod (O := O) (F := D.K) ⊥ ⊥ := by
  obtain ⟨u, -, e⟩ := f_eq O S v g
  simp only [e, map_sub]
  exact of_eq (sub_mem (C.tr_add (O := O) (.tame u 0 0)) (C.tr_add (.wild v g)))

theorem f_level (l : S ≤ T) (v g) : (uT O D.K n).f T v g - (uT O D.K n).f S v g ∈ rel₁ O D n S := by
  obtain ⟨u, h, e⟩ := f_eq O T v g
  rw [e]
  exact of_eq (symm (T_sub_tr (O := O) (n := n) (S := S) (μ := .tame u 0 0) trivial (h.imp fun _ h => EisensteinLadder.pKer_anti (S := S) (S' := T) le_rfl l h))) (sub_sub_sub_cancel_right ..)

theorem f_all (𝔠 : Cond D.K) (h : b + 2 * D.b ≤ n) (v : DistinguishedWildPrimes D) (g) : data O _ n ((uT O _ n).f S v g) ∈ 𝔠.all O n S := by
  refine (Submodule.sub_mem_iff_left _ (Ideal.mem_sup_right ?_)).1 (blockTriangularIdeal_le_all 𝔠 (data_f h v g))
  have d {k} (t : Fin k → 𝒰 O D.K n) (y i) : toMat t y i i = y i i := by
    rw [toMat, Matrix.of_apply, Gal.wt, Finset.prod_eq_one fun j _ => if_neg (by omega), one_mul]
  rw [show blockMap O D n b ((uB O D).f v g) = ((uB O D).map (blockMap O D n b)).f v g by simp [Blk.f, Matrix.trace], map_blockMap h, Blk.f, Matrix.trace,
    ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ => of_eq (Cond.Eqn.chr v.1 g (sh b i)).mem ?_
  simp only [Loc.block]
  split_ifs <;> simp [d]

theorem prod_mono (C : Cut n) {I I' : Ideal (𝕋 O D.K C.k)} {J J'} (h : I ≤ I') (k : J ≤ J') : C.prod I J ≤ C.prod I' J' :=
  sup_le_sup_right (sup_le_sup (Ideal.map_mono h) (Ideal.map_mono k)) _

variable {𝔠 𝔠' : Cond D.K} {𝔶 : Ideal (𝒰 O D.K n)}

theorem std_blk (b) : (blk D b).Std n b := ⟨fun _ _ _ => rfl, nofun⟩
theorem std_edgeDivisor (b j) : (edgeDivisor D b j).Std n b := ⟨fun _ _ _ => rfl, nofun⟩
theorem std_split (b j) : (split D b j).Std n b := ⟨fun _ _ _ => rfl, nofun⟩
theorem std_sheet : ({} : Cond D.K).Std n (n + 1) := ⟨fun _ i h => (if_neg (by omega)).symm, nofun⟩
theorem std_tied (h : b + 2 * D.b ≤ k ∨ k < b) : (tied D b).Std (k + k + 1) b := ⟨fun _ _ _ => rfl, fun _ m => ⟨m, ⟨k, by omega⟩, id, by omega⟩⟩
theorem std_tied₀ (h : b + 2 * D.b ≤ k ∨ k < b) : (tied₀ D b k).Std (k + k + 1) b := ⟨fun _ _ _ => rfl, (std_tied h).tie⟩

theorem nice (U : IsUnobstructed₃ 𝔶 S) (s : 𝔠.Std n b) : Nice (𝔠.all O n S) (𝔠.locus 𝔶 S) 𝔶 := U.nice (U.at_of_std s)

theorem ideal_le {𝔮 : Ideal (𝒰 O D.K n)} (s : 𝔠.Std n b) (s' : 𝔠'.Std n b) (z : ∀ j : Fin n, j.1 ∈ 𝔠.zero → (uS O D.K n).t j ∈ 𝔮) (c : ∀ v, 𝔠.cut v = ∅)
    (t : 𝔠.tie ⊆ 𝔠'.tie) (h0 : ¬ 𝔠.modp) (l : 𝔠'.ideal O (uS O D.K n).toLoc ≤ 𝔮) : 𝔠.ideal O (uS O D.K n).toLoc ≤ 𝔮 := by
  refine Ideal.span_le.2 fun r (h : 𝔠.Eqn O _ r) => ?_
  induction h with
  | w => exact l (Cond.Eqn.mem .w)
  | tri v g i k h => exact l (Cond.Eqn.mem (.tri v g i k h))
  | chr v g i => exact l (Cond.Eqn.mem (.chr v g i))
  | tors v g j h => exact l (Cond.Eqn.mem (.tors v g j h))
  | wt v g i h e k => exact l (Cond.Eqn.mem (.wt v g i h (by rw [s'.wt v i i.is_le, ← s.wt v i i.is_le, e]) k))
  | zero j h => exact z j h
  | cut v g i k h => simp [c, Across] at h
  | half v g i k h a => exact l (Cond.Eqn.mem (.half v g i k (t h) a))
  | tie v g i k h => exact l (Cond.Eqn.mem (.tie v g i k (t h)))
  | modp a h => exact (h0 h).elim

theorem nice_le (U : IsUnobstructed₃ 𝔶 S) (s : 𝔠.Std n b) (s' : 𝔠'.Std n b) (z : 𝔠.zero ⊆ 𝔠'.zero) (c : ∀ v, 𝔠.cut v = ∅) (t : 𝔠.tie ⊆ 𝔠'.tie) (h0 : ¬ 𝔠.modp) :
    Nice (𝔠.locus 𝔶 S) (𝔠'.locus 𝔶 S) 𝔶 :=
  { nice U s' with ge := locus_mono (ideal_le s s' (fun j h => Cond.Eqn.mem (.zero j (z h))) c t h0 le_rfl) le_rfl U U s.valid (U.at_of_std s') }

theorem nice_blk (U : IsUnobstructed₃ 𝔶 S) (s : 𝔠.Std n b) : Nice ((blk D b).locus 𝔶 S) (𝔠.locus 𝔶 S) 𝔶 := nice_le U (std_blk b) s nofun (fun _ => rfl) nofun id

theorem flat_at {V} (hV : IsLocal V (ordinaryBlockComponent O D)) (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (s : 𝔠.Std n b) (c : ∀ v, 𝔠.cut v = ∅) (h0 : ¬ 𝔠.modp)
    {j} (z : 𝔠.zero = {j}) (o : b + 2 * D.b ≤ j ∨ j < b) : FlatAt (uS O _ n).w (galois V 𝔶 b S) (𝔠.locus 𝔶 S) :=
  (hV.flat_galois U h (nice_blk U s) (mt (U.p_mem (U.at_of_std s)).1 h0) (fun i _ _ => by rw [U.t_mem (U.at_of_std s), z, Set.mem_singleton_iff]; omega)
    (U.comap_blockMap h s h0 (by simp [c])).le).1

theorem hartogs {𝔶 z : Ideal (𝒰 O D.K (k + k + 1))} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ k ∨ k < b) (e : (tied₀ D b k).locus 𝔶 S = z) {Φ}
    (r : IsRat ((blk D b).locus 𝔶 S) Φ) (H : InCodimOne ((blk D b).locus 𝔶 S) z fun 𝔮 => (∀ j, (uS O _ _).t j ∉ 𝔮) → DefAt Φ 𝔮) {x y α β}
    (hy : y ∉ (edgeDivisor D b k).locus 𝔶 S) (φ : Φ x y) (v : x * β - α * y ∈ (edgeDivisor D b k).locus 𝔶 S) : ∃ x, ∃ y ∉ z, Φ x y ∧ x * β - α * y ∈ z := by
  subst e
  have Y := nice U (std_blk b)
  have d := nice_blk U (std_edgeDivisor b k)
  have Z := nice_le U (std_edgeDivisor b k) (std_tied₀ h) subset_rfl (fun _ => rfl) nofun id
  obtain ⟨x', y', hy', φ'⟩ := (U.regAt (U.at_of_std (std_blk b)) (nice_blk U (std_tied₀ h))).hartogs Y.prime r fun 𝔮 q l l' c => by
    by_cases! t : ∀ j, (uS O D.K (k + k + 1)).t j ∉ 𝔮
    · exact H 𝔮 q l l' c t
    obtain ⟨j, t⟩ := t
    have e : j.1 = k := (U.t_mem (U.at_of_std (std_tied₀ h)) j).1 (l' t)
    rw [← eq_of_codim Y.prime d.prime q (lt_of_le_not_ge d.ge fun l => (U.t_mem (U.at_of_std (std_blk b)) j).1 (l ((U.t_mem (U.at_of_std (std_edgeDivisor b k)) j).2 e))) ?_ c]
    · exact ⟨x, y, hy, φ⟩
    have := sup_le_iff.1 (Y.ge.trans l)
    rw [← U.sat_eq (U.at_of_std (std_edgeDivisor b k)) Z]
    exact sat_le q (sup_le this.1 (ideal_le (std_edgeDivisor b k) (std_blk b) (fun i (h : i.1 = k) => Fin.ext (e.trans h.symm) ▸ t) (fun _ => rfl) nofun id this.2)) l'
  exact ⟨x', y', hy', φ', Z.ge (frac_trans d.prime hy (d.ge (cross Y.prime r φ φ')) v)⟩

theorem tied_eq' {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (h : b + 2 * D.b ≤ k) : (tied₀ D (k + 1 + b) k).locus 𝔶 S = (tied₀ D b k).locus 𝔶 S := by
  simpa only [show (k + k + 1) / 2 = k by omega] using (tied_eq (𝔶 := 𝔶) (S := S) (j := k) (b := b) ⟨k, by omega⟩ (by omega)).2

theorem finish {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ k) {x y x' y' α β α' β'} (hy : y ∉ (tied₀ D b k).locus 𝔶 S)
    (hy' : y' ∉ (tied₀ D b k).locus 𝔶 S) (v : x * β - α * y ∈ (tied₀ D b k).locus 𝔶 S) (v' : x' * β' - α' * y' ∈ (tied₀ D b k).locus 𝔶 S)
    (e : x * y' - x' * y ∈ (tied D b).locus 𝔶 S) : α * β' - α' * β ∈ (tied₀ D b k).locus 𝔶 S :=
  have N := nice_le U (std_tied (.inl h)) (std_tied₀ (.inl h)) nofun (fun _ => rfl) subset_rfl id
  frac_trans N.prime hy' (frac_trans N.prime hy (N.ge e) v) v'

theorem isSegment_half_cut {a} (h : IsSeg D a k b) (s) : IsSeg D a (k + k + 1) ((Cut.half k s).c + b) ∧ IsSeg D (a + (Cut.half k s).c) k b ∧
    (Cut.half k s).c + b ∈ [b, k + 1 + b] ∧ ((Cut.half k s).c + b + 2 * D.b ≤ k ∨ k < (Cut.half k s).c + b) ∧ (Cut.half k s).edge = k := by
  have c : (Cut.half k s).c = 0 ∨ (Cut.half k s).c = k + 1 := by cases s <;> simp [Cut.c]
  have d : D.N ∣ (Cut.half k s).c := by obtain c | c := c <;> simp [c, h.len]
  have := h.le
  exact ⟨⟨h.start, (h.len.add h.len).trans (dvd_of_eq (by omega)), d.add h.block, by omega⟩, ⟨h.start.add d, h.len, h.block, h.le⟩, by simpa using c, by omega, by cases s <;> rfl⟩

theorem tied_half {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (h : b + 2 * D.b ≤ k) (s) : (tied₀ D ((Cut.half k s).c + b) k).locus 𝔶 S = (tied₀ D b k).locus 𝔶 S := by
  cases s
  exacts [tied_eq' h, by simp [Cut.c]]
end Branches₂
end ArtinAllFields.EF.RankInduction₂
