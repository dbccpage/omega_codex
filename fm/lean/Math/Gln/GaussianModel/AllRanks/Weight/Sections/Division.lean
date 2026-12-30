import Gln.GaussianModel.AllRanks.Weight.FatPoints.Defs
import Gln.GaussianModel.AllRanks.Weight.Image
import Gln.GaussianModel.AllRanks.Weight.Quotient
import Gln.GaussianModel.AllRanks.Weight.Points.Reduction
import Gln.GaussianModel.AllRanks.Weight.Sections.FewFunctions
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LoomisWhitney.GeneralSection

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Finset
open Maass (HaarGroup)

namespace Sections

section
variable {L : Lin} [Tensor L] [Complete L] {A A' B B' : L.Sub Unit} {Z : Set Site} {n : ℕ}

theorem exists_perm_pair (c : Z.Countable) (i : Indep A B) (j : Indep A' B') (o : On Zᶜ A ∧ On Zᶜ B) (o' : On Zᶜ A' ∧ On Zᶜ B')
    (a : ∃ g, perm g A = A') (b : ∃ g, perm g B = B') : ∃ k : Equiv.Perm Site, (∀ s ∈ Z, k s = s) ∧ perm k A = A' ∧ perm k B = B' := by
  obtain ⟨g, rfl⟩ := a
  obtain ⟨h, rfl⟩ := b
  obtain ⟨U, i⟩ := i
  obtain ⟨V, j⟩ := j
  obtain ⟨S, s, cs, os⟩ := On.exists_countable (On.inter (On.inter i.1 o.1) (on_perm.1 (On.inter j.1 o'.1)))
  obtain ⟨T, t, ct, ot⟩ := On.exists_countable (On.inter (On.inter i.2 o.2) (on_perm.1 (On.inter j.2 o'.2)))
  obtain ⟨f, p, q⟩ := Site.exists_glue₂ cs ct g h (Set.disjoint_left.2 fun _ m n => (t n).1.1 (s m).1.1)
    (Set.disjoint_left.2 fun _ ⟨_, m, e⟩ ⟨_, n, f⟩ => (t n).2.1 (f.trans e.symm ▸ (s m).2.1))
  obtain ⟨k, z, r⟩ := Site.exists_glue₂ c (cs.union ct) 1 f (Set.disjoint_right.2 fun _ m => m.elim (s · |>.1.2) (t · |>.1.2)) <| by
    simp only [Equiv.Perm.coe_one, Set.image_id, Set.disjoint_right, Set.forall_mem_image]
    exact fun x m => m.elim (fun m => p x m ▸ (s m).2.2) fun m => q x m ▸ (t m).2.2
  exact ⟨k, z, On.congr os fun x m => (r x (.inl m)).trans (p x m), On.congr ot fun x m => (r x (.inr m)).trans (q x m)⟩

theorem isJoin_conj (h : IsJoin B n A) (k : IsJoin B n A') : ∃ g, perm g A = A' := by
  induction h generalizing A' with
  | zero => cases k; exact ⟨1, by simp⟩
  | succ g _ i ih =>
    cases k with | succ f k j =>
    obtain ⟨r, -, p, q⟩ := exists_perm_pair Set.countable_empty i j (by simp) (by simp) (ih k) ⟨f * g⁻¹, by simp [perm_mul]⟩
    exact ⟨r, by simp [p, q]⟩

theorem isJoin_sup {R g} (d : Spaced R g) (o : On R B) (s : Finset ℕ) : IsJoin B #s (s.sup fun a => perm (g a) B) := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons a s n ih => rw [card_cons, sup_cons, sup_comm]; exact .succ _ ih (.finsetSup fun b m => d.copies.indep o o (ne_of_mem_of_not_mem m n))

end

variable {E : Type} [VField E] {G : HaarGroup} {F : FunField (lin E) G} {z : Laurent.Frame} {A B : F.K.Sub Unit} {S : Set Site}

theorem exists_idem_lift {Y : (lin (Res E)).Sub Unit} (c : S.Countable) (o : On Sᶜ Y) :
    ∃ e : 𝒪 E, e * e = e ∧ linPoint red (ran (e : E)) = Y ∧ Lies Sᶜ (e : E) := by
  obtain ⟨a, rfl⟩ := ran_surjective Y
  obtain ⟨b, h⟩ := OpField.regular a
  obtain ⟨e, r, i⟩ := exists_idem_red_eq (x := a * b) (by rw [← mul_assoc, h])
  have u : linPoint red (ran (e : E)) = ran a := by
    rw [linPoint_ran _ i, r]; exact (ran_mul_le ..).antisymm (by simpa only [h] using ran_mul_le (a * b) a)
  obtain ⟨g, f, l⟩ := (on_iff_lies.1 o).exists_copy c (Nominal.lies (e : E))
  refine ⟨g • e, by rw [← smul_mul', i], ?_, l⟩
  change linPoint red (ran (g • (e : E))) = _
  rw [← perm_ran, Point.map_perm, u]; exact f

theorem exc_linPoint_le_rksQuot {e : 𝒪 E} (i : e * e = e) (X) : exc (linPoint red (ran (e : E))) (linPoint red X) ≤ rksQuot 0 X (e : E) := by
  obtain ⟨p, h⟩ := exists_projAlong X
  obtain ⟨p, rfl⟩ : ∃ q : 𝒪 E, q = p := ⟨⟨p, h.int⟩, rfl⟩
  rw [h.rksQuot, linPoint_ran _ i]
  have l : ran (red (1 - p)) ≤ linPoint red X := ran_le_linPoint _ h.ker.le
  have m : ran (red e) ≤ ran (red (p * e)) ⊔ ran (red (1 - p)) := ran_le_sup.2 ⟨1, red e, by simp [sub_mul]⟩
  refine (excess_mono₃ m l).trans ((excess_sup_le₂ ..).trans ?_)
  rw [excess_self₃, add_zero]
  exact (excess_le_rk₂ ..).trans ((rk_ran _).trans (rank_red _)).le

theorem apart_iff_on : A ⫫ z ↔ On (Set.range z)ᶜ A := Laurent.apart_comm.trans (Laurent.Frame.apart_iff.trans FunField.on_iff_lies.symm)

variable (Ψ : F.FatPoint (.id E) z)

theorem ker_mono (a : On (Set.range z)ᶜ A) (b : On (Set.range z)ᶜ B) (l : A ≤ B) : Ψ.ker A ≤ Ψ.ker B := by
  obtain ⟨x, e⟩ := ran_surjective (Ψ.ker A)
  simpa [e] using Ψ.map_le (c := 1) (.of_fixed smul_one) (apart_iff_on.2 a) (apart_iff_on.2 b) (by simpa) e.le

theorem le_ker {X} (o : On (Set.range z)ᶜ X) (b : On (Set.range z)ᶜ B) (l : F.emb X ≤ B) : X ≤ Ψ.ker B := by
  obtain ⟨e, ⟨-, -, rfl⟩, a⟩ := exists_int_idem_apart (Laurent.Frame.apart_iff.2 (on_iff_lies.1 o)).symm
  simpa using Ψ.map_le (B := ⊤) (a := 1) a (by simp) (apart_iff_on.2 b) (by rwa [imageBy_top]) (by simp [Ψ.map_top])

theorem on_ker (c : S.Countable) (o : On S A) (a : On (Set.range z)ᶜ A) : On (Set.range z ∪ S) (Ψ.ker A) :=
  (on_iff ((Set.countable_range _).union c)).2 fun g f =>
    (Ψ.map_smul (Laurent.Frame.smul_eq_iff.2 fun n => f _ (.inl ⟨n, rfl⟩)) (apart_iff_on.2 a)).symm.trans
      (congrArg _ (On.fixed o fun s m => f s (.inr m)))

theorem ht_finsetSup_le (b : F.var.Subbundle₃ B) (g : ℕ → 𝔖) (s : Finset ℕ) :
    F.var.Subbundle₃ (s.sup fun a => perm (g a) B) ∧ F.var.ht (s.sup fun a => perm (g a) B) ≤ #s * F.var.ht B := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Class.bot _, by simpa using (ht_const (Class.bot _)).le⟩
  | cons a s n ih =>
    have c : F.var.Subbundle₃ (perm (g a) B) := by simpa
    rw [card_cons, sup_cons, Nat.cast_succ]
    exact ⟨Class.sup _ c ih.1, by linarith [F.var.ht_sup_inf c ih.1, F.var.ht_nonneg (Class.inf _ c ih.1), F.var.ht_perm (g a) B]⟩

theorem exists_letter (b : F.var.Subbundle₃ B) (t : B ≠ ⊤) {ε : ℝ} (p : 0 < ε) : ∃ j : ℕ, ∃ δ > 0, ∀ (z : Laurent.Frame) (Ψ : F.FatPoint (.id E) z) c R g,
    0 < c → Ψ.Near c δ → R.Countable → Spaced R g → On R B → (∀ a, Disjoint (Set.range z) (g a '' R)) → ∃ i < j + 1, ∃ e : 𝒪 E,
      e * e = e ∧ ‖(e : E)‖ = 1 - rk B ∧ Lies (Set.range z ∪ upTo g R (j + 1) \ g i '' R)ᶜ (e : E) ∧
        (1 - ε) * (1 - rk (Ψ.ker (join g B (j + 1)))) ≤ rksQuot 0 (Ψ.ker (join g B (j + 1))) (e : E) := by
  obtain ⟨σ, s, hall⟩ := SteinbergRankThree.Gauss.LoomisWhitneyProductFibre.exists_section (ε := ε / 4) (by positivity)
  obtain ⟨τ, q, l₁, l₂⟩ : ∃ τ > 0, τ ≤ σ / 2 ∧ τ ≤ ε / 4 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨j, few⟩ := ((Filter.tendsto_add_atTop_nat 1).eventually (exists_const_excess_join_le (fun _ _ => F.field) b t q)).exists
  have u := unit_pos t
  have h0 := F.var.ht_nonneg b
  refine ⟨j, τ * (1 - rk B) ^ (j + 1) / (1 + (j + 1) * F.var.ht B), by positivity, fun z Ψ c R g pos near r d ob off => ?_⟩
  have cz := Set.countable_range z
  have cu := countable_upTo (g := g) (n := j + 1) r
  have du : Disjoint (Set.range z) (upTo g R (j + 1)) := Set.disjoint_iUnion₂_right.2 fun a _ => off a
  have oj := on_join ob g (j + 1)
  have oz := On.compl oj du
  replace near {X} (x : F.var.Subbundle₃ X) (o : On (Set.range z)ᶜ X) (h : F.var.ht X ≤ (j + 1) * F.var.ht B) :
      |1 - rk (Ψ.ker X) - c * (1 - rk X)| ≤ τ * (c * (1 - rk B) ^ (j + 1)) := by
    grw [near X x (apart_iff_on.2 o), h]; exact le_of_eq (by field)
  obtain ⟨K, ok, share, corank⟩ : ∃ K, On (Set.range z)ᶜ K ∧ exc (F.emb K) (join g B (j + 1)) ≤ τ * (1 - rk B) ^ (j + 1) ∧
      1 - rk K ≤ ((1 + τ) * (1 - rk B)) ^ (j + 1) := by
    obtain ⟨K, k, e, l⟩ := few R g d ob
    obtain ⟨K, rfl⟩ := F.const_iff.1 k
    obtain ⟨f, (x : perm f _ = _), y⟩ := (FunField.on_iff_lies.1 oz).exists_copy cz (Nominal.lies K)
    exact ⟨perm f K, y, by rw [← x]; simpa using e, by simpa using l⟩
  obtain ⟨Q, cq, dq, oq⟩ := exists_on_union (Set.range z ∪ upTo g R (j + 1)) K
  obtain ⟨bj, hj⟩ : F.var.Subbundle₃ (join g B (j + 1)) ∧ F.var.ht (join g B (j + 1)) ≤ (j + 1) * F.var.ht B := by
    simpa [join] using ht_finsetSup_le b g (range (j + 1))
  have o₁ : On (Set.range z)ᶜ (join g B (j + 1) ⊔ F.emb K) := Class.sup _ oz (F.emb.on ok)
  have w : 0 < c * (1 - rk B) ^ (j + 1) := by positivity
  have r₁ : |1 - rk (Ψ.ker (join g B (j + 1) ⊔ F.emb K)) - c * (1 - rk B) ^ (j + 1)| ≤ 2 * τ * (c * (1 - rk B) ^ (j + 1)) := by
    have a := near (Class.sup _ bj (F.bundle_emb K)) o₁ ((ht_sup_const bj (F.const_emb K)).trans hj)
    have e := exc_nonneg (F.emb K) (join g B (j + 1))
    rw [exc, sup_comm, rk_join d ob] at e share
    rw [abs_le] at a ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_left share pos.le, mul_nonneg pos.le e, mul_pos q w]
  let x := linPoint (red (E := E))
  let S (i : Fin (j + 1)) := g i '' R ∪ {s ∈ Q | i = 0}
  have sub (i : Fin (j + 1)) : g i '' R ⊆ upTo g R (j + 1) := subset_upTo i.2
  have sq (i : Fin (j + 1)) : {s ∈ Q | i = 0} ⊆ Q := Set.sep_subset ..
  obtain ⟨i, Y, oy, ry, gen⟩ := hall (n := j + 1) (S := S) (U := Set.range z ∪ upTo g R (j + 1) ∪ Q) (K := x (Ψ.ker (join g B (j + 1) ⊔ F.emb K))) (K₀ := x K)
    (J := fun i => x (Ψ.ker (((range (j + 1)).erase i).sup fun a => perm (g a) B))) (r := 1 - rk B) (u := c * (1 - rk B) ^ j) j.succ_pos ((cz.union cu).union cq)
    (fun i => Set.union_subset_union ((sub i).trans Set.subset_union_right) (sq i))
    (fun i k n => by
      have := d (Fin.val_ne_of_ne n); have := sub i; have := sub k
      simp only [S, Set.disjoint_left] at *; grind)
    ⟨u, by simp⟩ (by positivity) (by rw [x.rk_eq, mul_assoc, ← pow_succ]; exact r₁.trans (by gcongr; linarith))
    (fun i => by
      have o : On (upTo g R (j + 1) \ g i '' R) (((range (j + 1)).erase i).sup fun a => perm (g a) B) := Class.finsetSup _ fun a m =>
        On.mono (On.image ob _) (Set.subset_sdiff.2 ⟨subset_upTo (mem_range.1 (mem_of_mem_erase m)), d (ne_of_mem_erase m)⟩)
      have o' := On.compl o (du.mono_right Set.sdiff_subset)
      have card : #((range (j + 1)).erase i) = j := by simp [card_erase_of_mem (mem_range.2 i.2)]
      obtain ⟨b', h⟩ := ht_finsetSup_le b g ((range (j + 1)).erase i)
      refine ⟨x.on (On.mono (on_ker Ψ (cu.mono Set.sdiff_subset) o o') ?_), x.mono (ker_mono Ψ o' o₁ (le_sup_of_le_left (sup_mono (erase_subset ..)))), ?_⟩
      · have := off i; clear * - this dq; simp only [S, Set.disjoint_left] at *; grind
      have a := near b' o' (by rw [card] at h; linarith)
      rw [rk_finsetSup_indep ((d.copies.indep ob ob).set_pairwise _), prod_eq_pow_card (b := 1 - rk B) (by simp), card, sub_sub_cancel] at a
      rw [x.rk_eq]
      exact a.trans (mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u.le (by simp) j.le_succ) pos.le) w.le s.le))
    (x.on (On.mono (On.inter ok oq) fun s ⟨m, n⟩ => by
      obtain (n | n) | n := n
      · exact (m n).elim
      · obtain ⟨a, l, n⟩ := Set.mem_iUnion₂.1 n; exact Set.mem_iUnion.2 ⟨⟨a, l⟩, .inl n⟩
      · exact Set.mem_iUnion.2 ⟨0, .inr ⟨n, rfl⟩⟩))
    (x.mono (le_ker Ψ ok o₁ le_sup_right)) (by rw [x.rk_eq]; exact corank.trans (by gcongr; linarith))
  obtain ⟨e, idem, rfl, l⟩ := exists_idem_lift (S := Set.range z ∪ upTo g R (j + 1) \ g i '' R) (cz.union (cu.mono Set.sdiff_subset))
    (On.mono oy (by have := off i; clear * - this dq; simp only [S, Set.disjoint_left] at *; grind))
  refine ⟨i, i.2, e, idem, by simpa using ry, l, le_trans ?_ ((excess_mono₃ le_rfl (x.mono (ker_mono Ψ oz o₁ le_sup_left))).trans (exc_linPoint_le_rksQuot idem _))⟩
  obtain big | small := le_total 1 ε
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 (rk_le_one _))).trans (exc_nonneg ..)
  have a := (abs_le.1 (near bj oz hj)).2
  rw [rk_join d ob, sub_sub_cancel] at a
  rw [mul_assoc, ← pow_succ] at gen
  rw [exc, x.rk_eq]
  linarith [(abs_le.1 r₁).1, mul_le_mul_of_nonneg_left a (sub_nonneg.2 small), mul_le_mul_of_nonneg_right l₂ w.le, mul_pos p (mul_pos q w)]

end Sections

open Sections in
theorem FunField.exists_division {E : Type} [VField E] {G : HaarGroup} {F : FunField (lin E) G} {B : F.K.Sub Unit} (b : F.var.Subbundle₃ B) (t : B ≠ ⊤) {ε : ℝ}
    (p : 0 < ε) : ∃ j : ℕ, ∃ δ > 0,
    ∀ (z : Laurent.Frame) (Ψ : F.FatPoint (.id E) z) (c : ℝ) (A : F.K.Sub Unit) (g : 𝔖), 0 < c → Ψ.Near c δ → IsJoin B j A → A ⫫ z → g • B ⫫ z → g • B ⫫ A →
      ∃ e : E, 0 ≤ v e ∧ e * e = e ∧ ‖e‖ = 1 - rk B ∧ e ⫫ z ∧ e ⫫ A ∧
        (1 - ε) * (1 - rk (Ψ.ker (A ⊔ g • B))) ≤ rksQuot 0 (Ψ.ker (A ⊔ g • B)) e := by
  obtain ⟨j, δ, q, main⟩ := exists_letter b t p
  refine ⟨j, δ, q, fun z Ψ c A f pos near a az bz ab => ?_⟩
  obtain ⟨R, r, ob⟩ := exists_on B
  obtain ⟨g, ⟨-, -, (d : Spaced R g)⟩, off⟩ := exists_copies ℕ Set.countable_empty r (Set.countable_range z) (Set.empty_disjoint R)
  obtain ⟨i, lt, e, idem, rank, l, h⟩ := main z Ψ c R g pos near r d ob off
  have m := mem_range.2 lt
  have u := isJoin_sup d ob ((range (j + 1)).erase i)
  rw [card_erase_of_mem m, card_range] at u
  rw [join, ← insert_erase m, sup_insert, sup_comm] at h
  have o : On (upTo g R (j + 1) \ g i '' R) (((range (j + 1)).erase i).sup fun a => perm (g a) B) := Class.finsetSup _ fun a m =>
    On.mono (On.image ob _) (Set.subset_sdiff.2 ⟨subset_upTo (mem_range.1 (mem_of_mem_erase m)), d (ne_of_mem_erase m)⟩)
  generalize ((range (j + 1)).erase i).sup (fun a => perm (g a) B) = X at u h o
  have ox : On (Set.range z)ᶜ X := On.compl o (Disjoint.mono_right Set.sdiff_subset (Set.disjoint_iUnion₂_right.2 fun a _ => off a))
  have oi := On.compl (On.image ob (g i)) (off i)
  obtain ⟨k, fix, rfl, e₂⟩ := exists_perm_pair (Set.countable_range z) (On.indep o (On.image ob (g i)) Set.disjoint_sdiff_left) (apart_iff_indep.1 ab.symm) ⟨ox, oi⟩
    ⟨apart_iff_on.1 az, apart_iff_on.1 bz⟩ (isJoin_conj u a) ⟨f * (g i)⁻¹, by simp [perm_mul, smul_eq_perm]⟩
  have kz : k • z = z := Laurent.Frame.smul_eq_iff.2 fun n => fix _ ⟨n, rfl⟩
  refine ⟨k • (e : E), (k • e).v_nonneg, by rw [← smul_mul']; exact congrArg (fun e : 𝒪 E => k • (e : E)) idem, by simpa using rank, ?_, ?_, ?_⟩
  · simpa only [kz] using (l.apart z.lies (disjoint_compl_left.mono_right Set.subset_union_left)).smul k
  · exact (l.apart (FunField.on_iff_lies.1 o) (disjoint_compl_left.mono_right Set.subset_union_right)).smul k
  · rw [← e₂, ← smul_eq_perm, ← smul_eq_perm, ← FunField.smul_sup, Ψ.map_smul kz (apart_iff_on.2 (Class.sup _ ox oi)), rksQuot_smul]
    exact le_trans (le_of_eq (congrArg (fun r => _ * (1 - r)) ((perm k).rk_eq _))) h

end Grand
