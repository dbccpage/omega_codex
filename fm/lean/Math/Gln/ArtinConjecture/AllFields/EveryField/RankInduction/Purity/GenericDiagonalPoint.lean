import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Small
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.DivisorCodimension
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.DiagonalTwists
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S T : D.K.Lev}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 O D.K n)} {C : Cut n}

theorem ClearPoints.clear_of_codim (U : IsUnobstructed₃ 𝔶 S) (B : Btw ((zeroSetCondition D b .univ).diag.all O n S) 𝔰 𝔶) (co : codim ((zeroSetCondition D b .univ).diag.all O n S) 𝔰 ≤ 1) (sep : Sep b 𝔰) : Clear b 𝔶 S 𝔰 := by
  refine ⟨B, sep, fun v I J s i no => not_not.1 fun ne => ?_⟩
  obtain ⟨ν, μ, g, h, mg, mh, e₁, e₂, e₃⟩ := ClearPoints.exists_pair v
  have k (ν) := ClearPoints.exists_twist (𝔠 := zeroSetCondition D b .univ) U B (v := v) ν {i} (fun j (e : j = i) n => (n (by rw [e]; exact no)).elim) False.elim (Set.mem_singleton i) (fun _ _ => id) ne
  obtain ⟨d, hd, a⟩ := k ν
  obtain ⟨d', hd', a'⟩ := k μ
  have ok : (zeroSetCondition D b .univ).At 𝔶 := U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
  have r := (U.regAt_diag ok).mono B.1 B.2 B.3
  have := ClearPoints.tan_line (O := O) r co hd hd' (s.2 g mg) (s.2 h mh) ((a g).2 e₁) ((a h).1 e₃)
  exact (a' h).2 e₂ this

theorem ClearPoints.clear_over (U : IsUnobstructed₃ 𝔶 S) {z x} (B : Btw ((zer D b .univ).diag.all O n S) z 𝔶) (hp : (p : 𝒰 O D.K n) ∈ z) (sep : Sep b z)
    (w : Btw ((zer D b .univ).diag.all O n S) x z) (co : codim ((zer D b .univ).diag.all O n S) x ≤ 1) : ∃ 𝔰, Clear b 𝔶 S 𝔰 ∧ x ≤ 𝔰 := by
  have r := (U.regAt_diag (U.at_of_std (std_zero_condition (b := b) .univ))).mono B.1 B.2 B.3
  have l : (zer D b .univ).diag.all O n S ≤ (zeroSetCondition D b .univ).diag.all O n S := by
    apply ClearPoints.all_mono; exacts [fun _ _ _ => id, fun _ => id, le_rfl, subset_rfl, fun _ => trivial]
  have l' : (zeroSetCondition D b .univ).diag.all O n S ≤ z := ClearPoints.modp_le (𝔠 := (zer D b .univ).diag) B.1 B.2 hp
  obtain ⟨𝔰, w, m, c⟩ := exists_codim_one r l l' w co
  exact ⟨𝔰, ClearPoints.clear_of_codim U ⟨w.1, w.2, w.3.trans B.3⟩ c fun v I J a s => sep v I J a ⟨s.1, fun g m => w.3 (s.2 g m)⟩, m⟩

theorem Foot.exists_clear (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) : ∃ S', D.IsLevel A.set S' ∧ ∀ᶠ T in far A, ∀ 𝔣 Z x, Foot b 𝔶 S 𝔣 →
    Btw ((zer D b Z).all O n T) x 𝔣 → codim ((zer D b Z).all O n T) x ≤ 1 → ∃ 𝔰, Clear b 𝔶 S' 𝔰 ∧ x ≤ 𝔰 := by
  obtain ⟨S', le, ⟨lv, -⟩, U⟩ := ((far_ge hS).and (far_isLevel.and y.eventually_isUnobstructed)).exists
  refine ⟨S', lv, ?_⟩
  filter_upwards [far_ge lv, y.eventually_isUnobstructed] with T le' U' 𝔣 Z x f w co
  have l₁ : (zer D b Z).all O n T ≤ (zer D b .univ).diag.all O n S' :=
    sup_le_sup (sols_anti le') (ClearPoints.ideal_mono (fun _ _ _ => id) (fun _ _ => trivial) (fun _ _ _ => trivial) subset_rfl id)
  have l₂ : (zer D b .univ).diag.all O n S' ≤ 𝔣 := sup_le ((sols_anti le).trans (le_sup_left.trans f.ge)) (le_sup_right.trans f.ge)
  obtain ⟨x₁, w₁, m₁, c₁⟩ := exists_codim_one (U'.regAt_all (U'.at_of_std (std_zero_condition (b := b) Z)) ⟨f.prime, l₁.trans l₂, f.le, f.avoids⟩) l₁ l₂ w co
  obtain ⟨z, wz, hp, sep⟩ := f.sep
  obtain ⟨𝔰, cl, m₂⟩ := ClearPoints.clear_over U (b := b) (z := z) (x := x₁) ⟨wz.1, l₂.trans wz.2, wz.3⟩ hp sep ⟨w₁.1, w₁.2, w₁.3.trans wz.2⟩ c₁
  exact ⟨𝔰, cl, m₁.trans m₂⟩

theorem tied_foot (𝔜 : Chain O A) (a : ℕ) (h : b + 2 * D.b ≤ k) {b'} (hb : b' ∈ [b, k + 1 + b]) :
    ∃ S 𝔣, D.IsLevel A.set S ∧ Foot b' (𝔜.pt a (k + k + 1)) S 𝔣 ∧ ∀ᶠ T in far A, ∃ 𝔷, Btw ((zer D b' (outside D b')).all O _ T) 𝔷 𝔣 ∧
      (p : 𝒰 O D.K _) ∉ 𝔷 ∧ (tied₀ D b k).locus (𝔜.pt a _) T ≤ 𝔷 ∧ summand 𝔷 b' (2 * D.b) = (blk D 0).locus (𝔜.pt (a + b') _) T := by
  obtain ⟨c, hc, rfl⟩ : ∃ c, (c = 0 ∨ c = k + 1) ∧ b' = c + b := by simpa using hb
  have H := has_pt 𝔜 a (k + k + 1)
  generalize 𝔜.pt a (k + k + 1) = 𝔶 at H ⊢
  have y := H.base
  let 𝔠 (Z K) : Cond D.K := { blk D (c + b) with tie := DistinguishedWildPrimes D, zero := Z, cut := fun _ => K }
  have std (Z K) : (𝔠 Z K).Std (k + k + 1) (c + b) := ⟨fun _ _ _ => rfl, fun v m => ⟨m, ⟨k, by omega⟩, id, by omega⟩⟩
  have wt {v i} (n : (blk D (c + b)).wt v i ≠ none) : c ≤ i ∧ i ≤ c + k := by
    obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 n
    have := (FlaggedLoci.blk_wt.1 e).1.2; omega
  obtain ⟨S, ⟨lv, -⟩, U⟩ := (far_isLevel.and y.eventually_isUnobstructed).exists
  have at₀ := U.at_of_std (std .univ .univ)
  have N := U.nice at₀
  have un (Z K S) : Cond.all O (k + k + 1) { 𝔠 Z K with tie := ∅ } S ≤ (𝔠 Z K).all O _ S := ClearPoints.all_mono (fun _ _ _ => id) (fun _ => id) le_rfl (Set.empty_subset _) id
  refine ⟨S, _, lv, ⟨⟨N.1, (un .univ .univ S).trans N.2, N.3, N.4⟩, ?_⟩, ?_⟩
  · obtain ⟨z, B, hp, tan⟩ := ClearPoints.exists_reduction U at₀
    refine ⟨z, ⟨B.1, (U.locus_le_diag at₀).trans (sat_le B.1 B.2 B.3), B.3⟩, hp, fun v I J w s => Finset.ext fun i => not_not.1 fun ne => ?_⟩
    have := wt (w i (by rw [Finset.mem_union]; clear * - ne; tauto))
    obtain ⟨ν, x, e⟩ := FlaggedLoci.exists_unram v.1
    obtain ⟨d, hd, a⟩ := ClearPoints.exists_twist U B ν {j | j.1 % (k + 1) = i.1 % (k + 1)} (fun _ _ _ => x) (fun _ j => Eq.congr_left (by
      change ((k + k + 1) / 2 + 1 + j.1) % (k + k + 1 + 1) % _ = _
      rw [Nat.mod_mod_of_dvd _ ⟨2, by omega⟩, show (k + k + 1) / 2 = k by omega, Nat.add_mod_left])) rfl
      (fun j m e => Fin.ext (Nat.ModEq.eq_of_abs_lt e (by have := wt (w j m); rw [abs_lt]; omega))) ne
    exact (a _).2 e (tan d hd _ (s.2 _ trivial))
  have l : c + k ≤ k + k + 1 := by omega
  have H' := (H.summand l).summand h
  filter_upwards [far_ge lv, y.eventually_isUnobstructed, ClearPoints.tied_summand y hc, (y.summand l).summand_locus h, H'.akin.locus_eq H'.base (𝔜.base _ _)] with T le U' e₁ e₂ e₃
  have at₁ := U'.at_of_std (std (outside D (c + b)) ∅)
  have N' := U'.nice at₁
  have ko : k < c + b ∨ c + b + 2 * D.b ≤ k := by omega
  refine ⟨_, ⟨N'.1, (un _ ∅ T).trans N'.2, locus_mono ?_ le U U' at₁.1 at₀⟩, (U'.p_mem at₁).1, ?_, ?_⟩
  · exact ClearPoints.ideal_mono (fun _ _ _ => id) (fun _ _ => trivial) (fun _ _ _ => trivial) subset_rfl id
  · refine le_trans ?_ (locus_mono (𝔠 := tied₀ D (c + b) k) ?_ le_rfl U' U' (std {k} ∅).valid at₁)
    · obtain e | e := hc
      · rw [e, zero_add]
      · rw [show c = (k + k + 1) / 2 + 1 by omega]; exact (tied_eq ⟨k, by omega⟩ (by omega)).2.ge
    · exact ClearPoints.ideal_mono (fun _ _ _ => id) (fun j (e : j.1 = k) => by rw [e]; exact ko) le_rfl subset_rfl id
  have eq (K) (e : ∀ i j, i ∈ K → j ∈ K) : (((𝔠 (outside D (c + b)) K).shift c).shift b).all O (2 * D.b) T = Cond.all O _ { blk D 0 with cut := fun _ => K } T := by
    have w (v i) : (blk D (c + b)).wt v (c + (b + i)) = (blk D 0).wt v i := (ClearPoints.blk_shift v _).trans (ClearPoints.blk_shift (b := 0) v i)
    exact le_antisymm (ClearPoints.all_mono (fun v i _ => (w v i).symm.trans) (fun j (m : c + (b + j.1) < c + b ∨ c + b + 2 * D.b ≤ c + (b + j.1)) => by omega) (fun _ _ => e _ _) subset_rfl id)
      (ClearPoints.all_mono (fun v i _ => (w v i).trans) nofun (fun _ _ => e _ _) subset_rfl id)
  rw [← summand_summand l h fun j m => (U'.t_mem at₁ j).2 m, e₁ _ at₁ ko (fun _ => rfl) fun _ _ => wt,
    e₂ _ (ArtinAllFieldsProofs.DualNumberSmoothLocus.at_shift at₁ l (fun j _ (m : _ ∨ _) => show j < c + b ∨ c + b + 2 * D.b ≤ j by omega) (N'.2.trans N'.3)) rfl
      fun j _ (m : _ ∨ _) => show c + j < c + b ∨ c + b + 2 * D.b ≤ c + j by omega, ← add_assoc a, ← e₃ (blk D 0) 0 std_blk]
  exact congrArg₂ (fun I J => sat I (sat J _)) (eq ∅ fun _ _ => id) (eq .univ fun _ _ => id)

end ArtinAllFields.EF.RankInduction₂.Purity₃
