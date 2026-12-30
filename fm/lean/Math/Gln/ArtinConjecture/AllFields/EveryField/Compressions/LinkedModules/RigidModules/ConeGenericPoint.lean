import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Small
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Ends
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.Lo
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S : D.K.Lev}
  {𝔶 𝔰 𝔭 : Ideal (𝒰 O D.K n)} {C : Cut n} {Z Z' : Set ℕ}

theorem ideal_mono (𝔠 : Cond D.K) {wt : WildPrime D.K → ℕ → Option ℤ} (w : ∀ v i h, wt v i = some h → 𝔠.wt v i = some h) (z : ∀ j < n, j ∈ Z → j ∈ 𝔠.zero) :
    Cond.ideal O { 𝔠 with wt, zero := Z } (uS O D.K n).toLoc ≤ 𝔠.ideal O (uS O D.K n).toLoc := Ideal.span_mono fun _ h => by
  cases h with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h a b => exact .wt v g i h (w _ _ _ a) b
  | zero j h => exact .zero j (z _ j.2 h)
  | cut v g i k h => exact .cut v g i k h
  | half v g i k a b => exact .half v g i k a b
  | tie v g i k h => exact .tie v g i k h
  | modp a h k => exact .modp a h k

theorem zer_ideal_mono (z : ∀ j < n, j ∈ Z → j ∈ Z') : (zer D b Z).ideal O (uS O D.K n).toLoc ≤ (zer D b Z').ideal O (uS O D.K n).toLoc :=
  ideal_mono (zer D b Z') (fun _ _ _ => id) z
theorem all_mono (z : ∀ j < n, j ∈ Z → j ∈ Z') : (zer D b Z).all O n S ≤ (zer D b Z').all O n S := sup_le_sup_left (zer_ideal_mono z) _

theorem zer_shift_eq_zer_preimage : (zer D (c + b) Z).shift c = zer D b ((c + ·) ⁻¹' Z) := by
  simp only [Cond.shift, zer, RankInduction₂.blk, Cond.mk.injEq, Set.preimage_empty, and_true]
  funext v i
  classical
  exact if_congr (and_congr_right' (by omega)) (by congr 2; omega) rfl

theorem nice_zer_locus_of_unob (U : IsUnobstructed₃ 𝔶 S) (b Z) : Nice (Cond.locus {} 𝔶 S) ((zer D b Z).locus 𝔶 S) 𝔶 :=
  have a := U.at_of_std (std_zero_condition (b := b) Z)
  { U.nice a with ge := locus_mono (ideal_mono (zer D b Z) (wt := fun _ _ => none) (Z := ∅) nofun fun _ _ h => h.elim) le_rfl U U std_sheet.valid a }

theorem blk_le (U : IsUnobstructed₃ 𝔶 S) : (blk D b).locus 𝔶 S ≤ (zer D b Z).locus 𝔶 S :=
  locus_mono (zer_ideal_mono (Z := ∅) fun _ _ h => h.elim) le_rfl U U std_blk.valid (U.at_of_std (std_zero_condition Z))

theorem nice_foot (U : IsUnobstructed₃ 𝔶 S) (f : Foot b 𝔶 S 𝔰) (w : Purity₃.Btw ((zer D b Z).all O n S) 𝔭 𝔰) : Nice ((zer D b Z).locus 𝔶 S) 𝔭 𝔶 := by
  have a := U.at_of_std (std_zero_condition (b := b) Z)
  have sl {I 𝔭 : Ideal (𝒰 O D.K n)} (q : 𝔭.IsPrime) (l : I ≤ 𝔭) : sat I 𝔭 ≤ 𝔭 := Ideal.span_le.2 fun _ ⟨_, n, m⟩ => (q.mem_or_mem (l m)).resolve_left n
  have d : (zer D b Z).diag.all O n S ≤ 𝔰 := (sup_le_sup_left (ideal_mono (zer D b .univ).diag (fun _ _ _ => id) fun _ _ _ => trivial) _).trans f.ge
  have N : Nice ((zer D b Z).locus 𝔶 S) 𝔰 𝔶 :=
    { f.toNice with ge := (U.locus_le_diag a).trans (((U.regAt_diag a).sat_eq f.prime d f.le).ge.trans (sl f.prime d)) }
  refine ⟨w.prime, ?_, w.le.trans f.le, fun v _ _ h => (f.avoids v h).imp fun _ n m => n (w.le m)⟩
  rw [← U.sat_eq a N, ← (U.regAt_all a (U.nice_all a N)).sat_eq w.prime w.ge w.le]
  exact sl w.prime w.ge

theorem nice_sheet (U : IsUnobstructed₃ 𝔶 S) (N : Nice ((zer D b Z).locus 𝔶 S) 𝔭 𝔶) : Nice (Cond.locus {} 𝔶 S) 𝔭 𝔶 := { N with ge := (nice_zer_locus_of_unob U b Z).ge.trans N.ge }
theorem nice_blk (U : IsUnobstructed₃ 𝔶 S) (N : Nice ((zer D b Z).locus 𝔶 S) 𝔭 𝔶) : Nice ((blk D b).locus 𝔶 S) 𝔭 𝔶 := { N with ge := (blk_le U).trans N.ge }

theorem btw_summand (l : c + k ≤ n) (fits : b + 2 * D.b ≤ k) (w : Purity₃.Btw ((zer D (c + b) (outside D (c + b))).all O n S) 𝔭 𝔰) :
    Purity₃.Btw ((zer D b (outside D b)).all O k S) (summand 𝔭 c k) (summand 𝔰 c k) := by
  refine ⟨w.prime.comap _, .trans ?_ ((Cond.all_le_summand l fun j _ (h : _ ∨ _) => ?_).trans (Ideal.comap_mono w.ge)), Ideal.comap_mono w.le⟩
  · rw [zer_shift_eq_zer_preimage]; exact all_mono fun j _ (h : _ ∨ _) => show c + j < _ ∨ _ ≤ c + j by omega
  · show _ ∨ _; omega

theorem summand_cone (y : IsBase A 𝔶) (C : Cut n) (b) : ∀ᶠ S in high A, IsUnobstructed₃ 𝔶 S →
    summand ((zer D (C.c + b) {C.edge}).locus 𝔶 S) C.c C.k = (blk D b).locus (summand 𝔶 C.c C.k) S := by
  have key (j) : (j < n → j + 1 = C.c ∨ j = C.c + C.k → j = C.edge) ∧ (j < C.k → C.c + j ≠ C.edge) := by
    obtain ⟨k, k', _ | _, e⟩ := C <;> simp only [Cut.c, Cut.edge, cond] <;> omega
  filter_upwards [high_le (y.summand_locus (cut_le C).1)] with S h U
  rw [h (zer D _ {C.edge}) (U.at_of_std (std_zero_condition _)) rfl fun j => (key j).1, zer_shift_eq_zer_preimage]
  exact locus_congr ((zer_ideal_mono (Z' := ∅) fun j => (key j).2).antisymm (zer_ideal_mono fun _ _ h => h.elim))

theorem end_unique (y : IsBase A 𝔶) (e : C.k' = 0) (b) : ∀ᶠ S in high A, D.IsLevel A.set S → S.Large → IsUnobstructed₃ 𝔶 S →
    ∀ (K : Type) [Field K] (s : 𝒰 O D.K n →+* K) (g : C.𝕋₃ O D.K →+* K), RingHom.ker s = (zer D b {C.edge}).locus 𝔶 S →
      g.comp (C.in₀ O D.K).toRingHom = s.comp (data O D.K n).toRingHom → ends₃ O C S ≤ RingHom.ker g → g = s.comp (C.data₃ O D.K).toRingHom := by
  filter_upwards [seed_locus y b, ends_onto e y] with S sd on lv lg U K _ s g ks eq kg
  have cl := (sd S lv lg le_rfl).toClear
  obtain ⟨u, nu, h⟩ := on _ _ cl
  have ne : s (data O D.K n u) ≠ 0 := fun z => nu (cl.locus_le U (std_zero_condition _).valid ⟨cl.prime, cl.zero_condition_all_le _, le_rfl⟩ (ks.le z))
  ext r
  obtain ⟨a, m⟩ := h r
  have h₁ : g _ = 0 := kg m
  have h₂ : s (C.data₃ O D.K _) = 0 := ks.ge ((U.nice (U.at_of_std (std_zero_condition _))).ge (ends_le m))
  have e₁ (x) : g (C.in₀ O D.K x) = s (data O D.K n x) := RingHom.congr_fun eq x
  have e₂ (x) : C.data₃ O D.K (C.in₀ O D.K x) = data O D.K n x := AlgHom.congr_fun C.data₃_comp.1 x
  simp only [map_sub, map_mul, e₁, e₂] at h₁ h₂
  exact mul_left_cancel₀ ne (sub_left_inj.1 (h₁.trans h₂.symm))

end ArtinAllFields.EF.Rat.LinkedModules.Lo
