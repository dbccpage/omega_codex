import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.RelatedWords

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Orders Pair

variable {G A B : Type} {V : Values} {γ η : ℝ} {c C : NNReal} {T T' : Set (FreeRing G)}

theorem Setup.exists_repeats_at (pos : 0 < (c : ℝ)) (C : NNReal) (k n : ℕ) : ∃ E : NNReal, ∀ ⦃K Φ : Type⦄ [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] ⦃Λ : Degrees K Φ⦄
    ⦃L : Layout G A B⦄ ⦃σ : Setup Λ L⦄ ⦃R : Rule A B⦄ ⦃P : Lat Λ⦄ ⦃T⦄ ⦃η δ : ℝ⦄, R.Bounded C → L.arrows (.range' k n) ⊆ T → E * η ≤ δ →
    σ.Simple R η c C (k + n) P → (∀ m ∈ Set.Iio (k + n), ∀ ⦃Z⦄ (z : (P.move (σ.J m)).Between Z), σ.Simple R η c C (k + n) z.quot) →
      R.Repeats δ c L.levels k n (R.len (P.ops σ.tame σ.arrow)) (P.ops σ.tame σ.arrow).type (P.ops (σ.rings (.Ico k (k + n))).tame (σ.restrictedSymbolValue (.Ico k (k + n)) T)) := by
  choose E peels using Rule.exists_peels pos (2 * C)
  refine ⟨(Finset.range n).sup fun j => c ^ j * (2 + 2 * c) + 4 * ((E j + E (j + 1)) * (((k + n : ℕ) + 1) * (1 + C + c) * (3 * (1 + C + c)))), fun K Φ _ _ _ _ Λ L σ R P T η δ b arr le p q j lt => ?_⟩
  have z := p.frame.nonneg
  let s := Finset.Ico k (k + n)
  let X := (σ.wild_zero (P := P)).cube
  have f : X.Fits _ _ c C R := σ.wild_zero.fits b p q
  have here : k + j < k + n := by omega
  have mem : k + j ∈ s := by simpa [s]
  have sub : (L.levels (Λ := Φ)).arrows (.range' k n) ⊆ .op '' T := fun _ ⟨m, i, a, e⟩ => ⟨_, arr ⟨m, i, a, rfl⟩, e⟩
  have near {j} (l : k + j ≤ k + n) {T} (sub) := (X.whole l rfl).near (X.whole (k.le_add_right n) rfl) (S := L.levels.plain (k + j)) (R := R) (l := []) (r := c ^ j) (T := T)
    (η := E j * (((k + n : ℕ) + 1) * (1 + C + c) * (3 * (1 + C + c) * η))) X.valid_sum X.valid_sum f.tower.arrows (fun _ => rfl) (fun _ _ => rfl) sub
    (by positivity) (by positivity) (peels j k f.tower.bound l f.peels)
  grw [← Finset.le_sup (Finset.mem_range.2 lt)] at le
  push_cast at le
  have nonneg (j) : 0 ≤ E j * ((k + n + 1) * (1 + C + c) * (3 * (1 + C + c) * η)) := by positivity
  refine ⟨?_, fun U Z e => ?_⟩
  · have := (near (j := j + 1) here (Set.empty_subset _)).len
    rw [σ.ops_tame_eq, R.type_mask (X.valid_word s) (subset_trans (by rintro _ ⟨m, i, h⟩; exact ⟨m, by grind, h⟩) sub), System.subst_image, map_one]
    rw [Rule.type, Pi.smul_apply, Ops.type_one, smul_eq_mul, pow_succ] at this
    push_cast at this
    change _ * (P.pair (σ.rings _).tame).space.len ≤ _ at this
    linarith [mul_le_mul_of_nonneg_left p.le (pow_pos pos j).le, nonneg j, show 0 ≤ c ^ j * η by positivity, mul_le_mul_of_nonneg_left
      (abs_le.1 ((p.tight (.Ico (k + (j + 1)) (k + n)) (by simp +contextual [Finset.subset_iff])).close (σ.rings _).tame).len).1 (mul_pos (pow_pos pos j) pos).le]
  replace near := near here.le (Set.subset_inter (f.peels.arrows _ here) (f.tower.arrows _))
  obtain ⟨⟨_, W, -, w⟩, _, Y, y⟩ := And.intro (R.exists_word (X.valid_word s) (.range' k j)) ((X.word (.Ico (k + j) (k + n))).exists_scale (pow_pos pos j).le)
  rw [Rule.type, ← y.type, ← w] at near
  replace near : Near .univ _ (Y.comap (L.levels.arr (k + j))).type (W.comap (L.levels.arr (k + j))).type :=
    ⟨near.onto.comap _ fun a => ⟨_, List.mem_singleton_self _, a, rfl⟩, by simpa only [Ops.type_one] using near.len⟩
  have same : Z.type = (1 : ℝ) • (W.mask (.op '' T)).type := funext fun p => by
    rw [one_smul, e, σ.ops_tame_eq, R.type_mask (X.valid_word s) (subset_trans (by rintro _ ⟨m, i, h⟩; exact ⟨m, by grind, h⟩) sub), W.type_mask, w]
  rw [Ops.type_comap_smul same, one_smul, show (W.mask (.op '' T)).comap (L.levels.arr (k + j)) = W.comap (L.levels.arr (k + j)) from
    congrArg (Ops.mk _) (funext fun a => Set.indicator_of_mem (sub ⟨_, by simpa, a, rfl⟩) _)]
  rw [Ops.type_comap_smul y.type] at near
  have i : k + j ∈ Finset.Ico (k + j) (k + n) := by simpa
  obtain ⟨x, x'⟩ := p.near (by simp +contextual [Finset.subset_iff]) i (q _ here (Lat.between_lo _))
  have first := Ops.IsHom.near (X := (P.move (σ.J (k + j))).ops σ.tame σ.arrow) (Y := (X.word (.Ico (k + j) (k + n))).comap (L.levels.arr (k + j))) (S := .univ)
    (fun a t v => (σ.pair_hom i a t v).trans (congrArg ((X.pair (.Ico (k + j) (k + n))).act · _) (by simp [X, Cube.op, lt, Wild.cube, L.not_wild]))) x x'
  have move := P.type_move (J := σ.J (k + j)) (x := σ.arrow) (w := 0) σ.tame Set.countable_empty nofun (by simp) (by simpa using fun a => P.mem_ring σ.tame (σ.acts a))
    (by simpa only [Pi.zero_apply, add_zero] using fun a => (P.move _).mem_ring σ.tame (σ.acts a))
  simp only [Pi.zero_apply, add_zero] at move
  rw [move]
  refine ((first.smul (pow_pos pos j).le).trans near).weaken (le_trans ?_ le)
  push_cast; linarith [nonneg (j + 1), show 0 ≤ c ^ j * c * η by positivity]

end FormsAsCovers.Summit.Far.Words
