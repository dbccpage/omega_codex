import Gln.GaussianModel.FormsAsCovers.GenericFibre.Descent.FunctorOnHeart

noncomputable section
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent FormsAsCovers.Shear ZeroObject
open FormsAsCovers.Labels (Twists)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {J : Type} {β c L : ℝ} {size : ℝ → ℕ} {W : Twists σ J β size} {A B A' B' X : D} {ν : D → ℝ}

theorem exists_mixed : IsExt A X B → IsExt A' X B' → ∃ Y, IsExt A B' Y ∧ IsExt A' B Y := fun ⟨f, g, t⟩ ⟨f', g', t'⟩ =>
  ⟨_, ext_cone (f ≫ g'), (ext_cone (f' ≫ g)).iso₃ (cross t t').some⟩

theorem exists_nine (s : Splits σ A X B) (s' : Splits σ A' X B') : ∃ K I I' Q, Splits σ K A I ∧ Splits σ I' B Q ∧ Splits σ K A' I' ∧ Splits σ I B' Q := by
  obtain ⟨Y, t, t'⟩ := exists_mixed s.1 s'.1
  have c := σ.cuts (-(π / 2)) Y
  obtain ⟨⟨I, p, q⟩, I', p', q'⟩ := And.intro (t.assoc' c.1) (t'.assoc' c.1)
  exact ⟨_, I, I', _, ⟨p.inv, c.2.shift _, q.above₁ s'.3 c.3⟩, ⟨q', p'.below₂ s'.2 c.2.mono, c.3⟩, ⟨p'.inv, c.2.shift _, q'.above₁ s.3 c.3⟩,
    q, p.below₂ s.2 c.2.mono, c.3⟩

theorem exists_of_heart (add : IsAdditive fun X : σ.Heart (-(π / 2)) => ν X.obj) (le : ∀ {X}, InHeart σ X → |ν X| ≤ L * σ.mass X) :
    ∃ t, IsTest σ t L ∧ ∀ {X}, InHeart σ X → t X = ν X := by
  let H := Hall.cohomology σ.toSlicing (-(π / 2))
  let := Functor.ShiftSequence.tautological H ℤ
  have zero {a b X} (h : σ.Between a b X) {j : ℤ} (l : b + π / 2 ≤ j * π ∨ j * π ≤ a - π / 2) : IsZero (H.obj (X⟦j⟧)) :=
    .of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ <| l.elim (fun _ => isZero_hi.2 ((h.2.shift j).lo _))
      fun _ => isZero_hi.2 (.zero (isZero_lo.2 (h.1.shift j)))
  have fin (X) {f : ℤ → ℝ} (h : ∀ j : ℤ, IsZero (H.obj (X⟦j⟧)) → f j = 0) : f.support.Finite := by
    obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (σ.exists_above X) (σ.exists_below X)
    refine (finite_Icc ⌈(a - π / 2) / π⌉ ⌊(b + π / 2) / π⌋).subset fun j n => ?_
    have := mt (fun l => h j (zero ⟨p, q⟩ l)) n
    rw [mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ pi_pos, le_div_iff₀ pi_pos]; grind
  have tri : TriAdditive fun X : D => altSum fun j => ν (H.obj (X⟦j⟧)).obj := by
    rintro A X B ⟨f, g, d, m⟩
    have x := fin X (f := fun j => ν (image ((H.shift j).map f)).obj) fun j z => add.of_isZero (IsZero.of_mono (image.ι ((H.shift j).map f)) z)
    have y := fin B (f := fun j => ν (image ((H.shift j).map g)).obj) fun j z => add.of_isZero (IsZero.of_mono (image.ι ((H.shift j).map g)) z)
    have z := fin B (f := fun j => ν (image (H.homologySequenceδ (.mk f g d) j (j + 1) rfl)).obj) fun j z =>
      add.of_isZero (IsZero.of_epi (factorThruImage (H.homologySequenceδ (.mk f g d) j (j + 1) rfl)) z)
    have a := (congrArg altSum (funext fun j => add.of_exact (H.homologySequence_exact₁ _ m j _ rfl))).trans
      (altSum_add z (x.preimage (add_left_injective 1).injOn))
    have b := (congrArg altSum (funext fun j => add.of_exact (H.homologySequence_exact₂ _ m j))).trans (altSum_add x y)
    have c := (congrArg altSum (funext fun j => add.of_exact (H.homologySequence_exact₃ _ m j _ rfl))).trans (altSum_add y z)
    have k {a b c x y z : ℝ} (p : (-1) ^ (1 : ℤ) * a = z + (-1) ^ (1 : ℤ) * x) (q : b = x + y) (r : c = y + z) : b = a + c := by simp at p; linarith
    exact k ((altSum_shift (fun j => ν (H.obj (A⟦j⟧)).obj) 1).symm.trans (a.trans (congrArg _
      (altSum_shift (fun j => ν (image ((H.shift j).map f)).obj) 1)))) b c
  have eq {X} (h : InHeart σ X) : (altSum fun j => ν (H.obj (X⟦j⟧)).obj) = ν X := by
    rw [altSum_eq_sum (s := {0}) fun j n => add.of_isZero (zero h ?_), Finset.sum_singleton, zpow_zero, one_mul]
    · have k : σ.Between (-(π / 2)) (-(π / 2) + π) (X⟦(0 : ℤ)⟧) := h.shift 0
      exact add.congr (X := H.obj (X⟦(0 : ℤ)⟧)) (Y := ⟨X, h.mono⟩) (ObjectProperty.isoMk _ ((k.1.lo _).hiIso ≪≫ k.2.loIso ≪≫ (shiftFunctorZero D ℤ).app X))
    have : (1 : ℝ) ≤ j ∨ (j : ℝ) ≤ -1 := mod_cast (by grind : 1 ≤ j ∨ j ≤ -1)
    exact this.imp (fun _ => by nlinarith [pi_pos]) fun _ => by nlinarith [pi_pos]
  refine ⟨_, ⟨tri, ?_⟩, eq⟩
  suffices ∀ t : D → ℝ, TriAdditive t → (∀ {X}, InHeart σ X → t X = ν X) → ∀ X, |t X| ≤ L * σ.mass X from this _ tri eq
  intro t tri eq
  have cut (θ A X B) (c : σ.Cuts θ A X B) (a : |t A| ≤ L * σ.mass A) (b : |t B| ≤ L * σ.mass B) : |t X| ≤ L * σ.mass X := by
    rw [tri c.1, σ.mass_cuts c, mul_add]; exact (abs_add_le ..).trans (add_le_add a b)
  have shift {X : D} (j : ℤ) (h : InHeart σ (X⟦j⟧)) : |t X| ≤ L * σ.mass X := by
    obtain e | e := Int.units_eq_one_or j.negOnePow <;> simpa [← eq h, tri.shift, e] using le h
  refine σ.thin_induction pi_pos (fun θ X h => ?_) cut
  obtain ⟨j, ⟨_, _⟩, -⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos θ (-(π / 2))
  rw [zsmul_eq_mul] at *
  exact cut _ _ _ _ (σ.cuts (π / 2 + j * π) X) (shift j ((h.1.between_lo _).shift j)) (shift (j + 1) ((h.2.between_hi _).shift _))

theorem regular_ext (t : IsExt A X B) (a : W.Regular A) (b : W.Regular B) : W.Regular X :=
  ⟨t.below₂ a.1 b.1, (t.map (W.T W.last)).above₂ a.2 b.2⟩

variable (W) in
def Covered (m : ℝ) (X : D) : Prop := ∃ K P, IsExt K P X ∧ W.Regular K ∧ W.Regular P ∧ σ.mass P ≤ m

theorem regular_zero : W.Regular 0 := ⟨.zero (isZero_zero D), .zero (Functor.map_isZero _ (isZero_zero D))⟩

variable (back : ∀ X, σ.mass X ≤ c * σ.mass ((W.T W.last).obj X))
include back

theorem covered_low (h : σ.Between (-(π / 2)) (-(π / 2) + 1) X) : Covered W (size 1 * (c * σ.mass X)) X := by
  have := pi_gt_three
  obtain ⟨E, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := W.T W.last) X
  have low := W.below_of_twist (h.2.of_iso e.symm)
  obtain ⟨s, -, gen⟩ := W.gen W.last one_pos
  have sum (I : Finset (Fin (size 1))) : ∃ (P : D) (p : P ⟶ X), W.Regular P ∧ σ.mass P ≤ I.card * (c * σ.mass X) ∧
      ∀ {Q} (q : X ⟶ Q), p ≫ q = 0 → ∀ i ∈ I, (s i).app E ≫ e.hom ≫ q = 0 := by
    induction I using Finset.cons_induction with
    | empty => exact ⟨0, 0, regular_zero, by simp [σ.mass_zero (isZero_zero D)], by simp⟩
    | cons i I _ k =>
      obtain ⟨P, p, r, m, k⟩ := k
      refine ⟨E ⊞ P, biprod.desc ((W.unit.app E).inv ≫ (s i).app E ≫ e.hom) p, regular_ext (.biprod ..) ⟨low.mono, h.1.of_iso e.symm⟩ r, ?_,
        fun q z => Finset.forall_mem_cons .. |>.2 ⟨zero_of_epi_comp (W.unit.app E).inv (by simpa using biprod.inl ≫= z), k q (by simpa using biprod.inr ≫= z)⟩⟩
      rw [σ.mass_biprod, Finset.card_cons]; push_cast; linarith [σ.mass_iso e ▸ back E]
  obtain ⟨P, p, r, m, k⟩ := sum .univ
  have l : σ.below (-(π / 2)) (cone p) := σ.below_iff.2 fun Q a q => (tri_cone p).cancel_right ((r.1.shift (θ := -(π / 2)) 1).perp a) <| by
    simpa using gen (e.hom ≫ toCone p ≫ q) low.mono a fun i => k _ (by simp [(tri_cone p).zero_assoc]) i (by simp)
  exact ⟨_, P, (ext_cone p).inv, r.sub (ext_cone p).inv (l.shift _) h.1, r, by simpa using m⟩

theorem exists_extension (hc : 0 ≤ c) (hL : 0 ≤ L) (add : ∀ {A X B}, IsExt A X B → W.Regular A → W.Regular B → ν X = ν A + ν B)
    (le : ∀ {X}, W.Regular X → |ν X| ≤ L * σ.mass X) :
    ∃ t, IsTest σ t (L * (2 * size 1 * c + 3) * (c / β)) ∧ ∀ {X}, W.Regular X → t X = ν X := by
  have schanuel {K P K' P' X} (t : IsExt K P X) (t' : IsExt K' P' X) (k : W.Regular K) (p : W.Regular P) (k' : W.Regular K') (p' : W.Regular P') :
      ν P - ν K = ν P' - ν K' := by
    obtain ⟨Y, u, v⟩ := exists_mixed t.rot t'.rot
    have a := add (u.inv.inv.iso₁ (shiftShiftNeg _ (1 : ℤ))) k' p
    have b := add (v.inv.inv.iso₁ (shiftShiftNeg _ (1 : ℤ))) k p'
    linarith
  obtain ⟨μ, first⟩ : ∃ μ : D → ℝ, ∀ X {K P}, IsExt K P X → W.Regular K → W.Regular P → μ X = ν P - ν K := by
    refine Classical.skolem (p := fun X v => ∀ {K P}, IsExt K P X → W.Regular K → W.Regular P → v = ν P - ν K) |>.1 fun X => ?_
    by_cases h : ∃ m, Covered W m X
    · obtain ⟨_, _, _, t, k, p, -⟩ := h; exact ⟨_, fun t' => schanuel t t' k p⟩
    exact ⟨0, fun t k p => (h ⟨_, _, _, t, k, p, le_rfl⟩).elim⟩
  let Cov X := ∃ m, Covered W m X
  have parts {A X B} (s : Splits σ A X B) : Cov X → Cov A ∧ Cov B ∧ μ X = μ A + μ B := fun ⟨_, K, P, t, k, p, _⟩ => by
    obtain ⟨Y, u, v⟩ := t.assoc' s.1
    have y := p.sub v (u.below₂ k.1 s.2) s.3
    exact ⟨⟨_, _, _, u, k, y, le_rfl⟩, ⟨_, _, _, v, y, p, le_rfl⟩, by linarith [first _ t k p, first _ u k y, first _ v y p]⟩
  have bound {m X} : Covered W m X → |μ X| ≤ L * (2 * m + σ.mass X) := fun ⟨K, P, t, k, p, l⟩ => by
    have := σ.isNorm.le_add t.inv
    rw [σ.mass_shift] at this
    rw [first _ t k p]; linear_combination abs_sub (ν P) (ν K) + le k + le p + L * this + 2 * L * l
  have two (X) (h : InHeart σ X) : ∃ A B, Splits σ A X B ∧ Cov A ∧ Cov B ∧ |μ A + μ B| ≤ L * (2 * size 1 * c + 3) * (c / β) * σ.mass X := by
    have := pi_gt_three
    obtain ⟨A, B, _, _, t, a, b⟩ := W.exists_cut (-(π / 2)) X
    have s : Splits σ A X B := ⟨t.isExt, (W.below_of_twist a).mono, W.above_of_twist b⟩
    have x := covered_low back ⟨(s.left h.1).1, W.below_of_twist a⟩
    have y : Covered W _ B := ⟨0, B, .zero_id (isZero_zero D) B, regular_zero, ⟨(s.right h.2).2, b⟩, le_rfl⟩
    have m : σ.mass A + σ.mass B ≤ c / β * σ.mass X := by
      linear_combination back A + back B - c * σ.mass_cuts ⟨t.isExt.map (W.T W.last), a, b⟩ + c * (le_div_iff₀' W.small.1).2 (W.mass_twist W.last X)
    refine ⟨A, B, s, ⟨_, x⟩, ⟨_, y⟩, ?_⟩
    linear_combination abs_add_le (μ A) (μ B) + bound x + bound y + L * (2 * size 1 * c + 3) * m + L * (2 * size 1 * c) * σ.mass_nonneg B +
      2 * L * σ.mass_nonneg A
  choose! A B s a b m using two
  have second {X A' B'} (h : InHeart σ X) (s' : Splits σ A' X B') (a' : Cov A') (b' : Cov B') : μ (A X) + μ (B X) = μ A' + μ B' := by
    obtain ⟨_, _, _, _, p, q, p', q'⟩ := exists_nine (s X h) s'
    linarith [(parts p (a X h)).2.2, (parts q (b X h)).2.2, (parts p' a').2.2, (parts q' b').2.2]
  obtain ⟨t, test, eq⟩ := exists_of_heart (σ := σ) (ν := fun X => μ (A X) + μ (B X)) (fun S e => by
    have h (X : σ.Heart (-(π / 2))) : InHeart σ X.obj := Between.mono X.2
    obtain ⟨_, _, _, _, p, q, p', q'⟩ := exists_nine (s _ (h S.X₂)) ⟨(Heart.shortExact_iff.1 e).isExt, (h _).2, (h _).1⟩
    obtain ⟨⟨k, i, x⟩, i', j, y⟩ := And.intro (parts p (a _ (h _))) (parts q (b _ (h _)))
    dsimp only; linarith [second (h _) p' k i', second (h _) q' i j]) (m _)
  refine ⟨t, test, fun {X} r => ?_⟩
  have z := IsExt.zero_id (isZero_zero D)
  rw [eq r.heart, second r.heart (.bot r.heart.1) ⟨_, _, _, z 0, regular_zero, regular_zero, le_rfl⟩ ⟨_, _, _, z X, regular_zero, r, le_rfl⟩,
    first _ (z 0) regular_zero regular_zero, first _ (z X) regular_zero r]
  linarith [add (z X) regular_zero r]

end FormsAsCovers.GenericFibreTheory.Test
