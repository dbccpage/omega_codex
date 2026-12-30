import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.Sheaf
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ProjectiveSpace
import Gln.GaussianModel.Ramanujan.Module.Free.FiniteResolution

noncomputable section
namespace GaussianCohomology.Cx
open CategoryTheory Limits Function Filter RamanujanBound RamanujanBound.Variety Cut Set
open scoped ENNReal

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {E F G : Cx X R}
  {L M N : X.Rep R} {K : CochainComplex (X.Rep R) ℤ} {b t t' : ℕ} {j n : ℤ} {a h : X.G}

theorem fromCover_comp (f : E.hl a n ≠ ∞) (g : E ⟶ G) : E.fromCover f ≫ g = 0 ↔ hrank g a n = 0 := by
  have := (space_H f).2
  rw [hrank_eq_zero_iff, ← (unit_bijective (E.cover n a) G n).1.eq_iff]
  simp only [Functor.map_comp, Functor.map_zero, comp_zero]
  rw [← Category.assoc]; erw [Derived.unit_fromCover]
  have e (x : X.A) v := congrArg ((H X R n).map g).hom (((H X R n).obj E).fromFree_tmul (g := a) .id x v)
  refine ⟨fun z => LinearMap.ext fun v => Variety.Rep.Part.ext ?_, fun z => Variety.Rep.hom_ext fun x => x.inductionOn (fun x v => (e x v).trans ?_) fun _ _ p q => ?_⟩
  · simpa using (e 1 v).symm.trans congr($z (1 ⊗ₜ v))
  · exact (map_smul ..).trans (congr(x • ($z v).val).trans (smul_zero x))
  · simp only [map_add, p, q]

private theorem hrank_le (g : E ⟶ G) (a j) : hrank g a j ≤ E.hl a j := by
  simpa using Axes.Large.hrank_le_src (((polar X).toLarge R).map g) a j

private theorem cohomologyLength_cone_eq_zero {f : F ⟶ E} {g : E ⟶ G} (T : IsTri f g) (z : hrank g a j = 0) (z' : F.hl a (j + 1) = 0) : G.hl a j = 0 := by
  obtain ⟨u, T⟩ := T.rot
  simpa [cohomologyLength_eq_rank_add_rank T, z, z'] using Axes.Large.hrank_le_tgt (((polar X).toLarge R).map u) a j

theorem _root_.GaussianCohomology.Cut.Polar.mumford {r : ℕ} (S : Polar X r) (z : ∀ i : ℕ, E.hl (a - i • S.deg) (n + i) = 0) (m : ℕ) : E.hl (a + m • S.deg) n = 0 := by
  let 𝔸 := S.axes
  have key d : ∀ (E : 𝔸.Large R) a, E.VanishesAfterDifferences d → (∀ i : ℕ, E.hl (a - i • 𝔸.h) (n + i) = 0) → ∀ i : ℕ, E.hl (a + 𝔸.h - i • 𝔸.h) (n + i) = 0 := by
    induction d with
    | zero => exact fun E a d _ _ => Axes.Large.isZero_iff.1 d ..
    | succ d ih =>
      intro E a ⟨K, t, d⟩ z i
      have := ih K (a - 𝔸.h) d (fun i => nonpos_iff_eq_zero.1 ((Axes.Large.cohomologyLength_le_add t.rot ..).trans (by
        rw [Axes.cohomologyLength_twist₂, Axes.Large.cohomologyLength_shift₂, ← add_zero 0]
        exact add_le_add (le_of_eq (.trans (by congr 1; module) (z i))) (le_of_eq (.trans (by congr 1; exacts [by module, by omega]) (z (i + 1))))))) i
      have l := Axes.Large.cohomologyLength_le_add t (a - i • 𝔸.h) (n + i)
      rw [sub_add_cancel] at this
      rwa [Axes.cohomologyLength_twist₂, this, z, add_zero, nonpos_iff_eq_zero, sub_add_eq_add_sub] at l
  suffices ∀ i : ℕ, ((S.toLarge R).obj E).hl (a + m • S.deg - i • S.deg) (n + i) = 0 by simpa using this 0
  induction m with
  | zero => simpa using z
  | succ m ih => rw [succ_nsmul, ← add_assoc]; exact key _ _ _ (Axes.Large.vanishesAfterDifferences_succ _) ih

theorem hrank_eq_zero_of_le (f : E.hl (t • X.pol) n ≠ ∞) (d : E.Degrees b (Iic n)) {g : E ⟶ G} (z : hrank g (t • X.pol) n = 0) (l : b + gap X ≤ t) (l' : t ≤ t') :
    hrank g (t' • X.pol) n = 0 := by
  let φ := (polar X).map
  have : φ.Affine := ⟨(Ideal.map_mono Free.irr_space.le).trans <| Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| range_subset_iff.2 fun i =>
    (congrArg (· ∈ X.irr.radical) (MvPolynomial.aeval_X (R := k) (polar X).val i)).mpr ((polar X).polarises.mem_radical ((polar X).mem i))⟩
  let S : Polar (space k (Fin (X.width + 1 + 1))) (X.width + 1) := ⟨Free.coordinates k _, (ordinary_space k _).polarises⟩
  have deg (t : ℕ) : φ.deg (t • S.deg) = t • X.pol := (map_nsmul ..).trans (congrArg _ (one_zsmul _))
  have w : X.width < gap X := (exists_gap X).choose_spec.1
  let P := (push R φ).obj E
  have f : P.hl (t • S.deg) n ≠ ∞ := by rwa [cohomologyLength_push, deg]
  obtain ⟨_, _⟩ := space_H f
  obtain ⟨C, c, T⟩ := IsTri.cone (P.fromCover f)
  obtain ⟨v, e⟩ := T.desc ((push R φ).map g) ((fromCover_comp ..).2 (by rwa [hrank_push, deg]))
  have le := (Axes.Large.hrank_comp_le_right ((S.toLarge R).map c) ((S.toLarge R).map v) (t' • S.deg) n).trans (Axes.Large.hrank_le_src ..)
  rw [← Functor.map_comp, e, S.hrank_toLarge, hrank_push, deg, S.cohomologyDim_toLarge] at le
  obtain ⟨m, rfl⟩ := exists_add_of_le l'
  refine nonpos_iff_eq_zero.1 (le.trans (le_of_eq ?_))
  rw [add_smul]
  refine S.mumford (fun i => ?_) m
  have hi (t) (l : b ≤ t) (j) (h : n < j) : P.hl (t • S.deg) j = 0 := by rw [cohomologyLength_push, deg]; exact d t l j (by simpa)
  refine cohomologyLength_cone_eq_zero T ?_ ?_
  · obtain rfl | p := i.eq_zero_or_pos
    · simpa using (fromCover_comp ..).1 T.zero
    refine nonpos_iff_eq_zero.1 ((hrank_le ..).trans (le_of_eq ?_))
    obtain q | q := le_or_gt i (X.width + 1)
    · rw [← show (t - i) • S.deg = t • S.deg - i • S.deg by rw [eq_sub_iff_add_eq, ← add_smul]; congr 1; omega]
      exact hi _ (by omega) _ (by omega)
    · exact S.cohomologyLength_eq_zero_of_exactAt (fun j _ _ => exactAt_of_cohomologyLength_eq_zero (a := 0) S.polarises
        ((eventually_ge_atTop b).mono fun t l => by rw [zero_add]; exact hi t l j (by omega)).frequently) _
  · rw [cohomologyLength_shift]
    obtain q | q := le_or_gt i (X.width + 1)
    · have g : (space k (Fin (X.width + 1 + 1))).O.Good (t • S.deg - i • S.deg + -(t • S.deg)) :=
        space_good (n := (t • 1 - i • 1 + -(t • 1) : ℤ)) k _ (by simp; omega)
      rw [cohomologyDim_of_fine (fine_freeOn _ g), ite_eq_right (by omega)]
    · exact S.cohomologyLength_eq_zero_of_exactAt (fun j _ _ => Derived.exactAt_of _ (by omega)) _

theorem degrees_cover (f : E.hl (t • X.pol) n ≠ ∞) : ((of X R).obj (E.cover n (t • X.pol))).Degrees (t + gap X) {0} :=
  have ⟨_, _⟩ := space_H f
  degrees_of (regularFrom_freeOn _ le_rfl)

theorem degrees_cone {f : E.hl (t • X.pol) n ≠ ∞} (d : E.Degrees b (Iic n)) (l : b + gap X ≤ t) {g : E ⟶ G} (T : IsTri (E.fromCover f) g) :
    G.Degrees (t + gap X) (Iio n) := fun t' l' j m => by
  refine cohomologyLength_cone_eq_zero T ?_ ((cohomologyLength_shift ..).trans (degrees_cover f t' l' _ (by grind)))
  obtain rfl | m := (show n ≤ j by simpa using m).eq_or_lt
  · exact hrank_eq_zero_of_le f d ((fromCover_comp ..).1 T.zero) l (by omega)
  · exact nonpos_iff_eq_zero.1 ((hrank_le ..).trans (d t' (by omega) j (by simpa)).le)

theorem _root_.GaussianCohomology.Cut.Derived.Cellular.isFin (c : E.Cellular b) : RamanujanBound.isFin _ E := by
  induction c with
  | zero z => exact .of_isZero z
  | ext t _ _ a b => exact t.fin₂ a b
  | free V j _ => exact isFin_shift.2 (isFin_of (isSheaf_freeOn ..))

variable (X) in
theorem exists_resolution (b : ℕ) (m n : ℤ) : ∃ (C b' : ℕ) (T : Finset (X.G × ℤ)), ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (E : Cx X R),
    E.Degrees b (Iic m) → (∀ a j, E.hl a j ≠ ∞) →
      ∃ A G, IsExt A E G ∧ A.Cellular b ∧ esize A ≤ C * ∑ p ∈ T, E.hl p.1 p.2 ∧ G.Degrees b' (Iic n) := by
  obtain ⟨d, l⟩ : ∃ d : ℕ, m ≤ n + d := ⟨(m - n).toNat, by omega⟩
  induction d generalizing n with
  | zero => exact ⟨0, b, ∅, fun R _ _ _ _ E d _ => have z := isZero_zero (Cx X R); ⟨_, E, .zero_id z E, .zero z, (esize_eq_zero.2 z).trans_le zero_le, d.mono⟩⟩
  | succ d ih =>
    obtain ⟨C, b', T, h⟩ := ih (n + 1) (by omega)
    let t := b' + gap X + b
    obtain ⟨C₁, h₁⟩ := exists_esize_freeOn_le X (-(t • X.pol))
    obtain ⟨C₂, h₂⟩ := exists_cohomologyLength_le_esize X (t • X.pol)
    refine ⟨C + C₁ * (1 + C₂ * C), t + gap X, insert (t • X.pol, n + 1) T, fun R _ _ _ _ E d f => ?_⟩
    obtain ⟨A, G, s, c, e, d⟩ := h R E d f
    have f := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨f _ _, cohomologyLength_ne_top c.isFin _ _⟩) (cohomologyLength_right_le_add s (t • X.pol) (n + 1))
    obtain ⟨_, _⟩ := space_H f
    obtain ⟨G', g, s'⟩ := IsTri.cone (G.fromCover f)
    obtain ⟨W, w, w'⟩ := s.assoc' s'.isExt
    refine ⟨W, G', w', .ext w c (.free _ _ (by omega)), ?_, (degrees_cone d (by omega) s').mono⟩
    grw [Finset.subset_insert (t • X.pol, n + 1) T] at e
    have p := Finset.single_le_sum (f := fun p => E.hl p.1 p.2) (fun _ _ => zero_le) (Finset.mem_insert_self (t • X.pol, n + 1) T)
    have q : _ ≤ C₁ * G.hl _ _ := h₁ R (((H X R (n + 1)).obj G).Part (t • X.pol))
    dsimp only at p
    grw [esize_le_add w, esize_shift, q, cohomologyLength_right_le_add s, h₂ R A, e, p]
    exact le_of_eq (by push_cast; ring)

variable (X) in
theorem exists_syzygy (b : ℕ) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (E : Cx X R), isFin _ E → E.Degrees b (Iic 0) →
    ∃ (F : Cx X R) (L : X.Rep R), IsExt F ((of X R).obj L) E ∧ L.IsSheaf ∧ ((of X R).obj L).Degrees (b + gap X + gap X) {0} ∧
      F.Degrees (b + gap X + gap X) (Iic 0) ∧ esize ((of X R).obj L) ≤ C * esize E := by
  obtain ⟨C₁, h₁⟩ := exists_esize_freeOn_le X (-((b + gap X) • X.pol))
  obtain ⟨C₂, h₂⟩ := exists_cohomologyLength_le_esize X ((b + gap X) • X.pol)
  refine ⟨C₁ * C₂, fun R _ _ _ _ E f d => ?_⟩
  have f := cohomologyLength_ne_top f ((b + gap X) • X.pol) 0
  obtain ⟨_, _⟩ := space_H f
  obtain ⟨G, g, T⟩ := IsTri.cone (E.fromCover f)
  refine ⟨_, _, (T.isExt.iso₁ ((shiftFunctorZero _ ℤ).app _)).inv, isSheaf_freeOn .., degrees_cover f, (degrees_cone d le_rfl T).shift _, (h₁ R _).trans ?_⟩
  rw [Nat.cast_mul, mul_assoc]; exact mul_le_mul' le_rfl (h₂ R E 0)

private theorem isSheaf_zero (f : isFin _ E) (d : E.Degrees b {0}) : ((H X R 0).obj E).IsSheaf := by
  let P (M : X.Rep R) := ∃ (E : Cx X R) (b : ℕ), isFin _ E ∧ E.Degrees b {0} ∧ (H X R 0).obj E = M
  have (M : X.Rep R) : P M → ∃ N L : X.Rep R, P N ∧ N.Short L M ∧ L.IsSheaf := by
    rintro ⟨E, b, f, d, rfl⟩
    obtain ⟨F, L, t, s, l, e, -⟩ := (exists_syzygy X b).choose_spec R E f d.mono
    have d : E.Degrees (b + gap X + gap X) {0} := d.mono
    have e : F.Degrees (b + gap X + gap X) {0} := (e.inter (.ext₁ t l d (L := Ici 0))).mono
    exact ⟨_, _, ⟨F, _, t.fin₁ (isFin_of s) f, e, rfl⟩, short_H t e d, (like_H_of s).isSheaf s⟩
  choose! next L p s l using this
  have p j : P (next^[j] ((H X R 0).obj E)) := Iterate.rec P ⟨E, b, f, d, rfl⟩ p j
  exact Variety.Rep.isSheaf_of_resolution (K := fun j => next^[j] ((H X R 0).obj E)) (fun j => by rw [iterate_succ_apply']; exact s _ (p j)) (fun j => l _ (p j)) 0

theorem regularFrom_H (f : isFin _ E) (d : E.Degrees b {0}) : ((H X R 0).obj E).RegularFrom X.pol (b • X.pol) := fun n =>
  have s := isSheaf_zero f d
  s.fine fun i => by
    have := s.finite (i + 1) (b • X.pol + n • X.pol); have := s.projective (i + 1) (b • X.pol + n • X.pol)
    have z := d (b + n) (by omega) (i + 1 : ℕ) (by grind)
    rw [cohomologyLength_congr (iso_H d).some, cohomologyDim_of_sheaf s, add_smul, ENNReal.ofReal_eq_zero] at z
    exact (Variety.Rep.Part.subsingleton_iff (E := ((H X R 0).obj E).H (i + 1))).1 (realDim_eq_zero_iff.1 (z.antisymm realModuleDim_nonneg))

theorem isSheaf_of_isZero (z : IsZero M) : M.IsSheaf :=
  have := isZero_rep.1 z
  Variety.Rep.isSheaf_of_null fun m => Subsingleton.elim 0 m ▸ zero_mem _

open ZeroObject in
theorem isSheaf_H (f : isFin _ E) (d : E.Degrees b {n}) (j : ℤ) : ((H X R j).obj E).IsSheaf := by
  obtain rfl | e := eq_or_ne j n
  · exact (Variety.Rep.like_of_iso ((HShift X R j 0 j (add_zero j)).app E)).isSheaf (isSheaf_zero (isFin_shift.2 f) (d.shift j))
  refine (Variety.Rep.like_of_ray (0 : (0 : X.Rep R) ⟶ (H X R j).obj E) X.ample_pol (g := b • X.pol) fun t => ?_).isSheaf (isSheaf_of_isZero (isZero_zero _))
  have := cohomologyDim_eq_zero_iff.1 (d (b + t) (by omega) j e)
  have := isZero_rep.1 (isZero_zero (X.Rep R))
  rw [← add_smul]
  exact ⟨fun _ _ _ => Variety.Rep.Part.ext (Subsingleton.elim ..), fun _ => ⟨0, Subsingleton.elim ..⟩⟩

end GaussianCohomology.Cx
