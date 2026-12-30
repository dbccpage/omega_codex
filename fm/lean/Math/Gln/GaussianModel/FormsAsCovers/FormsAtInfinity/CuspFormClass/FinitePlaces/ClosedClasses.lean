import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.StableClasses
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.SheafTheory

namespace FormsAsCovers.Infinity.True.Finite

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Finset Cox

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {n₀ : ℕ} {M : 𝔸.Mod R} {Q : 𝔸.Mod R → Prop} {g : G} [Module ℝ G] {X : Type} (K : Cox 𝔸 X) (Y : Tests.Space X)
  (Ω : Set X)

def IsSharp (Q : 𝔸.Mod R → Prop) : Prop := ∀ ⦃a b⦄, 0 ≤ K.ord a → 0 ≤ K.ord b → K.ord a ⊓ K.ord b ∈ Y.Div → (∀ p : Ω, min (K.ord a p) (K.ord b p) = 0) →
  ∀ N, Q N → Nil (K.form a) N.obj → Nil (K.form b) N.obj → IsZero N

variable {K Y Ω} [NeZero r] [Algebra ℚ R]

theorem IsClosed.isFinite (h : IsClosed K.toAmple Q) (sharp : IsSharp K Y Ω Q) (reg : RegularFrom 𝔸 n₀) :
    IsFinite Y (K.sheaves reg R) Ω (fun M => Q (IsomorphismClass.out M)) (const r n₀) := by
  have out {M : 𝔸.Mod R} : Q (ob M).out ↔ Q M := ⟨h.iso (outIso M), h.iso (outIso M).symm⟩
  have eff {D} (e : (K.sheaves reg R).Eff D) := K.of_eff (R := R) (C := Cox.const r n₀) e
  have kills {g} {M : IsomorphismClass 𝔸 R} (p : 0 ≤ K.ord g) : (K.sheaves reg R).Kills (K.ord g) M ↔ Kills (K.form g) (𝟙 M.out.obj) := by rw [← K.killed_ord p, isoClass_out]; rfl
  have two {g k} {M : IsomorphismClass 𝔸 R} (p : 0 ≤ K.ord g) (q : 0 ≤ K.ord k) : (K.sheaves reg R).Kills (K.ord g + K.ord k) M ↔ Kills (K.form g * K.form k) (𝟙 M.out.obj) := by
    rw [← map_add, kills (by simpa using add_nonneg p q), K.form_add p q]
  have lies {g} {M : IsomorphismClass 𝔸 R} (p : 0 ≤ K.ord g) : (K.sheaves reg R).LiesOn (K.ord g) M ↔ Nil (K.form g) M.out.obj := by
    rw [← K.liesOn_ord (C := Cox.const r n₀) p, isoClass_out]; rfl
  have nef {u g} (n : ActsNef (K.sheaves reg R) (fun M => Q (IsomorphismClass.out M)) u) (e : K.ord g = u) : NefOn K.toAmple Q g := by
    obtain ⟨_, ⟨v, n, rfl⟩, i⟩ := n
    refine ⟨v, n, fun c M q => ob_eq_ob_iff_nonempty_iso.1 ((twist_isoClass.symm.trans (congrArg (IsomorphismClass.twist · _) ?_)).trans (i c (ob M) (out.2 q)))⟩
    simp [← e]
  refine ⟨⟨fun z => h.zero (FinPart.isNorm.eq_zero.1 z), fun u q => out.2 (h.twist _ q), h.ext₂, h.ext₃⟩, (exists_const r n₀).choose_spec.1,
    fun D M q => out.2 (h.twist _ (out.2 (h.res q _))), ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ M q d e div z k
    obtain ⟨⟨g, p, rfl⟩, a, n, rfl⟩ := And.intro (eff d) (eff e)
    exact (kills p).2 ((avoids_iff.2 (FinPart.isZero_iff.1 (sharp n n (by simpa) (by simp [z]) _ (h.res q _) (nil_cone ..) (nil_cone ..)))).eq_zero (kills_mul.1 ((two p n).1 k)))
  · intro _ _ _ M q d x y div z k l
    obtain ⟨⟨g, p, rfl⟩, ⟨a, m, rfl⟩, b, n, rfl⟩ := And.intro (eff d) (And.intro (eff x) (eff y))
    obtain ⟨u, v, e⟩ := exists_factor (kills_mul.1 ((two p m).1 k))
    refine (two p p).2 ?_
    rw [kills_mul, ← e]
    exact Kills.left (((avoidsClass _).shift _ (avoids_iff.2 (FinPart.isZero_iff.1 (sharp m n div z _ (h.res (h.res (h.twist g q) (K.form a)) (K.form b))
      (nil_cone' (nil_cone ..) _) (nil_cone ..))))).eq_zero (kills_mul.1 (kills_twist_obj.2 ((two p n).1 l)).tgt)) u
  · intro x M k E q one e d z
    choose g p e using fun i => eff (e i)
    obtain rfl := funext e
    have pos i : 0 ≤ K.ord (∑ j ∈ range i, g j) := by rw [map_sum]; exact sum_nonneg fun _ _ => p _
    have prod i : ∏ j ∈ range i, K.form (g j) = K.form (∑ j ∈ range i, g j) := by
      induction i with
      | zero => simp [form_zero]
      | succ i ih => rw [prod_range_succ, sum_range_succ, ih, K.form_add (pos i) (p i)]
    have := K.built (C := Cox.const r n₀) (Q' := fun N => Q N.out ∧ ∃ i < k, K.Killed (K.ord (g i)) N) (h.cut reg q one (y := fun i => K.form (g i))
      (prod k ▸ (kills (pos k)).1 (by rwa [map_sum])) fun i l => ⟨nef (d i l).1 (by simp; rfl), nef (d i l).2 (by simp; rfl)⟩)
      fun N ⟨q, i, l, k⟩ => ⟨out.2 q, i, l, (K.killed_ord (p i)).2 k⟩
    exact (congrArg _ (isoClass_out M)).mp this
  · intro _ _ M q d e div z a b l
    obtain ⟨⟨g, p, rfl⟩, k, n, rfl⟩ := And.intro (eff d) (eff e)
    obtain ⟨c, s⟩ := K.absorbs k
    obtain ⟨x, lc, lx⟩ := exists_ge_ge c (3 ^ (r + 1))
    have px : 0 < x := lt_of_lt_of_le (by positivity) lx
    have pi := (inv_pos.2 px).le
    have pos {g} (p : 0 ≤ K.ord g) : 0 ≤ K.ord (x⁻¹ • g) := by rw [map_smul]; exact smul_nonneg pi p
    have inf : K.ord (x⁻¹ • g) ⊓ K.ord (x⁻¹ • k) = x⁻¹ • (K.ord g ⊓ K.ord k) := by ext; simp [mul_min_of_nonneg _ _ pi]
    have := K.built (C := Cox.const r n₀) (Q' := fun N => Q N.out ∧ K.Killed (K.ord g) N) (h.layers reg q (y := K.form (x⁻¹ • g)) (K := K.form (x⁻¹ • k)) ((nef a rfl).smul pi)
      (by simpa [smul_sub] using (nef b (map_sub ..)).smul pi) (.of (by simpa only [smul_sub, inv_smul_smul₀ px.ne', form_g] using K.nef.smul_mem pi (K.mono s lc)))
      ((lies (pos p)).1 (l.of_le x (by simp [px.ne']))) (sharp (pos p) (pos n) (inf ▸ Y.Div.smul_mem _ div) fun p => (congrFun inf p).trans (mul_eq_zero_of_right _ (z p))))
      fun N ⟨q, k⟩ => ⟨out.2 q, K.killed_ob_iff.2 ⟨_, by rw [map_smul]; exact smul_nonneg (Nat.cast_nonneg _) (pos p), fun a => le_max_of_le_left (by
        rw [smul_smul, map_smul]; exact mul_le_of_le_one_left (p a) (mul_inv_le_one_of_le₀ (by simpa) px.le)), K.form_smul (pos p) (3 ^ (r + 1)) ▸ k⟩⟩
    exact (congrArg _ (isoClass_out M)).mp this
  intro _ _ t t' e e' a a' same
  obtain ⟨⟨g, p, rfl⟩, g', p', rfl⟩ := And.intro (eff e) (eff e')
  have up {g} {M : 𝔸.Mod R} (p : 0 ≤ K.ord g) := And.imp (out (M := M)).2 (K.liesOn_ord (C := Cox.const r n₀) (M := M) p).2
  obtain ⟨s, add, u, u'⟩ := (h.overlap (K.form g) (K.form g')).glue (t := fun M => t (ob M)) (t' := fun M => t' (ob M))
    (fun _ _ _ e x y z => a (ext_ob_iff_isExt.2 e) (up p x) (up p y) (up p z)) (fun _ _ _ e x y z => a' (ext_ob_iff_isExt.2 e) (up p' x) (up p' y) (up p' z))
    fun _ x y => same _ (out.2 x.1) (up p x).2 (up p' y).2
  have sp {M : IsomorphismClass 𝔸 R} (q : Q M.out) (l : (K.sheaves reg R).LiesOn (K.ord g + K.ord g') M) :=
    h.splits reg q (K.form_add p p' ▸ (lies (by simpa using add_nonneg p p')).1 (by rwa [map_add]))
  exact ⟨fun M => s (IsomorphismClass.out M), fun _ _ _ e x y _ => add e (sp x.1 x.2) (sp y.1 y.2), fun M k l => (u _ ⟨k, (lies p).1 l⟩).trans (congrArg t (isoClass_out M)),
    fun M k l => (u' _ ⟨k, (lies p').1 l⟩).trans (congrArg t' (isoClass_out M))⟩

end FormsAsCovers.Infinity.True.Finite
