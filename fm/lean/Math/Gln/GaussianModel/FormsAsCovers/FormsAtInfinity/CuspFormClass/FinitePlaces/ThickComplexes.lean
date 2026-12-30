import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.ConcaveDivisors
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.ThicknessComparison

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Infinity.True.Finite

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Filter Topology Language.Thick

section

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M : 𝔸.Mod R} {y z : Form 𝒜} {𝔸' : Axes 𝒜 r}

theorem avoids_move [Fact (Akin 𝔸 𝔸')] (a : Avoids y M.obj) : Avoids y ((move 𝔸').obj M).obj :=
  avoids_iff.2 ((FinPart.isZero_iff.1 ((move 𝔸').map_isZero (X := res y M) (FinPart.isZero_iff.2 (avoids_iff.1 a)))).of_iso
    (timesCone y (moveModel M.obj.complexIso) ≪≫ (moveModel (M := res y M) (timesCone y M.obj.complexIso)).symm))

theorem avoids_of_pow {n : ℕ} (p : 0 < n) (a : Avoids (y ^ n) M.obj) : Avoids y M.obj :=
  avoids_iff.2 (((avoidsClass _).ext₃ (ext_cone _) a (a.twist _)).isZero (nil_iff.2 ⟨2, (kills_cone y _).of_dvd (sq y ▸ pow_dvd_pow_of_dvd (dvd_pow_self y p.ne') 2)⟩))

theorem rank_times (y : Form 𝒜) (M : 𝔸.Mod R) (a j) : rank ((coh j M).act a (a + y.g) y.x) = (hrank (M.obj.times y.cen y.g) a j).toReal := by
  obtain ⟨K, s, ⟨i⟩⟩ := M.obj.exists_saturated
  rw [rank_model i (s _) (s _), hrank_times s i]

variable [Module ℝ G] {h h' : G} {N : Narrow 𝒜 h} {N' : Narrow 𝒜 h'} {c : ℝ}

theorem thick_move [k : Fact (Akin 𝔸 𝔸')] (p : 0 < c) (e : h' = c • h) (sub : ∀ δ, N'.sec δ ⊆ N.sec (δ * c)) (t : N.IsThickComplex M) : N'.IsThickComplex ((move 𝔸').obj M) := by
  intro j a
  obtain ⟨K, s, ⟨i⟩⟩ := M.obj.exists_saturated
  have s' a : 𝔸'.Saturated K a := fun j =>
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff ((k.out.tame R).arrowIso (a := a) (a' := a) (j := j) (.refl _) K).some).2 (s a j)
  have lim : Tendsto (· * c) cocountable cocountable := fun _ m => mem_cocountable.2 ((mem_cocountable.1 m).preimage (mul_left_injective₀ p.ne'))
  have near : Tendsto (· * c) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ q => mul_pos q p⟩
  subst e
  filter_upwards [lim.eventually (t j a)] with x t
  simp only [Narrow.ThickAt, Narrow.InjectiveAt, Narrow.OntoAt, len_coh, rank_model i (s _) (s _), rank_model (moveModel (𝔸' := 𝔸') i) (s' _) (s' _),
    show ∀ a, ((move 𝔸').obj M).obj.hl a = _ from cohomologyLength_derive_id M.obj] at t ⊢
  refine t.imp ?_ ?_ <;> exact fun t ε e => (near.eventually (t ε e)).mono fun δ t s m => by rw [smul_smul, smul_smul]; exact t s (sub δ m)

variable (N) in
def rescale (p : 0 < c) (e : h' = c • h) : Narrow 𝒜 h' where
  sec δ := N.sec (δ * c)
  mem m := by rw [e, smul_smul]; exact N.mem m
  nonempty q := N.nonempty (mul_pos q p)
  mul a b := by rw [add_mul]; exact N.mul a b
  fresh := N.fresh

theorem isClosed_thick [NeZero r] {P : Type} (K : Cox 𝔸 P) (N : Narrow 𝒜 𝔸.h) {g} (nef : g ∈ K.nef) (pos : 0 ≤ K.ord g) :
    IsClosed K.toAmple fun M : 𝔸.Mod R => N.IsThickComplex M ∧ Avoids (K.form g) M.obj := by
  have T := (avoidsClass (𝔸 := 𝔸) (R := R) (K.form g)).fin
  refine ⟨⟨fun z => ⟨N.triClass.zero z, T.zero z⟩, fun n => .imp (N.triClass.shift n) (T.shift n), fun t a b => ⟨N.triClass.ext₂ t a.1 b.1, T.ext₂ t a.2 b.2⟩⟩,
    fun g a => ⟨a.1.tw g, a.2.twist g⟩, fun {n _ _ _ X Y _} u c ⟨t, a⟩ => ⟨?_, avoids_move ?_⟩⟩
  · have p : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have e : (veronese K.toAmple n).h = ((n + 1 : ℕ) : ℝ) • 𝔸.h := (Nat.cast_smul_eq_nsmul ..).symm
    exact thick_move (N := rescale N p e) (inv_pos.2 p) (by rw [e, inv_smul_smul₀ p.ne']) (fun δ => (congrArg N.sec (inv_mul_cancel_right₀ p.ne' δ)).ge)
      (Narrow.IsThickComplex.cut (veroneseAmple _ n) ((rescale N p e).triClass.iso (moveBack Y) (thick_move p e (fun _ => le_rfl) t)) u c.isExt c.below.mono c.above).1
  obtain ⟨d, p, small⟩ := K.toAmple.exists_small g
  have e := K.form_smul (g := (d : ℝ)⁻¹ • g) (by rw [map_smul]; exact smul_nonneg (by positivity) pos) d
  rw [smul_inv_smul₀ (by positivity)] at e
  rw [e] at a ⊢
  exact ((veroneseAmple _ n).avoids_cuts (K := K.form ((d : ℝ)⁻¹ • g)) u.mild (K.nef.smul_mem (by positivity) nef) (nef_veronese _ small n) c
    ((avoidsClass _).fin.iso (moveBack Y) (avoids_move (avoids_of_pow p a)))).1.pow d

theorem isZero_of_thick (t : N.IsThickComplex M) (a : Kills y (𝟙 M.obj)) (b : Kills z (𝟙 M.obj))
    (k : ∀ δ > 0, ∃ s ∈ N.sec δ, ∃ w : Form 𝒜, Avoids w M.obj ∧ w.x * s ∈ Ideal.span {y.x, z.x}) : IsZero M := by
  have dead {y : Form 𝒜} (k : Kills y (𝟙 M.obj)) (j g e s) : rank ((coh j M).act g e (s * y.x)) ≤ 0 := by
    grw [(coh j M).act_mul e s y.mem (add_comm ..), rank_comp_le_left, rank_times, kills_id.1 k]; simp
  have key {j g} (i : N.InjectiveAt (coh j M) g) : (M.obj.hl g j).toReal = 0 := by
    refine ENNReal.toReal_nonneg.antisymm' (le_of_forall_pos_le_add fun ε p => ?_)
    obtain ⟨δ, i, p⟩ := ((i ε p).and eventually_mem_nhdsWithin).exists
    obtain ⟨s, m, w, av : IsIso _, e⟩ := k δ p
    obtain ⟨α, β, e⟩ := Ideal.mem_span_pair.1 e
    have := rank_sylvester ((coh j M).act g (g + δ • h) s) ((coh j M).act _ (g + δ • h + w.g) w.x)
    have one := hrank_comp_iso (a := g + δ • h) (j := j) (𝟙 _) (M.obj.times w.cen w.g)
    rw [Category.id_comp] at one
    grw [← (coh j M).act_mul _ _ (N.mem m) (add_comm ..), ← e, map_add, rank_add_le, dead a, dead b, rank_times, one, len_coh] at this
    rw [← len_coh]; unfold Large.hl at this; linarith [i s m]
  obtain ⟨x, t⟩ := (eventually_countable_forall.2 fun j => eventually_countable_forall.2 fun n : ℕ => t j (n • 𝔸.h)).exists
  exact ((tw (-(x • h))).map_isZero (FinPart.isNorm.eq_zero.1 ((hasSum_tw M (x • h)).unique (by simp [key (t _ _).1])))).of_iso
    (twAdd M rfl ≪≫ twZero M (add_neg_cancel _)).symm

theorem isZero_of_charts {Q : 𝔸.Mod R → Prop} (c : ∀ y M, Q M → Q (res y M)) (k : ∀ i M, Q M → Avoids (𝔸.form i) M.obj → IsZero M) (q : Q M) : IsZero M := by
  suffices ∀ l : List _, Covers (l.map 𝔸.form) M.obj → IsZero M from
    this _ (List.ofFn_eq_map ▸ covers_ofFn (s := 𝔸.form) (fun i => ⟨1, Ideal.subset_span ⟨i, (pow_one _).symm⟩⟩) _)
  intro l s
  induction l generalizing M with
  | nil => exact FinPart.isZero_iff.2 s.isZero
  | cons i l ih => exact k i M q (avoids_iff.2 (FinPart.isZero_iff.1 (ih (c (𝔸.form i) M q) (Covers.tail s (fun _ n => nil_cone' n _) (nil_cone ..)))))

end

open Filtration Tests.Tower

variable {K X R : Type} [GaussianFoundations.Laurent.OpField K] [Algebra ℚ K] {d : ℕ} [Ring R] [BigLength R] (T : Tests.Tower K d X)

def HasSmallVanishingSections (z H F : X → ℝ) : Prop := ∀ δ > (0 : ℝ), ∃ k : ℕ, ∃ s ∈ T.sec (δ • H), IsUnit s ∧
  ∀ V, V - F ∈ T.space.Convex → ∀ x ∈ T.sec V, x * s ∈ T.sec (k • z + V + δ • H - F)

variable {T}

theorem isSharp_thick {H : T.space.Convex} {z : T.space.under H} (cz : z.1 ∈ T.space.Convex) (pz : 0 ≤ z.1) {Y : Tests.Space X} {Ω : Set X}
    (h : ∀ F ∈ Y.Div, (∀ p : Ω, F p = 0) → HasSmallVanishingSections T z H F) :
    IsSharp (T.whole.cox H) Y Ω fun M : (T.whole.axes H).Mod R => (ofTower T H).IsThickComplex M ∧ Avoids ((T.whole.cox H).form z) M.obj := by
  intro a b x y div zero M q i j
  refine isZero_of_charts (Q := fun M => (ofTower T H).IsThickComplex M ∧ Avoids ((T.whole.cox H).form z) M.obj ∧ Nil ((T.whole.cox H).form a) M.obj ∧ Nil ((T.whole.cox H).form b) M.obj)
    (fun y M ⟨t, v, i, j⟩ => ⟨(ofTower T H).triClass.ext₃ (ext_res y M) t (t.tw _), (avoidsClass _).ext₃ (ext_cone _) v (v.twist _), nil_cone' i _, nil_cone' j _⟩)
    (fun l M ⟨t, v, i, j⟩ w => ?_) ⟨q.1, q.2, i, j⟩
  obtain ⟨n, i, j⟩ : ∃ n : ℕ, Kills ((T.whole.cox H).form (n • a)) (𝟙 M.obj) ∧ Kills ((T.whole.cox H).form (n • b)) (𝟙 M.obj) := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Cox.form_smul _ x, Cox.form_smul _ y]
    obtain ⟨⟨m, i⟩, n, j⟩ := And.intro (nil_iff.1 i) (nil_iff.1 j)
    exact ⟨m + n, i.of_dvd (pow_dvd_pow _ (by simp)), j.of_dvd (pow_dvd_pow _ (by simp))⟩
  refine isZero_of_thick t i j fun δ p => ?_
  obtain ⟨k, s, ms, unit, h⟩ := h ((d + 1) • n • (a.1 ⊓ b.1)) (nsmul_mem (nsmul_mem div _) _) (fun p => smul_eq_zero_of_right (d + 1) (smul_eq_zero_of_right n (zero p))) δ p
  obtain ⟨m, u, u'⟩ := ((eventually_sub (F := T.whole) ((d + 1) • n • a)).and (eventually_sub (F := T.whole) ((d + 1) • n • b))).exists
  obtain ⟨ξ, mξ, e⟩ := exists_of (SetLike.pow_mem_graded m ((T.whole.axes H).mem l))
  have pk : 0 ≤ (k • z).1 := nsmul_nonneg pz k
  refine ⟨_, ⟨s, ⟨ms, unit⟩, rfl⟩, (T.whole.cox H).form (k • z) * (T.whole.axes H).form l ^ m,
    .mul (by rw [← Nat.cast_smul_eq_nsmul ℝ, (T.whole.cox H).form_smul pz]; exact v.pow k) (w.pow m), ?_⟩
  change ((T.whole.cox H).form (k • z)).x * (T.whole.axes H).x l ^ m * _ ∈ _
  rw [← e, show ((T.whole.cox H).form (k • z)).x = T.whole.of (k • z) 1 from ite_eq_left pk, ← of_mul (T.whole.one pk) mξ rfl,
    ← of_mul (g := k • z + _) (g' := δ • T.space.polar H) (T.whole.mul (T.whole.one pk) mξ) ms rfl, one_mul]
  have cv {g : X → ℝ} (u : (m • (T.whole.axes H).h).1 - g ∈ T.space.Convex) : k • z.1 + (m • (T.whole.axes H).h).1 + δ • H.1 - g ∈ T.space.Convex := by
    convert add_mem u (add_mem (nsmul_mem cz k) (T.space.Convex.smul_mem p.le H.2)) using 1; abel
  replace x : 0 ≤ (n • a).1 := nsmul_nonneg x n
  replace y : 0 ≤ (n • b).1 := nsmul_nonneg y n
  rw [nsmul_inf n] at h
  exact (Holds.of x (Ideal.subset_span (.inl rfl))).inf (.of y (Ideal.subset_span (.inr rfl))) x y (cv u) (cv u') _
    (h _ (by rw [nsmul_inf, sub_inf]; exact T.space.sup_mem u u') ξ mξ)

end FormsAsCovers.Infinity.True.Finite
