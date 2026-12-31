import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.TopPartTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.Twist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalPairing.GlobalData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open QuaternionForms GaussianFoundations GaussianFoundations.Laurent Finset _root_.FormsAsCovers.Summit.Far.Line Subquotient₃
open GaussianFoundations.TestsBoundedBy (even odd)
open _root_.FormsAsCovers.Summit.Diagonal.Pairing
open Grand.Limit (Divisors)
open Grand.Variety (Consts Serves emb ev)

variable {P P' K Ψ α ι : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {H : (Summit.convex P).Convex} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Fintype α] [DecidableEq α] {Λ₀ Λ Λ' : Degrees K Ψ} {g A A' : Deg H} {S : Diagonal.Pairing X'}
  {list : Option α → Terms X X'} {U : P' → ℝ} {t : ℝ} {π : Lined ι X X'} {δ : π.link.Lowering S Λ₀} {s : Script list δ n (t • g) U} {fl : Subquotient₃.Flow X Λ t} {γ : X.k →ₒ K}
  {u : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d} {u' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ'.sec d} {V V' : Widths Ψ}

local notation "𝐅" => Script.frame s u fl u'

theorem letter_mem_flat (e) : (s.letter e).1 ∈ s.flat := by
  obtain (_ | ⟨a, b, x⟩) | ⟨a, b, x⟩ := e; · exact one_mem _
  all_goals simp only [Script.letter, Script.cross]; split_ifs with m; exacts [Subring.subset_closure (.inl ⟨a, b, _, m.1, rfl⟩), zero_mem _]

theorem rises_of_flat (ρ : Ray n (centred n g) g 𝐅) {y} (m : y ∈ s.flat) : Rises 𝐅 Fin.val 0 (fl.back y) := rises_zero fun v => by
  refine Subring.closure_le (t := (Subring.centralizer {(𝐅).act v v 1}).comap fl.back.toRingHom) |>.2 ?_ m _ rfl
  rintro _ (⟨a, b, y, m, rfl⟩ | ⟨c, rfl⟩) _ rfl
  · rw [show (𝐅).act v v 1 = fl.back (∑ k, s.b.frame.act (k, v) (k, v) (fl.φ 1)) from congrArg fl.back (sumFrame_act ..), map_one]
    refine Commute.map (.sum_right _ _ _ fun r _ => ?_) fl.back
    change _ * s.b.frame.act (a, r) (b, r) y = s.b.frame.act (a, r) (b, r) y * _
    rw [sum_mul, mul_sum, Fintype.sum_eq_single b fun k ne => s.b.frame.orth _ _ _ _ (by simp [ne, ne.symm]), Fintype.sum_eq_single a fun k ne => s.b.frame.orth _ _ _ _ (by simp [ne, ne.symm])]
    obtain rfl | ne := eq_or_ne v r
    · rw [s.b.frame.mul _ _ (s.mem_cross m v), s.b.frame.mul _ _ (Diagonal.one_mem_secs_of_nonneg (by simp)), one_mul, mul_one]
    rw [s.b.frame.orth _ _ _ _ (by simp [ne, ne.symm]), s.b.frame.orth _ _ _ _ (by simp [ne, ne.symm])]
  exact ((lies_one ρ v).apart (lies_hom fl.back (lies_move even (Nominal.lies _))) (Set.disjoint_left.2 fun _ a ⟨_, _, b⟩ =>
    ((𝐅).isRing.subset a).elim fun _ x => TestsBoundedBy.even_ne_odd _ _ (b.trans x.symm))).commute

theorem mem_of_flat (ρ : Ray n (centred n g) g 𝐅) {y} (m : y ∈ s.flat) : fl.back y ∈ (𝐅).ring ⊓ ring 𝐅 Fin.val V :=
  have k : fl.back y ∈ (𝐅).ring := ⟨y, s.flat_le m, rfl⟩; ⟨k, mem_of_rises k (rises_of_flat ρ m)⟩

variable {H' : (Summit.convex P').Convex}

theorem keepRows {fits : π.lines.Fits H H'} {h : Deg H'} (eq : fits.mid h = g) (ρ : Ray n (centred n g) (fits.mid h) 𝐅) (real : s.IsTrue γ) (T ξ far mem) :
    (s.letters (ξ := ξ) ρ real T far mem).KeepRows 𝐅 := by
  refine ⟨rfl, rfl, fun e => rises_of_flat (ρ.cast eq) (letter_mem_flat e), fun e v w x m => ?_⟩
  have eq := map_move even _ (map_smul fl.φ) x
  erw [move_act _ m]
  refine .map ?_ fl.back
  obtain ⟨γ, copy⟩ := exists_move_eq even (fl.φ x)
  erw [sumFrame_act, eq]; exact s.commute_letter (Set.mem_of_eq_of_mem copy (_root_.FormsAsCovers.Summit.Diagonal.smul_mem_sections₃ γ ((fl.mem_iff Flow.centred_smul).2 m))) e

variable {ρ : Ray n (centred n g) g (s.frame u fl u')} (h : Widens A V ρ) (h' : Widens A' V' ρ)

include h' in
theorem Widens.sectionsOfDegree_centred_mono (le : A'.1 ≤ A.1) (v w) : sectionsOfDegree X H (centred n (g + A') w - centred n (g + A') v) ≤ sectionsOfDegree X H (centred n (g + A) w - centred n (g + A) v) := by
  obtain lt | l := lt_or_ge w.1 v.1
  · exact (h'.spans v w).trans ((AddSubgroup.closure_le _).2 fun _ ⟨_, _, _, _, _, _, _, _⟩ => by omega)
  have eq (g : Deg H) : centred n g w - centred n g v = (w.1 - v.1 : ℝ) • g := by unfold centred; module
  rw [eq, eq]; exact Diagonal.sections_mono₂ (smul_le_smul_of_nonneg_left (add_le_add (le_refl g.1) le) (sub_nonneg.2 (Nat.cast_le.2 l)))

variable {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : S.Scene c} [Algebra ℚ 𝓢.R] [RamanujanBound.BigLength 𝓢.R] {φ : Ψ →+* Module.End 𝓢.R 𝓢.N} (acts : ∀ x, φ (fl.back x) = s.b.base 𝓢 x)
  (real : s.IsTrue γ) {ψ : Ψ →+* Module.End 𝓢.R (Block α → 𝓢.N)} (each : ∀ x, ψ x = (φ.comp (moveHom (evenMap even)) x).compLeft _)
  (scalars : ∀ k, ∀ y ∈ V.of k, ∃ z ∈ Subring.center X.self.Fn, IsScalar s fl u u' φ z y)

local notation "𝐲" => Subquotient₃.formula (𝒱 := valuesOf 𝓢) (Script.onRows s 𝓢 0 none) fun a => Script.onRows s 𝓢 1 (some a)

include acts real scalars

theorem Widens.follows (h : Widens A V ρ) ⦃v w x⦄ (m : x ∈ sectionsOfDegree X H (centred n (g + A) w - centred n (g + A) v)) : Follows s fl φ v w x ((𝐅).act v w x) := by
  refine follows_wide u u' acts real (Z := {z | ∃ y, IsScalar s fl u u' φ z y}) (fun _ => id) (AddSubgroup.closure_mono ?_ (h.spans v w m))
  rintro _ ⟨a, m, z, central, rfl, k, -, y, i, linear⟩
  obtain ⟨z', central', scalar⟩ := scalars k y i
  obtain rfl | ne := eq_or_ne z z'; · exact ⟨a, m, z, ⟨y, scalar⟩, rfl⟩
  obtain ⟨b, eq⟩ := (FormsAsCovers.Summit.Far.Tiles.isUnit_of_central (Subring.mem_center_iff.1 (Subring.center _ |>.sub_mem central central') · |>.symm) (sub_ne_zero.2 ne)).exists_left_inv
  refine absurd ((𝐅).sum_one.symm.trans (sum_eq_zero fun v _ => ?_)) one_ne_zero
  rw [← eq, mul_sub, map_sub, linear, scalar.act, sub_self]

include each

theorem Widens.isFormula {W : Words.Pair (Block α → 𝓢.N) (valuesOf 𝓢)} (word : IsWord (𝒱 := valuesOf 𝓢) h.frame ψ W) (sends : ∀ b, Sends W W (𝐲 b)) : IsFormula W 𝐲 (core h.frame) ψ := by
  refine isFormula_core word sends ?_
  rintro b _ (⟨a, rfl⟩ | ⟨v, w, x, m, rfl⟩)
  swap; · exact (h.follows acts real scalars m).commute each b
  obtain ⟨y, eq⟩ := fl.onto.2 (move (evenMap even) (ev (emb K Ψ a)))
  have lies : Lies (even '' .range even) y := fl.back.lies_iff.1 (eq ▸ (lies_move _ (lies_move even (Nominal.lies _))).mono (by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; simp))
  have apart : Disjoint (Set.range odd) (.range even) := Set.disjoint_left.2 fun _ ⟨_, a⟩ ⟨_, b⟩ => TestsBoundedBy.even_ne_odd _ _ (b.trans a.symm)
  have key (i : Fin 6) (l : i ≤ 1) (o) : Commute (s.onRows 𝓢 i o) (s.b.base 𝓢 y) := .sum_left _ _ _ fun r _ => .list_sum_left _ _ <| List.forall_mem_map.2 fun p m => by
    have sec := s.mem_at l _ r p m
    obtain ⟨p, k, rfl⟩ := List.mem_map.1 m
    exact (((real.lies sec (s.mem _ p k).1.2).apart lies ((apart.mono s.b.frame.isRing.subset (Set.image_subset_range ..)).union_left
      ((Set.disjoint_image_iff even.injective).2 apart))).commute.map (s.b.base 𝓢)).mul_left (s.b.commute_wild 𝓢 (lies.apart
      (lies_move even (s.mem _ p k).2.2) ((Set.disjoint_image_iff even.injective).2 (apart.symm.mono_right (s.subset.2.trans Set.sdiff_subset))))).symm
  rw [each, RingHom.comp_apply, moveHom_apply, ← eq, acts]
  cases b
  exacts [(Block.sub.commute (key 0 (by decide) _)).add_left (.sum_left univ _ _ fun g _ => (Block.rel g).commute (key 1 le_rfl _)), Block.main.commute (key 0 (by decide) _)]

theorem Widens.narrows {f : Line.Product ι X X'} {L : Levels f.lines H H'} {g'} (eq : g + A = L.fits.mid L.h) (eq' : g + A' = g') (le : A'.1 ≤ A.1) :
    Narrows (𝒱 := valuesOf 𝓢) (coreRay h.ray eq) ψ 𝐲 (coreRay h'.ray eq') :=
  ⟨rfl, rfl, Subring.closure_mono (Set.union_subset_union_right _ fun _ ⟨v, w, x, m, e⟩ => ⟨v, w, x, h'.sectionsOfDegree_centred_mono le v w m, e⟩),
    fun b _ _ _ m => (h.follows acts real scalars (h'.sectionsOfDegree_centred_mono le _ _ m)).commute each b⟩

end FormsAsCovers.Summit.Far.Wide
