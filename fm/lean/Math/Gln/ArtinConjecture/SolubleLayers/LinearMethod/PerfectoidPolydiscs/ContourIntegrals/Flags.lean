import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ContourIntegrals.Ends
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ContourIntegrals.StepFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ContourIntegrals.Contours
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ContourIntegrals.BanachSpace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.ExtensionAndSorting
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
open C.Rec Loc IteratedIntegrals
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F} {J : Type} [LinearOrder J] [Fintype J]
variable {x : Sp Λ J} {j : J} {b : Prop} {s : ℝ} {Ψ Ψ' : Option J → K → ℂ_[p]} {C C' : Set (Sp Λ J)} {g g' : Sp Λ J → ℂ_[p]} {Y Y' : Sp Λ J → Prop} {A : Set K}

variable (j C) in
def Tame : Prop := ∀ᶠ c in atTop, ∀ x ∈ spec _, x ∈ C → ∀ M ≥ 1, (∀ i < j, size (leg x i) ≤ M) → size (leg x j) ≤ c * M
theorem Tame.sub (h : Tame j C) (l : C' ⊆ C) : Tame j C' := Eventually.mono h fun _ h x hx m => h x hx (l m)
theorem Tame.union (h : Tame j C) (k : Tame j C') : Tame j (C ∪ C') := (Eventually.and h k).mono fun _ h x hx m => m.elim (h.1 x hx) (h.2 x hx)
theorem Tame.act (h : Tame j C) (γ : J → Kˣ) : Tame j (Pt.comap (monomialPullback Λ γ 1) ⁻¹' C) := by
  obtain ⟨c, h, c1, l⟩ := (Eventually.and h ((eventually_ge_atTop 1).and (eventually_all.2 fun i => eventually_ge_atTop (KoecherPrinciple₂.ab p (γ i : K))))).exists
  have pos : 0 < KoecherPrinciple₂.ab p (γ j : K) := pow_pos (γ j).norm_pos _
  filter_upwards [(tendsto_id.const_mul_atTop pos).eventually_ge_atTop (c * c)] with d hd x hx m M M1 H
  have := h _ (mapsTo_comap_actP γ 1 hx) m (c * M) (one_le_mul_of_one_le_of_one_le c1 M1)
  simp only [leg_act, size_sc (leg_mem hx _), ← mul_assoc] at this
  refine le_of_mul_le_mul_left ((this fun i k => mul_le_mul (l i) (H i k) (size_nonneg (leg_mem hx i)) (by positivity)).trans ?_) pos
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd (by positivity)
theorem isCompact_tame {C : J → Set (Sp Λ J)} (cl : ∀ j, IsClosed (C j)) (h : ∀ j, Tame j (C j)) : IsCompact {x ∈ spec _ | ∀ j, x ∈ C j} := by
  obtain ⟨c, c1, h⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 h)).exists
  refine PerfectoidCovers.isCompact_of_bdd (V := {x | ∀ j, x ∈ C j}) (by rw [Set.setOf_forall]; exact isClosed_iInter cl) fun j => ?_
  obtain ⟨r, hr, e⟩ := KoecherPrinciple₂.exists_invValuation_eq (pow_pos (one_pos.trans_le c1) (rk j + 1))
  filter_upwards [Ico_mem_nhdsLT hr.2] with ρ hρ x m
  have (j : J) : size (leg x j) ≤ c ^ (rk j + 1) := WellFoundedLT.induction (motive := fun j => size (leg x j) ≤ c ^ (rk j + 1)) j fun j ih =>
    (h j x m.1 (m.2 j) _ (one_le_pow₀ c1) fun i l => (ih i l).trans (pow_le_pow_right₀ c1 (rk_mono l))).trans_eq (pow_succ' _ _).symm
  simpa using ((KoecherPrinciple₂.invValuation_strictMonoOn.le_iff_le (coord_mem (leg_mem m.1 j)) ⟨hr.1.le, hr.2⟩).1 ((this j).trans e.ge)).trans hρ.1
variable (Λ j) in
theorem exists_tame (r : ℝ) : ∃ N : Set (Sp Λ J), IsClosed N ∧ Tame j N ∧ ∀ x ∈ spec _, ∀ a u, IsEndAt True x j a u → ‖u‖ ≤ r → N ∈ 𝓝 x := by
  obtain ⟨c, c0, cr, ct⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop (r ^ Module.finrank ℚ_[p] K)).and
    (eventually_all.2 fun σ => eventually_ge_atTop (size (elementT Λ σ))))).exists
  let f (y : Sp Λ J) := c + ∑ i with i < j, size (leg y i)
  have t {x} (hx : x ∈ spec _) : Tendsto (c * f ·) (𝓝 x) (𝓝 (c * f x)) := ((tendsto_finset_sum _ fun i _ => tendsto_size hx i).const_add c).const_mul c
  refine ⟨closure {y | size (leg y j) < c * f y}, isClosed_closure, ?_, fun x hx a u h l => mem_of_superset ((tendsto_size hx j).eventually_lt (t hx) ?_) subset_closure⟩
  · filter_upwards [eventually_ge_atTop (c * (c + rk j))] with d hd x hx m M M1 H
    have : ∑ i with i < j, size (leg x i) ≤ rk j * M := (Finset.sum_le_card_nsmul _ _ M (by simpa using H)).trans_eq (nsmul_eq_mul _ _)
    refine (ContinuousWithinAt.closure_le (f := fun y => size (leg y j)) (g := (c * f ·)) m ((tendsto_size hx j).mono_left inf_le_left) ((t hx).mono_left inf_le_left)
      fun _ h => le_of_lt h).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hd (by positivity)))
    rw [mul_assoc, add_mul]; exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right c0.le M1) this) c0.le
  · have cf : c ≤ f x := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => size_nonneg (leg_mem hx i))
    obtain ⟨m, le, e⟩ := h.exists_size hx (P := (· ≤ f x)) (fun σ => (ct σ).trans cf) fun i l =>
      le_add_of_nonneg_of_le c0.le (Finset.single_le_sum (f := fun i => size (leg x i)) (fun i _ => size_nonneg (leg_mem hx i)) (by simpa))
    rw [e]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ((pow_le_pow_left₀ (norm_nonneg u) l _).trans_lt cr) le (ab_nonneg u) (c0.trans_le cf)

structure Fits (b : Prop) (j : J) (Y : Sp Λ J → Prop) (Ψ : Option J → K → ℂ_[p]) (g : Sp Λ J → ℂ_[p]) : Prop where
  fin : (Set.range g).Finite
  tame : Tame j (tsupport g)
  ends : ∀ x ∈ spec _, Y x → ∀ a u, IsEndAt b x j a u → ∀ᶠ y in 𝓝 x, g y = Ψ a u
abbrev Univ (b : Prop) (j : J) := Fits (Λ := Λ) b j fun x => ∀ i < j, Free b x i
def Flag (b : Prop) (Ψ : J → Option J → K → ℂ_[p]) (ρ : J → Sp Λ J → ℂ_[p]) : Prop := ∀ j, Fits b j (fun x => ∀ i < j, x ∈ sing (ρ i)) (Ψ j) (ρ j)
def supp (ρ : J → Sp Λ J → ℂ_[p]) : Set (Sp Λ J) := {x ∈ spec _ | ∀ j, x ∈ sing (ρ j)}

theorem Fits.zero : Fits b j Y 0 0 := ⟨Set.finite_range_const, .of_forall (by simp), by simp⟩
theorem tsupport_map₂ (f : ℂ_[p] → ℂ_[p] → ℂ_[p]) (z : f 0 0 = 0) : (tsupport fun y => f (g y) (g' y)) ⊆ tsupport g ∪ tsupport g' :=
  (closure_mono (Function.support_binop_subset f z g g')).trans closure_union.le
theorem Fits.map₂ (h : Fits b j Y Ψ g) (k : Fits b j Y Ψ' g') (f : ℂ_[p] → ℂ_[p] → ℂ_[p]) (z : f 0 0 = 0) : Fits b j Y (fun a u => f (Ψ a u) (Ψ' a u)) fun y => f (g y) (g' y) :=
  ⟨(h.fin.image2 f k.fin).subset (Set.range_subset_iff.2 fun y => Set.mem_image2_of_mem ⟨y, rfl⟩ ⟨y, rfl⟩), (h.tame.union k.tame).sub (tsupport_map₂ f z),
    fun x hx y a u e => ((h.ends x hx y a u e).and (k.ends x hx y a u e)).mono fun _ h => congrArg₂ f h.1 h.2⟩
theorem Fits.free (h : Fits b j Y Ψ g) (hx : x ∈ spec _) (y : Y x) (m : x ∈ sing g) : Free b x j := fun a u e => m _ (h.ends x hx y a u e)
theorem fin_cut (h : (Set.range g).Finite) (C : Set (Sp Λ J)) : (Set.range (C.indicator g)).Finite :=
  (h.insert 0).subset (Set.range_subset_iff.2 fun y => (C.indicator_eq_zero_or_self g y).imp id fun e => ⟨y, e.symm⟩)
theorem tsupport_cut (h : IsClosed C) : tsupport (C.indicator g) ⊆ C := closure_minimal Set.support_indicator_subset h
theorem tsupport_cut' : tsupport (C.indicator g) ⊆ tsupport g := closure_mono (by simp)
theorem near_cut {c} (h : ∀ᶠ y in 𝓝 x, g y = c) (n : c ≠ 0 → C ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, C.indicator g y = c := by
  filter_upwards [h, eventually_imp_distrib_left.2 n] with y e m
  subst e; exact Set.indicator_apply_eq_self.2 (not_imp_comm.1 m)

section
variable {Ψ : J → Option J → K → ℂ_[p]} {ρ : J → Sp Λ J → ℂ_[p]}
theorem Flag.of_univ (h : ∀ j, Univ b j (Ψ j) (ρ j)) : Flag b Ψ ρ := fun j => ⟨(h j).fin, (h j).tame, fun x hx y => (h j).ends x hx fun i =>
  WellFoundedLT.induction (motive := fun i => i < j → Free b x i) i fun i ih l => (h i).free hx (fun k m => ih k m (m.trans l)) (y i l)⟩
theorem Flag.free (h : Flag b Ψ ρ) (m : x ∈ supp ρ) (j) : Free b x j := (h j).free m.1 (fun i _ => m.2 i) (m.2 j)
theorem Flag.compact (h : Flag b Ψ ρ) : IsCompact (supp ρ) := isCompact_tame (fun _ => isClosed_sing) fun j => (h j).tame.sub sing_le
theorem Flag.weak (h : Flag True Ψ ρ) : Flag b Ψ ρ := fun j => ⟨(h j).fin, (h j).tame, fun x hx y a u e => (h j).ends x hx y a u e.all⟩
theorem Flag.act (h : Flag b Ψ ρ) (γ : J → Kˣ) : Flag b (pullbackContours γ Ψ) fun j => ρ j ∘ Pt.comap (monomialPullback Λ γ 1) := fun j =>
  have c := Pt.continuous_comap (monomialPullback Λ γ 1)
  ⟨(h j).fin.subset (Set.range_comp_subset_range _ _), ((h j).tame.act γ).sub (c.closure_preimage_subset (ρ j).support), fun x hx y _ _ e =>
    (c.tendsto x).eventually ((h j).ends _ (mapsTo_comap_actP γ 1 hx) (fun i l v k => y i l v ((c.tendsto x).eventually k)) _ _ (e.act hx γ))⟩
end

variable (Λ b j) in
theorem exists_univ (s0 : 0 < s) (h : IsContour s Ψ) : ∃ g : Sp Λ J → ℂ_[p], Univ b j Ψ g ∧ ((∀ a u, ‖Ψ a u‖ ≤ 1) → ∀ y, ‖g y‖ ≤ 1) ∧
    (b → ∀ x ∈ spec _, (∀ i < j, Off x i) → x ∈ sing g → Off x j) := by
  let Z := {x ∈ spec (LegDisc Λ J) | (∀ i < j, 0 < size (leg x i)) ∧ ∃ a u, IsEndAt b x j a u ∧ ∀ a' u', IsEndAt b x j a' u' → Ψ a' u' = Ψ a u}
  choose! a u e q using fun x (m : x ∈ Z) => m.2.2
  obtain ⟨f, r, H⟩ := DiagonalClasses.exists_extend (isLindelof (Z := Z) fun _ m => m.1) (fun x => Ψ (a x) (u x)) fun x m => eventually_nhdsWithin_iff.2 <|
    (eventually_all.2 fun a' => at_near m.1 m.2.1 ((h.smooth a').isOpen_fiber (Ψ (a x) (u x))) (q x m a')).mono fun y k n => k _ n.1 _ (e y n)
  obtain ⟨N, cl, t, n⟩ := exists_tame Λ j s⁻¹
  have key {x a u} (e : IsEndAt b x j a u) (m : x ∈ Z) : ∀ᶠ y in 𝓝 x, N.indicator f y = Ψ a u :=
    near_cut (by rw [q x m _ _ e]; exact H x m) fun k => n x m.1 a u e.all (contour_le h k)
  refine ⟨_, ⟨fin_cut ((contour_finite h).subset (r.trans (Set.range_subset_iff.2 fun x => Set.mem_iUnion.2 ⟨_, _, rfl⟩))) N, t.sub (tsupport_cut cl),
    fun x hx y a u e => key e ⟨hx, fun i l => (y i l).pos hx, a, u, e, fun _ _ => e.val_eq hx s0 h y⟩⟩, fun l y => ?_, fun hb x hx o m => by_contra fun k => ?_⟩
  · obtain ⟨z, e⟩ := r ⟨y, rfl⟩
    exact (norm_indicator_le_norm_self _ _).trans (e ▸ l _ _)
  · obtain ⟨v, e⟩ := exists_at hx k
    have e : IsEndAt b x j none v := ⟨.inl hb, e.2⟩
    have l (i k) := (o i k).pos hx
    exact m _ (key e ⟨hx, l, _, _, e, fun _ _ => e.val_none hx s0.le h l fun _ => o⟩)

theorem exists_section {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (G : Submodule k (M × N)) :
    ∃ L : M →ₗ[k] N, ∀ a ∈ G, (a.1, L a.1) ∈ G := by
  obtain ⟨r, e⟩ := (LinearMap.fst k M N ∘ₗ G.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨r, rfl⟩ := r.exists_extend
  exact ⟨LinearMap.snd k M N ∘ₗ G.subtype ∘ₗ r, fun a m => Set.mem_of_eq_of_mem (s := (G : Set (M × N)))
    (Prod.ext (congrArg Subtype.val (LinearMap.congr_fun e ⟨a.1, ⟨a, m⟩, rfl⟩)).symm rfl) (r a.1).2⟩
variable (Λ j) in
theorem exists_lin : ∃ L : (Option J → K → ℂ_[p]) →ₗ[ℂ_[p]] Sp Λ J → ℂ_[p], ∀ s > 0, ∀ Ψ, IsContour s Ψ → Univ True j Ψ (L Ψ) :=
  (exists_section (k := ℂ_[p]) ⟨⟨⟨{a | Univ (Λ := Λ) True j a.1 a.2}, fun h k => Fits.map₂ h k (· + ·) (add_zero 0)⟩, Fits.zero⟩,
    fun c _ h => Fits.map₂ h h (fun a _ => c * a) (mul_zero c)⟩).imp fun _ H _ s0 Ψ h => have ⟨g, h, _⟩ := exists_univ Λ j True s0 h; H (Ψ, g) h

variable (Λ j) in
theorem exists_ends {E : Option J → Set K} (c : ∀ a, IsCompact (E a)) :
    ∃ C : Set (Sp Λ J), IsClosed C ∧ Tame j C ∧ ∀ x ∈ spec _, x ∈ C ↔ ∃ a, ∃ u ∈ E a, IsEndAt True x j a u := by
  obtain ⟨r, hr⟩ := (isCompact_iUnion c).isBounded.exists_norm_le
  obtain ⟨N, cl, t, n⟩ := exists_tame Λ j r
  refine ⟨closure {x ∈ spec _ | ∃ a, ∃ u ∈ E a, IsEndAt True x j a u}, isClosed_closure, t.sub (closure_minimal (fun x ⟨hx, a, u, m, e⟩ =>
    mem_of_mem_nhds (n x hx a u e (hr u (Set.mem_iUnion.2 ⟨a, m⟩)))) cl), fun x hx => ⟨fun m => by_contra fun k => ?_, fun h => subset_closure ⟨hx, h⟩⟩⟩
  obtain ⟨y, H, hy, a, u, m, e⟩ := mem_closure_iff_nhds.1 m _ (eventually_all.2 fun a => not_at_near (b := True) (j := j) (a := a) hx (c a) fun u m e => k ⟨a, u, m, e⟩)
  exact H a u m hy e

variable (C) in
structure IsBox : Prop where
  compact : IsCompact C
  le : C ⊆ spec _
  off : ∀ x ∈ C, ∀ j, Off x j

structure Carries (s : ℝ) (A : Set K) (C : Set (Sp Λ J)) : Prop extends IsBox C where
  flag : ∀ Ψ : J → Option J → K → ℂ_[p], (∀ j, IsInd s (Ψ j) A) → ∀ O, (∀ x ∈ C, (∀ j, ∃ a u, Ψ j a u ≠ 0 ∧ (a = none ∨ IsEndAt True x j a u)) → O ∈ 𝓝 x) →
    ∃ ρ, Flag True Ψ ρ ∧ (∀ j y, ‖ρ j y‖ ≤ 1) ∧ supp ρ ⊆ O

theorem carries_of (s0 : 0 < s) (hA : IsClosed A) {S : J → Set (Sp Λ J)} (cl : ∀ j, IsClosed (S j)) (t : ∀ j, Tame j (S j))
    (off : ∀ j, ∀ x ∈ spec _, (∀ i < j, Off x i) → x ∈ S j → Off x j)
    (H : ∀ j Ψ, IsInd s Ψ A → (∃ u, Ψ none u ≠ 0) → ∃ g, Univ True j (root s Ψ) g ∧ (∀ y, ‖g y‖ ≤ 1) ∧ sing g ⊆ S j) :
    ∃ C, Carries s A C ∧ ∀ x ∈ C, ∀ j, x ∈ S j ∨ ∃ i, ∃ u ∈ A, u ≠ 0 ∧ IsEndAt True x j (some i) u := by
  choose E Ec Et Em using fun j => exists_ends Λ j fun a : Option J => ((isCompact_shell s s⁻¹).inter_right hA).inter_right (isClosed_const (p := a ≠ none))
  have D : ∀ x ∈ {x ∈ spec _ | ∀ j, x ∈ S j ∪ E j}, ∀ j, x ∈ S j ∨ ∃ i, ∃ u ∈ A, u ≠ 0 ∧ IsEndAt True x j (some i) u := fun x m j => (m.2 j).imp_right fun k => by
    obtain ⟨_ | i, u, k, e⟩ := (Em j x m.1).1 k
    exacts [(k.2 rfl).elim, ⟨i, u, k.1.2, norm_pos_iff.1 (s0.trans_le k.1.1.1), e⟩]
  refine ⟨_, ⟨⟨isCompact_tame (fun j => (cl j).union (Ec j)) fun j => (t j).union (Et j), fun _ m => m.1, fun x m j => WellFoundedLT.induction j fun j ih =>
    (D x m j).elim (off j x m.1 ih) fun ⟨i, u, _, u0, e⟩ => e.off m.1 u0 (ih i e.1)⟩, fun Ψ h O hO => ?_⟩, D⟩
  have (j : J) : ∃ g, Univ True j (root s (Ψ j)) g ∧ (∀ y, ‖g y‖ ≤ 1) ∧ ∀ x ∈ sing g, x ∈ S j ∧ ∃ u, Ψ j none u ≠ 0 := by
    by_cases! k : ∃ u, Ψ j none u ≠ 0
    · exact (H j _ (h j) k).imp fun g h => ⟨h.1, h.2.1, fun x m => ⟨h.2.2 m, k⟩⟩
    · rw [show root s (Ψ j) = 0 by ext; simp [root, k]]; exact ⟨0, .zero, by simp, fun x m => (m 0 (by simp)).elim⟩
  choose f fu f1 fs using this
  have B (j) := contour_map₂ (h j).1.1 (contour_root s0 (h j).1.1) (· - ·) (sub_zero 0)
  choose g gu g1 _ using fun j => exists_univ Λ j True s0 (B j)
  choose G Gc _ Gm using fun j => exists_ends Λ j (contour_compact (B j))
  have Q := (isCompact_tame (fun j => (isClosed_tsupport _).union (isClosed_tsupport _)) fun j => (fu j).tame.union (gu j).tame).diff (isOpen_interior (s := O))
  obtain ⟨N, Nc, Nn, sep⟩ := Q.induction_on (p := fun T => ∃ N : J → Set (Sp Λ J), (∀ j, IsClosed (N j)) ∧ (∀ j, ∀ x ∈ G j, N j ∈ 𝓝 x) ∧ ∀ x ∈ T, ∃ j, x ∉ sing (f j) ∧ x ∉ N j)
    ⟨fun _ => .univ, by simp⟩ (fun _ _ l ⟨N, a, b, c⟩ => ⟨N, a, b, fun x m => c x (l m)⟩)
    (fun _ _ ⟨N, a, b, c⟩ ⟨N', a', b', c'⟩ => ⟨fun j => N j ∩ N' j, fun j => (a j).inter (a' j), fun j x m => inter_mem (b j x m) (b' j x m), fun x m =>
      m.elim (fun m => (c x m).imp fun _ k => ⟨k.1, fun l => k.2 l.1⟩) fun m => (c' x m).imp fun _ k => ⟨k.1, fun l => k.2 l.2⟩⟩) fun x m => by
      obtain ⟨j, a, b⟩ : ∃ j, x ∉ sing (f j) ∧ x ∉ G j := by
        by_contra! k
        suffices ∀ j, x ∈ S j ∪ E j ∧ ∃ a u, Ψ j a u ≠ 0 ∧ (a = none ∨ IsEndAt True x j a u) from
          m.2 (mem_interior_iff_mem_nhds.2 (hO x ⟨m.1.1, fun j => (this j).1⟩ fun j => (this j).2))
        intro j
        by_cases q : x ∈ sing (f j)
        · obtain ⟨a, u, b⟩ := fs j x q; exact ⟨.inl a, none, u, b, .inl rfl⟩
        obtain ⟨a, u, n, e⟩ := (Gm j x m.1.1).1 (k j q)
        rw [Function.mem_support, sub_root (h j).1.1, ite_ne_left_iff, not_or, ne_comm] at n
        exact ⟨.inr ((Em j x m.1.1).2 ⟨a, u, ⟨⟨⟨le_of_not_ge n.1.2, contour_le (h j).1.1 n.2⟩, (h j).1.2 a u n.2⟩, n.1.1⟩, e⟩), a, u, n.2, .inr e⟩
      obtain ⟨T, n, c, l⟩ := exists_mem_nhds_isClosed_subset (inter_mem (isClosed_sing.compl_mem_nhds a) ((Gc j).compl_mem_nhds b))
      exact ⟨interior T, nhdsWithin_le_nhds (interior_mem_nhds.2 n), fun i => {y | i = j → y ∉ interior T}, fun i => isClosed_imp isOpen_const isOpen_interior.isClosed_compl,
        fun i y k => eventually_imp_distrib_left.2 fun e => mem_of_superset (c.compl_mem_nhds fun q => (l q).2 (e ▸ k)) fun _ a b => a (interior_subset b),
        fun y k => ⟨j, (l (interior_subset k)).1, fun q => q rfl k⟩⟩
  refine ⟨fun j y => f j y + (N j).indicator (g j) y, .of_univ fun j => ?_, fun j y => Ser.add_le' (f1 j y) ((norm_indicator_le_norm_self _ _).trans (g1 j (fun a u => ?_) y)),
    fun x m => interior_subset (by_contra fun k => ?_)⟩
  · simpa only [add_sub_cancel] using (fu j).map₂ (Ψ' := fun a u => Ψ j a u - root s (Ψ j) a u) ⟨fin_cut (gu j).fin (N j), (gu j).tame.sub tsupport_cut', fun x hx y a u e =>
      near_cut ((gu j).ends x hx y a u e) fun n => Nn j x ((Gm j x hx).2 ⟨a, u, n, e⟩)⟩ (· + ·) (add_zero 0)
  · rw [sub_root (h j).1.1]; split_ifs <;> simp [(h j).le]
  · obtain ⟨j, a, b⟩ := sep x ⟨⟨m.1, fun j => (tsupport_map₂ (· + ·) (add_zero 0) (sing_le (m.2 j))).imp_right (tsupport_cut' ·)⟩, k⟩
    exact a fun c e => m.2 j c (by filter_upwards [e, (Nc j).compl_mem_nhds b] with y e n; rw [e, Set.indicator_of_notMem n, add_zero])

variable (Λ J) in
theorem exists_carries (s0 : 0 < s) : ∃ C : Set (Sp Λ J), Carries s .univ C := by
  let T := root s '' {Ψ : Option J → K → ℂ_[p] | IsInd s Ψ .univ}
  have : Finite T := finite_root s0
  choose g gu g1 go using fun j (Ψ : T) => exists_univ Λ j True s0 (Ψ := Ψ.1) (by obtain ⟨_, Ψ, h, rfl⟩ := Ψ; exact contour_root s0 h.1.1)
  refine (carries_of s0 isClosed_univ (S := fun j => ⋃ Ψ, sing (g j Ψ)) (fun j => isClosed_iUnion_of_finite fun _ => isClosed_sing) (fun j => ?_)
    (fun j x hx o m => (Set.mem_iUnion.1 m).elim fun Ψ => go j Ψ trivial x hx o) fun j Ψ h _ =>
      ⟨_, gu j ⟨_, Ψ, h, rfl⟩, g1 j _ fun a u => ?_, Set.subset_iUnion (fun Ψ => sing (g j Ψ)) _⟩).imp fun _ => And.left
  · exact (eventually_all.2 fun Ψ => (gu j Ψ).tame.sub sing_le).mono fun c h x hx m => (Set.mem_iUnion.1 m).elim fun Ψ => h Ψ x hx
  · simp only [root]; split_ifs <;> simp [h.le]
end ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
