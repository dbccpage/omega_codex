import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.SolutionLifting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.MonomialsThroughHulls
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.MonomialVolume

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Supply

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing _root_.FormsAsCovers.Summit.Far.Second
open Submodule (map_le_iff_le_comap)
open Subquotient₃ (ScaledKernel)
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open Wide (acting)
open Double (monomial monomial_spec Agrees)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P E : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {a a' b b' D D' F U : P → ℝ} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t ρ : ℝ} (f : ScaledKernel κ t)

theorem null_mono {R V : Type} [Ring R] [AddCommGroup V] [Module R V] {G : Gauge R} {U U' W W' : Submodule R V} (h : G U W = 0) (a : U' ≤ U) (b : W ≤ W') : G U' W' = 0 :=
  nonpos_iff_eq_zero.1 ((G.mono a b).trans h.le)

theorem null_of_size {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) {U W : Submodule R V} (fin : G W ⊥ ≠ ∞) (h : G (U ⊔ W) ⊥ ≤ G W ⊥) : G U W = 0 :=
  (G.sup_self ..).symm.trans (nonpos_iff_eq_zero.1 (Wide.gauge_le_of_le G le_sup_right fin (h.trans le_self_add)))

variable (X) in
theorem vol_le_add (x : IsConvex a) (y : IsConvex b) : X.vol a ≤ X.vol (a + b) := add_comm b a ▸ Regular.vol_le_add (X := X) x y

theorem cover_null {A : MatrixSequenceModule X} {Z Z' : A.Sub} (h : 𝔤 Z Z' = 0) : 𝔤 (cover f A D Z) (cover f A D Z') = 0 :=
  (Gauge.iSup_eq_zero _).2 fun u => (Gauge.iSup_eq_zero _).2 fun m => nonpos_iff_eq_zero.1 <|
    (Gauge.anti_right _ (le_iSup₂_of_le u m le_rfl)).trans ((Gauge.map_le (ParametrisedFamilies.gauge A.R) ((f.scene A).T.mul u) Z Z').trans h.le)

theorem exists_trade {A : MatrixSequenceModule X} {W} (k : IsHull A W) (fin : ∀ ⦃b⦄, IsConvex b → IsFinite f (W b)) (shares : Shares B κ.S) (t0 : 0 < t) (cv : IsConvex U) (large : IsLarge U)
    (cD : IsConvex D) (cb : IsConvex b) (m : F ∈ B.cone) (pos : 0 ≤ F) : ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
    letI Y := cover f A (t • F + (D + θ • U)) (W (b + θ • U)); letI Z := cover f A (D + θ • U) (W (b + θ • U + F)); 𝔤 Y Z = 0 ∧ 𝔤 Z Y = 0 := by
  have up {x y : ℝ} (l : x ≤ y) {D} : D + x • U ≤ D + y • U := add_le_add le_rfl (smul_le_smul_of_nonneg_right l large.nonneg)
  obtain ⟨φ, eq⟩ : ∃ φ : ℝ → ℝ≥0∞, ∀ θ, φ θ = 𝔤 (cover f A (D + θ • U) (W (b + θ • U + F))) ⊥ := ⟨_, fun _ => rfl⟩
  have mono : Monotone φ := fun x y l => by rw [eq, eq]; exact Gauge.mono_left _ (cover_mono f (up l) (k.mono (add_le_add (up l) le_rfl)))
  obtain ⟨θ, cont, i⟩ := (mono.countable_not_continuousAt.dense_compl ℝ).exists_between (one_pos (α := ℝ))
  replace cont : ContinuousAt φ θ := not_not.1 cont
  have c {D} (h : IsConvex D) {x : ℝ} (p : 0 < x) : IsConvex (D + x • U) := isConvex_add₂ h (isConvex_smul cv x)
  have mem := B.cone.smul_mem t0.le m
  have high : 𝔤 (cover f A (t • F + (D + θ • U)) (W (b + θ • U)) ⊔ cover f A (D + θ • U) (W (b + θ • U + F))) ⊥ ≤ φ θ := by
    refine ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi θ))) (eventually_mem_nhdsWithin.mono fun x l => ?_)
    have sum : (x - θ) • U + (D + θ • U) = D + x • U := by module
    refine (trade_le f shares (c cD i.1) mem (large_smul (sub_pos.2 l) large) (k.full _) (k.full _) (fun _ o => k.keeps o le_rfl)
      (fin (c cb i.1) (sum ▸ c cD (i.1.trans l)))).trans ?_
    rw [eq, sum]; exact Gauge.mono_left _ (cover_mono f le_rfl (k.mono (add_le_add (up (le_of_lt l)) le_rfl)))
  have low : φ θ ≤ 𝔤 (cover f A (t • F + (D + θ • U)) (W (b + θ • U))) ⊥ := by
    refine le_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Iio θ))) (eventually_of_mem (Ioo_mem_nhdsLT i.1) fun x l => ?_)
    have p := half_pos (sub_pos.2 l.2); have half := large_smul p large
    obtain ⟨g, back⟩ := exists_back f (A := A) shares mem (large_smul t0 half)
    rw [eq]
    refine (Gauge.mono_left _ (cover_mono f le_rfl ((k.generates (c cb l.1) (B.convex m) pos half).trans (biSup_mono fun _ o => ⟨o, scalars_mem (B.convex m) o⟩)))).trans
      ((length_le_of_map _ (unit_injective g.isUnit) (back (k.full _) (k.full (b + θ • U)) (fun _ o => k.keeps o (le_of_eq (by module))) (fin (c (c cb l.1) p) (c cD l.1)))).trans
        (Gauge.mono_left _ (cover_mono f ((add_comm ..).trans_le (add_le_add le_rfl (up l.2.le))) le_rfl)))
  exact ⟨θ, i, null_of_size _ (fin (isConvex_add₂ (c cb i.1) (B.convex m)) (c cD i.1)) (high.trans (eq θ).le),
    null_of_size _ (fin (c cb i.1) (isConvex_add₂ (B.convex mem) (c cD i.1))) (by rw [sup_comm]; exact high.trans low)⟩

structure KernelExchangeHypotheses (_ : ScaledKernel κ t) : Prop where
  pos : 0 < t
  shares : Shares B κ.S
  nonneg {E : P → ℝ} : E ∈ B.cone → 0 ≤ E
  deep : B.deep.NeBot
  spans : ∃ 𝔅, B.Spans 𝔅 wide

variable {N : Native X} (M : N.Limit) {V : N.Sub} {Γ : (P → ℝ) → N.Sub}

variable (V) in
def HasHulls : Prop := ∀ ⦃b⦄, IsConvex b → 𝔤 (M.hull V b) ⊥ ≠ ∞

theorem hasHulls [Boxes.Faithful M] (free : Boxes.IsFree N Γ ρ) (cv : IsConvex a) (le : V ≤ Γ a) : HasHulls M V := fun _ c =>
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Gauge.mono_left _ (M.hull_mono le)).trans ((Gauge.triangle ..).trans
    ((add_le_add (free.hull_le M cv c).le (free.size_lim M (isConvex_add₂ cv c)).le).trans (zero_add _).le)))

theorem hull_large [Boxes.Faithful M] (free : Boxes.IsFree N Γ ρ) (cv : IsConvex a ∧ IsConvex b ∧ IsConvex a' ∧ IsConvex b') (large : IsLarge a') (le : a + b ≤ a' + b') :
    𝔤 (M.hull (Γ a) b) (M.hull (Γ a') b') = 0 := by
  refine Gauge.zero_trans _ (null_mono (free.hull_le M cv.1 cv.2.1) le_rfl (M.mono (free.mono le))) ?_
  have := Gauge.swap (ParametrisedFamilies.gauge M.R) (X := M.lim (Γ (a' + b'))) (Y := M.hull (Γ a') b') bot_le bot_le
  rwa [free.hull_le M cv.2.2.1 cv.2.2.2, free.size_hull M cv.2.2.1 large cv.2.2.2, free.size_lim M (isConvex_add₂ cv.2.2.1 cv.2.2.2), ENNReal.add_left_inj ENNReal.ofReal_ne_top] at this

theorem isFree_twist (free : Boxes.IsFree N Γ ρ) {ν} (flat : IsConvex ν ∧ IsConvex (-ν)) : Boxes.IsFree N (fun a => Γ (a + ν)) ρ where
  pos := free.pos
  maps m := by rw [add_assoc]; exact free.maps m
  size c := (free.size (isConvex_add₂ c flat.1)).trans (by rw [le_antisymm ((vol_le_add X (isConvex_add₂ c flat.1) flat.2).trans_eq (by rw [add_neg_cancel_right])) (vol_le_add X c flat.1)])
  spans c k := by simpa only [add_right_comm _ ν] using free.spans (isConvex_add₂ c flat.1) k
  inf x y z l := free.inf (isConvex_add₂ x flat.1) (isConvex_add₂ y flat.1) (isConvex_add₂ z flat.1) ((inf_add ..).ge.trans (add_le_add l le_rfl))

variable (a) in
def IsBroad : Prop := ∃ ν, (IsConvex ν ∧ IsConvex (-ν)) ∧ IsLarge (a - ν)

theorem hull_free [Boxes.Faithful M] (free : Boxes.IsFree N Γ ρ) (cv : IsConvex a ∧ IsConvex b ∧ IsConvex a' ∧ IsConvex b') (large : IsBroad a') (le : a + b ≤ a' + b') :
    𝔤 (M.hull (Γ a) b) (M.hull (Γ a') b') = 0 := by
  obtain ⟨ν, flat, large⟩ := large
  simpa only [sub_add_cancel] using hull_large M (a := a - ν) (isFree_twist free flat) ⟨isConvex_congr (isConvex_add₂ cv.1 flat.2), cv.2.1, isConvex_congr (isConvex_add₂ cv.2.2.1 flat.2), cv.2.2.2⟩ large
    (by simpa only [sub_add_eq_add_sub] using sub_le_sub_right le ν)

theorem finite_of_spread {A : MatrixSequenceModule X} {Z : A.Sub} (full : A.Full Z) (h : ∀ E : B.cone, ∃ Z' : A.Sub, 𝔤 Z' ⊥ ≠ ∞ ∧ ∀ s ∈ κ.S.wide E, Z ≤ Z'.comap (A.y (f.ψ s))) : IsFinite f Z := fun D cv => by
  obtain ⟨Z', fin, le⟩ := h (κ.c D 1)
  replace fin : (f.scene A).G (κ.S.spread (N := (f.scene A).N) (κ.c D 1) Z) ⊥ ≠ ∞ := ne_top_of_le_ne_top fin (Gauge.mono_left _ (iSup₂_le fun s m => map_le_iff_le_comap.2 (le s m)))
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨κ.free.finite cv, ENNReal.ofReal_ne_top⟩) fin) (le_trans (Gauge.mono_left (f.scene A).G ?_)
    (((f.scene A).flat.slopes {(1, Z)} cv one_pos fun _ m => Finset.mem_singleton.1 m ▸ ⟨f.full full, fin⟩).trans (mul_le_mul_right (Gauge.mono_left _ ?_) _)))
  · exact le_iSup₂_of_le _ (Finset.mem_singleton_self _) fun v m => ⟨v, m, by simp⟩
  exact iSup₂_le fun _ m => Finset.mem_singleton.1 m ▸ iSup₂_le fun s (e : s = 1) => map_le_iff_le_comap.2 fun v m => by simpa [e] using m

namespace KernelExchangeHypotheses

variable {f} (k : KernelExchangeHypotheses f) {M} (fin : HasHulls M V)

include k fin

theorem finite (cv : IsConvex b) : IsFinite (A := M.host) f (M.hull V b) :=
  finite_of_spread f (A := M.host) (fun c => LatticeTranslates.spanned_keeps (by rw [sub_self]; exact wild_const c)) fun E => by
    obtain ⟨⟨_, spans⟩, n, maps⟩ := And.intro k.spans (f.flows.wide E)
    have := k.deep
    obtain ⟨G, each⟩ := (spans.wide n 1 one_pos).exists
    exact ⟨_, fin (isConvex_add₂ cv (isConvex_smul (B.convex G.2) 1)), fun s m => LatticeTranslates.spanned_keeps
      (wide_congr ((each _ (maps m)).mem (fun _ => spans.exact) (B.convex G.2) zero_le_one))⟩

variable (cv : IsConvex U ∧ IsConvex D ∧ IsConvex b) (large : IsLarge U)

include cv large

theorem trade (m : F ∈ B.cone) : 𝔤 (cover f M.host (t • F + D) (M.hull V b)) (cover f M.host (D + U) (M.hull V (b + U + F))) = 0 ∧
    𝔤 (cover f M.host D (M.hull V (b + F))) (cover f M.host (t • F + (D + U)) (M.hull V (b + U))) = 0 := by
  have hull := isHull M V 0 Wild.Base.convex_zero
  simp only [zero_add] at hull
  obtain ⟨θ, i, x, y⟩ := exists_trade f hull (fun _ => k.finite fin) k.shares k.pos cv.1 large cv.2.1 cv.2.2 m (k.nonneg m)
  have low {D} : D ≤ D + θ • U := le_add_of_nonneg_right (smul_nonneg i.1.le large.nonneg)
  have high {D} : D + θ • U ≤ D + U := add_le_add le_rfl (smul_le_of_le_one_left large.nonneg i.2.le)
  exact ⟨null_mono x (cover_mono f (add_le_add le_rfl low) (hull.mono low)) (cover_mono f high (hull.mono (add_le_add high le_rfl))),
    null_mono y (cover_mono f low (hull.mono (add_le_add low le_rfl))) (cover_mono f (add_le_add le_rfl high) (hull.mono high))⟩

theorem trade_twisted [AddCommGroup E] {μ : Torus E X} {φ} (same : Agrees M f (monomial μ φ)) (m : F + μ.ord φ ∈ B.cone) :
    𝔤 (cover f M.host (t • F + D) (M.hull V b)) (cover f M.host (D + U) (M.hull V (b + U + F))) = 0 := by
  refine null_mono (nonpos_iff_eq_zero.1 ((Gauge.map_le _ (acting (native f M.host) (monomial μ φ)) _ _).trans (k.trade fin cv large m).1.le))
    (fun v o => ⟨_, cover_keeps f (monomial_spec μ (-φ)).2.2 (le_of_eq (by rw [map_neg]; module)) o, ?_⟩) ((same.map (κ.S.lat _) _).trans_le (cover_mono f (A := M.host) le_rfl ?_))
  · change ((native f M.host).y (X.self.embed (μ.x φ)) * (native f M.host).y (X.self.embed (μ.x (-φ)))) v = v
    simp only [← map_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, map_one, Module.End.one_apply]
  exact ((Double.map_monomial M φ).trans ((Double.hull_monomial M φ).trans (congrArg (M.hull V) (by abel)))).le

end KernelExchangeHypotheses

end FormsAsCovers.Summit.Far.Supply
