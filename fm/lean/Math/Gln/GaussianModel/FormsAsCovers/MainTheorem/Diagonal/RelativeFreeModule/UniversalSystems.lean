import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ApproximateSectionSystems
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Basic

noncomputable section

namespace FormsAsCovers.Summit

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set MulOpposite Diagonal.Seeds
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (Close)
open Submodule (span subset_span span_le mem_sup mem_sup_left mem_sup_right)
open scoped Pointwise ENNReal

theorem Diagonal.Seeds.eventually_dvd {F I ι : Type} [OpField F] [Countable I] [Finite ι] {U : Ultrafilter I} {x : ι → I → F} {w : UltraPower F U} {t : ℝ}
    (d : ∀ a, w ∣ .mk U (x a)) (l : ‖w‖ < t) : ∀ᶠ i in U, ∃ z : F, ‖z‖ < t ∧ ∀ a, z ∣ x a i := by
  have := Fintype.ofFinite ι
  obtain ⟨w, rfl⟩ := UltraPower.mk_surjective U w
  choose v e using fun a => (UltraPower.mk_surjective U).exists.1 (d a)
  filter_upwards [((UltraPower.tendsto_rank U w).add (tendsto_finsetSum .univ fun a _ => UltraPower.tendsto_rank U (x a - w * v a))).eventually_lt_const
    (u := t) (by simpa [e])] with i h
  obtain ⟨y, k, n⟩ := exists_dvd_all .univ fun a => (x a - w * v a) i
  obtain ⟨z, p, q, m⟩ := exists_gcd (w i) y
  exact ⟨z, by linarith, fun a => by simpa using dvd_add ((Dvd.intro _ q).trans (k a (by simp))) ((Dvd.intro _ p).mul_right (v a i))⟩

theorem Diagonal.Seeds.exists_diagonal {α ι : Type} [Countable ι] {l : ℕ → Filter α} [∀ m, (l m).NeBot] (p : ι → ℕ → α → Prop) :
    ∃ x : ℕ → α, ∀ k, ∀ᶠ m in atTop, (∀ᶠ a in l m, p k m a) → p k m (x m) := by
  obtain ⟨f, inj⟩ := Countable.exists_injective_nat ι
  choose x h using fun m => (((finite_le_nat m).preimage inj.injOn).eventually_all.2 fun k _ =>
    eventually_imp_distrib_left.2 (id (α := ∀ᶠ a in l m, p k m a))).exists
  exact ⟨x, fun k => (eventually_ge_atTop (f k)).mono (h · k)⟩

namespace Diagonal.Seeds

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {A B C : Set F} {ε δ : ℝ}

variable (K) in
def Frac (ε : ℝ) (A B : Set F) : Prop := ∃ (l y : F) (γ : 𝔖), IsUnit l ∧ ‖y‖ ≤ ε ∧ ∀ a ∈ A, l * γ • a ∈ span Kᵐᵒᵖ B ⊔ ideal K y

namespace Frac

theorem weaken (h : Frac K ε A B) (l : ε ≤ δ) : Frac K δ A B := let ⟨a, y, γ, u, n, h⟩ := h; ⟨a, y, γ, u, n.trans l, h⟩

theorem trans : Frac K ε A B → Frac K δ B C → Frac K (ε + δ) A C := fun ⟨l, y, γ, u, n, h⟩ ⟨l', y', γ', u', n', k⟩ => by
  obtain ⟨w, a, b, s⟩ := exists_ideal_sup K (l' * γ' • y) y'
  refine ⟨l' * γ' • l, w, γ' * γ, u'.mul (u.map (MulSemiringAction.toRingHom 𝔖 F γ')), by grw [s, rank_mul_le_right, rank_smul, n, n'], fun x m => ?_⟩
  obtain ⟨c, i, z, e⟩ := mem_share.1 (h x m)
  rw [mul_smul, mul_assoc, ← smul_mul', eq_add_of_sub_eq e, smul_add, mul_add, smul_mul', ← mul_assoc]
  exact add_mem (mem_sup_right (a (dvd_mul_right ..))) (sup_le_sup_left b _ (span_le.2 (by rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact k x m) (mul_mem_span l' (copy_mem_span γ' i))))

theorem twist {l : F} (u : IsUnit l) (γ : 𝔖) (A : Set F) : Under K 0 A ((l * γ • ·) '' A) := let ⟨k, e⟩ := u.exists_left_inv
  .of (γ⁻¹ • k) γ⁻¹ fun a m => ⟨_, subset_span ⟨a, m, rfl⟩, by rw [← smul_mul', ← mul_assoc, e]; simp⟩

theorem exists_part (f : A.Finite) : Frac K ε A B → ∃ C : Set F, C.Finite ∧ C ⊆ span Kᵐᵒᵖ B ∧ Under K ε A C ∧ Under K ε C A := fun ⟨l, y, γ, u, n, h⟩ => by
  choose! b m d using fun a m => mem_share.1 (h a m)
  exact ⟨b '' A, f.image b, image_subset_iff.2 m, (twist u γ A).left ((Under.of_share (forall_mem_image.2 fun a i =>
    mem_share.2 ⟨_, subset_span (mem_image_of_mem b i), d a i⟩)).weaken n), l, y, γ, n, forall_mem_image.2 fun a i => ⟨a, subset_span i, dvd_sub_comm.1 (d a i)⟩⟩

theorem exists_whole (a : A.Finite) (b : B.Finite) : Frac K ε A B → ∃ C : Set F, C.Finite ∧ A ⊆ C ∧ Under K ε C B ∧ Under K 0 B C := by
  rintro ⟨_, y, γ, ⟨l, rfl⟩, n, h⟩
  refine ⟨A ∪ (γ⁻¹ • l⁻¹.1 * γ⁻¹ • ·) '' B, a.union (b.image _), subset_union_left, ⟨γ⁻¹ • l⁻¹.1, γ⁻¹ • (l⁻¹.1 * y), γ⁻¹, by grw [rank_smul, rank_mul_le_right, n], ?_⟩,
    (twist (l⁻¹.isUnit.map (MulSemiringAction.toRingHom 𝔖 F γ⁻¹)) γ⁻¹ B).right (.of_subset subset_union_right)⟩
  rintro x (m | ⟨x, m, rfl⟩)
  · obtain ⟨c, i, z, e⟩ := mem_share.1 (h x m)
    exact ⟨c, i, γ⁻¹ • z, by rw [← smul_mul' _ _ z, mul_assoc, ← e]; simp [mul_sub, smul_sub]⟩
  · exact ⟨x, subset_span m, by simp⟩

end Frac

end Diagonal.Seeds

namespace Model

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D D' R U U' V V' : P → ℝ} {ε δ : ℝ}

namespace Over.IsCleared

variable {Y : X.Over} {N N' : Set Y.Fn}

theorem sections_le_of_le (l : D ≤ D') : Y.secs D ≤ Y.secs D' := AddSubgroup.map_mono (Y.sec_le l)

theorem copy_mem (γ : 𝔖) {a y : Y.Fn} (m : a ∈ Y.secs V ⊔ ideal Y.C y) : γ • a ∈ Y.secs V ⊔ ideal Y.C (γ • y) :=
  let ⟨_, i, d⟩ := mem_share.1 m; mem_share.2 ⟨_, smul_mem_sections_of_mem γ i, smul_sub γ a _ ▸ map_dvd (MulSemiringAction.toRingHom 𝔖 Y.Fn γ) d⟩

theorem weaken (l : ε ≤ δ) (u : U ≤ U') (v : V ≤ V') : Y.IsCleared ε U V N → Y.IsCleared δ U' V' N :=
  fun ⟨σ, m, y, a, b, h⟩ => ⟨σ, sections_le_of_le u m, y, by linarith, b.trans l, fun x m => sup_le_sup_right (sections_le_of_le v) _ (h x m)⟩

theorem of_span (l : N' ⊆ span Y.Cᵐᵒᵖ N) : Y.IsCleared ε U V N → Y.IsCleared ε U V N' := fun ⟨σ, m, y, a, b, h⟩ => ⟨σ, m, y, a, b, fun _ m => ev_mul_mem h (l m)⟩

theorem image_smul (γ : 𝔖) : Y.IsCleared ε U V N → Y.IsCleared ε U V ((γ • ·) '' N) := fun ⟨σ, m, y, a, b, h⟩ =>
  let ⟨θ, e⟩ := exists_halves (F := Y.Fn) γ 1
  ⟨σ, m, θ • y, a, by rwa [rank_smul], forall_mem_image.2 fun x m => by simpa only [smul_mul', e, one_smul] using copy_mem θ (h x m)⟩

theorem exists_moved (J) : Y.IsCleared ε U V N → ∃ σ ∈ Y.secs U, ∃ y : Y.Fn, 1 - ε ≤ ‖σ‖ ∧ ‖y‖ ≤ ε ∧ ∀ a ∈ N, ev a * od (moveHom J σ) ∈ Y.secs V ⊔ ideal Y.C y := by
  rintro ⟨σ, m, y, a, b, h⟩
  obtain ⟨γ, k : moveHom J σ = _⟩ := exists_move_eq J σ
  obtain ⟨θ, e⟩ := exists_halves (F := Y.Fn) 1 γ
  exact ⟨σ, m, θ • y, a, by rwa [rank_smul], fun x m => by simpa only [smul_mul', e, one_smul, k] using copy_mem θ (h x m)⟩

theorem sup (h : Y.IsCleared ε U (D + U) N) (k : Y.IsCleared δ U' (D + U') N') : Y.IsCleared (ε + δ) (U + U') (D + (U + U')) (N ∪ N') := by
  obtain ⟨σ, m, y, a, b, h⟩ := h.exists_moved even
  obtain ⟨τ, n, z, a', b', k⟩ := k.exists_moved odd
  obtain ⟨w, u, v, s⟩ := exists_ideal_sup Y.C y z
  have right {x y t : Y.Fn} {V U} (m : x ∈ Y.secs V ⊔ ideal Y.C y) (n : t ∈ Y.secs U) : x * t ∈ Y.secs (V + U) ⊔ ideal Y.C y :=
    let ⟨_, i, d⟩ := mem_share.1 m; mem_share.2 ⟨_, mul_mem_sections_add i n, sub_mul x _ t ▸ d.mul_right t⟩
  refine ⟨ev σ * od τ, mul_mem_sections_add (move_mem_sections_of_mem _ m) (move_mem_sections_of_mem _ n), w, by linarith [rank_sylvester (ev σ) (od τ), norm_hom ev σ, norm_hom od τ], by linarith, ?_⟩
  rintro x (i | i)
  · rw [map_mul, ← mul_assoc, ← add_assoc]; exact sup_le_sup_left u _ (right (h x i) (move_mem_sections_of_mem _ (move_mem_sections_of_mem _ n)))
  · rw [(commute_evenEmbedding_oddEmbedding σ τ).eq, map_mul, ← mul_assoc, add_comm U, ← add_assoc]; exact sup_le_sup_left v _ (right (k x i) (move_mem_sections_of_mem _ (move_mem_sections_of_mem _ m)))

theorem prod : Y.IsCleared ε U V N → Y.IsCleared δ U' V' N' → Y.IsCleared (ε + δ) (U + U') (V + V') (tens N N') := fun ⟨σ, m, y, a, b, h⟩ ⟨τ, n, z, a', b', k⟩ => by
  obtain ⟨⟨w, u, v, s⟩, γ, e⟩ := And.intro (exists_ideal_sup Y.C (ev y) (od z)) (exists_middle Y.Fn)
  refine ⟨ev σ * od τ, mul_mem_sections_add (move_mem_sections_of_mem _ m) (move_mem_sections_of_mem _ n), γ • w, by linarith [rank_sylvester (ev σ) (od τ), norm_hom ev σ, norm_hom od τ],
    by grw [rank_smul, s, norm_hom, norm_hom, b, b'], fun _ mem => ?_⟩
  obtain ⟨x, i, x', j, rfl⟩ := mem_tens.1 mem
  obtain ⟨⟨β, i, d⟩, β', j, d'⟩ := And.intro (mem_share.1 (h x i)) (mem_share.1 (k x' j))
  rw [← e]
  refine copy_mem γ (mem_share.2 ⟨ev β * od β', mul_mem_sections_add (move_mem_sections_of_mem _ i) (move_mem_sections_of_mem _ j),
    (dvd_add (u ((map_dvd ev d).mul_right (od (ev x' * od τ)))) (v ((map_dvd od d').mul_right (ev β)))).trans (dvd_of_eq ?_)⟩)
  rw [← (commute_evenEmbedding_oddEmbedding β _).eq, map_sub, map_sub, sub_mul, mul_sub, sub_add_sub_cancel]

end Over.IsCleared

variable {N N' : Set X.F} {Q T : ∀ n, Val (X.E n) → ℝ}

namespace IsSystem

theorem mono (h : X.IsSystem ε D N) (l : ε ≤ δ) (k : D ≤ D' := by exact le_rfl) : X.IsSystem δ D' N :=
  have := smul_le_smul_of_nonneg_right l X.first_nonneg; ⟨h.1, h.2.weaken l this (add_le_add k this)⟩

theorem of_span (h : X.IsSystem ε D N) (f : N'.Finite) (l : N' ⊆ span X.kᵐᵒᵖ N) : X.IsSystem ε D N' :=
  ⟨f, h.2.of_span (image_subset_iff.2 fun _ m => map_mem_span X.self.full.change.j.toRingHom X.self.embed.toRingHom.toAddMonoidHom
    (fun a x => (map_mul X.self.embed x _).trans (congrArg _ (X.self.full.change.const a))) (l m))⟩

theorem subset (h : X.IsSystem ε D N) (l : N' ⊆ N) : X.IsSystem ε D N' := h.of_span (h.1.subset l) (l.trans subset_span)

theorem congr (h : X.IsSystem ε D N) (f : N'.Finite) {y : X.F} (n : ‖y‖ ≤ δ) (l : ∀ a ∈ N', a ∈ span X.kᵐᵒᵖ N ⊔ ideal X.k y) : X.IsSystem (ε + δ) D N' := by
  choose! b m e using fun a m => mem_share.1 (l a m)
  have := smul_le_smul_of_nonneg_right (le_add_of_nonneg_right (a := ε) ((norm_nonneg y).trans n)) X.first_nonneg
  exact ⟨f, ((h.of_span (f.image b) (image_subset_iff.2 m)).2.congr ((X.self.embed.rank_map y).trans_le n) (forall_mem_image.2 fun a i =>
    ⟨_, mem_image_of_mem _ (mem_image_of_mem b i), map_sub X.self.embed a _ ▸ map_dvd _ (e a i)⟩)).weaken le_rfl this (add_le_add le_rfl this)⟩

theorem copy (h : X.IsSystem ε D N) (γ : 𝔖) : X.IsSystem ε D ((γ • ·) '' N) := ⟨h.1.image _, by simpa only [image_image, map_smul] using h.2.image_smul γ⟩

protected theorem move (h : X.IsSystem ε D N) (J) : X.IsSystem ε D (move J '' N) := let ⟨γ, e⟩ := exists_move_on J h.1.countable; image_congr e ▸ h.copy γ

theorem union (h : X.IsSystem ε D N) (k : X.IsSystem δ D N') : X.IsSystem (ε + δ) D (N ∪ N') := ⟨h.1.union k.1, by rw [add_smul, image_union]; exact h.2.sup k.2⟩

protected theorem tens (h : X.IsSystem ε D N) (k : X.IsSystem δ D' N') : X.IsSystem (ε + δ) (D + D') (tens N N') :=
  ⟨finite_tens h.1 k.1, by rw [add_smul, image_tens, add_add_add_comm]; exact h.2.prod k.2⟩

end IsSystem

theorem hasBasis_systems (D) : (X.systems D).HasBasis (0 < ·) fun ε => {N | X.IsSystem ε D N} :=
  hasBasis_biInf_principal' (fun _ p _ q => ⟨_, lt_min p q, fun _ h => IsSystem.mono h (min_le_left ..), fun _ h => IsSystem.mono h (min_le_right ..)⟩) ⟨1, one_pos⟩

theorem eventually_isSystem (D) (p : 0 < ε) : ∀ᶠ N in X.systems D, X.IsSystem ε D N := (hasBasis_systems D).mem_of_mem p

instance : (X.systems D).IsCountablyGenerated := ((hasBasis_systems D).to_hasBasis (p' := fun _ : ℕ => True) (s' := fun n => {N | X.IsSystem (1 / (n + 1)) D N})
  (fun _ p => (exists_nat_one_div_lt p).imp fun _ l => ⟨trivial, fun _ h => IsSystem.mono h l.le⟩) fun _ _ => ⟨_, Nat.one_div_pos_of_nat, subset_rfl⟩).isCountablyGenerated

theorem systems_mono : Monotone X.systems := fun _ _ l => iInf₂_mono fun _ _ => principal_mono.2 fun _ h => IsSystem.mono h le_rfl l

theorem systems_finite (D) : ∀ᶠ N in X.systems D, N.Finite := (eventually_isSystem D one_pos).mono fun _ h => h.1

section

variable {α : Type*} {l : Filter α} {A B : α → Set X.F}

theorem tendsto_systems : Tendsto A l (X.systems D) ↔ ∀ ε > 0, ∀ᶠ a in l, X.IsSystem ε D (A a) := (hasBasis_systems D).tendsto_right_iff

variable (h : Tendsto A l (X.systems D))
include h

theorem systems_of (k : ∀ᶠ a in l, ∀ ε, X.IsSystem ε D (A a) → X.IsSystem ε D (B a)) : Tendsto B l (X.systems D) :=
  tendsto_systems.2 fun ε p => (tendsto_systems.1 h ε p).mp (k.mono fun _ k => k ε)

theorem systems_span (k : ∀ᶠ a in l, (B a).Finite ∧ B a ⊆ span X.kᵐᵒᵖ (A a)) : Tendsto B l (X.systems D) := systems_of h (k.mono fun _ k _ h => h.of_span k.1 k.2)

theorem systems_copy (γ : α → 𝔖) : Tendsto (fun a => (γ a • ·) '' A a) l (X.systems D) := systems_of h (.of_forall fun _ _ h => h.copy _)

theorem systems_move (J) : Tendsto (move J '' A ·) l (X.systems D) := systems_of h (.of_forall fun _ _ h => h.move _)

theorem systems_union (k : Tendsto B l (X.systems D)) : Tendsto (fun a => A a ∪ B a) l (X.systems D) := tendsto_systems.2 fun ε p =>
  ((tendsto_systems.1 h _ (half_pos p)).and (tendsto_systems.1 k _ (half_pos p))).mono fun _ h => add_halves ε ▸ h.1.union h.2

theorem systems_tens (k : Tendsto B l (X.systems D')) : Tendsto (fun a => tens (A a) (B a)) l (X.systems (D + D')) := tendsto_systems.2 fun ε p =>
  ((tendsto_systems.1 h _ (half_pos p)).and (tendsto_systems.1 k _ (half_pos p))).mono fun _ h => add_halves ε ▸ h.1.tens h.2

end

theorem self_pad (n Q i) : (X.self.variety n).pad Q i = (X.chart n).variety.pad Q i := ((X.chart n).pad_map (K := X.k) (K' := X.k) (.id _) Q i).trans (image_id _)

theorem self_sections (n Q) : (X.self.variety n).sections Q = (X.chart n).variety.sections Q := by
  have this (t N i) : (X.self.variety n).defect Q t N i = (X.chart n).variety.defect Q t N i := by rw [Pads.defect, self_pad, self_pad]; rfl
  exact congrArg (fun f : ℝ → Set X.F → ℕ → ℝ => 𝓟 {N | N.Finite} ⊓ ⨅ t > 0, ⨅ ε > 0, 𝓟 {N | ∀ᶠ i in late, f t N i ≤ ε}) (funext₃ this)

theorem sections_le_systems {n Q} (q : IsPolytope Q) : (X.chart n).variety.sections Q ≤ X.systems (Q ∘ X.val n) := (hasBasis_systems (X := X) _).ge_iff.2 fun ε p => by
  obtain ⟨δ, z, h⟩ := X.self.terms_cleared (X.isConvex q) (X.isBig_first.smul p).1 (X.isBig_first.smul p).3 p
  exact self_sections n Q ▸ ((X.self.variety n).eventually_finite Q).and (h n Q q fun p => le_add_of_nonneg_right (mul_pos z (X.weak_pos p)).le)

theorem Near.eventually_sections (q : X.Near D Q) {W} (m : W ∈ X.systems D) : ∀ᶠ n in late, W ∈ (X.chart n).variety.sections (Q n) := by
  obtain ⟨ε, p, sub⟩ := (hasBasis_systems (X := X) D).mem_iff.1 m
  obtain ⟨δ, z, h⟩ := X.self.terms_cleared q.1 (X.isBig_first.smul p).1 (X.isBig_first.smul p).3 p
  exact (q.3 δ z).mono fun n l => mem_of_superset (self_sections (X := X) n _ ▸ ((X.self.variety n).eventually_finite _).and
    (h n _ (q.2 n) fun p => by linarith [(abs_le.1 (l p)).2])) sub

variable (X Q) in
abbrev tailChartSectionSet (q : ℕ × ℕ) : Set X.F := (X.chart q.1).variety.pad (Q q.1) q.2

variable (X) in
abbrev tailChartUnit (q : ℕ × ℕ) : ℝ := (X.chart q.1).κ q.2

theorem tailChartUnit_pos (q) : 0 < X.tailChartUnit q := Nat.cast_pos.2 ((X.chart q.1).κ_pos q.2)

theorem Near.tendsto_pad (q : X.Near D Q) : Tendsto (X.tailChartSectionSet Q) iteratedPairUltrafilter (X.systems D) :=
  fun _ m => (q.eventually_sections m).mono fun n h => (X.chart n).variety.tendsto_pad _ h

theorem Near.eventually_few_tailChartSectionSet (q : X.Near D Q) (p : 0 < ε) : ∀ᶠ i in iteratedPairUltrafilter, HasFewFunctions X.k ε (X.tailChartUnit i * (X.vol D + ε)) (X.tailChartSectionSet Q i) :=
  (q.tendsto.eventually_le_const (lt_add_of_pos_right _ (half_pos p))).mono fun n l =>
    (Blur.True.stable_close ((X.chart n).even _ (q.2 n)) ENNReal.toReal_nonneg (half_pos p)).mono fun i h =>
      HasFewFunctions.weaken (ε := ε / 2) (r := X.tailChartUnit (n, i) * ((X.chart n).variety.vol (Q n) + ε / 2)) (by simpa [HasFewFunctions, Close] using h) (half_le_self p.le)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem Near.eventually_le_excess_tailChartSectionSet (q : X.Near D Q) {v : ℝ} (z : 0 < v) (l : v < X.vol D) (p : 0 < ε) : ∀ᶠ i in iteratedPairUltrafilter, 1 - ε ≤ excess X.k (X.tailChartUnit i * v) (X.tailChartSectionSet Q i) ∅ :=
  (q.tendsto.eventually_const_le l).mono fun n l => Blur.True.stable_lower ((X.chart n).even _ (q.2 n)) z l (sub_lt_self 1 p)

theorem systems_near (c : IsConvex D) (r : IsConvex R) (p : 0 < ε) : ∀ᶠ N : Set X.F in X.systems D, ∃ (s : N → X.self.Ring) (w : X.self.Fn), ‖w‖ < ε ∧
    (∀ a : N, w ∣ X.self.embed a.1 - X.self.fn (s a)) ∧ Rk (⨆ a, (Free.Γ X.self R).map (Free.op X.self (s a))) (Free.Γ X.self (D + R)) ≤ .ofReal ε := by
  have dr := Divisors.add_mem c r
  obtain ⟨η, gap, z : 0 < η⟩ := ((Free.eventually_gap X.self dr (half_pos p)).and eventually_mem_nhdsWithin).exists
  obtain ⟨M, pos, le⟩ := X.exists_le_weak X.isConvex_first
  obtain ⟨δ, q, l⟩ := exists_between (lt_min (div_pos z pos) (half_pos p))
  have small p : δ * X.first p ≤ η * X.weak p := by have := X.weak_pos p; grw [le_abs_self (X.first p), le, l, min_le_left]; field_simp; rfl
  filter_upwards [eventually_isSystem D q] with N h
  obtain ⟨_, ⟨τ, m, rfl⟩, -, y, large : _ ≤ ‖X.self.fn τ‖, n, e⟩ := h.2.fresh (h.1.image _).countable countable_empty
  obtain ⟨γ, null, σ, eσ⟩ := Free.exists_unit τ
  obtain ⟨w, u, v, sum⟩ := exists_ideal_sup X.self.C y (X.self.fn (X.self.const γ))
  have this (a : N) : ∃ β ∈ X.self.all.sec (D + δ • X.first), w ∣ X.self.fn σ * X.self.embed a - X.self.fn β := by
    obtain ⟨_, ⟨β, m, rfl⟩, d⟩ := mem_share.1 (e _ ⟨a, a.2, rfl⟩)
    exact ⟨β, m, by rw [eσ, map_add, add_mul, add_sub_right_comm]; exact dvd_add (u d) (v (dvd_mul_right ..))⟩
  choose β mβ e using this
  refine ⟨(↑σ⁻¹ * β ·), X.self.fn ↑σ⁻¹ * w, ?_, fun a => ?_, ?_⟩
  · grw [rank_mul_le_right, sum, Over.fn_const, OpHom.rank_map]; linarith [min_le_right (η / M) (ε / 2)]
  · simpa only [mul_sub, ← mul_assoc, ← map_mul, σ.inv_mul, map_one, one_mul] using mul_dvd_mul_left (X.self.fn ↑σ⁻¹) (e a)
  rw [← add_halves ε, ENNReal.ofReal_add (half_pos p).le (half_pos p).le]
  refine (Rk.triangle _ ((Free.Γ X.self (D + R)).map (Free.op X.self ↑σ⁻¹)) _).trans (add_le_add ?_ ((Free.defect_inv dr σ).trans_le ?_))
  · simp only [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, ← Submodule.map_iSup]
    exact (Rk.map_le ..).trans ((Rk.mono_left (iSup_le fun a => Free.map_Γ_le (mβ a) R)).trans
      (gap _ (Divisors.add_mem (Divisors.add_mem c (X.isBig_first.smul q).1) r) fun p => by dsimp; linarith [small p]))
  grw [eσ, ← sub_neg_eq_add τ, Free.defect_sub, Free.defect_le m, Free.defect_le (neg_mem (Free.const_mem X.self γ)), zero_add, Rk.self, add_zero]
  exact gap _ (Divisors.add_mem (X.isBig_first.smul q).1 dr) fun p => by dsimp; linarith [small p]

theorem systems_defect (q : X.Near D Q) (r : X.Near R T) (big : 0 < X.vol R) (p : 0 < ε) : ∀ᶠ N in X.systems D, ∀ᶠ i in iteratedPairUltrafilter,
    excess X.k (X.tailChartUnit i) (tens N (X.tailChartSectionSet T i)) (od '' X.tailChartSectionSet (Q + T) i) < ε := by
  obtain ⟨θ, z, small⟩ := exists_pos_mul_lt p (X.vol R + 2)
  filter_upwards [systems_near q.1 r.1 (lt_min z (half_pos (mul_pos big z))), systems_finite D] with N ⟨s, w, n, e, l⟩ f
  have := f.fintype
  refine eventually_pair_iff_eventually_eventually.2 ?_
  filter_upwards [(X.self.tower.tendsto r).eventually (Ioo_mem_nhds big (lt_add_one _)), (Over.tendsto_system r (q.add r) s).eventually_lt
    (ENNReal.tendsto_ofReal ((X.self.tower.tendsto r).mul_const θ)) (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos big z)).2
      (min_lt_of_right_lt (half_lt_self (mul_pos big z))))),
    eventually_dvd (x := fun (a : N) n => UltraPower.diag late a.1 - s a n) (fun a => (e a).trans (map_sub (UltraPower.mk late) _ (s a)).symm.dvd)
      (n.trans_le (min_le_left ..))] with n vol l ⟨w, small, e⟩
  choose t k using fun a => UltraPower.mk_surjective late (s a n)
  simp only [← k] at l e
  obtain ⟨j, h, w, small, e⟩ := ((eventually_pair_iff_eventually_eventually.1 (Free.eventually_excess_lt ((X.chart n).map X.self.change) (r.2 n) ((q.add r).2 n) vol.1 l)).and
    (eventually_dvd (x := fun (a : N) j => a.1 - t a j) (fun a => (e a).trans (map_sub (UltraPower.mk late) _ (t a)).symm.dvd) small)).exists
  filter_upwards [h] with i h
  rw [self_pad, self_pad] at h
  refine (excess_triangle _ (tens (range (t · j)) (X.tailChartSectionSet T (n, i))) _).trans_lt (lt_of_le_of_lt (add_le_add ((excess_le_norm (y := ev w) ?_).trans
    ((norm_hom ev w).trans_le small.le)) ((excess_le_mul (c := X.vol R + 1) (by linarith)).trans (mul_le_mul_of_nonneg_left (le_trans ?_ h.le) (by linarith))))
    (by linarith))
  · exact tens_subset.2 fun a m x i => mem_share.2 ⟨_, subset_span (mul_mem_tens ⟨⟨a, m⟩, rfl⟩ i), by simpa only [map_sub, sub_mul] using (map_dvd ev (e ⟨a, m⟩)).mul_right (od x)⟩
  · exact excess_mono (mul_le_mul_of_nonneg_left vol.2.le (Nat.cast_nonneg _)) le_rfl le_rfl

theorem systems_fraction (q : X.Near D Q) (r : X.Near R T) (big : 0 < X.vol R) (p : 0 < ε) : ∀ᶠ N in X.systems D, ∀ᶠ i in iteratedPairUltrafilter,
    ∃ σ ∈ span X.kᵐᵒᵖ (X.tailChartSectionSet T i ∪ 1), IsUnit σ ∧ ∃ (γ : 𝔖) (y : X.F), ‖y‖ ≤ ε ∧ ∀ a ∈ N, ev a * od σ ∈ span X.kᵐᵒᵖ ((γ • ·) '' X.tailChartSectionSet (Q + T) i) ⊔ ideal X.k y := by
  have third : 0 < ε / 3 := by positivity
  obtain ⟨m, pos, inv⟩ := Real.exists_nat_pos_inv_lt third
  obtain ⟨θ, z, small⟩ := exists_pos_mul_lt third (m + 1 : ℝ)
  obtain ⟨v, v0, l⟩ := exists_between (lt_min big one_pos)
  filter_upwards [systems_defect q r big (mul_pos v0 z), systems_finite D] with N h f
  filter_upwards [h, r.eventually_le_excess_tailChartSectionSet v0 (lt_min_iff.1 l).1 third] with i h rich
  obtain ⟨σ, a, b, γ, y, n, e⟩ := exists_unit_denominator (θ := θ) f (Pads.finite_pad ..) (Pads.finite_pad ..) (mul_pos (tailChartUnit_pos i) v0)
    ((excess_le_mul ((one_le_inv₀ v0).2 (lt_min_iff.1 l).2.le)).trans_lt (by rw [mul_inv_cancel_right₀ v0.ne', inv_mul_lt_iff₀ v0]; exact h)) pos
  exact ⟨σ, a, b, γ, y, by linarith, e⟩

theorem systems_frac (q : X.Near D Q) (r : X.Near R T) (big : 0 < X.vol R) (p : 0 < ε) : ∀ᶠ N in X.systems D, ∀ᶠ i in iteratedPairUltrafilter, Frac X.k ε N (X.tailChartSectionSet (Q + T) i) := by
  filter_upwards [systems_fraction q r big p, systems_finite D] with N h f
  filter_upwards [h] with i ⟨σ, _, u, γ, y, n, e⟩
  obtain ⟨θ, k⟩ := exists_move_on even f.countable
  refine ⟨γ⁻¹ • od σ, γ⁻¹ • y, γ⁻¹ * θ, (u.map od).map (MulSemiringAction.toRingHom 𝔖 X.F γ⁻¹), by rwa [rank_smul], fun a m => ?_⟩
  obtain ⟨c, i, z, e⟩ := mem_share.1 (e a m)
  refine mem_share.2 ⟨γ⁻¹ • c, by simpa [image_image] using copy_mem_span γ⁻¹ i, γ⁻¹ • z, ?_⟩
  rw [mul_smul, ← k a m, ← smul_mul', ← smul_mul', ← smul_sub, ← e, (commute_evenEmbedding_oddEmbedding a σ).eq]; rfl

theorem exists_universal (c : IsConvex D) : ∃ A : ℕ → Set X.F, (∀ m, (A m).Finite) ∧ Tendsto A atTop (X.systems (D + X.first + X.first)) ∧
    ∀ ε > 0, ∀ᶠ N in X.systems D, ∀ᶠ m in atTop, Frac X.k ε N (A m) := by
  obtain ⟨⟨Q, q⟩, T, r⟩ := And.intro (X.exists_near c) (X.exists_near X.isConvex_first)
  obtain ⟨x, h⟩ := exists_diagonal (l := fun _ => iteratedPairUltrafilter) fun (k : ℕ × Option (ℕ × ℕ)) _ i =>
    k.2.elim (X.IsSystem (1 / (k.1 + 1)) (D + X.first + X.first)) (Frac X.k (1 / (k.1 + 1)) <| X.tailChartSectionSet (Q + T) ·) (X.tailChartSectionSet (Q + T + T) i)
  refine ⟨(X.tailChartSectionSet (Q + T + T) <| x ·), fun _ => Pads.finite_pad .., tendsto_systems.2 fun ε p => ?_, fun ε p => ?_⟩
  · obtain ⟨n, l⟩ := exists_nat_one_div_lt p
    exact (h (n, none)).mono fun m h => IsSystem.mono (h (((q.add r).add r).tendsto_pad (eventually_isSystem _ Nat.one_div_pos_of_nat))) l.le
  obtain ⟨n, l⟩ := exists_nat_one_div_lt (half_pos p)
  filter_upwards [systems_frac q r X.vol_first (half_pos p)] with N a
  obtain ⟨i, a, b⟩ := (a.and ((q.add r).tendsto_pad.eventually (systems_frac (q.add r) r X.vol_first (Nat.one_div_pos_of_nat (n := n))))).exists
  exact (h (n, some i)).mono fun m h => (a.trans (h b)).weaken (by linarith)

end Model

end FormsAsCovers.Summit
