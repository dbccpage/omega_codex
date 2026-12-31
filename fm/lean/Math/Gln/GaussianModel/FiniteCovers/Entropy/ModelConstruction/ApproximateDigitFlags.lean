import Gln.GaussianModel.FiniteCovers.Entropy.ModelConstruction.SampleReadings
import Gln.GaussianModel.FiniteCovers.Entropy.Hash

noncomputable section
namespace FiniteCoverTheory.Entropy.Build
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Function ProbabilityTheory Real Set Filter

variable {L : Lin} [World L] {ℓ s : ℕ} {α β Ω : Type} [Fintype Ω] {S T : Finset Reg} {η : ℝ}

abbrev list (s : ℕ) (k : Ω → α) (z : Fin s → Ω) (i : Fin s) : α := k (z i)

theorem ent_list [Nonempty Ω] (k : Ω → α) : ent (list s k) = s * ent k := (ent_pi fun _ : Fin s => k).trans (by simp)

theorem gap_congr_right {γ : Type} (h : Ω → γ) {k : Ω → α} {k' : Ω → β} (e : ∀ x y, k x = k y ↔ k' x = k' y) : gap h k = gap h k' := by
  rw [gap, gap, given_congr (k' := h) (fun _ _ _ => .rfl) e, given_congr (c' := h) (fun x y _ => e x y) fun _ _ => .rfl]

def Enough (ℓ : ℕ) (Ω : Type) [Fintype Ω] (s : ℕ) (η : ℝ) : Prop := ∀ {α β : Type} (k : Ω → α) (k' : Ω → β),
  ∃ (m m' : ℕ) (h : (Fin s → Ω) → Fin m → Fin ℓ) (h' : (Fin s → Ω) → Fin m' → Fin ℓ),
    Uniform (fun x => (h x, h' x)) ∧ given h (list s k) ≤ η ^ 2 * s ∧ gap h' (list s k') ≤ η ^ 2 * s ∧
      gap (fun x => (h x, h' x)) (list s fun x => (k x, k' x)) ≤ η ^ 2 * s

variable [two : Fact (1 < ℓ)]

theorem eventually_enough (S : Finset Reg) (p : 0 < η) : ∀ᶠ s in atTop, Enough ℓ (S → Fin ℓ) s η := by
  filter_upwards [eventually_all.2 fun k : (S → Fin ℓ) → Set (S → Fin ℓ) => eventually_all.2 fun k' : (S → Fin ℓ) → Set (S → Fin ℓ) =>
    eventually_hash two.out (w := S.card) (by simp) k k' (sq_pos_of_pos p)] with s H α β k k'
  have e {α : Type} (k : (S → Fin ℓ) → α) x y : k ⁻¹' {k x} = k ⁻¹' {k y} ↔ k x = k y := ⟨fun e => e.subset rfl, fun e => by rw [e]⟩
  obtain ⟨m, m', h, h', u, a, b, c⟩ := H (fun x => k ⁻¹' {k x}) fun x => k' ⁻¹' {k' x}
  refine ⟨m, m', h, h', u, (given_congr (fun _ _ _ => .rfl) ?_).trans_le a, (gap_congr_right _ ?_).trans_le b, (gap_congr_right _ ?_).trans_le c⟩ <;>
    simp [funext_iff, e]

theorem uniform_left {A B : Type} [Fintype A] [Fintype B] [Nonempty B] {h : Ω → A} {h' : Ω → B} (u : Uniform fun x => (h x, h' x)) : Uniform h :=
  fun g => (u (g ·.1)).trans (uniform_fst g)

theorem uniform_right {A B : Type} [Fintype A] [Fintype B] [Nonempty A] {h : Ω → A} {h' : Ω → B} (u : Uniform fun x => (h x, h' x)) : Uniform h' :=
  fun g => (u (g ·.2)).trans (uniform_snd g)

structure Normal (η v : ℝ) (y : L.SubspaceFlag) : Prop where
  neutral : y.In (Neutral ·)
  law : ∃ w : ℝ, |w - v| ≤ 2 * η ^ 2 ∧ y.law = gaussianReal 0 w.toNNReal

variable (R : SitedCharts L ℓ (Reg × ℕ))

def Approx (s : ℕ) (η : ℝ) (k : (T → Fin ℓ) → α) (y : L.SubspaceFlag) : Prop :=
  ∃ (β : Type) (h : (Fin s → T → Fin ℓ) → β) (m : ℕ), Level h m ∧ gap h (list s k) ≤ η ^ 2 * s ∧ plus R h = y

variable {k : (T → Fin ℓ) → α} {k' : (T → Fin ℓ) → β} {y z : L.SubspaceFlag}

theorem abs_ent_sub {h : (Fin s → T → Fin ℓ) → β} (g : gap h (list s k) ≤ η ^ 2 * s) : |ent h - s * ent k| ≤ η ^ 2 * s :=
  ent_list k ▸ (abs_ent_sub_le ..).trans g

theorem abs_div_sub (p : 0 < s) {a v : ℝ} (h : |a - s * v| ≤ 2 * η ^ 2 * s) : |a / s - v| ≤ 2 * η ^ 2 := by
  have : (0 : ℝ) < s := mod_cast p
  rwa [div_sub' this.ne', abs_div, abs_of_pos this, div_le_iff₀ this]

namespace Approx
variable {R} (a : Approx R s η k y)
include a

omit two in
theorem congr (e : ∀ x y, k x = k y ↔ k' x = k' y) : Approx R s η k' y := by
  obtain ⟨_, h, m, r, g, rfl⟩ := a
  exact ⟨_, h, m, r, (gap_congr_right _ (by simp [funext_iff, e])).trans_le g, rfl⟩

theorem near (b : Approx R s η k z) (p : 0 ≤ η) : d2 y z ≤ 4 * η := by
  obtain ⟨_, h, m, r, g, rfl⟩ := a
  obtain ⟨_, h', m', r', g', rfl⟩ := b
  have key {c : ℝ} (l : c ≤ gap h h') : √(c / s) ≤ 2 * η := (sqrt_le_left (by positivity)).2 <| div_le_of_le_mul₀ (by simp) (by positivity) <| by
    linarith [gap_triangle h (list s k) h', gap_comm h' (list s k), gap_nonneg h (list s k)]
  linarith [d2_plus R r r', key (given_le_gap h h'), key (gap_comm h h' ▸ given_le_gap h' h)]

theorem gate (σ : Equiv.Perm (T → Fin ℓ)) : Approx R s η (fun z => k (σ.symm z)) (R.gate (lift s σ) • y) := by
  obtain ⟨_, h, m, r, g, rfl⟩ := a
  exact ⟨_, _, m, (gate_smul_plus R r σ).1, ((uniform_equiv (.piCongrRight fun _ => σ.symm)).gap_eq h (list s k)).trans_le g, (gate_smul_plus R r σ).2.symm⟩

theorem normal (p : 0 < s) : Normal η (ent k) y := by
  obtain ⟨_, h, m, r, g, rfl⟩ := a
  exact ⟨neutral_plus R r, _, abs_div_sub p (by linarith [abs_ent_sub g, gap_nonneg h (list s k)]), law_plus R r⟩

theorem normal_minus (p : 0 < s) : Normal η (given id k) (y + minus R T s) := by
  obtain ⟨_, h, m, r, g, rfl⟩ := a
  refine ⟨(neutral_plus R r).add (neutral_minus R) (isLat_class _) (closed_neutral _), _, abs_div_sub p ?_, law_minus R r⟩
  rw [given_id, given_id, ← ent_id, ← ent_id, show ent (id : (Fin s → T → Fin ℓ) → _) = _ from ent_list id]
  have := abs_le.1 (abs_ent_sub g)
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

end Approx

theorem exists_approx (sub : S ⊆ T) (H : Enough ℓ (S → Fin ℓ) s η) (d : DependsOn k {r : T | r.1 ∈ S}) :
    (∃ y, Approx R s η k y ∧ y.In (On (R.site '' (Prod.fst ⁻¹' S)) ·)) ∧
      ∃ y, Approx R s η (fun z => (k z, fun r : {r : T // r.1 ∉ S} => z r)) y ∧ (y + minus R T s).In (On (R.site '' (Prod.fst ⁻¹' S)) ·) := by
  let l : Lens (Fin s → T → Fin ℓ) (Fin s → S → Fin ℓ) :=
    ⟨fun z i r => z i ⟨r, sub r.2⟩, fun a z i r => if m : r.1 ∈ S then a i ⟨r, m⟩ else z i r, by simp, by simp, by simp +contextual⟩
  let k₀ (a : S → Fin ℓ) := k fun r => if m : r.1 ∈ S then a ⟨r, m⟩ else Classical.arbitrary _
  obtain ⟨_, m, _, h, u, -, g, -⟩ := H k₀ k₀
  have r : Level h m := level_of_uniform (uniform_right u) (by simp)
  have e : (fun z => list s k₀ (l.get z)) = list s k := funext₂ fun z i => d fun r m => dite_eq_left m
  rw [← l.uniform.gap_eq, e] at g
  have le : R.site '' digits S s ⊆ R.site '' (Prod.fst ⁻¹' S) := image_mono fun p m => (mem_digits.1 m).1
  refine ⟨⟨_, ⟨_, _, m, r, g, rfl⟩, fun t => On.mono (on_plus R (h := fun z => h (l.get z)) r (dependsOn_samples h) t) le⟩, ?_⟩
  let h' z := (h (l.get z), list s (fun z (r : {r : T // r.1 ∉ S}) => z r) z)
  obtain ⟨⟨m', r'⟩, o⟩ := on_forget R (k' := fun x => h' (samples T s x)) (D' := digits T s) r (dependsOn_samples h)
    (Finset.product_subset_product_left sub) fun x y => Prod.ext_iff.trans <| and_congr_right'
      ⟨fun e p m => by
        obtain ⟨a, b⟩ := Finset.mem_sdiff.1 m
        rw [mem_digits] at a b
        exact congrFun₂ e ⟨p.2, a.2⟩ ⟨⟨p.1, a.1⟩, fun m => b ⟨m, a.2⟩⟩, fun e => funext₂ fun i r => e (by simp [r.2])⟩
  refine ⟨_, ⟨_, h', m', r', ?_, rfl⟩, plus_add_minus R h' ▸ fun t => On.mono (on_smul o _ t) le⟩
  rw [gap_congr_right (k' := fun z => (list s k z, (h' z).2)) _ (by simp [h', funext_iff, forall_and])]
  exact (gap_pair_le ..).trans (by simpa [gap, h'] using g)

theorem exists_approx_part (p : 0 < s) (pos : 0 ≤ η) (H : Enough ℓ (T → Fin ℓ) s η) (k : (T → Fin ℓ) → α) (k' : (T → Fin ℓ) → β) :
    ∃ y z, Normal η (given k k') y ∧ y.In (On (range R.site) ·) ∧ Approx R s η k' z ∧ Approx R s η (fun x => (k x, k' x)) (y + z) ∧
      Free y z ∧ Free z (y + z + minus R T s) ∧ y + (z + minus R T s) = y + z + minus R T s ∧
        ∀ x, Approx R s η k x → d2 y x ≤ √(info k k') + 4 * η := by
  obtain ⟨m, m', h, h', u, a, b, c⟩ := H k k'
  have r : Level h m := level_of_uniform (uniform_left u) (by simp)
  have r' : Level h' m' := level_of_uniform (uniform_right u) (by simp)
  have both : Level _ (m + m') := level_of_uniform u (by simp [pow_add])
  obtain ⟨free, assoc, sum⟩ := free_plus R r r' both
  have size : |ent h - s * given k k'| ≤ 2 * η ^ 2 * s := by
    have b := abs_le.1 (abs_ent_sub b)
    have c := abs_le.1 (abs_ent_sub c)
    rw [ent_level r'] at b; rw [ent_level both, Nat.cast_add] at c
    rw [ent_level r, given, abs_le]; constructor <;> linarith [b.1, b.2, c.1, c.2]
  refine ⟨plus R h, plus R h', ⟨neutral_plus R r, _, abs_div_sub p size, law_plus R r⟩, image_univ ▸ on_plus R r (dependsOn_univ _),
    ⟨_, _, _, r', b, rfl⟩, ⟨_, _, _, both, c, sum.symm⟩, free, sum ▸ free_minus R r' both fun _ _ e => congrArg Prod.snd e, assoc, ?_⟩
  rintro _ ⟨_, f, _, r₀, g, rfl⟩
  have l : given h f ≤ 2 * η ^ 2 * s := by linarith [given_triangle h (list s k) f, given_le_gap (list s k) f, gap_comm f (list s k)]
  have e : 0 ≤ η ^ 2 * s := by positivity
  have x : √(given h f / s) ≤ 3 / 2 * η := (sqrt_le_left (by positivity)).2 (div_le_of_le_mul₀ (by simp) (by positivity) (by linarith))
  have y : √(given f h / s) ≤ √(info k k') + 5 / 2 * η := (sqrt_le_left (by positivity)).2 <| div_le_of_le_mul₀ (by simp) (by positivity) <| by
    have : 0 ≤ √(info k k') * η * s := by positivity
    rw [add_sq, sq_sqrt (info_nonneg k k'), given_swap]; nth_rw 1 [info]
    linarith [(abs_le.1 size).1, (abs_le.1 (abs_ent_sub g)).2]
  linarith [d2_plus R r r₀]

end FiniteCoverTheory.Entropy.Build
