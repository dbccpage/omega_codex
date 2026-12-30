import Gln.GaussianModel.FiniteCovers.Entropy.ModelConstruction.ApproximateDigitFlags
import Gln.GaussianModel.FiniteCovers.Entropy.FlagSupport
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Transport

noncomputable section
namespace FiniteCoverTheory.Entropy.Build
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Function Set

variable {L : Lin} [World L] {ℓ : ℕ} {α : Type} {S T : Finset Reg}

variable (L) in
structure Rough (u : Reg × ℕ ↪ Site) (T : Finset Reg) (η : ℝ) where
  Near : Bool → Setoid State → L.SubspaceFlag → Prop
  gate : Gates → Aut L
  gate_mul {γ δ : Gates} : ActsOn T γ.1 → ActsOn T δ.1 → gate (γ * δ) = gate γ * gate δ
  on_gate {S : Finset Reg} {γ : Gates} : S ⊆ T → ActsOn S γ.1 → On (u '' (Prod.fst ⁻¹' S)) (Aut.graph (gate γ))
  near {b E y z} : Near b E y → Near b E z → d2 y z ≤ 4 * η
  move {b E y} {γ : Gates} : ActsOn T γ.1 → Near b E y → Near b (E.comap γ.1.symm) (gate γ • y)
  exists_flag {α : Type} {S : Finset Reg} (k : _ → α) : S ⊆ T → ∃ y, Near true (shows S k) y ∧ Normal η (ent k) y ∧ y.In (On (u '' (Prod.fst ⁻¹' S)) ·)
  exists_neg {α : Type} {S : Finset Reg} (k : _ → α) : S ⊆ T → ∃ y, Near false (hides S k) y ∧ Normal η (given id k) y ∧ y.In (On (u '' (Prod.fst ⁻¹' S)) ·)
  add {α : Type} {S : Finset Reg} (k : _ → α) : S ⊆ T →
    ∃ y z, Near false (hides S fun _ => ()) z ∧ Near false (hides S k) (y + z) ∧ ∀ x, Near true (shows S k) x → d2 y x ≤ 4 * η
  free {α β : Type} {S : Finset Reg} {k : _ → α} {k' : _ → β} : k.FactorsThrough k' → S ⊆ T → ∃ y z, Near true (shows S k) y ∧ Near false (hides S k') z ∧ Free y z
  part {α β : Type} {S : Finset Reg} (k : _ → α) (k' : _ → β) : S ⊆ T → ∃ y z, Near true (shows S k') z ∧ Near true (shows S fun x => (k x, k' x)) (y + z) ∧
    Normal η (given k k') y ∧ y.In (On (range u) ·) ∧ Free y z ∧ ∀ x, Near true (shows S k) x → d2 y x ≤ √(info k k') + 4 * η

section
variable {Ω A : Type} [Fintype Ω] [Fintype A] (l : Lens Ω A) (k : A → α)

theorem info_get_rest : info (fun x => k (l.get x)) l.rest = 0 :=
  ((info_mono (fun _ _ e => congrArg k e) fun _ _ e => e).trans l.info_rest.le).antisymm (info_nonneg ..)

theorem given_get_rest [Nonempty Ω] : given id (fun x => (k (l.get x), l.rest x)) = given id k := by
  have a := info_get_rest l k
  have b := l.info_rest
  rw [info_eq] at a b
  rw [l.uniform.ent_eq] at a
  rw [l.uniform.ent_self, ent_of_injective (k := fun x => (l.get x, l.rest x)) fun _ _ e => l.eq_iff.2 (Prod.ext_iff.1 e)] at b
  rw [given_id, given_id]; linarith
end

variable (d : ∀ r : T, Lens (Fin ℓ) (Fin r.1.1)) {z z' : T → Fin ℓ}

def state (z : T → Fin ℓ) : State := padded T fun r => (d r).get (z r)

@[simp] theorem state_apply (r : T) : state d z r = (d r).get (z r) := dite_eq_left r.2

def act (f : State → State) (z : T → Fin ℓ) (r : T) : Fin ℓ := (d r).set (f (state d z) r) (z r)

theorem state_act {f} (h : ActsOn T f) (z) : state d (act d f z) = f (state d z) := funext fun r => by
  by_cases m : r ∈ T
  · exact (state_apply d ⟨r, m⟩).trans (Lens.get_set ..)
  · rw [h.writes _ r m, state, state, padded_of_notMem _ m, padded_of_notMem _ m]

def acts (γ : Equiv.Perm State) (h : ActsOn T γ) : Equiv.Perm (T → Fin ℓ) :=
  ⟨act d γ, act d γ.symm, fun z => funext fun r => by simp [act, state_act d h], fun z => funext fun r => by simp [act, state_act d h.symm]⟩

def portion (sub : S ⊆ T) : Lens (T → Fin ℓ) (States S) where
  get z := S.restrict (state d z)
  set a z r := if m : r.1 ∈ S then (d r).set (a ⟨r, m⟩) (z r) else z r
  get_set a z := funext fun r => (state_apply d ⟨r, sub r.2⟩).trans (by simp)
  set_get z := by simp
  set_set a b z := by simp +contextual

theorem rest_iff (sub : S ⊆ T) : (portion d sub).rest z = (portion d sub).rest z' ↔
    (∀ r : T, r.1 ∈ S → (d r).rest (z r) = (d r).rest (z' r)) ∧ ∀ r : T, r.1 ∉ S → z r = z' r := by
  refine ⟨fun e => ⟨fun r m => ?_, fun r m => ?_⟩, fun e => funext₂ fun a r => show dite .. = dite .. from ?_⟩
  · have : (d r).set 0 (z r) = (d r).set 0 (z' r) := by simpa [Lens.rest, portion, m] using congrFun₂ e 0 r
    simpa using congrArg (d r).rest this
  · simpa [Lens.rest, portion, m] using congrFun₂ e 0 r
  · split_ifs with m
    exacts [congrFun (e.1 r m) _, e.2 r m]

def relation (b : Bool) (E : Setoid State) (z : T → Fin ℓ) := ((⟦state d z⟧ : Quotient E), if b then none else some fun r => (d r).rest (z r))

theorem relation_shows (sub : S ⊆ T) (k : _ → α) (z z') :
    k ((portion d sub).get z) = k ((portion d sub).get z') ↔ relation d true (shows S k) z = relation d true (shows S k) z' := by
  simp [relation, Quotient.eq, shows_iff, portion]

theorem relation_hides (sub : S ⊆ T) (k : _ → α) (z z') : relation d false (hides S k) z = relation d false (hides S k) z' ↔
    k ((portion d sub).get z) = k ((portion d sub).get z') ∧ (portion d sub).rest z = (portion d sub).rest z' := by
  rw [rest_iff, relation, relation, Prod.ext_iff, Quotient.eq, hides_iff, and_assoc]
  refine and_congr_right' ((and_congr_right' (Option.some_inj.trans funext_iff)).trans
    ⟨fun e => ⟨fun r _ => e.2 r, fun r n => (d r).eq_iff.2 ⟨by simpa using e.1 r n, e.2 r⟩⟩, fun e => ⟨fun r n => ?_, fun r => ?_⟩⟩)
  · simp only [state, padded]; split_ifs with m
    exacts [by rw [e.2 ⟨r, m⟩ n], rfl]
  · by_cases m : r.1 ∈ S
    exacts [e.1 r m, by rw [e.2 r m]]

open Classical in
def rough [Fact (1 < ℓ)] (R : SitedCharts L ℓ (Reg × ℕ)) {s : ℕ} {η : ℝ} (p : 0 < s) (pos : 0 ≤ η) (H : ∀ S ⊆ T, Enough ℓ (S → Fin ℓ) s η) :
    Rough L R.site T η where
  Near b E y := ∃ x, Approx R s η (relation d b E) x ∧ y = if b then x else x + minus R T s
  gate γ := if h : ActsOn T γ.1 then R.gate (lift s (acts d γ h)) else 1
  gate_mul {γ δ} a b := by
    rw [dite_eq_left a, dite_eq_left b, dite_eq_left (show ActsOn T (γ * δ).1 from a.comp b), ← map_mul, ← map_mul]
    congr 2; exact Equiv.ext fun z => funext fun r => by simp [acts, act, state_act d b]
  on_gate {S γ} sub h := by
    rw [dite_eq_left (h.mono (Finset.coe_subset.2 sub))]
    refine R.on_gate (gateOn_preimage_lift ⟨fun z r n => by simp [acts, act, h.writes _ r n], fun {z z'} e r m => ?_⟩)
    refine congrArg₂ (d r).set (h.reads (fun r m => ?_) r m) (e m)
    exact (state_apply d ⟨r, sub m⟩).trans ((congrArg _ (e m)).trans (state_apply d ⟨r, sub m⟩).symm)
  near := by
    rintro b E _ _ ⟨x, h, rfl⟩ ⟨y, k, rfl⟩
    split
    exacts [h.near k pos, (d2_add_add_le ..).trans (by simpa using h.near k pos)]
  move := by
    rintro b E _ γ a ⟨x, h, rfl⟩
    refine ⟨_, (h.gate (acts d γ a)).congr fun z z' => ?_, ?_⟩
    · simp [relation, acts, state_act d a.symm, act, Quotient.eq, Setoid.comap_rel]
    · rw [dite_eq_left a]; cases b <;> simp [aut_add, gate_smul_minus]
  exists_flag {_ S} k sub := by
    obtain ⟨y, a, o⟩ := (exists_approx R sub (H S sub) (k := fun z => k ((portion d sub).get z)) fun z z' e => congrArg k <| funext fun r =>
      (state_apply d ⟨r, sub r.2⟩).trans ((congrArg _ (e _ r.2)).trans (state_apply d ⟨r, sub r.2⟩).symm)).1
    exact ⟨y, ⟨y, a.congr (relation_shows d sub k), rfl⟩, (portion d sub).uniform.ent_eq k ▸ a.normal p, o⟩
  exists_neg {_ S} k sub := by
    obtain ⟨y, a, o⟩ := (exists_approx R sub (H S sub) (k := fun z => (k ((portion d sub).get z), fun r : {r : T // r.1 ∈ S} => (d r).rest (z r)))
      fun z z' e => Prod.ext (congrArg k <| funext fun r =>
        (state_apply d ⟨r, sub r.2⟩).trans ((congrArg _ (e _ r.2)).trans (state_apply d ⟨r, sub r.2⟩).symm)) (funext fun r => congrArg (d r).rest (e _ r.2))).2
    have a := a.congr (k' := fun z => (k ((portion d sub).get z), (portion d sub).rest z)) fun z z' => by
      simp only [Prod.ext_iff, rest_iff, and_assoc]
      exact and_congr_right' (and_congr (funext_iff.trans Subtype.forall) (funext_iff.trans Subtype.forall))
    exact ⟨_, ⟨y, a.congr (by simp [relation_hides d sub]), rfl⟩, given_get_rest (portion d sub) k ▸ a.normal_minus p, o⟩
  add {_ S} k sub := by
    obtain ⟨y, z, -, -, a, b, -, -, assoc, near⟩ := exists_approx_part R p pos (H T le_rfl) (fun z => k ((portion d sub).get z)) (portion d sub).rest
    refine ⟨y, _, ⟨z, a.congr (by simp [relation_hides d sub]), rfl⟩, ⟨_, b.congr (by simp [relation_hides d sub]), assoc⟩, ?_⟩
    rintro _ ⟨x, h, rfl⟩
    simpa [info_get_rest] using near _ (h.congr fun _ _ => (relation_shows d sub k ..).symm)
  free {_ _ S k k'} f sub := by
    obtain ⟨y, z, -, -, a, b, -, free, -⟩ := exists_approx_part R p pos (H T le_rfl) (fun z => (k' ((portion d sub).get z), (portion d sub).rest z))
      fun z => k ((portion d sub).get z)
    exact ⟨z, _, ⟨z, a.congr (relation_shows d sub k), rfl⟩, ⟨_, b.congr fun _ _ => by simpa [relation_hides d sub] using fun e _ => f e, rfl⟩, free⟩
  part {_ _ S} k k' sub := by
    obtain ⟨y, z, n, o, a, b, free, -, -, near⟩ := exists_approx_part R p pos (H T le_rfl) (fun z => k ((portion d sub).get z)) fun z => k' ((portion d sub).get z)
    refine ⟨y, z, ⟨z, a.congr (relation_shows d sub k'), rfl⟩, ⟨_, b.congr (relation_shows d sub fun x => (k x, k' x)), rfl⟩,
      (portion d sub).uniform.given_eq k k' ▸ n, o, free, ?_⟩
    rintro _ ⟨x, h, rfl⟩
    exact (portion d sub).uniform.info_eq k k' ▸ near _ (h.congr fun _ _ => (relation_shows d sub k ..).symm)

theorem nonempty_rough [HasReadings L] (u : Reg × ℕ ↪ Site) (T : Finset Reg) {η : ℝ} (pos : 0 < η) : Nonempty (Rough L u T η) := by
  obtain ⟨ℓ, two, ⟨e⟩⟩ : ∃ ℓ, Fact (1 < ℓ) ∧ Nonempty (Fin ℓ ≃ States T × Bool) := ⟨_, ⟨Fintype.one_lt_card⟩, ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨R, -⟩ := HasReadings.sited (L := L) ℓ (Reg × ℕ)
  obtain ⟨g, h⟩ := Site.exists_perm (u := R.site) (v := u) (by simp)
  obtain ⟨s, p, H⟩ := ((Filter.eventually_gt_atTop 0).and (T.powerset.eventually_all.2 fun S _ => eventually_enough (ℓ := ℓ) S pos)).exists
  exact ⟨rough (fun r => (Lens.ofEquiv e).trans (Lens.fst.trans (.apply r)))
    (Split.transport R (perm g) u (fun o => by simpa [Set.image_image, h] using On.image o g) (neutral_perm g).2) p pos.le
      fun S m => H S (Finset.mem_powerset.2 m)⟩

end FiniteCoverTheory.Entropy.Build
