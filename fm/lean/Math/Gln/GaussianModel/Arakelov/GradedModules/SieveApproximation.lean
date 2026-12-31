import Gln.GaussianModel.Arakelov.GradedModules.ClosureCohomology

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes
open QuaternionForms (Gauge)
open scoped ENNReal

section
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r c k m : ℕ} {x : 𝒜.Axes r} {d p h t : ℤ} {a b : G} {T V : 𝒜.Mod Λ} (μ : Gauge Λ)

theorem mem_of_within {I : V.Sub} {v} (k : v ∈ (Sieve.within x p h I).image a) (i : a ∈ x.above (h - m)) (U) : x.raise m V a v U ∈ I _ := by
  by_cases e : #U = 1
  · obtain ⟨j, rfl⟩ := card_eq_one.1 e
    rw [raise_single]; exact Sieve.le_within.1 le_rfl _ (climb i m) (Sub.mem _ _ _ k)
  · rw [mem_term.1 (raise_mem v).1 U e]; exact zero_mem _

theorem sub_le_raise (inj : Injective (x.raise m V a)) (I : V.Sub) : μ (I a) ⊥ ≤ (r + 1) * μ (I (a + m • x.unit)) ⊥ :=
  calc _ ≤ μ (.pi .univ fun _ : Fin (r + 1) => I (a + m • x.unit)) (.pi .univ fun _ => ⊥) :=
        μ.le_of_map (.pi fun j => V.act _ _ (x.form j ^ m)) (fun _ i _ _ => I.mem _ _ i) fun z _ k => inj <| (term_ext (raise_mem z).1 (zero_mem _) fun j => by
          rw [raise_single, ← V.act_one_act (b := a + m • x.unit) (by simp)]; exact (congrArg _ (k j trivial)).trans (LinearMap.map_zero _)).trans (map_zero _).symm
    _ = _ := by rw [μ.pi]; simp

theorem within_le (inj : Injective (x.raise m V a)) (I : V.Sub) {J : Submodule Λ _} (mem : ∀ v ∈ J, ∀ U, x.raise m V a v U ∈ I _) :
    μ J (I a) ≤ μ (x.diff m I.mod a).ker (x.diff m I.mod a).range := by
  have j : Injective (x.chainMap m I.incl a) := fun _ _ e => funext fun U => Subtype.ext (congrFun e U)
  let f := LinearMap.fst Λ (V a) (x.chains m I.mod a); let g := LinearMap.snd Λ (V a) (x.chains m I.mod a)
  refine (raise_le μ).2.trans' (μ.le_of_rel f g ((x.raise m V a ∘ₗ f).eqLocus (x.chainMap m I.incl a ∘ₗ g)) (fun v k => ?_) ?_)
  · have c := raise_mem (x := x) (m := m) v
    exact ⟨(v, fun U => ⟨_, mem v k U⟩), rfl, rfl, fun U n => Subtype.ext (c.1 U n), j ((diff_chainMap ..).symm.trans c.2)⟩
  · rintro ⟨v, _⟩ e - ⟨w, rfl⟩
    exact (inj (Eq.trans e (raise_map I.incl w).symm) : v = w) ▸ w.2

variable (x d p h t T) in
def Fits : Prop := ∀ a ∈ x.window d h, Injective (T.toCofree (x.above t) a) ∧ (whole x p h t T).image a = (T.toCofree _ a).range

abbrev Sieve.sub (C : Sieve x p h (T.cofree (x.above t))) : T.Sub := C.image.comap (T.toCofree _)

abbrev Sieve.ofSub (C : Sieve x p h (T.cofree (x.above t))) {I : T.Sub} (l : I ≤ C.sub) : I.mod.Hom C.image.mod :=
  Sub.lift _ ((T.toCofree _).comp I.incl) fun a z => l a z.2

variable {C : Sieve x p h (T.cofree (x.above t))}

theorem Fits.le_range (F : Fits x d p h t T) (le : C ≤ whole x p h t T) (i : a ∈ x.window d h) : C.image a ≤ (T.toCofree _ a).range :=
  (Sieve.image_mono le a).trans (F a i).2.le

theorem Fits.bijective (F : Fits x d p h t T) (le : C ≤ whole x p h t T) {I} (l : I ≤ C.sub) (i : a ∈ x.window d h) (k : C.sub a ≤ I a) : Bijective (C.ofSub l a) :=
  ⟨fun _ _ e => Subtype.ext ((F a i).1 (congrArg Subtype.val e)), fun z => have ⟨y, e⟩ := F.le_range le i z.2
    ⟨⟨y, k (show T.toCofree _ a y ∈ C.image a from e ▸ z.2)⟩, Subtype.ext e⟩⟩

theorem Fits.regular (F : Fits x d p h t T) (Z : Zone x c d p h t) (le : C ≤ whole x p h t T) : C.sub.mod.Regular x (x.window p (h - c - r - 1)) :=
  (Regular.congr _ fun _ i V => have := card_le V; have := Z.le; F.bijective le le_rfl (move i #V) le_rfl).2 (C.regular_image Z)

theorem Fits.regular_whole (F : Fits x d p h t T) (u : T.Regular x (x.window d (h - r - 1))) : (whole x p h t T).image.mod.Regular x (x.window d (h - r - 1)) :=
  (Regular.congr _ fun _ i V => have := card_le V; F.bijective le_rfl le_rfl (move i #V) le_rfl).1 <| (Regular.congr (W := x.window d (h - r - 1)) (whole x p h t T).sub.incl fun _ i V =>
    have := card_le V; ⟨Subtype.val_injective, fun z => ⟨⟨z, (F _ (move i #V)).2.ge ⟨z, rfl⟩⟩, rfl⟩⟩).2 u
end

variable (r c : ℕ) (p h d t : ℤ)

theorem exists_near {m : ℕ} (l : d ≤ p ∧ p ≤ h ∧ h - d + c < m ∧ h + c + (r + 1) * m ≤ t) : ∃ n C : ℕ, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A}
    {x : 𝒜.Axes r}, Zone x c d p h t → ∀ (μ : Gauge Λ) (T : 𝒜.Mod Λ), ∀ a ∈ x.window d h, letI ε := C * T.defect μ x (x.near n {a})
    letI ι := T.toCofree (x.above t) a; μ ι.ker ⊥ ≤ ε ∧ μ ((whole x p h t T).image a) ι.range ≤ ε ∧ μ ι.range ((whole x p h t T).image a) ≤ ε := by
  obtain ⟨k, pos, _⟩ : ∃ k : ℕ, 0 < k ∧ t ≤ d + k := ⟨(t - d).toNat + 1, by omega⟩
  let n := (r + 1) * m + (r + 1) + (r + 1) * k
  refine ⟨n, 2 ^ ((r + 1) * k) + 2 ^ ((r + 1) * m) * (2 ^ (r + 1) * 2 ^ ((r + 1) * k) + 1), fun {G A Λ _ _ _ 𝒜 x} Z μ T a i => ?_⟩
  generalize e : T.defect μ x _ = ε
  have small (q) (_ : q ≤ n) {b} (f : b = a + q • x.unit) : T.koszulDefect μ x b ≤ ε := e ▸ koszulInexactness_le_defect μ (mem_near (Set.mem_singleton a) q (by simp [f]))
  have ker (q) (_ : q ≤ (r + 1) * m + (r + 1)) {b} (f : b = a + q • x.unit) : μ (T.toCofree (x.above t) b).ker ⊥ ≤ 2 ^ ((r + 1) * k) * ε :=
    (μ.mono_left (ker_toCofree_le (m := k) (climb (p := d) i.1 q (by simp [f])))).trans
      ((raise_le μ).1.trans (homology_jump μ pos fun j _ => small (q + j) (by omega) (by rw [f]; module)))
  push_cast; rw [add_mul _ _ ε]
  refine ⟨le_add_right (ker 0 (by simp) (by simp)), le_add_left ?_, le_add_left ?_⟩
  · rw [mul_assoc]
    refine (within_le μ (m := m) (Z.injective_raise (q := d) (by omega) (widen i)) _ fun _ k => mem_of_within k (climb (p := d) i.1 0)).trans
      ((homology_jump μ (by omega) fun q _ => (homology_le μ T.koszul_sq fun _ => (T.toCofree _).short _).2.2.trans ?_))
    rw [add_one_mul _ ε]
    refine add_le_add ((homology_le_length ..).trans ((sum_le_card_nsmul _ _ (2 ^ ((r + 1) * k) * ε) fun V _ => ?_).trans (by simp [mul_assoc]))) (small q (by omega) rfl)
    have := card_le V
    exact (Sub.length_mod ..).trans_le (ker (q + #V) (by omega) (by module))
  · refine (μ.range_left ..).trans_le ((top_le_homology μ (x := x) (m := m) (a := a - ((r + 1) * m) • x.unit) (whole x p h t T).sub
      (eq_top_iff.2 fun z _ => ⟨𝒜.self.twist _, _, ⟨1, cast 𝒜.one_mem (neg_add_cancel _).symm⟩, has_span Z (q := d - m) (move i (-m) (by module)) z,
        congrArg (T.toCofree _ _) (T.act_one _ z)⟩) (by module)).trans ?_)
    refine (homology_jump μ (ε := ε) (by omega) fun q _ => e ▸ koszulInexactness_le_defect μ (mem_near (Set.mem_singleton a) (q - ((r + 1) * m : ℕ)) (by module))).trans ?_
    exact mul_le_mul_left (le_mul_of_one_le_right' le_add_self) _

theorem exists_fits {m : ℕ} (l : d ≤ p ∧ p ≤ h ∧ h - d + c < m ∧ h + c + (r + 1) * m ≤ t) : ∃ n : ℕ, ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A}
    {x : 𝒜.Axes r} {T : 𝒜.Mod Λ}, Zone x c d p h t → T.Regular x (x.ball n) → Fits x d p h t T := by
  obtain ⟨n, C, H⟩ := exists_near r c p h d t l
  refine ⟨n + d.natAbs + h.natAbs, fun {G A Λ _ _ _ 𝒜 x T} Z u a i => ?_⟩
  have := H Z (.strict Λ) T a i
  rw [show T.defect _ x _ = 0 from le_bot_iff.1 (iSup₂_le fun _ j => (u.koszulDefect_eq_zero_of_regular _ (near_subset (Set.singleton_subset_iff.2 i) (by omega) j)).le)] at this
  simpa [LinearMap.ker_eq_bot, ← le_antisymm_iff] using this

theorem _root_.Arakelov.Graded.Axes.IsHereditary.mono {G A : Type} [AddCommGroup G] [Ring A] {𝒜 : Graded G A} {r c m n : ℕ} {x : 𝒜.Axes r} (H : x.IsHereditary c n)
    (l : m ≤ n := by omega) : x.IsHereditary c m := ⟨H.regular, fun i => H.vanishes (climb i 0)⟩

theorem exists_zone (l : d ≤ p ∧ p ≤ h) : ∃ (t : ℤ) (k n : ℕ), h - d + c < k ∧ ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {x : 𝒜.Axes r}
    {T : 𝒜.Mod Λ} {N}, x.IsHereditary c N → T.Regular x (x.ball N) → n ≤ N → Zone x c d p h t ∧ Fits x d p h t T ∧
    (∀ m ≤ k, 0 < m → ∀ a ∈ x.window d h, Injective (x.raise m (T.cofree (x.above t)) a)) ∧ ∀ a ∈ x.window d (h + k), Injective (T.toCofree (x.above t) a) := by
  obtain ⟨k, _⟩ : ∃ k : ℕ, h - d + c < k := exists_nat_gt _
  obtain ⟨n, F⟩ := exists_fits r c p h d _ (m := k) ⟨l.1, l.2, ‹_›, le_rfl⟩
  obtain ⟨j, _⟩ : ∃ j : ℕ, max 0 (h + c + (r + 1) * k - d) < j := exists_nat_gt _
  refine ⟨h + c + (r + 1) * k, k, n + h.natAbs + d.natAbs + slack r c + k + (r + 1) * j, by omega, fun {G A Λ _ _ _ 𝒜 x T N} H u _ => ?_⟩
  have Z : Zone x c d p h (h + c + (r + 1) * k) := ⟨⟨l.1, l.2, by rw [add_assoc, le_add_iff_nonneg_right]; positivity⟩, _, H, by omega⟩
  exact ⟨Z, F Z (u.mono window_mono), fun m o pos a i =>
    have : (r + 1 : ℤ) * m ≤ (r + 1) * k := by gcongr
    Z.injective_raise (q := d) pos (widen i), fun a i => LinearMap.ker_eq_bot.1 <| le_bot_iff.1 <| (ker_toCofree_le (m := j) (climb (p := d) i.1 0)).trans
      (LinearMap.ker_eq_bot.2 (injective_raise u (by omega) fun q _ => move i q)).le⟩

end Arakelov.Layers.Inner
