import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
namespace ArtinSoluble.C.Mix.ValuationRingPoints
open Gal Function

variable {𝔽 G ι P : Type} [Field 𝔽] (A : ValuationSubring 𝔽) [Fintype ι] [DecidableEq ι]

noncomputable def integralChains (D : Set G) : Submodule A (G →₀ 𝔽) := .span A ((Finsupp.single · 1) '' D)

theorem val_mem {D : Set G} {c} (hc : c ∈ integralChains A D) {h : G → 𝔽} (hh : ∀ g, h g ∈ A) : val c h ∈ A := by
  induction hc using Submodule.span_induction with
  | mem _ e => obtain ⟨g, -, rfl⟩ := e; simpa using hh g
  | zero => simp
  | add _ _ _ _ a b => rw [val, map_add]; exact add_mem a b
  | smul a x _ b => rw [val, LinearMap.map_smul_of_tower]; exact mul_mem a.2 b

noncomputable def lin (c : G →₀ 𝔽) : (G → 𝔽) →ₗ[𝔽] 𝔽 := (Finsupp.bilinearCombination 𝔽 𝔽).flip c

theorem lin_apply (c : G →₀ 𝔽) (h) : lin c h = val c h := rfl

structure Bounded (D : Set G) (Z : Submodule 𝔽 (G → 𝔽)) : Prop where
  fin : FiniteDimensional 𝔽 Z
  zero : ∀ h ∈ Z, ∀ g ∉ D, h g = 0
  max : ∀ h ∈ Z, h ≠ 0 → ∃ g, h g ≠ 0 ∧ ∀ x, (h g)⁻¹ * h x ∈ A

variable {A}

theorem Bounded.exists_prim {D : Set G} {Z} (H : Bounded A D Z) {b : G →₀ 𝔽} {h} (hh : h ∈ Z) (ne : val b h ≠ 0) :
    ∃ a ≠ 0, ∃ c ∈ integralChains A D, ∃ k ∈ Z, (∀ g, k g ∈ A) ∧ val c k = 1 ∧ ∀ y ∈ Z, val b y = a * val c y := by
  classical
  have key : ∀ Y : Submodule 𝔽 (G → 𝔽), Y.FG → Y ≤ Z → ∃ π : G → G →₀ 𝔽, (∀ g, π g ∈ integralChains A D ∧ Y ≤ LinearMap.ker (lin (π g))) ∧
      ∀ h ∈ Z, h - (fun g => val (π g) h) ∈ Y := fun Y fg => by
    induction Y, fg using Submodule.fg_sup_span_induction with
    | bot =>
      refine fun _ => ⟨fun g => if g ∈ D then .single g 1 else 0, fun g => ⟨?_, bot_le⟩, fun h hh => funext fun g => ?_⟩
      · beta_reduce; split_ifs with e; exacts [Submodule.subset_span ⟨g, e, rfl⟩, zero_mem _]
      · by_cases e : g ∈ D <;> simp [e, H.zero h hh g]
    | sup Y y _ ih =>
      rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]
      intro ⟨le, hy⟩
      obtain ⟨π, h1, h2⟩ := ih le
      simp only [sup_le_iff, Submodule.span_singleton_le_iff_mem]
      by_cases e : (fun g => val (π g) y) = 0
      · exact ⟨π, fun g => ⟨(h1 g).1, (h1 g).2, congrFun e g⟩, fun h hh => Submodule.mem_sup_left (h2 h hh)⟩
      obtain ⟨x, x0, mx⟩ := H.max _ ((Z.sub_mem_iff_right hy).mp (le (h2 y hy))) e
      refine ⟨fun g => π g - ((val (π x) y)⁻¹ * val (π g) y) • π x,
        fun g => ⟨sub_mem (h1 g).1 ((integralChains A D).smul_mem ⟨_, mx g⟩ (h1 x).1), fun k hk => ?_, ?_⟩, fun h hh => ?_⟩
      · have : ∀ g, Finsupp.linearCombination 𝔽 k (π g) = 0 := fun g => (h1 g).2 hk
        simp [lin_apply, this]
      · simp only [LinearMap.mem_ker, lin_apply, val, map_sub, map_smul, smul_eq_mul] at x0 ⊢
        field_simp; ring
      · convert (Y ⊔ 𝔽 ∙ y).add_mem (Submodule.mem_sup_left (h2 h hh)) (Submodule.smul_mem _ ((val (π x) y)⁻¹ * val (π x) h)
          (sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)) (Submodule.mem_sup_left (h2 y hy)))) using 1
        ext g; simp [val]; ring
  have := H.fin
  obtain ⟨π, h1, h2⟩ := key (Z ⊓ LinearMap.ker (lin b)) (Module.Finite.iff_fg.mp inferInstance) inf_le_left
  have m := (Z.sub_mem_iff_right hh).mp (h2 h hh).1
  obtain ⟨x, x0, mx⟩ := H.max _ m fun e => ne (by simpa [e, lin_apply] using (h2 h hh).2)
  refine ⟨val b h / val (π x) h, div_ne_zero ne x0, _, (h1 x).1, _, Z.smul_mem (val (π x) h)⁻¹ m, mx, ?_, fun y hy => ?_⟩
  · rw [← lin_apply, map_smul, ← LinearMap.sub_mem_ker_iff.mp ((h1 x).2 (h2 h hh))]; exact inv_mul_cancel₀ x0
  · have := @(h1 x).2 (lin b y • h - lin b h • y) ⟨sub_mem (Z.smul_mem _ hh) (Z.smul_mem _ hy), by simp [mul_comm]⟩
    rw [LinearMap.sub_mem_ker_iff, map_smul, map_smul] at this
    rwa [div_mul_eq_mul_div, eq_div_iff x0]

variable (v : ι → P) (D : P → Set G) (Z : P → Submodule 𝔽 (G → 𝔽))

structure Alt (Δ : (ι → G) → 𝔽) : Prop where
  null : ∀ c : ι → _, (∀ i, c i ∈ Finsupp.supported 𝔽 𝔽 (D (v i))) → ∀ i, (∀ h ∈ Z (v i), val (c i) h = 0) → app Δ c = 0
  alt : ∀ c : ι → _, (∀ i, c i ∈ Finsupp.supported 𝔽 𝔽 (D (v i))) → ∀ i j, i ≠ j → v i = v j → c i = c j → app Δ c = 0

variable {v D Z}

theorem Alt.step {Δ} (H : Alt v D Z Δ) {b : ι → _} (hb : ∀ i, b i ∈ Finsupp.supported 𝔽 𝔽 (D (v i))) {i a c}
    (hc : c ∈ Finsupp.supported 𝔽 𝔽 (D (v i))) (e : ∀ y ∈ Z (v i), val (b i) y = a * val c y) (x : ι → 𝔽) (s : Finset ι) (hs : ∀ j ∈ s, v j = v i) :
    app Δ b = a * app Δ fun j => if j = i then c else if j ∈ s then b j - x j • c else b j := by
  obtain ⟨f, hf, -⟩ := exists_multilinear Δ
  have up : ∀ {b : ι → _} {i c}, (∀ i, b i ∈ Finsupp.supported 𝔽 𝔽 (D (v i))) → c ∈ Finsupp.supported 𝔽 𝔽 (D (v i)) →
      ∀ j, update b i c j ∈ Finsupp.supported 𝔽 𝔽 (D (v j)) := fun {b i c} hb hc j => by rcases eq_or_ne j i with rfl | n <;> simp [*]
  induction s using Finset.induction_on with
  | empty =>
    have := H.null _ (up hb (sub_mem (hb i) (Submodule.smul_mem _ a hc))) i fun y hy => by simpa [sub_eq_zero] using e y hy
    rw [hf, f.map_update_sub, f.map_update_smul, update_eq_self, sub_eq_zero] at this
    rw [hf, this]; exact congrArg (a * f ·) (funext fun j => by simp [update_apply])
  | insert k s hk ih =>
    rw [Finset.forall_mem_insert] at hs
    rw [ih hs.2]
    congr 1
    by_cases n : k = i
    · congr 1; funext j; by_cases e : j = i <;> simp [n, e]
    set b' := fun j => if j = i then c else if j ∈ s then b j - x j • c else b j
    have := H.alt (update b' k c) (up (fun j => by
      simp only [b']; split_ifs with e m
      exacts [e ▸ hc, sub_mem (hb j) (Submodule.smul_mem _ _ (hs.2 j m ▸ hc)), hb j]) (hs.1 ▸ hc)) k i n hs.1 (by simp [b', Ne.symm n])
    rw [hf] at this ⊢
    trans f (update b' k (b' k - x k • c))
    · rw [f.map_update_sub, f.map_update_smul, this, update_eq_self]; simp
    · congr 1; funext j; rcases eq_or_ne j k with rfl | e <;> simp [b', *]

theorem exists_saturated (H : ∀ w, Bounded A (D w) (Z w)) {o : P → G → 𝔽} (ho : ∀ w, o w ∈ Z w) {b : ι → _}
    (hb : ∀ i, b i ∈ Finsupp.supported 𝔽 𝔽 (D (v i)) ⊓ LinearMap.ker (Finsupp.linearCombination 𝔽 (o (v i))))
    {Δ} (hΔ : Alt v D Z Δ) (ne : app Δ b ≠ 0) (s : Finset ι) :
    ∃ (r : 𝔽) (c : ι → _), (∀ Δ, Alt v D Z Δ → app Δ b = r * app Δ c) ∧
      (∀ i, c i ∈ Finsupp.supported 𝔽 𝔽 (D (v i)) ⊓ LinearMap.ker (Finsupp.linearCombination 𝔽 (o (v i)))) ∧
      ∀ i ∈ s, c i ∈ integralChains A (D (v i)) ∧ ∃ k ∈ Z (v i), (∀ g, k g ∈ A) ∧ ∀ j, v j = v i → val (c j) k = if j = i then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, b, by simp, hb, by simp⟩
  | insert i s hi ih =>
    obtain ⟨r, b', eq, cyc, old⟩ := ih
    obtain ⟨h, hh, n⟩ : ∃ h ∈ Z (v i), val (b' i) h ≠ 0 := by
      by_contra! z
      exact ne (by rw [eq Δ hΔ, hΔ.null _ (cyc · |>.1) i z, mul_zero])
    obtain ⟨a, a0, c, hc, k, hk, kA, ck, e⟩ := (H _).exists_prim hh n
    have z : ∀ y ∈ Z (v i), val (b' i) y = 0 → val c y = 0 := fun y hy h => (mul_eq_zero.mp ((e y hy).symm.trans h)).resolve_left a0
    have cc : c ∈ Finsupp.supported 𝔽 𝔽 (D (v i)) ⊓ LinearMap.ker (Finsupp.linearCombination 𝔽 (o (v i))) :=
      ⟨by rw [Finsupp.supported_eq_span_single]; exact Submodule.span_subset_span A 𝔽 _ hc, z _ (ho _) (cyc i).2⟩
    refine ⟨r * a, fun j => if j = i then c else if v j = v i then b' j - val (b' j) k • c else b' j, fun Δ h => ?_, fun j => ?_,
      (Finset.forall_mem_insert _ _ _).mpr ⟨⟨by simpa, k, hk, kA, fun j e => ?_⟩, fun l hl => ?_⟩⟩
    · rw [eq Δ h, h.step (cyc · |>.1) cc.1 e (fun j => val (b' j) k) {j | v j = v i} (by simp), mul_assoc]; simp
    · beta_reduce; split_ifs with e e
      exacts [e ▸ cc, sub_mem (cyc j) (Submodule.smul_mem _ _ (e ▸ cc)), cyc j]
    · by_cases n : j = i <;> simp [n, e, show Finsupp.linearCombination 𝔽 k c = 1 from ck]
    obtain ⟨int, y, hy, yA, dual⟩ := old l hl
    have li : i ≠ l := fun e => hi (e ▸ hl)
    have cy : v i = v l → Finsupp.linearCombination 𝔽 y c = 0 := fun e => z y (e ▸ hy) ((dual i e).trans (if_neg li))
    refine ⟨?_, y, hy, yA, fun j ej => ?_⟩
    · beta_reduce; split_ifs
      exacts [‹l = i› ▸ hc, sub_mem int ((integralChains A _).smul_mem ⟨_, val_mem A int kA⟩ (‹v l = v i› ▸ hc)), int]
    · rw [← dual j ej]; beta_reduce; split_ifs with e e
      · subst e; rw [dual j ej, if_neg li]; exact cy ej
      · simp [cy (e ▸ ej)]
      · rfl

end ArtinSoluble.C.Mix.ValuationRingPoints
