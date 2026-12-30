import Gln.GaussianModel.FormsAsCovers.Boundary.Basic
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.UnipotentOrbits
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.RadonMeasures

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Filter Topology Set Support
open Matrix hiding vec
variable {P : Type} {n j : ℕ} [HasField n] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E]
  {l l' : Multiset (P → ℝ)} {u Ψ : P → ℝ} {K K' : Set (Frame n (j + 1))} {w : Frame n (j + 1) → ℝ} {φ ψ : Test (Fin n) ℝ} {v : AdelicVector n} {Λ : Frame n j}

theorem Indep.near {Q} (h : Indep Λ) (low : IsLower Q) (q : Q l) : Near late Q l Λ := by
  choose g b using fun i => exists_isBump (h.ne_zero i)
  exact ⟨g, b, low q (.of_subset fun _ => by simp +contextual)⟩

variable [Divisors P]

theorem Fits.mono (h : Fits S late l K) (le : Under l' l) (d : ∀ u ∈ l', S.IsDiv u) : Fits S late l' K :=
  ⟨h.1, h.2, d, fun Λ m => (h.near Λ m).mono isLower_vertical le⟩

theorem Fits.cons (h : Fits S late l K) (d : S.IsDiv u) : Fits S late (u ::ₘ l) K :=
  h.mono (.of_subset (Multiset.subset_cons ..)) (Multiset.forall_mem_cons.2 ⟨d, h.div⟩)

theorem Fits.anti (h : Fits S late l K) (c : IsCompact K') (s : K' ⊆ K) : Fits S late l K' := ⟨c, fun _ m => h.2 _ (s m), h.3, fun _ m => h.4 _ (s m)⟩

theorem Fits.inter (h : Fits S late l K) (c : IsClosed K') : Fits S late l (K ∩ K') := h.anti (h.1.inter_right c) inter_subset_left

omit [Divisors P] in
theorem IsWeight.inter {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set X} {w : X → V} (h : IsWeight K w) (f : C(X, ℝ)) :
    IsWeight (K ∩ tsupport f) fun x => f x • w x :=
  ⟨f.continuous.smul h.1, fun z => ⟨h.mem (right_ne_zero_of_smul z), subset_tsupport _ (left_ne_zero_of_smul z)⟩⟩

namespace Halves
variable (h : Halves S early late)
include h

theorem exists_dom {N} (z : N ≠ 0) : ∃ H k, ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → ∃ u, S.Dom H u ∧ φ.seminorm k • u = early φ := by
  obtain ⟨H, k, d⟩ := h.dom z
  refine ⟨H, k, fun φ e => ⟨_, d ((φ.seminorm k)⁻¹ • φ) ((Test.level_smul_dvd ..).trans e) ?_, ?_⟩⟩
  · rw [Test.seminorm_smul, norm_inv, Real.norm_of_nonneg (φ.seminorm_nonneg k)]; exact inv_mul_le_one
  by_cases z : φ.seminorm k = 0
  · simp [show φ = 0 from Test.ext fun x => norm_le_zero_iff.1 (z ▸ φ.norm_le_seminorm k x)]
  · simp [z]

theorem isDiv (φ) : S.IsDiv (early φ) :=
  have ⟨_, _, d⟩ := h.exists_dom φ.level_ne_zero
  have ⟨_, d, e⟩ := d φ dvd_rfl
  e ▸ d.isDiv.smul _

theorem isDiv_second_half (g) : S.IsDiv (late g) := by simpa using (IsDiv.of_divisor (.of_unit (h.unit g))).sub (h.isDiv (Test.realPartFourierTransform g))

theorem exists_le (b : IsBump φ v) : ∃ O ∈ 𝓝 (adelicCoordinates n v), ∀ ψ : Test (Fin n) ℝ, tsupport ψ ⊆ O → ∃ C : ℝ, ∀ p, |early ψ p| ≤ C * |early φ p| := by
  obtain ⟨r, q, lt⟩ := exists_between b.pos
  refine ⟨_, (φ.continuous.tendsto _).eventually (lt_mem_nhds lt), fun ψ s => ⟨ψ.seminorm 0 / r, fun p => ?_⟩⟩
  have := ψ.seminorm_nonneg 0
  have le (x) : |ψ x| ≤ ψ.seminorm 0 / r * φ x := by
    by_cases z : ψ x = 0
    · rw [z, abs_zero]; exact mul_nonneg (by positivity) (b.nonneg x)
    · have : r < φ x := s (subset_tsupport _ z)
      grw [← this, div_mul_cancel₀ _ q.ne']; exact ψ.norm_le_seminorm 0 x
  have z : ψ 0 = 0 := by simpa [b.zero] using le 0
  have a := (h.nonneg (φ := (ψ.seminorm 0 / r) • φ - ψ) (fun x => sub_nonneg.2 (abs_le'.1 (le x)).1) (by simp [z, b.zero])).1 p
  have c := (h.nonneg (φ := (ψ.seminorm 0 / r) • φ - -ψ) (fun x => sub_nonneg.2 (abs_le'.1 (le x)).2) (by simp [z, b.zero])).1 p
  rw [map_sub, map_smul] at a c
  rw [map_neg] at c
  rw [abs_of_nonneg (a := early φ p) ((h.nonneg b.1 b.2).1 p)]
  exact abs_le'.2 ⟨sub_nonneg.1 a, sub_nonneg.1 c⟩

theorem exists_near (ind : Indep Λ) {i} (irr : Λ i ⬝ᵥ v ∉ range (algebraMap (Fld n) _)) :
    ∃ O ∈ 𝓝 (adelicCoordinates n v), ∀ ψ : Test (Fin n) ℝ, tsupport ψ ⊆ O → Near late S.Null {early ψ} Λ := by
  obtain ⟨φ, g, a, b, z⟩ := h.apart (ind.shade_ne i) irr
  choose f k using fun i => exists_isBump (ind.ne_zero i)
  obtain ⟨O, m, le⟩ := h.exists_le a
  refine ⟨O, m, fun ψ s => ⟨Function.update f i g, (Function.forall_update_iff f fun i g => IsBump g (Λ i)).2 ⟨b, fun i _ => k i⟩, isLower_null z ?_⟩⟩
  rw [Multiset.singleton_add]
  exact .cons (.of_subset (Multiset.singleton_subset.2 (Multiset.mem_map.2 ⟨i, by simp⟩))) _ (le ψ s).choose_spec

end Halves

namespace Measures
variable (M : Measures S late E)

theorem exists_null {Λ} (f : Fits S late l K) (hw : IsWeight K w) (z : Near late S.Null l Λ) :
    ∃ U ∈ 𝓝 Λ, ∀ f : C(_, ℝ), tsupport f ⊆ U → M.ν l (fun Λ => f Λ * w Λ) = 0 :=
  ⟨_, z.eventually, fun g s => M.null (f.inter (isClosed_tsupport g)) (fun _ m => s m.2) (hw.inter g)⟩

theorem early_fmirror (h : Halves S early late) (f : Fits S late l K) (hw : IsWeight K w) (g) :
    M.ν (early (Test.realPartFourierTransform g) ::ₘ l) w = -M.ν (late g ::ₘ l) w :=
  eq_neg_of_add_eq_zero_left ((M.add (f.cons (h.isDiv _)) (f.cons (h.isDiv_second_half g)) hw).symm.trans (M.unit f (h.unit g) hw))

theorem exists_lower (f : Fits S late l' K) (hw : IsWeight K w) (dΨ : S.IsDiv Ψ) (pΨ : 0 ≤ Ψ) (z : ∀ Λ ∈ K, Near late S.Null {Ψ} Λ)
    (d : ∀ u ∈ l, S.IsDiv u ∧ 0 ≤ u) (le : Under l' l) :
    ∃ m, Fits S late m K ∧ Under m l' ∧ Under m (l.map fun u => (u - Ψ) ⊔ 0) ∧ M.ν m w = M.ν l' w := by
  induction l using Multiset.induction with
  | empty => exact ⟨l', f, .rfl, .of_subset (Multiset.zero_subset _), rfl⟩
  | cons u l ih =>
    obtain ⟨⟨du, pu⟩, d⟩ := Multiset.forall_mem_cons.1 d
    obtain ⟨m, f, a, b, e⟩ := ih d (Multiset.forall_mem_cons.1 le).2
    obtain ⟨v, mem, C, k⟩ := a.trans le u (by simp)
    obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem mem
    obtain ⟨v', dv, s⟩ : ∃ v', S.IsDiv v' ∧ ∀ p, |v' p| ≤ 1 * |v p| ∧ |v p - v' p| ≤ 1 * |v p| ∧ |v' p| ≤ |C| * |max (u p - Ψ p) 0| ∧ |v p - v' p| ≤ |C| * |Ψ p| := by
      have D := ((du.sub dΨ).sup .zero).smul |C|
      refine ⟨_, D.neg.sup ((f.div v mem).inf D), fun p => ?_⟩
      have a : |v p| ≤ |C| * max (u p - Ψ p) 0 + |C| * Ψ p := by
        grw [k p, le_abs_self C, abs_of_nonneg (pu p), ← le_max_left, mul_sub, sub_add_cancel]
      have b := mul_nonneg (abs_nonneg C) (le_max_right (u p - Ψ p) 0)
      have c := mul_nonneg (abs_nonneg C) (pΨ p)
      simp only [Pi.sup_apply, Pi.inf_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, abs_of_nonneg (a := Ψ p) (pΨ p),
        abs_of_nonneg (le_max_right (u p - Ψ p) 0)]
      generalize |C| * max (u p - Ψ p) 0 = x at *
      generalize |C| * Ψ p = y at *
      clear * - a b c
      grind
    have u₁ : Under (v' ::ₘ m) (v ::ₘ m) := Under.rfl.cons 1 fun p => (s p).1
    have dm := (Multiset.forall_mem_cons.1 f.div).2
    have f₁ := f.mono u₁ (Multiset.forall_mem_cons.2 ⟨dv, dm⟩)
    have f₂ := f.mono (Under.rfl.cons (v := v - v') 1 fun p => (s p).2.1) (Multiset.forall_mem_cons.2 ⟨(f.div v mem).sub dv, dm⟩)
    refine ⟨_, f₁, u₁.trans a, ?_, ?_⟩
    · rw [Multiset.map_cons]; exact Multiset.forall_mem_cons.2 ⟨⟨v', by simp, |C|, fun p => (s p).2.2.1⟩, u₁.trans b⟩
    · have := M.add f₁ f₂ hw
      rwa [add_sub_cancel, e, M.null f₂ (fun Λ m => (z Λ m).mono isLower_null ((Under.of_subset (Multiset.zero_subset _)).cons |C| fun p => (s p).2.2.2)) hw,
        add_zero, eq_comm] at this

theorem eq_zero_of_dual (h : Halves S early late) (f : Fits S late l K) {x : E}
    (z : ∀ F : E →ₗ[ℝ] ℝ, IsRadon {Λ : Frame n (j + 2) | Indep Λ ∧ Near late S.Vertical l Λ} (F ∘ₗ M.ν l) →
      (∀ w, IsWeight K w → ∃ T, IsPairing K T ∧ ∀ φ f, T φ f = F (M.ν (early φ ::ₘ l) fun Λ => f Λ * w Λ)) → F x = 0) : x = 0 := by
  obtain ⟨A, a, ex⟩ := exists_exhaustion (Ω := {Λ : Frame n (j + 2) | Indep Λ ∧ Near late S.Vertical l Λ})
    (isOpen_indep.inter (isOpen_iff_mem_nhds.2 fun _ => Near.eventually))
  choose C b using fun i => M.bound (l := l) ⟨(a i).2, fun _ m => ((a i).1 m).1, f.div, fun _ m => ((a i).1 m).2⟩
  choose H k dom using fun N : ℕ => h.exists_dom N.succ_ne_zero
  choose D d using fun N => M.bound_cons f (H N)
  refine Values.eq_zero_of_dual (Sum.elim C D) fun F le => z F (fun K s c => ?_) fun w hw => ?_
  · obtain ⟨i, s⟩ := ex K s c
    exact (le (.inl i)).imp fun _ le w hw one => le _ (b i w (hw.mono s) one)
  have W (g : C(_, ℝ)) : IsWeight K fun Λ => g Λ * w Λ := hw.smul g.continuous
  refine ⟨LinearMap.mk₂ ℝ (fun φ (g : C(_, ℝ)) => F (M.ν (early φ ::ₘ l) (⇑g * w)))
    (fun φ ψ g => by rw [early.map_add, ← F.map_add]; exact congrArg F (M.add (f.cons (h.isDiv φ)) (f.cons (h.isDiv ψ)) (W g)))
    (fun r φ g => by rw [map_smul, ← F.map_smul]; exact congrArg F (M.smul r (f.cons (h.isDiv φ)) (W g)))
    (by simp [add_mul]) (by simp), fun N z => ?_, fun _ _ => rfl⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
  obtain ⟨r, le⟩ := le (.inr N)
  obtain ⟨A, pa, a⟩ := hw.exists_bound f.compact
  refine ⟨k N, |r| * A, by positivity, fun φ g e B pb bd => ?_⟩
  obtain ⟨u, du, e⟩ := dom N φ e
  have : |F (M.ν (u ::ₘ l) (⇑g * w))| ≤ B * A * |r| := (W g).abs_le (L := F ∘ₗ M.ν (u ::ₘ l))
    (fun w hw one => (le _ (d N u w du hw one)).trans (le_abs_self r)) (by positivity) fun Λ => by
      by_cases m : Λ ∈ K
      · rw [abs_mul]; gcongr; exacts [bd Λ m, a Λ]
      · rw [hw.eq_zero m, mul_zero, abs_zero]; positivity
  have q := φ.seminorm_nonneg (k N)
  grw [LinearMap.mk₂_apply, ← e, M.smul (w := ⇑g * w) _ (f.cons du.isDiv) (W g), map_smul, smul_eq_mul, abs_mul, this, abs_of_nonneg q]
  apply le_of_eq; ring

end Measures
end FormsAsCovers.Boundary
