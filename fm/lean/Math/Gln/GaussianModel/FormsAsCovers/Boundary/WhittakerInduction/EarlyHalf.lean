import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.SmallBump
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.FourierExpansion

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Grand.Test Grand.𝔸 Filter Topology Set Support
open Matrix hiding vec map
open GaussianFoundations.Ideles (Adele)
variable {P : Type} {n j : ℕ} [HasField n] [Divisors P] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E]
  {l l' : Multiset (P → ℝ)} {K : Set (Frame n (j + 1))} {w : Frame n (j + 1) → ℂ} {φ b : Test (Fin n) ℝ} {μ : Test (Fin n) ℂ}

variable (early μ j) in
def Measures.Kills (M : Measures S late E) : Prop := ∀ {l l'} {K : Set (Frame n (j + 1))} {w}, (∀ u ∈ l, S.IsDiv u ∧ 0 ≤ u) → Under l' l →
  (∀ u ∈ l', S.IsDiv u) → IsCompact K → (∀ Λ ∈ K, Indep Λ ∧ Good early late S j l (Fin.tail Λ)) → IsWeight K w →
  M.ν l' (fun Λ => (average μ w Λ).re) = 0

variable (n) in
def first (i : Fin (frank n)) : Fld n := if i.1 = 0 then 1 else 0

theorem square_eq_first (lt : j < frank n) {Λ : Frame n (j + 1)} {v} :
    (square Λ *ᵥ v = fun i => algebraMap _ _ (first n i)) ↔ (fun i => Λ i ⬝ᵥ v) = Pi.single 0 1 := by
  simp only [funext_iff]
  refine ⟨fun e i => ?_, fun e i => ?_⟩
  · simpa [mulVec, square, first, Pi.single_apply, Fin.is_le] using e (i.castLE lt)
  by_cases h : i.1 < j + 1
  · simp only [mulVec, square, of_apply, h, ↓reduceDIte, e]; simp [first, Pi.single_apply]
  · simp only [mulVec, square, of_apply, h, ↓reduceDIte]; simp [first, show i.1 ≠ 0 by omega]

structure Selects (b : Test (Fin n) ℝ) : Prop where
  one : ∀ᶠ y in 𝓝 (rat (restrictionCoordinates n (first n))), b y = 1
  eq {t} : rat (restrictionCoordinates n t) ∈ tsupport b → t = first n

variable (n) in
theorem exists_selects : ∃ b : Test (Fin n) ℝ, Selects b := by
  let x : Fin n → 𝔸 := fun _ => (2⁻¹, 0)
  have m : tile (Fin n) ∈ 𝓝 x := set_pi_mem_nhds finite_univ fun _ _ =>
    prod_mem_nhds (Ico_mem_nhds (by norm_num) (by norm_num)) (isOpen_Zhat.mem_nhds (zero_mem _))
  have k := ((continuous_add_const _).tendsto' (rat (restrictionCoordinates n (first n))) x (add_sub_cancel ..)) m
  obtain ⟨C, a, s, c⟩ := local_compact_nhds (interior_mem_nhds.2 k)
  obtain ⟨b, one, -, -, s⟩ := exists_plateau c isOpen_interior s
  refine ⟨b, mem_of_superset a one, fun {t} e => (restrictionCoordinates n).injective (sub_eq_zero.1 ((existsUnique_mem_tile x).unique ?_ (by simpa using mem_of_mem_nhds m)))⟩
  rw [map_sub, sub_add_eq_add_sub, add_sub_assoc]
  exact (interior_subset (s e) :)

theorem Selects.irrational (h : Selects b) (lt : j < frank n) {Λ : Frame n (j + 1)} {v} (m : resMat n (square Λ) *ᵥ adelicCoordinates n v ∈ tsupport b)
    (ne : (fun i => Λ i ⬝ᵥ v) ≠ Pi.single 0 1) : ∃ i, Λ i ⬝ᵥ v ∉ range (algebraMap (Fld n) _) := by
  contrapose! ne
  have (i : Fin (frank n)) : ∃ t : Fld n, (square Λ *ᵥ v) i = algebraMap _ _ t := by
    simp only [mulVec, square, of_apply]
    split; exacts [(ne _).imp fun _ => Eq.symm, ⟨0, by simp⟩]
  choose t e using this
  rw [resMat_adelicCoordinates, funext e, adelicCoordinates_rat] at m
  exact (square_eq_first lt).1 (h.eq m ▸ funext e)

def selected (φ b : Test (Fin n) ℝ) (Λ : Frame n j) := rePart (along (toComplex φ) (toComplex b) (resMat n (square Λ)))

@[simp] theorem selected_apply (Λ : Frame n j) (y) : selected φ b Λ y = φ y * b (resMat n (square Λ) *ᵥ y) := by simp [selected]

theorem fits_orbit (m : HasCompactSupport μ) (le : Under l' l) (d : ∀ u ∈ l', S.IsDiv u) (c : IsCompact K)
    (g : ∀ Λ ∈ K, Indep Λ ∧ Good early late S (j + 1) l Λ) : Fits S late l' (orbit μ K) :=
  ⟨isCompact_orbit m c, forall_mem_image.2 fun _ e => (g _ e.2).1.unslide _, d,
    forall_mem_image.2 fun _ e => ((Eventually.self_of_nhds (g _ e.2).2).1 _ (sameFlag_unslide _ _)).mono isLower_vertical le⟩

theorem Measures.tendsto_early (M : Measures S late E) (h : Halves S early late) (ih : M.Kills j early μ) (lt : j < frank n) (m : HasCompactSupport μ)
    (dl : ∀ u ∈ l, S.IsDiv u ∧ 0 ≤ u) (le : Under l' l) (d : ∀ u ∈ l', S.IsDiv u) (c : IsCompact K)
    (good : ∀ Λ ∈ K, Indep Λ ∧ Good early late S (j + 1) l Λ) (hw : IsWeight K w) {F : E →ₗ[ℝ] ℝ}
    (pair : ∀ w, IsWeight (orbit μ K) w → ∃ T, IsPairing (orbit μ K) T ∧ ∀ φ f, T φ f = F (M.ν (early φ ::ₘ l') fun Λ => f Λ * w Λ))
    (sel : Selects b) (cφ : HasCompactSupport φ) :
    Tendsto (fun π => ∑ i, F (M.ν (early (selected φ b (π.pt i)) ::ₘ l') fun Λ => π.ω i Λ * (average μ w Λ).re)) (parts (orbit μ K)) (𝓝 0) := by
  have fit := fits_orbit m le d c good
  let R (φ) (w : Frame n (j + 1) → ℂ) (π : Part (orbit μ K)) := ∑ i, F (M.ν (early (selected φ b (π.pt i)) ::ₘ l') (⇑(π.ω i) * fun Λ => (average μ w Λ).re))
  suffices ∀ Λ₀ ∈ K, ∃ U ∈ 𝓝 Λ₀, ∀ g : C(_, ℝ), tsupport g ⊆ U → Tendsto (R φ fun Λ => g Λ • w Λ) (parts _) (𝓝 0) by
    have _ := parts_neBot c
    obtain ⟨σ, t⟩ := (eventually_parts this).exists
    have e : ∑ i, (fun Λ => σ.ω i Λ • w Λ) = w := by
      ext Λ; rw [Finset.sum_apply, ← Finset.sum_smul]
      by_cases k : Λ ∈ K; exacts [by rw [σ.sum k, one_smul], by rw [hw.eq_zero k, smul_zero]]
    change Tendsto (R φ w) _ _
    convert tendsto_finsetSum .univ fun i _ => t i using 2
    · conv_lhs => rw [← e]
      simp only [R, average_sum (w := fun i Λ => σ.ω i Λ • w Λ) m fun i => (hw.inter _).1, Finset.mul_sum, map_sum]
      exact Finset.sum_comm
    · simp
  have sub (g : C(Frame n (j + 1), ℝ)) : orbit μ (K ∩ tsupport g) ⊆ orbit μ K := image_mono (prod_mono_right inter_subset_left)
  have fg (g : C(Frame n (j + 1), ℝ)) := fit.anti (isCompact_orbit m (c.inter_right (isClosed_tsupport g))) (sub g)
  have W (g) := ((hw.inter g).average m).re
  have key (ψ ψ' g) (z : M.ν (early ψ' ::ₘ l') (fun Λ => (average μ (fun Λ => (g : C(Frame n (j + 1), ℝ)) Λ • w Λ) Λ).re) = 0)
      (e : ∀ a ∈ orbit μ (K ∩ tsupport g), HasCompactSupport ⇑(selected ψ b a - ψ') ∧
        ∀ v, adelicCoordinates n v ∈ tsupport ⇑(selected ψ b a - ψ') → ∃ i, a i ⬝ᵥ v ∉ range (algebraMap (Fld n) _)) :
      Tendsto (R ψ fun Λ => g Λ • w Λ) (parts _) (𝓝 0) := by
    obtain ⟨T, p, eq⟩ := pair _ ((W g).mono (sub g))
    have t := p.tendsto (Φ := selected ψ b) fit.1 (isFamily_along (by fun_prop) _ _).re
    rw [p.value_eq fit.1 ψ' fun a _ => ?_, eq] at t
    · simp only [ContinuousMap.one_apply, one_mul, z, map_zero] at t
      exact t.congr fun π => Finset.sum_congr rfl fun _ _ => eq ..
    by_cases! k : a ∉ orbit μ (K ∩ tsupport g)
    · refine ⟨_, (fg g).1.isClosed.compl_mem_nhds k, fun f s => ?_⟩
      rw [eq, eq, show (fun Λ => f Λ * _) = 0 from funext fun Λ => ((W g).inter f).eq_zero fun e => s e.2 e.1]; simp
    simp only [← sub_eq_zero (b := T ψ' _), ← LinearMap.sub_apply, ← map_sub]
    refine of_local (Q := fun φ => ∃ U ∈ 𝓝 a, ∀ f : C(_, ℝ), tsupport f ⊆ U → T φ f = 0) (fun _ _ ⟨U, u, x⟩ ⟨V, v, y⟩ =>
      ⟨_, inter_mem u v, by simp +contextual [x, y]⟩) (e a k).1 ⟨univ, by simp⟩ ((adelicCoordinates n).surjective.forall.2 fun v mem => ?_)
    obtain ⟨i, irr⟩ := (e a k).2 v mem
    obtain ⟨O, o, near⟩ := h.exists_near ((fg g).indep a k) irr
    refine ⟨O, o, fun χ _ s => ?_⟩
    obtain ⟨U, u, z⟩ := M.exists_null ((fg g).cons (h.isDiv χ)) (W g) ((near χ s).mono isLower_null (.of_subset (by simp)))
    exact ⟨U, u, fun f s => by rw [eq, z f s, map_zero]⟩
  have zero (g : C(Frame n (j + 1), ℝ)) := M.unit (fg g) (u := early 0) (by simp) (W g)
  refine fun Λ₀ mem => of_local (Q := fun φ => ∃ U ∈ 𝓝 Λ₀, ∀ g : C(_, ℝ), tsupport g ⊆ U → Tendsto (R φ fun Λ => g Λ • w Λ) (parts _) (𝓝 0))
    (fun φ ψ ⟨U, u, x⟩ ⟨V, v, y⟩ => ⟨_, inter_mem u v, fun g s => ?_⟩) cφ ⟨univ, univ_mem, fun g _ => key 0 0 g (zero g) fun a _ => ?_⟩
    ((adelicCoordinates n).surjective.forall.2 fun v _ => ?_)
  · obtain ⟨T, -, eq⟩ := pair _ ((W g).mono (sub g))
    have e (φ) : R φ (fun Λ => g Λ • w Λ) = riemann T (selected φ b) := funext fun π => Finset.sum_congr rfl fun _ _ => (eq ..).symm
    have a (Λ : Frame n (j + 1)) : selected (φ + ψ) b Λ = selected φ b Λ + selected ψ b Λ := by ext; simp [add_mul]
    convert (x g (s.trans inter_subset_left)).add (y g (s.trans inter_subset_right)) using 2
    exacts [by simp only [e]; simp [riemann, a, Finset.sum_add_distrib], by simp]
  · simp [show ⇑(selected 0 b a) = 0 by ext; simp, HasCompactSupport.zero]
  have cμ := isCompact_univ_pi fun _ : Fin j => m
  by_cases e : (fun i => Λ₀ i ⬝ᵥ v) = Pi.single 0 1
  · obtain ⟨φ₀, Ψ, bump, dΨ, pΨ, null, next⟩ := (Eventually.self_of_nhds (good _ mem).2).2 v e
    obtain ⟨O, o, under⟩ := h.exists_le bump
    obtain ⟨U, u, O', o', one⟩ := mem_nhds_prod_iff.1 <| cμ.eventually_forall_of_forall_eventually (x₀ := (Λ₀, adelicCoordinates n v))
      (P := fun p x => b (resMat n (square (unslide x p.1)) *ᵥ p.2) = 1) fun x _ =>
        (Continuous.tendsto' (f := fun p : (Frame n (j + 1) × _) × _ => resMat n (square (unslide p.2 p.1.1)) *ᵥ p.1.2) (by fun_prop) _ _
        (by rw [resMat_adelicCoordinates, (square_eq_first lt).2 ((sameFlag_unslide x Λ₀).dot_iff.2 e), adelicCoordinates_rat])).eventually sel.one
    have u' := cμ.eventually_forall_of_forall_eventually (x₀ := Λ₀) (P := fun Λ x => Near late S.Null {Ψ} (unslide x Λ)) fun x _ =>
      ((continuous_unslide continuous_snd continuous_fst).tendsto _).eventually (null _ (sameFlag_unslide x Λ₀)).eventually
    refine ⟨_, inter_mem o o', fun ψ _ s => ⟨_, inter_mem u (u'.and ((continuous_id.finTail.tendsto Λ₀).eventually next.eventually)),
      fun g t => key ψ ψ g ?_ ?_⟩⟩
    · have d' : ∀ u ∈ early φ₀ ::ₘ l, S.IsDiv u ∧ 0 ≤ u := Multiset.forall_mem_cons.2 ⟨⟨h.isDiv _, (h.nonneg bump.1 bump.2).1⟩, dl⟩
      obtain ⟨l'', f, -, low, eq⟩ := M.exists_lower ((fg g).cons (h.isDiv ψ)) (W g) dΨ pΨ (forall_mem_image.2 fun _ k => (t k.2.2).2.1 _ k.1) d'
        (le.cons _ (under ψ (s.trans inter_subset_left)).choose_spec)
      exact eq.symm.trans (ih (Multiset.forall_mem_map_iff.2 fun u k => ⟨((d' u k).1.sub dΨ).sup .zero, le_sup_right⟩) low f.div
        (c.inter_right (isClosed_tsupport g)) (fun Λ k => ⟨(good Λ k.1).1, (t k.2).2.2⟩) (hw.inter g))
    · refine forall_mem_image.2 fun p k => ?_
      have : ⇑(selected ψ b (unslide p.1 p.2) - ψ) = 0 := funext fun y => by
        by_cases z : ψ y = 0
        · simp [z]
        · simp [one (a := (p.2, y)) ⟨(t k.2.2).1, (s (subset_tsupport _ z)).2⟩ _ k.1]
      simp [this, HasCompactSupport.zero]
  obtain ⟨U, u, O, o, ne⟩ := mem_nhds_prod_iff.1 <| (Continuous.tendsto (f := fun (p : Frame n (j + 1) × _) i => p.1 i ⬝ᵥ (adelicCoordinates n).symm p.2)
    (by fun_prop) (Λ₀, adelicCoordinates n v)).eventually_ne (b₂ := Pi.single 0 1) (by simpa using e)
  refine ⟨O, o, fun ψ cψ s => ⟨U, u, fun g t => key ψ 0 g (zero g) (forall_mem_image.2 fun p k => ?_)⟩⟩
  rw [sub_zero, show ⇑(selected ψ b (unslide p.1 p.2)) = _ from funext (selected_apply _)]
  refine ⟨cψ.mul_right, fun v mem => sel.irrational lt (tsupport_comp_subset_preimage b (f := (resMat n (square (unslide p.1 p.2)) *ᵥ ·))
    (by fun_prop) (tsupport_mul_subset_right mem))
    (mt (sameFlag_unslide _ _).dot_iff.1 ?_)⟩
  simpa using ne (a := (p.2, _)) ⟨t k.2.2, s (tsupport_mul_subset_left mem)⟩

end FormsAsCovers.Boundary
