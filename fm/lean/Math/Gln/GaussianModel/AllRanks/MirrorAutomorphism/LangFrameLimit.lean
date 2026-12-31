import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangFrameVectors
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Defs

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset Lin.Sub Function Far Mirror 𝔸

section
variable {I Λ ρ : Type} [Finite ρ] {𝒰 : Ultrafilter I} {E : I → Lin} [∀ i, Tensor (E i)] {ε : ℝ} {S : Set Site}

theorem Mirror.below_ultralimit {K K' : ∀ i, Λ → (E i).Sub Unit} [∀ l, HasLim (K · l)] [∀ l, HasLim (K' · l)] (h : ∀ᶠ i in 𝒰, Below ε (K i) (K' i)) :
    Below ε (fun l => ulim 𝒰 (K · l)) fun l => ulim 𝒰 (K' · l) := fun σ _ l C => by
  obtain ⟨C, _, rfl⟩ := exists_ultralimit_eq C
  have : Tendsto (fun i => weightOf (C i)) 𝒰 (𝓝 (weightOf (ulim 𝒰 C))) :=
    tendsto_finsetSum _ fun s _ => by simpa [slotOf] using tendsto_rk_ultralimit 𝒰 fun i => (C i).map (.pull fun _ : Unit => s)
  exact le_of_tendsto_of_tendsto (tendsto_solutionCount_ulim 𝒰 _ C fun i s => K i (l s))
    ((tendsto_solutionCount_ulim 𝒰 _ C fun i s => K' i (l s)).add (this.const_mul ε)) (h.mono fun i h => h σ l (C i))

theorem Mirror.exists_gather (c : S.Countable) : ∃ A : Set Site, A.Countable ∧ ∀ T : Set Site, T.Countable → ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ g '' T ⊆ A := by
  classical
  let u := Set.Infinite.natEmbedding Sᶜ fun h => Set.not_countable_univ (S.union_compl_self ▸ c.union h.countable)
  refine ⟨_, c.union (Set.countable_range (u · |>.1)), fun T d => ?_⟩
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 d
  obtain ⟨g, e⟩ := Site.exists_extend (c.union d) (f := fun s => if s ∈ S then s else u (f s)) fun s a t b e => by
    dsimp at e; split_ifs at e with x y y
    exacts [e, ((u _).2 (e ▸ x)).elim, ((u _).2 (e ▸ y)).elim, i (a.resolve_left x) (b.resolve_left y) (u.injective (Subtype.ext e))]
  exact ⟨g, fun s m => by simp [e s (.inl m), m], Set.image_subset_iff.2 fun s m => by by_cases h : s ∈ S <;> simp [e s (.inr m), h]⟩

variable (𝒰) in
theorem Mirror.exists_ultralimit_rel [Countable Λ] (c : S.Countable) (R : ∀ i, Λ → (E i).Sub (ρ ⊕ Unit)) : ∃ R' : Λ → (FieldUltraproduct 𝒰 E).Sub (ρ ⊕ Unit),
    ∀ (K : ∀ i, (E i).Sub Unit) (T : ∀ i, Λ → (E i).Sub Unit) [∀ l, HasLim (T · l)] ε, (∀ i, On S (K i)) →
      (∀ᶠ i in 𝒰, Akin ε (fun l => (R i l).relImage ((K i).pow ρ)) (T i)) →
        Akin ε (fun l => (R' l).relImage ((ulim 𝒰 K).pow ρ)) fun l => ulim 𝒰 (T · l) := by
  obtain ⟨A, a, h⟩ := exists_gather c
  choose T d o using fun i => HasLim.exists_on (R i)
  choose g fix sub using fun i => h _ (d i)
  have lim l : HasLim fun i => perm (g i) (R i l) := .of_on a fun i => On.mono (On.image (o i l) _) (sub i)
  refine ⟨fun l => ulim 𝒰 fun i => perm (g i) (R i l), fun K T _ ε k h => ?_⟩
  have := HasLim.of_on c k
  have h : ∀ᶠ i in 𝒰, Akin ε (fun l => (perm (g i) (R i l)).relImage ((K i).pow ρ)) (T i) := h.mono fun i h => by
    simpa [On.fixed (k i) (fix i)] using (Alike.perm (g i) _).trans_akin h
  simpa using Akin.mk (below_ultralimit (h.mono fun _ => Akin.le)) (below_ultralimit (h.mono fun _ => Akin.ge))

end

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n q : ℕ} {p : Nat.Primes} {Q' : Width (deepScale τ p)} [Q'.Linear] {Λ : Type} {s κ θ : ℝ}
  {K : Set (Fin n → 𝔸)}

theorem Mirror.eventually_abs_sub_le {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
    [SecondCountableTopology V] [T2Space V] [MeasureTheory.MeasureSpace V] [BorelSpace V] [(MeasureTheory.volume (α := V)).IsAddHaarMeasure] [Finite Λ]
    (E : Λ → Divisor (Shift V) V) (z : 0 < θ) : ∀ᶠ u in 𝓝 0, ∀ l x, |E l (u + x) - E l x| ≤ θ :=
  (((shift (V := V)).continuous.tendsto 0).eventually ((Divisor.Uniform.of_finite (Set.finite_range E)).continuous θ z)).mono fun _ h l => h _ ⟨l, rfl⟩

theorem Mirror.exists_card_le (k : IsCompact K) : ∃ D : ℝ, ∀ᶠ g in recedingFilter n, #(finite_address g k).toFinset / density g ≤ D := by
  obtain ⟨f, one, -, c, -⟩ := exists_continuous_one_zero_of_isCompact k isClosed_empty (by simp)
  refine ⟨_, ((tendsto_degree ⟨f, c⟩).eventually_le_const (lt_add_one _)).mono fun g h => le_trans (div_le_div_of_nonneg_right ?_ (density_pos g).le) h⟩
  have one t (m : t ∈ (finite_address g k).toFinset) : f (address g t) = 1 := one (by simpa using m)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (finite_address g k).toFinset) (fun t m => by simp [one t m]) (by simp))
  rw [sum_eq_card_nsmul (b := 1) fun t m => by simp [one t m]]; simp

namespace Residue
variable (𝕜 : Residue W p) (g : GL (Fin n) 𝔸) (α : Fin n → ℤ)

theorem farModel_eq (s w) {l : Cond n} {S} (h : vectors g l.1 ⊆ S) : 𝕜.farModel g α s w l =
    (𝕜.frames.frame (w * (s * density g))).model (l.2 / w) S (fun t => (res p α t).val) fun t => l.1 (address g t) / (w * density g) :=
  Acts.model_subset _ h fun t _ m => by simp_all

theorem exists_lang_far (g₀ : GL (Fin n) 𝔸) (α : Fin n → ℤ) (z : 0 < s) (w : Pos) (F' : 𝕜.ordinary.Frame Q') (two : 2 ≤ q) (k0 : 0 ≤ κ) (wide : 2 * p * κ * s < Q'.scale) (t0 : 0 ≤ θ) (v : Λ → ℝ)
    {O : Λ → ZMod p → (Fin n → ℚ) → ℝ} (le : ∀ l k t, O l k t ≤ κ) (M : ℕ) :
    ∃ R : Λ → 𝕜.k.Sub (Fin (q * M) ⊕ Unit), (∀ l, On F'.sitesᶜ ((R l).comap .inl)) ∧
      ∀ g, density g = density g₀ → ∀ (γ : ZMod p → ℝ) S (ψ : Λ → ContinuousProfile n) δ, 0 ≤ γ → |(q : ℝ) * ∑ c, γ c - 1| < 1 →
      (∀ c, γ c * Q'.scale < θ * (w * (s * density g))) → 0 ≤ δ → (∀ l, vectors g (ψ l) ⊆ S) → Set.InjOn (res p α) S → (∀ l u, ψ l u ≤ w * density g) →
      (∀ l, degree g (ψ l) + δ * (#S / density g) ≤ M * w) →
      (∀ k, ∃ (σ : Equiv.Perm _) (b : _), (∀ t ∈ S, res p α (σ t) = res p α t + b ∧
        ∀ l c, 0 < γ c → |O l (k + c * res p α (σ t)) (σ t) - max (ψ l (address g t)) 0| ≤ δ) ∧
          ∀ t l c, 0 < γ c → 0 < O l (k + c * res p α (σ t)) (σ t) → t ∈ S) →
      Akin (θ + 3 * (δ * (#S / density g) / w) + (2 + M) * |(q : ℝ) * ∑ c, γ c - 1|) (fun l => (R l).relImage ((F'.residueOrderPolys 1 γ).pow _))
        fun l => 𝕜.farModel g α s w (ψ l, v l) := by
  have r := density_pos g₀
  generalize density g₀ = ρ at r
  have w0 := w.2
  have e := 𝕜.frames.scale_width (l := w * (s * ρ)) (by positivity)
  obtain ⟨R, off, h⟩ := exists_lang_vectors (κ := κ / (w * ρ)) F' (𝕜.frames.frame (w * (s * ρ))) (by rw [e]; positivity) two (by positivity)
    (by convert wide using 1; rw [e]; field_simp) t0 (v · / w) (res p α) (O := (O · · · / (w * ρ))) (fun l k t => by gcongr; apply le) M
  refine ⟨R, off, fun g same γ S ψ δ g0 one thin d0 sub inj small many near => ?_⟩
  subst same
  have c : δ / (w * density g) * #S = δ * (#S / density g) / w := by ring
  have m (x : ℝ) : max x 0 / (w * density g) = max (x / (w * density g)) 0 := by rw [← max_div_div_right (by positivity), zero_div]
  convert h γ S (fun l t => max (ψ l (address g t)) 0 / (w * density g)) (δ / (w * density g)) g0 one (by rwa [e]) (by positivity) inj
    (fun l t => ⟨by positivity, div_le_one_of_le₀ (max_le (small ..) (by positivity)) (by positivity)⟩) (fun l => ?_) fun k => ?_ using 2 with l
  · rw [c]
  · simp only [𝕜.farModel_eq g α s w (l := (ψ l, v l)) (sub l), m, Acts.model_max]
  · rw [c, ← sum_div, ← sum_subset (sub l) (by simp +contextual), mul_comm, ← div_div, ← add_div, div_le_iff₀ w0]; exact many l
  obtain ⟨σ, b, x, y⟩ := near k
  refine ⟨σ, b, fun t m => ⟨(x t m).1, fun l c z => ?_⟩, fun t l c z h => y t l c z ((div_pos_iff_of_pos_right (by positivity)).1 h)⟩
  rw [← sub_div, abs_div, abs_of_pos (mul_pos w0 r)]; gcongr; exact (x t m).2 l c z

end Residue
end Grand
