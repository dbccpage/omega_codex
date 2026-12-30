import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Operator.PullCoefficients
import Gln.ArtinConjecture.AllFields.Chains.Pullback
noncomputable section
open scoped Classical
open Function
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Ch.Pl.NonClosedFamilyPullback
open ArtinSoluble.Z.K
variable {R G Γ I J 𝒜 B M N W Y : Type} [CommRing R] [Group G] [Group Γ] [AddCommGroup B] [Module R B] [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup W] [Module R W] {𝔉 : Fib G I} {D : ℕ} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ}
  {Ψ : Sys R Γ J B} {Φ : Sys R (G × Γ) (I × J) (Y → W)} {mv : G × Γ → Y → Y} {k : B → Y → W} {ℓ : J → Y → 𝒜}
  {s u v : List J} {b : B} {t : List I} {y : Y} {j : J}

variable {D' : ℕ} {f' f'' : List 𝒜 → List I → ℤ} (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (hf : IsPre 𝔉 D α good f)

variable (𝔉 D f Ψ Φ k ℓ) in
def up : Ψ.Ch →ₗ[R] Φ.Ch := Ψ.desc fun s b => 𝔉.pull D f ℓ Φ.of s (k b)

include h hf

theorem isCo : Ψ.IsCo fun s b => 𝔉.pull D f ℓ Φ.of s (k b) where
  nil := by simp
  lin s := by
    by_cases n : s = []; constructor <;> simp [n]
    have m {b} (hb : b ∈ Ψ.sub s) : k b ∈ Fib.pullable 𝔉 f Φ ℓ s :=
      Fib.mem_pullable.2 fun _ hu => ⟨coef_mem_finiteSupport h hf hb hu, fun t => coef_cell h hf hb hu (List.Subset.refl t)⟩
    refine ⟨fun a ha b hb => ?_, fun r a ha => ?_⟩
    · rw [(h.lin s n).add a ha b hb, (Fib.pull_lin Φ.isCo_of.lin s).add _ (m ha) _ (m hb)]
    · rw [(h.lin s n).smul r a ha, (Fib.pull_lin Φ.isCo_of.lin s).smul _ _ (m ha)]
  null s b hb n := by
    rw [← s.map_id, ← 𝔉.pull_zero (D := D) (f := f) (ℓ := ℓ) s (k b)]
    exact Fib.pull_eq_of_coef id fun u hu t r o => by simpa using Sys.of_null ((coef_sub h hf hb hu o).2 (.inr n))
  inv γ s b hb _ := Fib.pull_eq_of_coef _ fun u hu t r o => by
    have m := (coef_sub h hf hb hu o).1
    rw [← Φ.isCo_of.inv (1, γ) _ _ m (h.valid.sub_act _ _ _ m), ← coef_act h hf hb hu, h.act]
    simp only [show 𝔉.act 1 = id from funext hf.valid.act_one, List.map_id]

theorem ez_coef_term_mem_fins (hb : b ∈ Ψ.sub s) (hu : u ⊆ s) (v) : (fun t => ez (Φ.of · (coef f ℓ (k b) u t)) t v) ∈ fins R Φ.Ch 𝔉 :=
  map_mem_fins (coef_mem_finiteSupport h hf hb hu) (fun t x => ez (Φ.of · x) t v) (by simp)

theorem map_up [Module R M] (φ : Φ.Ch →ₗ[R] M) (hb : b ∈ Ψ.sub s) : φ (up 𝔉 D f Ψ Φ k ℓ (Ψ.of s b)) = 𝔉.pull D f ℓ (fun r x => φ (Φ.of r x)) s (k b) := by
  rw [up, (isCo h hf).desc_of hb]
  simp only [pull_eq, diag, map_sum, map_zsmul, term, ← Shuffle.map_eilenbergZilber₂]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (φ.toAddMonoidHom.map_finsum (ez_coef_term_mem_fins h hf hb (List.take_subset _ _) _))

theorem deg_up : Deg D (up 𝔉 D f Ψ Φ k ℓ) := fun n x => Sys.mem_of_deg _ fun s b hb l => by
  rw [up, (isCo h hf).desc_of hb, pull_eq]
  refine sum_mem fun i m => zsmul_mem (finsum_induction (· ∈ DifferentialGrading.X _) (zero_mem _) (fun _ _ => add_mem) fun o => ?_) _
  by_cases z : coef f ℓ (k b) (s.take (i + 1)) o.out = 0; simp [z]
  obtain ⟨y, a, n⟩ := coef_ne z
  have := (coef_supp h hf hb (List.take_subset _ _) a n).2.1
  exact Shuffle.ez_mem_of_forall_mem fun r _ e _ _ => Sys.of_mem (by simp at m e this; omega)

theorem up_add (hf' : IsPre 𝔉 D α good f') (hf'' : IsPre 𝔉 D α good f'')
    (e : ∀ a, (∀ x ∈ a, x ∈ good) → ∀ t (w : W), f'' a t • w = (f a t + f' a t) • w) :
    up 𝔉 D f'' Ψ Φ k ℓ = up 𝔉 D f Ψ Φ k ℓ + up 𝔉 D f' Ψ Φ k ℓ := Sys.hom_ext fun s _ b hb => by
  rw [up, up, up, LinearMap.add_apply, (isCo h hf).desc_of hb, (isCo h hf').desc_of hb, (isCo h hf'').desc_of hb]
  simp only [pull_eq, diag, ← Finset.sum_add_distrib, term]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := List.take_subset (i + 1) s
  rw [← smul_add, ← (sum_lin 𝔉).add _ (ez_coef_term_mem_fins h hf hb hu _) _ (ez_coef_term_mem_fins h hf' hb hu _)]; congr 2; ext t
  refine .trans (sh_congr fun _ _ => congrArg _ (funext fun y => ?_)) ((cell_lin Φ.isCo_of.lin t (List.drop_subset i s)).add _
    (coef_cell h hf hb hu (List.Subset.refl t)) _ (coef_cell h hf' hb hu (List.Subset.refl t)))
  by_cases z : k b y = 0; simp [coef, z]
  exact (e _ (List.forall_mem_map.2 fun j m => (h.lat j b (mem_one h hb (hu m)) y z).1) _ _).trans (add_smul ..)

theorem d_up (hf' : IsPre 𝔉 D' α good f') (odd : (-1 : ℤ) ^ D' = -1 * (-1) ^ D)
    (cl : ∀ a, (∀ x ∈ a, x ∈ good) → ∀ t, t ≠ [] → ¬ 𝔉.bd t → ∀ w : W, bdry (f a) t • w = (cob (f · t) a + (-1) ^ a.length * f' a t) • w) (hb : b ∈ Ψ.sub s) :
    d (up 𝔉 D f Ψ Φ k ℓ (Ψ.of s b)) = up 𝔉 D f Ψ Φ k ℓ (d (Ψ.of s b)) + (-1 : ℤ) ^ s.length • up 𝔉 D' f' Ψ Φ k ℓ (Ψ.of s b) := by
  have a : 𝔉.pull D f ℓ (fun r x => Φ.D (Φ.of r x)) (s.map id) (k b) = 𝔉.pull D f ℓ (fun r x => cob (Φ.of · x) r) s (k b) :=
    Fib.pull_eq_of_coef id fun u hu t r o => by simpa using h.valid.d_of (coef_sub h hf hb hu o).1
  rw [List.map_id] at a
  rw [← Sys.D_apply, map_up h hf _ hb, a, up, up, (isCo h hf).desc_d h.base hb, (isCo h hf').desc_of hb, ← sub_eq_iff_eq_add]
  have z : coef f ℓ (k b) [] = 0 := by ext; simp [coef, hf.nil]
  simp only [pull_eq]
  refine .trans ?_ ((diag_cob (fun u v => (-1 : ℤ) ^ (D * (v.length + 1)) • term 𝔉 Φ.of (coef f ℓ (k b) u) v) s).trans (by simp [z, term, Fib.sum]))
  simp only [diag, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i m => ?_
  have c (c : List J → Φ.Ch) (v : List J) : cob (fun v => (-1 : ℤ) ^ (D * (v.length + 1)) • c v) v = (-1 : ℤ) ^ (D * v.length) • cob c v := by
    rw [← cob_smul]; exact cob_congr fun t _ e => by rw [e]
  have l : (-1 : ℤ) ^ (s.take (i + 1)).length = (-1) ^ (s.length + (s.drop i).length + 1) :=
    neg_one_pow_congr (by simp only [Nat.even_iff]; simp at m ⊢; omega)
  rw [term_cob h hf hb (List.take_subset _ _) ⟨Φ.isCo_of.nil, Φ.isCo_of.lin, Φ.isCo_of.null, fun _ => Φ.isCo_of.inv _⟩ (List.drop_subset _ _) hf' cl, cob_smul, c]
  simp only [pow_mul, odd, pow_add, l, mul_pow]
  rcases neg_one_pow_eq_or ℤ D with e | e <;> rw [e] <;> module

end ArtinAllFields.Ch.Pl.NonClosedFamilyPullback
