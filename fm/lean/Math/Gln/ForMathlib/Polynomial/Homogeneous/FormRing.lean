import Gln.ForMathlib.WittJet.Isobaric
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Submodule AddMonoidAlgebra SetLike

noncomputable section

namespace Subalgebra

variable {K B M : Type*} [CommRing K] [CommRing B] [Algebra K B] [AddCancelCommMonoid M]
  (R : Subalgebra K B[M])

def forms (d : M) : Submodule K R := (lsingle d).range.comap R.val.toLinearMap

instance : GradedMonoid R.forms where
  one_mem := ⟨1, rfl⟩
  mul_mem := by
    rintro d i f g ⟨a, f_eq : single d a = f⟩ ⟨b, g_eq : single i b = g⟩
    exact ⟨a * b, by simp [← f_eq, ← g_eq, single_mul_single]⟩

variable (𝒜 : M → Submodule K B) [GradedMonoid 𝒜]

def rees : Subalgebra K B[M] :=
  { reesRing 𝒜 with algebraMap_mem' c := (single_mem_reesRing 𝒜).2 (algebraMap_mem_graded 𝒜 c) }

variable {𝒜} {I J : Ideal (rees 𝒜)} {s : Set (rees 𝒜)} {f : rees 𝒜} {d i : M} {a : B}

theorem single_mem_rees (ha : a ∈ 𝒜 d) : single d a ∈ rees 𝒜 := (single_mem_reesRing 𝒜).2 ha

def part (I : Ideal (rees 𝒜)) (d : M) : Submodule K B :=
  (I.restrictScalars K).map
    (Finsupp.lapply d ∘ₗ (coeffLinearEquiv K).toLinearMap ∘ₗ (rees 𝒜).val.toLinearMap)

theorem mem_part (eq : single d a = f) (hf : f ∈ I) : a ∈ part I d := ⟨f, hf, by simp [← eq]⟩

theorem part_le (I : Ideal (rees 𝒜)) : part I d ≤ 𝒜 d := map_le_iff_le_comap.2 fun f _ ↦ f.2 d

@[gcongr]
theorem part_mono (le : I ≤ J) : part I i ≤ part J i := Submodule.map_mono le

theorem part_sup : part (I ⊔ J) i = part I i ⊔ part J i := by
  rw [part, restrictScalars_sup, Submodule.map_sup]
  rfl

open scoped Pointwise in
theorem part_span_pow_le (hs : s ⊆ (rees 𝒜).forms d) {m : ℕ}
    (mul_le : ∀ g ∈ (rees 𝒜).forms i, .span {g} * .span s ^ m ≤ J) :
    part (.span s ^ m) (m • d + i) ≤ part J (m • d + i) := by
  have span_eq : Ideal.span s ^ m = .span (s ^ m) := span_pow s m
  have multiple (g : rees 𝒜) {f} (hf : f ∈ s ^ m) :
      (g * f).1.coeff (m • d + i) ∈ part J (m • d + i) := by
    obtain ⟨a, f_eq : single (m • d) a = f⟩ :=
      graded_pow_le (rees 𝒜).forms d m (pow_subset_pow _ (Set.pow_subset_pow_left hs hf))
    let gᵢ : rees 𝒜 := ⟨single i (g.1.coeff i), single_mem_rees (g.2 i)⟩
    have f_mem : f ∈ Ideal.span s ^ m := span_eq ▸ subset_span hf
    have mem : gᵢ * f ∈ J :=
      mul_le gᵢ ⟨_, rfl⟩ (Ideal.mul_mem_mul (mem_span_singleton_self gᵢ) f_mem)
    exact mem_part (by simp [← f_eq, gᵢ, single_mul_single, add_comm (m • d)]) mem
  rintro _ ⟨F, hF : F ∈ Ideal.span s ^ m, rfl⟩
  rw [span_eq] at hF
  obtain ⟨n, g, f, rfl⟩ := mem_span_set'.1 hF
  rw [map_sum]
  exact sum_mem fun l _ ↦ multiple (g l) (f l).2

variable {ℬ : ℝ → Submodule K B} [GradedMonoid ℬ] {σ : M →+ ℝ} {r r' : ℝ}

theorem coeff_mul_mem {f g : B[M]} (hf : ∀ e, f.coeff e ∈ ℬ (r + σ e))
    (hg : ∀ e, g.coeff e ∈ ℬ (r' + σ e)) (e) : (f * g).coeff e ∈ ℬ (r + r' + σ e) := by
  classical
  rw [coeff_mul]
  refine sum_mem fun a _ ↦ sum_mem fun b _ ↦ ite_mem.2 ⟨?_, fun _ ↦ zero_mem _⟩
  rintro rfl
  simpa only [map_add, add_add_add_comm] using mul_mem_graded (hf a) (hg b)

variable (ℬ σ) (le : ∀ e, 𝒜 e ≤ ℬ (σ e))

def coeffIdeal (r : ℝ) : Ideal (rees 𝒜) where
  carrier := {f | ∀ e, f.1.coeff e ∈ ℬ (r + σ e)}
  zero_mem' e := by simp
  add_mem' hf hg e := by simpa using add_mem (hf e) (hg e)
  smul_mem' g _ hf := by simpa using coeff_mul_mem (r := 0) (fun e ↦ by simpa using le e (g.2 e)) hf

variable {ℬ σ le}

theorem mem_coeffIdeal (eq : single d a = f) (ha : a ∈ ℬ (r + σ d)) : f ∈ coeffIdeal ℬ σ le r := by
  intro e
  obtain rfl | ne := eq_or_ne e d
  · simpa [← eq]
  · simp [← eq, ne]

instance : GradedMonoid (coeffIdeal ℬ σ le) where
  one_mem := mem_coeffIdeal (d := 0) rfl (by simpa using one_mem_graded ℬ)
  mul_mem _ _ _ _ := coeff_mul_mem

theorem coeffIdeal_mono (mono : Monotone ℬ) : Monotone (coeffIdeal ℬ σ le) :=
  fun _ _ r_le _ hf e ↦ mono (add_le_add_left r_le _) (hf e)

theorem part_coeffIdeal_le : part (coeffIdeal ℬ σ le r) d ≤ ℬ (r + σ d) :=
  map_le_iff_le_comap.2 fun _ hf ↦ hf d

end Subalgebra

namespace MvPolynomial

variable {σ K : Type*} [CommRing K] {w : σ → ℝ}

instance : SetLike.GradedMonoid fun e : ℕ ↦ weightLE K w e where
  one_mem := by simpa using (gradedMonoid_weightLE w).one_mem
  mul_mem _ _ _ _ hP hQ := by simpa using mul_mem_weightLE hP hQ

theorem isNoetherianRing_rees_weightLE [Finite σ] [IsNoetherianRing K] {q : ℕ} (pos : 0 < q)
    (hw : ∀ s, ∃ i : ℕ, w s = i / q) :
    IsNoetherianRing (Subalgebra.rees fun e : ℕ ↦ weightLE K w e) := by
  choose v w_eq using hw
  let Γ : AddSubmonoid (ℕ × (σ →₀ ℕ) × ℕ) :=
    (q • AddMonoidHom.fst ..).eqLocusM (((Finsupp.weight v).coprod (.id ℕ)).comp (.snd ..))
  have le_iff (e : ℕ) (a : σ →₀ ℕ) : a.weight w ≤ e ↔ ∃ i, (e, a, i) ∈ Γ := by
    have weight_eq : a.weight w = a.weight v / q := by
      simp [Finsupp.weight_apply, Finsupp.sum, w_eq, Finset.sum_div, mul_div_assoc]
    rw [weight_eq, div_le_iff₀' (by positivity)]
    norm_cast
    exact le_iff_exists_add
  obtain ⟨S, S_eq, finite⟩ := Γ.fg_iff.1 (AddSubmonoid.fg_eqLocusM ..)
  let term (x : ℕ × (σ →₀ ℕ) × ℕ) := single x.1 (monomial x.2.1 (1 : K))
  have term_mem {x} (hx : x ∈ Γ) : term x ∈ Algebra.adjoin K (term '' S) := by
    rw [← S_eq] at hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => exact one_mem _
    | add x y _ _ hx hy => simpa [term, single_mul_single] using mul_mem hx hy
  refine isNoetherianRing_of_fg (Subalgebra.fg_def.2
    ⟨term '' S, finite.image _, le_antisymm (Algebra.adjoin_le ?_) fun F hF ↦ ?_⟩)
  · rintro _ ⟨⟨e, a, i⟩, mem, rfl⟩
    have le : a.weight w ≤ e := (le_iff e a).2 ⟨i, S_eq.le (AddSubmonoid.subset_closure mem)⟩
    exact Subalgebra.single_mem_rees (weightLE_mono le (monomial_mem_weightLE ..))
  ·
    rw [← F.sum_coeff_single]
    refine sum_mem fun e _ ↦ ?_
    rw [(F.coeff e).as_sum, ← lsingle_apply (R := K), map_sum]
    refine sum_mem fun a ha ↦ ?_
    obtain ⟨i, mem⟩ := (le_iff e a).1 (mem_weightLE.1 (hF e) a ha)
    simpa [term, smul_monomial] using Subalgebra.smul_mem _ (term_mem mem) ((F.coeff e).coeff a)

end MvPolynomial
