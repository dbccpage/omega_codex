import Gln.GaussianModel.AllRanks.Volume.SystemsNearUnits

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Volume MulOpposite
open Submodule (span subset_span)
open scoped Pointwise
export Grand.Volume (Sep)

variable {K F K' F' : Type} [OpField K] [OpField F] [Consts K F] [OpField K'] [OpField F'] [Consts K' F'] {N M N' M' R C : Finset F} {ε ε' Λ : ℝ} {σ y : F}

theorem sep_mono (h : Sep N M) (l : N' ⊆ N) (l' : M' ⊆ M) : Sep N' M' := fun s m t n => h s (l m) t (l' n)

theorem sep_single {a b : F} : Sep {a} {b} ↔ a ⫫ b := by simp [Volume.Sep]

theorem sep_image (f : F →ₒ F') (h : Sep N M) : Sep (N.image f) (M.image f) :=
  Finset.forall_mem_image.2 fun s m => Finset.forall_mem_image.2 fun t n => f.apart (f.apart (h s m t n).symm).symm

theorem exists_fix {g : 𝔖} (h : Sep N M) (k : Sep N (g • M)) : ∃ j : 𝔖, j • N = N ∧ j • M = g • M := by
  obtain ⟨j, a, b⟩ := (sep_iff.1 h.symm).exists_glue (g := g) (h := 1)
    (pi_apart.2 fun s => .symm (pi_apart.2 fun t => by simpa using! k t t.2 _ (Finset.smul_mem_smul_finset s.2)))
  exact ⟨j, copy_eq fun t m => by simpa using congrFun b ⟨t, m⟩, Finset.image_congr fun s m => congrFun a ⟨s, m⟩⟩

theorem map_mem_span_image₂ (c : K →+* K') (f : F →+* F') (e : ∀ a, f (emb K F a) = emb K' F' (c a)) {x} (m : x ∈ sp K M) : f x ∈ sp K' (M.image f) := by
  rw [sp, Finset.coe_image]; exact map_mem_span c f.toAddMonoidHom (by simp [e]) m

variable (K) in
structure IsDenominator (σ y : F) (N M : Finset F) : Prop where
  unit : IsUnit σ
  sep : Sep N {σ}
  mem : ∀ s ∈ N, ∃ x ∈ sp K M, y ∣ s * σ - x

theorem IsDenominator.copy (h : IsDenominator K σ y N M) (g : 𝔖) : IsDenominator K (g • σ) (g • y) (g • N) (g • M) := by
  refine ⟨by simpa using h.unit, by simpa using h.sep.copy g, Finset.forall_mem_image.2 fun s m => ?_⟩
  obtain ⟨x, i, t, e⟩ := h.mem s m
  exact ⟨g • x, hull_smul_mono_perm (S := {x}) (finsetSpan_le.2 (by simpa)) g (subset_span (by simp)), g • t, by simpa [smul_sub] using congrArg (g • ·) e⟩

theorem IsDenominator.mul_right (h : IsDenominator K σ y N M) (a : Sep (N ∪ M ∪ {σ} ∪ {y}) C) : IsDenominator K σ y (N * C) (M * C) := by
  have ⟨⟨⟨n, m⟩, u⟩, v⟩ : ((Sep N C ∧ Sep M C) ∧ Sep {σ} C) ∧ Sep {y} C := by simpa only [sep_union] using a
  refine ⟨h.unit, h.sep.mul u.symm, Finset.forall_mem_image₂.2 fun s i c j => ?_⟩
  obtain ⟨x, mem, t, e⟩ := h.mem s i
  obtain ⟨g, f, z⟩ := a.exists_copy {x}
  replace mem := hull_smul_mono_perm (S := {x}) (finsetSpan_le.2 (by simpa using mem)) g
  rw [copy_eq (S := M) fun s m => f s (by simp [m])] at mem
  refine ⟨g • x * c, hull_mul_le_of_sep mem z m (subset_span (Finset.mul_mem_mul (by simp) j)), g • t * c, ?_⟩
  replace e := congrArg (g • ·) e
  simp only [smul_sub, smul_mul', f s (by simp [i]), f σ (by simp), f y (by simp)] at e
  rw [mul_assoc, ← (u σ (by simp) c j).commute, ← mul_assoc, ← sub_mul, e, mul_assoc]

theorem IsDenominator.smul_le (h : IsDenominator K σ y N M) (q : F) : sp K ((q * σ) • N) ≤ sp K (q • M) ⊔ ideal K (q * y) :=
  finsetSpan_le.2 <| Finset.forall_mem_image.2 fun s m => by
    obtain ⟨x, i, t, e⟩ := h.mem s m
    refine Submodule.mem_sup.2 ⟨q * x, finsetSpan_smul (K := K) q M ▸ Submodule.mem_map_of_mem i, _, ⟨t, rfl⟩, ?_⟩
    rw [mul_assoc, ← e, ← mul_add, add_sub_cancel, (h.sep s m σ (by simp)).commute, smul_eq_mul, mul_assoc]

theorem tail_unit_smul (u : IsUnit σ) (N : Finset F) : tail K Λ (σ • N) = tail K Λ N := by
  obtain ⟨r, e⟩ := u.exists_left_inv
  exact (tail_smul_le ..).antisymm (by simpa [smul_smul, e] using tail_smul_le (K := K) (Λ := Λ) r (σ • N))

variable (K) in
def Frac (ε : ℝ) (N M : Finset F) : Prop := ∃ (g : 𝔖) (σ y : F), Sep N (g • M) ∧ ‖y‖ ≤ ε ∧ IsDenominator K σ y N (g • M)

namespace Frac

theorem mono (h : Frac K ε N M) (l : ε ≤ ε') : Frac K ε' N M := let ⟨g, σ, y, a, n, d⟩ := h; ⟨g, σ, y, a, n.trans l, d⟩

theorem subset (h : Frac K ε N M) (l : N' ⊆ N) : Frac K ε N' M :=
  let ⟨g, σ, y, a, n, d⟩ := h; ⟨g, σ, y, sep_mono a l le_rfl, n, d.unit, sep_mono d.sep l le_rfl, fun s m => d.mem s (l m)⟩

theorem nonneg (h : Frac K ε N M) : 0 ≤ ε := let ⟨_, _, _, _, n, _⟩ := h; (norm_nonneg _).trans n

theorem one : Frac K 0 (1 : Finset F) 1 :=
  ⟨1, 1, 0, by simp [Volume.Sep], by simp, by simp, by simp [Volume.Sep], fun s m => ⟨s, subset_span (by simpa using m), by simp⟩⟩

theorem copy_right (h : Frac K ε N M) (j : 𝔖) : Frac K ε N (j • M) := let ⟨g, h⟩ := h; ⟨g * j⁻¹, by simpa only [mul_smul, inv_smul_smul]⟩

theorem copy_left (h : Frac K ε N M) (j : 𝔖) : Frac K ε (j • N) M :=
  let ⟨g, σ, y, a, n, d⟩ := h; ⟨j * g, j • σ, j • y, mul_smul j g M ▸ a.copy j, by simpa, mul_smul j g M ▸ d.copy j⟩

theorem spec (h : Frac K ε N M) (a : Sep N M) (r : Sep (N ∪ M) R) : ∃ σ y, ‖y‖ ≤ ε ∧ IsDenominator K σ y N M ∧ Sep {σ} R ∧ Sep {y} R := by
  obtain ⟨g, σ, y, b, n, d⟩ := h
  obtain ⟨j, e, e'⟩ := exists_fix (g := g⁻¹) b (by simpa)
  obtain ⟨i, f, s⟩ := r.exists_copy ({j • σ} ∪ {j • y})
  replace d := (d.copy j).copy i
  rw [e, e', inv_smul_smul, copy_eq (S := N) fun s m => f s (by simp [m]), copy_eq (S := M) fun s m => f s (by simp [m])] at d
  exact ⟨_, _, by simpa, d, by simpa only [Finset.smul_finset_union, sep_union, Finset.smul_finset_singleton] using s⟩

theorem exists_le (h : Frac K ε N M) (a : Sep N M) (r : Sep (N ∪ M) R) :
    ∃ σ y : F, IsUnit σ ∧ ‖y‖ ≤ ε ∧ Sep N {σ} ∧ Sep {σ} R ∧ sp K (σ • N) ≤ sp K M ⊔ ideal K y :=
  let ⟨σ, y, n, d, u, _⟩ := h.spec a r; ⟨σ, y, d.unit, n, d.sep, u, by simpa using d.smul_le 1⟩

theorem tail_le (h : Frac K ε N M) (n : Sep N C) (m : Sep M C) : tail K Λ (N * C) ≤ tail K Λ (M * C) + ε := by
  obtain ⟨g, a⟩ := exists_sep M (N ∪ C)
  rw [sep_union'] at a
  obtain ⟨σ, y, l, d, u, v⟩ := (h.copy_right g).spec a.1.symm (sep_union.2 ⟨n, a.2⟩)
  have := tail_le_norm_add (Λ := Λ) ((d.mul_right (C := C) (by simp only [sep_union, n, a.2, u, v, and_self])).smul_le 1)
  simp only [one_mul, one_smul, tail_unit_smul d.unit, m.tail_copy_mul a.2] at this
  linarith

theorem map (h : Frac K ε N M) (c : K →+* K') (f : F →ₒ F') (e : ∀ a, f (emb K F a) = emb K' F' (c a)) : Frac K' ε (N.image f) (M.image f) := by
  obtain ⟨g, σ, y, a, n, d⟩ := h
  have eq : g • M.image f = (g • M).image f := by simp [Finset.smul_finset_def, Finset.image_image, Function.comp_def, map_smul]
  refine ⟨g, f σ, f y, eq ▸ sep_image f a, by simpa, d.unit.map f, by simpa using sep_image f d.sep, Finset.forall_mem_image.2 fun s m => ?_⟩
  obtain ⟨x, i, v⟩ := d.mem s m
  exact ⟨f x, eq ▸ map_mem_span_image₂ c f.toRingHom e i, by simpa using map_dvd f v⟩

theorem mul (h : Frac K ε N M) (k : Frac K ε' N' M') (n : Sep N N') (m : Sep M M') : Frac K (ε + ε') (N * N') (M * M') := by
  obtain ⟨g, a⟩ := exists_sep (M ∪ M') (N ∪ N')
  simp only [Finset.smul_finset_union, sep_union, sep_union'] at a
  obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := a
  replace m := m.copy g
  obtain ⟨σ, y, l, d, u, v⟩ := (h.copy_right g).spec (R := N' ∪ g • M') a₁.symm (by simp only [sep_union, sep_union', n, m, a₃, a₂.symm, and_self])
  rw [sep_union'] at u v
  obtain ⟨τ, z, l', d', u', v'⟩ := (k.copy_right g).spec (R := N ∪ g • M ∪ {σ} ∪ {y}) a₄.symm
    (by simp only [sep_union, sep_union', n.symm, m.symm, a₃.symm, a₂, u.1.symm, u.2.symm, v.1.symm, v.2.symm, and_self])
  simp only [sep_union'] at u' v'
  obtain ⟨w, wy, wz, sum⟩ := exists_ideal_sup K y z
  have first := d.mul_right (C := N' * {τ}) (.symm (.mul (by simp only [sep_union', n.symm, a₃.symm, u.1.symm, v.1.symm, and_self]) (by simpa only [sep_union'])))
  have second := d'.mul_right (C := g • M) (by simp only [sep_union, a₃.symm, m.symm, u'.1.1.2, v'.1.1.2, and_self])
  have first' := d.mul_right (C := N') (by simp only [sep_union, n, a₃, u.1, v.1, and_self])
  refine ⟨g, τ * σ, w, copy_mul g M M' ▸ (a₁.mul a₂).symm.mul (a₃.mul a₄).symm, by linarith, d'.unit.mul d.unit, ?_, fun s i => ?_⟩
  · rw [← Finset.singleton_mul_singleton]; exact ((u'.1.1.1.symm.mul d'.sep).symm.mul first'.sep.symm).symm
  have le : sp K ((τ * σ) • (N * N')) ≤ sp K (g • (M * M')) ⊔ ideal K w := (first'.smul_le τ).trans <| sup_le
    (by rw [a₃.commute.eq, copy_mul, m.commute.eq]; exact le_trans (by simpa using second.smul_le 1) (sup_le_sup_left wz _))
    (le_sup_of_le_right ((ideal_mono ⟨τ, (sep_single.1 u'.2).commute⟩).trans wy))
  obtain ⟨x, mem, t, dvd, e⟩ := Submodule.mem_sup.1 (le (subset_span (Finset.smul_mem_smul_finset i)))
  refine ⟨x, mem, ?_⟩
  rwa [((u'.1.1.1.symm.mul d'.sep) s i τ (by simp)).commute.mul_right (first'.sep s i σ (by simp)).commute, ← smul_eq_mul, ← e, add_sub_cancel_left]

end Frac
end FormsAsCovers.Powers
