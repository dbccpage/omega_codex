import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Cocycles.Lemmas

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O V s k) {n : ℕ} (σ : Fin n → Γ.M)
def translateSpan₂ : Submodule ℤ_[p] Γ.M := .span _ {w | ∃ y j a, w = Γ.ρ y ((Γ.D ^ j) (σ a))}
theorem D_pow_mem_translateSpan (j : ℕ) (a : Fin n) : (Γ.D ^ j) (σ a) ∈ translateSpan₂ Γ σ := Submodule.subset_span ⟨1, j, a, by simp⟩
theorem rho_mem_translateSpan (y : O) {w : Γ.M} (h : w ∈ translateSpan₂ Γ σ) : Γ.ρ y w ∈ translateSpan₂ Γ σ := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨z, j, a, rfl⟩ := h
    exact Submodule.subset_span ⟨y * z, j, a, by rw [map_mul, Module.End.mul_apply]⟩
  | zero => simp
  | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
theorem D_mem_translateSpan {w : Γ.M} (h : w ∈ translateSpan₂ Γ σ) : Γ.D w ∈ translateSpan₂ Γ σ := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨z, j, a, rfl⟩ := h
    exact Submodule.subset_span ⟨z, j + 1, a, by rw [rho_D_pow, D_apply_D_pow, ← rho_D_pow]⟩
  | zero => simp
  | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
variable {σ} {G : Matrix (Fin n) (Fin n) ℤ_[p]} (hG : ∀ a b i x, Γ.I i (Γ.ρ x ((Γ.D ^ k) (σ a))) (σ b) = if x ∈ V i then G a b else 0)
include hG in
theorem det_pow_smul_eq_rankOneMap_on_translateSpan {A : Type} [AddCommGroup A] [Module ℤ_[p] A] {α : O →* End ℤ_[p] A} {i : ℕ} [Fintype (O ⧸ V i)] (hα : ∀ v ∈ V i, α v = 1) (β : Γ.M →ₗ[ℤ_[p]] A) (hβ : ∀ y m, β (Γ.ρ y m) = α y (β m)) :
    ∃ f ∈ rankOneMapSpan Γ α i (translateSpan₂ Γ σ), ∀ w ∈ translateSpan₂ Γ σ, G.det ^ (k + 1) • β w = f w := by
  obtain ⟨f, hf, h⟩ := exists_mem_rankOneMapSpan_det_pow_smul Γ hα hG β (D_pow_mem_translateSpan Γ σ) (k + 1) le_rfl
  refine ⟨f, hf, fun w hw => ?_⟩
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, j, a, rfl⟩ := hx
    rw [hβ, equivariant_of_mem_rankOneMapSpan Γ hα hf, ← h j a (by omega), map_smul]
  | zero => simp
  | add x z _ _ hx hz => rw [map_add, map_add, smul_add, hx, hz]
  | smul r x _ hx => rw [map_smul, map_smul, smul_comm, hx]
variable (p) in
omit [TopologicalSpace O] in
def umA (H : Subgroup O) : O →* End ℤ_[p] (O ⧸ H → ℤ_[p]) where
  toFun y := LinearMap.funLeft ℤ_[p] ℤ_[p] fun x => y⁻¹ • x
  map_one' := LinearMap.ext fun φ => funext fun x => by simp [LinearMap.funLeft_apply]
  map_mul' y z := LinearMap.ext fun φ => funext fun x => by simp [LinearMap.funLeft_apply, mul_smul]
omit [TopologicalSpace O] in
theorem quotientAction_eq_one_of_mem {H : Subgroup O} [H.Normal] {v : O} (hv : v ∈ H) : umA p H v = 1 := LinearMap.ext fun φ => funext fun x => by
  change φ (v⁻¹ • x) = φ x
  congr 1
  induction x using QuotientGroup.induction_on with
  | H g => exact QuotientGroup.eq.2 (by simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance v hv g)
def cosetPairingMap (i : ℕ) (m' : Γ.M) : Γ.M →ₗ[ℤ_[p]] (O ⧸ V i → ℤ_[p]) := LinearMap.pi fun x => Γ.I i (Γ.ρ x.out m')
theorem cosetPairingMap_rho (i : ℕ) (m' : Γ.M) (y : O) (m : Γ.M) : cosetPairingMap Γ i m' (Γ.ρ y m) = umA p (V i) y (cosetPairingMap Γ i m' m) := funext fun x => by
  change Γ.I i (Γ.ρ x.out m') (Γ.ρ y m) = Γ.I i (Γ.ρ (y⁻¹ • x).out m') m
  obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul (V i) (y⁻¹ * x.out)
  have t : y⁻¹ • x = ((y⁻¹ * x.out : O) : O ⧸ V i) := by
    conv_lhs => rw [← QuotientGroup.out_eq' x]
    rfl
  rw [pairing_rho_rho, t, e]
  exact ((Γ.iv.2.1 m' m i _).1 v v.2).symm
theorem exists_apply_one_eq_pairing_of_mem_rankOneMapSpan {i : ℕ} [Fintype (O ⧸ V i)] {W : Submodule ℤ_[p] Γ.M} (hr : ∀ y, ∀ w ∈ W, Γ.ρ y w ∈ W) {f : Γ.M →ₗ[ℤ_[p]] (O ⧸ V i → ℤ_[p])} (hf : f ∈ rankOneMapSpan Γ (umA p (V i)) i W) :
    ∃ w' ∈ W, ∀ m, f m ((1 : O) : O ⧸ V i) = Γ.I i w' m := by
  induction hf using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w, hw, a, rfl⟩ := h
    refine ⟨∑ x : O ⧸ V i, (umA p (V i) x.out a) ((1 : O) : O ⧸ V i) • Γ.ρ x.out w, sum_mem fun x _ => W.smul_mem _ (hr _ _ hw), fun m => ?_⟩
    rw [rankOneMap_apply, Finset.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  | zero => exact ⟨0, zero_mem _, fun m => by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨a, ha, e⟩ := hx
    obtain ⟨b, hb, e'⟩ := hz
    exact ⟨a + b, add_mem ha hb, fun m => by rw [LinearMap.add_apply, Pi.add_apply, e, e', map_add, LinearMap.add_apply]⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, e⟩ := hx
    exact ⟨r • a, W.smul_mem _ ha, fun m => by rw [LinearMap.smul_apply, Pi.smul_apply, e, map_smul, LinearMap.smul_apply]⟩
theorem pairing_eq_zero_of_le {i j : ℕ} (h : j ≤ i) {z : Γ.M} (hz : Γ.I i z = 0) : Γ.I j z = 0 := LinearMap.ext fun m' => by
  have e := (Γ.iv.2.1 z m' j 1).2 i h
  simp only [map_one, Module.End.one_apply] at e
  rw [e, LinearMap.zero_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  generalize (1 : O) * (v.out : O) = g
  have c : m' = Γ.ρ g (Γ.ρ g⁻¹ m') := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [c, (Γ.iv.1 i g z _).1, hz, LinearMap.zero_apply]
end ProPGrothendieck.SO.A.B
