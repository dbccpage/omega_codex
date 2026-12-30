import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.BilinearForm
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem stab_ex {σ : LocalCorrespondence.Irr x (m + 1)} (b : σ.V) : ∃ l, ∀ k ∈ CongruenceSubgroupFamily x m l, σ.π (dG k) b = b := by
  have hn : (fun k : x.G m => dG k) ⁻¹' {g | σ.π g b = b} ∈ 𝓝 (1 : x.G m) :=
    continuous_blockEmbedding₃.tendsto 1 (by simp only [map_one]; exact (σ.smooth b).mem_nhds (by simp))
  exact exists_principalCongruenceSubgroupGL hn

theorem exists_conj (g : x.G m) (L : ℕ) : ∃ l, ∀ k ∈ CongruenceSubgroupFamily x m l, g * k * g⁻¹ ∈ CongruenceSubgroupFamily x m L := by
  have hc : Continuous fun k : x.G m => g * k * g⁻¹ := by fun_prop
  have hn : (fun k : x.G m => g * k * g⁻¹) ⁻¹' (CongruenceSubgroupFamily x m L : Set (x.G m)) ∈ 𝓝 (1 : x.G m) :=
    hc.tendsto 1 (by simpa using (principalCongruenceSubgroupGL_open (v := x.v) (ι := Fin m) L).mem_nhds (one_mem _))
  exact exists_principalCongruenceSubgroupGL hn

theorem superdiagonalSum_one₅ : supA ((1 : x.G m).val) = 0 := by
  have h := superdiagonalSum_mul (UniT.one : UniT (1 : x.G m)) UniT.one
  rw [mul_one] at h
  simpa using h

theorem psi_inv_eq (ψ : AddChar x.K Circle) (s : x.K) :
    ((ψ⁻¹ : AddChar x.K Circle) s : ℂ) = (ψ s : ℂ)⁻¹ :=
  (eq_inv_of_mul_eq_one_right (psi_inv_mul ψ s))

structure Setup (D : LocalCorrespondence.Ms x) (σ₁ σ₂ : LocalCorrespondence.Irr x (m + 1)) where
  Λ₁ : σ₁.V →ₗ[ℂ] ℂ
  Λ₂ : σ₂.V →ₗ[ℂ] ℂ
  h1 : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ σ₁ Λ₁
  h2 : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ⁻¹ σ₂ Λ₂
  n1 : Λ₁ ≠ 0
  n2 : Λ₂ ≠ 0
  cs : ∀ a, LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) (kf Λ₁ a)
  ct : ∀ b, Continuous (kf Λ₂ b)
  L : ℕ
  E : ℕ → σ₁.V
  hE : ∀ l, L ≤ l → IsKirillovDeltaVector D.ψ Λ₁ l (E l)
  b₀ : σ₂.V
  hb₀ : Λ₂ b₀ ≠ 0
  fb₀ : ∀ k ∈ CongruenceSubgroupFamily x m L, σ₂.π (dG k) b₀ = b₀

namespace Setup
variable {D : LocalCorrespondence.Ms x} {σ₁ σ₂ : LocalCorrespondence.Irr x (m + 1)} (S : Setup D σ₁ σ₂)

def Fix (b : σ₂.V) (l : ℕ) : Prop := ∀ k ∈ CongruenceSubgroupFamily x m l, σ₂.π (dG k) b = b

theorem Fix.mono {b : σ₂.V} {l l' : ℕ} (h : Fix b l) (hl : l ≤ l') : Fix b l' :=
  fun k hk => h k (principalCongruenceSubgroupGL_anti hl hk)

def vl (l : ℕ) : ℂ := AutomorphicRepresentationsGL.intN (v := x.v) fun h => kf S.Λ₁ (S.E l) h * conj (kf S.Λ₁ (S.E l) h)

theorem levelVolume_ne_zero {l : ℕ} (hl : S.L ≤ l) : S.vl l ≠ 0 := kirillovDeltaVector_nonvanishing (S.hE l hl) (S.cs _)

def P : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ := whittakerIntegralBilinear S.cs S.ct

theorem P_inv : IsBlockDiagInvariantForm S.P := whittakerIntegralBilinear_inv S.cs S.ct S.h1 S.h2

theorem pairing_deltaVector_eq_levelVolume_mul {l : ℕ} (hl : S.L ≤ l) {b : σ₂.V} (hb : Fix b l) : S.P (S.E l) b = S.vl l * S.Λ₂ b :=
  pint_deltaVector_left S.h2 (S.hE l hl) hb

theorem lam_u (b : σ₂.V) {v : x.G m} (hv : UniT v) :
    S.Λ₂ (σ₂.π (dG v) b) = (D.ψ (supA v.val) : ℂ)⁻¹ * S.Λ₂ b := by
  have := kf_u S.Λ₂ S.h2 b hv 1
  simp only [kf, mul_one, map_one, Module.End.one_apply] at this
  rw [this, psi_inv_eq]

theorem fix_conj {b : σ₂.V} {v : x.G m} {l l₃ : ℕ} (hb : Fix b l₃)
    (hv : ∀ k ∈ CongruenceSubgroupFamily x m l, v⁻¹ * k * v ∈ CongruenceSubgroupFamily x m l₃) : Fix (σ₂.π (dG v) b) l := fun k hk => by
  have e : dG k * dG v = dG v * dG (v⁻¹ * k * v) := by rw [← map_mul, ← map_mul]; congr 1; group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hb _ (hv k hk)]

theorem ratio {B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ} (hB : IsBlockDiagInvariantForm B) {b : σ₂.V} {l l' : ℕ} (hl : S.L ≤ l) (hll : l ≤ l')
    (hb : Fix b l) : B (S.E l) b / S.vl l = B (S.E l') b / S.vl l' := by
  obtain ⟨N, hN⟩ := lc D (σ₂ := σ₂) S.h1 S.n1 (S.hE l hl) (S.hE l' (hl.trans hll)) (UniT.one : UniT (1 : x.G m))
    (fun k hk => by simpa using principalCongruenceSubgroupGL_anti (Nat.zero_le l) hk)
    (fun k hk => by simpa using principalCongruenceSubgroupGL_anti hll hk)
  have s1 : ∀ b' : σ₂.V, Fix b' l → ∀ k ∈ CongruenceSubgroupFamily x m l, σ₂.π (dG ((1 : x.G m)⁻¹ * k * 1)) b' = b' :=
    fun b' h k hk => by simpa using h k hk
  have e1 := hN B hB b (s1 b hb)
  have e2 := hN S.P S.P_inv S.b₀ (s1 _ (Fix.mono S.fb₀ hl))
  simp only [inv_one, map_one, Module.End.one_apply, superdiagonalSum_one₅, AddChar.map_zero_eq_one, Circle.coe_one, inv_one,
    mul_one] at e1 e2
  rw [S.pairing_deltaVector_eq_levelVolume_mul hl (Fix.mono S.fb₀ hl), S.pairing_deltaVector_eq_levelVolume_mul (hl.trans hll) (Fix.mono S.fb₀ (hl.trans hll))] at e2
  have hv : S.vl l = N * S.vl l' := mul_right_cancel₀ S.hb₀ (by rw [e2]; ring)
  have hN0 : N ≠ 0 := fun h => S.levelVolume_ne_zero hl (by rw [hv, h, zero_mul])
  rw [e1, hv]
  field_simp [S.levelVolume_ne_zero (hl.trans hll), hN0]

end Setup
end ArtinGaloisProofs.SplitSchurOrthogonality
