import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.SpecialWhittakerFunctions
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.DeltaVectors
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CongruenceSubgroups
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.LowerBlockSupport
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SpecialWhittakerExistence₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {m : ℕ}

def Supp (x : LocalCorrespondence.LF) (m l : ℕ) : Set (x.G m) :=
  {h | ∃ v : x.G m, SymplecticTransfer.UniT v ∧ ∃ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) l, h = v * g}

def fψ (D : LocalCorrespondence.Ms x) (l : ℕ) (h : x.G m) : ℂ :=
  if hh : h ∈ Supp x m l then (D.ψ (SymplecticTransfer.supA (Classical.choose hh).val) : ℂ) else 0

section
variable (D : LocalCorrespondence.Ms x) {c l : ℕ}
  (hc : ∀ {n : ℕ}, ∀ j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) c, SymplecticTransfer.UniT j → D.ψ (SymplecticTransfer.supA j.val) = 1) (hl : c ≤ l)
include hc hl

theorem psi_wd {v v' g g' : x.G m} (hv : SymplecticTransfer.UniT v) (hv' : SymplecticTransfer.UniT v')
    (hg : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) l) (hg' : g' ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) l) (e : v * g = v' * g') :
    D.ψ (SymplecticTransfer.supA v.val) = D.ψ (SymplecticTransfer.supA v'.val) := by
  have h1 : v'⁻¹ * v = g' * g⁻¹ := by
    calc v'⁻¹ * v = v'⁻¹ * (v * g) * g⁻¹ := by group
      _ = g' * g⁻¹ := by rw [e]; group
  have hk : v'⁻¹ * v ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) c :=
    SymplecticTransfer.principalCongruenceSubgroupGL_anti hl (h1 ▸ mul_mem hg' (inv_mem hg))
  have := hc _ hk (hv'.inv.mul hv)
  rw [SymplecticTransfer.superdiagonalSum_mul hv'.inv hv, SymplecticTransfer.superdiagonalSum_inv hv', AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv] at this
  exact (inv_mul_eq_one.1 this).symm

theorem fψ_eq {v g : x.G m} (hv : SymplecticTransfer.UniT v) (hg : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) l) :
    fψ D l (v * g) = (D.ψ (SymplecticTransfer.supA v.val) : ℂ) := by
  have hh : v * g ∈ Supp x m l := ⟨v, hv, g, hg, rfl⟩
  rw [fψ, dif_pos hh]
  obtain ⟨hv1, g1, hg1, e⟩ := Classical.choose_spec hh
  rw [psi_wd D hc hl hv1 hv hg1 hg e.symm]

theorem fψ_left {w : x.G m} (hw : SymplecticTransfer.UniT w) (h : x.G m) :
    fψ D l (w * h) = (D.ψ (SymplecticTransfer.supA w.val) : ℂ) * fψ D l h := by
  by_cases hh : h ∈ Supp x m l
  · obtain ⟨v, hv, g, hg, rfl⟩ := hh
    rw [← mul_assoc, fψ_eq D hc hl (hw.mul hv) hg, fψ_eq D hc hl hv hg, SymplecticTransfer.superdiagonalSum_mul hw hv,
      AddChar.map_add_eq_mul, Circle.coe_mul]
  · have : w * h ∉ Supp x m l := fun ⟨v, hv, g, hg, e⟩ =>
      hh ⟨w⁻¹ * v, hw.inv.mul hv, g, hg, by rw [mul_assoc, ← e]; group⟩
    rw [fψ, dif_neg this, fψ, dif_neg hh, mul_zero]

theorem fψ_right {k : x.G m} (hk : k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) l) (h : x.G m) :
    fψ D l (h * k) = fψ D l h := by
  by_cases hh : h ∈ Supp x m l
  · obtain ⟨v, hv, g, hg, rfl⟩ := hh
    rw [mul_assoc, fψ_eq D hc hl hv (mul_mem hg hk), fψ_eq D hc hl hv hg]
  · have : h * k ∉ Supp x m l := fun ⟨v, hv, g, hg, e⟩ =>
      hh ⟨v, hv, g * k⁻¹, mul_mem hg (inv_mem hk), by rw [← mul_assoc, ← e]; group⟩
    rw [fψ, dif_neg this, fψ, dif_neg hh]
end

theorem fψ_sq (D : LocalCorrespondence.Ms x) (l : ℕ) (h : x.G m) :
    fψ D l h * conj (fψ D l h) = if h ∈ Supp x m l then 1 else 0 := by
  by_cases hh : h ∈ Supp x m l
  · rw [if_pos hh, fψ, dif_pos hh, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  · rw [if_neg hh, fψ, dif_neg hh, zero_mul]

theorem exists_inKm_of_mem_principalCongruenceSubgroup {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {l : ℕ} (hl : 0 < l) {g : x.G m}
    (hg : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) l) : ∃ X : IntegralLocalMatrix x m, InCongruenceSubgroup₂ ϖ l X g := by
  rw [SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hl] at hg
  have hq := SymplecticTransfer.residueCard_pos₃ x.v
  have hp : ((ϖ : x.K) ^ l) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have hn : ∀ i j, ‖((ϖ : x.K) ^ l)⁻¹ * (g.val - 1) i j‖ ≤ 1 := fun i j => by
    rw [norm_mul, norm_inv, norm_pow, ArtinGaloisProofs.a5_e1c.norm_unif hϖ, inv_pow, inv_inv]
    calc SymplecticTransfer.qv x.v ^ l * ‖(g.val - 1) i j‖ ≤ SymplecticTransfer.qv x.v ^ l * (SymplecticTransfer.qv x.v)⁻¹ ^ l :=
          mul_le_mul_of_nonneg_left (hg i j) (pow_nonneg hq.le _)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq.ne', one_pow]
  refine ⟨Matrix.of fun i j => ⟨_, (SymplecticTransfer.mem_int_iff _).2 (hn i j)⟩, ?_⟩
  unfold InCongruenceSubgroup₂
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul, Matrix.sub_apply]
  rw [add_sub_cancel]

theorem mem_principalCongruenceSubgroup_of_unif_inKm {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {l : ℕ} (hl : 0 < l) {X : IntegralLocalMatrix x m} {g : x.G m}
    (hg : InCongruenceSubgroup₂ ϖ l X g) : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) l := ArtinGaloisProofs.a5_e1c.mem_principalCongruenceSubgroup_of_inKm₃ hϖ hl hg

end ArtinGaloisProofs.SpecialWhittakerExistence₂
