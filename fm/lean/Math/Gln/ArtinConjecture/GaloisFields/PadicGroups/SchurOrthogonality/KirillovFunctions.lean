import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.Part01
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.Injectivity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.SupercuspidalGeneric
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

abbrev CongruenceSubgroupFamily (x : LocalCorrespondence.LF) (m l : ℕ) : Subgroup (x.G m) := PrincipalCongruenceSubgroupGL x.v (Fin m) l

def kf {σ : LocalCorrespondence.Irr x (m + 1)} (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (h : x.G m) : ℂ := Λ (σ.π (dG h) a)

section basic
variable {σ : LocalCorrespondence.Irr x (m + 1)} (Λ : σ.V →ₗ[ℂ] ℂ)

theorem kf_pi (a : σ.V) (g h : x.G m) : kf Λ (σ.π (dG g) a) h = kf Λ a (h * g) := by
  simp only [kf, map_mul, Module.End.mul_apply]

theorem kf_add (a b : σ.V) (h : x.G m) : kf Λ (a + b) h = kf Λ a h + kf Λ b h := by
  simp [kf]

theorem kf_smul (c : ℂ) (a : σ.V) (h : x.G m) : kf Λ (c • a) h = c * kf Λ a h := by
  simp [kf]

theorem kf_sum {ι : Type} (s : Finset ι) (a : ι → σ.V) (h : x.G m) :
    kf Λ (∑ i ∈ s, a i) h = ∑ i ∈ s, kf Λ (a i) h := by
  simp [kf, map_sum]

theorem blockDiagOne_eq_embedding (h : x.G m) : dG h = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb m.le_succ h := by
  refine Units.ext ((blockEmbedding_val₃ h).trans (Matrix.ext fun i j => ?_))
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, ArtinGalois.EllipticWhittakerLocal.QL.d1, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> first | rfl | omega

theorem superdiagonalSum_blockDiagOne (u : x.G m) : supA (dG u).val = supA u.val := by
  rw [blockDiagOne_eq_embedding]; exact LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup _ _

theorem eval_eq_apply_blockDiagOne (W : x.G (m + 1) → ℂ) (h : x.G m) : LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val) = W (dG h) := by
  rw [← blockEmbedding_val₃, LocalCorrespondence.LocalFunctionalEquation.ev_val]

theorem whittakerFunctional_apply_mem_whittakerModel {ψ : AddChar x.K Circle} (hΛ : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional ψ σ Λ) (a : σ.V) :
    (fun g => Λ (σ.π g a)) ∈ σ.Wh ψ := ⟨Λ, a, hΛ, rfl⟩

theorem kf_u {ψ : AddChar x.K Circle} (hΛ : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional ψ σ Λ) (a : σ.V) {u : x.G m} (hu : UniT u)
    (h : x.G m) : kf Λ a (u * h) = (ψ (supA u.val) : ℂ) * kf Λ a h := by
  have := whittaker_unitriangular_mul₂ (whittakerFunctional_apply_mem_whittakerModel Λ hΛ a) (ArtinGaloisProofs.SupercuspidalWhittakerSupport.uniT_dG hu) (dG h)
  rw [superdiagonalSum_blockDiagOne] at this
  simpa only [kf, map_mul] using this

end basic

theorem kf_inj (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} {Λ : σ.V →ₗ[ℂ] ℂ} (hΛ : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ σ Λ) (h0 : Λ ≠ 0)
    {a : σ.V} (h : ∀ g, kf Λ a g = 0) : a = 0 := by
  have hW := ArtinGaloisProofs.KirillovInjectivity₂.main D σ (fun g => Λ (σ.π g a)) (whittakerFunctional_apply_mem_whittakerModel Λ hΛ a) fun g => by
    rw [eval_eq_apply_blockDiagOne]; exact h g
  let S : Submodule ℂ σ.V :=
    { carrier := {b | ∀ g, Λ (σ.π g b) = 0}
      add_mem' := fun {b c} hb hc g => by simp [hb g, hc g]
      zero_mem' := fun g => by simp
      smul_mem' := fun r b hb g => by simp [hb g] }
  have hS : ∀ g, ∀ b ∈ S, σ.π g b ∈ S := fun g b hb g' => by
    show Λ (σ.π g' (σ.π g b)) = 0
    rw [← Module.End.mul_apply, ← map_mul]; exact hb _
  rcases (ArtinGaloisProofs.KirillovInjectivity₂.irred_of σ).2 S hS with e | e
  · have : a ∈ S := fun g => congrFun hW g
    rw [e] at this
    exact (Submodule.mem_bot ℂ).1 this
  · exact absurd (LinearMap.ext fun b => by
      have : b ∈ S := e ▸ Submodule.mem_top
      simpa using this 1) h0

theorem mem_principalCongruenceSubgroup_of_inKm {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {l n : ℕ} (hl : 1 ≤ l) {X : ArtinGalois.EllipticWhittakerLocal.IntegralLocalMatrix x n} {g : x.G n}
    (hg : ArtinGalois.EllipticWhittakerLocal.InCongruenceSubgroup₂ ϖ l X g) : g ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) l := by
  rw [mem_principalCongruenceSubgroupGL_pos (by omega)]
  intro i j
  have e : (g.val - 1) i j = (ϖ : x.K) ^ l * ((X i j : ArtinGaloisProofs.a5_e1b.O x) : x.K) := by
    unfold ArtinGalois.EllipticWhittakerLocal.InCongruenceSubgroup₂ at hg
    rw [hg]; simp
  rw [e, norm_mul, norm_pow, SymplecticTransfer.norm_of_val x.v hϖ, _root_.zpow_neg_one]
  have h1 := ArtinGaloisProofs.a5_e1b.norm_le_one_O (X i j)
  have h2 : (0 : ℝ) ≤ (qv x.v)⁻¹ ^ l := pow_nonneg (inv_nonneg.2 (residueCard_pos₃ _).le) l
  calc (qv x.v)⁻¹ ^ l * ‖((X i j : ArtinGaloisProofs.a5_e1b.O x) : x.K)‖ ≤ (qv x.v)⁻¹ ^ l * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = (qv x.v)⁻¹ ^ l := mul_one _


theorem kf_surj (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} (hg : σ.Generic) {Λ : σ.V →ₗ[ℂ] ℂ}
    (hΛ : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ σ Λ) (h0 : Λ ≠ 0) (f : x.G m → ℂ)
    (hf : ∀ v h, UniT v → f (v * h) = (D.ψ (supA v.val) : ℂ) * f h) (L : ℕ)
    (hinv : ∀ h, ∀ k ∈ CongruenceSubgroupFamily x m L, f (h * k) = f h) (C : Finset (x.G m)) (Kc : Set (x.G m)) (hKc : IsCompact Kc)
    (hs : ∀ h, f h ≠ 0 → ∃ u ∈ C, ∃ v k, UniT v ∧ k ∈ Kc ∧ h = v * u * k) :
    ∃ a, ∀ h, kf Λ a h = f h := by
  classical
  have hl : 1 ≤ max L 1 := le_max_right _ _
  let J : Subgroup (x.G m) := ArtinGaloisProofs.a5_e1b.Kg D.unif (max L 1) hl
  have hJo : IsOpen (J : Set (x.G m)) := ArtinGaloisProofs.a5_e1b.isOpen_levelSubgroup (max L 1)
  obtain ⟨T, -, hT⟩ := cover_cosets hJo hKc
  obtain ⟨W, ⟨Λ', a', hΛ', rfl⟩, hW⟩ := ArtinGaloisProofs.KirillovCellSupport.main x D m σ hg f
    (fun h v hv => by
      rw [hf v h ((ArtinGaloisProofs.KirillovCellSupport.unitriangular_iff v).2 hv), sup_eq])
    ⟨D.ϖ, max L 1, (C ×ˢ T).image (fun p => p.1 * p.2), D.unif, hl,
      fun X h g hX => hinv h g (principalCongruenceSubgroupGL_anti (le_max_left _ _) (mem_principalCongruenceSubgroup_of_inKm D.unif hl hX)),
      fun h hh => by
        obtain ⟨u, hu, v, k, hv, hk, rfl⟩ := hs h hh
        obtain ⟨t, ht, htk⟩ := hT k hk
        obtain ⟨X, hX⟩ := ArtinGaloisProofs.a5_e1b.mem_levelCongruenceSubgroup.1 htk
        exact ⟨u * t, Finset.mem_image.2 ⟨(u, t), Finset.mem_product.2 ⟨hu, ht⟩, rfl⟩, v, t⁻¹ * k, X,
          (ArtinGaloisProofs.KirillovCellSupport.unitriangular_iff v).1 hv, hX, by group⟩⟩
  obtain ⟨c, hc⟩ := ArtinGalois.EllipticWhittakerLocal.whittakerFunctionalUnique_holds x D.ψ D.cont D.ne (m + 1) σ Λ Λ' hΛ hΛ' h0
  refine ⟨c • a', fun h => ?_⟩
  rw [← hW h, eval_eq_apply_blockDiagOne, kf_smul, hc]
  simp [kf]

theorem vec_eq (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} {Λ : σ.V →ₗ[ℂ] ℂ} (hΛ : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ σ Λ) (h0 : Λ ≠ 0)
    {a b : σ.V} (h : ∀ g, kf Λ a g = kf Λ b g) : a = b := by
  have := kf_inj D hΛ h0 (a := a - b) fun g => by
    rw [sub_eq_add_neg, kf_add, ← neg_one_smul ℂ b, kf_smul, h g]; ring
  exact sub_eq_zero.1 this

end ArtinGaloisProofs.SplitSchurOrthogonality
