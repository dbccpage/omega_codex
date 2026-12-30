import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.LevelFreeNormalisation
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

namespace Setup
variable {D : LocalCorrespondence.Ms x} {σ₁ σ₂ : LocalCorrespondence.Irr x (m + 1)} (S : Setup D σ₁ σ₂) {B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ}

def lev (b : σ₂.V) : ℕ := max S.L (stab_ex (σ := σ₂) (m := m) b).choose

theorem lev_L (b : σ₂.V) : S.L ≤ S.lev b := le_max_left _ _

theorem lev_fix (b : σ₂.V) : Fix b (S.lev b) := Fix.mono (stab_ex b).choose_spec (le_max_right _ _)

def nu (B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ) (b : σ₂.V) : ℂ := B (S.E (S.lev b)) b / S.vl (S.lev b)

theorem nu_eq (hB : IsBlockDiagInvariantForm B) {b : σ₂.V} {l : ℕ} (hl : S.L ≤ l) (hb : Fix b l) :
    S.nu B b = B (S.E l) b / S.vl l := by
  unfold nu
  rw [S.ratio hB (S.lev_L b) (le_max_left (S.lev b) l) (S.lev_fix b),
    S.ratio hB hl (le_max_right (S.lev b) l) hb]

theorem nu_add (hB : IsBlockDiagInvariantForm B) (b b' : σ₂.V) : S.nu B (b + b') = S.nu B b + S.nu B b' := by
  have hL : S.L ≤ max (S.lev b) (S.lev b') := (S.lev_L b).trans (le_max_left _ _)
  have f1 : Fix b (max (S.lev b) (S.lev b')) := Fix.mono (S.lev_fix b) (le_max_left _ _)
  have f2 : Fix b' (max (S.lev b) (S.lev b')) := Fix.mono (S.lev_fix b') (le_max_right _ _)
  have f3 : Fix (b + b') (max (S.lev b) (S.lev b')) := fun k hk => by rw [map_add, f1 k hk, f2 k hk]
  rw [S.nu_eq hB hL f3, S.nu_eq hB hL f1, S.nu_eq hB hL f2, map_add, add_div]

theorem nu_smul (hB : IsBlockDiagInvariantForm B) (c : ℂ) (b : σ₂.V) : S.nu B (c • b) = c * S.nu B b := by
  have f1 := S.lev_fix b
  have f3 : Fix (c • b) (S.lev b) := fun k hk => by rw [map_smul, f1 k hk]
  rw [S.nu_eq hB (S.lev_L b) f3, S.nu_eq hB (S.lev_L b) f1, map_smul, smul_eq_mul, mul_div_assoc]

def nuL (hB : IsBlockDiagInvariantForm B) : σ₂.V →ₗ[ℂ] ℂ where
  toFun := S.nu B
  map_add' := S.nu_add hB
  map_smul' := fun c b => by rw [S.nu_smul hB]; rfl

theorem normalisedValue_unipotent_blockDiagOne (hB : IsBlockDiagInvariantForm B) (b : σ₂.V) {v : x.G m} (hv : UniT v) :
    S.nu B (σ₂.π (dG v) b) = (D.ψ (supA v.val) : ℂ)⁻¹ * S.nu B b := by
  obtain ⟨l₄, hl₄⟩ := exists_conj v⁻¹ (S.lev b)
  obtain ⟨l₅, hl₅⟩ := exists_conj v (max S.L l₄)
  have hvl : ∀ k ∈ CongruenceSubgroupFamily x m (max S.L l₄), v⁻¹ * k * v ∈ CongruenceSubgroupFamily x m (S.lev b) := fun k hk => by
    have := hl₄ k (principalCongruenceSubgroupGL_anti (le_max_right _ _) hk); rwa [inv_inv] at this
  have hvl' : ∀ k ∈ CongruenceSubgroupFamily x m (max S.L l₅), v * k * v⁻¹ ∈ CongruenceSubgroupFamily x m (max S.L l₄) :=
    fun k hk => hl₅ k (principalCongruenceSubgroupGL_anti (le_max_right _ _) hk)
  have hL : S.L ≤ max S.L l₄ := le_max_left _ _
  have hL' : S.L ≤ max S.L l₅ := le_max_left _ _
  have fb3 : Fix b (S.lev b) := S.lev_fix b
  have f03 : Fix S.b₀ (S.lev b) := Fix.mono S.fb₀ (S.lev_L b)
  obtain ⟨N, hN⟩ := lc D (σ₂ := σ₂) S.h1 S.n1 (S.hE _ hL) (S.hE _ hL') hv
    (fun k hk => principalCongruenceSubgroupGL_anti (Nat.zero_le _) (hvl k hk)) hvl'
  have fix' : ∀ b' : σ₂.V, Fix b' (S.lev b) → Fix b' (max S.L l₅) := fun b' h k hk => by
    have := hvl _ (hvl' k hk)
    have e : v⁻¹ * (v * k * v⁻¹) * v = k := by group
    rw [e] at this; exact h k this
  have e1 := hN B hB b fun k hk => fb3 _ (hvl k hk)
  have e2 := hN S.P S.P_inv S.b₀ fun k hk => f03 _ (hvl k hk)
  rw [hB.move] at e1
  rw [S.P_inv.move] at e2
  rw [S.pairing_deltaVector_eq_levelVolume_mul hL (fix_conj f03 hvl), S.lam_u _ hv, S.pairing_deltaVector_eq_levelVolume_mul hL' (fix' _ f03)] at e2
  have hψ := inv_ne_zero (psi_ne D.ψ (supA v.val))
  have hvv : S.vl (max S.L l₄) = N * S.vl (max S.L l₅) := by
    apply mul_right_cancel₀ (mul_ne_zero hψ S.hb₀)
    linear_combination e2
  have hN0 : N ≠ 0 := fun h => S.levelVolume_ne_zero hL (by rw [hvv, h, zero_mul])
  rw [S.nu_eq hB hL (fix_conj fb3 hvl), e1, S.nu_eq hB hL' (fix' b fb3), hvv, mul_assoc N,
    mul_div_mul_left _ _ hN0, mul_div_assoc]

theorem normalisedValue_columnUnipotent (hB : IsBlockDiagInvariantForm B)
    (hBx : ∀ (c : Fin m → x.K) a b, B (σ₁.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) a)
      (σ₂.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) b) = B a b) (b : σ₂.V) (c : Fin m → x.K) :
    S.nu B (σ₂.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) b) = (D.ψ (c ⬝ᵥ eA m x.K) : ℂ)⁻¹ * S.nu B b := by
  obtain ⟨lc₀, hlc⟩ := exists_lc D.ψ D.cont D.ne c
  obtain ⟨l, hldef⟩ : ∃ l, l = max (max (S.lev b) (S.lev (σ₂.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) b))) lc₀ :=
    ⟨_, rfl⟩
  have hL : S.L ≤ l := hldef ▸ (S.lev_L b).trans ((le_max_left _ _).trans (le_max_left _ _))
  have f1 : Fix b l := hldef ▸ Fix.mono (S.lev_fix b) ((le_max_left _ _).trans (le_max_left _ _))
  have f2 : Fix (σ₂.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) b) l :=
    hldef ▸ Fix.mono (S.lev_fix _) ((le_max_right _ _).trans (le_max_left _ _))
  have hlc' : lc₀ ≤ l := hldef ▸ le_max_right _ _
  rw [S.nu_eq hB hL f2, S.nu_eq hB hL f1]
  have e := hBx c (σ₁.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c)⁻¹ (S.E l)) b
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
  rw [e, xk_inv_apply_deltaVector D S.h1 S.n1 (S.hE _ hL) c (fun k hk => hlc k (principalCongruenceSubgroupGL_anti hlc' hk)), map_smul,
    LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]

theorem isWhittakerFunctional_normalisedValue (hB : IsBlockDiagInvariantForm B)
    (hBx : ∀ (c : Fin m → x.K) a b, B (σ₁.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) a)
      (σ₂.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) b) = B a b) : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ⁻¹ σ₂ (S.nuL hB) := by
  intro u hbt hdiag b
  have hu : UniT u := (ArtinGaloisProofs.KirillovCellSupport.unitriangular_iff u).2 ⟨hbt, hdiag⟩
  obtain ⟨g, c, rfl⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.mirabolic_decomposition₂ (ue u hu)
  have h1 : UniT (dG g) := by
    rw [blockDiagOne_eq_embedding]
    have := (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk (Nat.lt_succ_self m) c).inv.mul hu
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
  have hg : UniT g := fun i j hij => by
    have := h1 i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.2 hij)
    rw [blockEmbedding_val₃, d1_cc] at this
    rw [this]; simp [Matrix.one_apply, Fin.castSucc_inj]
  show S.nu B (σ₂.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_succ m) g) b) = _ * S.nu B b
  rw [← blockDiagOne_eq_embedding, map_mul, Module.End.mul_apply, S.normalisedValue_columnUnipotent hB hBx, S.normalisedValue_unipotent_blockDiagOne hB _ hg, ← sup_eq,
    superdiagonalSum_mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _) (ArtinGaloisProofs.SupercuspidalWhittakerSupport.uniT_dG hg), LocalHarmonicAnalysis.MirabolicRankinSelberg.supA_xk_eq_dotProduct, superdiagonalSum_blockDiagOne, psi_inv_eq,
    AddChar.map_add_eq_mul, Circle.coe_mul, mul_inv]
  ring

theorem key (hB : IsBlockDiagInvariantForm B)
    (hBx : ∀ (c : Fin m → x.K) a b, B (σ₁.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) a)
      (σ₂.π (LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self m) c) b) = B a b) :
    ∃ C : ℂ, ∀ l, S.L ≤ l → ∀ b : σ₂.V, Fix b l → B (S.E l) b = C * S.P (S.E l) b := by
  have hc' : Continuous (D.ψ⁻¹ : AddChar x.K Circle) := by
    show Continuous fun a : x.K => D.ψ (-a)
    exact D.cont.comp continuous_neg
  obtain ⟨C, hC⟩ := ArtinGalois.EllipticWhittakerLocal.whittakerFunctionalUnique_holds x D.ψ⁻¹ hc' (inv_ne_one.2 D.ne) (m + 1) σ₂ S.Λ₂ (S.nuL hB) S.h2
    (S.isWhittakerFunctional_normalisedValue hB hBx) S.n2
  refine ⟨C, fun l hl b hb => ?_⟩
  have e : S.nu B b = C * S.Λ₂ b := by
    have := congrArg (fun f : σ₂.V →ₗ[ℂ] ℂ => f b) hC
    simpa [nuL] using this
  rw [S.nu_eq hB hl hb, div_eq_iff (S.levelVolume_ne_zero hl)] at e
  rw [S.pairing_deltaVector_eq_levelVolume_mul hl hb, e]
  ring

end Setup
end ArtinGaloisProofs.SplitSchurOrthogonality
