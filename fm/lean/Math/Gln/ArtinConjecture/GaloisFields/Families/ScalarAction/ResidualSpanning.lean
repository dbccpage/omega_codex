import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.Chart
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.SpanningMatrixLift
open ArtinGalois.Fam ArtinGaloisProofs.f7_74

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)

theorem submatrix_pow_mulVec_comp {m k : ℕ} {K : Type} [Field K] (E : Fin m ≃ Fin k) (A : Matrix (Fin k) (Fin k) K) (x : Fin k → K) (p : ℕ) :
    (A.submatrix E E) ^ p *ᵥ (x ∘ E) = (A ^ p *ᵥ x) ∘ E := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', pow_succ', ← mulVec_mulVec, ih, ← mulVec_mulVec, submatrix_mulVec_equiv,
      Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

theorem span_K {R : Type} [CommRing R] (σ : bS D c →+* R) (r : ℕ → ℕ) {K : Type} [Field K] (ρ : R →+* K)
    (y : bT D c →+* K) (e : List (bT D c × R)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (rD : ℕ → ℕ)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R)
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R) (β : ℕ)
    (hE : C.IsIdempotentChainMapData σ r ρ y e Ep) (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) (hS : C.Simple β y) :
    ∀ M : Matrix (Fin (rD β)) (Fin (rD β)) K,
      M ∈ Submodule.span K (Set.range fun h : H => (g β * C.hR σ r h β * f β).map ρ) := by
  obtain ⟨hpat, hσ, -, -, -, -, -, -, -, hEG⟩ := hE
  obtain ⟨-, -, hd0, hfd, hgd, hgf, hfg⟩ := hD
  have hrk : ∀ i, rankAtPoint y (fun n => C.rk n i) = r i := fun i => (rank_at C y σ ρ r hσ hpat i).2
  have hR : RanksAttained y C := fun i => (rank_at C y σ ρ r hσ hpat i).1
  have hdK : ∀ i, (dD i).map ρ = 0 := fun i => by ext a b; exact hd0 i a b
  have hfd' : ∀ i, matrixFamilyInAlgebra σ (r i) (r (i + 1)) (fun n => C.d n i) * f i = f (i + 1) * dD i := hfd
  have hgd' : ∀ i, dD i * g i = g (i + 1) * matrixFamilyInAlgebra σ (r i) (r (i + 1)) (fun n => C.d n i) := hgd
  have hfg' : ChainHomotopic (fun i => matrixFamilyInAlgebra σ (r i) (r (i + 1)) (fun n => C.d n i)) (fun i => f i * g i) Ep := hfg
  have hPv : ∀ {i j : ℕ} (X : Matrix (Fin (r i)) (Fin (r j)) R) (x : Fin (r j) → K),
      Phi C y ρ hrk X *ᵥ (x ∘ finCongr (hrk j)) = ((X.map ρ) *ᵥ x) ∘ finCongr (hrk i) := by
    intro i j X x
    rw [Phi, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have BRt : ∀ (i : ℕ) (x : Fin (r i) → K), x ∈ C.BaseChangedBoundaries₃ σ r ρ i → x ∘ finCongr (hrk i) ∈ C.Bc y i := by
    intro i x hx
    cases i with
    | zero =>
      obtain rfl : x = 0 := hx
      exact Submodule.zero_mem _
    | succ j =>
      obtain ⟨z, rfl⟩ := hx
      refine ⟨z ∘ finCongr (hrk j), ?_⟩
      rw [Matrix.mulVecLin_apply, ← phi_matS_eq_matY C y σ ρ hrk hσ, hPv]
      rfl
  have ZRt : ∀ (i : ℕ) (x : Fin (r i) → K), x ∈ C.BaseChangeCycles₂ σ r ρ i → x ∘ finCongr (hrk i) ∈ C.CyclesAtPoint y i := by
    intro i x hx
    have hx' : (C.baseChangedDifferential σ r i).map ρ *ᵥ x = 0 := hx
    show matrixFamilyAtPoint y (fun n => C.d n i) *ᵥ _ = 0
    rw [← phi_matS_eq_matY C y σ ρ hrk hσ, hPv]
    change ((C.baseChangedDifferential σ r i).map ρ *ᵥ x) ∘ _ = 0
    rw [hx']
    rfl
  have hmemCompFinCongr : ∀ x : Fin (r β) → K, x ∈ C.GeneralizedEigenCycles σ r y ρ β → x ∘ finCongr (hrk β) ∈ C.GeneralizedEigenvectorsAtPoint y β := by
    intro x ⟨hxZ, hxT⟩
    refine ⟨ZRt β x hxZ, fun t => ?_⟩
    obtain ⟨k, hk⟩ := hxT t
    refine ⟨k, ?_⟩
    have e1 : (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) β) - y t • (1 : Matrix _ _ K)) =
        ((C.tR σ r t β).map ρ - y t • (1 : Matrix (Fin (r β)) (Fin (r β)) K)).submatrix
          (finCongr (hrk β)) (finCongr (hrk β)) := by
      rw [← phi_matS_eq_matY C y σ ρ hrk hσ]
      ext a b
      simp only [Phi, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        EmbeddingLike.apply_eq_iff_eq]
      rfl
    rw [e1, submatrix_pow_mulVec_comp]
    exact BRt β _ hk
  have Bpow : ∀ (t : bT D c) (p : ℕ) (b : Fin (rankAtPoint y fun n => C.rk n β) → K), b ∈ C.Bc y β →
      (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) β) - y t • (1 : Matrix _ _ K)) ^ p *ᵥ b ∈ C.Bc y β := by
    intro t p
    induction p with
    | zero => intro b hb; rwa [pow_zero, one_mulVec]
    | succ p ih =>
      intro b hb
      rw [pow_succ', ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
      have hT : IsChainMapFamily (C := C) fun n i => C.opT n (t.at n) i := fun n => C.opT_isChain n _
      exact (C.Bc y β).sub_mem (chainMap_mulVec_mem_coboundaries hR hT (ih b hb)) ((C.Bc y β).smul_mem _ (ih b hb))
  have GEadd : ∀ x b, x ∈ C.GeneralizedEigenvectorsAtPoint y β → b ∈ C.Bc y β → x + b ∈ C.GeneralizedEigenvectorsAtPoint y β := by
    intro x b ⟨hxZ, hxT⟩ hb
    refine ⟨(C.CyclesAtPoint y β).add_mem hxZ (mem_Zc_of_mem_Bc hR hb), fun t => ?_⟩
    obtain ⟨k, hk⟩ := hxT t
    exact ⟨k, by rw [mulVec_add]; exact (C.Bc y β).add_mem hk (Bpow t k b hb)⟩
  let F := ((f β).map ρ).submatrix (finCongr (hrk β)) id
  let G := ((g β).map ρ).submatrix id (finCongr (hrk β))
  have gf1 : (g β * f β).map ρ = 1 := by
    obtain ⟨hh', h0, h1⟩ := hgf
    have key : ((g β * f β - 1 : Matrix (Fin (rD β)) (Fin (rD β)) R)).map ρ = 0 := by
      cases β with
      | zero =>
        change g 0 * f 0 - 1 = _ at h0
        rw [h0, Matrix.map_mul, hdK, Matrix.mul_zero]
      | succ j =>
        have hj := h1 j
        change g (j + 1) * f (j + 1) - 1 = _ at hj
        rw [hj, Matrix.map_add ρ (map_add ρ), Matrix.map_mul, Matrix.map_mul, hdK, hdK, Matrix.mul_zero,
          Matrix.zero_mul, add_zero]
    rw [Matrix.map_sub ρ (map_sub ρ), Matrix.map_one ρ (map_zero ρ) (map_one ρ), sub_eq_zero] at key
    exact key
  have GF : G * F = 1 := by
    show _ * _ = _
    rw [Matrix.submatrix_mul_equiv, ← Matrix.map_mul, Matrix.submatrix_id_id, gf1]
  have Gact : ∀ (Mf : ∀ n, Matrix (Fin (C.rk n β)) (Fin (C.rk n β)) (LevelWeightDiamondAlgebra D c n)),
      G * matrixFamilyAtPoint y Mf * F = (g β * matrixFamilyInAlgebra σ (r β) (r β) Mf * f β).map ρ := by
    intro Mf
    rw [← phi_matS_eq_matY C y σ ρ hrk hσ Mf]
    show _ * _ * _ = _
    simp only [Phi, G, F, Matrix.map_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have GB : ∀ x ∈ C.Bc y β, G *ᵥ x = 0 := by
    cases β with
    | zero =>
      intro x hx
      obtain rfl : x = 0 := hx
      exact mulVec_zero _
    | succ j =>
      rintro x ⟨z, rfl⟩
      rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← phi_matS_eq_matY C y σ ρ hrk hσ]
      show (_ * _) *ᵥ z = 0
      rw [Phi, Matrix.submatrix_mul_equiv, ← Matrix.map_mul, ← hgd' j, Matrix.map_mul, hdK, Matrix.zero_mul]
      ext a
      simp [Matrix.mulVec, dotProduct]
  have Fv : ∀ v, F *ᵥ v = ((f β).map ρ *ᵥ v) ∘ finCongr (hrk β) := fun v => by funext a; rfl
  have FZR : ∀ v, (f β).map ρ *ᵥ v ∈ C.BaseChangeCycles₂ σ r ρ β := by
    intro v
    show (C.baseChangedDifferential σ r β).map ρ *ᵥ _ = 0
    rw [mulVec_mulVec, ← Matrix.map_mul, hfd β, Matrix.map_mul, hdK, Matrix.mul_zero, zero_mulVec]
  have FGE : ∀ v, F *ᵥ v ∈ C.GeneralizedEigenvectorsAtPoint y β := by
    intro v
    set x' := (f β).map ρ *ᵥ v with hx'
    have hx'Z : (C.baseChangedDifferential σ r β).map ρ *ᵥ x' = 0 := FZR v
    have hfgx : (f β * g β).map ρ *ᵥ x' = x' := by
      rw [hx', Matrix.map_mul, mulVec_mulVec, Matrix.mul_assoc,
        show (g β).map ρ * (f β).map ρ = 1 by rw [← Matrix.map_mul, gf1], Matrix.mul_one]
    have hdiff : (x' - (Ep β).map ρ *ᵥ x') ∘ finCongr (hrk β) ∈ C.Bc y β := by
      obtain ⟨hh', h0, h1⟩ := hfg'
      have eqn : x' - (Ep β).map ρ *ᵥ x' = (f β * g β - Ep β).map ρ *ᵥ x' := by
        rw [Matrix.map_sub ρ (map_sub ρ), sub_mulVec, hfgx]
      rw [eqn]
      cases β with
      | zero =>
        change f 0 * g 0 - Ep 0 = _ at h0
        rw [h0, Matrix.map_mul, ← mulVec_mulVec]
        change (_ *ᵥ ((C.baseChangedDifferential σ r 0).map ρ *ᵥ x')) ∘ _ ∈ _
        rw [hx'Z, mulVec_zero]
        exact Submodule.zero_mem _
      | succ j =>
        have hj := h1 j
        change f (j + 1) * g (j + 1) - Ep (j + 1) = _ at hj
        rw [hj, Matrix.map_add ρ (map_add ρ), add_mulVec, Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec,
          ← mulVec_mulVec (x'), show (matrixFamilyInAlgebra σ (r (j + 1)) (r (j + 1 + 1)) fun n => C.d n (j + 1)).map ρ *ᵥ x' = 0
          from hx'Z, mulVec_zero, add_zero]
        exact BRt (j + 1) _ ⟨_, rfl⟩
    have hE1 := hmemCompFinCongr _ (hEG β x' (FZR v))
    have := GEadd _ _ hE1 hdiff
    rw [Fv, ← hx']
    convert this using 1
    funext a
    simp
  have hK : ∀ M : Matrix (Fin (rD β)) (Fin (rD β)) K,
      M ∈ Submodule.span K (Set.range fun h : H => G * C.hY y h β * F) := by
    intro M
    obtain ⟨m, hm, hmx⟩ := hS.2.2 (F * M * G).mulVecLin
      (fun x _ => by
        rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
        exact FGE _)
      (fun x hx => by
        rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, GB x hx, mulVec_zero]
        exact Submodule.zero_mem _)
    have hGmF : G * m * F = M := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
      have h1 := GB _ (hmx _ (FGE v))
      simp only [Matrix.mulVecLin_apply, mulVec_sub, mulVec_mulVec] at h1
      have e3 : G * (F * M * G * F) = M := by
        simp only [← Matrix.mul_assoc, GF, Matrix.one_mul]
        rw [Matrix.mul_assoc M, GF, Matrix.mul_one]
      rw [e3, sub_eq_zero] at h1
      rw [Matrix.mul_assoc]
      exact h1
    let Lm : Matrix (Fin (rankAtPoint y fun n => C.rk n β)) (Fin (rankAtPoint y fun n => C.rk n β)) K →ₗ[K]
        Matrix (Fin (rD β)) (Fin (rD β)) K :=
      { toFun := fun X => G * X * F
        map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun a X => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    have h2 := Submodule.mem_map_of_mem (f := Lm) hm
    rw [← Submodule.span_image, ← Set.range_comp] at h2
    rw [← hGmF]
    exact h2
  intro M
  have e2 : (Set.range fun h : H => G * C.hY y h β * F) =
      Set.range fun h : H => (g β * C.hR σ r h β * f β).map ρ := by
    congr 1
    funext h
    exact Gact _
  rw [← e2]
  exact hK M
end ArtinGaloisProofs.SpanningMatrixLift
