import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeModification.LatticeBases

set_option autoImplicit false

open PadicHodge Filter Topology
open ArtinSoluble.P.DeRhamPeriods₂
open scoped TensorProduct Matrix

noncomputable section
namespace ArtinAllFieldsProofs.LatticeModification

variable {p : ℕ} [Fact p.Prime] {K : ArtinSoluble.L.PField p} {s₁ : Γ p}

theorem exists_J_eq_ga_J (g : Γ p) (x : K ⊗[ℤ_[p]] BdR p) : ∃ y, J K y = ga g (J K x) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp only [map_zero]⟩
  | tmul e b => exact ⟨e ⊗ₜ σD g b, by rw [J_tmul, J_tmul, galoisAction_tmul]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨c, hc⟩ := hy
    exact ⟨a + c, by rw [map_add, map_add, map_add, ha, hc]⟩

theorem J_K {a : Qp p} (h : a ∈ K) : J K ((⟨a, h⟩ : K) ⊗ₜ (1 : BdR p)) = algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) a := by
  rw [J_tmul, Algebra.TensorProduct.algebraMap_apply]; rfl

theorem inv_basis (q : Quad K s₁) (k : ℤ) (hk : 0 ≤ k) (η : Γ p → (Qp p)ˣ) (c : Γ p → Qp p) (y : BdR p)
    (hη : ∀ g ∈ K.fixingSubgroup, (η g : Qp p) ∈ K) (hc : ∀ g ∈ K.fixingSubgroup, c g ∈ K)
    (hy : ∀ g ∈ K.fixingSubgroup, al (η g : Qp p) * σD (s₁ * g * s₁⁻¹) y - y - al (c g) ∈ Fil p (4 * k))
    {B : M2 (ArtinSoluble.P.BdRScalarExtension p)} (hee : ∀ i j, B i j ∈ ee p)
    (hinv : ∃ B' : M2 (ArtinSoluble.P.BdRScalarExtension p), (∀ i j, B' i j ∈ ee p) ∧ B * B' = 1)
    (hK : ∀ i j, ∃ x, J K x = B i j)
    (h0 : (∀ i j, B.map (cp 1) i j ∈ Fil p 0) ∧
      ∃ M' : M2 (BdR p), (∀ i j, M' i j ∈ Fil p 0) ∧ B.map (cp 1) * M' = 1)
    (h1 : ∃ V : M2 (BdR p), ((∀ i j, V i j ∈ Fil p 0) ∧
      ∃ V' : M2 (BdR p), (∀ i j, V' i j ∈ Fil p 0) ∧ V * V' = 1) ∧
      B.map (cp s₁) = !![tt p k, -(tt p (-k) * y); 0, tt p (-k)] * V) :
    ∃ R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p), ∀ g ∈ K.fixingSubgroup,
      (!![(η g : Qp p), c g; 0, 1] : Matrix (Fin 2) (Fin 2) (Qp p)).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * B.map (ga g) =
        B * (R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) := by
  classical
  choose Bt hBt using hK
  obtain ⟨B', hB', hBB⟩ := hinv
  obtain ⟨Bt', -, -, e3⟩ := exists_inverse q (Matrix.of Bt) B'
    (by rw [show (Matrix.of Bt).map (J K) = B from Matrix.ext hBt, hBB])
  obtain ⟨h00, C0, hC0, hCC⟩ := h0
  obtain ⟨V, ⟨hV, V', hV', hVV⟩, hL⟩ := h1
  suffices key : ∀ g, ∃ R : Matrix (Fin 2) (Fin 2) (Qp p), g ∈ K.fixingSubgroup →
      (!![(η g : Qp p), c g; 0, 1] : Matrix (Fin 2) (Fin 2) (Qp p)).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * B.map (ga g) =
        B * R.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) by
    choose R hR using key; exact ⟨R, hR⟩
  intro g
  by_cases hg : g ∈ K.fixingSubgroup
  swap
  · exact ⟨0, fun h => absurd h hg⟩
  set Wt : M2 (Qp p) := !![(η g : Qp p), c g; 0, 1]
  have hWK : ∀ i j, Wt i j ∈ K := by
    intro i j; fin_cases i <;> fin_cases j <;>
      first | exact hη g hg | exact hc g hg | exact zero_mem K | exact one_mem K
  choose G hG using fun i j => exists_J_eq_ga_J g (Bt i j)
  let xt : M2 (K ⊗[ℤ_[p]] BdR p) :=
    Bt' * Matrix.of (fun i j => (⟨Wt i j, hWK i j⟩ : K) ⊗ₜ (1 : BdR p)) * Matrix.of G
  let x := B' * (Wt.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * B.map (ga g))
  have hx : xt.map (J K) = x := by
    have a1 : (Matrix.of fun i j => (⟨Wt i j, hWK i j⟩ : K) ⊗ₜ (1 : BdR p)).map (J K)
        = Wt.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) := Matrix.ext fun i j => J_K (hWK i j)
    have a2 : (Matrix.of G).map (J K) = B.map (ga g) := Matrix.ext fun i j => by
      change J K (G i j) = ga g (B i j); rw [hG, hBt]
    simp only [xt, x, Matrix.map_mul, a1, a2, e3, Matrix.mul_assoc]
  have hxe : ∀ i j, x i j ∈ ee p := fun i j => by
    simp only [x, Matrix.mul_apply, Matrix.map_apply]
    exact sum_mem fun v _ => mul_mem (hB' i v) (sum_mem fun w _ =>
      mul_mem (Subalgebra.algebraMap_mem _ _) (ga_mem_ee g (hee w j)))
  have cx : ∀ s, x.map (cp s) = B'.map (cp s) * (Wt.map al * B.map (cp (s * g))) := fun s => by
    have b1 : (Wt.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p))).map (cp s) = Wt.map al := by
      ext i j; simp only [Matrix.map_apply, component_algebraMap]
    have b2 : (B.map (ga g)).map (cp s) = B.map (cp (s * g)) := by
      ext i j; simp only [Matrix.map_apply, component_galoisAction]
    simp only [x, Matrix.map_mul]
    rw [b1, b2]
  have cb : ∀ s, B'.map (cp s) * B.map (cp s) = 1 := fun s => by
    rw [← Matrix.map_mul, mul_eq_one_comm.1 hBB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hσ : ∀ u ∈ K.fixingSubgroup, ∀ s, B.map (cp (u * s)) = (B.map (cp s)).map (σD u) := fun u hu s =>
    Matrix.ext fun i j => by
      change cp (u * s) (B i j) = σD u (cp s (B i j)); rw [← hBt]; exact co_mul K hu s _
  have hW0 : ∀ i j, Wt.map al i j ∈ Fil p 0 := fun i j => algebraic_mem_fil_zero _
  have H1 : ∀ i j, x.map (cp 1) i j ∈ Fil p 0 := by
    rw [cx, left_inv_eq_right_inv (cb 1) hCC, one_mul g, show g = g * 1 from (mul_one g).symm, hσ g hg 1]
    exact fil_prod hC0 (fil_prod hW0 fun i j => fil_σ g (h00 i j))
  have H2 : ∀ i j, x.map (cp s₁) i j ∈ Fil p 0 := by
    let L : M2 (BdR p) := !![tt p k, -(tt p (-k) * y); 0, tt p (-k)]
    let L' : M2 (BdR p) := !![tt p (-k), tt p (-k) * y; 0, tt p k]
    have hLL : L * L' = 1 := by
      have h := tt_neg (p := p) k
      ext i j; fin_cases i <;> fin_cases j <;> simp [L, L', Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination h
      · ring
      · linear_combination h
    have eB' : B'.map (cp s₁) = V' * L' := by
      refine left_inv_eq_right_inv (cb s₁) ?_
      rw [hL, Matrix.mul_assoc, ← Matrix.mul_assoc V, hVV, Matrix.one_mul, hLL]
    rw [cx, eB', show s₁ * g = s₁ * g * s₁⁻¹ * s₁ by rw [inv_mul_cancel_right], hσ _ (q.conj_mem_fixingSubgroup_of_quadratic s₁ hg), hL, Matrix.map_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (Wt.map al), ← Matrix.mul_assoc L']
    refine fil_prod hV' (fil_prod ?_ fun i j => fil_σ _ (hV i j))
    set u := s₁ * g * s₁⁻¹
    intro i j
    have et : ∀ n : ℤ, σD u (tt p n) = al ((epsL u : Qp p) ^ n) * tt p n := σ_tt u
    have hd := fil_le (n := -k + -k + 4 * k) (m := 0)
      (fil_mul (fil_mul (leadingTerm_tt_one (-k)).mem (leadingTerm_tt_one (-k)).mem) (neg_mem (hy g hg))) (by omega)
    have h := tt_neg (p := p) k
    fin_cases i <;> fin_cases j <;>
      simp [L', Wt, Matrix.mul_apply, Fin.sum_univ_two, et, -map_zpow₀, -zpow_neg, -map_inv₀]
    · have : tt p (-k) * (al (η g : Qp p) * (al ((epsL u : Qp p) ^ k) * tt p k)) =
          al ((η g : Qp p) * (epsL u : Qp p) ^ k) := by
        rw [map_mul]; linear_combination al (η g : Qp p) * al ((epsL u : Qp p) ^ k) * h
      rw [this]; exact algebraic_mem_fil_zero _
    · refine ArtinSoluble.P.DeRhamPeriods₂.mem_of_eq (fil_smul ((epsL u : Qp p) ^ (-k)) hd) ?_
      ring
    · have : tt p k * (al ((epsL u : Qp p) ^ (-k)) * tt p (-k)) = al ((epsL u : Qp p) ^ (-k)) := by
        linear_combination al ((epsL u : Qp p) ^ (-k)) * h
      rw [this]; exact algebraic_mem_fil_zero _
  have hs : ∀ i j, ∀ s, cp s (x i j) ∈ Fil p 0 := fun i j s => by
    have := q.all (n := 0) (x := xt i j) ?_ ?_ s
    · rwa [co_apply, show J K (xt i j) = x i j from congrFun (congrFun hx i) j] at this
    · rw [co_apply, show J K (xt i j) = x i j from congrFun (congrFun hx i) j]; exact H1 i j
    · rw [co_apply, show J K (xt i j) = x i j from congrFun (congrFun hx i) j]; exact H2 i j
  choose r hr using fun i j => exists_eq_smul_one_of_mem_ee (hxe i j) (hs i j)
  refine ⟨Matrix.of r, fun _ => ?_⟩
  have : (Matrix.of r).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) = x := Matrix.ext fun i j => by
    rw [hr, Matrix.map_apply, Matrix.of_apply]; exact Algebra.algebraMap_eq_smul_one _
  rw [this, ← Matrix.mul_assoc, hBB, Matrix.one_mul]

end ArtinAllFieldsProofs.LatticeModification
