import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre

set_option autoImplicit false

open PadicHodge Filter Topology
open scoped Matrix

noncomputable section
namespace ArtinAllFieldsProofs.LatticeHodgeTate

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)}

open ArtinSoluble.P ArtinSoluble.P.DeRhamPeriods₂ ArtinSoluble.P.PadicPeriodWeights ClassFieldsTheory.LA

theorem hasHodgeTateWeights_of_basis {n : ℕ} {ρ : LRep p n} (ho : IsOpen (H : Set (Γ p))) (hrep : IsRepL H ρ) (s : Γ p)
    (lam : Fin n → ℤ) (Z : Matrix (Fin n) (Fin n) ℂ_[p]) (hZ : IsUnit Z)
    (hW : ∀ᶠ g in 𝓝 1, (ρ g).val.map toPadicComplex₂ * Z.map (σC (cj s g)) =
      Z * Matrix.diagonal fun l => toPadicComplex₂ ((epsL g : Qp p) ^ (-lam l))) :
    HasHT H ρ s (Finset.univ.val.map lam) := by
  obtain ⟨U, oU, hU⟩ := PadicHodge.W.fix_fld hrep
  obtain ⟨H', oH', hH'⟩ := ex_open ((ev_open ho).and hW)
  refine PadicHodge.G.hasHT_of_invariant_columns s ho hrep.2.1 oU hU oH' (fun g hg => (hH' g hg).1)
    (Z.map (σC s⁻¹)) (hZ.map (σC s⁻¹ : ℂ_[p] →+* ℂ_[p]).mapMatrix) lam fun g hg l => ?_
  funext i
  have e := congrFun₂ (hH' g hg).2 i l
  rw [Matrix.mul_diagonal, Matrix.mul_apply] at e
  simp only [Matrix.map_apply] at e
  have h1 := congrArg (σC s⁻¹) e
  simp only [PadicHodge.G.twistedSemilinearAction, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.col_apply, smul_eq_mul,
    map_sum, map_mul, galois_toCp_comm, map_zpow₀, gal_ε] at h1 ⊢
  have c : ∀ x : ℂ_[p], σC s⁻¹ (σC (cj s g) x) = σC g (σC s⁻¹ x) := fun x => by
    rw [← (PhiModuleTheory.T.isSemilinearAction_padicComplex p).mul, ← (PhiModuleTheory.T.isSemilinearAction_padicComplex p).mul]; congr 1; rw [cj]; group
  simp only [c] at h1
  refine (congrArg (PadicHodge.G.eC g ^ lam l * ·) h1).trans ?_
  have : PadicHodge.G.eC g = toPadicComplex₂ (epsL g : Qp p) := rfl
  have e0 : toPadicComplex₂ (epsL g : Qp p) ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
  rw [this, mul_left_comm, ← zpow_add₀ e0, add_neg_cancel, zpow_zero, mul_one]

theorem hasHodgeTateWeights_mul_right {n : ℕ} {ρ : LRep p n} {s h : Γ p} (hh : h ∈ H) {M : Multiset ℤ} (e : HasHT H ρ s M) :
    HasHT H ρ (s * h) M := by
  have : ∀ i, HodgeTateSpace H ρ (s * h) i = HodgeTateSpace H ρ s i := fun i => SetLike.ext fun x =>
    and_congr_right fun _ => forall₂_congr fun a ha => by rw [AlgEquiv.mul_apply, ha h hh]
  intro i
  rw [e i, this i]

def MatrixLeadingTerm {n : ℕ} (M : Matrix (Fin n) (Fin n) (BdR p)) (N : Matrix (Fin n) (Fin n) ℂ_[p]) : Prop :=
  ∀ i j, HasLeadingTerm₂ 0 (M i j) (N i j)

theorem MatrixLeadingTerm.mul {M M' : Matrix (Fin 2) (Fin 2) (BdR p)} {N N' : Matrix (Fin 2) (Fin 2) ℂ_[p]} (a : MatrixLeadingTerm M N)
    (b : MatrixLeadingTerm M' N') : MatrixLeadingTerm (M * M') (N * N') := fun i j => by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have h0 := (a i 0).mul (b 0 j)
  have h1 := (a i 1).mul (b 1 j)
  rw [add_zero] at h0 h1
  exact h0.add h1

theorem MatrixLeadingTerm.σ {M : Matrix (Fin 2) (Fin 2) (BdR p)} {N : Matrix (Fin 2) (Fin 2) ℂ_[p]} (a : MatrixLeadingTerm M N) (g : Γ p) :
    MatrixLeadingTerm (M.map (σD g)) (N.map (σC g)) := fun i j => by
  simpa using (a i j).σ g

theorem MatrixLeadingTerm.al (R : Matrix (Fin 2) (Fin 2) (Qp p)) : MatrixLeadingTerm (R.map DeRhamPeriods₂.al) (R.map toPadicComplex₂) := fun i j => leadingTerm_zero_al _

theorem MatrixLeadingTerm.unique {M : Matrix (Fin 2) (Fin 2) (BdR p)} {N N' : Matrix (Fin 2) (Fin 2) ℂ_[p]} (a : MatrixLeadingTerm M N)
    (b : MatrixLeadingTerm M N') : N = N' := by ext i j; exact (a i j).unique (b i j)

theorem exists_matrixLeadingTerm {M : Matrix (Fin 2) (Fin 2) (BdR p)} (h : ∀ i j, M i j ∈ Fil p 0) : ∃ N, MatrixLeadingTerm M N :=
  ⟨Matrix.of fun i j => (h i j).choose, fun i j => (h i j).choose_spec⟩

theorem exists_matrixLeadingTerm_mul_eq_one {M M' : Matrix (Fin 2) (Fin 2) (BdR p)} (h : ∀ i j, M i j ∈ Fil p 0)
    (h' : ∀ i j, M' i j ∈ Fil p 0) (e : M * M' = 1) : ∃ N N', MatrixLeadingTerm M N ∧ N * N' = 1 := by
  obtain ⟨N, a⟩ := exists_matrixLeadingTerm h
  obtain ⟨N', b⟩ := exists_matrixLeadingTerm h'
  refine ⟨N, N', a, (e ▸ a.mul b).unique fun i j => ?_⟩
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · simpa using leadingTerm_zero_al (1 : Qp p)
  · exact hasLeadingTerm_zero

theorem hasHodgeTateWeights_of_triangular {ρ : LRep p 2} (ho : IsOpen (H : Set (Γ p))) (hrep : IsRepL H ρ) (s : Γ p)
    {U U' : Matrix (Fin 2) (Fin 2) (BdR p)} (hU : ∀ i j, U i j ∈ Fil p 0) (hU' : ∀ i j, U' i j ∈ Fil p 0)
    (eU : U * U' = 1) {E : Γ p → Matrix (Fin 2) (Fin 2) (BdR p)} {a c d : Γ p → ℂ_[p]}
    (hE : ∀ᶠ g in 𝓝 1, E g * U.map (σD (cj s g)) = U * (ρ g).val.map DeRhamPeriods₂.al)
    (hr : ∀ᶠ g in 𝓝 1, MatrixLeadingTerm (E g) !![a g, c g; 0, d g])
    {l₀ l₁ : ℤ} {Ω β : ℂ_[p]} (ne : Ω ≠ 0)
    (h₀ : ∀ᶠ g in 𝓝 1, a g * σC (cj s g) Ω = Ω * toPadicComplex₂ ((epsL g : Qp p) ^ (-l₀)))
    (h₁ : ∀ᶠ g in 𝓝 1, a g * σC (cj s g) β + c g = β * toPadicComplex₂ ((epsL g : Qp p) ^ (-l₁)) ∧
      d g = toPadicComplex₂ ((epsL g : Qp p) ^ (-l₁))) :
    HasHT H ρ s {l₀, l₁} := by
  obtain ⟨N, N', hN, eN⟩ := exists_matrixLeadingTerm_mul_eq_one hU hU' eU
  have eN' : N' * N = 1 := mul_eq_one_comm.1 eN
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Fin 2) (Fin 2) ℂ_[p], Z = !![Ω, β; 0, 1] := ⟨_, rfl⟩
  have uZ : IsUnit Z := by
    rw [Matrix.isUnit_iff_isUnit_det, hZ, Matrix.det_fin_two_of]; simpa using ne
  have : ({l₀, l₁} : Multiset ℤ) = Finset.univ.val.map ![l₀, l₁] := rfl
  rw [this]
  refine hasHodgeTateWeights_of_basis ho hrep s _ (N' * Z) ((IsUnit.of_mul_eq_one _ eN').mul uZ) ?_
  filter_upwards [hE, hr, h₀, h₁] with g hE hr h₀ h₁
  have e : !![a g, c g; 0, d g] * N.map (σC (cj s g)) = N * (ρ g).val.map toPadicComplex₂ :=
    (hr.mul (hN.σ _)).unique (hE ▸ hN.mul (MatrixLeadingTerm.al _))
  have z : !![a g, c g; 0, d g] * Z.map (σC (cj s g)) = Z * Matrix.diagonal fun l => toPadicComplex₂ ((epsL g : Qp p) ^ (-![l₀, l₁] l)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hZ, h₀, h₁.1, h₁.2, Matrix.mul_apply, Fin.sum_univ_two]
  have mm : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ_[p], (A * B).map (σC (cj s g)) = A.map (σC (cj s g)) * B.map (σC (cj s g)) :=
    fun A B => Matrix.map_mul (f := (σC (cj s g) : ℂ_[p] →+* ℂ_[p]))
  calc (ρ g).val.map toPadicComplex₂ * (N' * Z).map (σC (cj s g))
      = N' * (N * (ρ g).val.map toPadicComplex₂) * (N'.map (σC (cj s g)) * Z.map (σC (cj s g))) := by
        rw [mm, ← mul_assoc N', eN', one_mul]
    _ = N' * !![a g, c g; 0, d g] * ((N * N').map (σC (cj s g)) * Z.map (σC (cj s g))) := by
        rw [← e, mm]; simp only [mul_assoc]
    _ = _ := by rw [eN, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_assoc, z, mul_assoc]

end ArtinAllFieldsProofs.LatticeHodgeTate
