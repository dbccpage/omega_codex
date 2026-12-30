import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.BorelVanishingNearCusps
import Gln.ArtinConjecture.GaloisFields.Assembly.FundamentalChain.FineChain
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.ShortLatticeVectorsFreeness
set_option autoImplicit false
open NumberField Matrix Filter Topology ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ShortLatticeVectorLengths
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem finite_lattice_vectors_length_le_on_compact (X : Setup K N) {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) (B : ℝ) :
    {v : Fin N → K | Setup.InLat a v ∧ ∃ y ∈ C, X.columnLength y v ≤ B}.Finite := by
  obtain ⟨n, hn0, hn⟩ := ArtinGaloisProofs.FineMeshShortVectors.denom_inv a
  choose d d0 hd using ArtinGaloisProofs.FineMeshShortVectors.inv_lower X hC hCc
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ σ : X.Φ, (d σ)⁻¹ ≤ M :=
    ⟨∑ σ, (d σ)⁻¹, Finset.sum_nonneg fun σ _ => (inv_pos.2 (d0 σ)).le,
      fun σ => Finset.single_le_sum (fun τ _ => (inv_pos.2 (d0 τ)).le) (Finset.mem_univ σ)⟩
  have hF : {y : K | IsIntegral ℤ y ∧ ∀ φ : K →+* ℂ, ‖φ y‖ ≤ n * (M * |B| + 1)}.Finite :=
    NumberField.Embeddings.finite_of_norm_le K ℂ _
  have hinj : Function.Injective fun v : Fin N → K => fun i => (n : K) * v i := by
    intro v w h; funext i; exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn0) (congrFun h i)
  refine ((Set.Finite.pi' fun _ : Fin N => hF).preimage hinj.injOn).subset ?_
  rintro v ⟨hv, y, hy, hB⟩ i
  refine ⟨hn v hv i, fun φ => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : X.Φ, ‖φ (v i)‖ = ‖σ.1 (v i)‖ := by
    by_cases h : φ ∈ X.Φ
    · exact ⟨⟨φ, h⟩, rfl⟩
    · exact ⟨⟨_, not_not.1 fun h' => h ((X.typ φ).2 h')⟩, by simp⟩
  have hnn : ∀ τ : X.Φ, 0 ≤ (star (fun j => τ.1 (v j)) ⬝ᵥ ((hm (y τ))⁻¹ *ᵥ fun j => τ.1 (v j))).re :=
    fun τ => le_trans (mul_nonneg (d0 τ).le (sq_nonneg _)) (hd τ y hy _)
  have h1 : d σ * ‖σ.1 (v i)‖ ^ 2 ≤ |B| := by
    refine le_trans ?_ (((Finset.single_le_sum (fun τ _ => hnn τ) (Finset.mem_univ σ)).trans hB).trans (le_abs_self B))
    refine le_trans ?_ (hd σ y hy _)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (fun j => σ.1 (v j)) i) 2) (d0 σ).le
  have h2 : ‖σ.1 (v i)‖ ^ 2 ≤ M * |B| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hM σ) (abs_nonneg B))
    rw [inv_mul_eq_div, le_div_iff₀' (d0 σ)]
    exact h1
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, hσ]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  nlinarith [sq_nonneg (‖σ.1 (v i)‖ - 1)]

theorem scaleFreeLength_finite (X : Setup K N) {x : X.H} (hx : x ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (c : ℝ) :
    ∃ F : Finset (Fin N → K), ∀ᶠ y in 𝓝 x, y ∈ X.cone ∧
      ∀ v, Setup.InLat q.out v → X.scaleFreeLength (y, q) v < c → v ∈ F := by
  obtain ⟨C, hCn, hCc, hC⟩ := local_compact_nhds ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)
  have hd : Continuous X.detProduct₂ := continuous_finsetProd _ fun σ _ =>
    Complex.continuous_re.comp (ArtinGaloisProofs.StabilizerFiniteness.hm_continuous₂.comp (continuous_apply σ)).matrix_det
  have ha : 0 < Setup.adet q.out := ArtinGaloisProofs.z6quo.adelicDet_pos₃ q.out
  have hp : ContinuousOn (fun y => X.m (y, q) ^ ((1 : ℝ) / (N * Fintype.card X.Φ))) C :=
    ((hd.mul continuous_const).continuousOn).rpow_const fun y hy =>
      Or.inl (mul_pos (ArtinGaloisProofs.FineMeshShortVectors.detProduct_pos_on_cone X (hCc hy)) ha).ne'
  obtain ⟨μ, μ0, hμ⟩ := hC.exists_forall_le' hp (a := 0)
    fun y hy => Real.rpow_pos_of_pos (mul_pos (ArtinGaloisProofs.FineMeshShortVectors.detProduct_pos_on_cone X (hCc hy)) ha) _
  refine ⟨(finite_lattice_vectors_length_le_on_compact X hC hCc q.out (|c| / μ)).toFinset, eventually_of_mem hCn fun y hy => ⟨hCc hy, fun v hl hlt => ?_⟩⟩
  refine (Set.Finite.mem_toFinset _).2 ⟨hl, y, hy, ?_⟩
  rw [le_div_iff₀ μ0]
  by_cases hv : 0 ≤ X.columnLength y v
  · exact le_trans (mul_le_mul_of_nonneg_left (hμ y hy) hv) (hlt.le.trans (le_abs_self c))
  · nlinarith [abs_nonneg c, not_le.1 hv]

theorem contDiff_det_of_entries₅ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {M : A → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun y => M y i j) : ContDiff ℝ ∞ fun y => (M y).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun p _ => contDiff_const.mul (contDiff_prod fun i _ => hM _ _)

theorem contDiff_hm_entry (X : Setup K N) (σ : X.Φ) (i j : Fin N) : ContDiff ℝ ∞ fun y : X.H => hm (y σ) i j := by
  have h : ∀ a b : Fin N, ContDiff ℝ ∞ fun y : X.H => y σ a b := fun a b =>
    contDiff_apply_apply ℝ ℝ a b |>.comp (contDiff_apply ℝ (Fin N → Fin N → ℝ) σ)
  simp only [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_apply]
  exact (Complex.ofRealCLM.contDiff.comp (((h i j).add (h j i)).div_const 2)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (((h i j).sub (h j i)).div_const 2)))

theorem contDiffOn_inv_hermitianMatrix_entry (X : Setup K N) (σ : X.Φ) (i j : Fin N) :
    ContDiffOn ℝ ∞ (fun y : X.H => (hm (y σ))⁻¹ i j) X.cone := by
  have hd : ContDiff ℝ ∞ fun y : X.H => (hm (y σ)).det := contDiff_det_of_entries₅ fun a b => contDiff_hm_entry X σ a b
  have ha : ContDiff ℝ ∞ fun y : X.H => (hm (y σ)).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    refine contDiff_det_of_entries₅ fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiff_const
    · exact contDiff_hm_entry X σ a b
  refine ((hd.contDiffOn.inv fun y hy => (hy σ).det_pos.ne').mul ha.contDiffOn).congr fun y hy => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rfl

theorem contDiffOn_scaleFreeLength (X : Setup K N) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (v : Fin N → K) :
    ContDiffOn ℝ ∞ (fun y : X.H => X.scaleFreeLength (y, q) v) X.cone := by
  have ha : 0 < Setup.adet q.out := ArtinGaloisProofs.z6quo.adelicDet_pos₃ q.out
  have hd : ContDiff ℝ ∞ X.detProduct₂ :=
    contDiff_prod fun σ _ => Complex.reCLM.contDiff.comp (contDiff_det_of_entries₅ fun a b => contDiff_hm_entry X σ a b)
  have hv : ContDiffOn ℝ ∞ (fun y : X.H => X.columnLength y v) X.cone := by
    simp only [Setup.columnLength, dotProduct, Matrix.mulVec]
    refine ContDiffOn.sum fun σ _ => Complex.reCLM.contDiff.comp_contDiffOn ?_
    exact ContDiffOn.sum fun a _ => contDiffOn_const.mul
      (ContDiffOn.sum fun b _ => (contDiffOn_inv_hermitianMatrix_entry X σ a b).mul contDiffOn_const)
  exact hv.mul ((hd.mul contDiff_const).contDiffOn.rpow_const_of_ne fun y hy =>
    (mul_pos (ArtinGaloisProofs.FineMeshShortVectors.detProduct_pos_on_cone X hy) ha).ne')

theorem inLat_act (X : Setup K N) (hS : X.Std) (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {v : Fin N → K}
    (h : Setup.InLat (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out v) :
    Setup.InLat ((iK K N g * a : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out (g.val *ᵥ v) := by
  have h' := ArtinGaloisProofs.z4trunc.inLat_smul hS g h
  rwa [QuotientGroup.out_eq'] at h'

theorem scaleFreeLength_act (X : Setup K N) (g : GL (Fin N) K) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin N → K) :
    X.scaleFreeLength (X.act g x, ((iK K N g * a : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) (g.val *ᵥ v) = X.scaleFreeLength (x, (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) v := by
  show X.columnLength (X.act g x) _ * X.m (ArtinGaloisProofs.z6quo.T X g (x, (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) ^ _ = _
  rw [ArtinGaloisProofs.z4trunc.vector_length_act_mulVec, ArtinGaloisProofs.z6quo.m_T]
  rfl

end ArtinGaloisProofs.ShortLatticeVectorLengths
