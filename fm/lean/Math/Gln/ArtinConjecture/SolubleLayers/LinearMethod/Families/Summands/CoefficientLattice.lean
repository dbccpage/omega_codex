import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Summands.HighestWeight
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.SmallLevel
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Measure
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.AlgebraicCharacters
noncomputable section
open Matrix Filter NumberField
namespace ArtinSoluble.L.Op.OperatorSummands
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open Loc
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] {N b : ℕ}
  {δ δ' : Type} [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']

structure Conj (b : ℕ) (V : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ_[p]) (ρ : FiniteAdelicGeneralLinear₂ K N → Matrix δ' δ' ℂ_[p]) where
  E : (FiniteAdeles₈ K)ˣ →* ℂ_[p]
  A : Matrix δ δ' ℂ_[p]
  A' : Matrix δ' δ ℂ_[p]
  inv : A * A' = 1
  inv' : A' * A = 1
  witt : ∀ y, E y ∈ Witt p
  global : ∀ x : Kˣ, E (x.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom) = 1
  hecke : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ N,
    ∀ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) ((RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N),
      E (finitePlaceInclusion₂ w h.out).det = (Ideal.absNorm w.asIdeal : ℂ_[p])⁻¹ ^ (b * j)
  eq : ∀ g : FiniteAdelicGeneralLinear₂ K N, (∀ w, cpt w g ∈ RamanujanSelberg.KO w N) → A * ρ g * A' = E g.det • (V g⁻¹)ᵀ

variable [Algebra B.F₀ K] [IsScalarTower B.F₀ K Qb] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {X : Frame 𝔰.Q K 𝒦} {g : P → GQ}

theorem HighestWeight₂.eps_unit (hX : X.Along g) (v) {u : (𝒦 v)ˣ} {x} (n : ‖x‖ = 1) (e : u.1 = X.iso v x) :
    (idelic K (ArtinGalois.Z.eps p) (X.inc v u) : ℂ_[p]) = ∏ σ, embIn ℂ_[p] σ u.1 := by
  have lt x : ‖X.iso v x‖ < 1 ↔ ‖x‖ < 1 := by
    simp only [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, ← map_pow]
    rw [← map_zero (X.iso v)]; exact (X.homeo v).isInducing.tendsto_nhds_iff.symm
  have a := lt x⁻¹
  rw [map_inv₀, norm_inv, norm_inv, n, inv_one, ← e, inv_lt_one₀ (norm_pos_iff.2 u.ne_zero)] at a
  have u1 : ‖u.1‖ = 1 := le_antisymm (not_lt.1 (mt a.1 (lt_irrefl _))) (e ▸ not_lt.1 (mt (lt x).1 n.not_lt))
  have : ‖Algebra.norm ℚ_[p] u.1‖ = 1 := by
    rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, norm_prod]
    exact Finset.prod_eq_one fun σ _ => (congrArg spectralValue ((minpoly.algHom_eq σ σ.injective u.1).trans (minpoly.algHom_eq (𝒦 v).val Subtype.val_injective u.1).symm)).trans u1
  rw [Padic.norm_eq_zpow_neg_valuation (by simp), zpow_eq_one_iff_right₀ (by simp) (by simpa using (Fact.out : p.Prime).ne_one)] at this
  rw [hX.eps_inc, this, zpow_zero, mul_one]

theorem HighestWeight₂.eps_int [IsTotallyComplex K] (hX : X.Along g) {a : FiniteAdelicGeneralLinear₂ K N} (h : ∀ w, cpt w a ∈ RamanujanSelberg.KO w N) :
    (idelic K (ArtinGalois.Z.eps p) a.det : ℂ_[p]) = ∏ σ : AllEmbeddings 𝒦, embIn ℂ_[p] σ.2 (X.π σ.1 a.det.1) := by
  have t := (isTwist_idelic (p := p) (K := K) Set.finite_empty (Set.empty_subset _) (χ := ArtinGalois.Z.eps p) (by simpa [above] using CentralCharacterReciprocity.eps_char p _)).unr _ (ZetaEigenvalues.norm_det h)
  rw [Set.diff_empty] at t
  conv_lhs => rw [← AdelicRules.part_mul_compl (tame p K) a.det, map_mul, Units.val_mul, show (idelic K (ArtinGalois.Z.eps p) _).1 = 1 from t, one_mul, ← ZetaEigenvalues.prod_inc (X := X), map_prod, Units.coe_prod]
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ => ?_
  have e : (a.map (X.π v)).det.1 = X.π v a.det.1 := ((X.π v).map_det a.1).symm
  rw [eps_unit hX v (ZetaEigenvalues.norm_det h _) (e.trans (X.π_eq _ _)), e]

theorem HighestWeight₂.det_localEmbedding₃ (w : RamanujanSelberg.Pl K) (x : GL (Fin N) _) : (finitePlaceInclusion₂ w x).det = idele w x.det := Units.ext (AdelicRules.ev_ext fun v => by
  obtain rfl | n := eq_or_ne v w
  · rw [AdelicRules.ev_idele, AdelicRules.ev_det, AdelicRules.component_localEmbedding₃]; rfl
  · rw [AdelicRules.ev_idele_ne n, AdelicRules.ev_det, AdelicRules.cpt_jF_of_ne n]; simp)

theorem HighestWeight₂.eps_hecke [IsTotallyComplex K] (hX : X.Along g) {w} (hw : w ∈ tame p K) {ϖ} (u : RamanujanSelberg.Unif w ϖ) {j} (le : j ≤ N) {h}
    (m : h ∈ MulAction.orbit (RamanujanSelberg.KO w N) ((RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N)) :
    (idelic K (ArtinGalois.Z.eps p) (finitePlaceInclusion₂ w h.out).det : ℂ_[p]) = (Ideal.absNorm w.asIdeal : ℂ_[p])⁻¹ ^ j := by
  obtain ⟨f, e⟩ : ∃ f : (w.adicCompletion K)ˣ →* ℂ_[p], ∀ x, (idelic K (ArtinGalois.Z.eps p) (idele w x)).1 = f x :=
    ⟨(toChar (idelic K (ArtinGalois.Z.eps p))).comp (.mk' (idele w) AdelicRules.idele_mul), fun _ => rfl⟩
  have ko : ∀ x : RamanujanSelberg.KO w N, f x.1.det = 1 := fun x => by
    rw [← e, ← det_localEmbedding₃, eps_int hX fun v => by obtain rfl | n := eq_or_ne v w; exacts [by simp, by rw [AdelicRules.cpt_jF_of_ne n]; exact one_mem _]]
    exact Finset.prod_eq_one fun σ _ => by
      rw [det_localEmbedding₃, X.π_eq, ← AdelicRules.ev_apply, AdelicRules.ev_idele_ne (v := X.pl σ.1) fun e => X.range_place.le ⟨_, e⟩ hw, map_one, map_one]
  obtain ⟨x, m⟩ := m
  obtain rfl : QuotientGroup.mk (x.1 * RamanujanSelberg.blockScalarDiagonal j ϖ) = h := m
  obtain ⟨y, o⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) (x.1 * RamanujanSelberg.blockScalarDiagonal j ϖ)
  have d : (RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _).det = ϖ ^ j := Units.ext (det_diagonal.trans (by simp [Finset.prod_ite, Fin.card_filter_val_lt, le]))
  simp only [det_localEmbedding₃, e, o]
  simp only [map_mul, ko, one_mul, mul_one, d, map_pow]
  obtain ⟨q, hq⟩ := C.Zeta.place_surjective_of_field K w
  replace hq := CentralCharacterReciprocity.under_iff.2 hq
  have ne := (mem_tame hq).1 hw
  obtain ⟨φ, hφ⟩ : ∃ φ, Z.IsFrob K.fixingSubgroup q φ :=
    ((C.isAlg_cyc (B := B.toZ)).res le_top K.fixingSubgroup_isOpen).elim fun π h => h.1 ▸ Z.PartialLFunctionIdentity.exists_frob π q
  have c := CentralCharacterReciprocity.eps_char p K.fixingSubgroup
  rw [← e, (idelic_spec (χ := ArtinGalois.Z.eps p) { c with unr := by simp }).1.frob q w hq (c.unr q ne) φ ϖ hφ u, CentralCharacterReciprocity.eps_frob hq ne hφ]

open HighestWeight₂ in
theorem nonempty_conj (hX : X.Along g) (odd : N = 2 * b + 1) (𝒱 : Weight N) {O} {V : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ_[p]}
    (h : ArtinGalois.Z.IsLat B.ι (fun _ => 𝒱.wt) O V) : Nonempty (Conj b V (X.rep 𝒱)) := by
  classical
  have := X.totallyComplex
  obtain ⟨-, -, d, ξ, e, M, M', hw, he, i1, i2, hV⟩ := h
  choose A A' j1 j2 eq using fun σ => HasHighestWeight.conj_rep ⟨(hw σ).1.elim fun m h => ⟨m, by simpa only [zpow_natCast] using h⟩,
    (hw σ).2.1, (hw σ).2.2.choose_spec.1, (hw σ).2.2.choose_spec.2⟩ 𝒱 b fun i => by beta_reduce; omega
  have ee : ∀ σ : AllEmbeddings 𝒦, e (X.emb σ) = (embIn ℂ_[p] σ.2).comp (X.π σ.1) := fun σ => DFunLike.ext' (Z.K.Ad.denseRange_algebraMap.equalizer (he _).1
    (((continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp σ.2.toLinearMap.continuous_of_finiteDimensional).comp (X.cont _))
    (funext fun x => ((he _).2 x).trans ((RingHom.congr_fun 𝔰.ι_eq _).symm.trans (congrArg (algebraMap _ ℂ_[p]) (X.j_emb σ x)))))
  let r : (AllEmbeddings 𝒦 → 𝒱.d) ≃ ((K →+* ℂ) → 𝒱.d) := X.emb.arrowCongr (.refl _)
  have rep : ∀ a, X.rep 𝒱 a = (tensorMatrix₂ fun σ => 𝒱.rep (a.map (e σ))).submatrix r r := fun a => by
    ext x y; rw [submatrix_apply, tensorMatrix₂, of_apply, ← X.emb.prod_comp]; simp [ee, r, Frame.rep, Weight.twist, Weight.tens]
  have sp := idelic_spec (K := K) (χ := ArtinGalois.Z.eps p) { CentralCharacterReciprocity.eps_char p K.fixingSubgroup with unr := by simp }
  obtain ⟨E, hE⟩ : ∃ E : (FiniteAdeles₈ K)ˣ →* ℂ_[p], ∀ y, E y = (idelic K (ArtinGalois.Z.eps p) y).1 ^ b := ⟨toChar (idelic K (ArtinGalois.Z.eps p)) ^ b, fun _ => rfl⟩
  refine ⟨E, (M'ᵀ * tensorMatrix₂ A).submatrix id r, (tensorMatrix₂ A' * Mᵀ).submatrix r id, ?_, ?_, fun y => ?_, fun x => by rw [hE, sp.1.global]; simp, ?_, fun a h => ?_⟩
  · rw [submatrix_mul_equiv, Matrix.mul_assoc, ← Matrix.mul_assoc (tensorMatrix₂ A), tensorMatrix_mul_tensorMatrix]; simp only [j1, tensorMatrix_one_eq_one, Matrix.one_mul, ← transpose_mul, i1]; simp
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, ← transpose_mul, i2]; simp [tensorMatrix_mul_tensorMatrix, j2, tensorMatrix_one_eq_one]
  · rw [hE, sp.2]; exact pow_mem (Z.algebraMap_mem_wittSubring _) b
  · exact mem_of_superset (mem_cofinite.2 (X.range_place ▸ Set.finite_range X.pl)) fun w t ϖ u j le h m => by rw [hE, eps_hecke hX t u le m, pow_mul']
  rw [rep, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id, Matrix.mul_assoc M'ᵀ, Matrix.mul_assoc M'ᵀ, ← Matrix.mul_assoc _ _ Mᵀ, tensorMatrix_mul_tensorMatrix, tensorMatrix_mul_tensorMatrix]
  simp only [eq, tensorMatrix_smul_eq_prod_smul, Matrix.smul_mul, Matrix.mul_smul, hV, inv_inv, transpose_mul]
  refine congrArg₂ _ ?_ rfl
  rw [hE, eps_int hX h, ← Finset.prod_pow, ← X.emb.prod_comp]
  exact Finset.prod_congr rfl fun σ _ => congrArg (· ^ b) (((e _).map_det a.1).symm.trans (RingHom.congr_fun (ee σ) _))

end ArtinSoluble.L.Op.OperatorSummands
