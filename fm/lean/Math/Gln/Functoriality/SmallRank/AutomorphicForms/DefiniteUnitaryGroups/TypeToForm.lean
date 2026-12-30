import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.WeightsExist
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.DatumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.GlobalTypes
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
section core
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ]
  [DecidableEq κ] {n d : ℕ} (A : Matrix I (Fin n) ℂ) (A' : Matrix (Fin n) I ℂ) (M : Matrix κ (Fin d) ℂ)
  (M' : Matrix (Fin d) κ ℂ) {Γ : Type} [Group Γ] (ξ : Γ →* Matrix (Fin d) (Fin d) (Ql l))

theorem am_rho (e : I ≃ Fin n) (X : GL (Fin n) (Ql l)) (R : Matrix I I ℂ) :
    (Matrix.of fun i b => ι (X⁻¹.val (e i) b)) *
      (X.val * Matrix.reindex e e (R.map ι.symm) * X⁻¹.val).map ι =
      R * (Matrix.of fun i b => ι (X⁻¹.val (e i) b)) := by
  have hm : ∀ P N : Matrix (Fin n) (Fin n) (Ql l), (P * N).map ι = P.map ι * N.map ι := fun P N =>
    Matrix.map_mul (f := ι.toRingHom)
  have hA : (Matrix.of fun i b => ι (X⁻¹.val (e i) b)) = (X⁻¹.val.map ι).submatrix e id := by
    ext i b; simp
  have h1 : X⁻¹.val.map ι * X.val.map ι = 1 := by
    rw [← hm, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp
  have h2 : (Matrix.reindex e e (R.map ι.symm)).map ι = R.submatrix e.symm e.symm := by
    ext a b; simp
  rw [hA, hm, hm, h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have h3 : (X⁻¹.val.map ι).submatrix e id * X.val.map ι = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix e id := by
    rw [← h1]; ext i b; simp [Matrix.mul_apply]
  rw [h3]
  ext i b
  simp [Matrix.mul_apply, Matrix.one_apply, ← e.sum_comp (fun c => _ * _)]

variable {A A' M M'}
theorem level_core (hA : A' * A = 1) (hM : M' * M = 1) (hA2 : A * A' = 1) (hM2 : M * M' = 1)
    (u : Γ) (P : Matrix (Fin n) (Fin n) (Ql l)) (Qm : Matrix I I ℂ) (hQ : A * P.map ι = Qm * A)
    (F : Γ → I × κ → ℂ) (x : Γ) (hF : ∀ i k, F x (i, k) = ∑ i', Qm i i' * F (x * u) (i', k)) :
    (P ⊗ₖ ξ u) *ᵥ Ψ ι A' M' ξ F (x * u) = Ψ ι A' M' ξ F x := by
  refine (Φ_level ι A A' M M' ξ hA hM u P Qm hQ _ x).2 ?_
  rw [Φ_Ψ ι A A' M M' ξ hA2 hM2]
  funext ⟨i, k⟩
  rw [hF i k]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

theorem left_core (hA : A' * A = 1) (hM : M' * M = 1) (hA2 : A * A' = 1) (hM2 : M * M' = 1)
    (γ : Γ) (R : Matrix κ κ ℂ) (hR : M * (ξ γ).map ι = R * M) (F : Γ → I × κ → ℂ) (x : Γ)
    (hF : ∀ i k, F (γ * x) (i, k) = ∑ k', R k k' * F x (i, k')) :
    Ψ ι A' M' ξ F (γ * x) = Ψ ι A' M' ξ F x := by
  refine Φ_left' ι A A' M M' ξ hA hM γ R hR _ x ?_
  rw [Φ_Ψ ι A A' M M' ξ hA2 hM2]
  funext ⟨i, k⟩
  rw [hF i k]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
end core
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
  {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)} {cx : Cx l a K ι T π'}

theorem am_ρℓ {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} (hu : u ∈ cx.F.K) :
    InverseComparisonMatrix ι cx.dd cx.X * (ρℓ cx.F cx.w cx.dd cx.r ι cx.X u).map ι =
      (ρ0 cx.C cx.w cx.dd cx.r u⁻¹)ᵀ * InverseComparisonMatrix ι cx.dd cx.X := by
  have := am_rho ι (eI cx.dd) cx.X (ρ0 cx.C cx.w cx.dd cx.r u⁻¹)ᵀ
  rw [ρℓ, if_pos (good_of_mem cx.w hu)]
  exact this

theorem weightComparisonMatrix_intertwines (wx : WeightComparisonData cx) (γ : unitary cx.B) :
    WeightComparisonMatrix wx.lw wx.e' wx.Y * (wx.ξ (DefiniteUnitaryGroup.jG cx.B cx.C γ)).map ι = wx.lw.ρ γ * WeightComparisonMatrix wx.lw wx.e' wx.Y := by
  ext k b
  have := congrFun (congrFun (wx.pass γ) k) (wx.e' b)
  simp only [Matrix.mul_apply, WeightComparisonMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply] at this ⊢
  rw [← this, ← wx.e'.sum_comp]
  simp

theorem asm (ha : 0 < a) (htors : Tors) (wx : WeightComparisonData cx) (x : GoodConstituents wx) (Q : Finset (Pl K))
    (J : ∀ w : Pl K, Subgroup (Gv w a)) (η : ∀ w : Pl K, Gv w a → Ql l)
    (j' : (TensorMultiIndex cx.dd → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ)) (j0 : j' ≠ 0) (hπ : ∀ y, j' y ∈ x.1.1)
    (hL : ∀ u ∈ (cx.G ha htors).D.levelAtPlaces Q J, ∀ y, j' y =
      ι (∏ w ∈ Q, η w ((cx.G ha htors).D.p w u⁻¹)) •
        DefiniteUnitaryGroup.act UnitaryBaseChange.t1 u (j' (ρ0 cx.C cx.w cx.dd cx.r u⁻¹ *ᵥ y))) :
    ConstituentSubmodule wx x ⊓ (cx.G ha htors).D.CharacterIsotypicForms (cx.G ha htors).Δ ((cx.G ha htors).τ wx.ξ) Q J η ≠ ⊥ := by
  have hA := Am'_Am ι cx.dd cx.X
  have hA2 := Am_Am' ι cx.dd cx.X
  have hM := inv_mul_weightComparisonMatrix wx.lw wx.e' wx.Y
  have hM2 := Mm_mul_right_inverse wx.lw wx.e' wx.Y
  let Fi : TensorMultiIndex cx.dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ := fun i => j' (Pi.single i 1)
  let F : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → TensorMultiIndex cx.dd × wx.lw.κ → ℂ := fun g p => Fi p.1 g p.2
  let f := Ψ ι (Am' ι cx.dd cx.X) (Mm' wx.lw wx.e' wx.Y) wx.ξ F
  have hΦ : Φd ι wx.lw wx.ξ wx.e' wx.Y cx.dd cx.X f = F := Φ_Ψ ι _ _ _ _ wx.ξ hA2 hM2 F
  have f0 : f ≠ 0 := fun e => j0 (by
    have hF : F = 0 := by
      rw [← hΦ, e]; ext g p; simp [Φ, Lm, Matrix.mulVec, dotProduct]
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    funext g k
    simpa [F, Fi] using congrFun (congrFun hF g) (i, k))
  have fV : f ∈ ConstituentSubmodule wx x := fun i => by
    rw [hΦ]; exact hπ (Pi.single i 1)
  have fS : f ∈ (cx.G ha htors).D.CharacterIsotypicForms (cx.G ha htors).Δ ((cx.G ha htors).τ wx.ξ) Q J η := by
    refine ⟨fun δ hδ y => ?_, fun u hu y => ?_⟩
    · have hδ' : δ ∈ (DefiniteUnitaryGroup.jG cx.B cx.C).range := by
        rw [DefiniteUnitaryGroup.range_jG_eq_rationalPoints]; exact hδ
      obtain ⟨γ, rfl⟩ := hδ'
      refine left_core ι wx.ξ hA hM hA2 hM2 _ (wx.lw.ρ γ) (weightComparisonMatrix_intertwines wx γ) F y fun i k => ?_
      have := congrFun ((UnitaryFormsExistence.equivariant_and_smooth_of_mem_SFa wx.lw (x.2.1.1 (hπ (Pi.single i 1)))).1 γ y) k
      exact this
    · have huK : u ∈ cx.F.K := hu.1
      set c0 := ∏ w ∈ Q, η w ((cx.G ha htors).D.p w u⁻¹) with hc0
      have e : c0 • (cx.G ha htors).τ wx.ξ u =
          (c0 • ρℓ cx.F cx.w cx.dd cx.r ι cx.X u) ⊗ₖ wx.ξ u := by
        rw [Matrix.smul_kronecker]; rfl
      show (c0 • (cx.G ha htors).τ wx.ξ u) *ᵥ f (y * u) = f y
      rw [e]
      have hQ : InverseComparisonMatrix ι cx.dd cx.X * (c0 • ρℓ cx.F cx.w cx.dd cx.r ι cx.X u).map ι =
          (ι c0 • (ρ0 cx.C cx.w cx.dd cx.r u⁻¹)ᵀ) * InverseComparisonMatrix ι cx.dd cx.X := by
        have : (c0 • ρℓ cx.F cx.w cx.dd cx.r ι cx.X u).map ι =
            ι c0 • (ρℓ cx.F cx.w cx.dd cx.r ι cx.X u).map ι := by
          ext p q; simp
        rw [this, Matrix.mul_smul, am_ρℓ huK, Matrix.smul_mul]
      refine level_core ι wx.ξ hA hM hA2 hM2 u _ _ hQ F y fun i k => ?_
      have h1 := congrFun (congrFun (hL u hu (Pi.single i 1)) y) k
      have hz : ρ0 cx.C cx.w cx.dd cx.r u⁻¹ *ᵥ Pi.single i 1 =
          ∑ i', ρ0 cx.C cx.w cx.dd cx.r u⁻¹ i' i • (Pi.single i' 1 : TensorMultiIndex cx.dd → ℂ) := by
        ext b; simp [Finset.sum_apply, Pi.single_apply]
      rw [hz, map_sum, ← hc0] at h1
      have h2 : ∀ G : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ, (DefiniteUnitaryGroup.act UnitaryBaseChange.t1 u G) y k = G (y * u) k := fun G => by
        simp [DefiniteUnitaryGroup.act]
      refine h1.trans ?_
      have h3 : ∀ (G : TensorMultiIndex cx.dd → DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ) (g) (k'),
          (∑ x, G x) g k' = ∑ x, G x g k' := fun G g k' =>
        (congrFun (Finset.sum_apply g _ G) k').trans (Finset.sum_apply k' _ _)
      simp only [Pi.smul_apply, smul_eq_mul, h2, map_smul, Matrix.smul_apply, Matrix.transpose_apply,
        mul_assoc, F, Fi]
      refine (congrArg (ι c0 * ·) (h3 _ _ _)).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => rfl
  exact (Submodule.ne_bot_iff _).2 ⟨f, ⟨fV, fS⟩, f0⟩
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
section top
variable {K : Fld} [NumberField K] {a : ℕ} {v : HeightOneSpectrum (𝓞 K)}

theorem v_le_of_norm {x : Fv v} {m : ℕ} (h : ‖x‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m) :
    Valued.v x ≤ WithZero.exp (-(m : ℤ)) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v x = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
  rw [SymplecticTransfer.norm_of_val v hk, inv_pow, ← zpow_natCast, ← zpow_neg] at h
  rw [hk, WithZero.exp_le_exp]
  exact (zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)).1 h

theorem principalCongruenceGL_le (m : ℕ) : SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin a) m ≤ PrincipalCongruenceSubgroup₅ v a m := fun g hg => by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hg
  exact Subgroup.subset_closure ⟨by rw [maximalCompact_eq₂]; exact h1, fun i j => v_le_of_norm (h2 i j)⟩

theorem isOpen_of_principalCongruence_le {J : Subgroup (Gv v a)} {m : ℕ} (h : PrincipalCongruenceSubgroup₅ v a m ≤ J) : IsOpen (J : Set (Gv v a)) :=
  Subgroup.isOpen_mono ((principalCongruenceGL_le m).trans h) (SymplecticTransfer.principalCongruenceSubgroupGL_open m)
end top

variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
  {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)} (cx : Cx l a K ι T π')

theorem fp_eq {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) :
    fp cx.F cx.hG w = DefiniteUnitaryGroup.splitPlaceProjection cx.C (cx.F.ψ w (cx.hG w h).1) := by
  unfold fp; rw [dif_pos h]

theorem fp_cont {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) : Continuous (fp cx.F cx.hG w) := by
  rw [fp_eq cx h]; exact cx.H.continuous_splitMatrixComponent _

def LevelAtAuxiliaryPlace {w : Pl K} (J : Subgroup (Gv w a)) : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) :=
  (cx.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C w) ⊓ J.comap (fp cx.F cx.hG w)

def IsCharacterOn₃ {w : Pl K} (J : Subgroup (Gv w a)) (η : Gv w a → Ql l) : Prop :=
  η 1 = 1 ∧ ∀ x ∈ J, ∀ y ∈ J, η (x * y) = η x * η y

def chi {w : Pl K} {J : Subgroup (Gv w a)} {η : Gv w a → Ql l} (h : IsCharacterOn₃ J η) : LevelAtAuxiliaryPlace cx J →* Mat 1 ℂ where
  toFun k := ι (η (fp cx.F cx.hG w k)) • 1
  map_one' := by simp [h.1]
  map_mul' x y := by
    rw [Subgroup.coe_mul, map_mul, h.2 _ x.2.2 _ y.2.2, map_mul, smul_mul_smul_comm]; simp

theorem isCompact_JQ {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) {J : Subgroup (Gv w a)} {m : ℕ} (hm : PrincipalCongruenceSubgroup₅ w a m ≤ J) :
    IsCompact (LevelAtAuxiliaryPlace cx J : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)) := by
  have := cx.H.top
  have ho : IsOpen ((J.comap (fp cx.F cx.hG w) : Subgroup _) : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)) :=
    (isOpen_of_principalCongruence_le hm).preimage (fp_cont cx h)
  exact (cx.H.cptV w).inter_right (Subgroup.isClosed_of_isOpen _ ho)

theorem chi_open {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) {J : Subgroup (Gv w a)} {η : Gv w a → Ql l} (hη : IsCharacterOn₃ J η)
    {m : ℕ} (h1 : ∀ x ∈ PrincipalCongruenceSubgroup₅ w a m, η x = 1) :
    IsOpen {k : LevelAtAuxiliaryPlace cx J | chi cx hη k = 1} := by
  have := cx.H.top
  let N : Subgroup (LevelAtAuxiliaryPlace cx J) := ((PrincipalCongruenceSubgroup₅ w a m).comap (fp cx.F cx.hG w)).subgroupOf _
  have hN : IsOpen (N : Set (LevelAtAuxiliaryPlace cx J)) :=
    ((isOpen_of_principalCongruence_le le_rfl).preimage (fp_cont cx h)).preimage continuous_subtype_val
  refine Subgroup.isOpen_mono (H₂ := (chi cx hη).ker) (fun k hk => ?_) hN
  have : η (fp cx.F cx.hG w k) = 1 := h1 _ hk
  simp [MonoidHom.mem_ker, chi, this]
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
  {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)} {cx : Cx l a K ι T π'}

theorem compLoc (wx : WeightComparisonData cx) (x : GoodConstituents wx) {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) :
    ∃ φ : ((x.1.2).loc w).Y →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ), Function.Injective φ ∧
      (∀ y, φ y ∈ x.1.1) ∧ ∀ g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C w, ∀ y,
        φ (((x.1.2).loc w).π (fp cx.F cx.hG w g) y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 g (φ y) := by
  have hS := cx.hG w h
  obtain ⟨σ, ⟨hg, φ, φ0, h1, h2⟩, hL⟩ := x.2.2.1.split w hS.1 hS.2 (cx.F.ψ w hS.1)
  obtain ⟨e, he⟩ := (locU K a x.1.2 w).2 σ hL
  have hinj : Function.Injective φ := by
    rcases hg.2.2 (LinearMap.ker φ) (fun k y hy => by
      obtain ⟨b, hb, rfl⟩ := DefiniteUnitaryGroup.exists_mem_Gv_iw_eq cx.H hS.2 (cx.F.ψ w hS.1) k
      rw [LinearMap.mem_ker, h2 b hb, LinearMap.mem_ker.1 hy, map_zero]) with e' | e'
    · exact LinearMap.ker_eq_bot.1 e'
    · exact absurd (LinearMap.ker_eq_top.1 e') φ0
  refine ⟨φ ∘ₗ e.symm.toLinearMap, hinj.comp e.symm.injective, fun y => h1 _, fun g hg y => ?_⟩
  have e1 : e.symm (((x.1.2).loc w).π (fp cx.F cx.hG w g) y) =
      σ.π (DefiniteUnitaryGroup.splitPlaceProjection cx.C (cx.F.ψ w hS.1) g) (e.symm y) := by
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, fp_eq cx h]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [e1, h2 g hg]

theorem exists_type_map_auxiliaryPlace (wx : WeightComparisonData cx) (x : GoodConstituents wx) {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) {J : Subgroup (Gv w a)}
    {η : Gv w a → Ql l} (hη : IsCharacterOn₃ J η) (hI : Iso ((x.1.2).loc w).π J (fun g => ι (η g)) ≠ ⊥) :
    ∃ j : (Fin 1 → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ x.1.1) ∧
      ∀ k : LevelAtAuxiliaryPlace cx J, ∀ y, j (chi cx hη k *ᵥ y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 (k : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) (j y) := by
  obtain ⟨y0, hy0, y00⟩ := (Submodule.ne_bot_iff _).1 hI
  have hy : ∀ u ∈ J, ((x.1.2).loc w).π u y0 = ι (η u) • y0 := fun u hu => by
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hy0 u) hu
    simpa [sub_eq_zero] using this
  obtain ⟨φ, inj, hπ, he⟩ := compLoc wx x h
  refine ⟨(φ ∘ₗ LinearMap.toSpanSingleton ℂ _ y0) ∘ₗ LinearMap.proj 0, fun e => ?_, fun y => hπ _,
    fun k y => ?_⟩
  · have := LinearMap.congr_fun e (fun _ => 1)
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply, one_smul,
      LinearMap.zero_apply] at this
    exact y00 (inj (this.trans (map_zero φ).symm))
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply, map_smul]
    rw [← he _ k.2.1.2, hy _ k.2.2, map_smul]
    simp [chi, Matrix.smul_mulVec, smul_smul, mul_comm]

theorem mem_localLevel_of_mem_inf (ha : 0 < a) {w : Pl K} (hw : w ∈ cx.S) {g : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C}
    (hg : g ∈ cx.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C w) : g ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet cx.B a cx.C w := by
  refine ⟨hg.2, ?_⟩
  have nf := DefiniteUnitaryGroup.reducedNormStatement_holds a K cx.B ha cx.dat.central cx.dat.dim
  have h1 := (cx.F.O_div w hw _).1 ((cx.H.mem_K g).1 hg.1 w)
  have h2 := (cx.F.O_div w hw _).1 ((cx.H.mem_K g⁻¹).1 (cx.F.K.inv_mem hg.1) w)
  have h3 : DefiniteUnitaryGroup.reducedNorm₂ a (DefiniteUnitaryGroup.Ew K w) ((DefiniteUnitaryGroup.prG cx.C w g : DefiniteUnitaryGroup.LocalAlgebraAt cx.B w)) *
      DefiniteUnitaryGroup.reducedNorm₂ a (DefiniteUnitaryGroup.Ew K w) ((DefiniteUnitaryGroup.prG cx.C w g⁻¹ : DefiniteUnitaryGroup.LocalAlgebraAt cx.B w)) = 1 := by
    rw [← nf.mul, map_inv, Units.mul_inv, nf.one]
  have h4 := congrArg Valued.v h3
  rw [map_mul, map_one] at h4
  exact le_antisymm h1 (h4.symm.le.trans (mul_le_of_le_one_right' h2))

theorem exists_type_map_place (Jl : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (ha : 1 < a) (ho : Odd a) (un : UnitaryLift.Unr K) (wx : WeightComparisonData cx) (x : GoodConstituents wx) (t : T) :
    ∃ j : (Fin (cx.dd t) → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ x.1.1) ∧
      ∀ k : (cx.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C (cx.w t) : Subgroup _), ∀ y,
        j (cx.r t (DefiniteUnitaryGroup.prG cx.C (cx.w t) k) *ᵥ y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 (k : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) (j y) := by
  obtain ⟨σ', hL, hU⟩ := x.2.2.2.2 t
  have hw : cx.w t ∈ cx.S := (cx.wS _).2 ⟨t, .inl rfl⟩
  obtain ⟨j, inj, hπ, hj⟩ := typeOf Jl K cx.B a cx.C cx.S cx.A un ho ha cx.dat wx.lw x.1.1 x.2.1 (cx.w t) hw
    (π'.loc (cx.w t)) σ' (cx.sc t) hL hU (cx.dd t) (cx.r t) (cx.irr t) (cx.jl t)
  refine ⟨j, fun e => ?_, hπ, fun k y => hj k (mem_localLevel_of_mem_inf (by omega) hw k.2) y⟩
  have hd := (cx.irr t).2.1
  have : Nontrivial (Fin (cx.dd t) → ℂ) := by
    have : Nonempty (Fin (cx.dd t)) := ⟨⟨0, hd⟩⟩
    infer_instance
  obtain ⟨y, y0⟩ := exists_ne (0 : Fin (cx.dd t) → ℂ)
  exact y0 (inj ((LinearMap.congr_fun e y).trans (map_zero j).symm))

theorem exT {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} (hu : u ∈ cx.F.K) (t : T) :
    ∃ k ∈ cx.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C (cx.w t), DefiniteUnitaryGroup.prG cx.C (cx.w t) k = DefiniteUnitaryGroup.prG cx.C (cx.w t) u := by
  have hc : conjPlace K (cx.w t) ≠ cx.w t := (cx.dat.spl _ ((cx.wS _).2 ⟨t, .inl rfl⟩)).1
  obtain ⟨h1, h2, h3⟩ := localInclusion_spec cx.H (cx.w t) hc
  refine ⟨iot cx.H (cx.w t) hc (DefiniteUnitaryGroup.prG cx.C (cx.w t) u), ⟨(h3 _).2 ⟨(cx.H.mem_K u).1 hu _, ?_⟩, ?_⟩, h2 _⟩
  · rw [← map_inv]; exact (cx.H.mem_K u⁻¹).1 (cx.F.K.inv_mem hu) _
  · rw [← h1]; exact ⟨_, rfl⟩

theorem exQ {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) {J : Subgroup (Gv w a)}
    (hJ : J ≤ Kx w a) (hu : fp cx.F cx.hG w u ∈ J) :
    ∃ k ∈ LevelAtAuxiliaryPlace cx J, fp cx.F cx.hG w k = fp cx.F cx.hG w u ∧ DefiniteUnitaryGroup.prG cx.C w k = DefiniteUnitaryGroup.prG cx.C w u := by
  have e := localProjection_localInclusion₂ cx.H cx.hG w h (fp cx.F cx.hG w u)
  refine ⟨fi cx.H cx.hG w (fp cx.F cx.hG w u), ⟨⟨fi_mem_K_of_mem_Kx cx.H cx.hG h (hJ hu), localInclusion_mem_localGL cx.H cx.hG w h _⟩, ?_⟩,
    e, ?_⟩
  · show fp cx.F cx.hG w _ ∈ J
    rw [e]; exact hu
  · have : fp cx.F cx.hG w (fi cx.H cx.hG w (fp cx.F cx.hG w u) * u⁻¹) = 1 := by
      rw [map_mul, e, map_inv, mul_inv_cancel]
    have h2 := (fp_eq_one cx.hG h).1 this
    rw [map_mul, map_inv, mul_inv_eq_one] at h2
    exact h2
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
  {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)} (cx : Cx l a K ι T π')
  (J : ∀ w : Pl K, Subgroup (Gv w a)) (η : ∀ w : Pl K, Gv w a → Ql l)

def placeIndexOption (w : Pl K) : Option T := if h : ∃ t, cx.w t = w then some h.choose else none

theorem oT_w_eq_some (t : T) : placeIndexOption cx (cx.w t) = some t := by
  have h : ∃ t', cx.w t' = cx.w t := ⟨t, rfl⟩
  rw [placeIndexOption, dif_pos h]
  exact congrArg some (cx.wD _ _ (.inl h.choose_spec.symm))

theorem w_eq_of_oT_eq_some {w : Pl K} {t : T} (h : placeIndexOption cx w = some t) : cx.w t = w := by
  unfold placeIndexOption at h
  split_ifs at h with h'
  obtain rfl := Option.some.inj h
  exact h'.choose_spec

theorem oT_eq_none_of_forall_ne {w : Pl K} (h : ∀ t, cx.w t ≠ w) : placeIndexOption cx w = none := by
  rw [placeIndexOption, dif_neg]; rintro ⟨t, e⟩; exact h t e

def LevelAtPlace (w : Pl K) : Option T → Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)
  | some t => cx.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C (cx.w t)
  | none => LevelAtAuxiliaryPlace cx (J w)

def τo (w : Pl K) : ∀ o, LevelAtPlace cx J w o →* Mat (dO cx.dd o) ℂ
  | some t => ((cx.r t).comp (DefiniteUnitaryGroup.prG cx.C (cx.w t))).comp (Subgroup.subtype _)
  | none => if h : IsCharacterOn₃ (J w) (η w) then chi cx h else 1

def P1 (w : Pl K) (o : Option T) : Prop :=
  LevelAtPlace cx J w o ≤ cx.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C w ∧ IsCompact (LevelAtPlace cx J w o : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)) ∧
    IsOpen {k : LevelAtPlace cx J w o | τo cx J η w o k = 1}

def P2 {cx : Cx l a K ι T π'} (wx : WeightComparisonData cx) (x : GoodConstituents wx) (J : ∀ w : Pl K, Subgroup (Gv w a))
    (η : ∀ w : Pl K, Gv w a → Ql l) (w : Pl K) (o : Option T) : Prop :=
  ∃ j : (Fin (dO cx.dd o) → ℂ) →ₗ[ℂ] (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C → wx.lw.κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ x.1.1) ∧
    ∀ k : LevelAtPlace cx J w o, ∀ y, j (τo cx J η w o k *ᵥ y) = DefiniteUnitaryGroup.act UnitaryBaseChange.t1 (k : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) (j y)

theorem P1_some (t : T) : P1 cx J η (cx.w t) (some t) := by
  have := cx.H.top
  refine ⟨le_rfl, cx.H.cptV _, ?_⟩
  have := ((cx.irr t).1.preimage (cx.H.projectionContinuous₂ (cx.w t))).preimage
    (continuous_subtype_val (p := (· ∈ cx.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C (cx.w t))))
  exact this

theorem P1_none {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) (hη : IsCharacterOn₃ (J w) (η w)) {m : ℕ} (hm : PrincipalCongruenceSubgroup₅ w a m ≤ J w)
    (h1 : ∀ x ∈ PrincipalCongruenceSubgroup₅ w a m, η w x = 1) : P1 cx J η w none := by
  refine ⟨inf_le_left, isCompact_JQ cx h hm, ?_⟩
  have e : τo cx J η w none = chi cx hη := dif_pos hη
  simp only [e]
  exact chi_open cx h hη h1

variable {cx} (wx : WeightComparisonData cx) (x : GoodConstituents wx)
theorem P2_none {w : Pl K} (h : Gd (PolarisedDeformation.kp K) T w) (hη : IsCharacterOn₃ (J w) (η w))
    (hI : Iso ((x.1.2).loc w).π (J w) (fun g => ι (η w g)) ≠ ⊥) : P2 wx x J η w none := by
  have e : τo cx J η w none = chi cx hη := dif_pos hη
  obtain ⟨j, j0, hπ, hj⟩ := exists_type_map_auxiliaryPlace wx x h hη hI
  exact ⟨j, j0, hπ, fun k y => by rw [e]; exact hj k y⟩

theorem P2_some (Jl : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (ha : 1 < a) (ho : Odd a) (un : UnitaryLift.Unr K) (t : T) :
    P2 wx x J η (cx.w t) (some t) :=
  exists_type_map_place Jl ha ho un wx x t

theorem spherical_vector_away (hok : UnitaryDatumHypotheses cx) (Q : Finset (Pl K))
    (hSph : ∀ w, Gd (PolarisedDeformation.kp K) T w → (∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') → ((x.1.2).loc w).Sph)
    (w : Pl K) (h1 : w ∉ Q ∪ Finset.univ.image cx.w) (h2 : conjPlace K w ∉ Q ∪ Finset.univ.image cx.w) :
    DefiniteUnitaryGroup.HasNonzeroFixedVector UnitaryBaseChange.t1 x.1.1 (cx.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ cx.B cx.C w : Subgroup (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)) := by
  by_cases hc : conjPlace K w = w
  · exact x.2.2.2.1 w hc
  obtain ⟨-, -, hfd, -, -, -, -, hwt⟩ := hok
  obtain ⟨-, -, -, same, spl, -⟩ := dict K hfd
  have hS : w ∉ cx.S := fun hs => by
    obtain ⟨t, e | e⟩ := (cx.wS w).1 hs
    · exact h1 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, e.symm⟩))
    · refine h2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, ?_⟩))
      rw [e, cPl_cPl]
  have hov : ∀ t : T, Ov (cx.w t) t.1 := fun t => by
    obtain ⟨hP, e⟩ := hwt t
    exact (liesOver_iff_exists _ _).2 ⟨hP, e.symm⟩
  have hGd : Gd (PolarisedDeformation.kp K) T w := fun P o => ⟨fun P' hP' hs => hS ((cx.wS w).2
    ⟨⟨P', hP'⟩, (same (cx.w ⟨P', hP'⟩) w P' P (hov _) o).1 hs⟩), (spl w P o).2 hc⟩
  have hs := hSph w hGd fun w' hw' P P' o o' hs => by
    rcases (same w w' P P' o o').1 hs with rfl | e
    · exact h1 (Finset.mem_union_left _ hw')
    · exact h2 (Finset.mem_union_left _ (e ▸ hw'))
  obtain ⟨y, y0, hy⟩ := hs
  obtain ⟨φ, inj, hπ, he⟩ := compLoc wx x hGd
  refine ⟨φ y, hπ y, fun e => y0 (inj (e.trans (map_zero φ).symm)), fun k hk => ?_⟩
  rw [← he k hk.2, hy _ (by rw [← maximalCompact_eq₂]; exact localProjection_mem_maximalCompact cx.H cx.hG hGd hk.1)]
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
  {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)} (cx : Cx l a K ι T π')
  (J : ∀ w : Pl K, Subgroup (Gv w a)) (η : ∀ w : Pl K, Gv w a → Ql l)

def HasSameComponents₂ (Q : Finset (Pl K)) (u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) (w : Pl K) : ∀ o, LevelAtPlace cx J w o → Prop
  | some t, k => DefiniteUnitaryGroup.prG cx.C (cx.w t) (k : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) = DefiniteUnitaryGroup.prG cx.C (cx.w t) u
  | none, k => w ∈ Q → fp cx.F cx.hG w (k : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) = fp cx.F cx.hG w u ∧
      DefiniteUnitaryGroup.prG cx.C w (k : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) = DefiniteUnitaryGroup.prG cx.C w u

theorem exK {Q : Finset (Pl K)} {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} (hu : u ∈ cx.F.K)
    (hQ : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T w ∧ J w ≤ Kx w a ∧ fp cx.F cx.hG w u ∈ J w) (w : Pl K) (o : Option T) :
    ∃ k, HasSameComponents₂ cx J Q u w o k := by
  cases o with
  | none =>
    by_cases hw : w ∈ Q
    · obtain ⟨h1, h2, h3⟩ := hQ w hw
      obtain ⟨k, hk, e1, e2⟩ := exQ h1 h2 h3
      exact ⟨⟨k, hk⟩, fun _ => ⟨e1, e2⟩⟩
    · exact ⟨1, fun h => absurd h hw⟩
  | some t =>
    obtain ⟨k, hk, e⟩ := exT hu t
    exact ⟨⟨k, hk⟩, e⟩

variable {cx J}
theorem entryK {Q : Finset (Pl K)} {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} (hd : Disjoint Q (Finset.univ.image cx.w))
    (hW : Function.Injective cx.w) (hn : ∀ w ∈ Q, placeIndexOption cx w = none) (hM : ∀ w ∈ Q, IsCharacterOn₃ (J w) (η w))
    (kc : ∀ w o, LevelAtPlace cx J w o) (hkc : ∀ w o, HasSameComponents₂ cx J Q u w o (kc w o)) (p q : TensorMultiIndex cx.dd) :
    ∏ w : ↥(Q ∪ Finset.univ.image cx.w), τo cx J η w (placeIndexOption cx w) (kc w (placeIndexOption cx w))
        (optionCoordinate cx.dd p (placeIndexOption cx w)) (optionCoordinate cx.dd q (placeIndexOption cx w)) =
      (∏ w ∈ Q, ι (η w (fp cx.F cx.hG w u))) * ρ0 cx.C cx.w cx.dd cx.r u p q := by
  refine (prod_eq_prod_mul_prod_of_disjoint_union rfl hd hW (oT_w_eq_some cx) hn
    (fun w o => τo cx J η w o (kc w o) (optionCoordinate cx.dd p o) (optionCoordinate cx.dd q o))
    (fun w => ι (η w (fp cx.F cx.hG w u)))
    (fun t => cx.r t (DefiniteUnitaryGroup.prG cx.C (cx.w t) u) (p t) (q t)) (fun w hw => ?_) (fun t => ?_)).trans ?_
  · have e : τo cx J η w none = chi cx (hM w hw) := dif_pos (hM w hw)
    have h := (hkc w none hw).1
    show (τo cx J η w none (kc w none)) (optionCoordinate cx.dd p none) (optionCoordinate cx.dd q none) = _
    rw [e]
    show (ι (η w (fp cx.F cx.hG w (kc w none : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C))) • (1 : Mat 1 ℂ)) (0 : Fin 1) (0 : Fin 1) = _
    rw [h]; simp
  · have h : DefiniteUnitaryGroup.prG cx.C (cx.w t) (kc (cx.w t) (some t) : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) = _ := hkc (cx.w t) (some t)
    show cx.r t (DefiniteUnitaryGroup.prG cx.C (cx.w t) (kc (cx.w t) (some t) : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C)) (p t) (q t) = _
    rw [h]
  · congr 1

theorem mvK {Q : Finset (Pl K)} {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} (hd : Disjoint Q (Finset.univ.image cx.w))
    (hW : Function.Injective cx.w) (hn : ∀ w ∈ Q, placeIndexOption cx w = none) (hM : ∀ w ∈ Q, IsCharacterOn₃ (J w) (η w))
    (kc : ∀ w o, LevelAtPlace cx J w o) (hkc : ∀ w o, HasSameComponents₂ cx J Q u w o (kc w o))
    (e : TensorMultiIndex cx.dd ≃ ∀ w : ↥(Q ∪ Finset.univ.image cx.w), Fin (dO cx.dd (placeIndexOption cx w)))
    (he : ∀ i, e i = eO cx.dd _ (placeIndexOption cx) i) (y : TensorMultiIndex cx.dd → ℂ) :
    (Matrix.of fun p q => ∏ w : ↥(Q ∪ Finset.univ.image cx.w), τo cx J η w (placeIndexOption cx w) (kc w (placeIndexOption cx w)) (p w) (q w))
        *ᵥ ((ρ0 cx.C cx.w cx.dd cx.r u⁻¹ *ᵥ y) ∘ e.symm) =
      (∏ w ∈ Q, ι (η w (fp cx.F cx.hG w u))) • (y ∘ e.symm) := by
  have h := mulVec_bij e (Matrix.of fun p q => ∏ w : ↥(Q ∪ Finset.univ.image cx.w),
      τo cx J η w (placeIndexOption cx w) (kc w (placeIndexOption cx w)) (p w) (q w))
    ((∏ w ∈ Q, ι (η w (fp cx.F cx.hG w u))) • ρ0 cx.C cx.w cx.dd cx.r u) (fun p q => by
      rw [he, he, Matrix.smul_apply, smul_eq_mul, ← entryK η hd hW hn hM kc hkc p q]; rfl)
    (ρ0 cx.C cx.w cx.dd cx.r u⁻¹ *ᵥ y)
  have h2 : ((∏ w ∈ Q, ι (η w (fp cx.F cx.hG w u))) • ρ0 cx.C cx.w cx.dd cx.r u) *ᵥ
      (ρ0 cx.C cx.w cx.dd cx.r u⁻¹ *ᵥ y) = (∏ w ∈ Q, ι (η w (fp cx.F cx.hG w u))) • y := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  rw [h2] at h
  funext b
  have := congrFun h (e.symm b)
  simp only [Equiv.apply_symm_apply] at this
  exact this
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise Kronecker
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped DefiniteUnitaryGroup UnitaryBaseChange
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] [IsCMField K] {ι : Ql l ≃+* ℂ}
  {T : Finset (Ideal Zb)} {π' : Cusp K (Fin a)} {cx : Cx l a K ι T π'}

theorem cc_one {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l} {Q : Finset (Pl K)}
    {u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C} (hM : ∀ w ∈ Q, IsCharacterOn₃ (J w) (η w)) (hJ : ∀ w ∈ Q, fp cx.F cx.hG w u ∈ J w) :
    ι (∏ w ∈ Q, η w (fp cx.F cx.hG w u⁻¹)) * ∏ w ∈ Q, ι (η w (fp cx.F cx.hG w u)) = 1 := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w hw => ?_
  have h1 : fp cx.F cx.hG w u⁻¹ ∈ J w := by rw [map_inv]; exact (J w).inv_mem (hJ w hw)
  rw [← map_mul, ← (hM w hw).2 _ h1 _ (hJ w hw), ← map_mul, inv_mul_cancel, map_one, (hM w hw).1, map_one]

theorem noConj (hQg : ∀ w ∈ (Q : Finset (Pl K)), Gd (PolarisedDeformation.kp K) T w)
    (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w') :
    ∀ w ∈ Q ∪ Finset.univ.image cx.w, ∀ w' ∈ Q ∪ Finset.univ.image cx.w, w' = conjPlace K w → w' = w := by
  intro w hw w' hw' e
  rcases Finset.mem_union.1 hw with hq | hi <;> rcases Finset.mem_union.1 hw' with hq' | hi'
  · by_contra hne
    exact (cx.hA w w' (hQg w hq) (hQg w' hq') (hap w hq w' hq' (Ne.symm hne))).2 e
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi'
    exact absurd e (cx.place_ne_of_good t (hQg w hq)).2
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
    refine absurd ?_ (cx.place_ne_of_good t (hQg w' hq')).2
    rw [e, cPl_cPl]
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hi'
    rw [cx.wD t t' (.inr e)]

theorem globP (Jl : SimpleTraceFormula.LocalJacquetLanglandsTransfer) : UnitaryDatumGlobal := by
  intro l a _ K _ _ ι T π' cx ha htors wx hok x Q J η hadm hIso hSph
  have hok' := hok
  obtain ⟨hodd, h1a, hfd, -, -, -, -, -⟩ := hok
  have un := (dict K hfd).1
  have hQg : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T w := fun w hw => (hadm.1 w hw).1
  have hM : ∀ w ∈ Q, IsCharacterOn₃ (J w) (η w) := fun w hw => ⟨(hadm.1 w hw).2.2.1, (hadm.1 w hw).2.2.2.1⟩
  have hW : Function.Injective cx.w := fun t t' e => cx.wD t t' (.inl e.symm)
  have hd : Disjoint Q (Finset.univ.image cx.w) := Finset.disjoint_left.2 fun w hw hi => by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
    exact (cx.place_ne_of_good t (hQg _ hw)).1 rfl
  have hn : ∀ w ∈ Q, placeIndexOption cx w = none := fun w hw => oT_eq_none_of_forall_ne cx fun t => (cx.place_ne_of_good t (hQg w hw)).1
  have p1 : ∀ w ∈ Q ∪ Finset.univ.image cx.w, P1 cx J η w (placeIndexOption cx w) := fun w hw => by
    rcases Finset.mem_union.1 hw with hq | hi
    · obtain ⟨m, hm, h1⟩ := (hadm.1 w hq).2.2.2.2
      rw [hn w hq]; exact P1_none cx J η (hQg w hq) (hM w hq) hm h1
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
      rw [oT_w_eq_some]; exact P1_some cx J η t
  have p2 : ∀ w ∈ Q ∪ Finset.univ.image cx.w, P2 wx x J η w (placeIndexOption cx w) := fun w hw => by
    rcases Finset.mem_union.1 hw with hq | hi
    · rw [hn w hq]; exact P2_none J η wx x (hQg w hq) (hM w hq) (hIso w hq)
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
      rw [oT_w_eq_some]; exact P2_some J η wx x Jl h1a hodd un t
  obtain ⟨j, j0, jπ, jK⟩ := globT2 K cx.B a cx.C cx.S cx.A un hodd h1a cx.dat cx.F cx.H wx.lw x.1.1 x.2.1
    (Q ∪ Finset.univ.image cx.w) (noConj hQg hadm.2) (fun w => LevelAtPlace cx J w (placeIndexOption cx w))
    (fun w => dO cx.dd (placeIndexOption cx w)) (fun w => τo cx J η w (placeIndexOption cx w)) p1 p2 (spherical_vector_away wx x hok' Q hSph)
  let e := Equiv.ofBijective (eO cx.dd (Q ∪ Finset.univ.image cx.w) (placeIndexOption cx))
    (eO_bijective (W := cx.w) (fun t => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
      (oT_w_eq_some cx) (fun _ _ h => w_eq_of_oT_eq_some cx h))
  refine asm ha htors wx x Q J η (j ∘ₗ (LinearEquiv.funCongrLeft ℂ ℂ e.symm).toLinearMap) (fun h0 => j0 ?_)
    (fun y => jπ _) fun (u : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) hu y => ?_
  · refine LinearMap.ext fun z => ?_
    have := LinearMap.congr_fun h0 (z ∘ e)
    have hz : (LinearEquiv.funCongrLeft ℂ ℂ e.symm).toLinearMap (z ∘ e) = z := by
      funext b
      show z (e (e.symm b)) = z b
      rw [e.apply_symm_apply]
    exact (congrArg j hz).symm.trans this
  · have huK : u ∈ cx.F.K := hu.1
    have hJ : ∀ w ∈ Q, fp cx.F cx.hG w u ∈ J w := fun w hw =>
      (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hu.2 w) hw)
    choose kc hkc using exK cx J huK (fun w hw => ⟨hQg w hw, (hadm.1 w hw).2.1, hJ w hw⟩)
    have hk : ∀ w : ↥(Q ∪ Finset.univ.image cx.w), DefiniteUnitaryGroup.prG cx.C w.1 (kc w (placeIndexOption cx w) : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) =
        DefiniteUnitaryGroup.prG cx.C w.1 u := by
      rintro ⟨w, hw⟩
      rcases Finset.mem_union.1 hw with hq | hi
      · have : ∀ o, placeIndexOption cx w = o → DefiniteUnitaryGroup.prG cx.C w (kc w o : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) = DefiniteUnitaryGroup.prG cx.C w u := by
          intro o e'
          obtain rfl := e'.symm.trans (hn w hq)
          exact (hkc w none hq).2
        exact this _ rfl
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
        have : ∀ o, placeIndexOption cx (cx.w t) = o →
            DefiniteUnitaryGroup.prG cx.C (cx.w t) (kc (cx.w t) o : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ cx.B cx.C) = DefiniteUnitaryGroup.prG cx.C (cx.w t) u := by
          intro o e'
          obtain rfl := e'.symm.trans (oT_w_eq_some cx t)
          exact hkc _ (some t)
        exact this _ rfl
    have h1 := jK u huK (fun w => kc w (placeIndexOption cx w)) hk ((ρ0 cx.C cx.w cx.dd cx.r u⁻¹ *ᵥ y) ∘ e.symm)
    have h2 := mvK η hd hW hn hM kc hkc e (fun _ => rfl) y
    have h3 := (congrArg j h2).symm.trans h1
    rw [map_smul] at h3
    have hc := cc_one (ι := ι) hM hJ
    show j (y ∘ e.symm) = ι (∏ w ∈ Q, η w (fp cx.F cx.hG w u⁻¹)) •
      DefiniteUnitaryGroup.act UnitaryBaseChange.t1 u (j ((ρ0 cx.C cx.w cx.dd cx.r u⁻¹ *ᵥ y) ∘ e.symm))
    have h4 : ι (∏ w ∈ Q, η w (fp cx.F cx.hG w u⁻¹)) • (∏ w ∈ Q, ι (η w (fp cx.F cx.hG w u))) •
        j (y ∘ e.symm) = j (y ∘ e.symm) := by rw [smul_smul, hc, one_smul]
    exact h4.symm.trans (congrArg (ι (∏ w ∈ Q, η w (fp cx.F cx.hG w u⁻¹)) • ·) h3)
end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
