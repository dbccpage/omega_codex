import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.Main
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.JacquetModules
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.CasselmanUnramified
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Det
open AutomorphicRepresentationsGL.GaloisRepresentationBasics SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
variable {n : ℕ} {x : Pt} (S : SupercuspidalCorrespondenceExists)
include S
theorem locP : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems :=
  have W := LocalCoefficients.wlf
  have ht := LocalCoefficients.ht S
  have z1 := LocalHarmonicAnalysis.zelevinskySegmentProducts_of_localLanglandsGL W ht
  have z97 := LocalHarmonicAnalysis.zelevinskyGenericUnlinked_of_localLanglandsGL W ht
  have z93 := LocalHarmonicAnalysis.zelevinskySquareIntegrable_of_genericUnlinked W ht z1 z97
  ⟨ht, LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds, z1, z93, z97, bernsteinZelevinsky_cuspidal_support, casselmanUnramifiedClassification_of_zelevinsky W ht z1 z97 bernsteinZelevinsky_cuspidal_support, gk W ht z1 z93 z97, adm⟩
theorem rec_iso {ρ ρ' : Rp (GLv (Fin n) x.v)} (h : ρ.Good) (e : IsIsomorphicRep ρ ρ') : rec' x _ ρ = rec' x _ ρ' :=
  ((LocalCoefficients.recs S).1 x).iso _ _ (Equiv.refl _) ρ ρ' h (e.imp fun e he g y => he g y)
theorem par_eq {π : Cusp x.k (Fin n)} {ρ} (h : π.IsLoc x.v ρ) : π.par x = rec' x _ ρ :=
  (rec_iso S h.1 ((LocalCoefficients.locF_holds _ n π x.v).2.2.1 ρ h)).symm
theorem parOps : T.ParOps := fun n x π => by
  obtain ⟨a1, -, -, a4, a5, -, a7, -⟩ := LocalCoefficients.locF_holds _ n π x.v
  have R := (LocalCoefficients.recs S).1 x
  have tw : ∀ t : ℝ, rec' x _ ((π.loc x.v).tw t) = SymmetricPowerDeduction.Loc.shift t (π.par x) := fun t =>
    ((recX LocalCoefficients.wlf (locP S) x).1 _ _ t a1.1).2.trans (tensor_normCharacter_eq_shift _ t)
  refine ⟨?_, fun χ => ?_, fun t => (par_eq S (a5 t)).trans (tw t), ?_, (R.dim _ _ a1.1).trans (Fintype.card_fin n),
    (locP S).cas x _ _ a1.1, fun y s σ π' e hσ c => ?_⟩
  · let ρ : Rp (GLv (Fin n) x.v) := ⟨(π.loc x.v).Y,
      { toFun := fun g => (π.loc x.v).π (SymplecticTransfer.starGL g)
        map_one' := by rw [show SymplecticTransfer.starGL (1 : GLv (Fin n) x.v) = 1 from Units.ext (by
          simp only [SymplecticTransfer.starGL, inv_one, Units.val_one, transpose_one]
          exact submatrix_one_equiv Fin.revPerm), map_one]
        map_mul' := fun g h => by
          rw [← map_mul]; congr 1; refine Units.ext ?_
          simp only [SymplecticTransfer.starGL, _root_.mul_inv_rev, Units.val_mul, transpose_mul]
          exact (submatrix_mul_equiv _ _ Fin.rev Fin.revPerm Fin.rev).symm }⟩
    have h := a7 ρ ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
    rw [par_eq S h]
    exact R.dual _ _ _ a1.1 h.1 ((locP S).gk x n _ ρ a1.1 ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩)
  · rw [par_eq S (a4 χ)]
    exact R.tw _ _ _ a1.1 (((LocalCoefficients.habs _).2 χ).2 x.v).1
  · rw [← tw]; push_cast; rfl
  · obtain ⟨f, f1, f2, f3⟩ := LocalCoefficients.locConj _ _ σ n π π' x.v y.v c fun a => by
      rw [← x.ov, ← y.ov, e]; exact under_tr σ hσ a
    rw [par_eq S f3]
    exact (LocalCoefficients.recs S).2 x y s f e f1.continuous (fun a => ⟨σ a, hσ a, f2 a⟩)
      (fun b => ⟨σ.symm b, by rw [← hσ]; simp⟩) _ _ (LocalCoefficients.locF_holds _ n π' y.v).1.1
lemma parT_eq_shift_par (π : FC n) (P hP) : π.normalizedTwistParameter P hP = SymmetricPowerDeduction.Loc.shift ((1 - (n : ℝ)) / 2) (π.par P hP) :=
  (parOps S n (π.pt P hP) π.π).2.2.2.1
theorem ae_unr (π : FC n) : ForAlmostAllPrimes₂ fun P => ∀ hP, (π.loc P hP).Sph ∧ Unr (π.normalizedTwistParameter P hP) := by
  refine ae_mono (cof_ae π.fd (q := fun v => ∀ ρ, π.π.IsLoc v ρ → ρ.Sph) (LocalHarmonicAnalysis.flathAll _ n π.π).unr)
    fun P _ h hP => ?_
  have := h hP _ (LocalCoefficients.locF_holds _ n π.π _).1
  exact ⟨this, parT_eq_shift_par S π P hP ▸ (unr_shift _).2 ((parOps S n (π.pt P hP) π.π).2.2.2.2.2.1.1 this)⟩
theorem par_eq_of_cuspIso {π π' : Cusp x.k (Fin n)} (h : CuspRepIso π π') : π'.par x = π.par x := by
  obtain ⟨e, he⟩ := h
  refine par_eq S ?_
  obtain ⟨g, j, j0, j1, j2⟩ := (LocalCoefficients.locF_holds _ n π x.v).1
  refine ⟨g, π'.1.subtype ∘ₗ e.toLinearMap ∘ₗ j.codRestrict π.1 j1, fun z => j0 (LinearMap.ext fun y => ?_),
    fun y => (e _).2, fun g y => he _ ⟨_, j1 y⟩ ⟨_, j1 _⟩ (j2 g y)⟩
  have : e ⟨j y, j1 y⟩ = 0 := Subtype.ext (LinearMap.congr_fun z y)
  exact congrArg Subtype.val ((map_eq_zero_iff e e.injective).1 this)
omit S in
theorem transpose_semisimple {E I : Type} [Field E] {A : I → Mat n E}
    (h : ∀ V : Submodule E (Fin n → E), (∀ i, ∀ v ∈ V, A i *ᵥ v ∈ V) → ∃ V', (∀ i, ∀ v ∈ V', A i *ᵥ v ∈ V') ∧ IsCompl V V')
    (U : Submodule E (Fin n → E)) (hU : ∀ i, ∀ v ∈ U, (A i)ᵀ *ᵥ v ∈ U) :
    ∃ U', (∀ i, ∀ v ∈ U', (A i)ᵀ *ᵥ v ∈ U') ∧ IsCompl U U' := by
  let B : LinearMap.BilinForm E (Fin n → E) := Matrix.toBilin' 1
  have e : ∀ a b, B a b = a ⬝ᵥ b := fun a b => by simp [B, Matrix.toBilin'_apply']
  have nd : B.Nondegenerate := Matrix.Nondegenerate.toBilin' (Matrix.nondegenerate_of_det_ne_zero (by simp))
  have rf : B.IsRefl := fun a b h => by rwa [e, dotProduct_comm, ← e]
  have m : ∀ (V : Submodule E (Fin n → E)) v, v ∈ B.orthogonal V ↔ ∀ u ∈ V, u ⬝ᵥ v = 0 := fun V v => by
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.IsOrtho, e]
  obtain ⟨W, w1, w2⟩ := h (B.orthogonal U) fun i v hv => (m _ _).2 fun u hu => by
    rw [dotProduct_mulVec, ← mulVec_transpose]; exact (m _ _).1 hv _ (hU i u hu)
  refine ⟨B.orthogonal W, fun i v hv => (m _ _).2 fun u hu => ?_, Submodule.disjoint_def.2 fun v a b => ?_, ?_⟩
  · rw [dotProduct_mulVec, vecMul_transpose]; exact (m _ _).1 hv _ (w1 i u hu)
  · refine dotProduct_eq_zero_iff.1 fun u => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (w2.sup_eq_top.ge (Submodule.mem_top : u ∈ ⊤))
    rw [dotProduct_add, (m _ _).1 hy v a, dotProduct_comm, (m _ _).1 b z hz, add_zero]
  · rw [codisjoint_iff, ← LinearMap.BilinForm.orthogonal_orthogonal nd rf (U ⊔ _)]
    refine eq_top_iff.2 fun v _ => (m _ _).2 fun u hu => ?_
    have : u ∈ B.orthogonal U ⊓ W := ⟨B.orthogonal_le le_sup_left hu, by
      rw [← LinearMap.BilinForm.orthogonal_orthogonal nd rf W]; exact B.orthogonal_le le_sup_right hu⟩
    rw [w2.inf_eq_bot.le this, zero_dotProduct]
end LocalCoefficients.Det
