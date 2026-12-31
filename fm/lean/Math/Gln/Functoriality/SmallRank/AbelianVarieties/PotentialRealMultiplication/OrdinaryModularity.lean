import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialRealMultiplication.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.DualComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.RankTwoSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.DualImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularityLemmas
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full md du)
open AbelianSurfaceModularity AbelianSurfaceModularity.LatticeRepresentationDictionary
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.FullOrdinaryModularity
variable {l : ℕ} [Fact l.Prime]

theorem mwK (up' : RamanujanSelberg.Up) {k : Fld} [NumberField k] (ι : Ql l ≃+* ℂ) {s : Rep 2 ℤ_[l]} (hs : IsHom (Gal k) s)
    (m : U.IsAttachedToWeightZeroForm k ι (du s)) : Mod 1 ι k (up s) := by
  obtain ⟨π, w, B, h⟩ := m
  obtain ⟨f, n, hf, -⟩ := up' k ⟨⟨2, π⟩, two_pos, w.1⟩
  refine ⟨⟨1, fun _ => f, fun _ => 0⟩, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, n], B, fun P hP o φ hφ => ?_⟩
  obtain ⟨⟨hP', sp⟩, -, fr⟩ := h P hP o
  have e := fr φ hφ
  have cp : (gen (du s) φ⁻¹).val.charpoly = (up s φ).val.charpoly := by
    rw [gen_inv hs (inv_mem hφ.1), inv_inv, Matrix.charpoly_transpose]
  rw [cp] at e
  refine ⟨RamanujanSelberg.satR π (TotallyRealModularity.pl k P hP), ⟨fun _ => RamanujanSelberg.satR π (TotallyRealModularity.pl k P hP), fun _ => hf _ sp, by simp⟩, ?_⟩
  show _ = ((up s φ).val.charpoly.map ι.toRingHom).roots
  rw [e, TotallyRealModularity.hp2]
  have : (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt k P hP).v)).map (fun α : ℂ => X - C (((√(GaloisComparison.qq k P) : ℝ) : ℂ) * α)) =
      ((AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt k P hP).v)).map fun α : ℂ => ((√(GaloisComparison.qq k P) : ℝ) : ℂ) * α).map fun x => X - C x := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  simp [EllipticTateModule.normOfPlaceUnder, GaloisComparison.qq]
  rfl

variable {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {s : Rep 2 ℤ_[l]}

theorem rpM (h : TotallyRealModularity.LatticeSystemMember k M a B lam s) : IsContinuousFinitelyRamified k (up s) := by
  refine ⟨fun x hx y hy => ?_, ?_, insert l B, fun P hP off g hg => ?_⟩
  · show Matrix.GeneralLinearGroup.map (zq l) (s (x * y)) = _
    rw [h.hom x hx y hy, map_mul]; rfl
  · exact (continuous_id.matrix_map RankTwoSystemDeterminantField.zc).comp_continuousOn h.cont
  · have ho : Off B P := fun p h h' => off p (by simp [h]) h'
    show Matrix.GeneralLinearGroup.map (zq l) (s g) = 1
    rw [(h.frob P hP ho (off l (by simp) Fact.out)).1 g hg, map_one]

theorem wtM [NumberField k] (hC : IsIntegralPureCoefficients k M a (fun P => normOfPlaceUnder k P) B) (h : TotallyRealModularity.LatticeSystemMember k M a B lam s) : IsPureOfWeight₅ 1 k (up s) := by
  refine ⟨insert l B, fun P hP off φ f z hz ι => ?_⟩
  have ho : Off B P := fun p h h' => off p (by simp [h]) h'
  have lP := off l (by simp) Fact.out
  have e1 := (h.frob P hP ho lP).2 φ f
  have e2 := TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob (inferInstance : FiniteDimensional ℚ k) hP lP f
  have r := (Polynomial.mem_roots'.1 hz).2
  rw [Polynomial.IsRoot, Matrix.charpoly_fin_two] at r
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, RankTwoSystemDeterminantField.tr_up, RankTwoSystemDeterminantField.det_up] at r
  have i := congrArg ι r
  rw [pow_one]
  refine hC.2.2 P hP ho ((ι : Ql l →+* ℂ).comp ((algebraMap ℚ_[l] (Ql l)).comp lam)) (ι z) ?_
  rw [h.det φ f.1, e2] at i
  simp only [RingHom.comp_apply, ← e1]
  simp at i ⊢
  exact i
end ModularityOverCMFields.FullOrdinaryModularity
namespace ModularityOverCMFields.S
open ModularityOverCMFields.FullOrdinaryModularity

theorem full_ordinary_modular_reduction (up' : RamanujanSelberg.Up) : OrdinaryFontaineMazurReduction := by
  rintro ⟨C1, f1⟩ ⟨C2, f2⟩ ⟨C3, f3⟩
  refine ⟨max (max C1 C2) C3, fun l _ k _ _ ι s hC sp rp _ dt od fl => ?_⟩
  have c1 : C1 < l := by omega
  have c2 : C2 < l := by omega
  have c3 : C3 < l := by omega
  have fd : FiniteDimensional ℚ k := inferInstance
  have hs := hom_of rp.hom
  have rk := rep rp.hom rp.cont
  obtain ⟨B, hB⟩ := rp.fin
  have dd : ∀ g ∈ Gal k, eps l g * (gen (du s) g).val.det = 1 := fun g hg => det_res dt hg
  have res : TotallyRealModularity.IsBigResidualCyclotomicDet k (md s) := ⟨fz rp.hom rp.cont, fun g hg => det_modReduction_eq_cyclotomic dt hg, fun t ht => by
    obtain ⟨g, hg, e⟩ := fl t ht
    exact ⟨g, hg.1, e⟩⟩
  have du' : TotallyRealModularity.DualRed (Gal k) (du s) (md s) := dual_red
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k P (du s) := fun P hP hl =>
    f3 l k P (du s) c3 fd hP hl (sp P hP hl) (TotallyRealModularity.Se.rep_loc rk) (fun g hg => dd g hg.2) (tri le_rfl sp od hP hl)
  obtain ⟨q, gq, rq⟩ := f2 l k (du s) (md s) c2 fd (TotallyRealModularity.Pg.unramIn_of_SplC sp) rk res du' dd
  exact mwK up' ι hs (f1 l k ι (du s) (md s) q c1 sp ⟨rk, ⟨B, fun P hP o => unr (hB P hP o)⟩, dd, box,
    ModularityOverCMFields.ModelFieldAutomorphy.imG l k (md s) (du s) res du', gq, False.elim⟩ rq)

theorem gl2KOf : GL2KOf := by
  intro hD hMu hP ⟨C, hF⟩ hC k M _ _ a B c fam cf hinf
  have vk : ModularityOverCMFields.IsCMNumberField₃ k := ⟨inferInstance, inferInstance⟩
  by_cases dih : ∃ K, IsQuadraticExtensionFld k K ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → a P = 0
  · obtain ⟨K, hK, B', h0⟩ := dih
    obtain ⟨l, _, lam, s, -, -, -, m, -, hf⟩ := hinf 0
    obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
    refine ⟨l, inferInstance, s, ι, hf, Or.inl ?_⟩
    refine (hC l 2 k (up s) (rpM m) inferInstance).2 rfl k K (insert l (B ∪ B')) le_rfl hK fun P hP off nl φ f => ?_
    have e := (m.frob P hP (fun p h h' => off p (by simp [h]) h') (off l (by simp) Fact.out)).2 φ f
    rw [h0 P hP (fun p h h' => off p (by simp [h]) h') nl, map_zero] at e
    rw [RankTwoSystemDeterminantField.tr_up, show (s φ).val.trace = 0 from Subtype.ext e, map_zero]
  obtain ⟨b, hb⟩ := hD k M a B vk cf dih
  by_cases inf : ∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]) (ρ : Rep 2 ℤ_[l]), b < l ∧
      SplC l k ∧ Bdd B c l ∧ TotallyRealModularity.LatticeSystemMember k M a B lam ρ ∧ IsBorelResiduallyReducible k ρ
  · obtain ⟨B', Φ, μ, al⟩ := hMu k M a B c vk cf inf
    obtain ⟨l, _, lam, s, -, -, -, m, -, hf⟩ := hinf 0
    obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
    exact ⟨l, inferInstance, s, ι, hf, Or.inl (hP k M a B B' Φ μ l lam s vk cf al m)⟩
  push Not at inf
  obtain ⟨b', hb'⟩ := inf
  obtain ⟨l, _, lam, s, hl, sp, bd, m, od, hf⟩ := hinf (max (max b b') C)
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have l1 : b < l := by omega
  have l2 : b' < l := by omega
  have l3 : C < l := by omega
  refine ⟨l, inferInstance, s, ι, hf, Or.inr ?_⟩
  rcases hb l lam s l1 sp m with fl | bo
  · exact hF l k ι s l3 sp (rpM m) (wtM cf m) m.det od fl
  · exact absurd bo (hb' l inferInstance lam s l2 sp bd m)
end ModularityOverCMFields.S
