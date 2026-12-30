import Gln.Functoriality.SmallRank.Statements.CMFields.AbelianSurfaceModularity
import Gln.Functoriality.SmallRank.Statements.CMFields.AbelianSurfaceEndomorphism
import Gln.Functoriality.SmallRank.Assembly.CMFields.FontaineMazurFromComparison
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialRealMultiplication.Statements
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialRealMultiplication.OrdinaryDual
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialRealMultiplication.OrdinaryModularity
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialRealMultiplication.RealCoefficients
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialRealMultiplication.SurfaceModularity
import Gln.Functoriality.SmallRank.Assembly.AbelianSurfaces.RealEndomorphisms
import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.BigImageDichotomy
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.FormFromModel
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.Lemmas
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FlatRepresentations.RankTwoUnramified
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatReductionShapes
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.Assembly.AbelianSurfaces.GoodPrimes
section
open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj
noncomputable section
namespace ModularityOverCMFields.HomomorphismPreservesOrigin

theorem origin {A : Over (Spec (.of ℚ))} [GrpObj A] {u : A ⨯ AbelianSurfaceModularity.pt AbelianSurfaceModularity.Qbar ⟶ A} (hu : AbelianSurfaceModularityStatement.IsHom u) :
    prod.lift 1 (𝟙 _) ≫ u = (1 : AbelianSurfaceModularity.pt AbelianSurfaceModularity.Qbar ⟶ A) := by
  have h := hu (AbelianSurfaceModularity.pt AbelianSurfaceModularity.Qbar) (𝟙 _) 1 1
  rw [mul_one] at h
  exact left_eq_mul.mp h

end ModularityOverCMFields.HomomorphismPreservesOrigin

namespace ModularityOverCMFields.S

theorem abelianSurfaceModularity_of_surf : ModularityOverCMFields.PotentialRMSurfaceModularity → AbelianSurfaceModularityStatement.Main := by
  intro h A _ hA hE
  obtain ⟨u, b, hu, hn, hb, hs⟩ := hE
  exact h A hA ⟨u, b, hb, ModularityOverCMFields.HomomorphismPreservesOrigin.origin hu, hs, hn⟩

end ModularityOverCMFields.S

end
end
section
namespace ModularityOverCMFields
theorem surfOfVan (v : MiddleDegreeVanishing.Van) : PotentialRMSurfaceModularity ∧ AbelianSurfaceModularityStatement.Main ∧ DerivedPatching.CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM := by
  obtain ⟨h, g, s, -, u, w, -⟩ := DerivedPatching.lifting_local_global_galois_rep_all_hold v
  have f := S.surfOf (S.deltaOf (S.gl2KOf S.ordinaryFullOrReducible_holds S.muO S.membersPotentiallyAbelian_holds
    (S.full_ordinary_modular_reduction RamanujanSelberg.up (U.fontaineMazurCrystalline_of_lifting h g s u w) (U.genAutoOf (U.torElOf TotallyRealModularity.inertia_preserves_SL2_holds)) TotallyRealModularity.FontaineLaffaille.ordBox) AbelianSurfaceModularity.pac)
    AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.ordinaryDistinguishedPrimes_holds AbelianSurfaceModularity.ord AbelianSurfaceModularity.L.pa (AbelianSurfaceModularity.pord AbelianSurfaceModularity.endomorphismActionPieces_holds) AbelianSurfaceModularity.pac AbelianSurfaceModularity.modularSumInduction_holds) AbelianSurfaceModularity.i4T AbelianSurfaceModularity.ok2 AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.L.sys AbelianSurfaceModularity.L.nilpotentGivesRealProjector_holds
  exact ⟨f, S.abelianSurfaceModularity_of_surf f, DerivedPatching.sysOf' (U.fontaineMazur_of_lifting h g s u w).1⟩
end ModularityOverCMFields
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full md du)
open AbelianSurfaceModularity AbelianSurfaceModularity.LatticeRepresentationDictionary
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.FullOrdinaryCuspidalModularity
variable {l : ℕ} [Fact l.Prime]

theorem mwK (up' : RamanujanSelberg.Up) {k : Fld} [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ) {s : Rep 2 ℤ_[l]} (hs : IsHom (Gal k) s)
    (m : U.IsAttachedToWeightZeroForm k ι (du s)) : IsExactlyModularAt 0 1 ι k (up s) := by
  obtain ⟨π, w, B, h⟩ := m
  obtain ⟨f, n, hf, hi⟩ := up' k ⟨⟨2, π⟩, two_pos, w.1⟩
  have hI : ∀ τ : k →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {1 / 2, -1 / 2} := fun τ => by
    have := hi τ
    have e : π.inf τ = {1 / 2, -1 / 2} := ModularityOverCMFields.ModelFieldAutomorphy.inf_eq_half_of_complexParameter π w.2.1 τ
    exact e ▸ this
  refine ⟨⟨1, fun _ => f, fun _ => 0⟩, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, n], ⟨fun _ => {1 / 2, -1 / 2}, fun τ =>
    ⟨(TensorInfinitesimalCharacters.inf_iff (fun _ => rfl) _ _).2 ⟨fun _ => {1 / 2, -1 / 2}, fun _ => hI τ,
      (Fin.sum_univ_one (M := Multiset ℂ) fun _ => {1 / 2, -1 / 2}).symm⟩, ?_, fun z hz => ?_⟩⟩, B, fun P hP o φ hφ => ?_⟩
  · have a : (-(1 / 2) : ℂ) = -1 / 2 := by ring
    have b : (-(-1 / 2) : ℂ) = 1 / 2 := by ring
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, a, b]
    exact Multiset.pair_comm _ _
  · rcases (by simpa using hz : z = 1 / 2 ∨ z = -1 / 2) with rfl | rfl
    · exact ⟨0, by omega, by norm_num⟩
    · exact ⟨1, le_rfl, by norm_num⟩
  have o' : Off B P := o.elim id fun x => absurd x.1.1 Nat.not_prime_zero
  obtain ⟨⟨hP', sp⟩, -, fr⟩ := h P hP o'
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
end ModularityOverCMFields.FullOrdinaryCuspidalModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full md du)
open AbelianSurfaceModularity AbelianSurfaceModularity.LatticeRepresentationDictionary AbelianSurfaceModularity.BetaCaseModularity
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.FullOrdinaryCuspidalModularity
open ModularityOverCMFields.RealCoefficientsOfPiece
variable {l : ℕ} [Fact l.Prime] {S : Sys}

theorem potentiallyAbelian_modularCuspidal (hP : T.EndomorphismActionPieces) (hd : T.ORD) (hA : T.PAc) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (q : S.IsTraceZeroSquareRoot t b) {F : Fld} {c : G}
    (hct : S.a c t = -t) (hf : ∀ g ∈ Gal F, S.a g t = t) (nc : ∀ g ∈ Gal F, c * g * c⁻¹ ∈ Gal F) (so : S.Ord l)
    {β : ℤ_[l]} (hβ : β ^ 2 = b) {s s' : Rep 2 ℤ_[l]} (ps : S.IsEigenlatticeAction (Gal F) t β s) (ps' : S.IsEigenlatticeAction (Gal F) t (-β) s')
    (ι : Ql l ≃+* ℂ) (pa : PAb F (up s)) : S.MdC 0 := by
  obtain ⟨R, T, -⟩ := pieces_trace_and_induced hP h q hf hβ ps ps'
  have hβ' : (-β) ^ 2 = b := by rwa [neg_sq]
  have ps'' : S.IsEigenlatticeAction (Gal F) t (- -β) s := by rwa [neg_neg]
  obtain ⟨R', -, -⟩ := pieces_trace_and_induced hP h q hf hβ' ps' ps''
  have pa' := potentiallyAbelian_of_trace_eq_conj R.hom R'.hom nc (fun g hg => trace_piece_eq_trace_conj hP h q hct hf nc hβ ps ps' hg) pa
  exact ⟨l, _, ι, (Fact.out : l.Prime).ne_zero, BetaCaseExactModularity.modC_of_ordinary_potentiallyAbelian hd hA h so ι (potentiallyAbelian_of_charpoly_eq_mul (fun g hg => (T g hg).1) pa pa')⟩
end ModularityOverCMFields.FullOrdinaryCuspidalModularity
namespace ModularityOverCMFields.S
open ModularityOverCMFields.FullOrdinaryModularity ModularityOverCMFields.RealCoefficientsOfPiece ModularityOverCMFields.FullOrdinaryCuspidalModularity

theorem full_ordinary_modular_variant_reduction (up' : RamanujanSelberg.Up) : OrdFontaineMazurCompatReduction := by
  rintro ⟨C1, f1⟩ ⟨C2, f2⟩ ⟨C3, f3⟩
  refine ⟨max (max C1 C2) C3, fun l _ k _ _ ι s hC sp rp _ dt od fl => ?_⟩
  have c1 : C1 < l := by omega
  have c2 : C2 < l := by omega
  have c3 : C3 < l := by omega
  have fd : FiniteDimensional ℚ k := inferInstance
  have hs := AbelianSurfaceModularity.LatticeRepresentationDictionary.hom_of rp.hom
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
  exact ModularityOverCMFields.FullOrdinaryCuspidalModularity.mwK up' ι hs (f1 l k ι (du s) (md s) q c1 sp ⟨rk, ⟨B, fun P hP o => unr (hB P hP o)⟩, dd, box,
    ModularityOverCMFields.ModelFieldAutomorphy.imG l k (md s) (du s) res du', gq, False.elim⟩ rq)

theorem gl2Type_modular_cmField_variant_reduction : CMRankTwoFamilyReduction := by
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

theorem deltacOf : DeltaSystemCompatReduction := by
  intro hG hP hs hd hA hR hC hS S h ⟨t, b, c, q, b0, hc, hct, hall⟩
  obtain ⟨⟨A0, A1, A2, A3⟩, -⟩ := hP S h
  have neg : ∀ g x, S.a g (-x) = - S.a g x := fun g x => by
    obtain ⟨f, hf⟩ := A0 g
    rw [hf, hf, map_neg]
  obtain ⟨F, fF, hF⟩ := A3 t
  have hn : ∀ g, g ∉ Gal F → S.a g t = -t := fun g hg => (hall g).resolve_left (mt (hF g).2 hg)
  have hf : ∀ g ∈ Gal F, S.a g t = t := fun g hg => (hF g).1 hg
  have cF : c ∉ Gal F := fun m => t_ne q ((hf c m).symm.trans hct)
  have two : ∀ g k, g ∉ Gal F → k ∉ Gal F → g * k ∈ Gal F := fun g k hg hk =>
    (hF _).2 (by rw [A2, hn k hk, neg, hn g hg, neg_neg])
  have qd : IsQuadraticExtensionFld ⊥ F := ⟨bot_le, fF, fun g _ k _ hg hk => two g k hg hk, c, gb c, cF⟩
  have D : IndexTwoCharacterInduction.I2 F c := ⟨cx2 hc, cF, two⟩
  have := PerfectRingCohomology.Z.nf F
  have cE : AbelianSurfaceModularity.IsCMSubfield₂ F := IndexTwoCharacterInduction.cmf qd D hc
  have cm : IsCMField F := ModularSumsAndInduction.isCMField_of_isCMSubfield cE
  have nc : ∀ g ∈ Gal F, c * g * c⁻¹ ∈ Gal F := fun g hg => EllipticTateModule.TeichmullerQuadraticTwisting.q_conj qd (gb c) cF hg
  have tb : TR ⊥ := TotallyRealModularity.SLTwoPerfect.tr_of inferInstance fun c _ => gb c
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ : Qb, δ ^ 2 = b := IsAlgClosed.exists_pow_nat_eq (b : Qb) (by norm_num)
  let M : Fld := IntermediateField.adjoin ℚ {δ₀}
  have fM : FiniteDimensional ℚ M := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ₀)
  let δ : M := ⟨δ₀, IntermediateField.mem_adjoin_simple_self ℚ δ₀⟩
  have hδ : δ ^ 2 = b := Subtype.ext (by simpa [δ] using hδ₀)
  have fN : FiniteDimensional ℚ ↥(M ⊔ F) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨c₀, hc₀⟩ := hs S (M ⊔ F) S.B h fN
  by_cases E : ∃ (l : ℕ) (_ : Fact l.Prime) (s s' : Rep 2 ℤ_[l]) (β : ℤ_[l]), β ^ 2 = b ∧ S.Ord l ∧
      S.IsEigenlatticeAction (Gal F) t β s ∧ S.IsEigenlatticeAction (Gal F) t (-β) s' ∧ PAb F (up s)
  · obtain ⟨l, _, s, s', β, hβ, so, ps, ps', pa⟩ := E
    obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
    exact potentiallyAbelian_modularCuspidal hP hd hA h q hct hf nc so hβ ps ps' ι pa
  have H : ∀ b' : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]) (s : Rep 2 ℤ_[l]), b' < l ∧ SplC l F ∧
      Bdd S.B c₀ l ∧ TotallyRealModularity.LatticeSystemMember F M (aP S t F δ) S.B lam s ∧ IsOrdinaryDistinguished₂ F s ∧ IsOrdinarySqrtPiece S t F b l s := fun b' => by
    obtain ⟨l, lp, lb, sN, sB, so, sd⟩ := hc₀ b'
    have : Fact l.Prime := ⟨lp⟩
    have sF : SplC l F := spl le_sup_right sN
    have sM : SplC l M := spl le_sup_left sN
    obtain ⟨lam⟩ := TotallyRealModularity.ResidualImagePowerSums.ex_lam fM sM
    have e2 : (lam δ) ^ 2 = b := by rw [← map_pow, hδ, map_intCast]
    have n1 : ‖lam δ‖ ≤ 1 := by
      have : ‖lam δ‖ ^ 2 ≤ 1 := by
        rw [← norm_pow, e2]
        exact Padic.norm_int_le_one b
      nlinarith [norm_nonneg (lam δ)]
    let β : ℤ_[l] := ⟨lam δ, n1⟩
    have hl : lam δ = β := rfl
    have e3 : (β : ℚ_[l]) ^ 2 = b := e2
    have hβ : β ^ 2 = b := Subtype.ext (by push_cast; exact e3)
    have hβ' : (-β) ^ 2 = b := by rwa [neg_sq]
    obtain ⟨⟨s₁, p₁⟩, -⟩ := ((hP S h).2 l F t b q hf).2 β hβ
    obtain ⟨⟨s₂, p₂⟩, -⟩ := ((hP S h).2 l F t b q hf).2 (-β) hβ'
    obtain ⟨R, -, -⟩ := pieces_trace_and_induced hP h q hf hβ p₁ p₂
    rcases potentiallyAbelian_or_det_eq_cyclotomic hC fF R (trace_mul_det_sub_cyclotomic_eq_zero hP h b0 q fF hf hδ lam hl hβ p₁ p₂) with pa | dd
    · exact absurd ⟨l, _, s₁, s₂, β, hβ, so, p₁, p₂, pa⟩ E
    · obtain ⟨m, o⟩ := Mb_and_OD_of_Pz hP hR h q fF hf lam hl hβ so sd sF p₁ p₂ dd
      exact ⟨l, _, lam, s₁, lb, sF, sB, m, o, so, β, s₂, hβ, p₁, p₂⟩
  obtain ⟨l, _, s, ι, ⟨so, β, s', hβ, ps, ps'⟩, r⟩ :=
    hG F M (aP S t F δ) S.B c₀ (IsOrdinarySqrtPiece S t F b) (coefficients_q hP h b0 q fF hf fM hδ) H
  rcases r with pa | md
  · exact potentiallyAbelian_modularCuspidal hP hd hA h q hct hf nc so hβ ps ps' ι pa
  · obtain ⟨R, -, I⟩ := pieces_trace_and_induced hP h q hf hβ ps ps'
    exact ⟨l, _, ι, (Fact.out : l.Prime).ne_zero, (hS 0 l 4 2 ι 1 ⊥ _ (up s)).2.2 F tb bot_le (.inr cE) (hd S l h).1.1 R (I qd hn) md⟩

end ModularityOverCMFields.S
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement Filter
open EllipticTateModule (IsComplexConjugation₄)
open scoped MonObj Classical
noncomputable section
namespace ModularityOverCMFields.ModularOffFiniteSet
open AbelianSurfaceModularity AbelianSurfaceModularity.ExactModularityEndLemmas
theorem off {A : Over (Spec (.of ℚ))} [GrpObj A] {S : Sys} (hE : T.IsobaricLFunctionEntire) (hS : IsSystemOfAbelianSurface A S) (hM : S.MdC 0) :
    ∃ T, ModularOff A T := by
  obtain ⟨S', r, u, i, B, H⟩ := core hS hM
  obtain ⟨hok, A', e, b, he, hρ⟩ := hS
  obtain ⟨l, hl, jj, -, S₀, u₀, r₀, -, B₀, h₀⟩ := hM
  obtain ⟨_, -, -, hm⟩ := IsobaricTransportTorsionCharpoly.modular_of_system_modular bas A' e he S hok b hρ ⟨l, hl, jj, S₀, u₀, r₀, B₀, fun P hP o => h₀ P hP (.inl o)⟩
  have hm' : ∀ᶠ v in cofinite, ∃ f, IsFrobeniusPolynomial A v f := hm.mono fun v ⟨_, f, h⟩ => ⟨f, h.2.2⟩
  choose! f hf using fun v (h : ∃ f, IsFrobeniusPolynomial A v f) => h
  exact ⟨_, ExactModularityEndLemmas.fin hE (hm'.and (cof B)) S' f r u i fun v hv =>
    have := not_not.1 hv; ⟨hf v this.1, H v _ (hf v this.1) (.inl this.2)⟩⟩
end ModularityOverCMFields.ModularOffFiniteSet
namespace ModularityOverCMFields.S
open AbelianSurfaceModularity AbelianSurfaceModularity.IsobaricTransportTorsionCharpoly ModularityOverCMFields.RealMultiplicationSurface
theorem surfLOf : SurfLOf := fun hD hI hO hP hS hU hE A _ hPr ⟨u, b, hb, hu1, hu2, hun⟩ => by
  have hA := proj A hPr.smooth hPr.connected hPr.proper
  obtain ⟨n, i₀, hi⟩ := hA.projective
  obtain ⟨M, h1, h2⟩ := SystemToSurfaceStatement.pres (f := A.hom) i₀ hi
  obtain ⟨φ, aφ, hsq, hne⟩ := geo hA M h1 h2 u b hu1 hu2 hun
  obtain ⟨-, c, hc, -⟩ := SystemToSurfaceStatement.exists_conj ℚ (algebraMap ℚ ℝ)
  obtain ⟨S, bs, i, hok, hin, hr, hai, hbb⟩ := hS (SystemToSurfaceStatement.av hA M h1 h2)
  refine ModularityOverCMFields.ModularOffFiniteSet.off hE ⟨hok, _, SystemToSurfaceStatement.pe hA M h1 h2, bs, fun σ x => SystemToSurfaceStatement.pe_act_eq_act_pe hA M h1 h2 σ (.ofMul x),
    fun l _ g => (hbb l).1 g⟩ ?_
  have hyp456 := hO S hok
  obtain ⟨x, rfl⟩ := (hr φ).1 aφ
  have hx : x * x = ((b : ℤ) : S.E) := hin (by rw [map_mul, hsq, map_intCast]; simp)
  have hxn : ∀ m : ℤ, x ≠ m := fun m e => hne m (by rw [e, map_intCast])
  by_cases hf : ∀ y, S.a c y = y → ∃ m : ℤ, y = m
  · obtain ⟨⟨p1, p2, p3, -⟩, -⟩ := hP S hyp456
    exact hD S hyp456 (ModularityOverCMFields.RealMultiplicationSurface.delta S hok p1 p2 p3 hc (by exact_mod_cast hb) hx hxn hf)
  · push Not at hf
    obtain ⟨y, hy, hyn⟩ := hf
    have hcm : i y * (SystemToSurfaceStatement.av hA M h1 h2).act c = (SystemToSurfaceStatement.av hA M h1 h2).act c * i y := by
      have h3 := hai c y
      rwa [hy] at h3
    obtain ⟨ψ, hψ, hψc, hψn⟩ := hU _ c (i y) hc ((hr _).2 ⟨y, rfl⟩) hcm
      (fun m e => hyn m (hin (by rw [e, map_intCast])))
    obtain ⟨z, rfl⟩ := (hr ψ).1 hψ
    refine hI S c z hok (fun _ _ _ _ o => absurd o.1 Nat.not_prime_zero)
      ⟨hc, ?_, fun m hn => hψn m (by simpa using hn.map i)⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply hok.inj 2
    have h3 := hok.eqv 2 c z
    rw [show (S.ρ 2 c).val * S.τ 2 z = S.τ 2 z * (S.ρ 2 c).val by
      rw [(hbb 2).1, (hbb 2).2, ← mat_mul, ← mat_mul, hψc]] at h3
    exact (Units.mul_left_inj (S.ρ 2 c)).1 h3
end ModularityOverCMFields.S
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TotallyRealModularity.FontaineLaffaille
noncomputable section
namespace DerivedPatching.SymplecticBlockForm
section
variable {f N : ℕ} {B : Type} [CommRing B] (e : Fin N ≃ ZMod f × Fin 2)

def StandardSymplecticMatrix₂ : Matrix (Fin 2) (Fin 2) B := !![0, 1; -1, 0]
variable [NeZero f]
def BlockSymplecticMatrix (c : ZMod f → B) : Matrix (Fin N) (Fin N) B :=
  Matrix.of fun i j => if (e i).1 = (e j).1 then c (e i).1 * StandardSymplecticMatrix₂ (e i).2 (e j).2 else 0

omit [CommRing B] in
theorem sum_e {M : Type} [AddCommMonoid M] (F : Fin N → M) : ∑ k, F k = ∑ a, ∑ z, F (e.symm (a, z)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp e.symm F).symm

theorem Dm_mul_apply (c : ZMod f → B) (M : Matrix (Fin N) (Fin N) B) (i j) :
    (BlockSymplecticMatrix e c * M) i j = c (e i).1 * ∑ z, StandardSymplecticMatrix₂ (e i).2 z * M (e.symm ((e i).1, z)) j := by
  rw [Matrix.mul_apply, sum_e e, Finset.sum_eq_single (e i).1]
  · simp [BlockSymplecticMatrix, Fin.sum_univ_two, mul_assoc, mul_add]
  · intro b _ hb
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [BlockSymplecticMatrix, hb.symm]
  · simp

theorem mul_Dm_apply (c : ZMod f → B) (M : Matrix (Fin N) (Fin N) B) (i j) :
    (M * BlockSymplecticMatrix e c) i j = c (e j).1 * ∑ z, M i (e.symm ((e j).1, z)) * StandardSymplecticMatrix₂ z (e j).2 := by
  rw [Matrix.mul_apply, sum_e e, Finset.sum_eq_single (e j).1]
  · simp only [BlockSymplecticMatrix, Matrix.of_apply, Equiv.apply_symm_apply, if_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [BlockSymplecticMatrix, hb]
  · simp

theorem blockSymplecticMatrix_mul_eq_one (c c' : ZMod f → B) (h : ∀ a, c a * c' a = -1) : BlockSymplecticMatrix e c * BlockSymplecticMatrix e c' = 1 := by
  ext i j
  rw [Dm_mul_apply]
  obtain ⟨u, rfl⟩ := e.symm.surjective i
  obtain ⟨v, rfl⟩ := e.symm.surjective j
  obtain ⟨a, x⟩ := u
  obtain ⟨b, y⟩ := v
  by_cases hab : a = b
  · subst hab
    have := h a
    fin_cases x <;> fin_cases y <;>
      simp [BlockSymplecticMatrix, StandardSymplecticMatrix₂, Fin.sum_univ_two, this, ← mul_assoc]
  · have : e.symm (a, x) ≠ e.symm (b, y) := fun c => hab (congrArg Prod.fst (e.symm.injective c))
    simp [BlockSymplecticMatrix, hab, this]
end
section
variable {p : ℕ} [Fact p.Prime] {f N : ℕ} [NeZero f] {B : Type} [CommRing B] {e : Fin N ≃ ZMod f × Fin 2}
  {d : Γ p → ZMod f} {s : ZMod f → Γ p} {ρ : Γ p → GL (Fin 2) B} {W : Γ p → GL (Fin N) B}

theorem dual_ind (hd : ∀ a b, d (a * b) = d a + d b) (hs : ∀ a, d (s a) = a) (hI : IsInducedMatrixRep d s e ρ W)
    (u : Γ p →* Bˣ) (hρ : ∀ t, d t = 0 → (ρ t⁻¹).valᵀ * StandardSymplecticMatrix₂ = (u t : B) • (StandardSymplecticMatrix₂ * (ρ t).val)) (g : Γ p) :
    (W g⁻¹).valᵀ * BlockSymplecticMatrix e (fun a => (((u (s a))⁻¹ : Bˣ) : B)) =
      (u g : B) • (BlockSymplecticMatrix e (fun a => (((u (s a))⁻¹ : Bˣ) : B)) * (W g).val) := by
  ext i j
  rw [Matrix.smul_apply, mul_Dm_apply, Dm_mul_apply]
  have L : ∀ z, (W g⁻¹).valᵀ i (e.symm ((e j).1, z)) = if (e j).1 = (e i).1 + d g⁻¹ then
      (ρ ((s (e j).1)⁻¹ * g⁻¹ * s (e i).1)).val z (e i).2 else 0 := fun z => by
    have := hI g⁻¹ (e.symm ((e j).1, z)) i
    rw [Equiv.apply_symm_apply] at this
    exact this
  have R : ∀ z, (W g).val (e.symm ((e i).1, z)) j = if (e i).1 = (e j).1 + d g then
      (ρ ((s (e i).1)⁻¹ * g * s (e j).1)).val z (e j).2 else 0 := fun z => by
    have := hI g (e.symm ((e i).1, z)) j
    rw [Equiv.apply_symm_apply] at this
    exact this
  simp only [L, R, smul_eq_mul]
  have dinv := m.d_inv hd g
  by_cases h : (e i).1 = (e j).1 + d g
  · have h' : (e j).1 = (e i).1 + d g⁻¹ := by rw [dinv, h]; ring
    simp only [if_pos h, if_pos h']
    set t := (s (e i).1)⁻¹ * g * s (e j).1 with ht
    have d0 : d t = 0 := by
      rw [ht, hd, hd, m.d_inv hd, hs, hs, h]; ring
    have ti : (s (e j).1)⁻¹ * g⁻¹ * s (e i).1 = t⁻¹ := by rw [ht]; group
    rw [ti]
    have key := congrFun (congrFun (hρ t d0) (e i).2) (e j).2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at key
    rw [key]
    have ut : (u t : B) = ((u (s (e i).1))⁻¹ : Bˣ) * u g * u (s (e j).1) := by
      rw [ht, map_mul, map_mul, map_inv]; rfl
    have uu : (((u (s (e j).1))⁻¹ : Bˣ) : B) * u (s (e j).1) = 1 := by simp
    rw [ut]
    linear_combination ((((u (s (e i).1))⁻¹ : Bˣ) : B) * u g *
      ∑ x, StandardSymplecticMatrix₂ (e i).2 x * ((ρ t).val x (e j).2)) * uu
  · have h' : ¬ (e j).1 = (e i).1 + d g⁻¹ := fun c => h (by rw [c, dinv]; ring)
    simp [if_neg h, if_neg h']
end
section
variable {p : ℕ} [Fact p.Prime] {f N : ℕ} [NeZero f] {e : Fin N ≃ ZMod f × Fin 2}
  {d : Γ p → ZMod f} {s : ZMod f → Γ p} {ρ : LRep p 2} {W : LRep p N}

theorem sym_of {t : Γ p} (u : (Qp p)ˣ) (hinv : ρ t * ρ t⁻¹ = 1) (hdet : (u : Qp p) * (ρ t).val.det = 1) :
    (ρ t⁻¹).valᵀ * StandardSymplecticMatrix₂ = (u : Qp p) • (StandardSymplecticMatrix₂ * (ρ t).val) := by
  have e1 : (ρ t).val * (ρ t⁻¹).val = 1 := by rw [← Units.val_mul, hinv]; rfl
  have e3 : (ρ t).val * ((u : Qp p) • (ρ t).val.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdet, one_smul]
  have e2 : (ρ t⁻¹).val = (u : Qp p) • (ρ t).val.adjugate := by
    calc (ρ t⁻¹).val = (ρ t⁻¹).val * ((ρ t).val * ((u : Qp p) • (ρ t).val.adjugate)) := by rw [e3, mul_one]
      _ = _ := by rw [← mul_assoc, mul_eq_one_comm.1 e1, one_mul]
  rw [e2, Matrix.adjugate_fin_two]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] <;> simp [StandardSymplecticMatrix₂]

theorem count_half {μ : Fin N → ℕ} (hμ : ∀ i, μ i ≤ 1)
    (h : (Finset.univ.val.map fun i => (μ i : ℤ)).count 0 = (Finset.univ.val.map fun i => (μ i : ℤ)).count 1) :
    2 * ∑ i, μ i = N := by
  have c : ∀ a : ℕ, (Finset.univ.val.map fun i => (μ i : ℤ)).count (a : ℤ) = ∑ i, if μ i = a then 1 else 0 := fun a => by
    rw [Multiset.count_map, ← Finset.card_filter]
    simp only [Finset.card_def, Finset.filter_val]
    congr 2
    ext i
    simp [eq_comm]
  have c0 := c 0
  have c1 := c 1
  simp only [Nat.cast_zero, Nat.cast_one] at c0 c1
  rw [h, c1] at c0
  have s1 : ∑ i, μ i = ∑ i, if μ i = 1 then 1 else 0 :=
    Finset.sum_congr rfl fun i _ => by have := hμ i; split_ifs <;> omega
  have s2 : ∑ i : Fin N, ((if μ i = 0 then 1 else 0) + if μ i = 1 then 1 else 0) = ∑ _i : Fin N, 1 :=
    Finset.sum_congr rfl fun i _ => by have := hμ i; split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← c0] at s2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s2
  omega

theorem half (hd : ∀ a b, d (a * b) = d a + d b) (hs : ∀ a, d (s a) = a) (hI : IsInducedMatrixRep d s e ρ W)
    (hW : ∀ a b, W (a * b) = W a * W b) (u : Γ p →* (Qp p)ˣ) (hu : ∀ g, u g = epsL g)
    (hinv : ∀ t, d t = 0 → ρ t * ρ t⁻¹ = 1) (hdet : ∀ t, d t = 0 → (epsL t : Qp p) * (ρ t).val.det = 1)
    {μ : Fin N → ℕ} (hμ : ∀ i, μ i ≤ 1) (ht : IsHodgeTateLocal ⊤ W)
    (hh : HasHT ⊤ W 1 (Finset.univ.val.map fun i => (μ i : ℤ))) : 2 * ∑ i, μ i = N := by
  have key := dual_ind hd hs hI u fun t h0 => by
    rw [hu]; exact sym_of _ (hinv t h0) (hdet t h0)
  set c : ZMod f → Qp p := fun a => (((u (s a))⁻¹ : (Qp p)ˣ) : Qp p) with hc
  set c' : ZMod f → Qp p := fun a => -((u (s a) : (Qp p)ˣ) : Qp p) with hc'
  let D : GL (Fin N) (Qp p) := ⟨BlockSymplecticMatrix e c, BlockSymplecticMatrix e c', blockSymplecticMatrix_mul_eq_one e _ _ fun a => by simp [hc, hc'],
    blockSymplecticMatrix_mul_eq_one e _ _ fun a => by simp [hc, hc']⟩
  have W1 : W 1 = 1 := by simpa using hW 1 1
  have Wi : ∀ g, W g⁻¹ = (W g)⁻¹ := fun g => eq_inv_of_mul_eq_one_left (by rw [← hW, inv_mul_cancel, W1])
  let τ : LRep p N := fun g => ⟨(W g)⁻¹.valᵀ, (W g).valᵀ, by rw [← Matrix.transpose_mul]; simp,
    by rw [← Matrix.transpose_mul]; simp⟩
  let ρ2 : LRep p N := fun g => D * W g * D⁻¹
  have h1 := ((local_admissibility_laws p).dual N ⊤ W τ fun g _ => rfl).2.2 ht
  have h2 := ((local_admissibility_laws p).res N ⊤ ⊤ W ρ2 D 1 isOpen_univ (fun _ _ => trivial) fun g _ => by simp [ρ2]).2.2.2.1 ht
  have h3 := ((local_admissibility_laws p).twist N ⊤ ρ2 τ 1 fun g _ => by
    have e1 := key g
    rw [Wi] at e1
    change (W g)⁻¹.valᵀ = _
    rw [zpow_one, ← hu]
    change (W g)⁻¹.valᵀ = (u g : Qp p) • (D.val * (W g).val * D⁻¹.val)
    have e2 : D.val * D⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    calc (W g)⁻¹.valᵀ = (W g)⁻¹.valᵀ * (D.val * D⁻¹.val) := by rw [e2, mul_one]
      _ = _ := by rw [← mul_assoc, show (W g)⁻¹.valᵀ * D.val = _ from e1, Matrix.smul_mul]).2.2.2
  refine count_half hμ ?_
  set M := Finset.univ.val.map fun i => (μ i : ℤ) with hM
  have a1 := h1.2 1 M hh 0
  have a2 := (h2.2 1 M).1 (by simpa using hh) 1
  have a3 := h3 1 0
  rw [zero_add] at a3
  rw [a3, ← a2] at a1
  have a4 := Multiset.count_map_eq_count' (fun a : ℤ => -a) M neg_injective 0
  rw [neg_zero] at a4
  rw [← a4, a1]
end
end DerivedPatching.SymplecticBlockForm
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TotallyRealModularity.FontaineLaffaille
open TotallyRealModularity.FontaineLaffaille.h (ce rootOfUnityPow IsInertialKummerGenerator)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace DerivedPatching.SymplecticBlockForm
variable {l : ℕ} [hl : Fact l.Prime] {P : Ideal Zb} {j : Qb →+* Ql l} {F : Fld}
open TotallyRealModularity.FontaineLaffaille.w (ContragredientGLTwo SwapMatrix)

theorem conj_box (a : LocalLiftingRing.At l F P) (hj : Ind j P) {R : Rep 2 (Ol l)} (hb : Box 2 1 F P R) (C : GL (Fin 2) (Ol l)) :
    Box 2 1 F P fun g => C⁻¹ * R g * C := by
  obtain ⟨E, ρ, -, fd, e, r, ad⟩ := m.toAd hj hb (⊥ : PadicCoeffField l) inferInstance
  refine m.ofAd a hj fd r ad (GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) C⁻¹) fun g hg => ?_
  rw [e g hg]
  simp only [localPullbackRep, gen, map_mul, map_inv, inv_inv]

theorem ent_res {E : PadicHodge.PadicCoeffField l} {ρ : PadicHodge.Γ l → GL (Fin 2) (OE E)} {σ : Rep 2 (Ol l)} {γ : PadicHodge.Γ l}
    (e : toL ρ γ = localPullbackRep j σ γ) :
    GeneralLinearGroup.map (Fr.iota E) (BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom ρ γ) = AutomorphyLiftingStatement.red σ (res j γ) :=
  Units.ext (Matrix.ext fun a b => by
    change Fr.iota E (AinfFrobeniusEquations.res l _ ((ρ γ).val a b)) = residue (Ol l) ((σ (res j γ)).val a b)
    rw [Fr.iota_res]
    change residue (Ol l) _ = _
    congr 1
    exact Subtype.ext (congrArg (fun M : GL (Fin 2) (Ql l) => M.val a b) e))

theorem red_conj {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} {i : ZMod l →+* kl l} {A : GL (Fin 2) (kl l)} {C : GL (Fin 2) (Ol l)}
    (hC : GeneralLinearGroup.map (residue (Ol l)) C = A) {g : G}
    (h : (AutomorphyLiftingStatement.red R g).val = A.val * (((r g)⁻¹.val)ᵀ).map i * A⁻¹.val) :
    AutomorphyLiftingStatement.red (fun g => C⁻¹ * R g * C) g = GeneralLinearGroup.map i (ContragredientGLTwo (r g)) := by
  have e0 : (GeneralLinearGroup.map i (ContragredientGLTwo (r g))).val = (((r g)⁻¹.val)ᵀ).map i := Matrix.ext fun _ _ => rfl
  have e1 : AutomorphyLiftingStatement.red R g = A * GeneralLinearGroup.map i (ContragredientGLTwo (r g)) * A⁻¹ := by
    refine Units.ext ?_
    rw [h, Units.val_mul, Units.val_mul, e0]
  have e2 : AutomorphyLiftingStatement.red (fun g => C⁻¹ * R g * C) g = A⁻¹ * AutomorphyLiftingStatement.red R g * A := by
    rw [← hC]
    change GeneralLinearGroup.map (residue (Ol l)) _ = _
    simp only [map_mul, map_inv]
    rfl
  rw [e2, e1]
  group

theorem core_tri (hl11 : 11 ≤ l) {k : Type} [Field k] [Finite k] [Algebra ℤ_[l] k]
    [Algebra (ZMod l) k] {K : Type} [Field K] (ι : k →+* K) (i : ZMod l →+* K) (hcy : ∀ γ, ι (cy l k γ) = i (ce γ))
    (hz : ∀ a : ZMod l, ι (algebraMap (ZMod l) k a) = i a) {ρ : PadicHodge.Γ l → GL (Fin 2) k}
    (s : PadicHodge.Γ l → GL (Fin 2) (ZMod l))
    (ha : ∀ γ, Deg γ 0 0 → GeneralLinearGroup.map ι (ρ γ) = GeneralLinearGroup.map i (ContragredientGLTwo (s γ)))
    (c₀ : GL (Fin 2) k) (c1 : ∀ g, Deg g 0 0 → (c₀ * ρ g * c₀⁻¹).val 1 0 = 0)
    (c2 : ∀ g, Deg g 0 0 → (c₀ * ρ g * c₀⁻¹).val 0 0 = 1 ∧ cy l k g * (c₀ * ρ g * c₀⁻¹).val 1 1 = 1)
    (c3 : IsUnitKummerClassOver l fun g => (c₀ * ρ g * c₀⁻¹).val 0 1 / (c₀ * ρ g * c₀⁻¹).val 1 1) :
    ∃ (X₁ : GL (Fin 2) (ZMod l)) (κ : PadicHodge.Γ l → ZMod l),
      (∀ γ, Deg γ 0 0 → (X₁ * s γ * X₁⁻¹).val = !![ce γ, κ γ; 0, 1]) ∧ IsUnitKummerClass l κ := by
  obtain ⟨g₀, d₀, n₀⟩ := h.ram (p := l) (by omega)
  set T : PadicHodge.Γ l → GL (Fin 2) K := fun γ => GeneralLinearGroup.map ι (c₀ * ρ γ * c₀⁻¹) with hTd
  set u : PadicHodge.Γ l → k := fun g => (c₀ * ρ g * c₀⁻¹).val 0 1 / (c₀ * ρ g * c₀⁻¹).val 1 1 with hu
  set B := GeneralLinearGroup.map ι c₀ with hB
  have hZ : ∀ γ, Deg γ 0 0 → ((SwapMatrix * ContragredientGLTwo B) * GeneralLinearGroup.map i (s γ) * (SwapMatrix * ContragredientGLTwo B)⁻¹).val =
      !![i (ce γ), -ι (u γ); 0, 1] := fun γ d => by
    have e1 : T γ = B * GeneralLinearGroup.map i (ContragredientGLTwo (s γ)) * B⁻¹ := by
      simp only [hTd, hB, map_mul, map_inv, ha γ d]
    have e2 : (SwapMatrix * ContragredientGLTwo B) * GeneralLinearGroup.map i (s γ) * (SwapMatrix * ContragredientGLTwo B)⁻¹ = SwapMatrix * ContragredientGLTwo (T γ) * SwapMatrix⁻¹ := by
      rw [e1]; simp only [map_mul, map_inv, w.contragredientGLTwo_map, w.Dl_Dl_eq_self]; group
    have t00 : (T γ).val 0 0 = 1 := by
      change ι _ = 1; rw [(c2 γ d).1, map_one]
    have t10 : (T γ).val 1 0 = 0 := by
      change ι _ = 0; rw [c1 γ d, map_zero]
    have t11 : ((T γ).val 1 1)⁻¹ = i (ce γ) := by
      have := congrArg ι (c2 γ d).2
      rw [map_mul, hcy, map_one] at this
      exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact this) |>.trans rfl
    have t01 : (T γ).val 0 1 / (T γ).val 1 1 = ι (u γ) := (map_div₀ ι _ _).symm
    rw [e2, w.Sw_conj_Dl_val_of_upperTriangular t10, t00, t11, one_mul, inv_one, t01]
  obtain ⟨X₁, κ, a, b, a0, hκ⟩ := w.descent i s _ (fun γ => -ι (u γ)) hZ d₀ n₀
  refine ⟨X₁, κ, fun γ d => (hκ γ d).1, ?_⟩
  let _ := i.toAlgebra
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod l) K, f 1 ≠ 0 := by
    by_contra c
    push Not at c
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod l) (1 : K)).1 c)
  have sm : ∀ (z : ZMod l) (w : K), f (i z * w) = z * f w := fun z w => by
    have := f.map_smul z w
    rwa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, smul_eq_mul] at this
  let t : Module.Dual (ZMod l) k :=
    { toFun := fun x => (f 1)⁻¹ * f (-a * ι x)
      map_add' := fun x y => by simp only [map_add, mul_add]
      map_smul' := fun z x => by
        have e0 : ι (z • x) = i z * ι x := by rw [Algebra.smul_def, ι.map_mul, hz]
        rw [e0, mul_left_comm (-a), sm, RingHom.id_apply, smul_eq_mul]
        ring }
  refine w.isUnitKummerClass_mul_add_coboundary (c3 t) 1 ((f 1)⁻¹ * f b) fun γ d => ?_
  have e : f (i (κ γ)) = κ γ * f 1 := by simpa using sm (κ γ) 1
  have e' : f ((1 - i (ce γ)) * b) = (1 - ce γ) * f b := by
    have := sm (1 - ce γ) b
    rwa [map_sub, map_one] at this
  rw [(hκ γ d).2, map_add, e'] at e
  change κ γ = 1 * ((f 1)⁻¹ * f (-a * ι (u γ))) + (1 - ce γ) * ((f 1)⁻¹ * f b)
  rw [show -a * ι (u γ) = a * -ι (u γ) by ring]
  generalize f (a * -ι (u γ)) = w at e ⊢
  field_simp
  linear_combination -e
end DerivedPatching.SymplecticBlockForm
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TotallyRealModularity.FontaineLaffaille
open TotallyRealModularity.FontaineLaffaille.h (ce)
open TameTaylorWilesSystems.FontaineLaffailleLifts
noncomputable section
namespace DerivedPatching
open TotallyRealModularity.FontaineLaffaille.w (ContragredientGLTwo)

theorem boxFlU_of (hg : ∀ (p : ℕ) [Fact p.Prime], FlatRankTwoStatements.PrimeFieldDataUniformInDegree p ∧ FlatRankTwoStatements.OrdinaryCaseUnitClass p ∧ FlatRankTwoStatements.SupersingularLevelTwo p) : ModularityOverCMFields.U.FontaineLaffailleInertialCharsUnram := by
  refine ⟨10, fun l _ F P R r hC fd hP hlP hD _ hFz hdR hdet hdual hbox => ?_⟩
  have hl11 : 11 ≤ l := hC
  have a : LocalLiftingRing.At l F P := ⟨fd, hP, hlP⟩
  obtain ⟨j, hj⟩ := (trans l).ex P hP hlP
  obtain ⟨gU, gT, gS⟩ := hg l
  obtain ⟨i, A, hA⟩ := hdual
  obtain ⟨C, hCA⟩ := w.lift_gl A
  have oH := ((trans l).op P j F hj fd).1
  have ine : ∀ g, Deg g 0 0 → g ∈ localGaloisComap j F P := fun g hg => ⟨by
    have : res j g ∈ (res j).range := ⟨g, rfl⟩
    rwa [(trans l).range P j hj] at this, hD (((trans l).ine P j g hj).2 hg)⟩
  obtain ⟨f, _, d, E1, ε1, fd1, p1, sd, hH⟩ := (TotallyRealModularity.FontaineLaffaille.eps l).1 _ oH ine
  obtain ⟨E, ρ, le, fdE, e, rρ, aρ⟩ := m.toAd hj (SymplecticBlockForm.conj_box a hj hbox C) E1 fd1
  have pe := (TotallyRealModularity.FontaineLaffaille.eps l).2 f _ _ (inc le) d ε1 p1
  obtain ⟨N, ee, s, ds, -, en, I1, -⟩ := gradedInduction_holds l f 2 d _ pe.add sd hH oH
  obtain ⟨W, iW, wG, bW, rW, aW⟩ := I1 E ρ 1 _ fdE pe rρ aρ
  obtain ⟨X1, μ1, Y1, F1⟩ := fLess' l N 1 E W fdE (by omega) rW aW
  obtain ⟨gm, X0, μ, Y0, F0⟩ := gr2 l (fontaineLaffaille_fullyFaithful l) (gr1 l) f N 1 E d _ _ X1 μ1 W Y1 fdE (by omega) pe F1 wG
  have hN : N = 2 * f := by simpa [ZMod.card, mul_comm] using Fintype.card_congr ee
  have h1 : ∀ t, t ∈ localGaloisComap j F P → toL ρ t * toL ρ t⁻¹ = 1 := fun t ht => by
    have m1 : (1 : Γ l) ∈ localGaloisComap j F P := one_mem _
    have e1 : toL ρ 1 = 1 := by simpa using rρ.2.1 1 m1 1 m1
    rw [← rρ.2.1 t ht _ (inv_mem ht), mul_inv_cancel, e1]
  have hs : 2 * ∑ i, μ i = N := by
    obtain ⟨-, d1, w1⟩ := fontaineLaffailleCrystalline_holds l N 1 E X0 μ W Y0 fdE (by omega) F0.fl
    refine SymplecticBlockForm.half (e := ee) pe.add ds (fun g x y => ?_) (fun a b => rW.2.1 a trivial b trivial)
      ((Units.map (OE E).val.toRingHom.toMonoidHom).comp (TotallyRealModularity.FontaineLaffaille.o.cyclotomicCharacterUnits (OE E))) (fun g => Units.ext (TotallyRealModularity.FontaineLaffaille.o.coe_cyclotomicCharacterUnits_eq_epsL (E := E) g))
      (fun t ht => h1 t ((hH t).2 ht)) (fun t ht => ?_) F0.fl.le ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ d1) w1
    · have := iW g x y
      change (((W g).val x y : OE E) : Ql l) = _
      rw [this]
      split_ifs <;> rfl
    · have ht' := (hH t).2 ht
      have e1 := hdR _ ht'
      rw [(trans l).eps j t] at e1
      rw [e t ht']
      have e2 : (localPullbackRep j (fun g => C⁻¹ * R g * C) t).val.det = (gen R (res j t)).val.det := by
        have e3 : localPullbackRep j (fun g => C⁻¹ * R g * C) t = (GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) C)⁻¹ *
            gen R (res j t) * GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) C := by
          simp only [localPullbackRep, gen, map_mul, map_inv]
        rw [e3, Units.val_mul, Units.val_mul]
        exact Matrix.det_units_conj' _ _
      rw [e2]
      exact e1
  have := fdE
  have := Fr.fin_res E
  have : CharP (kl l) l := charP_of_injective_ringHom i.injective l
  have : CharP (ResidueField (OE E)) l := (RingHom.charP_iff (Fr.iota E) (Fr.iota E).injective l).2 inferInstance
  let _ : Algebra (ZMod l) (ResidueField (OE E)) := ZMod.algebra _ l
  set ρb := BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom ρ with hρb
  have G1 := (gr1 l f N 1 _ _ (AinfFrobeniusEquations.res l (OE E)) d _ _ gm X0 μ ⟨PadicHodge.W.fin_OE E, locO E⟩ (by omega)).1 _ _ F0
  have ha : ∀ γ ∈ localGaloisComap j F P, GeneralLinearGroup.map (Fr.iota E) (ρb γ) =
      GeneralLinearGroup.map i (ContragredientGLTwo (r (res j γ))) := fun γ hγ => by
    rw [hρb, SymplecticBlockForm.ent_res (e γ hγ)]
    exact SymplecticBlockForm.red_conj hCA (hA _ hγ)
  have ent : ∀ g x y, (BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom W g).val x y ^ l =
      (BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom W g).val x y := fun g x y => by
    change AinfFrobeniusEquations.res l _ ((W g).val x y) ^ l = AinfFrobeniusEquations.res l _ ((W g).val x y)
    rw [iW]
    split_ifs with hij
    · have ht : (s (ee x).1)⁻¹ * g * s (ee y).1 ∈ localGaloisComap j F P :=
        (hH _).2 (by rw [pe.add, pe.add, m.d_inv pe.add, ds, ds, hij]; ring)
      refine (Fr.iota E).injective ?_
      have e3 := congrArg (fun M : GL (Fin 2) (kl l) => M.val (ee x).2 (ee y).2) (ha _ ht)
      change Fr.iota E (AinfFrobeniusEquations.res l _ _) = i _ at e3
      rw [map_pow, e3, ← map_pow, ZMod.pow_card]
    · simp [(Fact.out : l.Prime).ne_zero]
  obtain ⟨e', he, alt⟩ := gU f N _ d _ _ gm _ μ _ _ hl11 G1 ent hN (by omega)
  have bB : Blk d (fun i => ee.symm (0, i)) (BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E)).toRingHom W) ρb := fun g hg =>
    Matrix.ext fun x y => congrArg (AinfFrobeniusEquations.res l (OE E)) (congrFun (congrFun (bW g hg) x) y)
  have dd : ∀ g, Deg g 0 0 → d g = 0 := fun g dg => (hH g).1 (ine g dg)
  obtain ⟨hom, N', fN, hN'⟩ := hFz
  have il : ∀ {g}, g ∈ Ine P → g ∈ loc F P := fun h => ⟨Ine_le_Dec P h, hD h⟩
  rcases alt with alt | alt
  · obtain ⟨c₀, c1, c2, c3⟩ := gT f N _ d _ _ gm _ μ _ _ e' _ ρb hl11 sd dd G1 he en bB alt
    obtain ⟨X₁, κ, k1, k2⟩ := SymplecticBlockForm.core_tri hl11 (Fr.iota E) i (w.residueEmbedding_cyclotomic_eq E i)
      (fun a => DFunLike.congr_fun (RingHom.ext_zmod ((Fr.iota E).comp (algebraMap _ _)) i) a)
      (fun γ => r (res j γ)) (fun γ dg => ha γ (ine γ dg)) c₀ (fun g dg => c1 g (dd g dg)) c2 c3
    exact .inl (w.isPeuRamifieeOnInertia_of_unitKummerClass hP hj (fun a ha b hb => hom a (il ha) b (il hb)) fN (fun g hg => hN' g ⟨il hg.1, hg.2⟩) X₁ κ k1 k2)
  · have h2 := gS f N _ d _ _ gm _ μ _ _ e' _ ρb hl11 sd dd G1 he en bB alt
    refine .inr (w.hasLevelTwoFundamentalTrace_of_trace_eq hP hj h2 fun γ dg n hn => i.injective ?_)
    have := w.tr_of (ι := Fr.iota E) (i := i) (A := 1) (r₀ := ρb γ) (s₀ := r (res j γ)) (by simpa using ha γ (ine γ dg))
    rw [hn, map_natCast] at this
    rw [map_natCast, ← this]
end DerivedPatching

end
end
section

namespace DerivedPatching
theorem boxFlU : ModularityOverCMFields.U.FontaineLaffailleInertialCharsUnram := boxFlU_of fun p _ => ⟨FlatRankTwoStatements.gUniM p, FlatRankTwoStatements.gTriM p, FlatRankTwoStatements.supersingular_level_two p⟩
end DerivedPatching
end
section
namespace ModularityOverCMFields
theorem surfLOfVan (v : MiddleDegreeVanishing.Van) : PotentialRMSurfaceLFunction := by
  obtain ⟨h, g, s, -, u, w, -⟩ := DerivedPatching.lifting_local_global_galois_rep_all_hold v
  exact S.surfLOf (S.deltacOf (S.gl2Type_modular_cmField_variant_reduction S.ordinaryFullOrReducible_holds S.muO S.membersPotentiallyAbelian_holds
    (S.full_ordinary_modular_variant_reduction RamanujanSelberg.up (U.fontaineMazurCrystalline_of_lifting h g s u w) (U.genAutoOf (U.torElOf TotallyRealModularity.inertia_preserves_SL2_holds)) TotallyRealModularity.FontaineLaffaille.ordBox) AbelianSurfaceModularity.pac)
    AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.ordinaryDistinguishedPrimes_holds AbelianSurfaceModularity.ord AbelianSurfaceModularity.L.pacc (AbelianSurfaceModularity.pord AbelianSurfaceModularity.endomorphismActionPieces_holds) AbelianSurfaceModularity.pac AbelianSurfaceModularity.modularSumInductionExact_holds)
    (AbelianSurfaceModularity.L.i4c 0 (AbelianSurfaceModularity.fontaineMazur_ordinary_exact_zero (AbelianSurfaceModularity.ordinaryFontaineMazurDescent_of_rankTwo TotallyRealModularity.fontaineMazur_ordinary_unramified TotallyRealModularity.shapeO TotallyRealModularity.FontaineLaffaille.ordBox))) AbelianSurfaceModularity.ok2 AbelianSurfaceModularity.endomorphismActionPieces_holds AbelianSurfaceModularity.L.sys AbelianSurfaceModularity.L.nilpotentGivesRealProjector_holds AbelianSurfaceModularity.ent
end ModularityOverCMFields
end
