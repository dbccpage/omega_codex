import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FrobeniusTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.GenericFibreModel
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SymmetrisedLattice
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FermatPairing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Main
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FibreRepresentationProperties
open SymmetrisedCharLattice
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

section basic
variable {k : Fld} {c τ : Qb}
theorem k0_le (hK : DworkFamily.K0 (M + 1) n u ≤ k) (hc : c ∈ k) (ht : τ ∈ k) : k0 (M := M) n u c τ ≤ k := by
  refine sup_le hK ?_
  rw [IntermediateField.adjoin_le_iff]
  rintro x (rfl | rfl)
  · exact hc
  · exact ht

theorem gal_le {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k :=
  fun _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)

theorem fd_le {k k' : Fld} (h : k ≤ k') [FiniteDimensional ℚ k'] : FiniteDimensional ℚ k :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem smoothProper_fibre (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) : UnitarySimilitudeShimura.SP (M - 1) (ff hM n u c τ) := by
  have u1 : IsUnit (((M + 1 : ℕ)) : k0 (M := M) n u c τ) := IsUnit.mk0 _ (Nat.cast_ne_zero.2 (by omega))
  have u2 : IsUnit (⟨c, c_mem n u c τ⟩ : k0 (M := M) n u c τ) :=
    IsUnit.mk0 _ fun e => hc (congrArg Subtype.val e)
  have u3 : IsUnit ((⟨τ, t_mem n u c τ⟩ : k0 (M := M) n u c τ) ^ (M + 1) - ⟨c, c_mem n u c τ⟩) :=
    IsUnit.mk0 _ fun e => ht (by
      have := congrArg Subtype.val e
      simpa [sub_eq_zero] using this)
  have := hypersurfaceSmoothProjective_holds₂ _ M (M + 1) _ _ _ hM (Nat.succ_pos _) (((dworkFormJacobianCriterion_holds₂ _ M hM).1 _ _).1) (dwH hM _ _)
    (((dworkFormJacobianCriterion_holds₂ _ M hM).1 _ _).2 u1 u2 u3)
  exact this

theorem fin_H (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (r : ℕ) :
    FiniteDimensional ℚ_[l] ((EtaleCohomologyTheory.W l).H (geometricDworkFibreAllRanks hM n u c τ) r) :=
  ((EtaleCohomologyTheory.weilCoh l).fin _ _ (h.sq l c τ (iq hM n u c τ) hM hP hl hc ht (iqH hM n u c τ)).1).1 r

theorem R_eq (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) : ∃ b : Module.Basis (Fin n) (Ol l) (LL hM j n u c τ),
      ∀ g, R l hM n u j c τ g = mxB l b (FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g) := by
  obtain ⟨b, hb⟩ := exists_basis_fibreMatrix_eq_latticeMatrix hM j h hP hl hc ht (hD c τ hc ht).1
  exact ⟨b, fun g => by rw [SymmetrisedCharLattice.R, if_pos ⟨hc, ht⟩, hb]⟩

theorem fibreGaloisAction_mul (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {g g' : G} (hg : g ∈ Gal (k0 (M := M) n u c τ))
    (hg' : g' ∈ Gal (k0 (M := M) n u c τ)) :
    FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) (g * g') =
      FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g ∘ₗ FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g' := by
  rw [FibreGaloisOperator₂, FibreGaloisOperator₂, FibreGaloisOperator₂, ← (h.pl l).2.1, ← (h.gq l hM n u c τ hP).2.1 g hg g' hg']

theorem stab (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) {g : G}
    (hg : g ∈ Gal (k0 (M := M) n u c τ)) : Stab l (LL hM j n u c τ) (FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g) := by
  obtain ⟨_, _, _, _, _, h1, _⟩ := gal_act hM j h hP hl hc ht hg
  exact h1
end basic

theorem subquotient_of_stable_lattice_basis₂ {H : Type} [AddCommGroup H] [Module ℚ_[l] H] {L : Submodule (Ol l) (Ql l ⊗[ℚ_[l]] H)} {m : ℕ}
    (b : Module.Basis (Fin m) (Ol l) L) (Hs : Subgroup G) (ρ : G → Module.End ℚ_[l] H) (r : Rep m (Ol l))
    (hli : LinearIndependent (Ql l) fun i => (b i : Ql l ⊗[ℚ_[l]] H))
    (hf : ∀ g ∈ Hs, ∀ i, (ρ g).baseChange (Ql l) (b i : Ql l ⊗[ℚ_[l]] H) =
      ∑ k, (((r g).val k i : Ol l) : Ql l) • (b k : Ql l ⊗[ℚ_[l]] H)) : UnitarySimilitudeShimura.SubQ Hs ρ (gen r) := by
  let B := Module.Basis.span hli
  have hB : ∀ i, ((B i : _) : Ql l ⊗[ℚ_[l]] H) = b i := fun i => by
    rw [show B i = _ from Module.Basis.span_apply hli i]
  refine ⟨Submodule.span (Ql l) (Set.range fun i => (b i : Ql l ⊗[ℚ_[l]] H)), B.equivFun.toLinearMap,
    B.equivFun.surjective, fun g hg x => ?_⟩
  have hx : (x : Ql l ⊗[ℚ_[l]] H) = ∑ i, B.equivFun x i • (b i : Ql l ⊗[ℚ_[l]] H) := by
    have := congrArg Subtype.val (B.sum_equivFun x)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hB] at this
    exact this.symm
  have e : (ρ g).baseChange (Ql l) x =
      ∑ k, ((gen r g).val.mulVec (B.equivFun x) k) • (b k : Ql l ⊗[ℚ_[l]] H) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, hf g hg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  have mem : (ρ g).baseChange (Ql l) x ∈ Submodule.span (Ql l) (Set.range fun i => (b i : Ql l ⊗[ℚ_[l]] H)) := by
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨mem, ?_⟩
  have e2 : (⟨_, mem⟩ : Submodule.span (Ql l) (Set.range fun i => (b i : Ql l ⊗[ℚ_[l]] H))) =
      B.equivFun.symm ((gen r g).val.mulVec (B.equivFun x)) := by
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hB]
    exact e
  rw [e2]
  exact LinearEquiv.apply_symm_apply _ _

def pe {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (i : ℕ) : (EtaleCohomologyTheory.W l).H Y i ≃ₗ[ℚ_[l]] (EtaleCohomologyTheory.W l).H X i :=
  LinearEquiv.ofLinearMap ((EtaleCohomologyTheory.W l).pull e i) ((EtaleCohomologyTheory.W l).pull (inv e) i)
    (by rw [← (EtaleCohomologyTheory.weilCoh l).pull_comp, IsIso.hom_inv_id, (EtaleCohomologyTheory.weilCoh l).pull_id])
    (by rw [← (EtaleCohomologyTheory.weilCoh l).pull_comp, IsIso.inv_hom_id, (EtaleCohomologyTheory.weilCoh l).pull_id])

theorem pullbackEquiv_apply_allRanks {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (i : ℕ) (x : (EtaleCohomologyTheory.W l).H Y i) :
    pe (l := l) e i x = (EtaleCohomologyTheory.W l).pull e i x := rfl

theorem pull_sq {X Y : Scheme.{0}} {e : X ⟶ Y} {a : X ⟶ X} {b : Y ⟶ Y} (s : a ≫ e = e ≫ b) (i : ℕ)
    (x : (EtaleCohomologyTheory.W l).H Y i) : (EtaleCohomologyTheory.W l).pull a i ((EtaleCohomologyTheory.W l).pull e i x) = (EtaleCohomologyTheory.W l).pull e i ((EtaleCohomologyTheory.W l).pull b i x) := by
  have := congrArg (fun t => (EtaleCohomologyTheory.W l).pull t i x) s
  simpa only [(EtaleCohomologyTheory.weilCoh l).pull_comp, LinearMap.comp_apply] using this
end FibreRepresentationProperties
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice FibreRepresentationProperties
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

theorem FibreRepresentationProperties.good_ne {P : Ideal Zb} {c τ : Qb} {cb τb : Zb ⧸ P} (hG : DworkFamily.Good (M + 1) P c τ cb τb) :
    c ≠ 0 ∧ τ ^ (M + 1) ≠ c := by
  obtain ⟨c', τ', rfl, rfl, h1, h2, -, -⟩ := hG
  refine ⟨fun e => h1 ?_, fun e => h2 ?_⟩
  · have : c' = 0 := Subtype.ext e
    rw [this]
    exact P.zero_mem
  · have : τ' ^ (M + 1) - c' = 0 := sub_eq_zero.2 (Subtype.ext ((map_pow (algebraMap Zb Qb) τ' (M + 1)).trans e))
    rw [this]
    exact P.zero_mem

theorem f_rep (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) :
    T.DworkFibreIsRep l hM n u j := by
  intro k c τ hfd hK hc hτ hc0 ht
  have := hfd
  have hk := k0_le (M := M) (n := n) (u := u) hK hc hτ
  have hsub := gal_le hk
  have : FiniteDimensional ℚ (k0 (M := M) n u c τ) := fd_le hk
  have := fin_H (l := l) hM h hP hl hc0 ht (M - 1)
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  refine ⟨fun a ha a' ha' => ?_, ?_⟩
  · rw [hb, hb, hb, fibreGaloisAction_mul hM h hP (hsub ha) (hsub ha')]
    exact (h.l4 l b b).1 _ _ (stab hM j h hP hl hc0 ht (hsub ha)) (stab hM j h hP hl hc0 ht (hsub ha'))
  · have key := h.l5 l (H := (EtaleCohomologyTheory.W l).H (geometricDworkFibreAllRanks hM n u c τ) (M - 1)) (Gal (k0 (M := M) n u c τ) : Set G)
      (fun g => (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1)) (LL hM j n u c τ) b
      ((symmetrisedLatticeFree_holds₂ l j (sys hM h hP hl hc0 ht (M - 1))).2 b).1
      (fun g hg => stab hM j h hP hl hc0 ht hg)
      (fun x v => (continuous_algebraMap ℚ_[l] (Ql l)).comp_continuousOn
        ((EtaleCohomologyTheory.weilCoh l).cont _ (ff hM n u c τ) (M - 1) (M - 1) (smoothProper_fibre hM hc0 ht) x v))
    refine (key.mono hsub).congr fun g _ => ?_
    show (Matrix.GeneralLinearGroup.map _ (SymmetrisedCharLattice.R l hM n u j c τ g)).val = _
    rw [hb]
    rfl

theorem f_unr (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) :
    T.DworkFibreUnramified l hM n u j := by
  intro k c τ P cb τb hfd hK hc hτ hPm hlP hN hG g hg
  have := hfd
  obtain ⟨hc0, ht⟩ := good_ne hG
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  obtain ⟨w, v, X', i', c', τ', e, rfl, -, -, -, -, -, -, sp, hiso, hgal, -⟩ :=
    dwork_integral_model hM n u k c τ P cb τb hK hc hτ hPm hN hG
  have := hiso
  have h1 := (EtaleCohomologyTheory.weilCoh l).unr k w v _ (M - 1) (M - 1) sp hlP g hg
  have h2 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    apply (pe (l := l) e (M - 1)).injective
    have h3 := pull_sq (l := l) (hgal g hg.2) (M - 1) x
    have h4 : (EtaleCohomologyTheory.W l).pull (UnitarySimilitudeShimura.galMap (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb)) (M - 1) = 1 := h1
    rw [h4] at h3
    exact h3.symm
  have h5 : FibreGaloisOperator₂ (l := l) hM n u c τ (M - 1) g = LinearMap.id := by
    rw [FibreGaloisOperator₂, pb, h2, LinearMap.baseChange_id]
  rw [hb, h5]
  exact (h.l4 l b b).2.1

theorem f_cris (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) :
    T.DworkFibreCrystalline l hM n u j := by
  intro k c τ P cb τb hfd hK hc hτ hPm hlP hN hG
  have := hfd
  obtain ⟨hc0, ht⟩ := good_ne hG
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  have hsub := gal_le (k0_le (M := M) (n := n) (u := u) hK hc hτ)
  have hR := f_rep hM j h hP hl hD k c τ hfd hK hc hτ hc0 ht
  obtain ⟨w, v, X', i', c', τ', e, rfl, -, -, -, -, -, -, sp, hiso, hgal, -⟩ :=
    dwork_integral_model hM n u k c τ P cb τb hK hc hτ hPm hN hG
  have := hiso
  have hl' : loc k v.P ≤ Gal k := inf_le_right
  have hC : (EtaleCohomologyTheory.W l).Cris := PerfectRingCohomology.cris' l _ (EtaleCohomologyTheory.weilCoh l) (EtaleCohomologyTheory.etIn l)
  have s0 : UnitarySimilitudeShimura.SubQ (loc k v.P) (fun g => (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1))
      (gen (SymmetrisedCharLattice.R l hM n u j c τ)) :=
    subquotient_of_stable_lattice_basis₂ b _ _ _ ((symmetrisedLatticeFree_holds₂ l j (sys hM h hP hl hc0 ht (M - 1))).2 b).1 fun g hg i => by
      rw [hb g]
      exact (h.l4 l b b).2.2.1 _ (stab hM j h hP hl hc0 ht (hsub (hl' hg))) i
  have s1 := FermatCohomologyPairing.subquotient_of_intertwining_equiv₂ (pe (l := l) e (M - 1)) _ _
    ((EtaleCohomologyTheory.W l).gal (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (M - 1))
    (fun g hg x => pull_sq (hgal g (hl' hg)) (M - 1) x) _ s0
  have := hC k w v _ (M - 1) (M - 1) n _ sp hlP
    ⟨fun x hx y hy => hR.1 x (hl' hx) y (hl' hy), hR.2.mono hl'⟩ s1
  have e2 : M + 1 - 2 = M - 1 := by omega
  rw [e2]
  exact ⟨this.1, this.2.choose, this.2.choose_spec.1, fun j' _ a ha => this.2.choose_spec.2 j' a ha⟩

theorem f_rat (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j) :
    T.DworkFibreRational l hM n u j := by
  intro k c τ hfd hK hc hτ hc0 ht g hg f hf
  have := hfd
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  have hg0 := gal_le (k0_le (M := M) (n := n) (u := u) hK hc hτ) hg
  have hi := inv_mem hg0
  have hG := h.gq l hM n u c τ hP
  obtain ⟨s, s', hs, e, hO, -, -⟩ := gal_act hM j h hP hl hc0 ht hg0
  have hO' := actsOnRootsOfUnityByPow_inv₃ hO e (show 1 < M + 1 by omega)
  have c1 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g⁻¹) (M - 1) = 1 := by
    rw [Module.End.mul_eq_comp, ← (EtaleCohomologyTheory.weilCoh l).pull_comp, ← hG.2.1 g hg0 _ hi, mul_inv_cancel, hG.2.2.1,
      (EtaleCohomologyTheory.weilCoh l).pull_id]
    rfl
  have c2 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g⁻¹) (M - 1) * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) = 1 := by
    rw [Module.End.mul_eq_comp, ← (EtaleCohomologyTheory.weilCoh l).pull_comp, ← hG.2.1 _ hi g hg0, inv_mul_cancel, hG.2.2.1,
      (EtaleCohomologyTheory.weilCoh l).pull_id]
    rfl
  have key := MatrixContinuityTrace.reducedTraceCyclotomic_of_autTrace₂ h.l3 l (H := (EtaleCohomologyTheory.W l).H (geometricDworkFibreAllRanks hM n u c τ) (M - 1)) (L := Lat l _ (M - 1))
    (fun ξ => (EtaleCohomologyTheory.W l).pull ((fA hM n u c τ).h ξ) (M - 1)) (fun a => (EtaleCohomologyTheory.W l).pull ((fA hM n u c τ).p a) (M - 1))
    j s s' _ _ b f (sys hM h hP hl hc0 ht (M - 1)) hs e (hG.2.2.2 g hg0 s hO (M - 1)) (hG.2.2.2 _ hi s' hO' (M - 1))
    c1 c2 (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv) hf
  have e2 : (red (SymmetrisedCharLattice.R l hM n u j c τ) g).val =
      (mxB l b (((EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1)).baseChange (Ql l))).val.map
        (IsLocalRing.residue (Ol l)) := by
    show (Matrix.GeneralLinearGroup.map _ (SymmetrisedCharLattice.R l hM n u j c τ g)).val = _
    rw [hb]
    rfl
  rw [e2]
  exact key
end DworkFamily.DworkGeometryAllRanks
end
end
