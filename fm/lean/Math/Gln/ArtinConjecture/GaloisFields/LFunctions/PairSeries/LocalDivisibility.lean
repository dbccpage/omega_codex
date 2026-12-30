import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.NormalisedTwists
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.DualRoots
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
import Gln.ArtinConjecture.GaloisFields.Assembly.StrongArtinGalois.ExactInduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.Main
import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.BaseField
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l1d
open ArtinGalois ArtinGalois.Aut ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem rt_le_of_iso {x : LocalCorrespondence.LF} {n : ℕ} {V U : WD x n} (h : V.Iso U) (Φ : x.W) : rt V Φ ≤ rt U Φ := by
  obtain ⟨X, hN, hρ⟩ := h
  obtain ⟨d, b, ν, hν, hr, -, -⟩ := eig_basis V Φ
  rw [hr]
  have hli : LinearIndependent ℂ fun i => ((b i).1 : Fin n → ℂ) :=
    b.linearIndependent.map' V.inertiaInvariantsKerMonodromy.subtype (Submodule.ker_subtype _)
  refine map_le_frobeniusRoots U Φ (fun i => X.val *ᵥ (b i).1) ν (hli.map' X.val.mulVecLin
    (LinearMap.ker_eq_bot.2 fun a a' h => by simpa [Matrix.mulVec_mulVec] using congrArg (X⁻¹.val *ᵥ ·) h))
    (fun i => (mem_inertiaInvariantKernel_iff U _).2 ⟨fun w hw => ?_, ?_⟩) (fun i => ?_)
  · rw [Matrix.mulVec_mulVec, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.conj_eq X (hρ w), Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, ((mem_inertiaInvariantKernel_iff V _).1 (b i).2).1 w hw]
  · rw [Matrix.mulVec_mulVec, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.conj_eq X hN, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, ((mem_inertiaInvariantKernel_iff V _).1 (b i).2).2, Matrix.mulVec_zero]
  · have e : V.ρ Φ *ᵥ (b i).1 = ν i • (b i).1 := congrArg Subtype.val (hν i)
    rw [Matrix.mulVec_mulVec, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.conj_eq X (hρ Φ), Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul]

theorem rt_eq_of_iso {x : LocalCorrespondence.LF} {n : ℕ} {V U : WD x n} (h : V.Iso U) (Φ : x.W) : rt V Φ = rt U Φ :=
  le_antisymm (rt_le_of_iso h Φ) (rt_le_of_iso (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_symm h) Φ)

theorem frobeniusRoots_eq_of_frobenius {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) {Φ Φ' : x.W} (h : LocalCorrespondence.LF.deg Φ = -1) (h' : LocalCorrespondence.LF.deg Φ' = -1) :
    rt V Φ = rt V Φ' := by
  have : fr V Φ = fr V Φ' := LinearMap.ext fun a => Subtype.ext (by
    show V.ρ Φ *ᵥ a.1 = V.ρ Φ' *ᵥ a.1
    rw [show Φ' = Φ * (Φ⁻¹ * Φ') by group, map_mul, ← Matrix.mulVec_mulVec,
      ((mem_inertiaInvariantKernel_iff V _).1 a.2).1 (Φ⁻¹ * Φ') (by rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_inv, h, h']; rfl)])
  rw [rt, rt, this]

theorem frobeniusRoots_of_unramified {x : LocalCorrespondence.LF} {n : ℕ} {V : WD x n} (h : V.Unr) (Φ : x.W) :
    rt V Φ = (V.ρ Φ).charpoly.roots ∧ (rt V Φ).card = n := by
  have htop : V.inertiaInvariantsKerMonodromy = ⊤ := by
    rw [eq_top_iff]
    exact fun a _ => (mem_inertiaInvariantKernel_iff V a).2
      ⟨fun w hw => by rw [(WeilDeligneDictionary.WeilDeligneTempered.inv_top V).1 h.2 w hw, Matrix.one_mulVec], by rw [h.1, Matrix.zero_mulVec]⟩
  let e : V.inertiaInvariantsKerMonodromy ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofTop _ htop
  have he : rt V Φ = (V.ρ Φ).charpoly.roots := by
    have h1 : e.conj (fr V Φ) = (V.ρ Φ).mulVecLin := LinearMap.ext fun a => rfl
    rw [rt, ← LinearEquiv.charpoly_conj e, h1, ← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℂ (Fin n))]
    congr 2
    rw [LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  refine ⟨he, ?_⟩
  rw [he, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem small_fam (hT : Tree) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form k} {φ : Fam k} (hf : Sph f.φ) (hφ : OfForm r f φ)
    (v : RamanujanSelberg.Pl k) : SmallF (φ.fin v) := by
  refine (hT.small a ε r hL k (Par.single f) φ (ArtinGaloisProofs.StrongArtinGaloisFamilies.single_sum hf) ⟨fun _ => φ, fun _ => hφ, fun w => ?_,
    fun w hw => ?_, fun w hw => ?_⟩).1 v
  · refine ⟨show φ.n = ∑ _i : Fin 1, φ.n by simp, fun _ => 1, ?_, fun i => ⟨by simp, fun u => by simp [Par.single, LocalCorrespondence.LF.nrm]⟩⟩
    refine eq_top_iff.2 (le_trans ?_ (le_iSup _ (0 : Fin 1)))
    simp
  · show φ.re w hw = ∑ _i : Fin 1, (φ.re w hw).map fun c => (c.1, c.2 + (0 : ℝ))
    simp
  · show φ.co w hw = ∑ _i : Fin 1, (φ.co w hw).map fun c => (c.1, c.2 + ((0 : ℝ) : ℂ))
    simp

theorem roots_eq (hT : Tree) (hN : ArtinGalois.BaseChangeIntermediate.NearPar) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form k} {φ : Fam k} (hf : Sph f.φ)
    (hφ : OfForm r f φ) {w : RamanujanSelberg.Pl k} {Φ : (lf w).W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    PW.roots f w = rt (φ.fin w) Φ ∧ (Aut.Unr w f.φ → (rt (φ.fin w) Φ).card = φ.n) := by
  obtain ⟨-, hsat, hunr, -⟩ := hN a ε r hL k f φ hφ
  refine ⟨?_, fun h => (frobeniusRoots_of_unramified ((hunr w).2 h) Φ).2⟩
  unfold PW.roots
  obtain ⟨hn, hcomp⟩ := (hT.compF a ε r hL k f hf).2.2 φ hφ
  split_ifs with h h'
  · obtain ⟨hu, hc⟩ := hsat w _ h.choose_spec
    rw [(frobeniusRoots_of_unramified hu Φ).1, hc Φ hΦ]
  · obtain ⟨hd, ⟨a', ε', r', hL', σ, hσ, hi⟩, hst⟩ := h'.choose_spec.choose_spec
    have hV : HasFiniteLocalParameter r w f.φ h'.choose :=
      ⟨σ, hσ, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_trans (hT.llc.2.2.2.2.2.1 a ε r a' ε' r' hL hL' _ _ σ) hi⟩
    have hiso := (hcomp w _).1 hV
    show rt h'.choose h'.choose_spec.choose = rt (φ.fin w) Φ
    rw [frobeniusRoots_eq_of_frobenius _ hd hΦ, ← rt_eq_of_iso hiso Φ]
    clear hiso hcomp
    obtain ⟨n, fin, re, co, dR, dC, u⟩ := φ
    simp only at hn
    subst hn
    rfl
  · refine absurd ?_ h'
    have key : ∀ (m : ℕ) (e : f.n = m) (V : WD (lf w) m), ∃ U : WD (lf w) f.n, (e ▸ U : WD (lf w) m).Iso V := by
      intro m e V
      subst e
      exact ⟨V, 1, by simp, fun u => by simp⟩
    obtain ⟨U, hU⟩ := key _ hn (φ.fin w)
    exact ⟨U, Φ, hΦ, ⟨a, ε, r, hL, (hcomp w U).2 hU⟩, ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN U Φ⟩

def projectionDatum (A B : Multiset ℂ) : Multiset ℂ := A.bind fun x => B.map fun y => x * starRingEnd ℂ y

theorem pairProducts_le_frobeniusRoots (hT : Tree) (hN : ArtinGalois.BaseChangeIntermediate.NearPar) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f g : RamanujanSelberg.Form k} (hf : Sph f.φ) (hg : Sph g.φ)
    {η : Fam k} (hη : IsRankinSelbergFamily r f g η) {w : RamanujanSelberg.Pl k} {Φ : (lf w).W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    projectionDatum (PW.roots f w) (PW.roots g w) ≤ rt (η.fin w) Φ ∧
      (Aut.Unr w f.φ → Aut.Unr w g.φ → projectionDatum (PW.roots f w) (PW.roots g w) = rt (η.fin w) Φ) := by
  obtain ⟨φ, ψ, ψ', hφ, hψ, hd, ht⟩ := hη
  have hs := small_fam hT hL hg hψ w
  obtain ⟨rf, cf⟩ := roots_eq hT hN hL hf hφ hΦ
  obtain ⟨rg, cg⟩ := roots_eq hT hN hL hg hψ hΦ
  obtain ⟨hn, hd, -⟩ := hd
  have h2 : (rt (ψ.fin w) Φ).map (starRingEnd ℂ) ≤ rt (ψ'.fin w) Φ := by
    obtain ⟨n, fin, re, co, dR, dC, u⟩ := ψ
    simp only at hn
    subst hn
    exact conj_frobeniusRoots_le_dual hs (hd w) hΦ
  have h3 : projectionDatum (PW.roots f w) (PW.roots g w) ≤ rt (η.fin w) Φ := by
    rw [rf, rg]
    refine le_trans ?_ (frobeniusRoots_tensor (ht.1 w) Φ)
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 h2
    rw [hu]
    refine Multiset.le_iff_exists_add.2 ⟨(rt (φ.fin w) Φ).bind fun a => u.map fun b => a * b, ?_⟩
    simp [projectionDatum, Multiset.map_add, Multiset.bind_add, Multiset.map_map]
  refine ⟨h3, fun hf' hg' => Multiset.eq_of_le_of_card_le h3 ?_⟩
  refine (card_frobeniusRoots_le _ _).trans (le_of_eq ?_)
  rw [(ht.1 w).1, ← hn, ← cf hf', ← cg hg', rf, rg]
  simp [projectionDatum, Multiset.card_bind, Function.comp_def]

theorem exists_rankinSelbergFamily (hT : Tree) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (f g : RamanujanSelberg.Form k) (hf : IsNormalizedForm f) (hg : IsNormalizedForm g) :
    ∃ η E, IsRankinSelbergFamily r f g η ∧ IsFin η (fun s => (s - 1) ^ δ f g) E := by
  have one : ∀ h : RamanujanSelberg.Form k, Sph h.φ → ∃ φ, OfForm r h φ := fun h hh => by
    obtain ⟨φ, θ, hθ, -⟩ := (hT.comp a ε r hL k (Par.single h) (fun _ => hh)).1
    exact ⟨θ (0 : Fin 1), hθ (0 : Fin 1)⟩
  obtain ⟨φ, hφ⟩ := one f hf.1
  obtain ⟨ψ, hψ⟩ := one g hg.1
  obtain ⟨ψ', hd⟩ := ArtinGaloisProofs.LocalParameterResInd.ex_dual ψ
  obtain ⟨η, ht⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ φ ψ'
  have hη : IsRankinSelbergFamily r f g η := ⟨φ, ψ, ψ', hφ, hψ, hd, ht⟩
  have hR := hT.rankinSelbergFinitePart₂ a ε r hL k f g η hf.1 hg.1 hη
  by_cases hn : Pair.Near f g
  · obtain ⟨E, hE, -, -⟩ := hR.2 0 ((ArtinGaloisProofs.a12_ht.tw_zero f g).2 hn)
    exact ⟨η, E, hη, by simpa [δ, if_pos hn] using hE⟩
  · obtain ⟨E, hE, -, -⟩ := hR.1 fun t ht' => by
      have := tw_shift hT f g hf hg t ht'
      subst this
      exact hn ((ArtinGaloisProofs.a12_ht.tw_zero f g).1 ht')
    exact ⟨η, E, hη, by simpa [δ, if_neg hn, Pi.one_def] using hE⟩

end ArtinGaloisProofs.a12_l1d
