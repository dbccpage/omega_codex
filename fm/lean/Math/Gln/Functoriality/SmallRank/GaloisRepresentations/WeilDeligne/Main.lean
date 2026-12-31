import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.GaloisCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.LambdaProduct
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ClassGroupChebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.SplitPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalNormCompatibility
section
open scoped Matrix Classical Kronecker
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory
open SymmetricPowerDeduction in
def HodgeTateEquivalent (R : Rest) : Prop := ∀ (ι : PrimeWithPadicComplexIso) (K : TotallyRealSubfield) (r : MatrixGaloisRep ι K), ∃ ρ : Rep r.n (Ql ι.l),
  (∀ g : GG K, (ρ g).val = r.ρ g) ∧ (R.IsHT r ↔ PadicHodge.isHodgeTateAboveEll K.K ρ) ∧
    ∀ v, R.HT r v = PadicHodge.ht K.K ρ (ι.e.symm.toRingHom.comp v.embedding)
theorem HodgeTateEquivalent.ok {R : Rest} (h : HodgeTateEquivalent R) : HodgeTateCompatible R := fun ι K r =>
  let ⟨ρ, a, b, c⟩ := h ι K r; ⟨ρ, a, b.1, c⟩
namespace S
variable {p : ℕ} [Fact p.Prime] (hX : T.Trans p) (hL : T.HodgeTateDeRhamProperties p)
include hL in
theorem ht_eq {n} {k : Fld} {r : Rep n (Ql p)} (hr : IsHom (Gal k) r) (h : isHodgeTateAboveEll k r) {τ : k →+* Ql p}
    {j : Qb →+* Ql p} (hj : ∀ a : k, j a = τ a) {M}
    (hM : HasHT ((Gal k).comap (PadicHodge.res j)) (fun γ => r (PadicHodge.res j γ)) 1 M) : ht k r τ = M :=
  Multiset.ext.2 fun i => ((ht_spec hL hr h hj).2 i).trans (hM i).symm
include hX hL in
theorem ht_move {n} {k k' : Fld} (hk : k ≤ k') [FiniteDimensional ℚ k'] {r r' : Rep n (Ql p)}
    (hr : IsHom (Gal k) r) (hr' : IsHom (Gal k') r') (X : GL (Fin n) (Ql p))
    (e : ∀ g ∈ Gal k', r' g = X * r g * X⁻¹) (h : isHodgeTateAboveEll k r) : isHodgeTateAboveEll k' r' ∧ ∀ (τ' : k' →+* Ql p) (τ : k →+* Ql p),
      (∀ a : k, τ' ⟨a, hk a.2⟩ = τ a) → ht k' r' τ' = ht k r τ := by
  have key := fun j : Qb →+* Ql p => (hL.res n ((Gal k).comap (PadicHodge.res j)) ((Gal k').comap (PadicHodge.res j))
    (fun γ => r (PadicHodge.res j γ)) (fun γ => r' (PadicHodge.res j γ)) X 1 ((isOpen_Gal k').preimage (hX.inj j).2.1)
    (fun γ hγ => by simpa using Gal_anti hk hγ) fun γ hγ => by simpa using e _ hγ).2.2.2.1 (h j)
  refine ⟨fun j => (key j).1, fun τ' τ hτ => ?_⟩
  obtain ⟨j, hj⟩ := exists_ext' k' τ'
  exact ht_eq hL hr' (fun j => (key j).1) hj (((key j).2 1 _).1
    (by simpa using (ht_spec hL hr h fun a => (hj ⟨a, hk a.2⟩).trans (hτ a)).2))
open SymmetricPowerDeduction in
theorem hom_of {ι : PrimeWithPadicComplexIso} {K} {r : MatrixGaloisRep ι K} {ρ : Rep r.n (Ql ι.l)} (h : ∀ g : GG K, (ρ g).val = r.ρ g) :
    IsHom (CharactersWithLocalConditions.Gal K.K) ρ := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, h ⟨a, ha⟩, h ⟨b, hb⟩, ← map_mul]; exact h ⟨_, mul_mem ha hb⟩)
end S
open S SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
variable {R : Rest} (hD : T.GaloisWeilDeligneProperties R) (hX : ∀ l [Fact l.Prime], PadicHodge.T.Trans l) (hL : ∀ l [Fact l.Prime], PadicHodge.T.HodgeTateDeRhamProperties l)
  (hR : HodgeTateEquivalent R)
include hD hX hL hR
theorem weilDeligneRep_hodgeTate_iso : ∀ {ι K} (r r' : MatrixGaloisRep ι K), r.IsContinuousRep → r'.IsContinuousRep → r.Iso r' →
    (∀ v, ¬ Dv v ι.l → (world R).WD r v = (world R).WD r' v) ∧
    ((world R).IsHT r → (world R).IsHT r' ∧ ∀ v, (world R).HT r v = (world R).HT r' v) := by
  intro ι K r r' c c' i
  refine ⟨hD.iso r r' c c' i, fun h => ?_⟩
  obtain ⟨ρ, a1, a2, a3⟩ := hR ι K r
  obtain ⟨ρ', b1, b2, b3⟩ := hR ι K r'
  obtain ⟨n, σ⟩ := r
  obtain ⟨n', σ'⟩ := r'
  obtain ⟨A, B, h1, h2, h3⟩ := i
  obtain rfl : n = n' := by
    have := congrArg Matrix.trace h1
    rw [Matrix.trace_mul_comm, h2] at this
    simpa using this.symm
  have := K.fd
  obtain ⟨k1, k2⟩ := ht_move (hX ι.l) (hL ι.l) le_rfl (hom_of a1) (hom_of (r := ⟨n, σ'⟩) b1) ⟨B, A, h2, h1⟩
    (fun g hg => Units.ext (by
      change (ρ' g).val = B * (ρ g).val * A
      rw [a1 ⟨g, hg⟩, b1 ⟨g, hg⟩, mul_assoc, h3, ← mul_assoc, h2, one_mul])) (a2.1 h)
  exact ⟨b2.2 k1, fun v => (a3 v).trans ((k2 _ _ fun _ => rfl).symm.trans (b3 v).symm)⟩
theorem weilDeligneRep_hodgeTate_res : ∀ {ι F K} (h : F ≤ K) (r : MatrixGaloisRep ι F), r.IsContinuousRep →
    (∀ w, ¬ Dv w ι.l → (world R).WD (r.res h) w =
      restrictParameter h (.inl (finitePlaceBelow h w)) (.inl w) ((world R).WD r (finitePlaceBelow h w))) ∧
    ((world R).IsHT r → (world R).IsHT (r.res h) ∧
      ∀ w, (world R).HT (r.res h) w = (world R).HT r (w.comap (incl h))) := by
  intro ι F K hle r c
  refine ⟨hD.res hle r c, fun h => ?_⟩
  obtain ⟨ρ, a1, a2, a3⟩ := hR ι F r
  obtain ⟨ρ', b1, b2, b3⟩ := hR ι K (r.res hle)
  have := K.fd
  obtain ⟨k1, k2⟩ := ht_move (hX ι.l) (hL ι.l) hle (hom_of a1) (hom_of b1) 1
    (fun g hg => Units.ext (by simpa using (b1 ⟨g, hg⟩).trans (a1 ⟨g, Gal_anti hle hg⟩).symm)) (a2.1 h)
  refine ⟨b2.2 k1, fun w => (b3 w).trans ((k2 _ _ fun a => congrArg ι.e.symm ?_).trans (a3 _).symm)⟩
  have : NumberField.InfinitePlace.mk (w.embedding.comp (incl hle)) = w.comap (incl hle) := by
    rw [← NumberField.InfinitePlace.comap_mk, NumberField.InfinitePlace.mk_embedding]
  rw [← this]
  rcases NumberField.InfinitePlace.embedding_mk_eq (w.embedding.comp (incl hle)) with e | e
  · rw [e]; rfl
  · rw [e, emb_real]; rfl
theorem weilDeligneRep_hodgeTate_tensor : ∀ {ι K} (r r' : MatrixGaloisRep ι K), r.IsContinuousRep → r'.IsContinuousRep →
    (∀ v, ¬ Dv v ι.l → (world R).WD (r.kroneckerTensorProduct r') v = tenP ((world R).WD r v) ((world R).WD r' v)) ∧
    ((world R).IsHT r → (world R).IsHT r' → (world R).IsHT (r.kroneckerTensorProduct r') ∧ ∀ v, (world R).HT (r.kroneckerTensorProduct r') v =
      ((world R).HT r v).bind fun a => ((world R).HT r' v).map (a + ·)) := by
  intro ι K r r' c c'
  refine ⟨hD.ten r r' c c', fun h h' => ?_⟩
  obtain ⟨ρ, a1, a2, a3⟩ := hR ι K r
  obtain ⟨ρ', b1, b2, b3⟩ := hR ι K r'
  obtain ⟨τ, d1, d2, d3⟩ := hR ι K (r.kroneckerTensorProduct r')
  have key := fun j : Qb →+* Ql ι.l => ((hL ι.l).tens r.n r'.n ((CharactersWithLocalConditions.Gal K.K).comap (PadicHodge.res j))
    (fun γ => ρ (PadicHodge.res j γ)) (fun γ => ρ' (PadicHodge.res j γ)) (fun γ => τ (PadicHodge.res j γ)) fun γ hγ => by
      rw [a1 ⟨_, hγ⟩, b1 ⟨_, hγ⟩]; exact d1 ⟨_, hγ⟩).2.2 (a2.1 h j) (b2.1 h' j)
  refine ⟨d2.2 fun j => (key j).1, fun v => ?_⟩
  obtain ⟨j, hj⟩ := exists_ext' K.K (ι.e.symm.toRingHom.comp v.embedding)
  refine (d3 v).trans ((ht_eq (hL ι.l) (hom_of d1) (fun j => (key j).1) hj ((key j).2 1 _ _
    (ht_spec (hL ι.l) (hom_of a1) (a2.1 h) hj).2 (ht_spec (hL ι.l) (hom_of b1) (b2.1 h') hj).2)).trans ?_)
  rw [← a3, ← b3]; rfl
end WeilDeligneTheory
end
end
section
open SymmetricPowerDeduction
namespace WeilDeligneTheory
theorem monodromy_and_kummer_and_steinberg : T.Weil ∧ T.BrauerNesbitt ∧ T.Dec ∧ T.Brauer ∧ T.ParFacts ∧ T.ClebschGordanParameter ∧ T.GrothendieckMonodromyTheorem ∧ T.TrGood ∧ T.Psi ∧ GaloisComparison.Kummer ∧
    (∀ m, 0 < m → T.SteinbergProperties m ∧ T.ChrFin m) ∧ (∀ m, T.Tame' m) ∧ ∀ m, AutomorphyLiftingStatement.IndLift m :=
  ⟨weil, bn, character_decomposition, brauer, P.parFacts, P.parTen, groth, trGood, psi', kummer, fun m h => ⟨spFacts m h, chrFin h⟩,
    tame', indLift⟩
theorem mainCFT (hc : CFT) : T.Rec ∧ T.Hecke := ⟨rec' hc weil, hecke' hc weil⟩
theorem numberTheoreticInputs_of_cft_chebotarev (hc : CFT) (h : Cheb) (ha : SolvableExtPrescribedCompletions) : GaloisComparison.NumberTheoryFacts :=
  nt h ha hc.gr (hecke' hc weil) (rec' hc weil) weil kummer
theorem mainEps (hc : CFT) (hD : DeligneEpsilonExistsUnique₂) (h5 : Del511) : T.Eps ∧ T.EpsLoc ∧ T.ParEps :=
  ⟨E.eps' hD (rec' hc weil) psi' trGood, E.epsLoc hD (rec' hc weil) psi' trGood h5, E.parEps hD psi'⟩
theorem mainLoc (hc : CFT) (hD : DeligneEpsilonExistsUnique₂) (h5 : Del511) (R : Rest) :
    LocalFacts (world R) ∧ AutomorphicComparison.LocalFactorShape (world R) ∧ ∀ x, (locOf x).Laws :=
  have h := (mainEps hc hD h5).2.1
  ⟨localFacts weil h R, localShape_world weil h R, fun x => laws_fin weil x h⟩
theorem mainGal (h : Cheb) (hT : ∀ l [Fact l.Prime], PadicHodge.T.Tate l) (hX : ∀ l [Fact l.Prime], PadicHodge.T.Trans l)
    (hL : ∀ l [Fact l.Prime], PadicHodge.T.HodgeTateDeRhamProperties l) {R : Rest} (hR : HodgeTateEquivalent R) (hA : ArtinMapCompatible R)
    (h1 : ∀ K v, R.par (R.one K) v = {((loc K v).one, 0)}) (G : GalFacts (world R)) : GalFacts (world R) :=
  have hD := galoisWeilDeligneProperties_of_chebotarev (chebotarev h) R
  { G with
    wd_iso := weilDeligneRep_hodgeTate_iso hD hX hL hR, wd_res := weilDeligneRep_hodgeTate_res hD hX hL hR, weilDeligne_tensor := weilDeligneRep_hodgeTate_tensor hD hX hL hR,
    wd_twist := weilDeligneRep_twist hD hA, wd_irr := irred_of_weilDeligneRep_eq_singleton hD, cheb := chebotarev_iso_of_eventually_weilDeligneRep_eq hD, artinCharacter_rank := rank_artin_character hA,
    artin := artin_induction_parameters hD hA h1, sen := fun r r' v _ _ => S.sen hT hX hL hR.ok r r' v }
theorem mainSerre (hc : CFT) (h : Cheb) (hA : LocAlg) (hT : ∀ l [Fact l.Prime], PadicHodge.T.Tate l)
    (hX : ∀ l [Fact l.Prime], PadicHodge.T.Trans l) (hL : ∀ l [Fact l.Prime], PadicHodge.T.HodgeTateDeRhamProperties l) {R : Rest} (hR : HodgeTateEquivalent R) :
    GaloisComparison.Serre (world R) := serre hc (chebotarev h) hA hT hX hL hR.ok
structure WeilDeligneInputs : Prop where
  lr : LocRec
  le : LocEx
  gr : GlobRec
  ge : GlobEx
  cheb : Cheb
  d41 : DeligneEpsilonExistsUnique₂
  deligneEpsilonTheorem : Del511
  la : LocAlg
theorem WeilDeligneInputs.classFieldTheory_of_inputs (h : WeilDeligneInputs) : CFT := classFieldTheory_of_rec_of_existence h.lr h.le h.gr h.ge
theorem localFacts_localShape_weilDeligne (h : WeilDeligneInputs) : CFT ∧ CharactersWithLocalConditions.Chebotarev ∧ SolvableExtPrescribedCompletions ∧ CMCharacterExistence ∧ GaloisComparison.NumberTheoryFacts ∧ T.Rec ∧ T.Hecke ∧ T.Eps ∧
    T.EpsLoc ∧ T.ParEps ∧ (∀ x, (locOf x).Laws) ∧
    ∀ R, LocalFacts (world R) ∧ AutomorphicComparison.LocalFactorShape (world R) ∧ T.GaloisWeilDeligneProperties R :=
  have c := h.classFieldTheory_of_inputs
  have e := mainEps c h.d41 h.deligneEpsilonTheorem
  ⟨c, chebotarev h.cheb, solvableExtPrescribedCompletions_of_cft_of_cheb c h.cheb, cmCharacterExistence_of_cft c, numberTheoreticInputs_of_cft_chebotarev c h.cheb (solvableExtPrescribedCompletions_of_cft_of_cheb c h.cheb), (mainCFT c).1, (mainCFT c).2,
    e.1, e.2.1, e.2.2, fun x => laws_fin weil x e.2.1,
    fun R => ⟨(mainLoc c h.d41 h.deligneEpsilonTheorem R).1, (mainLoc c h.d41 h.deligneEpsilonTheorem R).2.1, galoisWeilDeligneProperties_of_chebotarev (chebotarev h.cheb) R⟩⟩
end WeilDeligneTheory
end
