import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.SumOfCharacters
import Gln.ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.Prerequisites
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
open NumberField Filter ArtinGalois.Aut ArtinGalois.Pair
open LocalCorrespondence (lf WD)
open WeilDeligneDictionary (FinPar ptOf)
open AutomorphicRepresentationsGL (plE)
namespace ArtinSoluble.X.ConductorStepBounds.Bridge

theorem dict : WeilDeligneDictionary.WeilDeligneDictionary₂ := (AutomorphicRepComparison.automorphicHypotheses_of_assumption ModusPonensForm.ga1).df

theorem conj_of_tr {x n} {V U : WD x n} (h : V.tr = U.tr) : ∃ X : GL (Fin n) ℂ, ∀ w, U.ρ w * X.val = X.val * V.ρ w := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  let z (V : WD x n) : WD x n := { V with N := 0, nil := .zero, rel := by simp }
  have c (V) := (((WeilDeligneDictionary.flat x M).2 n).1 (z V)).2.2.1
  have := (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 ((c V).trans ((congrArg M.ch h).trans (c U).symm))
  rw [WeilDeligneDictionary.support_par_of_monodromy_eq_zero M _ rfl, WeilDeligneDictionary.support_par_of_monodromy_eq_zero M _ rfl] at this
  exact (((WeilDeligneDictionary.pIso x M n).1 _ _).2 this).imp fun _ h => h.2

variable {f k : CharactersWithLocalConditions.Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] (s : f ≃+* F) {σ : k ≃+* K}
  {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r)

theorem tr_of_sup {w n m} {V : WD (lf w) n} {U : WD (lf w) m} {φ ψ} (hV : FinPar σ w V φ) (hU : FinPar σ w U ψ) (e : SymmetricPowerDeduction.Loc.sup φ = SymmetricPowerDeduction.Loc.sup ψ) :
    V.tr = U.tr := by
  obtain ⟨M, h, E⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k K σ w
  rw [← hV M h E, ← hU M h E] at e
  refine (?_ : ∀ y (h : M.pt = y), SymmetricPowerDeduction.Loc.sup (h ▸ M.par V : WeilDeligneTheory.Par y) = SymmetricPowerDeduction.Loc.sup (h ▸ M.par U : WeilDeligneTheory.Par y) → V.tr = U.tr) _ h e
  rintro _ rfl e
  have c {n} (V) := (((WeilDeligneDictionary.flat _ M).2 n).1 V).2.2.1
  ext u
  simpa [LocalCorrespondence.LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero₃] using congrFun ((c V).symm.trans (((LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).2 e).trans (c U))) (M.θ u)

variable (r) in
structure OfForm (φ : RamanujanSelberg.Form F) (ρ : AutomorphicRepresentationsGL.Cusp f (Fin φ.n)) : Prop where
  rep : ∃ π, ArtinGalois.Par.RepOf φ π ∧ AutomorphicRepComparison.IsRepresentationOfModelCuspForm r s π ρ
  unit : ρ.Unitary
  sat : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ.φ (AutomorphicTensorProduct.sat (ρ.loc (plE s v)))
  ex : ∀ v, ∃ V, HasFiniteLocalParameter r v φ.φ V
  par : ∀ v V, HasFiniteLocalParameter r v φ.φ V ↔ FinPar s v V (ρ.par (ptOf s v))

include L in
theorem exists_form (φ : RamanujanSelberg.Form F) (sp : Sph φ.φ) : ∃ ρ, OfForm s r φ ρ := by
  obtain ⟨l, l₂, -⟩ := ArtinGalois.EJ.jLent_holds
  obtain ⟨⟨π, hπ⟩, br⟩ := ArtinGalois.ComparisonReductions.finitePlaceComparisonOfLocalGlobal_holds l₂ l F φ sp
  obtain ⟨ρ, lk⟩ := (AutomorphicRepComparison.tLc (AutomorphicRepComparison.automorphicHypotheses_of_assumption ModusPonensForm.ga1) a ε r L f F s _).1 π hπ.1
  obtain ⟨ψ, par⟩ := lk.ex
  have ex (v) : HasFiniteLocalParameter r v φ.φ (ψ.fin v) := (((lk.rc ψ).2 par).1 v).imp fun τ h => ⟨(br π hπ v τ).2 h.1, h.2⟩
  refine ⟨ρ, ⟨π, hπ, lk⟩, lk.uni.1 hπ.2.1, hπ.2.2.mono fun v ⟨b, h, q⟩ => ?_, fun v => ⟨_, ex v⟩, fun v V => ?_⟩
  · obtain rfl := ((lk.sat v b).1 q).2; exact h
  obtain ⟨τ, hτ, i⟩ := ex v
  have G := (dict.ex f F s v φ.n).2
  obtain ⟨P, hP⟩ := (G (r _ _ τ)).1
  have iso := ((G _).2 P hP).2.2
  obtain rfl := ((G _).2 _ (par.1 v)).2.1 _ ((iso _).2 i)
  exact ⟨fun ⟨υ, h, j⟩ => (((G _).2 _ ((iso _).2 ((L.2.2.inj _ _ τ υ).1 (ArtinGaloisProofs.FormLocalComponentsFinite.loc_uniq φ.pos hτ h)))).2.2 V).2 j, fun h => ⟨τ, hτ, (iso V).1 h⟩⟩

variable (r) in
structure OfSum (S : RamanujanSelberg.RealIsobaricSum F) (A : AutomorphicTensorProduct.Isob f) : Prop where
  mem : ∃ ρ : ∀ i, AutomorphicRepresentationsGL.Cusp f (Fin (S.f i).n), (∀ i, OfForm s r (S.f i) (ρ i)) ∧ A = Finset.univ.val.map fun i => AutomorphicTensorProduct.cf (ρ i) (S.f i).pos
  unit : AutomorphicTensorProduct.Unit A
  sat : ∀ᶠ v in cofinite, 0 ∉ AutomorphicTensorProduct.satI A (plE s v) ∧ ∀ m, ps (AutomorphicTensorProduct.satI A (plE s v)) m = isobaricSumDatum S v m
  par : ∀ v {m} (V : WD (lf v) m), IsobaricHasFiniteParameter r v S V ↔ FinPar s v V (LocalLanglandsCorrespondence.parI (ptOf s v) A)

include L in
theorem exists_sum {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) : ∃ A, OfSum s r S A := by
  choose ρ h using fun i => exists_form s L _ (hS.2 i)
  have x0 : ∀ i, S.x i = 0 := hS.1
  have bind {β : Type} (g : AutomorphicTensorProduct.CF f → Multiset β) : (Finset.univ.val.map fun i => AutomorphicTensorProduct.cf (ρ i) (S.f i).pos).bind g = ∑ i, g (AutomorphicTensorProduct.cf (ρ i) (S.f i).pos) :=
    Multiset.bind_map ..
  refine ⟨_, ⟨ρ, h, rfl⟩, Multiset.forall_mem_map_iff.2 fun i _ => (h i).unit, (eventually_all.2 fun i => (h i).sat).mono fun v q => ?_, fun v m V => ?_⟩
  · rw [AutomorphicTensorProduct.satI, bind]
    refine ⟨ArtinGaloisProofs.WeakTransferDataEquality.zero_sum _ _ fun i _ => ArtinGaloisProofs.WeakTransferDataEquality.sat_zero (S.f i).cusp.ne (q i), fun m => ?_⟩
    simp [ArtinGaloisProofs.WeakTransferDataEquality.ps_sum, isobaricSumDatum, cuspFormDatum, x0, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ (q _)]
  have key (U : ∀ i, WD (lf v) (S.f i).n) (u : ∀ i, HasFiniteLocalParameter r v (S.f i).φ (U i)) := (dict.lc f F s v).1 _ _ U S.x _ m V fun i => ((h i).par v _).1 (u i)
  choose U u using fun i => (h i).ex v
  refine Iff.trans ⟨fun ⟨U, u, q⟩ => (key U u).2 q, fun q => ⟨U, u, (key U u).1 q⟩⟩ (iff_of_eq (congrArg _ (.trans ?_ (bind _).symm)))
  exact Finset.sum_congr rfl fun i _ => by rw [x0]; exact (by simp [SymmetricPowerDeduction.Loc.shift] : ∀ P : WeilDeligneTheory.Par (ptOf s v), SymmetricPowerDeduction.Loc.shift 0 P = P) _

theorem absNorm_placeEquiv₂ (v) : Ideal.absNorm (plE s v).asIdeal = Ideal.absNorm v.asIdeal :=
  Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv s) (Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv s).surjective v.asIdeal).symm).toEquiv

variable {s} [Algebra F K] {h : f ≤ k} (sq : ∀ x, σ (AutomorphicRepresentationsGL.incl h x) = algebraMap F K (s x))
include sq

theorem liesOver_placeEquiv (w : RamanujanSelberg.Pl K) : AutomorphicRepresentationsGL.PlaceLiesOver₆ h (plE s (w.under (𝓞 F))) (plE σ w) := Ideal.ext fun x =>
  iff_of_eq (congrArg (· ∈ w.asIdeal) (RingOfIntegers.ext (sq x) :
    RingOfIntegers.mapRingEquiv σ (RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x) = algebraMap (𝓞 F) _ (RingOfIntegers.mapRingEquiv s x)))

theorem under_placeEquiv (w : RamanujanSelberg.Pl K) : AutomorphicTensorProduct.und h (plE σ w) = plE s (w.under (𝓞 F)) := (AutomorphicTensorProduct.placeBelow_eq_iff₃ h _ _).2 (liesOver_placeEquiv sq w)

theorem inertiaDeg_placeEquiv (w : RamanujanSelberg.Pl K) : AutomorphicTensorProduct.fd h (plE σ w) = w.asIdeal.inertiaDeg (𝓞 F) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  rw [AutomorphicTensorProduct.fd, under_placeEquiv sq, absNorm_placeEquiv₂, absNorm_placeEquiv₂, ← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal,
    Nat.log_pow (HeightOneSpectrum.one_lt_absNorm _)]

theorem wbc {S S' A A'} (o : OfSum s r S A) (o' : OfSum σ r S' A') (e : EqAtAlmostAllPlaces (isobaricSumDatum S') (res K (isobaricSumDatum S))) : AutomorphicTensorProduct.WBC h A A' := by
  have t : Tendsto (AutomorphicTensorProduct.und h) cofinite cofinite := .cofinite_of_finite_preimage_singleton fun v =>
    (BaseChangeAndInduction.ov h v).finite_toSet.subset fun _ m => BaseChangeAndInduction.mem_placesOver₆.2 m
  filter_upwards [(plE σ).symm.injective.tendsto_cofinite.eventually (o'.sat.and e), ((plE s).symm.injective.tendsto_cofinite.comp t).eventually o.sat] with w
  obtain ⟨w, rfl⟩ := (plE σ).surjective w
  simp only [Function.comp, under_placeEquiv sq, inertiaDeg_placeEquiv sq, Equiv.symm_apply_apply]
  refine fun p q => ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps p.1.1 (by simp [q.1]) fun m pos => ?_
  rw [p.1.2, p.2 m pos, res, ← q.2]; simp [ps, pow_mul]

variable {w : RamanujanSelberg.Pl K} {j : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w)} (ov : j.Over) {m : ℕ} {V : WD (lf (w.under (𝓞 F))) m} {φ} (hV : FinPar s _ V φ)
include ov hV

theorem exists_res : ∃ U, WD.IsRes j V U ∧ FinPar σ w U (AutomorphicRepresentationsGL.resP _ _ (WeilDeligneTheory.mv (ptOf s (w.under (𝓞 F))) (ptOf σ w)) φ) := by
  obtain ⟨U, hU⟩ := (dict.ex k K σ w m).1 _ (((dict.dim.2.2 f k F K h s σ sq).2 _ _ φ (liesOver_placeEquiv sq w)).trans (((dict.ex f F s _ m).2 V).2 _ hV).1)
  obtain ⟨P, rfl⟩ := Function.surjective_eval (β := fun u => WeilDeligneTheory.Par (WeilDeligneTheory.ptV f u)) _ φ
  refine ⟨U, dict.res f k F K h s σ sq P (fun u => AutomorphicRepresentationsGL.resP _ _ (WeilDeligneTheory.mv (WeilDeligneTheory.ptV f (AutomorphicTensorProduct.und h u)) (WeilDeligneTheory.ptV k u)) (P (AutomorphicTensorProduct.und h u))) (fun u u' o => ?_) _ w j m V U ov hV ?_, hU⟩
  · obtain rfl := (AutomorphicTensorProduct.placeBelow_eq_iff₃ h _ _).2 o; rfl
  · rw [under_placeEquiv sq]; exact hU

theorem exists_restricted_finiteParameter {ψ : WeilDeligneTheory.Par (ptOf σ w)} (e : SymmetricPowerDeduction.Loc.sup ψ = SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.resP _ _ (WeilDeligneTheory.mv (ptOf s (w.under (𝓞 F))) (ptOf σ w)) φ)) :
    ∃ V', ArtinGalois.SupportRestrictionCharacters.IsResS j V V' ∧ FinPar σ w V' ψ := by
  obtain ⟨U, ⟨X, -, x⟩, hU⟩ := exists_res sq ov hV
  obtain ⟨n, V', p⟩ : ∃ n, ∃ V' : WD _ n, FinPar σ w V' ψ := ⟨_, (dict.ex k K σ w _).1 ψ rfl⟩
  have t := tr_of_sup hU p e.symm
  obtain rfl : m = n := by simpa [WD.tr] using congrFun t 1
  obtain ⟨Y, y⟩ := conj_of_tr t
  exact ⟨V', ⟨Y * X, fun u' u i => (SemiconjBy.mul_left (y u').symm (x u' u i).symm).symm⟩, p⟩

end ArtinSoluble.X.ConductorStepBounds.Bridge
