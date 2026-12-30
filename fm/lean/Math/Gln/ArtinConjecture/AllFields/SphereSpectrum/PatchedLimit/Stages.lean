import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.StageDefs
import Gln.ArtinConjecture.AllFields.Lifts.WordSequenceDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.ChainData
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.LettersIsogeny
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.StageModel
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Main
import Gln.ArtinConjecture.AllFields.SphereSpectrum.ZetaOperator
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LadderDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
open MonoidAlgebra (single mapRingHom)
variable {p N n s : ℕ} (j : ℕ) [NeZero j] [Fact p.Prime] [Stable p] {E : ImagQuad p} {L : ℕ → Fld E} {le : ∀ k, L k ≤ L 0} {S : (L 0).Lev}
  {W C α M : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CharP (ResidueField W) p] [Algebra (ZMod p) (ResidueField W)] [Preorder C] [Finite α]
  [CommGroup M] {κ : ArtinAllFields.Pat.KroneckerClassFamily E W} {T : Tori le S (N + 1) n} {U : Levels C T.g}

omit [Fact p.Prime] [Stable p] in
def _root_.ArtinAllFields.SphereSpectrum.Stage.map {K : ℕ → Type} [∀ k, Field (K k)] [∀ k, NumberField (K k)] {X : ∀ k, ArtinAllFields.Cx.Side p (K k)} {S c} {E D Q Y Y' : Type} [CommGroup D]
    [CommGroup Q] {ι : ∀ k, E → K k} {g} {τ : ∀ k, Torus (K k) N →* D × Q} {la} (T : Stage n X S ι g c τ la) (f : Y → Y') :
    Stage n X S ι g c τ fun k x => f (la k x) :=
  { T with ideleFunction_gal_invariant := fun k l σ x => congrArg f (T.ideleFunction_gal_invariant k l σ x), embedding_compat := fun k l x => congrArg f (T.embedding_compat k l x) }

theorem ncard_st {F : Fld E} (S : F.Lev) : ∃ b, ∀ᶠ m in NatHyperfilter, (S.st m).ncard ≤ b := by
  refine ⟨S.primes.card, S.bijOn_st.mono fun m h => ?_⟩
  rw [← h.ncard_eq, Set.ncard_coe_finset]

set_option maxHeartbeats 1600000 in
theorem exists_stages [OrderBot C] (std : κ.Std) (h : IsNeat T U) (V : LatMap p α T.g n) (Pr : GaloisLifts.Probes (OO W) le S (N + 1) n s)
    (am : ∀ k ≤ n, (S.above (le k)).Ample) (y : S.Tor (N + 1) →* M)
    (int : ∀ k ≤ n, (S.above (le k)).IsInterior fun t => y ((S.above (le k)).toTor S _ (le k) t)) :
    ∃ (b : ℕ → ℕ) (b' : ℕ → ℕ) (lev : C → ℕ) (ts : ℕ → C → List (S.Tor (N + 1))), (∀ k ≤ n, ∀ c, ∀ t ∈ ts k c, y t ≠ 1) ∧ ∀ i : ℕ,
    ∃ la : ∀ k, Fin s → Qt (S.Tor (N + 1)) i → ∀ a, ArtinAllFields.Pat.StageIdeles (L k) a → StageRing W (GaloisLifts.TorOf le S (N + 1) k) a.1,
    (∀ k ≤ n, ∀ x d, ArtinAllFields.Pat.Approx ({g | QuotientGroup.mk (layerTorusNorm le S _ n k (Pr.t k g x)) = d}.indicator fun g =>
      algebraMap (OO W) _ (Pr.lift (Pr.a k g x))) (la k x d)) ∧
    ∀ᶠ a : StageIndex₂ in StageUltrafilter₃, ∃ Y : ∀ k ≤ n, Pat.Layer p (mono (Qt (S.Tor (N + 1)) i) (ResidueField W)) (Pat.LayerCategory C α p k) (Fin s),
      (∀ k (l : k < n), Nonempty (Pat.LayerLinkData (Y k l.le) (Y (k + 1) l) (Pat.LinkCategory.down C α p k) (Pat.LinkCategory.up C α p k) (Pat.LinkCategory.gen C α p k) (b k))) ∧
      (∀ k l c, SmithTheory.Bdd (1 : Module.End (MonoidAlgebra (ResidueField W) (Qt (S.Tor (N + 1)) i)) ((Y k l).X.obj c)) (b' k)) ∧
      (∀ k l c, Pat.Isog ((ts k c.1).map fun t : S.Tor (N + 1) => single (t : Qt (S.Tor (N + 1)) i) (1 : ResidueField W) - 1).prod ((Y k l).ι c)) ∧
      ∀ k (l : k ≤ n) (w : W →+* TruncatedWittQuotient p j (ResidueField W)), (∀ x, TruncatedWittQuotient.red p j _ (w x) = residue W x ^ p ^ (n - k)) →
        Nonempty (StageModel j κ (h.grid V l) (Pat.LayerCategory.lat C α p k) (lev ·.1) a (la k · · a) (single · 1) (mapRingHom _ (TruncatedWittQuotient.red p j _)) (TruncatedWittQuotient.monos p j _ _)
          (fun x => single 1 (w x))
          (fun t => single (QuotientGroup.mk (layerTorusNorm le S _ n k t)) (w (algebraMap ℤ_[p] W ((S.above (le k)).flagWt _ t)))) (Y k l)) := by
  choose lev small using fun c => Filter.eventually_atTop.1 (eventually_power_subgroup_le (h.isOpen c))
  choose! ts ne iso using fun k l => exists_isog (S.above (le k)) (am k l).hypU (y := y.comp ((S.above (le k)).toTor S _ (le k)).toMonoidHom) (int k l)
  choose cs hcs using fun k => ncard_st (S.above (le k))
  have all {P : ℕ → StageIndex₂ → Prop} (h : ∀ k ≤ n, ∀ᶠ a in StageUltrafilter₃, P k a) : ∀ᶠ a in StageUltrafilter₃, ∀ k ≤ n, P k a := (Set.finite_Iic n).eventually_all.2 h
  obtain ⟨bs, bd, bound⟩ : ∃ bs bd, ∀ᶠ a : StageIndex₂ in StageUltrafilter₃, ∀ k ≤ n, ((S.above (le k)).st a.2).ncard ≤ bs ∧ ArtinAllFields.Cx.deg ((L k).StageField a.2) ≤ bd :=
    ⟨(Finset.Iic n).sup cs, (Finset.Iic n).sup fun k => (L k).d, all fun k l => ArtinAllFields.Pat.eventually_stageUltrafilter_iff.2 <| .of_forall fun _ => ((hcs k).and (L k).deg_st).mono
      fun _ h => ⟨Finset.le_sup_of_le (Finset.mem_Iic.2 l) h.1, Finset.le_sup_of_le (Finset.mem_Iic.2 l) h.2.le⟩⟩
  refine ⟨fun _ => SmithTheory.bound (N + 1) bs bd, fun _ => (SmithTheory.exists_bdd_one (N + 1) bs bd).choose, lev,
    fun k c => (List.replicate (p ^ (n - k) * p ^ (lev c + 1)) ((ts k).map ((S.above (le k)).toTor S _ (le k)))).flatten,
    fun k l c => List.forall_mem_flatten.2 fun _ m => List.eq_of_mem_replicate m ▸ List.forall_mem_map.2 (ne k l), fun i => ?_⟩
  obtain ⟨Y, φ, v, u, lc, app, res⟩ := exists_pieces Pr i
  obtain ⟨fr, hfr⟩ : ∃ fr : ℕ → W →+* ResidueField W, ∀ k x, fr k x = residue W x ^ p ^ (n - k) :=
    ⟨fun k => (iterateFrobenius _ p (n - k)).comp (residue W), fun _ _ => rfl⟩
  refine ⟨_, fun k _ => app k, ?_⟩
  filter_upwards [bound, all iso, all res, Filter.eventually_all.2 fun k : Set.Iic n => ev_stageModel j κ h V small (fr k) std.E₀ (Fin s) i (k := k) k.2,
    exists_stage h i lc (fun g => (std.range g).1) (ι := fun m k => algebraMap std.E₀ ((L k).StageField m)) fun _ _ => std.toQb _ _]
  rintro a bound iso res model ⟨χ, ψ, hχ, hψ, neat, ⟨X⟩⟩
  replace X := X.map (v a)
  let _ := X.act
  have sc (k) : SMulCommClass (Cyc p k) std.E₀ ((L k).StageField a.2) := ⟨fun σ e x => by rw [Algebra.smul_def, Algebra.smul_def, smul_mul', X.ι_gal]⟩
  choose Z ker using fun k l => exists_zetaOperator_isKerOf (N + 1) std (L k) a.2 (X.galLev k l) (fr k)
  have sm (k) : SmithTheory.Smooth ((S.above (le k)).st a.2) (stChr T a χ k) := IsLocallyConstant.comp (toT_smooth _ a) ((χ k).prod (ArtinAllFields.Pat.Qt.map a.1 (T.q k)))
  have cl (k) := ArtinAllFields.Pat.cls_toCl a fun q => v a (ψ k q)
  refine ⟨fun k l => X.toLayer l (powerQuotientLevels U a.1) (powerQuotientLatMap V a.1) (sm k) (cl k) (Z k l), fun k l => ?_,
    fun k l => X.bdd_toLayer _ _ neat l _ _ _ (bound k l).1 (bound k l).2, fun k l c => ?_, fun k l w hw => ?_⟩
  · refine X.rung l _ _ neat (sm k) (sm (k + 1)) (cl k) (cl (k + 1)) (Z k l.le) (Z (k + 1) l) (fun k l => (bound k l).1) (fun k l => (bound k l).2)
      (isBase std _ _ ((fr (k + 1)).comp std.e.toRingHom)) sc ?_ (ker (k + 1) l)
    have e (x) : fr (k + 1) x ^ p = fr k x := by rw [hfr, hfr, ← pow_mul, ← pow_succ]; congr 2; omega
    convert ker k l.le using 1
    exacts [MonoidHom.ext fun _ => e _, funext fun _ => e _]
  · have := charP_of_injective_algebraMap' (ResidueField W) (A := MonoidAlgebra (ResidueField W) (Qt (S.Tor (N + 1)) i)) p
    have e := iso k l ((MonoidAlgebra.of (ResidueField W) _).comp (χ k)) (X.toPts l (powerQuotientLevels U a.1) c.1) (lev c.1 + 1)
      (fun t (z : _ = _) => Subtype.ext (show QuotientGroup.mk (ArtinAllFields.Pat.Qt.map a.1 (T.q k) (toT _ _ a t)) = _ by rw [z, map_one]; rfl))
      (by rintro ⟨⟨⟨x⟩⟩, _⟩; exact Subtype.ext ((QuotientGroup.eq_one_iff _).2 ⟨_, small c.1 _ le_rfl ⟨x, rfl⟩, rfl⟩))
      (SmithTheory.permRep (X.θ l (powerQuotientLevels U a.1) c.1) ((MonoidAlgebra.of _ _).toHomUnits.comp ((MonoidHom.fst _ _).comp (stChr T a χ k))))
      fun t f x => congrArg (_ * f ·) ((Equiv.symm_apply_eq _).2 (inv_mul_cancel_left _ x).symm)
    rw [prod_repeat, List.map_map]
    simp only [Function.comp_def, MonoidAlgebra.single_pow, one_pow]
    simp only [MonoidHom.comp_apply, hχ] at e
    exact e
  exact model ⟨k, l⟩ X (sm k) (cl k) (Z k l) (fun x d z => u k x d a (ArtinAllFields.Pat.toCl _ a z).out) w (hχ k) (fun x => by rw [hw, hfr])
    (fun x d => ArtinAllFields.Pat.cls_toCl a fun q => u k x d a q.out) fun x d z => by rw [hfr, res k l, ← hψ k l, QuotientGroup.out_eq']

end ArtinAllFields.SphereSpectrum.Lim
