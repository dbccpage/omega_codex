import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.StageDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Tower
import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.WittCoefficients
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.WeightTwist
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.StageTensor
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LadderDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
open MonoidAlgebra (single mapRingHom)
variable {p N n : ℕ} (j : ℕ) [NeZero j] [Fact p.Prime] [Stable p] {E : ImagQuad p} {L : ℕ → Fld E} {le : ∀ k, L k ≤ L 0} {S : (L 0).Lev}
  {W C α P : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [Field P] [CharP P p] [PerfectRing P p] [Algebra (ZMod p) P] [Algebra ℤ_[p] P] [Preorder C]
  (κ : ArtinAllFields.Pat.KroneckerClassFamily E W) {T : Tori le S (N + 1) n} {U : Levels C T.g}

omit [Stable p] in
theorem exists_wt {F : Fld E} (S : F.Lev) (N : ℕ) {A : Type} [CommRing A] (z : (p : A) ^ j = 0) : ∀ᶠ a : StageIndex₂ in StageUltrafilter₃, j ≤ a.1 + 1 ∧ ∀ f : ℤ_[p] →+* A,
    ∃ ε : Qt (S.Tor N) a.1 →* A, (∀ t, f ((F.side a.2).wt (R := ℤ_[p]) (S.st a.2) 1 t) = ε (toT S N a t)) ∧ ∀ t, ε (QuotientGroup.mk t) = f (S.flagWt N t) := by
  refine ArtinAllFields.Pat.eventually_stageUltrafilter_iff.2 (Nat.hyperfilter_le_atTop ((Filter.eventually_ge_atTop j).mono fun l le => ?_))
  have : ∀ᶠ m in NatHyperfilter, ∀ t, ∃ x, toT S N (l, m) t = QuotientGroup.mk x ∧ (p : ℤ_[p]) ^ j ∣ ((F.side m).wt (R := ℤ_[p]) (S.st m) 1 t).1 - (S.flagWt N x).1 :=
    Fld.eventually_forall fun t => ((toT_lim S l fun i m => t m i).and (S.flagWt_st (fun i m => t m i) j)).mono fun _ h => ⟨_, h⟩
  refine this.mono fun m h => ⟨le.trans l.le_succ, fun f => ?_⟩
  have eq {a b : ℤ_[p]} (d : (p : ℤ_[p]) ^ j ∣ a - b) : f a = f b := by simpa [z, sub_eq_zero] using map_dvd f d
  refine ⟨QuotientGroup.lift _ (f.toMonoidHom.comp ((Units.coeHom _).comp (S.flagWt N))) ?_, fun t => ?_, fun _ => rfl⟩
  · rintro _ ⟨x, rfl⟩
    simpa using eq ((pow_dvd_pow _ (by omega)).trans (dvd_sub_pow_of_dvd_sub (S.dvd_flagWt x) (l + 1)))
  · obtain ⟨x, e, d⟩ := h t
    rw [e]; exact eq d

theorem ev_stageModel (h : IsNeat T U) (V : LatMap p α T.g n) {lev : C → ℕ} (small : ∀ c, ∀ l ≥ lev c, (pw T.𝒬 l).toSubgroup ≤ U.U c) (φ : W →+* P)
    (E₀ I : Type) (i : ℕ) {k} (l : k ≤ n) :
    ∀ᶠ a : StageIndex₂ in StageUltrafilter₃, ∀ {χ : ∀ k, Qt ((S.above (le k)).Tor (N + 1)) a.1 →* Qt (S.Tor (N + 1)) i} {ι : ∀ k, E₀ → (L k).StageField a.2}
      {la : ∀ k, ArtinAllFields.Pat.StageIdeles (L k) a → I → P × Qt (S.Tor (N + 1)) i}
      (X : Stage n (fun k => (L k).side a.2) (fun k => (S.above (le k)).st a.2) ι (powerQuotientAut T.g a.1) T.c (stChr T a χ) la) sm cl
      (Z : letI := X.act; SphericalZetaLift (X.galLev k l) fun t U => φ (Zeta.kernel (κ (L k) a.2) (N + 1) (N + 1) t U))
      (u : I → Qt (S.Tor (N + 1)) i → ArtinAllFields.Pat.StageIdeles (L k) a → W) (w : W →+* TruncatedWittQuotient p j P),
      (∀ t, χ k (QuotientGroup.mk t) = QuotientGroup.mk (layerTorusNorm le S _ n k t)) → (∀ x, TruncatedWittQuotient.red p j _ (w x) = φ x) →
      (∀ x d, ArtinAllFields.Cx.IsClassFn ((S.above (le k)).st a.2) (u x d)) → (∀ x d z, φ (u x d z) = Finsupp.single (la k z x).2 (la k z x).1 d) →
      Nonempty (StageModel j κ (h.grid V l) (Pat.LayerCategory.lat C α p k) (lev ·.1) a (fun x d z => algebraMap W _ (u x d z)) (single · 1)
        (mapRingHom _ (TruncatedWittQuotient.red p j _)) (TruncatedWittQuotient.monos p j _ _) (fun x => single 1 (w x))
        (fun t => single (QuotientGroup.mk (layerTorusNorm le S _ n k t)) (w (algebraMap ℤ_[p] W ((S.above (le k)).flagWt _ t))))
        (X.toLayer l (powerQuotientLevels U a.1) (powerQuotientLatMap V a.1) sm cl Z)) := by
  classical
  have z : (p : TruncatedWittQuotient p j P) ^ j = 0 := by rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ j)) _), ZMod.natCast_self, map_zero]
  have snd {P : ℕ → Prop} (h : ∀ᶠ m in NatHyperfilter, P m) : ∀ᶠ a : StageIndex₂ in StageUltrafilter₃, P a.2 := ArtinAllFields.Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun _ => h)
  filter_upwards [exists_wt j (S.above (le k)) (N + 1) z, snd (agree_univ (N := N + 1) (S.above (le k)))]
  rintro a ⟨big, wt⟩ ag χ ι la X sm cl Z u w hχ hw cu hu
  obtain ⟨ε, hε, mk⟩ := wt (w.comp (algebraMap ℤ_[p] W))
  exact stageModel (b := QuotientGroup.mk' (pw T.𝒬 a.1).toSubgroup) j κ h l X QuotientGroup.mk_surjective (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun c m => (QuotientGroup.ker_mk' _).trans_le (small c _ m)) big ag w ((χ k).prod (ArtinAllFields.Pat.Qt.map a.1 (T.q k))) (fun _ => rfl) (fun _ => rfl) ε hε
    (fun t => (congrArg₂ single (hχ t) (mk t)).symm) cu (fun _ _ _ => by rw [hw, hu, Finsupp.single_apply]; try congr) (fun _ _ => (hw _).symm) sm cl Z

end ArtinAllFields.SphereSpectrum.Lim
