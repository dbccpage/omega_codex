import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FirstPatching
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Stages
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.LevelColimit
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.Main
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.Ladders.LadderTheorem
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableCategory.Instance
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
open MonoidAlgebra (single mapRingHom)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p}

local instance completeNoetherianLocal_iwasawa {O Γ : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] : CA.IsCNL (Iwasawa O Γ) := {}

theorem layer [Stable p] {j N e : ℕ} [NeZero j] {F : Fld E} {S : F.Lev} {O Γ P κ κ' J K α : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ]
    [IsFiniteZpModule p Γ] [CommRing P] [CharP P p] [PerfectRing P p] [Algebra (ZMod p) P] [Field κ] [IsAlgClosed κ] [CharP κ p] [IsCoef p (WittVector p κ)]
    [Field κ'] [IsAlgClosed κ'] [CharP κ' p] [Algebra (ZMod p) κ'] [SmallCategory J] [SmallCategory K] {y : (ℕ → Iwasawa O Γ) →+* κ} {a : O →+* P}
    {ι : κ →+* κ'} {ξ : (∀ i : ℕ × ℕ, MonoidAlgebra P (Qt Γ i.2)) →+* κ'} (hξ : ∀ f, ξ (fun i => mapRingHom _ a (proj (pw Γ i.2) (f i.1))) = ι (y f))
    {ν : S.Tor N →ₜ* Γ} {T} (hT : GaloisLifts.IsTaylor (CyclicPatchedModules.movedPointPullback y ν) T) {Y : OperatorCalculus.Cx (Iwasawa O (S.Tor N))} {Z : α → End Y} {G : Grid (S.Tor N) J} {v : J ⥤ K}
    (L : ∀ i, Pat.Layer p (mono (Qt Γ i) P) K α)
    (M : ∀ i, ∃ (x : Pt O (S.Tor N) (MonoidAlgebra (TruncatedWittQuotient p j P) (Qt Γ i))) (c : ℤ_[p] →+* MonoidAlgebra (TruncatedWittQuotient p j P) (Qt Γ i)),
      (∀ t, x (of _ t) = c (S.flagWt _ t) * TruncatedWittQuotient.monos p j P (Qt Γ i) (QuotientGroup.mk (ν t ^ p ^ e), 1)) ∧
      (∀ μ, mapRingHom _ (TruncatedWittQuotient.red p j P) (x μ) = mapRingHom _ a (proj (pw Γ i) (push _ ν μ)) ^ p ^ e) ∧
      Nonempty (Model j G Z v (mapRingHom _ (TruncatedWittQuotient.red p j P)) (TruncatedWittQuotient.monos p j P _) x (L i)))
    (z : ℕ → List α) {w : ℕ → End Y} (m : OperatorCalculus.Summand T (OperatorCalculus.seq w)) (he : ∀ a, w a = ((z a).map Z).prod)
    (riesz : OperatorCalculus.Riesz ((residue _).comp T) (OperatorCalculus.seq w)) (np : ∀ n > 0, Subsingleton (m.P.X n)) :
    (∀ c, Pat.Fitting (Pat.patchedOperator₂ ξ (fun i => L i.2) (z ∘ Prod.fst) (v.obj c))) ∧ ∃ E : LinearComplexDiagram (TruncatedWittQuotient p j κ') J,
      Nonempty (Tens G (.id _) ((OperatorCalculus.tens ((mapCoeff _ ((TruncatedWittQuotient.mk p j κ').comp (WittVector.map ((iterateFrobenius κ' p e).comp ι)))).comp
        (S.onFlags (WittVector p κ) N))).cx.obj m.P) E) ∧ Nonempty (Pat.Shows ξ (fun i => L i.2) (z ∘ Prod.fst) v (E.cx (p ^ j) (TruncatedWittQuotient.teich p j κ'))) := by
  choose x c xo xr M using M
  obtain ⟨ξ', red, mon⟩ := exists_second_lift p j ξ
  set f := (TruncatedWittQuotient.mk p j κ').comp (WittVector.map ((iterateFrobenius κ' p e).comp ι))
  set g := (mapCoeff _ f).comp (S.onFlags (WittVector p κ) N)
  have res (μ) : TruncatedWittQuotient.red p j κ' (aug _ _ (g μ)) = ι (WittVector.constantCoeff (aug _ _ μ)) ^ p ^ e := by
    obtain ⟨b, k⟩ := S.dvd_onFlags μ
    simp only [g, RingHom.comp_apply, eq_add_of_sub_eq k, map_add, map_mul, map_natCast, CharP.cast_eq_zero κ' p, zero_mul, zero_add, aug_mapCoeff]; rfl
  have : IsLocalHom g := ⟨fun μ u => (Iwasawa.isUnit_iff μ).2 (WittVector.isUnit_of_coeff_zero_ne_zero _ fun k =>
    ((u.map (aug _ _)).map (TruncatedWittQuotient.red p j κ')).ne_zero (by simp [res, k, NeZero.ne p]))⟩
  refine second (fun i : ℕ × ℕ => (M i.2).some) (fun _ => TruncatedWittQuotient.isThick_monos ..) red mon z Prod.fst he m riesz np g (fun t => ?_) fun μ => ?_
  · have k := mon (fun i => (QuotientGroup.mk (ν t ^ p ^ e), 1)) (Units.map ι.toMonoidHom ((CyclicPatchedModules.base (CyclicPatchedModules.movedPointPullback y ν)).chr t) ^ p ^ e)
      (((congrArg ξ (by ext1; simp)).trans (ξ.map_pow _ _)).trans (congrArg (· ^ p ^ e) (hξ fun _ => push O ν (of O t))))
    have u := RingHom.congr_fun (padicIntHom_unique (ξ'.comp (RingHom.pi fun i => c i.2))) (S.flagWt N t)
    rw [show (ξ' fun i => x i.2 (of O t)) = _ from ((congrArg ξ' (by exact funext fun i => xo i.2 t)).trans (ξ'.map_mul _ _)).trans (congrArg₂ _ u k)]
    refine (congrArg g (hT.chr t)).trans ?_
    simp only [g, RingHom.comp_apply (mapCoeff _ f), Algebra.smul_def, map_mul, S.onFlags_algebraMap, S.onFlags_of, mapCoeff_algebraMap, mapCoeff_of, map_padicIntHom₂]
    rw [mul_left_comm, mul_assoc]; simp only [f, RingHom.comp_apply (TruncatedWittQuotient.mk p j κ'), WittVector.map_teichmuller]; rfl
  simp only [res, hT.res, xr]
  exact (congrArg (· ^ p ^ e) (hξ fun n => push O ν (μ n))).symm.trans (ξ.map_pow _ _).symm

set_option maxHeartbeats 1000000 in
theorem _root_.ArtinAllFields.Pat.KroneckerClassFamily.Std.hasLadders {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] {κ : ArtinAllFields.Pat.KroneckerClassFamily E W} (std : κ.Std) :
    GaloisLifts.HasLadders (ArtinAllFields.Pat.real κ) := by
  intro L le S N n s T am hπ _ last ν rot K _ _ _ _ I ⟨r, Pr, z, y, part⟩ j j0
  have : NeZero j := ⟨j0⟩
  have : Stable p := by apply GammaSpaceModel.stable; exact (L 0).odd
  have : CharP (ResidueField W) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff (p : W)).2 (PComplete.mem_maximalIdeal p W))
  have := ZMod.algebra (ResidueField W) p
  obtain ⟨T', U, neat, V, fills⟩ := exists_levels T hπ last ν rot
  obtain ⟨P, _, _, _, _, _, a, K', _, _, _, _, ι, ξ, pt, hξ⟩ := exists_second p y
  obtain ⟨b, b', lev, ts, ne, st⟩ := exists_stages j std neat V Pr am (CyclicPatchedModules.base y).chr fun k l => by
    simp only [← Pt.chr_pull]; exact (part k l).interior
  choose la ap st using st
  choose Ω big st using fun i => (st i).exists_mem
  choose Y rung bdd isog M using fun i (x : Ω i) => st i x x.2
  choose φ η hφ hη using fun i => exists_first p (Qt (S.Tor (N + 1)) i) a (big i)
  have pt₁ (i) := Pat.patchable_const (p := p) (η i) (φ i) (hη i)
  have keep (i) := Pat.projective_const (η i) (φ i) (hη i)
  choose x v hx one df using fun k l => (part k l).cuts
  choose m min using fun k l => OperatorCalculus.exists_summand (one k l).cuts.riesz
  choose fit C tens shows using fun k l => layer hξ (hx k l) (fun i => .pat (pt₁ i) (keep i) (Y i · k l))
    (fun i => first_witt ((S.above (le k)).toTor S _ (le k)) (fun b => (Pr.smooth k).comp fun f => Pr.lift (f b)) (continuous_pi_iff.1 (Pr.cont k))
      (ap i k l) (hφ i) (hη i) (pt₁ i) (keep i) _ (M i · k l)) z (m k l) (fun _ => congrArg List.prod List.map_map)
    (one k l).cuts.riesz fun d h => ((df k l).top _ (min k l)).elim fun _ t => t.above d ((Int.neg_natCast_le_natCast _ 0).trans_lt h)
  obtain ⟨La, ch⟩ := Pat.exists_ladder pt (fun k l i => .pat (pt₁ i.2) (keep i.2) (Y i.2 · k l)) (z ∘ Prod.fst)
    (fun k l => ⟨⟨b' k, fun i c => Pat.pat.bdd_one _ (bdd i.2 · k l c)⟩, fun c => by
      refine ⟨_, ?_, fun i => Pat.pat.isog (η i.2) (fun x => ((Y i.2 x k l).lι.isHom c).deg) (isog i.2 · k l c)⟩
      refine ne_of_eq_of_ne (.trans (congrArg ξ (funext fun i => ?_)) (hξ fun _ => ((ts k c.1).map (of (OO W) · - 1)).prod)) ((map_ne_zero ι).2 ?_)
      · refine (map_list_prod ((η i.2).comp (Pi.constRingHom _ _)) _).trans ?_
        simp only [map_list_prod, List.map_map, Function.comp_def, map_sub, map_one, proj_of, MonoidAlgebra.mapRingHom_single]
        exact congrArg _ (List.map_congr_left fun t _ => congrArg (· - 1) ((hη i.2 _ 1).trans (by rw [map_one])))
      refine (map_list_prod (CyclicPatchedModules.base y) _).trans_ne (List.prod_ne_zero ?_)
      rw [List.map_map, List.mem_map]
      exact fun ⟨t, h, e⟩ => ne k l c.1 t h (Units.ext (by rwa [Function.comp_apply, map_sub, map_one, sub_eq_zero] at e)),
      fun c => fit k l (c.1, .star _)⟩)
    fun k l => ⟨b k, fun i => ⟨.pat _ _ fun x => (rung i.2 x k l).some⟩⟩
  obtain ⟨X, hX⟩ := exists_isLayers ι La
  exact ⟨K', _, ‹_›, ‹_›, ι, X, fun k l e => hX k l j (fills k l e) (m k l) (min k l) (one k l) (df k l) _ (Fld.Lev.onFlags_bijective _) _ (tens k l).some
    (ch k l j _ (shows k l).some)⟩

end ArtinAllFields.SphereSpectrum.Lim
