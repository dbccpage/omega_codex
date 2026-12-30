import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CorrespondenceLoci
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicity
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
noncomputable section
namespace ArtinAllFields.EF.MC.SheetLoci
open ArtinSoluble ArtinSoluble.CA IsLocalRing RankInduction₂ Filter Sh.SolutionCorrespondence
open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls} {S : D.K.Lev}

variable (S) in
def LiesOnSheet {R : Type} [CommRing R] [IsCNL R] (P : Gal.GPt D.K n R) (𝔰 : Ideal R) : Prop := S.IsDeep ∧ S.Large ∧ Sh.IsRep S P ∧ Sh.IsSeedAt S P 𝔰 ∧ (p : R) ≠ 0 ∧
  (∀ j, ∃ 𝔯 ≤ 𝔰, 𝔯.IsPrime ∧ ∀ i, P.t i ∈ 𝔯 ↔ i ≠ j) ∧ ∀ v ∉ S.primes, P.η v = 0

theorem exists_on {𝔶 : Ideal (𝒰 W D.K n)} (y : IsBase A 𝔶) (b : ℕ) : ∀ᶠ S in high A, ∀ {R : Type} [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] [Algebra W R]
    (f : 𝒰 W D.K n →ₐ[W] R), Function.Surjective f → RingHom.ker f = (RankInduction₂.blk D b).locus 𝔶 S → ∃ (P : Gal.GPt D.K n R) (𝔰 : _), LiesOnSheet S P 𝔰 ∧
      (pointData P).hom W = f.comp (data W D.K n) ∧ P.t = ((uS W D.K n).map f).t ∧ P.x = ((uS W D.K n).map f).x := by
  filter_upwards [Sh.SolutionCorrespondence.exists_seed y b, (y.eventually_isUnobstructed.and far_isLevel).filter_mono (inf_le_left : high A ≤ _),
    show ∀ᶠ S in high A, S.Large from mem_inf_of_right (mem_principal_self _)] with S seed ⟨U, _, dp⟩ lg R _ _ _ _ f su ker
  have : IsLocalHom f := ⟨(IsLocalHom.of_surjective f.toRingHom su).1⟩
  have lo : IsLocalHom (algebraMap W R) := ⟨fun a u => by rw [← f.commutes] at u; simpa using (u.of_map f _).map (Ser.const W)⟩
  have a : (RankInduction₂.blk D b).At 𝔶 := U.at_of_std (std_blk b ∅)
  have le := (U.nice a).ge.trans ker.ge
  obtain ⟨P, t, x, rep, dat, z⟩ := Sh.SolutionCorrespondence.exists_rep f le
  obtain ⟨𝔰, s, ind⟩ := seed f.toRingHom su ker P t x
  refine ⟨P, 𝔰, ⟨dp, lg, rep, s, fun e => (U.p_mem a).1 (ker.le ((map_natCast f p).trans e)), ind, z⟩, ?_, t, x⟩
  have := RankInduction₂.Rep.local_comp f (data W D.K n)
  refine (congrArg (Dat.hom W) (Eq.symm ?_)).trans (Dat.hom_map _)
  refine Dat.ext ?_ (funext₃ dat.δ) (funext dat.η) (funext₂ dat.a)
  exact (congrArg (fun d : Dat D.K n _ => f d.w) map_data).trans (le (Ideal.mem_sup_right (Ideal.subset_span Cond.Eqn.w)))

variable [Algebra ℤ_[p] W] {𝔶 : Ideal (𝒰 (OO W) D.K n)}

theorem sheet_le (U : IsUnobstructed₃ 𝔶 S) (b : ℕ) : Cond.locus {} 𝔶 S ≤ (RankInduction₂.blk D b).locus 𝔶 S :=
  locus_mono (ideal_le (by simp) subset_rfl rfl) le_rfl U U ⟨by simp, by simp⟩ (U.at_of_std (std_blk b ∅))

theorem eventually_rich_on_sheet (ord : Ordinary) (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ (𝔣 : RankInduction₂.Frame W n S) (𝔫 : Sh.Num D.K) {B : Type} [CommRing B] [IsCNL B] [IsDomain B]
    [Algebra ℤ_[p] B] (g : 𝒰 (OO W) D.K n →+* B), IsLocalHom g → Cond.locus {} 𝔶 S ≤ RingHom.ker g → 𝔫.MultiplicityLowerBound (eig 𝔣 (g.comp (data _ D.K n).toRingHom)) ⊥ := by
  filter_upwards [exists_on y (n + 1), y.eventually_isUnobstructed.filter_mono (inf_le_left : high A ≤ _)] with S on U 𝔣 𝔫 B _ _ _ _ g lg le
  have a : (RankInduction₂.blk D (n + 1)).At 𝔶 := U.at_of_std (std_blk _ ∅)
  obtain ⟨R, _, _, _, _, _, _, f, _, su, ker⟩ := exists_ring (U.nice a).prime (le_sup_left.trans (U.nice a).ge) (U.p_mem a).1
  obtain ⟨Q, 𝔰, ⟨dp, large, -, s, h0, ind, -⟩, -, t', x'⟩ := on f su ker
  obtain ⟨P, t, x, rep, dat, -⟩ := Sh.SolutionCorrespondence.exists_rep f ((U.nice a).ge.trans ker.ge)
  have l := RankInduction₂.Rep.local_comp f (data _ D.K n)
  have sol := (sols_le_ker f).1 (le_sup_left.trans ((U.nice a).ge.trans ker.ge))
  have rel := (rel₀_le_ker (S := S) (f.comp (data _ D.K n))).2 (by
    exact (congrArg (fun d : RankInduction₂.Dat D.K n (𝒰 (OO W) D.K n) => (∀ v i, RankInduction₂.IsChar fun g => f (d.δ v g i)) ∧
      ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, f (d.η v i) = 0) map_data).mpr ⟨sol.chr, fun v h => congrFun (sol.η_zero v h)⟩)
  rw [locus_sheet, ← ker] at le
  obtain ⟨φ, rfl⟩ : ∃ φ : R →+* B, φ.comp f.toRingHom = g := ⟨f.toRingHom.liftOfSurjective su ⟨g, le⟩, RingHom.liftOfRightInverse_comp ..⟩
  have : IsLocalHom φ := ⟨su.forall.2 fun a u => (lg.1 a u).map f⟩
  let d := f.toRingHom.comp (data _ D.K n).toRingHom
  have : IsLocalHom d := ⟨l.1⟩
  have := s.prime
  have := Sh.SolutionCorrespondence.fFinite f su
  rw [t', ← t] at ind
  have r := (𝔫.rich_and_mult_bot_eq_top_of_seed ord D.f1 dp large rep (eig_of 𝔣 d dat rel) (𝔭 := ⊥) (isSeedAt_map (f := .id R) (𝔰 := 𝔰) Function.surjective_id s (t.trans t'.symm) (x.trans x'.symm))
    bot_le h0 (fun j e => (U.t_mem a j).1 (ker.le ((congrFun t j).symm.trans e))) fun j => (ind j).imp fun _ h => ⟨h.2.1, bot_le, h.1, h.2.2⟩).1
  change 𝔫.MultiplicityLowerBound (eig 𝔣 (φ.comp d)) ⊥
  intro 𝒜 h k
  rw [𝔫.mult_map dp rep.p_mem (eig_small 𝔣 d) h φ (by rw [eig_map]; exact ⟨fun _ _ => rfl, rfl, rfl⟩) (fun _ _ _ => by rw [← eig_map]; rfl) ⊥ (eig_small 𝔣 (φ.comp d))]
  exact (r 𝒜 h k).trans (𝔫.mult_mono dp rep.p_mem (eig_small 𝔣 d) h bot_le le_rfl)

theorem between (ord : Ordinary) (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ (𝔣 : RankInduction₂.Frame W n S) (𝔫 : Sh.Num D.K),
    (∀ (R : Type) [CommRing R] [IsCNL R] [IsDomain R] [Algebra ℤ_[p] R] [Algebra (OO W) R] [FFinite p R] (P : Gal.GPt D.K n R) 𝔰, LiesOnSheet S P 𝔰 →
      𝔫.MultiplicitySumUpperBound ⊤ (eig 𝔣 ((pointData P).hom (OO W)).toRingHom) ⊥ → Simple 𝔣 𝔫 (RingHom.ker ((pointData P).hom (OO W)))) →
    ∀ 𝔮 ≥ Cond.locus {} 𝔶 S, 𝔮.IsPrime → (p : 𝒰 (OO W) D.K n) ∉ 𝔮 → (∀ J, rel₀ (OO W) n S ≤ J → J ≤ RankInduction₂.hecke 𝔮 → ∀ (Λ : Type) [CommRing Λ] [IsCNL Λ] [IsDomain Λ] [Algebra ℤ_[p] Λ] (g : 𝕋 (OO W) D.K n →+* Λ),
      IsLocalHom g → RingHom.ker g = J → 𝔫.MultiplicityLowerBound (eig 𝔣 g) ⊥ → 𝔫.MultiplicitySumUpperBound ⊤ (eig 𝔣 g) ⊥ ∧ 𝔫.MultiplicitySumUpperBound ⊥ (eig 𝔣 g) ⊥) →
    ∀ J ∈ Set.Icc (RankInduction₂.hecke (Cond.locus {} 𝔶 S)) (RankInduction₂.hecke 𝔮), J.IsPrime → Simple 𝔣 𝔫 J := by
  filter_upwards [exists_on y (n + 1), y.eventually_isUnobstructed.filter_mono (inf_le_left : high A ≤ _), eventually_rich_on_sheet ord y] with S on U rich 𝔣 𝔫 sim 𝔮 le pr h0 poor J hJ _
  rw [locus_sheet] at rich le hJ
  have a : (RankInduction₂.blk D (n + 1)).At 𝔶 := U.at_of_std (std_blk _ ∅)
  have so : sols _ n S ≤ _ := le_sup_left.trans (U.nice a).ge
  obtain ⟨R, _, _, _, _, _, _, f, lf, su, ker⟩ := exists_ring (U.nice a).prime so (U.p_mem a).1
  obtain ⟨B, _, _, _, _, _, _, g, lg, -, rfl⟩ := exists_ring pr (so.trans le) h0
  obtain ⟨P, 𝔰, h, e, -⟩ := on f su ker
  rw [← ker] at rich le hJ so
  have l := RankInduction₂.Rep.local_comp f (data _ D.K n)
  have sol := (sols_le_ker f).1 so
  have rel : rel₀ _ n S ≤ RankInduction₂.hecke (RingHom.ker f) := (rel₀_le_ker (S := S) (f.comp (data _ D.K n))).2 (by
    exact (congrArg (fun d : RankInduction₂.Dat D.K n (𝒰 (OO W) D.K n) => (∀ v i, RankInduction₂.IsChar fun g => f (d.δ v g i)) ∧
      ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, f (d.η v i) = 0) map_data).mpr ⟨sol.chr, fun v h => congrFun (sol.η_zero v h)⟩)
  have := Sh.SolutionCorrespondence.fFinite f su
  have s := sim R P 𝔰 h
  rw [e] at s
  have l' : IsLocalHom (g.toRingHom.comp (data _ D.K n).toRingHom) := ⟨(RankInduction₂.Rep.local_comp g (data _ D.K n)).1⟩
  have p1 := poor _ rel (Ideal.comap_mono le) R (f.toRingHom.comp (data _ D.K n).toRingHom) ⟨l.1⟩ rfl (rich 𝔣 𝔫 f.toRingHom ⟨lf.1⟩ le_rfl)
  have p2 := poor _ (rel.trans (Ideal.comap_mono le)) le_rfl B _ l' rfl (rich 𝔣 𝔫 g.toRingHom ⟨lg.1⟩ le)
  exact (s p1.1).simple_of_poor_specialisation _ p2.2 hJ.1 hJ.2
end ArtinAllFields.EF.MC.SheetLoci
