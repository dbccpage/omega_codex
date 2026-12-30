import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.GaloisDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Paths.Geometry
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open ArtinSoluble RankInduction₂
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

structure Path (I 𝔷 𝔶 : Ideal (𝒰 O D.K n)) (S : D.K.Lev) where
  (Λ Λ' : Type)
  [ring : CommRing Λ] [dom : IsDomain Λ] [normal : IsIntegrallyClosed Λ] [ring' : CommRing Λ'] [dom' : IsDomain Λ']
  ι : Λ →+* Λ'
  inj : Function.Injective ι
  π : 𝒰 O D.K n →+* Λ
  π' : 𝒰 O D.K n →+* Λ'
  dat : ∀ r, π' (data O _ n r) = ι (π (data O _ n r))
  rep : ∀ r, π' (toRep O _ n r) = ι (π (toRep O _ n r))
  flagged : Cond.all O n {} S ≤ RingHom.ker π'
  z : PrimeSpectrum Λ
  (c x : PrimeSpectrum Λ')
  z_eq : z.1.comap π = 𝔷
  c_le : c.1.comap ι ≤ z.1
  x_le : x.1.comap ι ≤ z.1
  coll : RankInduction₂.Inner I (c.1.comap π') 𝔶
  seed : RankInduction₂.Nice (Cond.all O n { zero := .univ, modp := True } S) (x.1.comap π') 𝔶

open LocusPaths in
theorem LocusPaths.Model.path {B : Type} [CommRing B] [Algebra O B] [IsRegularLocalRing B] {v W} {j : Fin n} {a b} (M : LocusPaths.Model O B W v a b (𝔶.comap (toLoc O D.K n)))
    (ad : Adj j a b) (out : Gal.Out (Gal.up v.1) b a) {S} (U : IsUnobstructed₃ 𝔶 S) {𝔷} (le : 𝔷 ≤ 𝔶) (pr : 𝔷.IsPrime) (sol : sols O n S ≤ 𝔷)
    (loc : 𝔷.comap (toLoc O D.K n) = M.𝔩.comap M.f) : Nonempty (Path (Cond.coll { wt := W } v j 𝔶 S) 𝔷 𝔶 S) := by
  obtain ⟨Λ, _, _, φ, β, g, e, H⟩ := M.germ U.smooth
  have := RegularLocalRings.isDomain Λ
  have := RegularLocalRings.ufd Λ
  have ge := sup_le sol (Ideal.map_le_iff_le_comap.2 ((Ideal.comap_mono bot_le).trans loc.ge))
  have lz : M.𝔩.map β ≤ 𝔷.map φ := Ideal.map_le_iff_le_comap.2 (M.onto.forall.2 fun r m => by rw [Ideal.mem_comap, e]; exact Ideal.mem_map_of_mem φ (loc.ge m))
  have wz : φ (uS O D.K n).w ∈ 𝔷.map φ := by
    rw [show φ (uS O D.K n).w = β M.w from (congrArg (·.w) (M.loc_eq e)).trans (congrArg β M.form.w_eq)]; exact lz (Ideal.mem_map_of_mem _ mem_right)
  have wm := IsLocalRing.le_maximalIdeal (g.isPrime pr ge le).ne_top wz
  obtain ⟨π, s, q, alg, co⟩ := exists_forget φ (fun r m => g.zero (Ideal.mem_sup_left m)) wm
  obtain ⟨_, hm⟩ := H M.co.m (.inr le_rfl)
  obtain ⟨Λ', _, _, _, ι, inj, un, lift⟩ := exists_compl (M.𝔪.map β)
  obtain ⟨π', fl, dat, rep, u⟩ := M.exists_flagged_of_toLoc_eq ad out (S := S) (ι.comp π) (ι.comp β) (fun r m => (congrArg ι (s m)).trans ι.map_zero)
    (fun o => congrArg ι (by simpa [alg] using (e (algebraMap O _ o)).symm)) ι.map_zero
    ((congrArg (·.toLoc.map ι) q).trans (congrArg (fun P => RankInduction₂.Loc.map ι { P with w := 0 }) (M.loc_eq e)))
    ((un _).2 (mt (hm _).1 M.co.wm)) fun u => (un _).1 u ((hm _).2 mem_right)
  have top (x : PrimeSpectrum Λ') : x.1.comap π' ≤ 𝔶 := fun r m => by_contra fun k =>
    (co _ wm).le (x := r) (fun i => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m (u r (i.map ι)))) (g.unit.2 k)
  have ex {c} (m : c ∈ M.𝔪) : ∃ x : PrimeSpectrum Λ', x.1.comap ι ≤ 𝔷.map φ ∧ ∀ r, ι (β r) ∈ x.1 ↔ r ∈ M.div c := by
    obtain ⟨a, b⟩ := H (M.co.one c) (.inl (M.div_le c))
    obtain ⟨x, e⟩ := lift _ (Ideal.map_mono (M.div_le' m)) a
    exact ⟨x, e.le.trans ((Ideal.map_mono (M.div_le c)).trans lz), fun r => (SetLike.ext_iff.1 e _).trans (b r)⟩
  obtain ⟨x, x_le, hx⟩ := ex (zero_mem _)
  obtain ⟨c, c_le, hc⟩ := ex mem_right
  exact ⟨{
    Λ, Λ', ι, inj, π, π', dat, rep, c, x, c_le, x_le
    flagged := fl.all_le rfl (by simp [Across]) (.inr ⟨rfl, id⟩) (by simp)
    z := ⟨_, g.isPrime pr ge le⟩
    z_eq := (co _ wz).trans (Ideal.ext fun _ => g.mem_prime pr ge le)
    coll := fl.coll ad hc (top c)
    seed := fl.seed hx (top x) }⟩

theorem exists_path (σ : CharacterOrdering D n) {v} {j : Fin n} (h : (σ.blk b).IsStep v j) {S₀} (U₀ : IsUnobstructed₃ 𝔶 S₀) :
    ∃ 𝔷₀ : Ideal (𝒰 O D.K n), 𝔷₀.IsPrime ∧ sols O n S₀ ≤ 𝔷₀ ∧ 𝔷₀ ≤ 𝔶 ∧ IsCross ((uS O D.K n).toLoc.map (Ideal.Quotient.mk 𝔷₀)) v j ∧
      ∀ S, IsUnobstructed₃ 𝔶 S → ∀ 𝔷 ≤ 𝔶, 𝔷.IsPrime → sols O n S ≤ 𝔷 → 𝔷.comap (toLoc O D.K n) = 𝔷₀.comap (toLoc O D.K n) →
        Nonempty (Path ((σ.blk b).coll v j 𝔶 S) 𝔷 𝔶 S) := by
  obtain ⟨a, c, ad, out, free⟩ : ∃ a c, LocusPaths.Adj j a c ∧ Gal.Out (Gal.up v.1) c a ∧ ((σ.blk b).wt v a = none ∨ (σ.blk b).wt v c = none) := by
    cases Gal.up v.1
    exacts [⟨j.succ, j.castSucc, .inr ⟨rfl, rfl⟩, j.castSucc_lt_succ, h.2.symm⟩, ⟨j.castSucc, j.succ, .inl ⟨rfl, rfl⟩, j.castSucc_lt_succ, h.2⟩]
  obtain ⟨B, _, _, _, ⟨M⟩⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B), IsRegularLocalRing B ∧ Nonempty (LocusPaths.Model O B (σ.blk b).wt v a c (𝔶.comap (toLoc O D.K n))) := by
    have pr := U₀.smooth.prime
    have := Smo.isCompleteNoetherianLocal_quotient_of_le U₀.smooth.mem le_rfl pr
    have := FlaggedLoci.local_mk (O := O) 𝔶
    have := RankInduction₂.Rep.local_comp (Ideal.Quotient.mkₐ O 𝔶) (toLoc O D.K n)
    rw [show 𝔶.comap (toLoc O D.K n) = RingHom.ker ((Ideal.Quotient.mkₐ O 𝔶).comp (toLoc O D.K n)) from Ideal.ext fun _ => (Ideal.Quotient.eq_zero_iff_mem (I := 𝔶)).symm]
    exact ⟨MvPowerSeries (LocusPaths.Var n (DistinguishedWildPrimes D)) O, inferInstance, inferInstance, inferInstance, LocusPaths.exists_model ad D.f1 (lt_of_lt_of_le (by positivity) (D.le_locDeg D.L_le_K D.K_le_F v.2)) h.1
      (fun u m i => by simp [CharacterOrdering.blk, RankInduction₂.blk, m]) free _ (LociLemmas.loc_of (S := S₀) ((le_sup_left.trans U₀.ge).trans (LociLemmas.ker_mk 𝔶).ge))
      fun u m g i => by rw [AlgHom.comp_apply, FlaggedLoci.toLoc_δ]; exact Ideal.Quotient.eq.2 (U₀.ge (Ideal.mem_sup_right (Ideal.subset_span ⟨u, m, g, i, rfl⟩)))⟩
  obtain ⟨Λ, _, _, φ, β, g, e, H⟩ := M.germ U₀.smooth
  obtain ⟨𝔷₀, pr, sol, le, loc⟩ : ∃ 𝔷₀ : Ideal _, 𝔷₀.IsPrime ∧ sols O n S₀ ≤ 𝔷₀ ∧ 𝔷₀ ≤ 𝔶 ∧ 𝔷₀.comap (toLoc O D.K n) = M.𝔩.comap M.f := by
    obtain ⟨pr, k⟩ := H M.co.l (.inl le_rfl)
    exact ⟨_, pr.comap φ, fun r m => Ideal.ker_le_comap φ (g.zero (Ideal.mem_sup_left m)),
      fun r m => by_contra fun u => pr.ne_top (Ideal.eq_top_of_isUnit_mem _ m (g.unit.2 u)), by ext; simp only [Ideal.mem_comap, ← e, k]⟩
  refine ⟨𝔷₀, pr, sol, le, ?_, fun S U 𝔷 le pr sol e => M.path ad out U le pr sol (e.trans loc)⟩
  obtain ⟨γ, e⟩ : ∃ γ : B →+* 𝒰 O D.K n ⧸ 𝔷₀, ∀ r, γ (M.f r) = Ideal.Quotient.mk 𝔷₀ (toLoc O D.K n r) :=
    ⟨_, M.f.toRingHom.liftOfSurjective_comp_apply M.onto ⟨(Ideal.Quotient.mk 𝔷₀).comp (toLoc O D.K n).toRingHom,
      fun r m => Ideal.Quotient.eq_zero_iff_mem.2 (loc.ge (Ideal.ker_le_comap M.f m))⟩⟩
  rw [M.loc_eq e]
  exact M.cross ad γ (M.onto.forall.2 fun r => by rw [e, Ideal.Quotient.eq_zero_iff_mem]; exact SetLike.ext_iff.1 loc r)

end ArtinAllFields.EF.Sh.AutomorphicLocus
