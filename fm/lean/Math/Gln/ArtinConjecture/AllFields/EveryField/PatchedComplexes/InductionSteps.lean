import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Purity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.HighLevel
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.WeakLinkFormula
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Interior
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Statement
namespace ArtinAllFields.EF
open Pat (OO)
open RankInduction₂ IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime] {W₀ W L R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W]
  [Module.Finite W₀ W] [CommRing R] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 (OO W) D.K n)}

namespace Sh.AutomorphicLocus
variable {S S₁ : D.K.Lev} {𝔣 : RankInduction₂.Frame W n S} {𝔫 : Num D.K} {Z : Set (𝔣.Ops 𝔫)} {z : L → 𝔣.polys Z} {𝔭 𝔠 𝔰 𝔷 Y I : Ideal (𝒰 (OO W) D.K n)}

theorem HeckeValueRing.thU [IsDomain R] (K : HeckeValueRing Z (RankInduction₂.hecke Y)) (π : 𝒰 (OO W) D.K n →+* R) (G : K.H →+* R) (hG : ∀ a, G (K.h a) = π (data _ _ n a))
    (d : Den K.h (RankInduction₂.hecke 𝔠)) (ge : Y ≤ RingHom.ker π) (le : RingHom.ker π ≤ 𝔠) {T : 𝔣.polys Z} {a b} (h : 𝔣.ThU Y T.1 a b) : π a = π b * G (K.θ T) := by
  obtain ⟨a', b', nb, e⟩ := d (K.θ T)
  have := ge (h _ _ (K.th.2 e))
  simp only [RingHom.mem_ker, map_sub, map_mul, ← hG, ← e] at this
  exact mul_left_cancel₀ (a := G (K.h b')) (fun z => nb (le ((hG _).symm.trans z))) (by linear_combination this)

variable (A 𝔶 S) in
structure High : Prop where
  base : IsBase A 𝔶
  level : D.IsLevel A.set S
  deep : S.IsDeep
  large : S.Large
  unob : IsUnobstructed₃ 𝔶 S
  off : ∀ {𝔣 : RankInduction₂.Frame W n S} {𝔫 𝔭}, 𝔣.IsLine 𝔫 (RankInduction₂.hecke (Cond.locus {} 𝔶 S)) → RankInduction₂.Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶 → Off 𝔣 (RankInduction₂.hecke (Cond.locus {} 𝔶 S)) 𝔭
  interior : Purity₃.Interior S (RankInduction₂.hecke (Cond.locus {} 𝔶 S))

theorem eventually_high (y : IsBase A 𝔶) : ∀ᶠ S in high A, High A 𝔶 S := by
  filter_upwards [eventually_high_isLevel_isDeep_unob y, height_le y, Purity₃.interior y, show ∀ᶠ S in high A, S.Large from mem_inf_of_right (mem_principal_self _)] with S ⟨⟨lv, dp⟩, U⟩ ht int large
  have N := U.nice (at_sheet U)
  exact ⟨y, lv, dp, large, U, fun l i => ⟨dp, w_hecke N.ge, ht _ _ l, i.prime, le_sup_left.trans (N.ge.trans i.ge), Ideal.comap_mono i.ge, char_hecke i.prime i.char,
    int _ ⟨i.prime, N.ge.trans i.ge, i.le⟩ i.t⟩, int _ ⟨N.prime, N.ge, N.le⟩ fun j => (U.t_mem (at_sheet U) j).1⟩

namespace High
variable (H : High A 𝔶 S) (K : HeckeValueRing Z (RankInduction₂.hecke (Cond.locus {} 𝔶 S)))
include H

theorem nice : RankInduction₂.Nice (Cond.all _ n {} S) (Cond.locus {} 𝔶 S) 𝔶 := H.unob.nice (at_sheet H.unob)

theorem start {𝒪 : OrdTh D.E W₀} (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (kz : ∀ a, ∃ T ∈ Z, IsKatz 𝔣 𝒪 a T) (line : 𝔣.IsLine 𝔫 (RankInduction₂.hecke (Cond.locus {} 𝔶 S))) :
    ∃ (_ : HeckeValueRing Z (RankInduction₂.hecke (Cond.locus {} 𝔶 S))) (L : Type) (z : L → 𝔣.polys Z) (φ : _), IsFormula 𝔣 (fun l => (z l).1) (toRep (OO W) D.K n ∘ φ) 𝔶 := by
  choose z m k using kz
  exact ⟨(nonempty_heckeValueRing H.deep H.nice.ge H.nice.prime line hZ).some, _, fun a => ⟨z a, Subring.subset_closure (.inl (m a))⟩,
    exists_formula H.base H.level H.large k fun a => hZ _ (m a)⟩

theorem den (i : RankInduction₂.Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶) : Den K.h (RankInduction₂.hecke 𝔭) :=
  have := K.line.noeth H.deep H.nice.prime H.nice.ge
  K.den (i.smooth H.base H.level H.unob (at_sheet H.unob) rfl).1

theorem pure {φ} {s : Stalk 𝔣 (fun l => (z l).1) φ 𝔷} {Q : Ideal K.H} [q : Q.IsPrime] (sees : ∀ P ≤ Q, K.Sees s P) (e : ∀ a, K.h a ∈ Q ↔ a ∈ RankInduction₂.hecke 𝔠)
    (c : RankInduction₂.Inner (Cond.locus {} 𝔶 S) 𝔠 𝔶) (i : RankInduction₂.Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶) (le : 𝔭 ≤ 𝔠) : 𝔣.OrdPure Z (RankInduction₂.hecke (Cond.locus {} 𝔶 S)) (RankInduction₂.hecke 𝔭) := by
  have : (RankInduction₂.hecke 𝔭).IsPrime := i.prime.comap _
  obtain ⟨-, -, P, _, hP⟩ := (H.den K i).gen fun _ z => i.ge (K.ker.1 z)
  refine (sees P fun x m => ?_).ordPure (H.off K.line i) (H.den K i) hP
  obtain ⟨a, b, nb, k⟩ := H.den K c x
  exact (q.mem_or_mem (k ▸ (e a).2 (le ((hP a).1 (k ▸ P.mul_mem_left _ m))))).resolve_left (mt (e b).1 nb)

section
variable {φ : L → 𝒰 (OO W) D.K n} (F : IsFormula 𝔣 (fun l => (z l).1) φ 𝔶) (c : ChainAt S S.IsLink 𝔰)
include F c

theorem formula (π : 𝒰 (OO W) D.K n →+* R) (G : K.H →+* R) (th : ∀ {T : 𝔣.polys Z} {a b}, 𝔣.ThU (Cond.locus {} 𝔶 S) T.1 a b → π a = π b * G (K.θ T))
    (x : Ideal R) [q : x.IsPrime] (N : RankInduction₂.Nice (Cond.locus {} 𝔶 S) (x.comap π) 𝔶) (ge : Cond.all _ n {} S ≤ 𝔰) (le : 𝔰 ≤ x.comap π) (l) : G (K.θ (z l)) - π (φ l) ∈ x := by
  obtain ⟨a, b, nb, k⟩ := (K.line.defAtU H.deep H.nice.prime H.nice.ge K.letter (H.unob.regAt (at_sheet H.unob) N) (z l).2).2
  have := le (F.theta 𝔰 (le.trans N.le) c _ ⟨H.nice.prime, H.nice.ge, sheet_le H.unob N c.prime ge le⟩ H.interior K.line l a b k)
  rw [Ideal.mem_comap, map_sub, map_mul, th k, ← mul_sub] at this
  exact (q.mem_or_mem this).resolve_left nb

theorem at_seed (N : RankInduction₂.Nice (Cond.locus {} 𝔶 S) 𝔰 𝔶) : ∃ (s : Stalk 𝔣 (fun l => (z l).1) φ 𝔰) (Λ : Type) (_ : CommRing Λ) (_ : IsLocalRing Λ) (_ : IsDomain Λ)
    (π : 𝒰 (OO W) D.K n →+* Λ) (G : K.H →+* Λ), (K.Sees s ((maximalIdeal Λ).comap G) ∧ RingHom.ker π = Cond.locus {} 𝔶 S ∧ (maximalIdeal Λ).comap π = 𝔰 ∧
      (∀ a, G (K.h a) = π (data _ _ n a)) ∧ ∀ (T : 𝔣.polys Z) a b, 𝔣.ThU (Cond.locus {} 𝔶 S) T.1 a b → π a = π b * G (K.θ T)) ∧
    ∀ 𝔭 ≤ 𝔰, RankInduction₂.Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶 → 𝔣.OrdPure Z (RankInduction₂.hecke (Cond.locus {} 𝔶 S)) (RankInduction₂.hecke 𝔭) := by
  obtain ⟨s⟩ := F.stalk 𝔰 N.le c.weak
  have reg := H.unob.regAt (at_sheet H.unob) N
  obtain ⟨Λ, _, _, _, π, g⟩ := LocalRingUniversalProperty.exists_germ reg
  have := RegularLocalRings.isDomain Λ
  have := RegularLocalRings.ufd Λ
  have ker : RingHom.ker π ≤ Cond.locus {} 𝔶 S := fun _ z => EF.sat_le H.nice.prime le_rfl N.ge (g.ker.1 z)
  obtain ⟨G, hG⟩ : ∃ G : K.H →+* Λ, ∀ a, G (K.h a) = π (data _ _ n a) :=
    K.frac.normal K.int (π.comp (data _ _ n).toRingHom) (fun _ z => g.zero (K.ker.1 z)) fun _ z => ker z
  have e : (maximalIdeal Λ).comap π = 𝔰 := Ideal.ext fun _ => g.unit.not_left
  have th {T a b} := K.thU (T := T) (a := a) (b := b) π G hG K.frac (fun _ => g.zero) ker
  have sees (P) := K.sees (P := P) s π G hG _ e (H.formula K F c π G th _ (by rwa [e]) (H.nice.ge.trans N.ge) e.ge)
  refine ⟨s, Λ, _, inferInstance, inferInstance, π, G, ⟨sees _ le_rfl, ker.antisymm fun _ => g.zero, e, hG, @th⟩, fun 𝔭 le i => ?_⟩
  · have := g.isPrime i.prime i.ge le
    exact H.pure K (Q := (𝔭.map π).comap G) (fun P l => sees P (l.trans (Ideal.comap_mono (le_maximalIdeal this.ne_top))))
      (fun a => by rw [Ideal.mem_comap, hG]; exact g.mem_prime i.prime i.ge le) i i le_rfl
end

include K in
theorem of_path {φ} (F : IsFormula 𝔣 (fun l => (z l).1) (toRep (OO W) D.K n ∘ φ) 𝔶) (γ : Path I 𝔷 𝔶 S₁) (lz : 𝔷 ≤ 𝔶) (lS : S₁ ≤ S) (lI : 𝔭 ≤ I)
    (good : ChainAt S (WeakLink S) 𝔷) (ls : 𝔰 ≤ γ.x.1.comap γ.π') (gs : Cond.all _ n {} S ≤ 𝔰) (seed : ChainAt S S.IsLink 𝔰) (i : RankInduction₂.Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶) :
    𝔣.OrdPure Z (RankInduction₂.hecke (Cond.locus {} 𝔶 S)) (RankInduction₂.hecke 𝔭) := by
  obtain ⟨s⟩ := F.stalk 𝔷 lz good
  have c : RankInduction₂.Inner (Cond.locus {} 𝔶 S) (γ.c.1.comap γ.π') 𝔶 :=
    ⟨nice_under γ.coll.toNice γ.coll.prime (i.ge.trans (lI.trans γ.coll.ge)) le_rfl, γ.coll.char, γ.coll.t, γ.coll.rigid⟩
  have ge := sheet_le H.unob c.toNice (RingHom.ker_isPrime γ.π') ((all_level lS).trans γ.flagged) (Ideal.ker_le_comap _)
  have ker (a) : γ.π (data _ _ n a) = 0 ↔ data _ _ n a ∈ RingHom.ker γ.π' := by rw [RingHom.mem_ker, γ.dat, map_eq_zero_iff _ γ.inj]
  obtain ⟨G, hG⟩ : ∃ G : K.H →+* γ.Λ, ∀ a, G (K.h a) = γ.π (data _ _ n a) := (H.den K c).normal K.int (γ.π.comp (data _ _ n).toRingHom)
    (fun a z => (ker a).2 (ge (K.ker.1 z))) fun a z => Ideal.ker_le_comap γ.π' ((ker a).1 z)
  have hG' (a) : γ.ι.comp G (K.h a) = γ.π' (data _ _ n a) := by rw [RingHom.comp_apply, hG, γ.dat]
  have := H.formula K F seed γ.π' _ (K.thU γ.π' _ hG' (H.den K c) ge (Ideal.ker_le_comap _)) γ.x.1
    (nice_under γ.seed γ.seed.prime (ge.trans (Ideal.ker_le_comap _)) le_rfl) gs ls
  refine H.pure K (Q := γ.c.1.comap (γ.ι.comp G)) (fun P l => K.sees s γ.π G hG γ.z.1 γ.z_eq (fun l => γ.x_le ?_) fun _ m => γ.c_le (l m))
    (fun a => by rw [Ideal.mem_comap, hG']; rfl) c i (lI.trans γ.coll.ge)
  simpa only [Ideal.mem_comap, map_sub, Function.comp_apply, γ.rep, RingHom.comp_apply] using this l

end Sh.AutomorphicLocus.High

open Sh.AutomorphicLocus in
theorem RankInduction₂.ComplexChoices.pureSteps (𝔱 : ComplexChoices W D) (𝒪 : OrdTh D.E W₀) (y : IsBase A 𝔶) (b : ℕ) : ∀ᶠ S in high A, ∀ Z : Set ((𝔱.fr n S).Ops 𝔱.𝔫),
    (∀ T ∈ Z, (𝔱.fr n S).IsLetter T) → (∀ a, ∃ T ∈ Z, Sh.AutomorphicLocus.IsKatz (𝔱.fr n S) 𝒪 a T) →
    (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke (Cond.locus {} 𝔶 S)) → 𝔱.PureSteps Z 𝔶 b := by
  have : Finite (WildPrime D.K) := (eventually_high_isLevel_isDeep_unob y).exists.elim fun S _ => S.primes.finite_toSet.subset (t := {v | Gal.Wild v}) fun _ w => w.out.mem S
  choose I 𝔷 S₁ γ lz ev using fun a : {a : CharacterOrdering D n × WildPrime D.K × Fin n // (a.1.blk b).IsStep a.2.1 a.2.2} => coll_path y _ a.2
  filter_upwards [Sh.AutomorphicLocus.eventually_high y, eventually_all.2 fun σ => diag_seed y σ (Ex.at_blk (eventually_high_isLevel_isDeep_unob y).exists.choose_spec.2 σ b).1, eventually_all.2 ev] with S H dg cl Z hZ kz line
  obtain ⟨K, L, z, φ, F⟩ := H.start hZ kz line
  have inn (σ : CharacterOrdering D n) {𝔭} (i : RankInduction₂.Inner ((σ.blk b).locus 𝔶 S) 𝔭 𝔶) : RankInduction₂.Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶 :=
    ⟨nice_under i.toNice i.prime ((Ex.at_blk H.unob σ b).2.trans i.ge) le_rfl, i.char, i.t, i.rigid⟩
  refine ⟨fun σ => ?_, fun σ v j h => ?_⟩
  · obtain ⟨𝔰, N, c⟩ := dg σ
    have i := inn σ (inner_diag y H.level H.unob σ)
    obtain ⟨_, _, _, _, _, _, _, -, k⟩ := H.at_seed K F c (nice_under N N.prime (i.ge.trans N.ge) le_rfl)
    exact k _ N.ge i
  · obtain ⟨lS, lI, good, 𝔰, ls, gs, seed⟩ := cl ⟨(σ, v, j), h⟩
    exact H.of_path K F _ (lz _) lS lI good ls gs seed (inn σ (inner_coll y H.level H.unob σ h))

end ArtinAllFields.EF
