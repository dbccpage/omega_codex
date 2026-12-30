import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.SolutionPoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Above
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.InitialPoint
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ RankInduction₂.Fr IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {W O Q k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing O] [IsCoef p O] [CommRing Q]
  [Field k] {𝔣 : RankInduction₂.Frame W n S} (ν : Purity₃.NumberedSplittingAlgebra 𝔣) {𝔭 𝔷 : Ideal (𝒰 (OO W) D.K n)}

theorem weak_of_link (𝔭) (l : S.IsLink 𝔭) : WeakLink S 𝔭 := ⟨l.zeta_mem, l.zeta'_mem, fun a b m => l.smooth a b 0 1 (by simpa only [zero_mul, add_zero] using m)⟩

variable {ν} {Z : Type} [CommRing Z]

theorem dat_rev (d : RankInduction₂.Dat D.K n Q) (f : Q →+* Z) (v i) : (d.map f).rev v i = f (d.rev v i) := by
  have : (d.map f).Q v = (d.Q v).map f := (NumberedRoots.map_qOf f _).symm
  rw [RankInduction₂.Dat.rev, RankInduction₂.Dat.rev, this, ← Polynomial.coeff_map, ← Polynomial.reflect_map, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]

open Polynomial in
theorem numbers_of_chars [IsCNL Q] [IsCNL Z] {P : GPt D.K n Q} {d} (h : Sh.IsRep S P) (e : SolutionCorrespondence.IsDat P d) {j : Q →+* Z} {ψ : _ → S.H →* Z} (c : ChartCharacters.Chars P j ψ)
    (sm : ∀ i a, ψ i a - 1 ∈ maximalIdeal Z) : Purity₃.Numbers S (d.map j) fun i => (ψ i).toHomUnits := by
  refine ⟨sm, fun v g i => (c.wild _ v.2 _ g.2 i).trans (congrArg j (e.δ v g i).symm), fun v m => (NumberedRoots.map_qOf j (d.a v)).symm.trans ?_, fun v m i => ?_⟩
  · rw [show d.a v = _ from funext (e.a v), NumberedRoots.qOf_coeff ⟨by simp, Matrix.charpoly_monic _⟩, ← (Matrix.scalar _).map_one, Matrix.charpoly_sub_scalar, Polynomial.map_comp, c.roots ⟨⟨v.1, m⟩, v.2⟩,
      Polynomial.prod_comp]
    exact Finset.prod_congr rfl fun i _ => by simp [Sh.Tame.φ]; ring
  · rw [show (d.map j).η v = j ∘ P.η v.1 from congrArg (j ∘ ·) (e.η v)]
    exact (c.numbered h).τ ⟨⟨v.1, m⟩, v.2⟩ i

theorem span_onto {G : Type} {u : Q →+* Z} (su : Surjective u) {y : G → Mat n Q} {c : Q} (h : ∀ m, c • m ∈ Submodule.span Q (Set.range y)) (m) :
    u c • m ∈ Submodule.span Z (Set.range fun g => (y g).map u) := by
  let f : Mat n Q →ₛₗ[u] Mat n Z := ⟨u.toAddMonoidHom.mapMatrix.toAddHom, fun _ _ => Matrix.map_smul' _ _ _ u.map_mul⟩
  rw [show u c • m = f (c • m.map (surjInv su)) by rw [f.map_smulₛₗ]; congr 1; ext; exact (surjInv_eq su _).symm]
  exact (Submodule.span_le (p := .comap f (.span Z (Set.range fun g => (y g).map u)))).2 (Set.range_subset_iff.2 fun g => Submodule.subset_span (R := Z) (Set.mem_range_self (f := fun g => (y g).map u) g)) (h _)

theorem isFFinite_onto {A σ : Type} [CommRing A] [IsScal p A] [IsCNL Q] {u : Ser A σ →+* Q} (su : Surjective u) : FFinite p Q :=
  have : FFinite p A := .of_completeNoetherianLocal p A
  ArtinAllFields.Stalk.isFFinite p (r := u.liftOfSurjective su ⟨(residue A).comp (Ser.const A (σ := σ) : _ →+* A),
    fun _ m => (residue_eq_zero_iff _).2 (Ser.mem_max_iff.1 (le_maximalIdeal (RingHom.ker_ne_top u) m))⟩) (residue_surjective.forall.2 fun a => ⟨u (algebraMap A _ a), by rw [RingHom.liftOfSurjective_comp_apply]; simp⟩)

variable {δ : ArtinAllFields.Pt O (S.Tor (n + 1)) (OO ν.Λ)} (hδ : ∀ i a, δ (Iwasawa.of O (S.emb i a)) = Fr.const _ (ν.y.δ i a).1) (large : S.Large) (c : ChainAt S S.IsLink 𝔷) (ap : Apart S 𝔷)
include hδ large c ap

theorem Lies.at_seed [IsCNL Z] {u : _ →+* Z} [IsLocalHom u] {ψ f} (l : Lies ν u ψ f) (r : Z →+* k) (ker : (RingHom.ker r).comap u = 𝔷)
    (dg : ∀ v : S.primes, ∀ g ∈ Dec v.1, ∀ i, r (ψ i (S.loc v.1.place g)) = r (u (((uS _ D.K n).x g).y i i))) :
    (S.IsSeedPt ((RingHom.ker r).comap (δ.map f)) ∧ S.IsChain (S.ratios ((RingHom.ker r).comap (δ.map f)))) ∧ r (f (Fr.const _ ν.y.disc)) ≠ 0 ∧
      (∀ g i, r (u (((uS _ D.K n).x g).y i i)) = r (ψ i (S.sec (S.toCl g)))) ∧ ∀ μ φ, IsSer δ μ φ → r (f (δ μ)) = r (u φ) := by
  obtain ⟨C, _, _, q, _, kq, -, dom⟩ := ChartCharacters.exists_quot (RingHom.ker_ne_top r)
  have := dom (RingHom.ker_isPrime r)
  have iff {a b} : r a = r b ↔ q a = q b := by rw [← RingHom.sub_mem_ker_iff, ← kq, RingHom.sub_mem_ker_iff]
  obtain ⟨χ, -, -, d, sd⟩ := c.exists_numbers O large weak_of_link (q.comp u) (by rwa [← kq] at ker)
  have e (i) : ∀ a, q (ψ i a) = χ i a := EisensteinLadder.FlagFilling.hom_ext (f := q.toMonoidHom.comp ((Units.coeHom _).comp (ψ i))) (f' := (Units.coeHom _).comp (χ i)) fun v g m =>
    (iff.1 (dg v g m i)).trans (d g _ (S.artin_loc (S.mem_primes.1 v.2) g m).symm i).symm
  have l' : Lies ν (q.comp u) χ (q.comp f) := ⟨by simp only [RingHom.comp_assoc, l.ov], fun i a => by rw [RingHom.comp_apply, l.chr, e]⟩
  obtain ⟨wk, link⟩ := sd _ (l'.characters_map_eq_of_lies hδ)
  rw [← kq, show (RingHom.ker q).comap (δ.map f) = RingHom.ker (δ.map (q.comp f)) from rfl]
  refine ⟨⟨⟨wk.1, wk.2, fun j pos => ?_⟩, fun i j h => (link i j h).zeta_mem⟩, fun z => l'.disc d (by rwa [← ker, ← kq] at ap) (kq.ge z),
    fun g i => iff.2 ((e ..).trans (d g _ ((BaseChange₃.hypU_of_full large.toFull).artin_section _).symm i)).symm, fun μ φ s => iff.2 (s l' d)⟩
  obtain ⟨i, lt, -, un⟩ := wk.3 j pos
  obtain ⟨i', h⟩ : ∃ i : Fin (n + 1), i.1 + 1 = j := ⟨⟨j - 1, by omega⟩, by dsimp; omega⟩
  exact ⟨i, lt, un i' (by omega) (link _ _ h).zeta_mem ▸ link _ _ h, un⟩

theorem exists_on (dp : S.IsDeep) {Th : Theory D.E O} (h1 : Th.ComplexesTheorems) (fills : Th.Fills S n) (w : Purity₃.Btw (Cond.all _ n {} S) 𝔭 𝔷)
    (span : ∃ c ∉ 𝔷, ∀ m, c • m ∈ Submodule.span (𝒰 (OO W) D.K n) (Set.range fun g => ((uS (OO W) D.K n).x g).y)) :
    ∃ (R k : Type) (_ : CommRing R) (_ : IsCNL R) (_ : Field k) (s : 𝒰 (OO W) D.K n →+* R) (f : OO ν.Λ →+* R) (g : R →+* k), (maximalIdeal R).comap s = 𝔷 ∧
      RingHom.ker (g.comp s) = 𝔭 ∧ f.comp ν.oo = (s.comp (data (OO W) D.K n).toRingHom).comp 𝔣.ι ∧ IsUnit (f (Fr.const _ ν.y.disc)) ∧ Th.IsPointOfSheet (δ.map f) ∧
      (∀ μ φ, IsSer δ μ φ → residue R (f (δ μ)) = residue R (s φ)) ∧
      ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, (Th.hecke (δ.map f) v.1).coeff i = s (data _ _ n ((uT _ _ n).rev v i)) := by
  have := w.prime
  have := c.prime
  have sol := le_sup_left.trans w.ge
  obtain ⟨Q, _, _, _, u, lu, su, rfl⟩ := exists_quot sol
  obtain ⟨P, t, x, rep, dat, -⟩ : ∃ P : GPt D.K n Q, P.t = ((uS _ D.K n).map u).t ∧ P.x = ((uS _ D.K n).map u).x ∧ Sh.IsRep S P ∧
      SolutionCorrespondence.IsDat P ((uT _ D.K n).map (u.comp (data (OO W) D.K n).toRingHom)) ∧ ∀ v ∉ S.primes, P.η v = 0 := by
    let := (u.comp (algebraMap (OO W) _)).toAlgebra
    let := (((algebraMap (OO W) Q).comp (Fr.const W)).comp (algebraMap ℤ_[p] W)).toAlgebra
    let u' : _ →ₐ[OO W] Q := ⟨u, fun _ => rfl⟩
    have : IsLocalHom u' := ⟨lu.1⟩
    exact SolutionCorrespondence.exists_rep u' w.ge
  have χ (i g) : P.χ i g = u (((uS _ D.K n).x g).y i i) := by rw [GPt.χ, x]; rfl
  obtain ⟨𝔰, _, rfl⟩ : ∃ 𝔰 : Ideal Q, 𝔰.IsPrime ∧ 𝔰.comap u = 𝔷 := ⟨_, Ideal.map_isPrime_of_surjective su w.le, (Ideal.comap_map_of_surjective u su _).trans (sup_eq_left.2 w.le)⟩
  have := isFFinite_onto su
  obtain ⟨B, R, _, _, _, _, φ, -, f, _, -, fl, cm⟩ := ChartCharacters.exists_stalk O 𝔰 (by
    obtain ⟨y, -, eis, -⟩ := c.chain
    rw [← map_natCast u, ← Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← map_natCast y]; exact eis Fld.Lev.p_mem_eis)
  obtain ⟨Q', -, _, bot⟩ := ChartCharacters.below fl (maximalIdeal R) ⊥ bot_le
  obtain ⟨k, _, γ, rfl⟩ := ChartCharacters.exists_field Q'
  obtain ⟨Z, _, _, j, g, ψ, _, rfl, ch, sm, res, above⟩ := exists_above O rep dp φ f cm (t ▸ c.t) (span.elim fun c h => ⟨u c, h.1, by rw [x]; exact span_onto su h.2⟩)
    (by simp only [χ, ← map_sub]; exact ap)
  obtain ⟨F, _, l⟩ := exists_lies ν dp (u := (j.comp φ).comp u) (fun a m => by simp [show u a = 0 from sol m]) (numbers_of_chars rep dat ch sm)
  obtain ⟨sd, disc, dg, ser⟩ := l.at_seed hδ large c ap ((residue R).comp g) (by rw [← RingHom.comap_ker, ker_residue, ← cm]; rfl) fun v a m i =>
    ((ch.map ((residue R).comp g)).diag rep dp (fun j => (residue_eq_zero_iff _).2 (cm.ge (t ▸ c.t j))) res v m i).trans (by rw [χ]; rfl)
  rw [← RingHom.comap_ker, ker_residue] at sd
  obtain ⟨hon, ma⟩ : Th.IsPointOfSheet ((δ.map F).map g) ∧ Th.Matches ((δ.map F).map g) (P.map (g.comp (j.comp φ))) := by
    have e := l.characters_map_eq_of_lies hδ
    generalize δ.map F = y at e sd
    obtain rfl : ArtinAllFields.EisensteinLadder.FlagFilling.ch y = ψ := by ext i a; exact congr(($e i a).1)
    have hp : (p : Z) ∈ maximalIdeal Z := map_natCast (j.comp φ) p ▸ map_nonunit _ _ rep.p_mem
    have s (a) : (y.chr a).1 - 1 ∈ maximalIdeal Z := by rw [ChartCharacters.chr_prod]; exact ChartCharacters.prod_small sm a
    have : IsLocalHom (y.comp (algebraMap O _)) := ((local_hom_TFAE _).out 4 1 rfl rfl).1 (by rw [IsCoef.maximalIdeal_eq (p := p)]; simpa using hp)
    have ly := (Top.Gen.local_ofChr hp (y.comp (algebraMap O _)) s).1
    rw [y.ofChr_chr ⟨_, inferInstance, hp, s⟩] at ly
    let := g.toAlgebra
    exact Top.Gen.on_of_fills (A := Z) h1 large fills sd.1 sd.2 ⟨y, ly, fun μ => by rw [y.map_apply, RingHom.algebraMap_toAlgebra, sub_self]; exact not_isUnit_zero⟩
      (rep.repIsFlagged.map (j.comp φ) (by simp only [ringJacobson_eq_maximalIdeal]; exact map_nonunit _) _ fun _ => rfl) (above y rfl fun a i => by rw [χ]; exact dg a i)
  refine ⟨R, k, _, ‹_›, _, (g.comp (j.comp φ)).comp u, g.comp F, γ, congrArg (Ideal.comap u) cm, congrArg (Ideal.comap u) bot, by simp only [RingHom.comp_assoc, l.ov],
    (residue_ne_zero_iff_isUnit _).1 disc, hon, ser, fun v m i => ?_⟩
  have := ma v.1.place (mt S.mem_primes.2 m) _ (isFrob_frob v.1)
  rw [show D.K.prime v.1.place = v.1 from Quotient.out_eq _, ArtinAllFields.Pt.map_map] at this
  generalize g.comp (j.comp φ) = a at this
  refine .trans ?_ (congrArg a ((dat.rev v i).symm.trans (dat_rev ..)))
  rw [this, ← Polynomial.coeff_map, show (P.map a).mat (frob v.1) = (P.mat (frob v.1)).map a from (map_toMat ..).symm]
  simp only [← Matrix.reverse_charpoly, Polynomial.reverse, Matrix.charpoly_natDegree_eq_dim]
  rw [Matrix.charpoly_map, Polynomial.reflect_map]

end ArtinAllFields.EF.Sh.AutomorphicLocus
