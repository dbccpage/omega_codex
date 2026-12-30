import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.PureResolution
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.LowerLevelCharts
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaDeformationDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Defs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}

seal Frame.cxR

theorem exists_hecke (𝔞 : LevelAlphabet 𝔱 S) (dp : S.IsDeep) (hb : b + 2 * D.b ≤ n) [IsCNL R] [IsDomain R] (up : IsUnit (p : R)) {ρ : _ →+* R} {g : 𝕋 (OO W) D.K n →+* ResidueField R} {J}
    (fin : ((Ideal.Quotient.mk J).comp (𝔱.fr n S).ι).Finite) (kg : rel₀ _ n S ⊔ J ≤ RingHom.ker g) (ov : ∀ a, residue R (ρ a) = g ((𝔱.fr n S).ι a))
    (wt : (𝔱.fr n S).weightIdeal₂ (blk D b) ≤ RingHom.ker ρ) {e : _ →₀ R} (supp : ∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys (𝔞.set n)) {val : _ → R}
    (crit : letI X := (𝔱.fr n S).cxR (𝔱.crit n b S) ρ; ∃ c : Vec X.X (Sh.top (n + 1) 𝔱.𝔫.K), c.IsProj (X.act e) ∧ ∀ T, c.val (X.op T) = val T)
    (eig : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, residue R (val (𝔱.𝔫.hecke _ S _ v.1 i)) = g ((uT _ D.K n).rev v i)) :
    ∃ G : _ →+* R, G.comp (𝔱.fr n S).ι = ρ ∧ (residue R).comp G = g ∧ rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker G ∧ (𝔱.fr n S).CutsOutRankOneEigenmodule (𝔱.crit n b S) G e val := by
  obtain ⟨G, rfl, a, c, d, -⟩ := PurityFamilies.exists_point dp (Set.forall_mem_range.2 (𝔞.letter n)) (RingHom.ker_isPrime g)
    ((RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective (le_sup_right.trans kg))).comp fin) (le_sup_left.trans kg) (InductionComplexes.fin_crit (b := b) 𝔱 dp (Nat.succ_le_succ hb)) up
    (π := residue R) (ρ := ρ) rfl (RingHom.ext fun a => (ov a).symm) supp crit eig
  exact ⟨G, rfl, a, PurityFamilies.rel_sup_relWt_le c wt, d⟩

theorem exists_pure {𝔞 𝔞' : LevelAlphabet 𝔱 S} (G : 𝔞.Generic A 𝔶 b) {ι : 𝔞.L → 𝔞'.L} (hι : ∀ l, 𝔞'.op n (ι l) = 𝔞.op n l) [IsCNL R] {s : 𝒰 (OO W) D.K n →+* ResidueField R}
    (hs : RingHom.ker s = (blk D b).locus 𝔶 S) {g : 𝕋 (OO W) D.K n →+* R} (ov : ∀ r, residue R (g r) = s (data _ _ n r)) (kg : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g)
    (M : GeometricPointModule R 𝔞'.L) (inj : Injective M.g) (h : 𝔞'.OccursInTower (𝔱.crit n b S) (M.on (M.g.comp g) M.ρ)) (le : kerOf M.g (M.ρ ∘ ι) ≤ kerOf (residue R) (𝔞.val 𝔶 s)) :
    ∃ (val : _) (e : Pol R 𝔞.L), 𝔞.Deforms 𝔶 b (𝔱.crit n b S) s g val ∧ 𝔞.Cuts (𝔱.crit n b S) g val ∧ ev (residue R) (𝔞.val 𝔶 s) e ≠ 0 ∧ ∀ w,
      ev M.g (M.ρ ∘ ι) e * FreeMonoid.lift M.ρ w * ev M.g (M.ρ ∘ ι) e = M.g (val (FreeMonoid.lift (𝔞'.op n) w)) • ev M.g (M.ρ ∘ ι) e := by
  have N := G.unob.nice (Ex.ExchangeJoin.at_sheet G.unob)
  have l := open Ex Ex.ExchangeJoin in (at_blk G.unob 1 b).2
  rw [Ex.blk_one G.fits, ← hs] at l
  obtain ⟨_, _, _, _, _, _, _, c⟩ := PurityFamilies.exists_chart G (PurityFamilies.inner_blk G.unob le_rfl) G.pure G.good
  obtain ⟨B, _, _, ρ, f, e, I, θ, val, comm, un, res, t₀, t⟩ := (c.univ g (Ideal.ext fun r => by rw [Ideal.mem_comap, ← residue_eq_zero_iff, ov, ← hs]; rfl) kg).2
  exact ScalarCompressions.of_res ⟨(fun L : A.Level => L.isDeep) ⟨S, G.level⟩, Set.forall_mem_range.2 (𝔞.letter n), G.line, _, N.prime, N.ge, rfl⟩ hι l ov kg M inj h le comm res un t₀ t

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
