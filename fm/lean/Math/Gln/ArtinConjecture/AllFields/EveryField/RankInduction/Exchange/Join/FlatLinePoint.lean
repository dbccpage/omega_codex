import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.LineHeckePoint
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal Ex Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]

theorem Frame.generates (𝔣 : Frame W n S) {J} (fin : ((Ideal.Quotient.mk J).comp 𝔣.ι).Finite) (m : ℕ) (r) :
    ∃ s ∈ Subring.closure (Set.range 𝔣.ι ∪ {s | ∃ v : TamePrime D.K, v.1 ∉ S.primes ∧ ∃ i, s = (uT _ D.K n).rev v i}), r - s ∈ rel₀ _ n S ⊔ J ^ m :=
  Purity₃.PurityFamilies.generates 𝔣 fin m r _ (fun a => Subring.subset_closure (.inl ⟨a, rfl⟩)) fun v m i => Subring.subset_closure (.inr ⟨v, m, i, rfl⟩)

theorem Frame.point_ext (𝔣 : Frame W n S) {J} (fin : ((Ideal.Quotient.mk J).comp 𝔣.ι).Finite) [IsNoetherianRing B] [IsLocalRing B] {g g' : _ →+* B}
    (h : ∀ f ∈ [g, g'], rel₀ _ n S ≤ RingHom.ker f ∧ J ≤ (maximalIdeal B).comap f) (e : g.comp 𝔣.ι = g'.comp 𝔣.ι)
    (e' : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, g ((uT _ D.K n).rev v i) = g' ((uT _ D.K n).rev v i)) : g = g' := Purity₃.PurityFamilies.point_ext 𝔣 fin h e e'

theorem ComplexChoices.exists_reads (𝔱 : ComplexChoices W D) (hb : b + 2 * D.b ≤ n) {Z : Set ((𝔱.fr n S).Ops 𝔱.𝔫)} {J} (h : (𝔱.fr n S).HasTheta Z J) [IsNoetherianRing B] [IsLocalRing B]
    [IsDomain B] [IsDomain H] {ρ : _ →+* B} (up : IsUnit (p : B)) (wt : (𝔱.fr n S).weightIdeal₂ (blk D b) ≤ RingHom.ker ρ) (w : ρ (𝔱.fr n S).wInLimitRing ≠ 0) {π : B →+* H}
    (su : Surjective π) (ker : RingHom.ker π = .span {ρ (𝔱.fr n S).wInLimitRing}) {g : _ →+* H} (kg : RingHom.ker g = J) (comm : g.comp (𝔱.fr n S).ι = π.comp ρ)
    {e : _ →₀ B} (supp : ∀ T ∈ e.support, T ∈ (𝔱.fr n S).monos Z) {val : _ → B}
    (crit : letI X := (𝔱.fr n S).cxR (𝔱.crit n b S) ρ; ∃ c : Vec X.X (Sh.top (n + 1) 𝔱.𝔫.K), c.IsProj (X.act e) ∧ ∀ T, c.val (X.op T) = val T)
    (ord : letI X := (𝔱.fr n S).cxR ((𝔱.fr n S).ord 𝔱.𝔫) (π.comp ρ); ∃ c : Vec X.X (Sh.top (n + 1) 𝔱.𝔫.K), ∀ T, c.val (X.op T) = π (val T))
    (eig : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, π (val (𝔱.𝔫.hecke _ S _ v.1 i)) = g ((uT _ D.K n).rev v i)) :
    ∃ G : _ →+* B, G.comp (𝔱.fr n S).ι = ρ ∧ π.comp G = g ∧ rel₀ _ n S ≤ RingHom.ker G ∧ (𝔱.fr n S).CutsOutRankOneEigenmodule (𝔱.crit n b S) G e val ∧
      ∀ m, ∀ r ∈ 𝔱.family n b S J m, G (uT _ _ n).w ^ m ∣ G r := by
  obtain ⟨G, rfl, rfl, rl, on_, fin⟩ := Purity₃.PurityFamilies.exists_point h.deep h.letter h.line.prime h.finite ((le_sup_left.trans le_sup_left).trans h.rels_le)
    (InductionComplexes.fin_crit 𝔱 (b := b) h.deep (Nat.succ_le_succ hb)) up kg comm (fun T m => Frame.monos_le (supp T m)) crit eig
  rw [RingHom.comp_apply, Purity₃.PurityFamilies.ι_w] at w ker
  rw [← RingHom.comp_assoc] at ord
  subst kg
  exact ⟨G, rfl, rfl, rl, on_, Purity₃.PurityFamilies.family_dvd 𝔱 su w ker (Purity₃.PurityFamilies.rel_sup_relWt_le rl wt) fin on_.has
    (Purity₃.PurityFamilies.has_iff.2 ⟨(on_.has.map π).1, ord⟩)⟩

end ArtinAllFields.EF.RankInduction₂
