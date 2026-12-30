import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.KoszulLevelChange
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
open CategoryTheory IsLocalRing Gal Function ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R B H : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S T : D.K.Lev} [CommRing R] [CommRing B] [CommRing H]
open Ex
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.ordWild Frame.cxR
variable {A : D.Cls} {𝔱 : ComplexChoices W D} {𝔶 𝔭 : Ideal (𝒰 (OO W) D.K n)} {𝔞 : LevelAlphabet 𝔱 S} {g : 𝕋 (OO W) D.K n →+* R}

theorem conesR [Nontrivial R] (hb : b + 2 * D.b ≤ n) (t : Test) {τ τ'} (e : t.tower n b S 𝔱 = τ) (e' : t.tower n b T 𝔱 = τ') (l : S ≤ T) (dS : S.IsDeep) (dT : T.IsDeep)
    (k : rel₀ _ n S ≤ RingHom.ker g) (un : IsUnit (p : R)) {L : Type*} {X : L → (𝔱.fr n S).Ops 𝔱.𝔫} {X' : L → (𝔱.fr n T).Ops 𝔱.𝔫} (res : ∀ l, Restr _ _ (X l) (X' l)) :
    Cones (Set.range .inr) (lo ((𝔱.fr n S).cxR τ (g.comp (𝔱.fr n S).ι)) X (fun k : New n S T => 𝔱.𝔫.hecke _ S _ k.1.1 (k.2 + 1)) (fun k => k.2 + 1)
      fun k => g ((uT _ _ n).rev ⟨k.1.1, k.1.1.2⟩ (k.2 + 1))) (hi _ ((𝔱.fr n T).cxR τ' (g.comp (𝔱.fr n T).ι)) X') := by
  subst e e'
  have := cones 𝔱 (b := b) (Nat.succ_le_succ hb) t l dS dT k un X X' res
  simp only [g.map_mul, g.map_pow, g.map_neg, g.map_one] at this
  rw [complexWithOperators_comp_eq, complexWithOperators_comp_eq]; exact this

variable (G : 𝔞.Generic A 𝔶 b)
include G
variable {𝔞' : LevelAlphabet 𝔱 T} (l : S ≤ T) (G' : 𝔞'.Generic A 𝔶 b) (pure : (𝔱.fr n T).OrdPure (𝔞'.set n) (hecke (Cond.locus {} 𝔶 T)) (hecke ((blk D b).locus 𝔶 S)))
  (good : ¬ 𝔞'.Bad 𝔶 b ((blk D b).locus 𝔶 S))
include l G'

theorem inner_low : Inner ((blk D b).locus 𝔶 T) ((blk D b).locus 𝔶 S) 𝔶 := inner_blk G.unob (locus_mono le_rfl l G.unob G'.unob std_blk.valid (G.unob.at_of_std std_blk))

include pure good

theorem family_anti : 𝔱.family n b T (hecke ((blk D b).locus 𝔶 T)) ≤ 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)) := by
  have inn := inner_low G l G'
  obtain ⟨B, _, _, _, γ, e, val, c⟩ := exists_chart G (inner_blk G.unob le_rfl) G.pure G.good
  obtain ⟨B', _, _, _, γ', e', val', c'⟩ := exists_chart G' inn pure good
  rw [c.family_eq G.lineY, c'.toIsChart.eq_rib_of_isRibbon (ribbon G' rfl).1 c'.family_le]
  refine fun m r k => mem_rib_iff_pow_dvd.2 (dvd_of_factor ?_ m r k)
  have kr := (ker_res γ).trans c.toIsChart.centre
  obtain ⟨θ, V⟩ := val_of_pure (isPt G' inn pure).th pure (isPt G' inn pure).reg₀ kr
  obtain ⟨-, e₀, on₀, s₀⟩ := on_of_line G.lineY kr c.residual.has
  have un : IsUnit (p : B) := map_natCast γ p ▸ c.unit.2 G.lineY.char
  have dS := TowerConstituents.deep G.toReady
  have rl := le_sup_left.trans c.ker
  let ψ (i : StageIndex₂) := (nonempty_down (𝔱.fr n S) (𝔱.fr n T) i.1).some
  obtain ⟨L, X, X', res, mem, all, old⟩ : ∃ (L : Type) (X : L → (𝔱.fr n S).Ops 𝔱.𝔫) (X' : L → (𝔱.fr n T).Ops 𝔱.𝔫), (∀ l, Restr _ _ (X l) (X' l)) ∧
      (∀ l, X' l ∈ (𝔱.fr n T).polys (𝔞'.set n)) ∧ 𝔞'.set n ⊆ Set.range X' ∧ ∀ v ∉ T.primes, ∀ i, ∃ l, X l = 𝔱.𝔫.hecke _ S _ v i ∧ X' l = 𝔱.𝔫.hecke _ T _ v i := by
    have this (a) : ∃ X, Restr (𝔱.fr n S) _ X (𝔞'.op n a) := ⟨_, restr_push _ _ l (𝔞'.letter n a).const ψ⟩
    choose X h using this
    exact ⟨𝔞'.L ⊕ {v // v ∉ T.primes} × ℕ, Sum.elim X fun k => 𝔱.𝔫.hecke _ S _ k.1 k.2, Sum.elim (𝔞'.op n) fun k => 𝔱.𝔫.hecke _ T _ k.1 k.2,
      Sum.forall.2 ⟨h, fun k => restr_hecke _ _ l k.1.2 k.2⟩, Sum.forall.2 ⟨fun a => Subring.subset_closure (.inl ⟨a, rfl⟩), fun k => Subring.subset_closure (.inr (.inl ⟨k.1, k.2, rfl⟩))⟩,
      Set.range_subset_iff.2 fun a => ⟨.inl a, rfl⟩, fun v m i => ⟨.inr (⟨v, m⟩, i), rfl, rfl⟩⟩
  exact (c'.univ γ c.toIsChart.centre ((sup_le_sup_right (rel₀_anti l) _).trans c.ker)).1.of_lower V (fun _ m => T.mem_primes.2 (l (S.mem_primes.1 m))) un
    (InductionComplexes.fin_crit 𝔱 dS (Nat.succ_le_succ G.fits)) c.residual.th.letter c.on_ c.supp c.residual.empty on₀ s₀ X X' mem all old (fun k : New n S T => ⟨k.1.1, k.1.1.2⟩) (fun k => k.2 + 1)
    (fun k => k.1.2) (fun v a b i => ⟨(⟨⟨⟨v, b⟩, v.2⟩, a⟩, i), rfl, rfl⟩) (conesR G.fits .crit (by rw [Test.tower]) (by rw [Test.tower]) l dS V.th.deep rl un res)
    (conesR G.fits .ord (by rw [Test.tower]) (by rw [Test.tower]) l dS V.th.deep (le_ker rl _) (map_natCast (residue B) p ▸ un.map _) res)

theorem family_level (m) : 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)) m = sat (𝔱.family n b T (hecke ((blk D b).locus 𝔶 T)) m ⊔ rel₀ _ n S) (hecke ((blk D b).locus 𝔶 S)) := by
  have inn := inner_low G l G'
  have le := family_anti G l G' pure good
  have fl := flat G' inn pure good rfl
  obtain ⟨r, -, k⟩ := ribbon G rfl
  obtain ⟨r', fin, -⟩ := ribbon G' rfl
  generalize 𝔱.family n b S _ = I at *
  generalize 𝔱.family n b T _ = I' at *
  replace le (m) : I' m ⊔ rel₀ _ n S ≤ I m := sup_le (le m) (le_sup_left.trans (k m).2)
  have : IsNoetherianRing (_ ⧸ I' 1 ⊔ rel₀ _ n S) := noeth_of_le fin (le_sup_of_le_left (iInf_le _ 1))
  have one := (le 1).trans r.one.le
  refine eq_sat r (le m) (Ideal.mem_sup_left (by simpa using (r'.pow_mul m 0 1).2 (r'.zero.ge trivial))) ((le_sat_of_sq r.prime one ?_).trans (LocalRingUniversalProperty.sat_sat r.prime (sup_le ?_ ?_)))
  · exact cut_level G.base G'.level ⟨l, fun w a b => (TowerConstituents.deep G'.toReady w a).resolve_left fun k => b (S.isLevel.2 k)⟩ G.unob G'.unob (le_sup_of_le_left r'.one.ge) one
      fun v m i => Ideal.mem_sup_right (η_mem m i)
  · exact fun x k => sat_mono (sup_le_sup_right le_sup_left _) le_rfl ((LocalRingUniversalProperty.sat_sup r.prime).2 (fl m x k))
  · exact (le_sup_right.trans le_sup_left).trans (le_sat r.prime)

end ArtinAllFields.EF.RankInduction₂.Purity₃.PurityFamilies
