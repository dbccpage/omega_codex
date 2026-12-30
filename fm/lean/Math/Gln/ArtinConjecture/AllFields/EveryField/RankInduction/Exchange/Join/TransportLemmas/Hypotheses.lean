import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.TransportLemmas.WildCharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.SimpleTransforms
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrderingAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CriticalTestBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.BaseField
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Ex.TransportLemmas
open CategoryTheory Gal InductionComplexes
open Pat (OO ultraLimitHom StageIndex₂)
open _root_.ArtinAllFields.Cx (part)
variable {p : ℕ} [Fact p.Prime] {W A B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b b' k : ℕ} {S : D.K.Lev} [CommRing A] [CommRing B] (𝔱 : ComplexChoices W D)

theorem last_eq (v : EveryFieldAutomorphy.InV D) {i j : Fin (k + k + 1 + 1)} (h : i.1 = k + 1 + j ∨ j.1 = k + 1 + i) : CharacterOrdering.last D _ v.1 i = j := by
  rw [CharacterOrdering.last, if_pos (show v.1 ∈ DistinguishedWildPrimes D from v.2), Fin.ext_iff, Equiv.coe_addLeft, Fin.val_add_eq_ite, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> omega

theorem halves (h : b + D.N ≤ k + k + 1 + 1) (h' : k + 1 + b + D.N ≤ k + k + 1 + 1) : UnipotentRadical₂.Halves p (block 𝔱 h) (block 𝔱 h') := by
  refine ⟨by omega, Nat.succ_ne_zero _, fun _ => by dsimp only; omega, fun _ => by dsimp only; omega, rfl, 𝔱.V.set_le,
    _, 𝔱.V.idx.symm ⟨⟨D.K.prime (D.B.place 1), ?_⟩, An.BlockExistence.mem_V (w' := D.B.place 1) (by simp) ⟨1, map_one D.sgn, rfl⟩⟩, rfl⟩
  rw [Wild, ← D.K.mover_smul, ArtinSoluble.Place.smul_mem_pPlaces]; exact D.B.place_mem _

theorem radDim_eq (h : b + D.N ≤ k + k + 1 + 1) : UnipotentRadical₂.radDim p (block 𝔱 h) = degree D k := by
  rw [UnipotentRadical₂.radDim, degree, show (k + k + 1 + 1) / 2 = k + 1 by omega, pow_two, finsum_mem_range 𝔱.V.pl.injective, ← finsum_set_coe_eq_finsum_mem]
  exact congrArg _ (finsum_eq_of_bijective _ 𝔱.V.idx.bijective fun u => by rw [← 𝔱.V.pl_eq u 0]; exact Stages.locDeg_eq ..)

section
variable {𝔣 : Frame W n S} {ρ : OO 𝔣.Λ →+* A} (𝔰 : Stages 𝔣 ρ)

abbrev cst : 𝔣.Λ →+* Sh.StageRingProduct 𝔰.R := (Sh.sqMap (R := Sh.TruncatedStageRing 𝔣.Λ) fun i => 𝔰.φ 1 i.1).comp (algebraMap _ _)

theorem x_cst (a) : 𝔰.x (cst 𝔰 a) = ρ (ultraLimitHom _ fun _ => a) :=
  (RingHom.congr_fun (𝔰.eq 1) (algebraMap _ _ a)).symm.trans (by rw [𝔣.framePermuteCharacters_one, RingHom.comp_id]; exact congrArg ρ (Sh.lim_red 𝔣.Λ fun _ => a))

theorem ker_one {σ} {a a' : 𝔣.Λ} (h : ρ (𝔣.framePermuteCharacters σ (ultraLimitHom _ fun _ => a)) = ρ (ultraLimitHom _ fun _ => a')) (j) : 𝔰.φ σ j (algebraMap _ _ a) = 𝔰.φ 1 j (algebraMap _ _ a') :=
  𝔰.ker σ 1 a a' (h.trans (congrArg ρ (RingHom.congr_fun 𝔣.framePermuteCharacters_one _).symm)) j

theorem delta_eq_cyclotomic_pow (h : b + D.N ≤ n + 1) (wt : 𝔣.weightIdeal₂ (blk D b) ≤ RingHom.ker ρ) (i : StageIndex₂) (u) (a : Fin D.N) (γ : Dec (𝔱.V.idx u).1.1) (m : γ.1.1 ∈ (𝔱.V.idx u).1.1.place.I) :
    ((𝔰.y 1).δ (sh b a) (S.loc (𝔱.V.idx u).1.1.place γ.1)).1 i = algebraMap ℤ_[p] _ (D.K.ε γ.1 ^ (cond (𝔱.V.s u) 1 (-1) * D.h a)).val := by
  obtain ⟨κ, r, z, e⟩ := 𝔣.exists_retr
  have := weights 𝔱 h 𝔣 (g := ρ.comp κ) (sup_le (fun _ m => (congrArg ρ (z m)).trans ρ.map_zero) fun _ m => wt ((e _).le (Ideal.mem_map_of_mem κ m))) u a γ m
  have c (z) : (ρ.comp κ).comp 𝔣.x (algebraMap 𝔣.Λ _ z) = ρ (ultraLimitHom _ fun _ => z) := congrArg ρ ((congrArg κ (x_const 𝔣 z)).trans (RingHom.congr_fun r _))
  rw [c, c] at this
  exact (ker_one 𝔰 ((congrArg ρ (RingHom.congr_fun 𝔣.framePermuteCharacters_one _)).trans this) i.1).trans (𝔰.zp 1 _ _)

abbrev emb (i : StageIndex₂) (u) : An.NormalClosureIntegers (𝔱.V.𝒦 u) →+* 𝔰.R i.1 := (𝔰.φ 1 i.1).comp ((algebraMap W _).comp (𝔱.j u))
end

section
variable {𝔣 : Frame W (k + k + 1) S} {ρ : OO 𝔣.Λ →+* A} (𝔰 : Stages 𝔣 ρ) (h : b + D.N ≤ k + k + 1 + 1)

theorem chr_last {v} (m : v ∈ 𝔱.V.set) {i j : Fin (k + k + 1 + 1)} (h : i.1 = k + 1 + j ∨ j.1 = k + 1 + i) (a) :
    UnipotentRadical₂.wildIdeleCharacter 𝔱.𝔫 (𝔰.y (.last D _)) i (part {v} a) = UnipotentRadical₂.wildIdeleCharacter 𝔱.𝔫 (𝔰.y 1) j (part {v} a) := by
  obtain ⟨u, rfl⟩ := m
  rw [← 𝔱.V.pl_eq u 0, ← last_eq (𝔱.V.idx u) h]; exact 𝔰.wildIdeleCharacter_perm ..

theorem isSwap (B') : UnipotentRadical₂.IsSwap p (block 𝔱 h) B' (UnipotentRadical₂.wildIdeleCharacter 𝔱.𝔫 (𝔰.y 1)) (UnipotentRadical₂.wildIdeleCharacter 𝔱.𝔫 (𝔰.y (.last D _))) := by
  have e (i) : (UnipotentRadical₂.half₂ (N := k + k + 1 + 1) i).1 = k + 1 + UnipotentRadical₂.half₁ i := by simp only [UnipotentRadical₂.half₁, UnipotentRadical₂.half₂]; omega
  refine ⟨fun v m i => chr_last 𝔱 𝔰 m (.inr (e i)), fun v m i _ => chr_last 𝔱 𝔰 m (.inl (e i)), fun i a => part_ext 𝔱.𝔫 (fun _ h => h.1) _ _ fun w m => ?_⟩
  obtain ⟨v, -, l⟩ := Sh.FixedFieldPlaces.exists_wild 𝔱.𝔫 S m.1
  obtain rfl := l 0
  have wi := (𝔱.𝔫.stagePlace_wild v 0).1.1 m.1
  have : CharacterOrdering.last D (k + k + 1) ⟨v, wi⟩ = 1 := if_neg fun k => m.2 ⟨𝔱.V.idx.symm ⟨_, k⟩, by rw [← 𝔱.V.pl_eq _ 0, Equiv.apply_symm_apply]⟩
  exact (𝔰.wildIdeleCharacter_perm _ _ ⟨v, wi⟩ i a).trans (by rw [this, Equiv.Perm.one_apply])

theorem isClear {𝔵 : Ideal A} [𝔵.IsPrime] (mem : (p : A) ∈ 𝔵) (clear : ∀ (v : WildPrime D.K) (I J : Finset (Fin (k + k + 1 + 1))), (∃ i ∈ J, i ∉ I ∧ k < i) →
    ∃ g : Dec v.1, g.1.1 ∈ v.1.place.I ∧ ρ (∏ i ∈ I, 𝔣.δR v g i - ∏ i ∈ J, 𝔣.δR v g i) ∉ 𝔵) :
    ∀ v ∈ 𝔱.V.set, ∀ I, UnipotentRadical₂.NotBig I → ∃ᶠ a in nhds 1, 𝔰.x (UnipotentRadical₂.gap (block 𝔱 h) (UnipotentRadical₂.wildIdeleCharacter 𝔱.𝔫 (𝔰.y 1)) v I a) ∉ 𝔵 := by
  rintro _ ⟨u, rfl⟩ I ⟨c, i, m, lt⟩
  let J : Finset (Fin (k + k + 1 + 1)) := Finset.univ.map ⟨UnipotentRadical₂.half₂, fun a b => by simp [UnipotentRadical₂.half₂, Fin.ext_iff]⟩
  have big : ∀ j ∈ J, k < j := Finset.forall_mem_map.2 fun a _ => show k < _ + a.1 by omega
  obtain ⟨j, l, n⟩ := Finset.not_subset.1 fun s : J ⊆ I => by have := big i (Finset.eq_of_subset_of_card_le s (by simp [J, c]) ▸ m); omega
  obtain ⟨g, m, ne⟩ := clear (𝔱.V.idx u).1 {i ∈ I | ¬ (block 𝔱 h).Has (𝔱.V.pl u) i.1} J ⟨j, l, mt (Finset.mem_of_mem_filter _) n, big j l⟩
  have := frequently 𝔱.𝔫 (𝔮 := (𝔵.comap 𝔰.x).comap (cst 𝔰)) (by simpa only [Ideal.mem_comap, map_natCast]) 𝔣.small (I := {i ∈ I | ¬ (block 𝔱 h).Has (𝔱.V.pl u) i.1}) (J := J)
    (𝔱.V.idx u).1.2 ⟨m, g.1.2⟩ (by simpa only [Ideal.mem_comap, map_sub, map_prod, x_cst, Frame.δR] using ne)
  refine this.mono fun a l => ?_
  rwa [Ideal.mem_comap, map_sub, map_prod, map_prod, 𝔱.V.pl_eq, Finset.prod_map] at l
end

theorem exists_baseChange_critTest_quotient {R : Type} [CommRing R] (nil : IsNilpotent (p : R)) (j : ∀ u, An.NormalClosureIntegers (𝔱.V.𝒦 u) →+* R) (w : R) (r) :
    ∃ V, Nonempty (Sh.ComplexBaseChangeData (Ideal.Quotient.mk (.span {w})) (𝔱.V.critTest j 0 0 r) V) ∧ Nonempty (Sh.ComplexBaseChangeData (Ideal.Quotient.mk (.span {w})) (𝔱.V.critTest j w 0 r) V) := by
  have := 𝔱.V.nonempty_baseChange_critical_test 𝔱.V.𝒱 𝔱.V.k 0 (fun u i => r u (i - 1)) j (two_lt D) nil (Ideal.Quotient.mk (.span {w}))
  refine ⟨_, ?_, this w⟩
  rw [(Ideal.Quotient.mk_singleton_self w).trans (Ideal.Quotient.mk _).map_zero.symm]; exact this 0

seal Sh.Num.blkWild NumberedRootTwist.tw ComplexChoices.onBlock An.Places.ordRoots Frame.framePermuteCharacters

theorem nonempty_baseChange_blkWild₂ {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra ℤ_[p] (R' j)] [∀ j, Sh.IsSt p (R' j)]
    {y : Sh.Datum (n + 1) (Sh.StageRingProduct R) S} (ok : y.Ok) (φ : ∀ j, R j →+* R' j) (h : b + D.N ≤ n + 1) {j w r t} {τ : Sh.Tower (n + 1) 𝔱.𝔫.K R} (hτ : τ = (𝔱.𝔫.blkWild y (block 𝔱 h)).obj (NumberedRootTwist.tw 𝔱.V j w r t))
    (d : ∃ c : ℕ, ∀ i u a, r i u a ∣ p ^ c) (j' : ∀ (i : StageIndex₂) u, An.NormalClosureIntegers (𝔱.V.𝒦 u) →+* R' i.1) (w' : Sh.StageRingProduct R') (r' : ∀ i : StageIndex₂, 𝔱.V.ι → Fin D.N → R' i.1)
    (hj : ∀ (i : StageIndex₂) u a, φ i.1 (j i u a) = j' i u a) (hw : ∀ i : StageIndex₂, φ i.1 (w i) = w' i) (hr : ∀ (i : StageIndex₂) u a, φ i.1 (r i u a) = r' i u a) (i : StageIndex₂) :
    Nonempty (Sh.ComplexBaseChangeData (φ i.1) (τ i) ((𝔱.𝔫.blkWild (y.map (Sh.sqMap (R := R) (R' := R') fun i => φ i.1)) (block 𝔱 h)).obj (NumberedRootTwist.tw 𝔱.V j' w' r' t) i)) := by
  subst hτ
  obtain rfl := funext₃ hr
  obtain ⟨c, d⟩ := d
  have nil (j) := (ok.ring j).nil
  exact 𝔱.𝔫.nonempty_baseChange_blkWild (R := R) (R' := R') (B := block 𝔱 h) (fun i => φ i.1) ok 𝔱.V.set_le (NumberedRootTwist.isTest_tw 𝔱.V j w r nil d t).1 i
    (NumberedRootTwist.nonempty_baseChange_criticalTest (R := R) (R' := R') 𝔱.V j w r nil (fun i => φ i.1) hj hw t i).some

variable (dp : S.IsDeep) {ρ : OO (𝔱.fr n S).Λ →+* A} (𝔰 : Stages (𝔱.fr n S) ρ) {σ : CharacterOrdering D n}

theorem δ_perm {𝔣 : Frame W n S} {ρ : OO 𝔣.Λ →+* A} (𝔰 : Stages 𝔣 ρ) (v : WildPrime D.K) {a a'} (e : σ v a = a') (i : StageIndex₂) (g : Dec v.1) :
    𝔰.φ σ i.1 ((𝔣.y.st.δ a (S.loc v.1.place g.1)).1 i) = ((𝔰.y 1).δ a' (S.loc v.1.place g.1)).1 i := by
  have l := congrArg ρ (𝔣.framePermuteCharacters_delta σ v g a)
  rw [e] at l
  delta Frame.δR at l
  have k {A B : Type} [CommRing A] [CommRing B] (y : Sh.Datum (n + 1) A S) (f : A →+* B) (a x) : ((y.map f).δ a x).1 = f (y.δ a x).1 := rfl
  simp only [k]
  generalize (𝔣.y.δ a (S.loc v.1.place g.1)).1 = x, (𝔣.y.δ a' (S.loc v.1.place g.1)).1 = x' at l ⊢
  exact ker_one 𝔰 (a := x) (a' := x') l i.1

theorem roots_eq : 𝔱.roots n b S = wildOrdinaryRoots (R := Sh.TruncatedStageRing (𝔱.fr n S).Λ) 𝔱.V (𝔱.fr n S).y.st (sh b) := rfl

seal ComplexChoices.roots wildOrdinaryRoots

theorem roots_perm (e : ∀ (v : EveryFieldAutomorphy.InV D) (a : Fin D.N), σ v.1 (sh b' a) = sh b a) (i : StageIndex₂) (u : 𝔱.V.ι) (k : Fin D.N) : 𝔰.φ σ i.1 (𝔱.roots n b' S i u k) = wildOrdinaryRoots 𝔱.V (𝔰.y 1) (sh b) i u k := by
  rw [roots_eq]
  exact map_rts_eq_rts (R := Sh.TruncatedStageRing (𝔱.fr n S).Λ) (R' := 𝔰.R) 𝔱.V (y := (𝔱.fr n S).y.st) (sh b') (z := 𝔰.y 1) (sh b) (i := i) (𝔰.φ σ i.1) (𝔰.zp σ i.1) (u := u) (k := k) (δ_perm 𝔰 (𝔱.V.idx u).1 (e (𝔱.V.idx u) k) i)

theorem w_perm (i : StageIndex₂) : 𝔰.φ σ i.1 (algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w)) = cst 𝔰 (.X (𝔱.fr n S).w) i :=
  ker_one 𝔰 (a := .X (𝔱.fr n S).w) (a' := .X (𝔱.fr n S).w) (congrArg ρ ((𝔱.fr n S).framePermuteCharacters_wR σ)) i.1

theorem emb_perm (i : StageIndex₂) (u : 𝔱.V.ι) (a) : 𝔰.φ σ i.1 ((algebraMap W (Sh.TruncatedStageRing (𝔱.fr n S).Λ i.1)).comp (𝔱.j u) a) = emb 𝔱 𝔰 i u a := by
  obtain ⟨s, l⟩ := 𝔰.sub σ i.1
  exact (RingHom.congr_fun l _).trans (congrArg (𝔰.φ 1 i.1) (s.commutes (𝔱.j u a)))

include dp in
theorem baseChange_blkWild_permuted (h : b' + D.N ≤ n + 1) (e : ∀ (v : EveryFieldAutomorphy.InV D) (a : Fin D.N), σ v.1 (sh b' a) = sh b a) (t) {τ : (𝔱.fr n S).Tower 𝔱.𝔫}
    (hτ : τ = 𝔱.onBlock n b' S (NumberedRootTwist.tw 𝔱.V (fun _ u => (algebraMap W _).comp (𝔱.j u)) (fun _ => algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w)) (𝔱.roots n b' S) t)) (i : StageIndex₂) :
    Nonempty (Sh.ComplexBaseChangeData (𝔰.φ σ i.1) (τ i) ((𝔱.𝔫.blkWild (𝔰.y σ) (block 𝔱 h)).obj (NumberedRootTwist.tw 𝔱.V (emb 𝔱 𝔰) (cst 𝔰 (.X (𝔱.fr n S).w)) (wildOrdinaryRoots 𝔱.V (𝔰.y 1) (sh b)) t) i)) := by
  rw [onBlock_eq 𝔱 h] at hτ
  have := nonempty_baseChange_blkWild₂ (R := Sh.TruncatedStageRing (𝔱.fr n S).Λ) (R' := 𝔰.R) 𝔱 (frame_datum_valid_of_isDeep (𝔱.fr n S) dp) (𝔰.φ σ) h hτ (roots_dvd 𝔱) (emb 𝔱 𝔰) (cst 𝔰 (.X (𝔱.fr n S).w)) (wildOrdinaryRoots 𝔱.V (𝔰.y 1) (sh b))
  exact this (emb_perm 𝔱 𝔰) (w_perm 𝔱 𝔰) (roots_perm 𝔱 𝔰 e) i

end ArtinAllFields.EF.RankInduction₂.Ex.TransportLemmas
