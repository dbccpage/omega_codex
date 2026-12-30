import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.TransportLemmas.Hypotheses
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.TransportLemmas.PrincipalSeriesChain
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal Ex Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.ordWild ArtinAllFields.OperatorCalculus.tens UnipotentRadical₂.IsTransform₂ Frame.cxR Frame.framePermuteCharacters OrdinaryComplexParts.Eqv OrdinaryComplexParts.Absent CyclicPatchedModules.coefficientGradedMap An.Places.test TransportLemmas.wildOrdinaryRoots

set_option maxHeartbeats 600000 in
theorem Ex.Stages.transport (𝔱 : ComplexChoices W D) {k} (dp : S.IsDeep) (hb : b + 2 * D.b ≤ k) [IsNoetherianRing A] {ρ : _ →+* A} (𝔰 : Stages (𝔱.fr (k + k + 1) S) ρ)
    (wt : (𝔱.fr _ S).weightIdeal₂ (blk D b) ≤ RingHom.ker ρ) {𝔵 : Ideal A} (q : 𝔵.IsPrime) (mem : (p : A) ∈ 𝔵)
    (clear : ∀ (v : WildPrime D.K) (I J : Finset (Fin (k + k + 1 + 1))), (∃ i ∈ J, i ∉ I ∧ k < i) → ∃ g : Dec v.1, g.1.1 ∈ v.1.place.I ∧ ρ (∏ i ∈ I, (𝔱.fr _ S).δR v g i - ∏ i ∈ J, (𝔱.fr _ S).δR v g i) ∉ 𝔵)
    {γ} (hγ : 𝔰.IsOrderingTransform 𝔱.𝔫 1 (.last D _) (degree D k) γ) {ψ : A →+* B} (up : IsUnit (p : B)) (hψ : ∀ a ∉ 𝔵, IsUnit (ψ a)) {f : B →+* K} (w : f (ψ (ρ (𝔱.fr _ S).wInLimitRing)) = 0)
    {𝔐 : Submonoid ((𝔱.fr (k + k + 1) S).Ops 𝔱.𝔫)} (const : ∀ T ∈ 𝔐, (𝔱.fr _ S).IsConst T) {θ : _ → K} (mul : ∀ T ∈ 𝔐, ∀ T' ∈ 𝔐, θ (T * T') = θ T * θ T') {j}
    (sees : (𝔰.ord 𝔱.𝔫 1).SeesAt (𝔰.ord 𝔱.𝔫 (.last D _)) 𝔐 (f.comp ψ) θ j (degree D k) γ)
    (ab : ((𝔱.fr _ S).cxR (𝔱.comp _ (k + 1 + b) S) (f.comp ((ψ.comp ρ).comp ((𝔱.fr _ S).framePermuteCharacters (.last D _))))).Absent 𝔐 θ) :
    ∃ C C' t, ((𝔱.fr _ S).cxR (𝔱.crit _ b S) (ψ.comp ρ)).Eqv C ∧ ((𝔱.fr _ S).cxR (𝔱.crit _ (k + 1 + b) S) ((ψ.comp ρ).comp ((𝔱.fr _ S).framePermuteCharacters (.last D _)))).Eqv C' ∧
      C.IsTr C' {T | (𝔱.fr _ S).IsConst T} (degree D k) t ∧ C.SeesAt C' 𝔐 f θ j (degree D k) t := by
  have hN : D.N = 2 * D.b + 1 := rfl
  have h : b + D.N ≤ k + k + 1 + 1 := by omega
  have h' : k + 1 + b + D.N ≤ k + k + 1 + 1 := by omega
  have ok (σ) : (𝔰.y σ).Ok := NumberedRootTwist.ok_map_sqMap (InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr _ S) dp) 𝔰.st _
  have nil (j) := (𝔰.st j).nil
  have sv (a : Fin D.N) : k + 1 + b + a = k + 1 + (sh b a : Fin (k + k + 1 + 1)).1 := by rw [InductionComplexes.sh_val h, add_assoc]
  obtain ⟨e₁⟩ := TransportLemmas.iso_ps 𝔱.𝔫 (ok 1) 𝔱.V.set_le (ok 1) (sh b) (InductionComplexes.block 𝔱 h) rfl fun v _ a _ => by rw [show (InductionComplexes.block 𝔱 h).idx v a = sh b a from Fin.ext (InductionComplexes.sh_val h a).symm]
  obtain ⟨e₂⟩ := TransportLemmas.iso_ps 𝔱.𝔫 (ok 1) 𝔱.V.set_le (ok (.last D _)) (sh b) (InductionComplexes.block 𝔱 h') rfl fun v m a => TransportLemmas.chr_last 𝔱 𝔰 m (.inl (sv a))
  obtain ⟨c, d⟩ := TransportLemmas.wildOrdinaryRoots_dvd_pow 𝔱.V (y := 𝔰.y 1) (sh b)
  have test (w) := (NumberedRootTwist.isTest_tw 𝔱.V (TransportLemmas.emb 𝔱 𝔰) w _ nil d true).2
  have last := TransportLemmas.baseChange_blkWild_permuted 𝔱 dp 𝔰 h' fun v a => TransportLemmas.last_eq v (.inl ((InductionComplexes.sh_val h' a).trans (sv a)))
  have E₁ := 𝔰.eqv 𝔱.𝔫 1 dp (InductionComplexes.fin_crit 𝔱 dp h) (TransportLemmas.baseChange_blkWild_permuted (b := b) 𝔱 dp 𝔰 h (fun _ _ => rfl) true (by rw [ComplexChoices.crit, NumberedRootTwist.tw])) ψ up
  have E₂ := 𝔰.eqv 𝔱.𝔫 _ dp (InductionComplexes.fin_crit 𝔱 dp h') (last true (by rw [ComplexChoices.crit, NumberedRootTwist.tw])) ψ up
  have E₃ := 𝔰.eqv 𝔱.𝔫 _ dp (InductionComplexes.fin_comp 𝔱 dp h') (last false (by rw [ComplexChoices.comp, NumberedRootTwist.tw])) (f.comp ψ) (map_natCast f p ▸ up.map f)
  rw [Frame.framePermuteCharacters_one, RingHom.comp_id] at E₁
  rw [RingHom.comp_assoc ρ, RingHom.comp_assoc] at E₃
  have ws := TransportLemmas.delta_eq_cyclotomic_pow 𝔱 𝔰 h wt
  replace ab := ab.eqv E₃
  rw [NumberedRootTwist.tw] at ab
  have key := TransportLemmas.chain (f := f) (𝔑 := {T | (𝔱.fr _ S).IsConst T}) (𝔰.push 𝔱.𝔫 1) (𝔰.push 𝔱.𝔫 (.last D _)) (ok 1) (ok _) (𝔰.sharp_eq _ _) 𝔰.ae (TransportLemmas.halves 𝔱 h h') (TransportLemmas.isSwap 𝔱 𝔰 h _) mem (TransportLemmas.isClear 𝔱 𝔰 h mem clear) up hψ
    (w := TransportLemmas.cst 𝔰 (.X (𝔱.fr _ S).w)) (by rwa [TransportLemmas.x_cst]) (TransportLemmas.isPs 𝔱.V (ok 1) _ ws) (TransportLemmas.tower_ps _ (ok 1) 𝔱.V.set_le _) e₁ e₂
    ⟨⟨𝔱.V.isTest_alg 𝔱.V.𝒱 𝔱.V.k 0 nil (TransportLemmas.emb 𝔱 𝔰) fun i u a => TransportLemmas.wildOrdinaryRoots 𝔱.V (𝔰.y 1) (sh b) i u (a - 1), 0, 𝔱.V.isSlope_alg _ _ _ nil _ _⟩, test fun _ => 0, test (TransportLemmas.cst 𝔰 (.X (𝔱.fr _ S).w))⟩
    (TransportLemmas.resolves 𝔱.V (ok 1) _ ws _) (fun i => 𝔱.V.toCrit 0 _ _ _ _) (fun i => TransportLemmas.exists_baseChange_critTest_quotient 𝔱 (nil _) _ _ _) (TransportLemmas.radDim_eq 𝔱 h) hγ
    (fun a b => funext fun i => (Sh.Oper.pushHom (𝔰.φ _ i.1) subset_rfl).map_mul (a i) (b i)) const (fun _ => 𝔰.op_eq _ _) mul sees ab E₁ E₂
  exact key

end ArtinAllFields.EF.RankInduction₂
