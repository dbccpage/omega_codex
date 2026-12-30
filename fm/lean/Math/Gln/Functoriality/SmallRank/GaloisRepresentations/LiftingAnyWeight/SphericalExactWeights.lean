import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.WeightTilings
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1
open AutomorphyLifting.E.CMTypeWeightTiling
namespace OddStepExactWeights
variable {l : ℕ} [Fact l.Prime]

def wv (s : ℕ) (a : ℤ) (j : Fin s) : ℤ := (j : ℕ) - a

lemma map_weightVector_eq (s : ℕ) (a : ℤ) : Finset.univ.val.map (wv s a) = (Z s).map (-a + ·) := by
  rw [Z, Multiset.map_map, ← fin_map]
  exact Multiset.map_congr rfl fun k _ => by simp only [wv, Function.comp]; ring

lemma wv_map_sub_symm {n s e' : ℕ} {a : ℤ} (ha : 2 * a = (n - 1) * (1 - s)) (hN : n + 2 * e' = n * s) :
    (Finset.univ.val.map (wv s a)).map (fun x => 2 * (e' : ℤ) - x) = Finset.univ.val.map (wv s a) := by
  have hz : ((n : ℤ) + 2 * e') = n * s := by exact_mod_cast hN
  have h1 : 2 * (e' : ℤ) + 2 * a = s - 1 := by linear_combination hz + ha
  rw [map_weightVector_eq, Multiset.map_map]
  conv_rhs => rw [← Z_rev s, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp]
  linarith

lemma weightsAdmissible {n s e' : ℕ} {a : ℤ} (ha : 2 * a = (n - 1) * (1 - s)) (hN : n + 2 * e' = n * s) (K : Fld) :
    IsConjugateSymmetricWeights (l := l) K (2 * e') fun _ => Finset.univ.val.map (wv s a) :=
  fun _ => ⟨fun _ _ => rfl, fun _ _ _ => (wv_map_sub_symm ha hN).symm⟩

lemma progression_eq_map_range {n s : ℕ} {a : ℤ} (ha : 2 * a = (n - 1) * (1 - s)) :
    apM n s = ((Multiset.range n).map fun j : ℕ => a + (s : ℤ) * j).map fun x : ℤ => (x : ℂ) - ((n : ℂ) - 1) / 2 := by
  have hc : (2 : ℂ) * a = ((n : ℂ) - 1) * (1 - s) := by exact_mod_cast ha
  rw [Multiset.map_map, apM]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp]
  push_cast
  linear_combination (-1 / 2 : ℂ) * hc

lemma tile {n s e' : ℕ} {a : ℤ} (ha : 2 * a = (n - 1) * (1 - s)) (hN : n + 2 * e' = n * s) :
    multisetSumset (apM n s) ((Finset.univ.val.map (wv s a)).map fun x : ℤ => (((e' : ℤ) - x : ℤ) : ℂ)) = apM (n * s) 1 := by
  have hc : (n : ℂ) + 2 * e' = n * s := by exact_mod_cast hN
  have e2 : (Finset.univ.val.map (wv s a)).map (fun x : ℤ => (((e' : ℤ) - x : ℤ) : ℂ)) =
      (Finset.univ.val.map (wv s a)).map fun x : ℤ => (x : ℂ) - e' := by
    conv_lhs => rw [← wv_map_sub_symm ha hN, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp]
    push_cast
    ring
  rw [e2, progression_eq_map_range ha, sumM_map_map _ _ (fun x : ℤ => (x : ℂ) - (((n * s : ℕ) : ℂ) - 1) / 2) (fun x y => by
    push_cast; linear_combination (-1 / 2 : ℂ) * hc), H1 n s a (wv s a) fun _ => rfl, Z, Multiset.map_map, apM]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp]
  push_cast
  ring

lemma progression_one_nodup (N : ℕ) : (apM N 1).Nodup := by
  refine (Multiset.nodup_range N).map fun x y h => ?_
  simpa using h

lemma infinityType_of_progression {K : Fld} [NumberField K] {n s : ℕ} {a : ℤ} (ha : 2 * a = (n - 1) * (1 - s)) {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} (ap : HasArithmeticProgressionWeights π s) : InfinityTypeMatchesHodgeTate ι π (htx l ∅ n s a) := fun φ => by
  rw [ap, progression_eq_map_range ha, Multiset.map_map]
  simp only [htx, sw, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp
  ring

lemma reps_ell (hFl : PolarisedDeformation.K.Fl) {K : Fld} (fdK : Fd K) :
    ∃ T : Finset (Ideal Zb), GreenbergWilesCohomology.Reps (kp K) T ∧ (∀ P ∈ T, P.IsMaximal ∧ (l : Zb) ∈ P) ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K) T Q) := by
  have lp : l.Prime := Fact.out
  obtain ⟨T, rT, tT, cT⟩ := reps_of hFl fdK.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  refine ⟨T, rT, tT, fun Q hQ => ⟨fun hl => cT Q ⟨hQ, hl⟩, fun h => ?_⟩⟩
  obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
  exact nat_mem_smul.2 (tT Q' hQ').2

end OddStepExactWeights
end AutomorphyLifting.X
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1
open AutomorphyLifting.E.CMTypeWeightTiling
namespace OddStepExactWeights

lemma two_primes {Q : Ideal Zb} (hQ : Q.IsMaximal) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q)
    (h1 : (p : Zb) ∈ Q) (h2 : (q : Zb) ∈ Q) : False := by
  obtain ⟨u, v, e⟩ : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes pp qp).2 ne)
  have e' : (u : Zb) * (p : Zb) + (v : Zb) * (q : Zb) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  have : (1 : Zb) ∈ Q := by
    rw [← e']
    exact Q.add_mem (Q.mul_mem_left _ h1) (Q.mul_mem_left _ h2)
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 this)

end OddStepExactWeights
open OddStepExactWeights

theorem exactWeightsOddStep_of_tower (hL : L1A) (hF : ExistsAuxiliaryInducedCharacter) (hI : AbelianAutomorphicInductionAnyWeight) (hA : AutomorphyLifting.T.AdequateTensorInduced) (hB : AutomorphyLifting.T.BfF) (hT : AutomorphyLifting.T.Tow) (_hG : E.GaloisRepresentationExistsEveryRank)
    (hAt : E.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hSim : PolarisedDeformation.K.Sim) (hIm : PolarisedDeformation.H.ImUp) (hFl : PolarisedDeformation.K.Fl) : ExactWeightsOddStep := by
  intro l n s a _ K _ ι π r l2 os ls ha bf rg ap sph att bg P hP hlP
  have lp : l.Prime := Fact.out
  have n1 := rg.one
  have n0 : 0 < n := by omega
  have s0 : 0 < s := os.pos
  have fdK := bf.fd
  have hU : π.Unitary := rg.conjSelfDual₂.1
  obtain ⟨e', he'⟩ := ex_e s0 (os.add_one.mul_left n)
  obtain ⟨B₀, hB₀⟩ := (hLo n K π P n0 fdK hU).2.2.1
  obtain ⟨p, hpl, pp⟩ := Nat.exists_infinite_primes (l + 1)
  have pl : p ≠ l := by omega
  obtain ⟨Bs, hBs⟩ : ∃ Bs : Finset ℕ, Bs = insert p (B₀.erase l) := ⟨_, rfl⟩
  have lB : l ∉ Bs := by simp [hBs, pl.symm]
  have pB : p ∈ Bs := by simp [hBs]
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (Ideal Zb), Z = {Q | Q.IsMaximal ∧ ¬ Off Bs Q} := ⟨_, rfl⟩
  have mZ : ∀ {Q}, Q ∈ Z ↔ Q.IsMaximal ∧ ¬ Off Bs Q := fun {Q} => by rw [hZ]; rfl
  obtain ⟨X₀, fX₀, -, -, rX₀, -, -⟩ := hIm l n K r fdK att.1
  obtain ⟨K₁, t1, f1, tz, tl, bg1, -⟩ := hT l n K X₀ r Bs {l} fdK att.1 fX₀
    (Finset.disjoint_singleton_right.2 lB)
  replace bg1 := bg1 bg
  have le1 : K ≤ K₁ := le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := f1.1.fd
  have bf1 : IsDefiniteUnitaryBaseField l (n * s) K₁ := (hB l (n * s) K lp).1 K₁ bf t1
  obtain ⟨X, fX, gX, KX, rX, cX, up⟩ := hIm l n K₁ r f1 (att.1.mono (Gal_anti le1))
  have gX' : GalOver (kp K₁) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  have zl : ∀ Q ∈ Z, (l : Zb) ∉ Q := fun Q h hl => by
    obtain ⟨hQ, ho⟩ := mZ.1 h
    apply ho
    intro q hq qp m
    exact two_primes hQ qp lp (fun e => lB (e ▸ hq)) m hl
  have dvZ : IsSplitPlaceSetAwayFromEll l K₁ Z := ⟨fun Q h => (mZ.1 h).1, fun Q h => (tz Q (mZ.1 h).1 (mZ.1 h).2).1, zl,
    ⟨Bs, fun Q h => (mZ.1 h).2⟩, fun Q h g _ => mZ.2 ⟨WeilDeligneTheory.max_smul _ (mZ.1 h).1, fun o => (mZ.1 h).2
      fun q hq qp m => o q hq qp (nat_mem_smul.2 m)⟩⟩
  have zne : Z.Nonempty := by
    obtain ⟨Q₀, h0, h1⟩ := exists_over pp
    exact ⟨Q₀, mZ.2 ⟨h0, fun o => o p pB pp h1⟩⟩
  have sphZ : ∀ Q : Ideal Zb, Q.IsMaximal → Q ∉ Z → Sph π Q := fun Q hQ hz => by
    by_cases hl : (l : Zb) ∈ Q
    · exact sph Q hQ hl
    · have o : Off Bs Q := by
        by_contra z
        exact hz (mZ.2 ⟨hQ, z⟩)
      exact hB₀ Q hQ fun q hq qp m => o q (by
        rw [hBs]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun e => hl (e ▸ m), hq⟩)) qp m
  have trivZ : ∀ Q ∈ Z, ∀ g ∈ loc K₁ Q, red r g = 1 := fun Q h g hg =>
    rX₀ g ((tz Q (mZ.1 h).1 (mZ.1 h).2).2 hg)
  obtain ⟨T₀, rT, mx, hout⟩ := reps_ell (l := l) hFl f1
  have H := H1 n s a (wv s a) fun _ => rfl
  choose θe hθ using fun b : ℤ => exists_eps (l := l) b
  have rr : ∀ Q, IsRep (loc K₁ Q) r := fun Q => att.1.mono (loc_le.trans (Gal_anti le1))
  have sim0 : ∀ Q ∈ T₀, ∀ b : ℤ, IsRep (loc K₁ Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K₁ Q (c1 (θe b)) (fun _ => {b}) := fun Q h b =>
    (hSim l n n K₁ Q r r ⟨inferInstance, (mx Q h).1, (mx Q h).2⟩ (rr Q) (rr Q)).2.2.2.2.2.1 b (θe b) (hθ b)
  obtain ⟨L, M, _, σ, θ, W, χ, tL, -, dj2, dj3, har, zL, sL, -, -, hb⟩ := hF l s e' false K₁ X ι Z T₀
    (fun _ _ => Finset.univ.val.map (wv s a)) (fun _ _ j _ => wv s a j) (fun _ _ j => θe (wv s a j)) s0 dvZ
    (fun _ => weightsAdmissible ha he' K₁) ls f1 fX gX' rT hout
    (fun Q h => (bf1.ell Q (mx Q h).1 (mx Q h).2).1) (fun _ _ _ _ _ => rfl)
    (fun _ Q h j => ⟨(sim0 Q h _).1, (sim0 Q h _).2.1, (sim0 Q h _).2.2, fun _ _ => rfl⟩)
  obtain ⟨fil, imw, uW, -⟩ := hb true
  have fL := har.fdL
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := nf L
  have leL := le_of_fieldTower₃ tL
  have leM : K₁ ≤ M := leL.trans har.le
  obtain ⟨imE, -, irL⟩ := up X L le_rfl leL dj2
  obtain ⟨-, -, irM⟩ := up X M le_rfl leM dj3
  have iL := irL bg1.1
  have iM := irM bg1.1
  have gL : Irr (Gal L) (gen r) := (TensorProductLifting.irr_gen iL).mono inf_le_left
  have tKL := t1.trans tL
  have leKL : K ≤ L := le1.trans leL
  have atK := (hAt l n K ι π (hf n) r).2 n0 hU att
  obtain ⟨πL, uL, bc⟩ := atK.2.2.2.2.2.2 L tKL gL
  obtain ⟨-, uC, -, -, -, uAP, uP⟩ := hUp n K L π πL fdK tKL hU uL bc
  have aL : IsAttachedHalfExponent πL ι (hf n) r := (atK.1 L πL leKL).1 bc
  have rL : IsRep (Gal L) r := att.1.mono (Gal_anti leKL)
  have apL : HasArithmeticProgressionWeights πL s := (uAP s).1 ap
  have raL : πL.IsRegularAlgebraic := regularAlgebraic_of_infinityType_htx s0 (infinityType_of_progression (ι := ι) ha apL)
  obtain ⟨adT, irT⟩ := TensorProductBigness.adequate_and_irreducible_tensor hA n0 s0 inferInstance fX rL fil.rep cX rX iL
    (imE ▸ bg1.2.1) imw uW
  have tileL : ∀ φ, multisetSumset (πL.inf (rsC L φ)) (wD ι e' (fun _ => Finset.univ.val.map (wv s a)) φ) =
      apM (n * s) 1 := fun φ => by
    rw [apL]
    exact tile ha he'
  obtain ⟨B, cB, raB, iB, aB, sB⟩ := hI l n s e' L M σ ι _ (θ true) (W true) (χ true) πL r
    har fil n0 (uC rg.conjSelfDual₂) raL aL he' (fun φ => by rw [tileL φ]; exact progression_one_nodup _)
    ((TensorProductLifting.irr_gen iM).mono inf_le_left)
  have N0 : 0 < n * s := Nat.mul_pos n0 s0
  have N1 : 1 < n * s := Nat.lt_of_lt_of_le n1 (Nat.le_mul_of_pos_right _ s0)
  have apB : HasArithmeticProgressionWeights B 1 := fun τ => by
    obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
    have e2 : rsC L φ = τ := RingHom.ext hφ
    rw [← e2, iB φ]
    exact tileL φ
  have w0 : W0 B := (hLo _ L B P N0 fL cB.1).1.2 ⟨cB, apB⟩
  have splZ : ∀ Q ∈ Z, Spl L Q := fun Q h => spl_mono f1.1 fL.1 leL (dvZ.spl Q h)
  have sphB : ∀ Q : Ideal Zb, Q.IsMaximal → Q ∉ Z → Sph B Q := fun Q hQ h =>
    (sB Q hQ).1 ((uP Q).2.1 (sphZ Q hQ h))
  have rgB : Rg B := ⟨N1, fL, cB, raB, fun Q hQ => by
    by_cases h : Q ∈ Z
    · exact Or.inl (splZ Q h)
    · exact Or.inr (sphB Q hQ h)⟩
  have dvL : IsSplitPlaceSetAwayFromEll l L Z := ⟨dvZ.max, splZ, dvZ.ne, dvZ.fin, fun Q h g hg =>
    dvZ.inv Q h g (Gal_anti (maximalReal_mono leL) hg)⟩
  have bfL : IsDefiniteUnitaryBaseField l (n * s) L := (hB l (n * s) K₁ lp).1 L bf1 tL
  have big : Big L (red (tn r (W true))) := ⟨irT, adT, fun h z hz => leL (bg1.2.2 h z hz)⟩
  obtain ⟨cT', dE⟩ := hL l (n * s) L ι B (tn r (W true)) Z l2 rgB w0.2 bfL aB big dvL zne
    (fun Q h g hg => reduction_tensorRep_eq_one (trivZ Q h g (loc_mono leL hg)) ((zL Q h).2.2 true g hg)) sphB P hP hlP
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  have tL' : LocalLiftingRing.At l L P := ⟨inferInstance, hP, hlP⟩
  have tK : LocalLiftingRing.At l K P := ⟨inferInstance, hP, hlP⟩
  have rLP : IsRep (loc L P) r := att.1.mono (loc_le.trans (Gal_anti leKL))
  have rKP : IsRep (loc K P) r := att.1.mono loc_le
  have rW : IsRep (loc L P) (W true) := fil.rep.mono loc_le
  obtain ⟨-, cW, dW⟩ := fil.ell P hP hlP
  have sim := hSim l n _ L P r (W true) tL' rLP rW
  have crL : PadicHodge.D.cris n l L P r := (sim.2.2.1 cT').1 s0 cW
  obtain ⟨h, dh⟩ := Lw.ex n l L P r tL' rLP crL
  have s1 : loc K P ≤ Gal K₁ := (tl P hP fun o => o l (by simp) lp hlP).2
  have lKL : loc K P ≤ loc L P := by
    rw [loc_eq leL (sL rfl P hP hlP), loc_eq le1 s1]
  have res := Lw.res n l L K P r r tL' tK lKL rLP rKP (.refl _ _)
  have rTn : IsRep (loc L P) (tn r (W true)) := aB.1.mono loc_le
  have dT := sim.2.1 h _ dh dW
  have un2 := (Lw.uniq _ l L P _ _ _ tL' rTn dE).1 dT
  have nz : (Finset.univ.val.map (wv s a)) ≠ 0 := fun z => by
    have c1 : Multiset.card (Finset.univ.val.map (wv s a)) = s := by
      rw [Multiset.card_map]; exact Finset.card_fin _
    rw [z] at c1
    exact s0.ne' (c1.symm.trans Multiset.card_zero)
  have fin : PadicHodge.D.dR n l K P r fun _ => (Multiset.range n).map fun j : ℕ => a + s * j :=
    res.2 _ ((Lw.uniq n l L P r h _ tL' rLP dh).2 fun j hj => PolarisedDeformation.K.monomialIrreducibility_statement.1 _ _ _ nz (by
      rw [← un2 j hj]; exact (Z_eta _ j).trans H.symm))
  exact ⟨res.1 crL, fin⟩

end AutomorphyLifting.X
end
end
