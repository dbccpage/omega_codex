import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.HarrisCrystallineWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E.CMTypeWeightTiling
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.mh1
variable {l : ℕ} [Fact l.Prime]

def Z (N : ℕ) : Multiset ℤ := (Multiset.range N).map fun i : ℕ => (i : ℤ)
def Pg (n c : ℕ) : Multiset ℤ := (Multiset.range n).map fun j : ℕ => (c : ℤ) * j

lemma sumM_map_map {R S : Type} [Add R] [Add S] (f g : R → S) (h : R → S) (hh : ∀ x y, f x + g y = h (x + y))
    (s t : Multiset R) : multisetSumset (s.map f) (t.map g) = (multisetSumset s t).map h := by
  simp only [multisetSumset, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
  exact Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => by simp [hh]

lemma Z_rev (N : ℕ) : ((Z N).map fun x => (N : ℤ) - 1 - x) = Z N := by
  simp only [Z, Multiset.map_map]
  rw [← fin_map, ← fin_map]
  conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  have := j.2
  simp only [Function.comp, Fin.revPerm_apply, Fin.val_rev]
  push_cast [Nat.cast_sub (show j.val + 1 ≤ N by omega)]
  ring

lemma Z_eta (N : ℕ) (τ : Qb →+* Ql l) : eta l N τ = Z N := by
  exact fin_map N (fun i : ℕ => (i : ℤ))

lemma Z_grid (a b : ℕ) : Z (a * b) = multisetSumset (Z a) (Pg b a) := by
  rw [Z, ← ke.range_grid a b, Multiset.map_bind]
  simp only [multisetSumset, Z, Pg, Multiset.bind_map, Multiset.map_map]
  refine Multiset.bind_congr fun i _ => Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp]
  push_cast
  ring

lemma shift (a : ℤ) (s t : Multiset ℤ) : multisetSumset (s.map (a + ·)) (t.map (-a + ·)) = multisetSumset s t := by
  rw [sumM_map_map _ _ id (fun x y => by simp only [id]; ring), Multiset.map_id]

lemma prog (n c : ℕ) (a : ℤ) : ((Multiset.range n).map fun j : ℕ => a + (c : ℤ) * j) = (Pg n c).map (a + ·) := by
  simp only [Pg, Multiset.map_map]
  rfl

lemma map_stepProductWeight_eq (m u s : ℕ) (y : ℤ) :
    Finset.univ.val.map (stepProductWeight m u s y) = (multisetSumset (Pg m s) (Z u)).map (y + ·) := by
  have h := CrystallineExpectedWeights.map_add_finProdFinEquiv_eq_sumM (m := m) (k := u) (fun i : Fin m => y + (s : ℤ) * (i : ℕ)) (fun k : Fin u => ((k : ℕ) : ℤ))
  have e : (fun j : Fin (m * u) => stepProductWeight m u s y j) = fun j =>
      (fun i : Fin m => y + (s : ℤ) * (i : ℕ)) (finProdFinEquiv.symm j).1 +
        (fun k : Fin u => ((k : ℕ) : ℤ)) (finProdFinEquiv.symm j).2 := rfl
  rw [show Finset.univ.val.map (stepProductWeight m u s y) = _ from congrArg (fun f => Finset.univ.val.map f) e, h,
    fin_map m (fun i : ℕ => y + (s : ℤ) * i), fin_map u (fun k : ℕ => (k : ℤ)), prog]
  have : ((Multiset.range u).map fun k : ℕ => (k : ℤ)) = Z u := rfl
  rw [this]
  have q := sumM_map_map (y + ·) id (y + ·) (fun x z => add_assoc _ _ _) (Pg m s) (Z u)
  rwa [Multiset.map_id] at q

lemma H1 (n s : ℕ) (a : ℤ) (w : Fin s → ℤ) (hw : ∀ k, w k = (k : ℕ) - a) :
    multisetSumset ((Multiset.range n).map fun j : ℕ => a + (s : ℤ) * j) (Finset.univ.val.map w) = Z (n * s) := by
  have e : Finset.univ.val.map w = (Z s).map (-a + ·) := by
    rw [Z, Multiset.map_map, ← fin_map]
    exact Multiset.map_congr rfl fun k _ => by simp only [hw, Function.comp]; ring
  rw [e, prog, shift, mul_comm, Z_grid, ke.multisetSumset_comm₃]

lemma H2 (n u : ℕ) (a : ℤ) :
    multisetSumset ((Multiset.range n).map fun j : ℕ => a + ((n * u : ℕ) : ℤ) * j)
      (Finset.univ.val.map (stepProductWeight n u u (-a))) = Z (n * (n * u)) := by
  rw [prog, map_stepProductWeight_eq, shift, show n * (n * u) = u * n * n by ring, Z_grid, Z_grid, mul_comm n u,
    ke.multisetSumset_comm₃ (Pg n (u * n)), ke.multisetSumset_comm₃ (Pg n u)]

lemma H3 (n u : ℕ) (a : ℤ) :
    multisetSumset ((Multiset.range n).map fun j : ℕ => a + (u : ℤ) * j)
      (Finset.univ.val.map (stepProductWeight n u (n * u) (-a))) = Z (n * (n * u)) := by
  rw [prog, map_stepProductWeight_eq, shift, show n * (n * u) = u * n * n by ring, Z_grid, Z_grid, mul_comm n u,
    ke.multisetSumset_comm₃ (Pg n u), ke.multisetSumset_assoc, ke.multisetSumset_comm₃ (Pg n (u * n)), ke.multisetSumset_assoc]

section
variable {n N s e' c : ℕ} {a : ℤ} {w : Fin c → ℤ} (Φ : Set (Ideal Zb))

lemma ht_gen (H : multisetSumset ((Multiset.range n).map fun j : ℕ => a + (s : ℤ) * j) (Finset.univ.val.map w) = Z N)
    (hN : n + 2 * e' = N) (τ : Qb →+* Ql l) :
    multisetSumset (htx l Φ n s a τ) (Finset.univ.val.map fun j => sw Φ τ (w j) (2 * e' - w j)) = eta l N τ := by
  rw [Z_eta]
  by_cases h : ∃ P ∈ Φ, Induces τ P
  · simp only [htx, sw, if_pos h]
    exact H
  · simp only [htx, sw, if_neg h]
    have e1 : ((Multiset.range n).map fun j : ℕ => ((n : ℤ) - 1 - (a + (s : ℤ) * j))) =
        ((Multiset.range n).map fun j : ℕ => a + (s : ℤ) * j).map fun x => (n : ℤ) - 1 - x := by
      rw [Multiset.map_map]; rfl
    have e2 : (Finset.univ.val.map fun j => 2 * (e' : ℤ) - w j) =
        (Finset.univ.val.map w).map fun x => 2 * (e' : ℤ) - x := by
      rw [Multiset.map_map]; rfl
    rw [e1, e2, sumM_map_map _ _ (fun x => (N : ℤ) - 1 - x) (fun x y => by
      subst hN; push_cast; ring), H, Z_rev]

lemma sumM_htx_wC_eq_apM (ι : Ql l ≃+* ℂ) (φ : Qb →+* ℂ)
    (H : multisetSumset ((Multiset.range n).map fun j : ℕ => a + (s : ℤ) * j) (Finset.univ.val.map w) = Z N)
    (hN : n + 2 * e' = N) :
    multisetSumset ((htx l Φ n s a (ι.symm.toRingHom.comp φ)).map fun x : ℤ => ((n : ℂ) - 1) / 2 - x)
      (characterInfinityType ι Φ e' w φ) = apM N 1 := by
  have e1 : characterInfinityType ι Φ e' w φ = (Finset.univ.val.map fun j =>
      sw Φ (ι.symm.toRingHom.comp φ) (w j) (2 * e' - w j)).map fun x : ℤ => (((e' : ℤ) - x : ℤ) : ℂ) := by
    rw [Multiset.map_map]; rfl
  rw [e1, sumM_map_map _ _ (fun x : ℤ => ((N : ℂ) - 1) / 2 - x) (fun x y => by
    subst hN; push_cast; ring), ht_gen Φ H hN, Z_eta, ← Z_rev, Z, Multiset.map_map, Multiset.map_map, apM]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp]
  push_cast
  ring
end

lemma regularAlgebraic_of_infinityType_htx {K : Fld} [NumberField K] {n s : ℕ} {a : ℤ} {ι : Ql l ≃+* ℂ} {Φ : Set (Ideal Zb)} {π : Cusp K (Fin n)}
    (s0 : 0 < s) (h : InfinityTypeMatchesHodgeTate ι π (htx l Φ n s a)) : π.IsRegularAlgebraic := by
  have key : ∀ τ : K →+* ℂ, ∃ t : Fin n → ℤ, Antitone t ∧
      π.inf τ = Finset.univ.val.map fun i => -((t i : ℂ) + AutomorphicRepresentationsGL.rhoB n i) := fun τ => by
    obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
    have e2 : rsC K φ = τ := RingHom.ext hφ
    rw [← e2, h φ]
    have s1 : (0 : ℤ) ≤ (s : ℤ) - 1 := by omega
    by_cases c : ∃ P ∈ Φ, Induces (ι.symm.toRingHom.comp φ) P
    · refine ⟨fun i => a + ((s : ℤ) - 1) * ((n : ℤ) - 1 - (i : ℕ)), fun i j hij => ?_, ?_⟩
      · have : ((i : ℕ) : ℤ) ≤ (j : ℕ) := by exact_mod_cast hij
        simp only
        nlinarith
      · simp only [htx, sw, if_pos c, Multiset.map_map]
        rw [← fin_map]
        conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
        refine Multiset.map_congr rfl fun j _ => ?_
        have := j.2
        simp only [Function.comp, Fin.revPerm_apply, Fin.val_rev, AutomorphicRepresentationsGL.rhoB]
        push_cast [Nat.cast_sub (show j.val + 1 ≤ n by omega)]
        ring
    · refine ⟨fun i => -a - ((s : ℤ) - 1) * (i : ℕ), fun i j hij => ?_, ?_⟩
      · have : ((i : ℕ) : ℤ) ≤ (j : ℕ) := by exact_mod_cast hij
        simp only
        nlinarith
      · simp only [htx, sw, if_neg c, Multiset.map_map]
        rw [← fin_map]
        refine Multiset.map_congr rfl fun j _ => ?_
        simp only [Function.comp, AutomorphicRepresentationsGL.rhoB]
        push_cast
        ring
  choose t ht using key
  exact ⟨t, fun τ => ht τ⟩

end AutomorphyLifting.E.CMTypeWeightTiling
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.mh1
namespace CMTypeWeightTiling
variable {l : ℕ} [Fact l.Prime]

lemma reps_phi (hFl : PolarisedDeformation.K.Fl) {K : Fld} {Φ : Set (Ideal Zb)} (fdK : Fd K) (cmt : IsPlaceCMType l K Φ) :
    ∃ T : Finset (Ideal Zb), GreenbergWilesCohomology.Reps (kp K) T ∧ (∀ P ∈ T, P ∈ Φ) ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K) T Q) := by
  have lp : l.Prime := Fact.out
  obtain ⟨T, rT, tT, cT⟩ := reps_of hFl fdK.1.tr.1 (S := Φ) (B := {l})
    fun P h => ⟨(cmt.max P h).1, fun o => o l (by simp) lp (cmt.max P h).2⟩
  refine ⟨T, rT, tT, fun Q hQ => ⟨fun hl => ?_, fun h => ?_⟩⟩
  · by_cases hΦ : Q ∈ Φ
    · exact cT Q hΦ
    · obtain ⟨c, cc⟩ := mh1.exists_conj
      have cG : c ∈ Gal (kp K) := PolarisedDeformation.hf.tr_conj fdK.1.tr cc
      have cn := fdK.1.cx c cc
      have hc : c • Q ∈ Φ := by
        by_contra z
        exact hΦ ((cmt.cj Q hQ hl c cG cn).2 z)
      obtain ⟨Q', hQ', g, hg, e⟩ := not_out (cT _ hc)
      intro o
      refine o Q' hQ' ⟨c⁻¹ * g, mul_mem (inv_mem cG) hg, ?_⟩
      rw [mul_smul, ← e, inv_smul_smul]
  · obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
    exact nat_mem_smul.2 (cmt.max Q' (tT Q' hQ')).2

lemma ex_e {n s : ℕ} (s0 : 0 < s) (ev : Even (n * (s + 1))) : ∃ e', n + 2 * e' = n * s := by
  obtain ⟨t, ht⟩ := ev
  have h1 : n * (s + 1) = n * s + n := by ring
  have h2 : n ≤ n * s := Nat.le_mul_of_pos_right _ s0
  exact ⟨t - n, by omega⟩

end CMTypeWeightTiling
open CMTypeWeightTiling

theorem T.crystallineExpectedWeightsEveryRank_of_attached (hL : MinimalLiftingEveryRank) (hF : T.HarrisInducedUnramifiedEveryRank) (hI : T.AbelianInductionEveryRank) (hA : AutomorphyLifting.T.AdequateTensorInduced) (hB : AutomorphyLifting.T.BfF) (hG : GaloisRepresentationExistsEveryRank)
    (hAt : At) (hUp : PolarisedDeformation.K.Up) (_hLo : PolarisedDeformation.K.Lo) (hSim : PolarisedDeformation.K.Sim)
    (hIm : PolarisedDeformation.H.ImUp) (hFl : PolarisedDeformation.K.Fl) : T.CrystallineExpectedWeightsEveryRank := by
  intro l n s a _ K _ ι Φ π r l2 n1 s0 ev ls bf cmt conjSelfDual₂ inf sph att bg P hP hlP
  have n0 : 0 < n := by omega
  have fdK := bf.fd
  have hU := conjSelfDual₂.1
  have lp : l.Prime := Fact.out
  obtain ⟨X, fX, gX, KX, rX, cX, up⟩ := hIm l n K r fdK att.1
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨T₀, rT, tT, hout⟩ := reps_phi hFl fdK cmt
  obtain ⟨e', he'⟩ := ex_e s0 ev
  obtain ⟨w, hw⟩ : ∃ w : Fin s → ℤ, ∀ j, w j = (j : ℕ) - a := ⟨_, fun _ => rfl⟩
  have H := H1 n s a w hw
  choose θe hθ using fun b : ℤ => exists_eps (l := l) b
  have rr : ∀ Q, IsRep (loc K Q) r := fun Q => att.1.mono loc_le
  have mx : ∀ Q ∈ T₀, Q.IsMaximal ∧ (l : Zb) ∈ Q := fun Q h => cmt.max Q (tT Q h)
  have sim0 : ∀ Q ∈ T₀, ∀ b : ℤ, IsRep (loc K Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K Q (c1 (θe b)) (fun _ => {b}) := fun Q h b =>
    (hSim l n n K Q r r ⟨inferInstance, (mx Q h).1, (mx Q h).2⟩ (rr Q) (rr Q)).2.2.2.2.2.1 b (θe b) (hθ b)
  obtain ⟨L, M, _, σ, θ, W, χ, tL, -, dj2, dj3, har, sL, -, -, hb⟩ := hF l s e' false K X ι Φ T₀
    (fun _ => w) (fun _ _ j _ => w j) (fun _ _ j => θe (w j)) s0 cmt tT ls fdK fX gX' rT hout
    (fun Q h => (bf.ell Q (mx Q h).1 (mx Q h).2).1) (fun _ _ _ _ _ => rfl)
    (fun _ Q h j => ⟨(sim0 Q h _).1, (sim0 Q h _).2.1, (sim0 Q h _).2.2, fun _ _ => rfl⟩)
  obtain ⟨fil, imw, uW, -⟩ := hb true
  have fL := har.fdL
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := nf L
  have leL := le_of_fieldTower₃ tL
  have leM : K ≤ M := leL.trans har.le
  obtain ⟨imE, -, irL⟩ := up X L le_rfl leL dj2
  obtain ⟨-, -, irM⟩ := up X M le_rfl leM dj3
  have iL := irL bg.1
  have iM := irM bg.1
  have gL : Irr (Gal L) (gen r) := (TensorProductLifting.irr_gen iL).mono inf_le_left
  have atK := (hAt l n K ι π (hf n) r).2 n0 hU att
  obtain ⟨πL, uL, bc⟩ := atK.2.2.2.2.2.2 L tL gL
  obtain ⟨-, uC, uI, -, -, -, uP⟩ := hUp n K L π πL fdK tL hU uL bc
  have aL : IsAttachedHalfExponent πL ι (hf n) r := (atK.1 L πL leL).1 bc
  have rL : IsRep (Gal L) r := att.1.mono (Gal_anti leL)
  obtain ⟨adT, irT⟩ := TensorProductBigness.adequate_and_irreducible_tensor hA n0 s0 inferInstance fX rL fil.rep cX rX iL
    (imE ▸ bg.2.1) imw uW
  have irG : Irr (Gal L) (gen (tn r (W true))) := (TensorProductLifting.irr_gen irT).mono inf_le_left
  obtain ⟨B, w0, aB, sB⟩ := hI l n s e' L M σ ι Φ w (θ true) (W true) (χ true) πL r
    har fil n0 (uC conjSelfDual₂) aL he' (fun φ => by rw [uI φ, inf φ]; exact sumM_htx_wC_eq_apM Φ ι φ H he')
    (fun Q h => (uP Q).2.1 (sph Q h)) ((TensorProductLifting.irr_gen iM).mono inf_le_left)
  have N0 : 0 < n * s := Nat.mul_pos n0 s0
  have N1 : 1 < n * s := Nat.lt_of_lt_of_le n1 (Nat.le_mul_of_pos_right _ s0)
  have ra : B.IsRegularAlgebraic := ⟨0, w0.2⟩
  have cm := (hG l _ L ι B N0 fL w0.1 ra).2 (tn r (W true)) aB (hu.semisimple_of_irreducible₁₀ irG)
  have bfL : IsDefiniteUnitaryBaseField l (n * s) L := (hB l (n * s) K lp).1 L bf tL
  have kn : Known L ι B (tn r (W true)) := ⟨l2, N1, bfL, w0, aB, sB, irT, cm.1,
    fun Q hQ hl => ((cm.2 Q hQ hl).1 (sB Q hQ)).1⟩
  have big : Big L (red (tn r (W true))) := ⟨irT, adT, fun h z hz => leL (bg.2.2 h z hz)⟩
  obtain ⟨T₁, rT₁, tT₁, cT₁⟩ := reps_of hFl fL.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  obtain ⟨cT', dE⟩ := (hL l _ L ι B (tn r (W true)) T₁ kn big rT₁ (fun Q h => (tT₁ Q h).2)
    (fun Q hQ hl => by
      obtain ⟨Q', h', g, hg, e⟩ := not_out (cT₁ Q ⟨hQ, hl⟩)
      exact ⟨Q', h', g, hg, e⟩)).1 P hP hlP
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  have tL' : LocalLiftingRing.At l L P := ⟨inferInstance, hP, hlP⟩
  have tK : LocalLiftingRing.At l K P := ⟨inferInstance, hP, hlP⟩
  have rLP : IsRep (loc L P) r := att.1.mono (loc_le.trans (Gal_anti leL))
  have rKP : IsRep (loc K P) r := att.1.mono loc_le
  have rW : IsRep (loc L P) (W true) := fil.rep.mono loc_le
  obtain ⟨-, cW, dW⟩ := fil.ell P hP hlP
  have sim := hSim l n _ L P r (W true) tL' rLP rW
  have crL : PadicHodge.D.cris n l L P r := (sim.2.2.1 cT').1 s0 cW
  obtain ⟨h, dh⟩ := Lw.ex n l L P r tL' rLP crL
  have lKL : loc K P ≤ loc L P := (loc_eq leL (sL rfl P hP hlP)).symm.le
  have res := Lw.res n l L K P r r tL' tK lKL rLP rKP (.refl _ _)
  have rTn : IsRep (loc L P) (tn r (W true)) := aB.1.mono loc_le
  have dT := sim.2.1 h _ dh dW
  have un2 := (Lw.uniq _ l L P _ _ _ tL' rTn dE).1 dT
  have nz : ∀ j : Qb →+* Ql l, (Finset.univ.val.map fun k => sw Φ j (w k) (2 * e' - w k)) ≠ 0 := fun j z => by
    have c1 : Multiset.card (Finset.univ.val.map fun k => sw Φ j (w k) (2 * e' - w k)) = s := by
      rw [Multiset.card_map]; exact Finset.card_fin _
    rw [z] at c1
    exact s0.ne' (c1.symm.trans Multiset.card_zero)
  have fin : PadicHodge.D.dR n l K P r (htx l Φ n s a) :=
    res.2 _ ((Lw.uniq n l L P r h _ tL' rLP dh).2 fun j hj => PolarisedDeformation.K.monomialIrreducibility_statement.1 _ _ _ (nz j) (by
      rw [← un2 j hj]; exact (ht_gen Φ H he' j).symm))
  exact ⟨res.1 crL, fin⟩

namespace T

theorem hsG (hL : MinimalLiftingEveryRank) (hH : CrystallineExpectedWeightsEveryRank) (hB : HarrisInducedPairEveryRank) (hI : AbelianInductionEveryRank) (hU : UninducingAbelianExtension) (hBf : AutomorphyLifting.T.BfF) (hG : GaloisRepresentationExistsEveryRank)
    (hAt : At) (hUp : PolarisedDeformation.K.Up) (_hLo : PolarisedDeformation.K.Lo) : HsG := by
  intro l n u a a' _ K _ ι Φ π r R l2 n2 ou ln bf cmt cs inf sph att tg big cR
  have lp : l.Prime := Fact.out
  have n0 : 0 < n := by omega
  have u0 : 0 < u := ou.pos
  have nu0 : 0 < n * u := Nat.mul_pos n0 u0
  have fdK := bf.fd
  have hUa : π.Unitary := cs.1
  have bigr : Big K (red r) := CrystallineTwistWeights.big_iso tg.iso big
  have rA : π.IsRegularAlgebraic := regularAlgebraic_of_infinityType_htx nu0 inf
  have irK : Irr (Gal K) (gen r) := TensorProductLifting.irr_gen (bigr.1.mono inf_le_left)
  have cm : LocalGlobalCompatibleEveryRank π ι r := (hG l n K ι π n0 fdK cs rA).2 r att (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ irK)
  have ev : Even (n * (n * u + 1)) := by
    by_cases en : Even n
    · exact en.mul_right _
    · have on : Odd n := Nat.not_even_iff_odd.1 en
      exact (on.mul ou).add_one.mul_left _
  have cr := hH l n (n * u) a' K ι Φ π r l2 n2 nu0 ev ln bf cmt cs inf sph att bigr
  obtain ⟨e', he'⟩ := ex_e nu0 ev
  obtain ⟨L, M, _, σ, θ, W, χ, T₁, tL, har, hred, hb, r₁, t₁, c₁, ell, sim⟩ :=
    hB l n u e' (fun b => cond b (n * u) u) (fun b => cond b a' a) Φ K ι (fun b => cond b r R) n0 u0 cmt ln fdK
      (fun b => by cases b; exacts [tg.rep, att.1])
      (fun b P hP hl => by
        cases b
        · exact cR P hP hl
        · exact cr P hP hl)
      (fun b => by cases b; exacts [big, bigr])
  have fL := har.fdL
  have fLd : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := nf L
  have leL := le_of_fieldTower₃ tL
  have leML : Gal M ≤ Gal L := Gal_anti har.le
  have filF : Fil L M M L σ ι e' Φ (stepProductWeight n u u (-a')) ∅ (θ false) (W false) (χ false) := (hb false).1
  have filT : Fil L M M L σ ι e' Φ (stepProductWeight n u (n * u) (-a)) ∅ (θ true) (W true) (χ true) := (hb true).1
  have irM : Irr (Gal M) (gen r) := TensorProductLifting.irr_gen (hb true).2.1
  have irR : Irr (Gal M) (gen R) := TensorProductLifting.irr_gen (hb false).2.1
  have atK := (hAt l n K ι π (hf n) r).2 n0 hUa att
  obtain ⟨πL, uL, bc⟩ := atK.2.2.2.2.2.2 L tL (irM.mono leML)
  obtain ⟨-, csL, uI, -, -, -, spL⟩ := hUp n K L π πL fdK tL hUa uL bc
  have aL : IsAttachedHalfExponent πL ι (hf n) r := (atK.1 L πL leL).1 bc
  have tileB : ∀ φ, multisetSumset (πL.inf (rsC L φ)) (characterInfinityType ι Φ e' (stepProductWeight n u u (-a')) φ) = apM (n * (n * u)) 1 := fun φ => by
    rw [uI φ, inf φ]
    exact sumM_htx_wC_eq_apM Φ ι φ (H2 n u a') he'
  have bT : Big L (red (tn r (W false))) := (hb true).2.2 false
  obtain ⟨B, w0, aB, sB⟩ := hI l n (n * u) e' L M σ ι Φ _ (θ false) (W false) (χ false) πL r har filF n0
    (csL cs) aL he' tileB (fun P hP => (spL P).2.1 (sph P hP)) irM
  have h3 : n - 1 + 2 * e' = n * (n * u) - 1 := by omega
  have polarisedCondition : IsPolarisedOnTraces₂ (n - 1) (kp L) L (eps l) (gen r) := mt1.polarisation_of_le fdK.1 fL.1 leL cm.1
  have polR : IsPolarisedOnTraces₂ (n - 1) (kp L) L (eps l) (gen R) := mt1.polarisation_of_le fdK.1 fL.1 leL tg.pol
  have pF : Pol (kp L) L (eps l) (gen (tn r (W false))) := by
    have := mt1.polarisation_tensor₂ polarisedCondition filF.pol
    rwa [h3] at this
  have pT : Pol (kp L) L (eps l) (gen (tn R (W true))) := by
    have := mt1.polarisation_tensor₂ polR filT.pol
    rwa [h3] at this
  have n1 : 1 < n * (n * u) := Nat.lt_of_lt_of_le (by omega : 1 < n) (Nat.le_mul_of_pos_right _ nu0)
  have bfL : IsDefiniteUnitaryBaseField l (n * (n * u)) L := (hBf l (n * (n * u)) K lp).1 L bf tL
  have kn : Known L ι B (tn r (W false)) :=
    { two := l2, one := n1, bf := bfL, w0 := w0, att := aB, sph := sB, irr := bT.1, pol := pF,
      unr := fun P hP hl g hg => mt1.tensor_eq_one_of_eq_one₂ _ _ _
        (((cm.2 P hP hl).1 (sph P hP)).1 g ⟨hg.1, Gal_anti leL hg.2⟩) ((filF.out P hP (by simp)).2.2 hl g hg) }
  have tgt : Tgt L (tn R (W true)) (tn r (W false)) ∅ :=
    ⟨mt1.isRep_tensor₂ (tg.rep.mono (Gal_anti leL)) filT.rep, pT,
      mh1.iso_reduction_tensorRep (tg.iso.mono (Gal_anti leL)) (TensorProductLifting.Iso.of_eq fun g h => (hred g h).symm),
      fun P hP h hl g hg => mt1.tensor_eq_one_of_eq_one₂ _ _ _ (tg.unr P hP (by simp) hl g ⟨hg.1, Gal_anti leL hg.2⟩)
        ((filT.out P hP h).2.2 hl g hg)⟩
  obtain ⟨π₂, ow, oa, -⟩ := (hL l _ L ι B _ T₁ kn bT r₁ t₁ c₁).2 _ tgt sim
  have ae : UnrAe L R := ⟨{l}, fun P hP off g hg =>
    tg.unr P hP (by simp) (off l (by simp) lp) g ⟨hg.1, Gal_anti leL hg.2⟩⟩
  obtain ⟨Ψ, cΨ, aΨ, iΨ⟩ := hU l n (n * u) e' L M σ ι Φ _ (θ true) (W true) (χ true) π₂ R har filT n0 he'
    ow oa (tg.rep.mono (Gal_anti leL)) ae irR
  have nz : ∀ φ, characterInfinityType ι Φ e' (stepProductWeight n u (n * u) (-a)) φ ≠ 0 := fun φ z => by
    have c1 : Multiset.card (characterInfinityType ι Φ e' (stepProductWeight n u (n * u) (-a)) φ) = n * u := by
      rw [characterInfinityType, Multiset.card_map]; exact Finset.card_fin _
    rw [z] at c1
    exact nu0.ne' (c1.symm.trans Multiset.card_zero)
  exact ⟨M, ‹_›, Ψ, tL.trans har.twr, (hb false).2.1, cΨ, fun φ => PolarisedDeformation.K.monomialIrreducibility_statement.2.1 _ _ _ (nz φ) (by
    rw [iΨ φ]; exact (sumM_htx_wC_eq_apM Φ ι φ (H3 n u a) he').symm), aΨ⟩

end T
end AutomorphyLifting.E
end
end
