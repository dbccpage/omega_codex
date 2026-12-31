import Gln.ArtinConjecture.GaloisFields.Families.MinimalModels.FittingProjector
import Gln.ArtinConjecture.GaloisFields.Families.MinimalModels.MatrixComplexes
import Gln.ArtinConjecture.GaloisFields.Families.MinimalModels.CompatibleOperators
import Gln.ArtinConjecture.GaloisFields.Families.MinimalModels.CommutingOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain Matrix
open ArtinGaloisProofs.CochainHomotopyLifting ArtinGaloisProofs.MinimalComplexReduction
open HomologicalComplex (homologyMap)
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.minimalModelUnique_holds : ArtinGalois.Fam.MinimalModelUnique := by
  unfold ArtinGalois.Fam.MinimalModelUnique
  intro hops hG hOF hFC B D c W0 hN hNS πU hπ n 𝔞' 𝔞 h ha' ha P' t' ht' hs' P t ht hs
  by_cases hsub : Subsingleton (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
  · exact ⟨fun _ => 0, fun _ => 0, fun i => Subsingleton.elim _ _, fun i => Subsingleton.elim _ _,
      fun i => Subsingleton.elim _ _, fun ω => ⟨fun _ => 0, Subsingleton.elim _ _, fun i => Subsingleton.elim _ _⟩⟩
  have hnt : Nontrivial (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := not_subsingleton_iff_nontrivial.1 hsub
  let q := Ideal.Quotient.factor h
  have hq : Function.Surjective q := Ideal.Quotient.factor_surjective h
  have hnt' : Nontrivial (LevelWeightDiamondAlgebra D c n ⧸ 𝔞') := q.domain_nontrivial
  have hloc := local_quot 𝔞 ha
  have hloc' := local_quot 𝔞' ha'
  have hu : ∀ x, IsUnit (q x) → IsUnit x := fun x hx => by_contra fun hn => not_isUnit_map q hq hn hx
  obtain ⟨hid, hfin⟩ := hOF B D c n 𝔞 ha
  obtain ⟨hid', hfin'⟩ := hOF B D c n 𝔞' ha'
  have hops0 := hops
  obtain ⟨h6, h6b, h7, h8T, h8U, h8H, h8R, h8G, -, -, -, -, hL⟩ := hops
  obtain ⟨c7, hc7⟩ := h7 B D c W0 n 𝔞 hid
  obtain ⟨c7', hc7'⟩ := h7 B D c W0 n 𝔞' hid'
  obtain ⟨c8, hc8⟩ := h8G B D c W0 n 𝔞 hid
  obtain ⟨c8', hc8'⟩ := h8G B D c W0 n 𝔞' hid'
  obtain ⟨c0, hc0⟩ := hs
  obtain ⟨c0', hc0'⟩ := hs'
  obtain ⟨cc, k1, k7, k7', k8, k8', k0, k0'⟩ : ∃ cc, 1 ≤ cc ∧ c7 ≤ cc ∧ c7' ≤ cc ∧ c8 ≤ cc ∧ c8' ≤ cc ∧ c0 ≤ cc ∧ c0' ≤ cc :=
    ⟨1 + c7 + c7' + c8 + c8' + c0 + c0', by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hop : OpHyp D c W0 n 𝔞 cc := ⟨hid, k1, hc7 cc k7⟩
  have hop' : OpHyp D c W0 n 𝔞' cc := ⟨hid', k1, hc7' cc k7'⟩
  have hT : TwAt D c W0 n 𝔞' cc := hop'.2.2
  let U := LevelSubgroup D n cc
  choose ψT' ψT hψT' hψT rT using fun (w : PlaceOutsideLevel D n) (i : Fin D.N) => pair_top (h := h) (hT := hT)
    ((h8T B D c W0 n 𝔞' cc hop' w.1 w.2).1 (i.val + 1) (by omega) (by omega))
    ((h8T B D c W0 n 𝔞 cc hop w.1 w.2).1 (i.val + 1) (by omega) (by omega))
  choose ψI' ψI hψI' hψI rI using fun w : PlaceOutsideLevel D n => pair_inv (h := h) (hT := hT)
    (h8T B D c W0 n 𝔞' cc hop' w.1 w.2).2 (h8T B D c W0 n 𝔞 cc hop w.1 w.2).2
  choose ψH' ψH hψH' hψH rH using fun hh : RamifiedHeckeFunction D c W0 => exists_compatible_heckeAlgebraOperator_pair (h := h) (hT := hT)
    (h8H B D c W0 n 𝔞' cc hop' hh) (h8H B D c W0 n 𝔞 cc hop hh)
  choose ψU' ψU hψU' hψU rU using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} => exists_compatible_isUpOperator (h := h) (hT := hT) (hπ w)
    (h8U B D c W0 n 𝔞' cc hop' w.1 w.2 _ (hπ w)) (h8U B D c W0 n 𝔞 cc hop w.1 w.2 _ (hπ w))
  have eP : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ' ψ,
      (i ≤ B.b + 1 → IsPositiveDiagonalOperator D U (coefficientModuleRep D c W0 n 𝔞' cc) w.1 i (positiveMonoidAction D c W0 n 𝔞') ψ') ∧
      (i ≤ B.b + 1 → IsPositiveDiagonalOperator D U (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ) ∧ CompatibleWithReduction h hT ψ' ψ := by
    intro w i
    by_cases hi : i ≤ B.b + 1
    · obtain ⟨a, b, ha, hb, r⟩ := pair_pos (h := h) (hT := hT) (w := w.1) (k := i)
        (((h8R B D c W0 n 𝔞' cc hop' w.1 w.2).1 i hi).imp fun ψ hψ => hψ.2)
        (((h8R B D c W0 n 𝔞 cc hop w.1 w.2).1 i hi).imp fun ψ hψ => hψ.2)
      exact ⟨a, b, fun _ => ⟨hi, ha⟩, fun _ => ⟨hi, hb⟩, r⟩
    · exact ⟨0, 0, fun h' => absurd h' hi, fun h' => absurd h' hi, comp_zero⟩
  choose ψP' ψP hψP' hψP rP using eP
  have eM : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (i : ℕ), ∃ ψ' ψ,
      (i ≤ B.b → IsShiftedNegativeDiagonalOperator D U (coefficientModuleRep D c W0 n 𝔞' cc) w.1 i (positiveMonoidAction D c W0 n 𝔞') ψ') ∧
      (i ≤ B.b → IsShiftedNegativeDiagonalOperator D U (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) ψ) ∧ CompatibleWithReduction h hT ψ' ψ := by
    intro w i
    by_cases hi : i ≤ B.b
    · obtain ⟨a, b, ha, hb, r⟩ := pair_pos (h := h) (hT := hT) (w := w.1) (k := B.b + 1 + i)
        (((h8R B D c W0 n 𝔞' cc hop' w.1 w.2).2.1 i hi).imp fun ψ hψ => hψ.2)
        (((h8R B D c W0 n 𝔞 cc hop w.1 w.2).2.1 i hi).imp fun ψ hψ => hψ.2)
      exact ⟨a, b, fun _ => ⟨hi, ha⟩, fun _ => ⟨hi, hb⟩, r⟩
    · exact ⟨0, 0, fun h' => absurd h' hi, fun h' => absurd h' hi, comp_zero⟩
  choose ψM' ψM hψM' hψM rM using eM
  have eG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹), ∃ φ' φ,
      (∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞' cc γ hγ hγ' φ') ∧ (∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ) ∧
      ∀ f, fRed h hT (φ'.hom.toLinearMap f) = φ.hom.toLinearMap (fRed h hT f) := by
    intro γ hγ'
    by_cases hγ : GalK D γ
    · obtain ⟨a, b, ha, hb, r⟩ := pair_gal (h := h) (hT := hT) (hc8' cc k8' hop' γ hγ hγ' (hG B D n cc γ hγ k1))
        (hc8 cc k8 hop γ hγ hγ' (hG B D n cc γ hγ k1))
      exact ⟨a, b, fun _ => ha, fun _ => hb, r⟩
    · exact ⟨0, 0, fun h' => absurd h' hγ, fun h' => absurd h' hγ, fun f => map_zero (fRed h hT)⟩
  choose ψG' ψG hψG' hψG rG using eG
  obtain ⟨f', hf', hfω'⟩ := hc0' cc k0' ψT' ψI' ψH' ψU' ψP' ψM' ψG' hψT' hψI' hψH' hψU' hψP' hψM'
    fun γ hγ hγ' => hψG' γ hγ' hγ
  obtain ⟨f, hf, hfω⟩ := hc0 cc k0 ψT ψI ψH ψU ψP ψM ψG hψT hψI hψH hψU hψP hψM fun γ hγ hγ' => hψG γ hγ' hγ
  have qω' := fun ω => Hq.of_homotopy (hfω' ω).some
  have qω := fun ω => Hq.of_homotopy (hfω ω).some
  let σ := redCm (W0 := W0) h hT hfin'
  let ρ := matrixComplexReduction q hq P'.rk P'.d P'.dd
  obtain ⟨w0, hw0, htf⟩ := hN
  obtain ⟨-, hopen, hcpt⟩ := h6 B D n cc k1
  obtain ⟨Y, top, hYtop, hY, ⟨eY⟩⟩ := hL B D _ (coefficientModuleRep D c W0 n 𝔞' cc) (h6b B D n cc w0 hw0 htf) hopen hcpt
  have hfree : Module.Free (LevelWeightDiamondAlgebra D c n ⧸ 𝔞') (LatticeCoefficientModule D c W0 n 𝔞') := Module.Free.of_basis (ArtinGaloisProofs.CochainModelStabilisers.bA W0 𝔞')
  obtain ⟨m₁, hm₁⟩ := P'.rankEventuallyZero
  obtain ⟨m₂, hm₂⟩ := P.rankEventuallyZero
  let m := max (max m₁ m₂) top
  have hYn : Nice Y m := by
    refine ⟨fun j => ?_, fun j hj x => (ModuleCat.subsingleton_of_isZero (hYtop j (by omega))).elim x 0⟩
    obtain ⟨r, s, t, hts⟩ := hY j
    exact Module.Projective.of_split s t hts
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  have : Fintype {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (Rn_finite D n)).fintype
  let S : (LevelCochainComplex₅ D c W0 n cc 𝔞' ⟶ LevelCochainComplex₅ D c W0 n cc 𝔞') → (LevelCochainComplex₅ D c W0 n cc 𝔞 ⟶ LevelCochainComplex₅ D c W0 n cc 𝔞) → Prop :=
    fun e' e => Lifts f' e' ∧ IsReductionOfChainMap σ σ e' e ∧ Lifts f e
  have hS1 : S (𝟙 _) (𝟙 _) := ⟨Lifts.one f', IsReductionOfChainMap.id σ, Lifts.one f⟩
  have hSsub : ∀ a b a' b', S a a' → S b b' → S (a - b) (a' - b') :=
    fun a b a' b' x y => ⟨x.1.sub y.1, x.2.1.sub y.2.1, x.2.2.sub y.2.2⟩
  have hSsm : ∀ (r : LevelWeightDiamondAlgebra D c n ⧸ 𝔞') a a', S a a' → S (r • a) (q r • a') :=
    fun r a a' x => ⟨x.1.smul r, x.2.1.smul r, x.2.2.smul (q r)⟩
  have hSU : ∀ w, S (cochainMapOfHom D (ψU' w)) (cochainMapOfHom D (ψU w)) := fun w =>
    ⟨⟨_, qω' (Sum.inr (Sum.inr (Sum.inr (Sum.inl w))))⟩, (rU w).rel hfin',
      ⟨_, qω (Sum.inr (Sum.inr (Sum.inr (Sum.inl w))))⟩⟩
  have hSP : ∀ w i, i < B.b + 2 → S (cochainMapOfHom D (ψP' w i)) (cochainMapOfHom D (ψP w i)) := fun w i hi =>
    ⟨⟨_, qω' (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩))))))⟩, (rP w i).rel hfin',
      ⟨_, qω (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩))))))⟩⟩
  have hSM : ∀ w i, i < B.b + 1 → S (cochainMapOfHom D (ψM' w i)) (cochainMapOfHom D (ψM w i)) := fun w i hi =>
    ⟨⟨_, qω' (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩)))))))⟩, (rM w i).rel hfin',
      ⟨_, qω (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, ⟨i, hi⟩)))))))⟩⟩
  obtain ⟨e', e, he, hproj⟩ := exists_proj₂ (Sum.elim (fun _ => true) (fun _ => false))
    (Sum.elim (opU ψU' ψP') (opN ψP' ψM')) (Sum.elim (opU ψU ψP) (opN ψP ψM)) m
    (fun i _ => hFC B D c W0 ⟨w0, hw0, htf⟩ hNS n 𝔞' ha' cc hop' i)
    (fun i _ => hFC B D c W0 ⟨w0, hw0, htf⟩ hNS n 𝔞 ha cc hop i)
    (fun i _ => op_comm hops0 hop' hψU' hψP' hψM' i) (fun i _ => op_comm hops0 hop hψU hψP hψM i)
    S hS1 (fun a b a' b' x y => ⟨x.1.comp y.1, x.2.1.comp y.2.1, x.2.2.comp y.2.2⟩) hSsub (by
      rintro ((w | w) | (⟨w, j⟩ | ⟨w, j⟩))
      · exact hSU w
      · exact hSP w (B.b + 1) (by omega)
      · have := hSsub _ _ _ _ (hSsm ((-1) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞')
            (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) _ _ (hSP w _ j.2))
          (hSsm ((-1) ^ j.val * (Nat.choose (B.b + 1) j.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞')) _ _ hS1)
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ringZpow_of_isUnit_map q hu] at this
        exact this
      · have := hSsub _ _ _ _ (hSsm ((-1) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞')
            ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) _ _ (hSM w _ j.2))
          (hSsm (Nat.choose B.b j.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞') _ _ (hSP w (B.b + 1) (by omega)))
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ringZpow_of_isUnit_map q hu] at this
        exact this)
  have r' : ∀ i, LinearMap.range (homologyMap f' i).hom = ⨅ u, fittingPart (Sum.elim (fun _ => true) (fun _ => false) u)
      (hm (Sum.elim (opU ψU' ψP') (opN ψP' ψM') u) i) := fun i => (hf' i).2.trans (part3_eq _ _ i)
  have r : ∀ i, LinearMap.range (homologyMap f i).hom = ⨅ u, fittingPart (Sum.elim (fun _ => true) (fun _ => false) u)
      (hm (Sum.elim (opU ψU ψP) (opN ψP ψM) u) i) := fun i => (hf i).2.trans (part3_eq _ _ i)
  have E' : Eff f' e' m := eff_of (nice_matrixComplex_of_rank_eq_zero P'.d P'.dd m fun i hi => hm₁ i (by omega)) (fun i => (hf' i).1)
    (fun i hi => (r' i).symm ▸ (hproj i hi).1.1) (fun i hi x hx => (hproj i hi).1.2 x ((r' i) ▸ hx)) he.1
  have E : Eff f e m := eff_of (nice_matrixComplex_of_rank_eq_zero P.d P.dd m fun i hi => hm₂ i (by omega)) (fun i => (hf i).1)
    (fun i hi => (r i).symm ▸ (hproj i hi).2.1) (fun i hi x hx => (hproj i hi).2.2 x ((r i) ▸ hx)) he.2.2
  obtain ⟨f₁, hf₁⟩ := exists_rel ρ σ f'
  have E₁ : Eff f₁ e m := eff_red (nice_matrixComplex_of_rank_eq_zero _ _ m fun i hi => hm₁ i (by omega)) hf₁ he.2.1 E' hYn eY.hom eY.inv
    (Hq.of_homotopy eY.homotopyHomInvId) fun i hi x hx => (hproj i hi).2.2 x ((hproj i hi).2.1 hx)
  obtain ⟨g, g', e₁, e₂, htr⟩ := transport E₁ E
  obtain ⟨G, G', l1, l2, hd, hG⟩ := exists_iso (Or.inr hloc)
    (fun i a b => not_isUnit_map q hq (P'.minimal i a b)) P.minimal g g' e₁ e₂
  refine ⟨G, G', l1, l2, hd, fun ω => hG _ (isChain_map q (ht' ω)) _ (ht ω) ?_⟩
  refine htr _ _ _ ((((isReductionOfChainMap_matrixHom q hq P'.dd (t' ω) (ht' ω)).comp hf₁)).hom (hf₁.comp ?_) (qω' ω)) (qω ω)
  rcases ω with ⟨w, i⟩ | w | hh | w | ⟨w, j⟩ | ⟨w, j⟩ | γ
  exacts [(rT w i).rel hfin', (rI w).rel hfin', (rH hh).rel hfin', (rU w).rel hfin', (rP w j.val).rel hfin',
    (rM w j.val).rel hfin', galMapI_rel hfin' (rG γ.1 γ.2.2)]
