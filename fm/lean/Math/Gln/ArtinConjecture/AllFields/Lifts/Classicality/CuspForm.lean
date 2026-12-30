import Gln.ArtinConjecture.AllFields.Lifts.Classicality.AutomorphicDefs
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.Main
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.DeterminantPower
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.RelativeChebotarevEigenvalues
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.PureCharacterWeight
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.ClozelConjugation.InfinitesimalCharacterUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
noncomputable section
open NumberField ArtinAllFieldsProofs.Top Polynomial
namespace ArtinAllFields.GaloisLifts.Classicality₂.BalancedEigensystem
open DworkFamily.St (Ql Zb)
open AdelicSymplecticBasics (Pl)
variable {p n N : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld} [NumberField K] {v : Pl K} {S : Finset (Pl K)}

structure IsPoly (v : Pl K) (e : Fin (n + 1) → ℂ) (Q : ℂ[X]) : Prop where
  monic : Q.IsMonicOfDegree (n + 1)
  coeff (i : Fin (n + 1)) : Q.coeff (n - i) = (-1) ^ (i.1 + 1) * (Ideal.absNorm v.asIdeal : ℂ) ^ (i.1 + 1).choose 2 * e i

lemma IsPoly.iff {e e' : Fin (n + 1) → ℂ} {Q Q'} (h : IsPoly v e Q) (h' : IsPoly v e' Q') : Q = Q' ↔ ∀ i, e i = e' i := by
  refine ⟨fun q i => ?_, fun q => Polynomial.ext fun j => ?_⟩
  · simpa [← q, h.coeff, Ideal.absNorm_eq_zero_iff, v.ne_bot] using h'.coeff i
  rcases le_or_gt j n with l | l
  · obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), n - i = j := ⟨⟨n - j, by omega⟩, Nat.sub_sub_self l⟩
    rw [h.coeff, h'.coeff, q]
  · exact h.monic.coeff_eq h'.monic l

lemma sq_root (v : Pl K) : ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ 2 = Ideal.absNorm v.asIdeal := by
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Ideal.absNorm v.asIdeal))

lemma hecke_eq (A : Multiset ℂ) : RegularReciprocity.St.heckePoly n v A = ((A.map (((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ n • ·)).map (X - C ·)).prod := by
  simp [RegularReciprocity.St.heckePoly]

lemma isPoly_hecke {A : Multiset ℂ} (h : A.card = n + 1) : IsPoly v (fun i : Fin (n + 1) => UnitaryTraceFormula.ev v (n + 1) (i + 1) A) (RegularReciprocity.St.heckePoly n v A) := by
  rw [hecke_eq]
  refine ⟨⟨by rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, h], monic_multisetProd_X_sub_C _⟩, fun ⟨i, l⟩ => ?_⟩
  have q : (SymplecticTransfer.qv v : ℂ) ^ (2⁻¹ : ℂ) = (√(RamanujanSelberg.q v) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (x := RamanujanSelberg.q v) (Nat.cast_nonneg _)]; congr 1; simp
  have e : 2 * (i + 1).choose 2 + (i + 1) * (n + 1 - (i + 1)) = n * (i + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ l)
    have := Nat.add_one_mul_choose_eq i 1
    simp at this ⊢; linarith
  rw [Multiset.prod_X_sub_C_coeff _ (by simp [h]; omega), Multiset.card_map, h, show n + 1 - (n - i) = i + 1 by omega, ← Multiset.pow_smul_esymm,
    UnitaryTraceFormula.ev, div_eq_mul_inv, Complex.cpow_nat_mul, q, ← sq_root, ← pow_mul, ← e, smul_eq_mul]
  ring

lemma exists_roots (v : Pl K) (e : Fin (n + 1) → ℂ) : ∃ A : Multiset ℂ, A.card = n + 1 ∧ ∀ i, e i = UnitaryTraceFormula.ev v (n + 1) (i + 1) A := by
  have ex (c : Fin (n + 1) → ℂ) : ∃ Q : ℂ[X], Q.IsMonicOfDegree (n + 1) ∧ ∀ i : Fin (n + 1), Q.coeff (n - i) = c i :=
    ⟨X ^ (n + 1) + ofFn (n + 1) (c ·.rev), (isMonicOfDegree_X_pow ℂ _).add_right (ofFn_natDegree_lt (by omega) _), fun i => by
      rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, ofFn_coeff_eq_val_of_lt _ (by omega)]
      exact congrArg c (Fin.ext (by simp; omega))⟩
  obtain ⟨Q, h⟩ : ∃ Q, IsPoly v e Q := (ex fun i => (-1) ^ (i.1 + 1) * (Ideal.absNorm v.asIdeal : ℂ) ^ (i.1 + 1).choose 2 * e i).imp fun _ h => ⟨h.1, h.2⟩
  have ne : ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ≠ 0 := ne_zero_pow two_ne_zero (by simp [sq_root, Ideal.absNorm_eq_zero_iff, v.ne_bot])
  obtain ⟨A, hA⟩ := Multiset.map_surjective_of_surjective (mul_left_surjective₀ (pow_ne_zero n ne)) Q.roots
  have c : A.card = n + 1 := by rw [← h.monic.1, (IsAlgClosed.splits Q).natDegree_eq_card_roots, ← hA, Multiset.card_map]
  exact ⟨A, c, (h.iff (isPoly_hecke c)).1 (by simp only [hecke_eq, smul_eq_mul, hA]; exact (IsAlgClosed.splits Q).eq_prod_roots_of_monic h.monic.2)⟩

lemma bridge (P : AutomorphicRepresentationsGL.Cusp K (Fin N)) (hN : 0 < N) {k : (K →+* ℂ) → Fin N → ℤ} (w : P.Wt fun τ i => -k τ i.rev - ((N : ℤ) - 1 - (i : ℕ))) :
    ∃ π : AutomorphicRepresentation.Rep K N, π.Cuspidal ∧ HasWt π k ∧ ∀ v : Pl K, (P.loc v).Sph → π.HasSatakeParameters v (AutomorphicTensorProduct.sat (P.loc v)) := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K N
  obtain ⟨π, hπ⟩ := AutomorphicRepComparison.upR K N e he hN P
  obtain ⟨hc, hV, -, -, -, hS, -⟩ := AutomorphicRepComparison.ofR K N e he hN π P hπ
  obtain ⟨φ, m, no⟩ := SetLike.exists_of_lt π.irr.2.2.1
  refine ⟨π, hc, fun τ => ⟨φ, m, no, ?_⟩, fun v hv => (hS v _).2 ⟨hv, rfl⟩⟩
  obtain ⟨ψ, hψ, rfl⟩ := hV.subset m
  have := ArtinAllFieldsLemmas.ClozelConjugationNormTwist.inf_twist e he P ((1 - N) / 2) hψ τ
  push_cast at this
  refine (congrArg (RamanujanSelberg.HasInfinitesimalCharacter τ _) ?_).mp this
  conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm]
  rw [(w τ).2, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => by simp [AutomorphicRepresentationsGL.rhoB]; ring

variable [IsTotallyComplex K]

lemma sph_of (hN : 0 < N) {L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa K N)} {T : Type} [CommRing T] [Algebra ℂ T] {a : L.Act T} {θ : T →ₐ[ℂ] ℂ} (hL : ArtinGalois.RCt.IsLevelOutsideGL L S)
    {P : AutomorphicRepresentationsGL.Cusp K (Fin N)} (h : ArtinGalois.RCt.LocEig a θ P) (hv : v ∉ S) : (P.loc v).Sph ∧ (AutomorphicTensorProduct.sat (P.loc v)).card = N ∧
      ∀ j ≤ N, ∀ t, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j t → θ t = UnitaryTraceFormula.ev v N j (AutomorphicTensorProduct.sat (P.loc v)) := by
  obtain ⟨y, y0, fix, eig⟩ := h v
  obtain ⟨J, -, hK, hJ⟩ := hL.prod
  obtain ⟨J', -, hJ', hχ⟩ := hL.ker
  have hy (k) (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) : (P.loc v).π k y = y := by
    have m : ArithmeticGroupCohomology.localToAdelicGL v k ∈ L.K := by rw [hK]; exact AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J (by rwa [hJ v hv])
    rw [fix k m, hχ ⟨_, m⟩ (AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J' (by rwa [hJ' v hv]))]; simp
  have c := (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 K N v hN (P.loc v) (LocalHarmonicAnalysis.locAll.1 K N P v).1.1).2.2.2.2.2.2.2 ⟨y, y0, hy⟩
  refine ⟨⟨y, y0, hy⟩, by casesm* _ ∧ _; assumption, fun j l t ht => ?_⟩
  have f := (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 K v N (UnitaryTraceFormula.tk v N j)).1
  have e := eig t (ArithmeticGroupCohomology.dbl ℂ (.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N j)) (by rw [← AutomorphicCohomology.DoubleCosetOrbitIsotypic.dbl_map _ _ _ f]; exact ht)
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ f] at e
  exact smul_left_injective ℂ y0 (e.symm.trans (c.2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) j l))

theorem cusp_of (top : ArtinAllFieldsProofs.P3_11.WeightBalancedTopDegreeCuspidal) (ι : Ql p ≃+* ℂ) {r : DworkFamily.St.Rep p (n + 1)} (rep : DworkFamily.St.IsRep K r) (irr : RegularReciprocity.St.Irr K r)
    {k : (K →+* ℂ) → Fin (n + 1) → ℤ} {θ : Pl K × Fin (n + 1) → Ql p}
    (hecke : ∀ v ∉ S, ∀ (P : Ideal Zb) g, P.IsMaximal → v.asIdeal = P.under (𝓞 K) → DworkFamily.St.IsFrob K P g⁻¹ → ∀ i : Fin (n + 1),
      (r g).val.charpoly.coeff (n - i) = (-1) ^ (i.1 + 1) * (Ideal.absNorm v.asIdeal : Ql p) ^ (i.1 + 1).choose 2 * θ (v, i))
    (h : Occurs k S fun x => ι (θ x)) : ∃ π : AutomorphicRepresentation.Rep K (n + 1), π.Cuspidal ∧ HasWt π k ∧
      ∀ v ∉ S, ∀ P : Ideal Zb, P.IsMaximal → v.asIdeal = P.under (𝓞 K) → ∃ a, π.HasSatakeParameters v a ∧ RegularReciprocity.St.MatchAt ι 0 r P v a := by
  obtain ⟨V, _, _, ρ, L, T, _, _, a, t, s, m, wt, lev, sph, nd, deg, eig⟩ := h
  have mat {v} (hv : v ∉ S) {P : Ideal Zb} (mx : P.IsMaximal) (un : v.asIdeal = P.under (𝓞 K)) {A : Multiset ℂ} (c : A.card = n + 1)
      (e : ∀ i : Fin (n + 1), t (s v (i + 1)) = UnitaryTraceFormula.ev v (n + 1) (i + 1) A) : RegularReciprocity.St.MatchAt ι 0 r P v A := fun f hf => by
    have := ((isPoly_hecke (v := v) c).iff (e' := fun i => ι (θ (v, i))) (Q' := (r f⁻¹).val.charpoly.map ι.toRingHom)
      ⟨⟨by simp, (Matrix.charpoly_monic _).map _⟩, fun i => by rw [coeff_map, hecke v hv P f⁻¹ mx un (by rwa [inv_inv])]; simp⟩).2
      fun i => (e i).symm.trans (eig v hv i)
    ext; simp [this]
  have bal := ArtinAllFieldsProofs.P3_11.irreducibleBalancedGaloisChar_of ArtinAllFieldsProofs.P3_11.galoisCharChebotarev_holds ArtinAllFieldsProofs.P3_11.galoisCharFiniteOrder_holds ArtinAllFieldsProofs.P3_11.balancedOfPadicAvatars_holds p ι K _ r rep irr (fun v j => t (s v j)) (by
    filter_upwards [S.eventually_cofinite_notMem, (Ideal.finite_factors (I := .span {(p : 𝓞 K)})
      (by simpa using (Fact.out : p.Prime).ne_zero)).eventually_cofinite_notMem] with v hv hp
    obtain ⟨P, mx, ⟨un⟩⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) v.asIdeal
    obtain ⟨A, c, e⟩ := exists_roots v fun i : Fin (n + 1) => t (s v (i + 1))
    refine ⟨P, A, mx, by simpa [un] using hp, un, mat hv mx un c e, ?_⟩
    rintro (_ | j) m
    · simp at m
    · exact e ⟨j, (Finset.mem_Icc.1 m).2⟩)
  obtain ⟨-, P, w, loc⟩ := top K _ n.succ_pos _ V ρ L S T a t s m wt lev sph nd bal deg
  obtain ⟨π, c, w, sat⟩ := bridge P n.succ_pos w
  refine ⟨π, c, w, fun v hv Q mx un => ?_⟩
  obtain ⟨u, c, e⟩ := sph_of n.succ_pos lev loc hv
  exact ⟨_, sat v u, mat hv mx un c fun i => e _ i.2 _ (sph v hv _ (Finset.mem_Icc.2 ⟨Nat.succ_pos _, i.2⟩))⟩

end ArtinAllFields.GaloisLifts.Classicality₂.BalancedEigensystem
