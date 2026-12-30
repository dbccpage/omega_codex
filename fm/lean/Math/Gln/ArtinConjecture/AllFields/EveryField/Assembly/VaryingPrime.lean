import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.WeilTraceSum
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.InducedTraces
import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.RealCyclotomicField
import Gln.ArtinConjecture.AllFields.EveryField.Assembly.ExponentialSums
import Gln.ArtinConjecture.AllFields.EveryField.Assembly.Statement
noncomputable section
namespace ArtinAllFields.EF.Top.Vary
open NumberField Filter ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
open LocalCorrespondence.LF (deg)
open DworkFamily.St (Fld)
open ArtinGalois.FieldTowers (SplitsCompletely)
open ArtinGaloisProofs.CyclicStepCharacters (dat_form family_iso_of_same_form trace_eq_of_family_iso₂ exists_restricted_families_ofForm)
variable {F : Type} [Field F] [NumberField F]

open ArtinSoluble.X.Fr.WeilTraceSum hiding Sol core disjoint exists_field split main

def Tame (s p : ℕ) (k : Fld) [NumberField k] : Prop :=
  ∀ v : RamanujanSelberg.Pl k, (p : 𝓞 k) ∈ v.asIdeal → v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ ∣ s

theorem disjoint {s : ℕ → ℕ} (K k : Fld) [NumberField K] [NumberField k] [IsGalois ℚ k] (h : ∀ p ∈ (discr K).natAbs.primeFactors, Tame (s p) p k) :
    K.LinearDisjoint k := by
  suffices c : IsCoprime (discr k) (discr K) by
    have one : ∀ E : Fld, E ≤ k → E ≤ K → E = ⊥ := fun E a b => IntermediateField.finrank_eq_one_iff.1 <| by
      let _ := ArtinGalois.alg a; let _ := ArtinGalois.alg b
      have : NumberField E := { to_finiteDimensional := FiniteDimensional.left ℚ E k }
      refine le_antisymm (not_lt.1 fun l => ?_) Module.finrank_pos
      have := abs_discr_gt_two (K := E) l
      rw [Int.isUnit_iff_abs_eq.1 (c.isUnit_of_dvd' (discr_dvd_discr E k) (discr_dvd_discr E K))] at this; omega
    exact (@IntermediateField.LinearDisjoint.of_inf_eq_bot _ _ _ _ _ k K ‹_› _ _ (one _ inf_le_left inf_le_right)).symm
  refine Int.isCoprime_iff_nat_coprime.2 (Nat.coprime_of_dvd fun p hp a b => ?_)
  refine (not_dvd_discr_iff_forall_mem k (𝓞 k) (Nat.prime_iff_prime_int.1 hp)).2 (fun P pr m => ?_) (Int.natCast_dvd.2 a)
  exact Ideal.ramificationIdx_eq_one_iff.1 (h p (by simp [hp, b, discr_ne_zero]) ⟨P, pr, fun e => by simp [e, hp.ne_zero] at m⟩ (by simpa using m)).1

variable (B : ArtinGalois.BaseChangeIntermediate.Base)
include B

theorem exists_field (a01 : ArtinGalois.FieldTowers.A01') {K : Fld} {q P} [NumberField K] (h : HypAt K q (P ∪ (discr K).natAbs.primeFactors)) {σ : RamanujanSelberg.Form K} (s : Sph σ.φ) (ok : ArtinGalois.E.HasTowerBaseChanges σ) :
    ∃ (k : Fld) (_ : NumberField k), IsAbelianGalois ℚ k ∧ (∀ p ∈ P, p.Prime → Tame (orderOf (p : ZMod q)) p k) ∧ Auto (ind ℚ (cuspFormDatum σ) * ind ℚ (1 : Dat k)) := by
  obtain ⟨c, k, L, _, _, _, _, S, bf, this, sp, H⟩ := h
  refine ⟨k, ‹_›, this, fun p m => sp p (Finset.mem_union_left _ m), ?_⟩
  obtain ⟨e, he⟩ := exists_equiv (disjoint (s := fun p => orderOf (p : ZMod q)) K k fun p m => sp p (Finset.mem_union_right _ m) (Nat.prime_of_mem_primeFactors m))
  let _ := ArtinGalois.alg (le_sup_left : K ≤ K ⊔ k); let _ := ArtinGalois.alg S.le2; let _ := ArtinGalois.alg S.le1; let _ := ArtinGalois.alg (S.le1.trans S.le2)
  obtain ⟨t, u⟩ := compositum (K := K) (k := k) (M := ↥(K ⊔ k)) e.toRingEquiv he B.towers
  obtain ⟨A, hA, eA⟩ := auto_ind B t ((B.towers ℚ c k).1 (open IsMulCommutative in CommGroup.isNilpotent)) (a01 c k _ _ S bf H) s ok
  have m := (B.mackey ℚ K k).2 ⟨1, fun _ => K ⊔ k, fun _ => ‹_›, fun _ => ArtinGalois.alg le_sup_left, fun _ => ArtinGalois.alg S.le2, by simp, fun N _ f g _ =>
    let ⟨h, a, b⟩ := u N f g; ⟨⟨0, h⟩, a, fun q k => Sigma.ext (Subsingleton.elim ..) (heq_of_eq (b q.2 k))⟩⟩ (cuspFormDatum σ)
  replace m : EqAtAlmostAllPlaces (res k (ind ℚ (cuspFormDatum σ))) (ind k (res ↥(K ⊔ k) (cuspFormDatum σ))) := ae.2 ((ae.1 m).trans (congrArg _ (Fin.sum_univ_one _)))
  refine ⟨A, hA, ?_⟩
  rw [ae, ← ae.1 eA, ← ArtinGaloisProofs.e_chars.ind_ind (K := k) (res _ _), ← ae.1 (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (F := ℚ) m), ← one_mul (res k _), mul_comm, ← ae]
  exact .of_forall fun v m l => ((B.adj ℚ k).2.2.2.1 _ _ v m l).symm

variable (M : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (O : ArtinGalois.E.Ops) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {f g : RamanujanSelberg.Form F} {φ ψ η : Fam F}
include M O L

theorem split {k : Fld} [NumberField k] {f : RamanujanSelberg.Form ℚ} {φ} (h : OfForm r f φ) (c : ArtinGalois.InducedDatumApproximation.FinChar f) (e : EqAtAlmostAllPlaces (res k (cuspFormDatum f)) 1) {v : RamanujanSelberg.Pl ℚ} {p s : ℕ}
    (m : (p : 𝓞 ℚ) ∈ v.asIdeal) (sp : Tame s p k) (w) (dv : (s : ℤ) ∣ deg w) : tr φ v w = 1 := by
  obtain ⟨g, x⟩ := M.norm ℚ k f c.1 c.2.1
  obtain ⟨ψ, θ, h', rs, l⟩ := exists_restricted_families_ofForm L O.1 x
  have one := tr_one B M O L l (by rw [dat_eq B M O L (((O.2.1 a ε r L ℚ k).2.1 _ _ rs).2.2.2 _ (dat_form L M.comp O.1 h')), ae.1 e, map_one])
  obtain ⟨u, rfl⟩ : ∃ u : RamanujanSelberg.Pl k, u.under (𝓞 ℚ) = v := by
    obtain ⟨Q, _, o⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 k) v.asIdeal
    exact ⟨⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, IsDedekindDomain.HeightOneSpectrum.ext o.over.symm⟩
  obtain ⟨e1, f1⟩ := sp u (by rw [← map_natCast (algebraMap (𝓞 ℚ) (𝓞 k))]; exact m)
  rw [ArtinGaloisProofs.SplitPrimesGaloisFields.ram_z] at e1
  rw [ArtinGaloisProofs.SplitPrimesGaloisFields.inr_z _ _ u.ne_bot] at f1
  obtain ⟨⟨e, o⟩, d⟩ := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds M.llc ℚ k u
  rw [(tr_eq B M O L h h' c.2.1).1 (ae.2 rfl)]
  obtain ⟨n, U, _, _, _, _, _⟩ := θ
  obtain ⟨(rfl : ψ.n = n), rs⟩ := rs
  obtain ⟨w', im⟩ := ArtinGaloisProofs.SmallnessUnderOperations.im_ex M.llc e (Ideal.inertiaDeg_pos u.asIdeal (𝓞 ℚ))
    ((d e o).1.trans ((congrArg (· * _) e1).trans (one_mul _))) (d e o).2 ((Int.natCast_dvd_natCast.2 f1).trans dv)
  obtain ⟨X, -, q⟩ : LocalCorrespondence.WD.IsRes e (ψ.fin _) (U u) := by apply rs.1; exact o
  rw [tr, LocalCorrespondence.WD.tr, ← Matrix.trace_units_conj X, ← q w' w im, Units.mul_inv_cancel_right]
  exact congrFun₂ one u w'

theorem main (a123 : ArtinGalois.E.UnramifiedParameterMatch) (a01 : ArtinGalois.FieldTowers.A01') (hyp : Proportion) (K : Fld) [NumberField K] (σ : RamanujanSelberg.Form K) (s : Sph σ.φ)
    (ok : ArtinGalois.E.HasTowerBaseChanges σ) : ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd σ S := by
  classical
  obtain ⟨φ, hφ⟩ := exists_fam B M O L s
  obtain ⟨φ₀, i₀⟩ := (O.1 a ε r L ℚ K).2.1 φ
  have d₀ := ((O.2.1 a ε r L ℚ K).1 _ _ i₀).2.2.2 _ (dat_form L M.comp O.1 hφ)
  choose ℓ pr mem using fun v : RamanujanSelberg.Pl ℚ => show ∃ p : ℕ, p.Prime ∧ (p : 𝓞 ℚ) ∈ v.asIdeal from
    ⟨_, CharP.prime_ringChar (𝓞 ℚ ⧸ v.asIdeal), Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast]; exact ringChar.Nat.cast_ringChar)⟩
  have ex (P : Set (RamanujanSelberg.Pl ℚ)) (fin : P.Finite) : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ A X, Sol dat (IsSphericalFormTrace r) (tr φ₀) {v | (φ₀.fin v).Unr}ᶜ P A X ∧
      ∀ χ ∈ X, ∀ v ∈ P, ∀ w, (orderOf (ℓ v : ZMod p) : ℤ) ∣ deg w → χ v w = 1 := by
    filter_upwards [hyp K (fin.toFinset.image ℓ ∪ (discr K).natAbs.primeFactors)] with p hyp hp
    obtain ⟨k, _, ab, sp, A, hA, eA⟩ := exists_field B a01 (hyp hp) s ok
    have R := ArtinGalois.FamilyRanksAndTraces.nRanks_holds M.llc
    obtain ⟨o, α, o1, -, eo, ch, inj, -, ex⟩ := ArtinGaloisProofs.CyclicStepCharacters.step M B O
      (ArtinGalois.ArtinFamilyInduction.artinInductionReduction_holds M.llc (ArtinGalois.InducedFamilyCharacter.nIndTr_holds M.llc) R (ArtinGalois.EL.weilRepFirstReduction_holds M.llc)) R ℚ k ab
    obtain ⟨c, θ, hc, iθ, sθ⟩ := ex a ε r L
    obtain ⟨η, ten⟩ := ((O.1 a ε r L ℚ k).1 φ₀ θ).1
    obtain ⟨⟨X, sX⟩, cX⟩ := M.comp a ε r L ℚ A hA.2
    have keep := O.2.1 a ε r L ℚ k
    have dθ := (keep.1 _ _ iθ).2.2.2 _ (dat_form L M.comp O.1 hc)
    have dX := (cX X sX).2.1
    have dη := (keep.2.2.1 _ _ _ ten).2.2 _ _ d₀ dθ
    have e : EqAtAlmostAllPlaces (isobaricSumDatum A) (ind ℚ (cuspFormDatum σ) * ind ℚ (cuspFormDatum o)) := by rw [ae, ← ae.1 eA, map_mul, map_mul, ae.1 (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (F := ℚ) eo)]
    have loc := a123 a ε r L K k σ A φ φ₀ θ η X o c hφ i₀ o1 eo hc iθ ten hA sX ((keep.2.2.2.2.2 _ _ _ _ dX dη).2 ⟨ArtinGaloisProofs.e_e51.n_eq_of_dat M _ _ _ _ dX dη e, e⟩)
    obtain ⟨u, hu, su⟩ := tr_sum B M O L sX hA.1
    obtain ⟨χ, hχ, sχ⟩ := tr_sum B M O L sθ fun _ => rfl
    obtain ⟨j, one⟩ : ∃ j, tr (χ j) = 1 := exists_one B M O L hχ ch ⟨0, Module.finrank_pos⟩
      (by rw [sχ, dat_eq B M O L dθ, ae.1 (ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind (F := ℚ) eo)])
    have spl (i v) (m : v ∈ P) := split B M O L (hχ i) (ch i).1 (ch i).2 (mem v) (sp _ (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 m)) (pr v))
    refine ⟨Finset.univ.val.map fun i => tr (u i), Finset.univ.val.map fun i => tr (χ i),
      ⟨Multiset.forall_mem_map_iff.2 fun i _ => ⟨_, _, hA.2 i, hu i, rfl⟩,
      Multiset.forall_mem_map_iff.2 fun i _ => ⟨⟨_, _, (ch i).1.2.1, hχ i, rfl⟩, fun _ ⟨_, _, s, h, e⟩ => e ▸ twist B M O L h (hχ i) s (ch i).1,
        minkowski B M O L (hχ i) (ch i).1, fun v m w d => (spl i v m w (by simp [d])).trans (spl i v m 1 (dvd_zero _)).symm⟩,
      Multiset.mem_map.2 ⟨j, Finset.mem_univ j, one⟩, Finset.univ.nodup.map fun i j e => inj i j ((tr_eq B M O L (hχ i) (hχ j) (ch j).1.2.1).2 e), ?_, fun v h => ?_⟩,
      Multiset.forall_mem_map_iff.2 fun i _ => spl i⟩ <;>
      rw [Finset.sum_map_val, Finset.sum_map_val, su, sχ, ← weilTrace_tensor B M O L ten]
    · rw [dat_eq B M O L dX, dat_eq B M O L dη, ae.1 e]
    · exact loc v (not_not.1 h)
  obtain ⟨U, hU, eU⟩ := core (D := dat) (C := IsSphericalFormTrace r) (t := tr φ₀) (fun _ => IsSphericalFormTrace.good) (indep B M O L) φ₀.unr (fun v h => tr_unr (not_not.1 h)) fun P fin =>
    let ⟨p, hp, h⟩ := ((frequently_atTop.2 Nat.exists_infinite_primes).and_eventually (ex P fin)).exists
    let ⟨A, X, h, _⟩ := h hp; ⟨A, X, h⟩
  replace eU (v) (n : ¬¬ (φ₀.fin v).Unr) : U.sum v = tr φ₀ v := funext fun w => by
    have m := Multiset.sum_induction (fun c : Tr ℚ => (fun n => c v (w ^ n)) ∈ exps) U (fun _ _ => exps.add_mem) exps.zero_mem fun c m => by
      obtain ⟨_, ψ, -, -, rfl⟩ := hU c m; exact tr_mem _ w
    suffices e : (fun n : ℕ => U.sum v (w ^ n)) - (fun n => tr φ₀ v (w ^ n)) = 0 by simpa only [pow_one] using congrFun (sub_eq_zero.1 e) 1
    refine exps_zero (exps.sub_mem m (tr_mem _ w)) ((eventually_forall_ge_atTop.2 (ex _ (Set.Finite.insert v φ₀.unr))).mono fun s h hs j => ?_)
    obtain ⟨p, le, hp, d⟩ := exists_prime (pr v).pos hs
    obtain ⟨A, X, h, o⟩ := h p le hp
    refine sub_eq_zero.2 (eU v n A X h _ fun χ m => o χ m v (.inl rfl) _ ?_)
    rw [ArtinGaloisProofs.CyclicStepCharacters.deg_pow]
    exact (Int.natCast_dvd_natCast.2 (d.mul_right j)).mul_right _
  choose f ψ sf k t using fun i : Fin U.toList.length => hU U.toList[i.1] (Multiset.mem_toList.1 (List.getElem_mem _))
  refine ⟨⟨_, f, fun _ => 0⟩, ((B.dict ℚ K).1 σ _ s ⟨fun _ => rfl, sf⟩).2 ?_⟩
  rw [ae, datum_isobaricSum_eq_sum fun _ => rfl, ← dat_eq B M O L d₀, map_sum]
  simp only [← dat_tr B M O L (k _), t]
  rw [← map_sum, Fin.sum_univ_getElem, Multiset.sum_toList]
  exact ae.1 (φ₀.unr.mono fun v h _ _ => congrFun (eU v (not_not.2 h)) _)

end ArtinAllFields.EF.Top.Vary
