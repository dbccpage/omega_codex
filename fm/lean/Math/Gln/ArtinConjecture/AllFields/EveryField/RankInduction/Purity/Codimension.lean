import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Sums
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CodimensionLemmas.Main
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S T : D.K.Lev}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 O D.K n)} {C : Cut n}

theorem codim_sum (e : C.k' = 0) (y : IsBase A 𝔶) (b) : ∀ᶠ S in high A, ∀ 𝔰 x [Ideal.IsPrime x], Clear (C.c + b) 𝔶 S 𝔰 →
    Btw ((zer D (C.c + b) {C.edge}).all O n S) x 𝔰 → (p : 𝒰 O D.K n) ∉ x → (∀ j : Fin n, j.1 ≠ C.edge → (uS O D.K n).t j ∉ x) →
    0 < corank C S (sum C x) 0 ∧ 0 < corank C S (sum C x) 1 ∧
      codim (sums O C (C.c + b) S) (sum C x) ≤ codim ((zer D (C.c + b) {C.edge}).all O n S) x + corank C S (sum C x) 0 + corank C S (sum C x) 1 := by
  obtain ⟨k, _, f, rfl⟩ := C
  obtain rfl : _ = 0 := e
  let C : Cut (k + 1) := ⟨k, 0, f, rfl⟩
  generalize _ + b = b
  have lv : ∀ᶠ S in far A, D.IsLevel A.set S := eventually_map.2 (.of_forall fun S : A.Level => S.2)
  refine eventually_inf_principal.2 ((lv.and y.eventually_isUnobstructed).mono fun S ⟨lv, U⟩ (large : S.Large) 𝔰 (x : Ideal (𝒰 O D.K (k + 1))) pr cl w ch inn => ?_)
  have le := sums_le_sum (C := C) w.ge; have := y.prime; have ly := w.le.trans cl.le
  obtain ⟨R, _, _, π, _, _, su, ker, -⟩ := CodimensionLemmas.exists_ring (le_sup_left.trans zero_condition_all_le_sums) (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance) le)
  obtain ⟨B, _, _, φ, _, _, sφ, rfl, dom⟩ := CodimensionLemmas.exists_ring (n := k + 1) (le_sup_left.trans w.ge) pr.ne_top
  have := dom pr
  have : CharZero B := VerticalConstants.charZero (O := O) (p := p) (by simpa using ch)
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra B K), IsFractionRing B K := ⟨FractionRing B, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨g, hg⟩ : ∃ g : R →+* B, ∀ r, g (π r) = φ (sumMap O D C r) :=
    ⟨(π.liftOfSurjective su (φ.comp (sumMap O D C)) (ker.le.trans le)).toRingHom, fun _ => AlgHom.liftOfSurjective_apply ..⟩
  obtain ⟨θ, (hθ : ∀ r, θ (φ r) = _)⟩ := CodimensionLemmas.exists_fac (π := φ.toRingHom) sφ 𝔶 ly
  have lπ := zero_condition_all_le_sums.trans ker.ge
  obtain ⟨sol, eq⟩ := (CodimensionLemmas.all_le_ker π).1 lπ
  have ej : C.edge = CodimensionLemmas.edge k f := by cases f <;> rfl
  have hp : (p : R) ∈ maximalIdeal R := by have := (FlaggedLoci.analyticLocalRing_of_isLocalHom π).loc; simpa using map_nonunit (algebraMap O R) p IsScal.p_mem
  have := PComplete.of_mem _ hp
  choose M rep hM using (CodimensionLemmas.isTameMultiplicative_of_isSolution sol).exists_rep (eq _ (.zero _ ej.symm)) (CodimensionLemmas.isCont_element_iff.1 sol.rep.cont).1 hp
  have q (h) : M false h = (quot O C h).map π := by rw [hM, CodimensionLemmas.quot_eq]; exact (CodimensionLemmas.map_act π.toRingHom _).symm
  have kg (r) : (algebraMap B K).comp g (π r) = 0 ↔ r ∈ sum C (RingHom.ker φ) := by simp [hg]
  have ex (s) : ∃ (m : ℕ) (N : Matrix (Fin m) (Fin m) R), (∃ u σ, ArrowsBy S (M s) s N u σ) ∧
      CodimensionLemmas.matrixCorank (N.map ((algebraMap B K).comp g)) ≤ corank C S (sum C (RingHom.ker φ)) (bif s then 1 else 0) := by
    cases s
    · obtain ⟨m, N, u, P, -⟩ := exists_selmerMatrix (rep false)
      exact ⟨m, N, exists_arrowsBy (rep _) P, CodimensionLemmas.le_corank C su (rep _) (fun g => (q g).trans (by simp [epow])) P _ kg⟩
    have r := (rep false).dual.tate S.isLevel.2
    have t (z : ℤ_[p] →+* R) (g) : (M false).dual.tate R g = z (D.K.ε g) • M false g := by rw [MatRep.tate_apply, epsChar_eq hp z, MatRep.dual_apply, inv_inv]; rfl
    obtain ⟨m, N, u, P, -⟩ := exists_selmerMatrix r
    rw [show M true = (M false).dual from MonoidHom.ext fun g => by rw [MatRep.dual_apply, hM, hM]; cases f <;> simp [CodimensionLemmas.act]]
    exact ⟨m, N.transpose, exists_arrowsBy_dual (rep _) (t _) P, (CodimensionLemmas.matrixCorank_transpose_map _ N).trans_le <|
      CodimensionLemmas.le_corank C su r (fun g => (t ((algebraMap O R).comp (padicIntHom p O)) g).trans (by simp [epow, q])) P _ kg⟩
  choose m N ab rk using ex
  obtain ⟨u, nu, sp⟩ := InnerPoints.exists_span y.prime y.spans
  obtain ⟨pos, cd⟩ := CodimensionLemmas.count (K := K) large.l1 ej su lπ (fun r => ((RingHom.sub_mem_ker_iff π).1 (ker.ge (Ideal.mem_sup_right (Ideal.subset_span ⟨r, rfl⟩)))).symm) rep hM ab w.ge
    (cl.regAt U w) hg inn θ (fun i => (hθ _).trans (Ideal.Quotient.eq_zero_iff_mem.2 (cl.le ((zero_condition_all_le_iff.1 (cl.zero_condition_all_le .univ)).2 i trivial))))
    (fun v m n => have a := (lv.2 _ (S.mem_primes.1 m)).resolve_left n
      ⟨Setting.Cls.isDeep a _, fun i l e => by_contra fun n => y.sep a n (Ideal.Quotient.eq.1 (by simpa only [hθ] using e))⟩)
    (CodimensionLemmas.span_eq_top ((algebraMap B K).comp φ.toRingHom) (by simpa using mt (@ly u) nu) sp fun g => Submodule.subset_span ⟨g.1, rfl⟩)
  refine ⟨(pos _).trans_le (rk false), (pos _).trans_le (rk true), ?_⟩
  rw [ker, Fintype.sum_bool, add_comm (CodimensionLemmas.matrixCorank _), Nat.cast_add, ← add_assoc] at cd
  exact cd.trans (add_le_add (add_le_add le_rfl (Nat.cast_le.2 (rk false))) (Nat.cast_le.2 (rk true)))

end ArtinAllFields.EF.RankInduction₂.Purity₃
