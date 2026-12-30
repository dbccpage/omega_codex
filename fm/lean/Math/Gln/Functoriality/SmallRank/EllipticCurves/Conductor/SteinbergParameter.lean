import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.IwahoriHeckeOperator
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.UnramifiedExponents
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.NewVectorStatements
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.NewVectorTrivialCentralChar
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.NewVectorRamifiedExponent

theorem nrm_add' (x : Pt) (a b : ℂ) : nrm x.k x.P (a + b) = nrm x.k x.P a * nrm x.k x.P b := funext fun g => by
  have hq : ((x.q : ℕ) : ℂ) ≠ 0 := by
    have := (LocalCoefficients.wlf.weil.phi x).2.2.1
    exact_mod_cast (by omega : x.q ≠ 0)
  simp only [nrm, Pi.mul_apply]
  rw [mul_add, Complex.cpow_add _ _ hq]

theorem m_uniq {x : Pt} {c c' : ℂ} {m m' : ℝ} (hc : c ≠ 0)
    (h : ∀ s : ℂ, c * (x.q : ℂ) ^ (-((m : ℂ) * s)) = c' * (x.q : ℂ) ^ (-((m' : ℂ) * s))) : m = m' := by
  have q1 := (LocalCoefficients.wlf.weil.phi x).2.2.1
  have h0 := h 0
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at h0
  have h1 := h 1
  rw [← h0, mul_one, mul_one] at h1
  have h2 := mul_left_cancel₀ hc h1
  have qR : (1 : ℝ) < x.q := by exact_mod_cast q1
  have e : ∀ r : ℝ, ‖(x.q : ℂ) ^ (-(r : ℂ))‖ = (x.q : ℝ) ^ (-r) := fun r => by
    rw [show (-(r : ℂ)) = ((-r : ℝ) : ℂ) by push_cast; ring, Complex.norm_natCast_cpow_of_pos (by omega)]
    simp
  have h3 := congrArg (fun z : ℂ => ‖z‖) h2
  rw [e, e] at h3
  by_contra hne
  rcases lt_or_gt_of_ne hne with l | l
  · exact absurd h3 (ne_of_gt (Real.rpow_lt_rpow_of_exponent_lt qR (by linarith)))
  · exact absurd h3 (ne_of_lt (Real.rpow_lt_rpow_of_exponent_lt qR (by linarith)))

theorem epsI_eq_const_mul_cpow_of_ramified (hE : EpsilonExponentProperties) {x : Pt} {b : BoundedIrreducibleWeilCharacter x.k x.P} {n : ℕ} (ic : IsCh x.k x.P n b.1) {e : ℝ}
    (he : HasEpsilonExponent₄ x b.1 e) (j : ℕ) (hj : j ≤ 1) (hb : ¬ IsUnramifiedIrreducible b ∨ j = 0) (x0 : ℝ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ s : ℂ,
      indecomposableEpsilon x (psi x) (b, j) (s + x0) = c * (x.q : ℂ) ^ (-(((((j + 1 : ℕ) : ℝ) * e : ℝ) : ℂ) * s)) := by
  have tw : ∀ z : ℂ, IsCh x.k x.P n (b.1 * nrm x.k x.P z) := fun z =>
    (isWeilCharacter_iff.1 ic).tw LocalCoefficients.Loc.WeilGroupRankOne.weil False.elim |>.isWeilCharacter₂
  have E : HasEpsilonExponent₄ x (b.1 * seg x j (x0 : ℂ)) ((((j + 1 : ℕ) : ℝ) * e : ℝ)) := by
    interval_cases j
    · have := hE.twist x b.1 e (x0 : ℂ) he
      simpa [seg] using this
    · have a1 := hE.twist x b.1 e ((x0 : ℂ) + 1 / 2) he
      have a2 := hE.twist x b.1 e ((x0 : ℂ) + 1 / 2 - 1) he
      have := hE.add x n n _ _ e e (tw _) (tw _) a1 a2
      have f : b.1 * seg x 1 (x0 : ℂ) = b.1 * nrm x.k x.P ((x0 : ℂ) + 1 / 2) + b.1 * nrm x.k x.P ((x0 : ℂ) + 1 / 2 - 1) := by
        simp [seg, Finset.sum_range_succ, mul_add]
      rw [f]
      convert this using 1
      push_cast; ring
  obtain ⟨c, c0, hc⟩ := E
  refine ⟨c, c0, fun s => ?_⟩
  rw [← hc s]
  have hr : (if IsUnramifiedIrreducible b then ∏ i ∈ Finset.range j, -(b.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + x0 + (j : ℂ) / 2 - (i + 1 : ℕ))))
      else 1) = 1 := by
    rcases hb with hb | rfl
    · rw [if_neg hb]
    · simp
  simp only [indecomposableEpsilon, hr, mul_one]
  congr 1
  funext g
  simp only [Pi.mul_apply, seg, Finset.sum_apply]
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Pi.mul_apply (nrm x.k x.P _) (nrm x.k x.P s), ← nrm_add']
  congr 2
  ring
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc

theorem chP_pair {x : Pt} (a b : IrrF x × ℝ) :
    chP x ({a, b} : Par x) = a.1.1.1 * seg x a.1.2 a.2 + b.1.1.1 * seg x b.1.2 b.2 := by
  show (Multiset.map (fun a : IrrF x × ℝ => a.1.1.1 * seg x a.1.2 (a.2 : ℂ)) {a, b}).sum = _
  rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]

theorem mixed (S : SupercuspidalCorrespondenceExists) {x : Pt} (π : Cusp x.k (Fin 2)) (cc : π.IsCC (Hecke.one x.k)) {e1 e2 : IrrF x × ℝ}
    (h : Cusp.par x π = {e1, e2}) (j1 : e1.1.2 = 0) (j2 : e2.1.2 = 0) (u1 : IsUnramifiedIrreducible e1.1.1) (d2 : e2.1.1.1 1 = 1) :
    IsUnramifiedIrreducible e2.1.1 := by
  intro w hwI
  have W := LocalCoefficients.wlf.weil
  have hw : w ∈ x.W := (W.le x).1 hwI
  obtain ⟨V, e⟩ := LocalCoefficients.Det.ex_wd (n := 2) (Cusp.par x π) ((LocalCoefficients.Det.parOps S 2 x π).2.2.2.2.1)
  obtain ⟨L1, -, -, -, -, L6, -⟩ := LocalCoefficients.locF_holds _ 2 π x.v
  have ct := (LocalCoefficients.wlf.par.chP x _ V).symm.trans (congrArg _ e)
  have d := ((LocalCoefficients.recs S).1 x).cc _ _ _ 2 V.ρ L1.1 (L6 _ cc) V.smooth ct ⟨w, hw⟩
  have d1 : (V.ρ ⟨w, hw⟩).det = 1 := by
    rw [d, Hecke.loc_apply]; simp [Hecke.one]
  have tr0 : ∀ g (hg : g ∈ x.W), g ∈ LocalInertiaGroup x.k x.P → (V.ρ ⟨g, hg⟩).trace = 1 + e2.1.1.1 g := by
    intro g hg hgI
    have := congrFun ct g
    rw [ch, subgroupExtendByZero_of_mem₂ _ hg, h] at this
    rw [this]
    have s0 : ∀ z : ℝ, seg x 0 (z : ℂ) g = 1 := fun z => by
      simp [seg, TotallyRealModularity.EllipticConductor.ArtinExponentAdditivity.nrm_one_on _ hgI]
    rw [chP_pair]
    simp only [Pi.add_apply, Pi.mul_apply, j1, j2, s0, u1 g hgI, mul_one]
  have hwI2 : w * w ∈ LocalInertiaGroup x.k x.P := mul_mem hwI hwI
  have tr1 := tr0 w hw hwI
  have tr2 := tr0 (w * w) (mul_mem hw hw) hwI2
  rw [TotallyRealModularity.FrobeniusRootsBaseChange.hom1 e2.1.1 d2 _ hw _ hw] at tr2
  have e2' : V.ρ ⟨w * w, mul_mem hw hw⟩ = V.ρ ⟨w, hw⟩ * V.ρ ⟨w, hw⟩ := map_mul V.ρ ⟨w, hw⟩ ⟨w, hw⟩
  rw [e2'] at tr2
  have id2 : ∀ M : Mat 2 ℂ, M.trace ^ 2 - (M * M).trace = 2 * M.det := fun M => by
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have := id2 (V.ρ ⟨w, hw⟩)
  rw [tr1, tr2, d1] at this
  linear_combination (1 / 2) * this

theorem epsPsi_one {x : Pt} (a : IrrF x × ℝ) (s : ℂ) :
    epsPsi x (psi x) ({a} : Par x) s = indecomposableEpsilon x (psi x) a.1 (s + a.2) := by
  show (Multiset.map (fun a : IrrF x × ℝ => indecomposableEpsilon x (psi x) a.1 (s + a.2)) {a}).prod = _
  rw [Multiset.map_singleton, Multiset.prod_singleton]

theorem epsPsi_two {x : Pt} (a b : IrrF x × ℝ) (s : ℂ) :
    epsPsi x (psi x) ({a, b} : Par x) s = indecomposableEpsilon x (psi x) a.1 (s + a.2) * indecomposableEpsilon x (psi x) b.1 (s + b.2) := by
  show (Multiset.map (fun a : IrrF x × ℝ => indecomposableEpsilon x (psi x) a.1 (s + a.2)) {a, b}).prod = _
  rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]

theorem q_mul {x : Pt} (A B : ℝ) (s : ℂ) :
    (x.q : ℂ) ^ (-((A : ℂ) * s)) * (x.q : ℂ) ^ (-((B : ℂ) * s)) = (x.q : ℂ) ^ (-(((A + B : ℝ) : ℂ) * s)) := by
  have hq : ((x.q : ℕ) : ℂ) ≠ 0 := by
    have := (LocalCoefficients.wlf.weil.phi x).2.2.1
    exact_mod_cast (by omega : x.q ≠ 0)
  rw [← Complex.cpow_add _ _ hq]
  congr 1
  push_cast; ring

theorem eps_any (hE : EpsilonExponentProperties) {x : Pt} (b : BoundedIrreducibleWeilCharacter x.k x.P) (x0 : ℝ) :
    ∃ (c : ℂ) (m : ℝ), c ≠ 0 ∧ ∀ s : ℂ, indecomposableEpsilon x (psi x) (b, 0) (s + x0) = c * (x.q : ℂ) ^ (-((m : ℂ) * s)) := by
  obtain ⟨n, ρ, sm, -, -, ea, -, -⟩ := TotallyRealModularity.TameEpsilonFactor.irr_dim b
  have ic : IsCh x.k x.P n b.1 := ⟨ρ, sm, ea⟩
  obtain ⟨m, hm⟩ := hE.exi x n b.1 ic
  obtain ⟨c, c0, hc⟩ := epsI_eq_const_mul_cpow_of_ramified hE ic hm 0 (by norm_num) (Or.inr rfl) x0
  exact ⟨c, _, c0, hc⟩
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc

theorem par_of (S : SupercuspidalCorrespondenceExists) (hE : EpsilonExponentProperties) (hA : EpsilonExponentArtinConductor) (hR : RamificationGroupProperties) {k : Fld} [NumberField k] (π : Cusp k (Fin 2))
    (v : Pl k) (cc : π.IsCC (Hecke.one k)) (he : HasEpsilonExponent₂ π v (1 + 2 * nP v)) :
    ∃ (b : BoundedIrreducibleWeilCharacter (ptV k v).k (ptV k v).P) (x0 : ℝ), IsUnramifiedIrreducible b ∧ Cusp.par (ptV k v) π = {((b, 1), x0)} := by
  have O := LocalCoefficients.Det.parOps S 2 (ptV k v) π
  have d2 : parameterDim (Cusp.par (ptV k v) π) = 2 := O.2.2.2.2.1
  obtain ⟨c0, hc0⟩ := he
  have key : ∀ (c : ℂ) (M : ℝ), c ≠ 0 → (∀ s, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s =
      c * ((ptV k v).q : ℂ) ^ (-((M : ℂ) * s))) → M = 1 + 2 * (nP v : ℝ) := fun c M hc h =>
    m_uniq hc fun s => (h s).symm.trans (hc0 s)
  by_cases hj : ∃ a ∈ Cusp.par (ptV k v) π, a.1.2 ≠ 0
  · obtain ⟨⟨⟨b, j⟩, x0⟩, ha, hj⟩ := hj
    obtain ⟨h1, h2, h3⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.shape d2 ha hj
    simp only at h2 h3
    subst h2
    by_cases hb : IsUnramifiedIrreducible b
    · exact ⟨b, x0, hb, h1⟩
    · exfalso
      obtain ⟨n, a', an, ge, ic, ex⟩ := epsilon_exponent_of_ramified_constituent hA hR b hb (Or.inl h3)
      obtain ⟨c, c0, hc⟩ := epsI_eq_const_mul_cpow_of_ramified hE ic ex 1 le_rfl (Or.inl hb) x0
      have := key c _ c0 fun s => by rw [h1]; exact (epsPsi_one _ s).trans (hc s)
      have n1 : n = 1 := by have := an.symm.trans h3; exact_mod_cast this
      subst n1
      push_cast at this ge
      simp only [nP] at this
      linarith
  · push Not at hj
    rcases TotallyRealModularity.TameEpsilonFactor.shape hj d2 with ⟨⟨⟨b, j⟩, x0⟩, he1, hd⟩ | ⟨⟨⟨b1, j1⟩, x1⟩, ⟨⟨b2, j2⟩, x2⟩, he12, d1, d2'⟩
    · exfalso
      have j0 : j = 0 := hj _ (by rw [he1]; exact Multiset.mem_singleton_self _)
      subst j0
      simp only at hd
      have hb : ¬ IsUnramifiedIrreducible b := fun u => by have := u 1 (one_mem _); rw [hd] at this; norm_num at this
      obtain ⟨n, a', an, ge, ic, ex⟩ := epsilon_exponent_of_ramified_constituent hA hR b hb (Or.inr hd)
      obtain ⟨c, c0, hc⟩ := epsI_eq_const_mul_cpow_of_ramified hE ic ex 0 (by norm_num) (Or.inl hb) x0
      have := key c _ c0 fun s => by rw [he1]; exact (epsPsi_one _ s).trans (hc s)
      have n2 : n = 2 := by have := an.symm.trans hd; exact_mod_cast this
      subst n2
      push_cast at this ge
      simp only [nP] at this
      linarith
    · exfalso
      have m1 : ((⟨b1, j1⟩, x1) : IrrF (ptV k v) × ℝ) ∈ Cusp.par (ptV k v) π := by
        rw [he12]; exact Multiset.mem_cons_self _ _
      have m2 : ((⟨b2, j2⟩, x2) : IrrF (ptV k v) × ℝ) ∈ Cusp.par (ptV k v) π := by
        rw [he12]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)
      have j1' : j1 = 0 := hj _ m1
      have j2' : j2 = 0 := hj _ m2
      subst j1' j2'
      simp only at d1 d2'
      by_cases u1 : IsUnramifiedIrreducible b1 <;> by_cases u2 : IsUnramifiedIrreducible b2
      · have hU : Unr (Cusp.par (ptV k v) π) := by
          intro a ha
          rw [he12] at ha
          rcases Multiset.mem_cons.1 ha with rfl | ha
          · exact ⟨rfl, u1⟩
          · rw [Multiset.mem_singleton.1 ha]; exact ⟨rfl, u2⟩
        have sph := (O.2.2.2.2.2.1).2 hU
        obtain ⟨c', hc'⟩ := TotallyRealModularity.UnramifiedEpsilonExponents.good S π v sph
        obtain ⟨c1, m1, c1z, hc1⟩ := eps_any hE b1 x1
        obtain ⟨c2, m2, c2z, hc2⟩ := eps_any hE b2 x2
        have E : ∀ s, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s =
            (c1 * c2) * ((ptV k v).q : ℂ) ^ (-(((m1 + m2 : ℝ) : ℂ) * s)) := fun s => by
          rw [he12]; exact (epsPsi_two _ _ s).trans (by rw [hc1, hc2, ← q_mul]; ring)
        have A := key _ _ (mul_ne_zero c1z c2z) E
        have B := m_uniq (mul_ne_zero c1z c2z) fun s => (E s).symm.trans (hc' s)
        push_cast at A B
        linarith
      · exact u2 (mixed (x := ptV k v) (e1 := ((b1, 0), x1)) (e2 := ((b2, 0), x2)) S π cc he12 rfl rfl u1 d2')
      · exact u1 (mixed (x := ptV k v) (e1 := ((b2, 0), x2)) (e2 := ((b1, 0), x1)) S π cc
          (he12.trans (Multiset.pair_comm _ _)) rfl rfl u2 d1)
      · obtain ⟨n1, a1, an1, ge1, ic1, ex1⟩ := epsilon_exponent_of_ramified_constituent hA hR b1 u1 (Or.inl d1)
        obtain ⟨n2, a2, an2, ge2, ic2, ex2⟩ := epsilon_exponent_of_ramified_constituent hA hR b2 u2 (Or.inl d2')
        obtain ⟨c1, c1z, hc1⟩ := epsI_eq_const_mul_cpow_of_ramified hE ic1 ex1 0 (by norm_num) (Or.inl u1) x1
        obtain ⟨c2, c2z, hc2⟩ := epsI_eq_const_mul_cpow_of_ramified hE ic2 ex2 0 (by norm_num) (Or.inl u2) x2
        have E : ∀ s, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s =
            (c1 * c2) * ((ptV k v).q : ℂ) ^ (-(((((0 + 1 : ℕ) : ℝ) * ((a1 : ℝ) + n1 * (nPsi (ptV k v) (psi (ptV k v)) : ℝ)) +
              ((0 + 1 : ℕ) : ℝ) * ((a2 : ℝ) + n2 * (nPsi (ptV k v) (psi (ptV k v)) : ℝ)) : ℝ) : ℂ) * s)) := fun s => by
          rw [he12]; exact (epsPsi_two _ _ s).trans (by rw [hc1, hc2, ← q_mul]; ring)
        have A := key _ _ (mul_ne_zero c1z c2z) E
        have e1 : n1 = 1 := by have := an1.symm.trans d1; exact_mod_cast this
        have e2 : n2 = 1 := by have := an2.symm.trans d2'; exact_mod_cast this
        subst e1 e2
        push_cast at A ge1 ge2
        simp only [nP] at A
        linarith
end TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.NewVectorTrivialCentralChar
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace TotallyRealModularity.EllipticConductor
theorem newVectorExistsExponentOne_holds (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hE : EpsilonExponentProperties) (hA : EpsilonExponentArtinConductor) (hR : RamificationGroupProperties) : NewVectorExistsExponentOne := by
  intro k _ π v t _ cc he hL
  obtain ⟨b, x0, hb, h⟩ := IwahoriHeckeOperator₂.NewVectorTrivialCentralChar.par_of S hE hA hR π v cc he
  exact IwahoriHeckeOperator₂.NewVectorSteinbergCase.st_case S π v t cc hb h hL
end TotallyRealModularity.EllipticConductor
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.CasselmanNewVector₂.NewVectorUnramifiedExclusion
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity.EllipticConductor TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.NewVectorRamifiedExponent TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.NewVectorTrivialCentralChar

theorem unr_ne {x : Pt} {b : BoundedIrreducibleWeilCharacter x.k x.P} (hb : IsUnramifiedIrreducible b) : b.1 (Phi x.k x.P) ≠ 0 := by
  obtain ⟨χ, -, h2⟩ := (LocalCoefficients.wlf.rc.ch1 x _).1 (TotallyRealModularity.UnramifiedEpsilonExponents.isCh_unramified_mul_norm x hb 0)
  have := congrFun h2 (Phi x.k x.P)
  have hP := (LocalCoefficients.wlf.weil.phi x).1
  rw [Pi.mul_apply, chQ, subgroupExtendByZero_of_mem₂ _ hP] at this
  have n1 : nrm x.k x.P 0 (Phi x.k x.P) = 1 := by simp [nrm]
  rw [n1, mul_one] at this
  rw [this]; exact Units.ne_zero _

theorem epsI_steinberg_ne_zero {x : Pt} {b : BoundedIrreducibleWeilCharacter x.k x.P} (hb : IsUnramifiedIrreducible b) (x0 : ℝ) (s : ℂ) :
    indecomposableEpsilon x (psi x) (b, 1) (s + x0) ≠ 0 := by
  have P := LocalCoefficients.wlf.psi
  have D := E.isEps ClassFieldsTheory.deligne41
  have g1 : GoodPsi x (psi x) := (P.std x).2
  have e1 : seg x 1 (s + (x0 : ℂ)) = nrm x.k x.P (s + x0 + 1 / 2) + nrm x.k x.P (s + x0 - 1 / 2) := by
    simp only [seg, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    congr 2 <;> push_cast <;> ring
  simp only [indecomposableEpsilon, if_pos hb, Finset.prod_range_one]
  refine mul_ne_zero ?_ (neg_ne_zero.2 (mul_ne_zero (unr_ne hb) ?_))
  · rw [e1, mul_add, D.add x _ _ 1 1 _ _ g1 (P.sd x _ g1).1 (TotallyRealModularity.UnramifiedEpsilonExponents.isCh_unramified_mul_norm x hb _) (TotallyRealModularity.UnramifiedEpsilonExponents.isCh_unramified_mul_norm x hb _)]
    exact mul_ne_zero (D.ne x _ _ 1 _ g1 (P.sd x _ g1).1 (TotallyRealModularity.UnramifiedEpsilonExponents.isCh_unramified_mul_norm x hb _))
      (D.ne x _ _ 1 _ g1 (P.sd x _ g1).1 (TotallyRealModularity.UnramifiedEpsilonExponents.isCh_unramified_mul_norm x hb _))
  · rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => TotallyRealModularity.UnramifiedEpsilonExponents.q_ne x h.1

theorem cpow_split {x : Pt} (A : ℂ) (s t : ℂ) :
    (x.q : ℂ) ^ (-(A * (s + t))) = (x.q : ℂ) ^ (-(A * t)) * (x.q : ℂ) ^ (-(A * s)) := by
  rw [← Complex.cpow_add _ _ (TotallyRealModularity.UnramifiedEpsilonExponents.q_ne x)]; congr 1; ring

theorem no_unr (S : SupercuspidalCorrespondenceExists) (hE : EpsilonExponentProperties) (hA : EpsilonExponentArtinConductor) (hR : RamificationGroupProperties) {k : Fld} [NumberField k] (π : Cusp k (Fin 2))
    (v : Pl k) (cc : π.IsCC (Hecke.one k)) {a : ℕ} (ha : 2 ≤ a) (he : HasEpsilonExponent₂ π v (a + 2 * nP v)) :
    ∀ e ∈ Cusp.par (ptV k v) π, ¬ IsUnramifiedIrreducible e.1.1 := by
  have O := LocalCoefficients.Det.parOps S 2 (ptV k v) π
  have d2 : parameterDim (Cusp.par (ptV k v) π) = 2 := O.2.2.2.2.1
  obtain ⟨c0, hc0⟩ := he
  have key : ∀ (c : ℂ) (M : ℝ), c ≠ 0 → (∀ s, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s =
      c * ((ptV k v).q : ℂ) ^ (-((M : ℂ) * s))) → M = a + 2 * (nP v : ℝ) := fun c M hc h =>
    m_uniq hc fun s => (h s).symm.trans (hc0 s)
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  by_cases hj : ∃ e ∈ Cusp.par (ptV k v) π, e.1.2 ≠ 0
  · obtain ⟨⟨⟨b, j⟩, x0⟩, he1, hj⟩ := hj
    obtain ⟨h1, h2, h3⟩ := TotallyRealModularity.FrobeniusRootsBaseChange.shape d2 he1 hj
    simp only at h2 h3
    subst h2
    by_cases hb : IsUnramifiedIrreducible b
    · exfalso
      have e1 : ∀ s, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s =
          indecomposableEpsilon (ptV k v) (psi (ptV k v)) (b, 1) (s + x0) := fun s => by rw [h1]; exact epsPsi_one _ s
      have n0 : c0 ≠ 0 := fun z => epsI_steinberg_ne_zero hb x0 0 (by rw [← e1, hc0 0, z, zero_mul])
      obtain ⟨c, hc⟩ := TotallyRealModularity.UnramifiedEpsilonExponents.epsilon_unramified_tensor_special (ptV k v) hb
      have E := m_uniq n0 (m' := 1 + 2 * (nP v : ℝ))
        (c' := c * ((ptV k v).q : ℂ) ^ (-((1 + 2 * (TotallyRealModularity.UnramifiedEpsilonExponents.nn (ptV k v) : ℂ)) * x0))) fun s => by
          have h0 := hc (s + x0)
          rw [epsPsi_one] at h0
          rw [← hc0 s, e1, show s + (x0 : ℂ) = (s + x0) + ((((b, 1), (0 : ℝ)) : IrrF (ptV k v) × ℝ).2 : ℂ) by simp, h0,
            cpow_split, nP]
          push_cast; ring
      linarith
    · intro e he; rw [h1] at he; obtain rfl := Multiset.mem_singleton.1 he; exact hb
  · push Not at hj
    rcases TotallyRealModularity.TameEpsilonFactor.shape hj d2 with ⟨⟨⟨b, j⟩, x0⟩, he1, hd⟩ | ⟨⟨⟨b1, j1⟩, x1⟩, ⟨⟨b2, j2⟩, x2⟩, he12, d1, d2'⟩
    · intro e he; rw [he1] at he; obtain rfl := Multiset.mem_singleton.1 he
      exact fun u => by have := u 1 (one_mem _); simp only at hd; rw [hd] at this; norm_num at this
    · have m1 : ((⟨b1, j1⟩, x1) : IrrF (ptV k v) × ℝ) ∈ Cusp.par (ptV k v) π := by
        rw [he12]; exact Multiset.mem_cons_self _ _
      have m2 : ((⟨b2, j2⟩, x2) : IrrF (ptV k v) × ℝ) ∈ Cusp.par (ptV k v) π := by
        rw [he12]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)
      have j1' : j1 = 0 := hj _ m1
      have j2' : j2 = 0 := hj _ m2
      subst j1' j2'
      simp only at d1 d2'
      by_cases u1 : IsUnramifiedIrreducible b1 <;> by_cases u2 : IsUnramifiedIrreducible b2
      · exfalso
        have hU : Unr (Cusp.par (ptV k v) π) := by
          intro a ha
          rw [he12] at ha
          rcases Multiset.mem_cons.1 ha with rfl | ha
          · exact ⟨rfl, u1⟩
          · rw [Multiset.mem_singleton.1 ha]; exact ⟨rfl, u2⟩
        have sph := (O.2.2.2.2.2.1).2 hU
        obtain ⟨c', hc'⟩ := TotallyRealModularity.UnramifiedEpsilonExponents.good S π v sph
        obtain ⟨c1, m1, c1z, hc1⟩ := eps_any hE b1 x1
        obtain ⟨c2, m2, c2z, hc2⟩ := eps_any hE b2 x2
        have E : ∀ s, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s =
            (c1 * c2) * ((ptV k v).q : ℂ) ^ (-(((m1 + m2 : ℝ) : ℂ) * s)) := fun s => by
          rw [he12]; exact (epsPsi_two _ _ s).trans (by rw [hc1, hc2, ← q_mul]; ring)
        have A := key _ _ (mul_ne_zero c1z c2z) E
        have B := m_uniq (mul_ne_zero c1z c2z) fun s => (E s).symm.trans (hc' s)
        push_cast at A B
        linarith
      · exact absurd (mixed (x := ptV k v) (e1 := ((b1, 0), x1)) (e2 := ((b2, 0), x2)) S π cc he12 rfl rfl u1 d2') u2
      · exact absurd (mixed (x := ptV k v) (e1 := ((b2, 0), x2)) (e2 := ((b1, 0), x1)) S π cc
          (he12.trans (Multiset.pair_comm _ _)) rfl rfl u2 d1) u1
      · intro e he
        rw [he12] at he
        rcases Multiset.mem_cons.1 he with rfl | he
        · exact u1
        · rw [Multiset.mem_singleton.1 he]; exact u2
end TotallyRealModularity.CasselmanNewVector₂.NewVectorUnramifiedExclusion
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.CasselmanNewVector₂.NewVectorSegmentConductor
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity.EllipticConductor ClassFieldsTheory ClassFieldsTheory.D LocalCoefficients.Stab

variable {x : Pt} {ψ ψ' : AddChar x.K Circle}

def tRat (ψ ψ' : AddChar x.K Circle) : ℂ := tate x 1 ψ' (sd x ψ') / tate x 1 ψ (sd x ψ)

theorem seg_add (j : ℕ) (s t : ℂ) : seg x j (s + t) = seg x j t * nrm x.k x.P s := by
  funext g
  simp only [seg, Finset.sum_apply, Pi.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Pi.mul_apply (nrm x.k x.P _) (nrm x.k x.P s), ← TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.NewVectorTrivialCentralChar.nrm_add']
  congr 1; ring

theorem isB_mul_sum_nrm {n : ℕ} {θ : G → ℂ} (h : IsSmoothCharacterBounded False x.k x.P n θ) (f : ℕ → ℂ) (m : ℕ) :
    IsSmoothCharacterBounded False x.k x.P (n * m) (θ * ∑ i ∈ Finset.range m, nrm x.k x.P (f i)) := by
  induction m with
  | zero => simpa using (IsSmoothCharacterBounded.zero : IsSmoothCharacterBounded False x.k x.P 0 0)
  | succ m ih =>
    have := ih.add (h.tw LocalCoefficients.wlf.weil (z := f m) False.elim)
    rw [Finset.sum_range_succ]
    convert this using 2 <;> ring

theorem epsI_change_addChar (g : GoodPsi x ψ) (g' : GoodPsi x ψ') {a : x.Kˣ} (h : ∀ u, ψ' u = ψ (a * u)) (w : x.W)
    (hw : weilReciprocityMap x w = a) (e : IrrF x × ℝ) (he : ¬ IsUnramifiedIrreducible e.1.1) (s : ℂ) :
    ∃ (D : ℂ) (n : ℕ), ClassFieldsTheory.D.Eig (fun k : ℕ => (e.1.1.1 * seg x e.1.2 e.2 * nrm x.k x.P s) (w ^ k)) D ∧
      (e.1.1.1 * seg x e.1.2 e.2) 1 = n ∧ indecomposableEpsilon x ψ e.1 (s + e.2) ≠ 0 ∧
      indecomposableEpsilon x ψ' e.1 (s + e.2) = D * tRat ψ ψ' ^ n * indecomposableEpsilon x ψ e.1 (s + e.2) := by
  obtain ⟨n, -, hb⟩ := e.1.1.isB (b := False)
  have E1 : e.1.1.1 * seg x e.1.2 e.2 * nrm x.k x.P s = e.1.1.1 * seg x e.1.2 (s + e.2) := by rw [seg_add, mul_assoc]
  have hθ := isB_mul_sum_nrm hb (fun i => s + e.2 + (e.1.2 : ℂ) / 2 - i) (e.1.2 + 1)
  have hθ0 := isB_mul_sum_nrm hb (fun i => (e.2 : ℂ) + (e.1.2 : ℂ) / 2 - i) (e.1.2 + 1)
  change IsSmoothCharacterBounded False x.k x.P (n * (e.1.2 + 1)) (e.1.1.1 * seg x e.1.2 (s + e.2)) at hθ
  change IsSmoothCharacterBounded False x.k x.P (n * (e.1.2 + 1)) (e.1.1.1 * seg x e.1.2 e.2) at hθ0
  have hc := hθ.isWeilCharacter₂
  obtain ⟨ρ, sm, -, hρ⟩ := hθ
  have hD : ClassFieldsTheory.D.Eig (fun k : ℕ => (e.1.1.1 * seg x e.1.2 (s + e.2)) (w ^ k)) (ρ w).det := by
    rw [hρ]; exact eigenvalues_character_pow_det ρ w
  have P := LocalCoefficients.wlf.psi
  have D := E.isEps ClassFieldsTheory.deligne41
  refine ⟨(ρ w).det, n * (e.1.2 + 1), by rw [E1]; exact hD, hθ0.one, ?_, ?_⟩
  · simp only [indecomposableEpsilon, if_neg he, mul_one]
    exact D.ne x _ _ _ _ g (P.sd x _ g).1 hc
  · have := LocalLanglandsCorrespondence.psi.eps_psi g g' h w hw hc hD (P.sd x _ g).1 (P.sd x _ g').1
    simp only [indecomposableEpsilon, if_neg he, mul_one]
    exact this

theorem epsPsi_change_addChar (g : GoodPsi x ψ) (g' : GoodPsi x ψ') {a : x.Kˣ} (h : ∀ u, ψ' u = ψ (a * u)) (w : x.W)
    (hw : weilReciprocityMap x w = a) (φ : Par x) (hφ : ∀ e ∈ φ, ¬ IsUnramifiedIrreducible e.1.1) (s : ℂ) :
    ∃ (D : ℂ) (n : ℕ), ClassFieldsTheory.D.Eig (fun k : ℕ => (chP x φ * nrm x.k x.P s) (w ^ k)) D ∧ chP x φ 1 = n ∧
      epsPsi x ψ φ s ≠ 0 ∧ epsPsi x ψ' φ s = D * tRat ψ ψ' ^ n * epsPsi x ψ φ s := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨1, 0, ClassFieldsTheory.D.eig_zero.congr fun k => by simp [chP], by simp [chP], by simp [epsPsi], by simp [epsPsi]⟩
  | cons e φ ih =>
    obtain ⟨D, n, h1, h2, h0, h3⟩ := ih fun e' he' => hφ e' (Multiset.mem_cons_of_mem he')
    obtain ⟨D', n', h1', h2', h0', h3'⟩ := epsI_change_addChar g g' h w hw e (hφ e (Multiset.mem_cons_self _ _)) s
    have c : chP x (e ::ₘ φ) = e.1.1.1 * seg x e.1.2 e.2 + chP x φ := by simp [chP]
    have ep : ∀ ψ0, epsPsi x ψ0 (e ::ₘ φ) s = indecomposableEpsilon x ψ0 e.1 (s + e.2) * epsPsi x ψ0 φ s := fun ψ0 => by
      simp [epsPsi]
    have hE : ClassFieldsTheory.D.Eig (fun k : ℕ => (chP x (e ::ₘ φ) * nrm x.k x.P s) (w ^ k)) (D' * D) :=
      (h1'.add h1).congr fun k => by rw [c]; simp [add_mul]
    refine ⟨D' * D, n' + n, hE, ?_, ?_, ?_⟩
    · rw [c, Pi.add_apply, h2', h2]; push_cast; ring
    · rw [ep]; exact mul_ne_zero h0' h0
    · rw [ep, ep, h3, h3', pow_add]; ring

theorem parameterLFactorInv_eq_one_of_ramified {x : Pt} (φ : Par x) (hφ : ∀ e ∈ φ, ¬ IsUnramifiedIrreducible e.1.1) (s : ℂ) : ParameterLFactorInv φ s = 1 := by
  refine Multiset.prod_eq_one fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hy
  simp only [locOf, if_neg (hφ e he)]

theorem tw_nu {x : Pt} {φ : Par x} (hφ : ∀ e ∈ φ, ¬ IsUnramifiedIrreducible e.1.1) (z : ℂ) : ∀ e ∈ AutomorphicRepresentationsGL.Lc.twP z φ, ¬ IsUnramifiedIrreducible e.1.1 := by
  intro e he
  obtain ⟨e0, h0, rfl⟩ := Multiset.mem_map.1 he
  exact fun u => hφ e0 h0 (AutomorphicRepresentationsGL.Lc.unramified_twistIrr_iff.1 u)

theorem dualP_not_unramified {x : Pt} {φ : Par x} (hφ : ∀ e ∈ φ, ¬ IsUnramifiedIrreducible e.1.1) : ∀ e ∈ dualP φ, ¬ IsUnramifiedIrreducible e.1.1 := by
  intro e he
  obtain ⟨e0, h0, rfl⟩ := Multiset.mem_map.1 he
  intro u
  apply hφ e0 h0
  intro g hg
  have := u g⁻¹ (inv_mem hg)
  simp only [locOf] at this
  rw [mk0_val (isIrr_dual e0.1.1)] at this
  simpa only [inv_inv] using this

theorem epsPsi_twist {x : Pt} (ψ : AddChar x.K Circle) {φ : Par x} (hφ : ∀ e ∈ φ, ¬ IsUnramifiedIrreducible e.1.1) (z s : ℂ) :
    epsPsi x ψ (AutomorphicRepresentationsGL.Lc.twP z φ) s = epsPsi x ψ φ (s + z) := by
  simp only [epsPsi, AutomorphicRepresentationsGL.Lc.twP, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun e he => ?_
  have u' : ¬ IsUnramifiedIrreducible (AutomorphicRepresentationsGL.Lc.tw1 z e).1.1 := fun u => hφ e he (AutomorphicRepresentationsGL.Lc.unramified_twistIrr_iff.1 u)
  simp only [Function.comp, indecomposableEpsilon, if_neg (hφ e he), if_neg u', mul_one]
  congr 1
  show (e.1.1.1 * nrm x.k x.P ((z.im : ℂ) * Complex.I)) * seg x e.1.2 (s + ((e.2 + z.re : ℝ) : ℂ)) =
    e.1.1.1 * seg x e.1.2 (s + z + e.2)
  have e1 : s + ((e.2 + z.re : ℝ) : ℂ) = (s + z.re) + (e.2 : ℂ) := by push_cast; ring
  have hz : nrm x.k x.P (s + z) = nrm x.k x.P (s + z.re) * nrm x.k x.P ((z.im : ℂ) * Complex.I) := by
    rw [← TotallyRealModularity.EllipticConductor.IwahoriHeckeOperator₂.NewVectorTrivialCentralChar.nrm_add']; congr 1; apply Complex.ext <;> simp
  rw [e1, seg_add, seg_add, hz]; ring

theorem epsPsi_par_change_addChar (S : SupercuspidalCorrespondenceExists) {x : Pt} (π : Cusp x.k (Fin 2)) (cc : π.IsCC (Hecke.one x.k)) {ψ ψ' : AddChar x.K Circle}
    (g : GoodPsi x ψ) (g' : GoodPsi x ψ') {a : x.Kˣ} (h : ∀ u, ψ' u = ψ (a * u)) (w : x.W) (hw : weilReciprocityMap x w = a)
    (hφ : ∀ e ∈ Cusp.par x π, ¬ IsUnramifiedIrreducible e.1.1) (s : ℂ) : epsPsi x ψ (Cusp.par x π) s ≠ 0 ∧
      epsPsi x ψ' (Cusp.par x π) s = nrm x.k x.P s w ^ 2 * tRat ψ ψ' ^ 2 * epsPsi x ψ (Cusp.par x π) s := by
  obtain ⟨D, n, h1, h2, h0, h3⟩ := epsPsi_change_addChar g g' h w hw _ hφ s
  obtain ⟨V, e⟩ := LocalCoefficients.Det.ex_wd (n := 2) (Cusp.par x π) ((LocalCoefficients.Det.parOps S 2 x π).2.2.2.2.1)
  obtain ⟨L1, -, -, -, -, L6, -⟩ := LocalCoefficients.locF_holds _ 2 π x.v
  have ct := (LocalCoefficients.wlf.par.chP x _ V).symm.trans (congrArg _ e)
  have d := ((LocalCoefficients.recs S).1 x).cc _ _ _ 2 V.ρ L1.1 (L6 _ cc) V.smooth ct w
  have d1 : (V.ρ w).det = 1 := by rw [d, Hecke.loc_apply]; simp [Hecke.one]
  have c1 : ch V.ρ (1 : G) = 2 := by
    rw [ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]
    show (V.ρ 1).trace = 2
    simp
  have hE := (eigenvalues_character_pow_det V.ρ w).tw (d := 2) (by simpa using c1) (nrm x.k x.P s w)
  rw [d1, one_mul] at hE
  have np : ∀ k : ℕ, nrm x.k x.P s ((w : G) ^ k) = nrm x.k x.P s w ^ k := fun k => by
    simp only [nrm]
    rw [← zpow_natCast, weil_deg_zpow₃ LocalCoefficients.wlf.weil x w.2, ← Complex.cpow_nat_mul]
    congr 1; push_cast; ring
  have hE' : ClassFieldsTheory.D.Eig (fun k : ℕ => (chP x (Cusp.par x π) * nrm x.k x.P s) (w ^ k)) (nrm x.k x.P s w ^ 2) :=
    hE.congr fun k => by rw [Pi.mul_apply, ← ct, np]
  have DD := h1.uniq hE'
  have n2 : n = 2 := by
    have := h2.symm.trans (show chP x (Cusp.par x π) 1 = 2 by rw [← ct]; exact c1)
    exact_mod_cast this
  exact ⟨h0, by rw [h3, DD, n2]⟩

theorem exists_weil_deg_eq_nPsi (x : Pt) : ∃ w : x.W, deg x.k x.P w = nPsi x (psi x) := by
  refine ⟨⟨Phi x.k x.P ^ (-(nPsi x (psi x))), zpow_mem (LocalCoefficients.wlf.weil.phi x).1 _⟩, ?_⟩
  show deg x.k x.P (Phi x.k x.P ^ (-(nPsi x (psi x)))) = _
  rw [weil_deg_zpow₃ LocalCoefficients.wlf.weil x (LocalCoefficients.wlf.weil.phi x).1, (LocalCoefficients.wlf.weil.phi x).2.1]; ring

theorem mulShift_psi_conductor_integers (x : Pt) (w : x.W) (hw : deg x.k x.P w = nPsi x (psi x)) :
    (∀ y : x.K, Valued.v y ≤ 1 → (psi x).mulShift (weilReciprocityMap x w : x.K) y = 1) ∧
    ∀ t : x.K, Valued.v t = WithZero.exp (1 : ℤ) → ∃ b : x.K, Valued.v b ≤ 1 ∧
      (psi x).mulShift (weilReciprocityMap x w : x.K) (t * b) ≠ 1 := by
  have P := LocalCoefficients.wlf.psi
  have g := (P.std x).2
  have hv := LocalCoefficients.wlf.rc.val x w
  rw [hw] at hv
  constructor
  · intro y hy
    rw [AddChar.mulShift_apply]
    refine (P.additiveCharacterLevel _ _ g _).2 le_rfl _ ?_
    rw [map_mul, hv]
    calc _ ≤ WithZero.exp (nPsi x (psi x)) * 1 := by gcongr
      _ = _ := mul_one _
  · intro t ht
    by_contra hc
    push Not at hc
    have ha0 : (weilReciprocityMap x w : x.K) ≠ 0 := Units.ne_zero _
    have ht0 : t ≠ 0 := by
      rintro rfl; rw [map_zero] at ht; exact WithZero.zero_ne_coe ht
    have := (P.additiveCharacterLevel _ _ g (nPsi x (psi x) + 1)).1 fun y hy => by
      have h1 := hc (y / ((weilReciprocityMap x w : x.K) * t)) (by
        rw [map_div₀, map_mul, hv, ht, ← WithZero.exp_add]
        exact div_le_one_of_le₀ hy zero_le')
      rwa [AddChar.mulShift_apply, show (weilReciprocityMap x w : x.K) * (t * (y / ((weilReciprocityMap x w : x.K) * t))) = y by
        field_simp] at h1
    omega

theorem hasUnitConductor_mulShift_psi {k : Fld} [NumberField k] (v : Pl k) (w : (ptV k v).W)
    (hw : deg (ptV k v).k (ptV k v).P w = nPsi (ptV k v) (psi (ptV k v))) :
    TotallyRealModularity.CasselmanNewVector₂.HasUnitConductor (v := v) ((psi (ptV k v)).mulShift (weilReciprocityMap (ptV k v) w : (ptV k v).K)) :=
  mulShift_psi_conductor_integers (ptV k v) w hw
end TotallyRealModularity.CasselmanNewVector₂.NewVectorSegmentConductor
end
end
