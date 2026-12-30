import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.GaloisForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.GenericPoint
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.Unimodular
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.UnramifiedClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.Symbol
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.WideTori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Separation
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.FixedPrimes
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
namespace ArtinSoluble.L.Rep.Patch
open Lines Polynomial IsLocalRing Matrix Density
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ A A' R R' k : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R] [CommRing R']
  {S : Lev D.K} [CommRing A] [CA.IsCNL A] [Algebra A R] [CommRing A'] [CA.IsCNL A'] [Algebra A' R'] [IsLocalRing R] [IsLocalRing R']
  [Field k] [Algebra A k]

variable (S) in
structure Hyp (θ : Sys D Λ) (ρ : Det D.GK (ZMod p) Λ) (γ : D.GK) : Prop where
  good : D.IsGoodModulus S.S
  ne : (S.S \ D.pR).Nonempty
  isDet : IsDet ρ θ.H
  pivot : Fix.IsPivot D.B D.toR ρ γ
  branch : D.branch Λ θ.b γ = 1

structure Tied (θ : Sys D Λ) (ρ : Det D.GK (ZMod p) Λ) (γ : D.GK) (A : Type) [CommRing A] [Algebra A R] (x : 𝔸 D.B Λ S →+* R)
    (r : MatRep D.GK (ZMod p) R) (l : ZMod p → R) (e : Fin (2 * half D.K (ZMod p)) → Chain D.K R (ZMod p))
    (v : (Fin (half D.K (ZMod p)) ↪o Fin (2 * half D.K (ZMod p))) → R) : Prop extends Hyp S θ ρ γ where
  through : chi x γ = 1
  det : ρ.map (x.comp (algebraMap Λ _)) = .of r
  irr : (Det.of r).Irreducible
  rep : r.IsRep A D.pR
  line : IsLineMat 1 (r γ) l 0 0
  twRep : (tw x θ.b r).IsRep A S.S
  hasNoResidualInvariantsAboveP₂ : HasNoResidualInvariantsAboveP (K := D.K) A (tw x θ.b r)
  indep : Indep (K := D.K) A (tw x θ.b r) e
  kurihara₂ : ∀ (n : ℕ) (Q : Fin n → Marked p), InCoset (K := D.K) S.S Q (ramificationClassKer S) γ →
    ∃ (M : LModel (K := D.K) A (tw x θ.b r) S.S Q) (u : R), IsUnit u ∧ θ.IsKurihara₂ x Q (u • M.delta (fun _ => l) e v)

variable {θ : Sys D Λ} {ρ : Det D.GK (ZMod p) Λ} {γ g : D.GK} {x : 𝔸 D.B Λ S →+* R} {r : MatRep D.GK (ZMod p) R} {l : ZMod p → R}
  {e : Fin (2 * half D.K (ZMod p)) → Chain D.K R (ZMod p)} {v : (Fin (half D.K (ZMod p)) ↪o Fin (2 * half D.K (ZMod p))) → R}
  {n : ℕ} {Q : Fin n → Marked p} {z : Place p}

omit [IsLocalRing R] in
theorem tw_apply (b g) : tw x b r g = ((D.branch R b g : R) * x (univ D.B Λ S g)) • r g := rfl

omit [IsLocalRing R] [IsLocalRing R'] in
theorem tw_map (b) (f : R →+* R') : tw (f.comp x) b (r.map f) = (tw x b r).map f := by
  ext g i j
  simp only [MatRep.map_apply, tw_apply, Matrix.smul_apply, map_apply, smul_eq_mul, f.map_mul, D.map_branch]; rfl

theorem Hyp.tame (h : Hyp S θ ρ γ) : Tame D.K S.S :=
  ⟨ArtinSoluble.R.Nine.odd D.toR, ArtinSoluble.R.Nine.complex D.toR, S.level, h.ne.mono (Set.diff_subset_diff_right Set.subset_union_left)⟩

theorem branch_inertia {R : Type} [CommRing R] (b) (h : ↑g ∈ z.I) : D.branch R b g = 1 :=
  ArtinSoluble.R.Main.branch_eq_one D.toR b (D.K1_le_Kω (D.K1_unram z ⟨h, D.K_le_F g.2⟩))

theorem cyclotomic_eq_one_of_mem_ramificationClassKer (h : g ∈ ramificationClassKer S) : eps p g = 1 :=
  (ramKer_le_iff (L := epsKer p) D.isGoodModulus_basePlaces.stable (isClosed_singleton.preimage (eps p).continuous)).mpr
    (fun _ hw _ hx => Place.eps_eq_one_of_mem_I (fun h => hw (.inl h)) hx.1) h.1

theorem normal_ramificationClassKer : (ramificationClassKer S).Normal := by unfold ramificationClassKer; infer_instance

theorem central {τ : D.GK} (hz : z ∉ D.pR) (hτ : ↑τ ∈ z.I) (g : D.GK) : τ * g * τ⁻¹ * g⁻¹ ∈ ramificationClassKer S := by
  have h : ↑τ ∈ ramKer D.K D.pR := I_le_ramKer _ hz ⟨hτ, τ.2⟩
  exact ⟨Subgroup.mem_subgroupOf.2 (by simpa [mul_assoc] using mul_mem h (conj_mem_ramKer g.2 (inv_mem h))), by simp⟩

theorem Hyp.deepCoset (h : Hyp S θ ρ γ) : IsDeepCoset S.S (ramificationClassKer S) γ :=
  ⟨fun x hx => ⟨ramKer_mono le_rfl (Set.union_subset S.level.pPlaces_subset h.good.R_subset) hx,
    (cl_coe x).symm.trans (cl_eq_one_of_mem_ramKer hx)⟩, fun _ => cyclotomic_eq_one_of_mem_ramificationClassKer, h.pivot.eps⟩

theorem tw_triv (rep : r.IsRep A D.pR) (h : g ∈ ramificationClassKer S) : tw x θ.b r g = 1 := by
  have a : univ D.B Λ S g = 1 := by
    change (S.edge D.B).univ Λ (Torus.ofCl _ _ (toCl _ _ _)) = 1
    rw [show toCl _ _ g = 1 from h.2, map_one, map_one]
  have b : ↑g ∈ D.Kω := (ramKer_le_iff (L := D.Kω.toSubgroup) D.isGoodModulus_basePlaces.stable D.Kω.isClosed).mpr
    (fun w _ _ hx => D.K1_le_Kω (D.K1_unram w ⟨hx.1, D.K_le_F hx.2⟩)) h.1
  rw [tw_apply, a, ArtinSoluble.R.Main.branch_eq_one D.toR _ b, rep.ramKer D.isGoodModulus_basePlaces.stable h.1, Units.val_one, Units.val_one, x.map_one,
    one_mul, one_smul]

theorem tw_coset (rep : r.IsRep A D.pR) (h : γ⁻¹ * g ∈ ramificationClassKer S) : tw x θ.b r g = tw x θ.b r γ := by
  rw [← mul_inv_cancel_left γ g, map_mul, tw_triv rep h, mul_one]

theorem Hyp.line_γ (t : Hyp S θ ρ γ) (hx : chi x γ = 1) (line : IsLineMat 1 (r γ) l 0 0) : IsLineMat 1 (tw x θ.b r γ) l 0 0 := by
  rw [tw_apply, ← D.map_branch (x.comp (algebraMap Λ _)), t.branch, show x _ = 1 from congrArg Units.val hx, Units.val_one, map_one,
    one_mul, one_smul]
  exact line

theorem Hyp.lines (t : Hyp S θ ρ γ) (hx : chi x γ = 1) (rep : r.IsRep A D.pR) (line : IsLineMat 1 (r γ) l 0 0)
    (hQ : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) (i) : IsLineMat 1 (tw x θ.b r (inK D.K (Q i).φ)) l 0 0 :=
  by rw [tw_coset rep (hQ.frob i)]; exact t.line_γ hx line

namespace Tied
section
variable (t : Tied θ ρ γ A x r l e v)
include t

theorem map (j : A →+* A') [IsLocalHom j] (f : R →+* R') (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) :
    Tied θ ρ γ A' (f.comp x) (r.map f) (f ∘ l) (Chain.map f ∘ e) (f ∘ v) := by
  refine ⟨t.toHyp, Units.ext ((congrArg (f ∘ Units.val) t.through).trans f.map_one), ?_, ?_, (rep_map (K := D.K) t.rep j f hf).1,
    by simpa using t.line.map f, ?_, ?_, ?_, fun n Q hQ => ?_⟩
  · rw [RingHom.comp_assoc, ← Det.map_map, t.det, Det.map_of]; rfl
  · have := t.irr.map f; rwa [Det.map_of] at this
  all_goals rw [tw_map]
  · exact (rep_map (K := D.K) t.twRep j f hf).1
  · exact hasNoResidualInvariantsAboveP_map t.twRep j f hf t.hasNoResidualInvariantsAboveP₂
  · exact t.indep.map j f hf
  obtain ⟨M, u, hu, h⟩ := t.kurihara₂ n Q hQ
  obtain ⟨M', e⟩ := exists_delta_map t.twRep j f hf S.level M
  refine ⟨M', f u, hu.map f, ?_⟩
  rw [e]; convert h.map f using 1; ext; simp

theorem triv (h : g ∈ ramificationClassKer S) : tw x θ.b r g = 1 := tw_triv t.rep h
theorem coset (h : γ⁻¹ * g ∈ ramificationClassKer S) : tw x θ.b r g = tw x θ.b r γ := tw_coset t.rep h
theorem twLine : IsLineMat 1 (tw x θ.b r γ) l 0 0 := t.line_γ t.through t.line
theorem lines (hQ : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) (i) : IsLineMat 1 (tw x θ.b r (inK D.K (Q i).φ)) l 0 0 :=
  t.toHyp.lines t.through t.rep t.line hQ i

theorem thru (hQ : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ) : θ.Through x Q :=
  (hQ.areLines t.good t.through t.branch t.pivot.good t.pivot.ell
    (fun i => by rw [hQ.H_eq t.good t.isDet t.pivot, t.pivot.root]) t.rep t.line).toThrough t.good

theorem exists_poly (g) : ∃ P : Λ[X], P.coeff 0 = 1 ∧ (1 - tw x θ.b r g).det = x (at' D.B S g P) := by
  refine ⟨(ρ.poly g).comp (C (D.branch Λ θ.b g : Λ) * X), by rw [comp_C_mul_X_coeff, ρ.coeff_zero]; simp, ?_⟩
  rw [apply_at, eval₂_comp, ← eval_map, ← Det.map_poly, t.det, eval₂_mul, eval₂_C, eval₂_X, D.map_branch]
  exact (Amitsur.eval₂_charpolyRev (r g) (.id R) _).symm
end

section
variable {x : 𝔸 D.B Λ S →+* k} {r : MatRep D.GK (ZMod p) k} {l : ZMod p → k} {e : Fin (2 * half D.K (ZMod p)) → Chain D.K k (ZMod p)}
  {v : (Fin (half D.K (ZMod p)) ↪o Fin (2 * half D.K (ZMod p))) → k} (t : Tied θ ρ γ A x r l e v)
include t

theorem inv (h : z ∉ pPlaces p → Gen (RingHom.ker x) z) : localInv (tw x θ.b r).lin z = ⊥ ∧ localInv ((tw x θ.b r).tate A).lin z = ⊥ := by
  by_cases hz : z ∈ pPlaces p
  · obtain ⟨a, b⟩ := t.hasNoResidualInvariantsAboveP₂ z hz
    rw [MatRep.tate_base] at b
    exact ⟨inv_map a (.id k), inv_map b (.id k)⟩
  obtain ⟨g, hg, h⟩ := h hz
  obtain ⟨P, hP, e⟩ := t.exists_poly g
  have fix : g • z = z := Place.mem_D.1 (z.I_le_D hg)
  refine ⟨ArtinSoluble.R.Nine.localInv_eq_bot fix (e ▸ h P hP), ArtinSoluble.R.Nine.localInv_eq_bot (g := g⁻¹) (inv_smul_eq_iff.2 fix.symm) ?_⟩
  rw [MatRep.tate_apply, inv_inv, epsChar_eq_one (Place.eps_eq_one_of_mem_I hz (inv_mem hg)), Units.val_one, one_smul, ← det_transpose,
    transpose_sub, transpose_one, transpose_transpose, e]
  exact h P hP

theorem spans : Submodule.span k (Set.range (tw x θ.b r)) = ⊤ :=
  ArtinSoluble.R.Nine.span_of_smul (.refl k _) t.irr.span_eq_top fun g => ⟨g, _, ((D.branch k θ.b * chi x) g).ne_zero, rfl⟩

theorem scalar (hz : z ∉ D.pR) (h : Gen (RingHom.ker x) z) : ∃ τ : D.GK, (∀ g, τ * g * τ⁻¹ * g⁻¹ ∈ ramificationClassKer S) ∧
    (∀ g, τ⁻¹ * g * τ⁻¹⁻¹ * g⁻¹ ∈ ramificationClassKer S) ∧ eps p τ = 1 ∧ ∃ a : k, tw x θ.b r τ = a • 1 ∧ ¬ IsOfFinOrder a := by
  obtain ⟨τ, hτ, h⟩ := h
  refine ⟨τ, central hz hτ, central hz (inv_mem hτ), Place.eps_eq_one_of_mem_I (fun h => hz (.inl h)) hτ, x (univ D.B Λ S τ), ?_, fun o => ?_⟩
  · rw [tw_apply, branch_inertia _ hτ, t.rep.unr _ ⟨z, hz, hτ⟩, Units.val_one, one_mul]
  obtain ⟨n, hn, e⟩ := o.exists_pow_eq_one
  exact h (1 - X ^ n) (by simp [hn.ne]) (by rw [RingHom.mem_ker, apply_at, eval₂_sub, eval₂_one, eval₂_X_pow, e, sub_self])

theorem adapted (h : ∀ z ∈ S.S \ pPlaces p, Gen (RingHom.ker x) z) : ∃ τ, Adapted (K := D.K) A (tw x θ.b r) S.S (ramificationClassKer S) γ τ l := by
  obtain ⟨z, hz⟩ := t.ne
  obtain ⟨τ, c, -, s⟩ := t.scalar hz.2 (h z ⟨hz.1, fun a => hz.2 (.inl a)⟩)
  exact ⟨τ, ⟨t.tame.odd, t.tame.complex, S.level, t.tame.tame, t.twRep, t.spans, fun w hw => t.inv fun a => h w ⟨hw, a⟩⟩, normal_ramificationClassKer,
    ((isClosed_ramKer ..).preimage continuous_subtype_val).inter (isClosed_singleton.preimage (toCl D.K.toSubgroup S.S).continuous),
    fun g ⟨w, hw, hg⟩ => t.deepCoset.ramKer_le g (I_le_ramKer _ hw ⟨hg, g.2⟩), fun g hg => ⟨t.triv hg, cyclotomic_eq_one_of_mem_ramificationClassKer hg⟩, c, s,
    t.pivot.eps, t.twLine⟩

theorem sees (hz : z ∉ D.pR) (h : Gen (RingHom.ker x) z) :
    (tw x θ.b r).SeesPairs A S.S {q | q.w.D ≤ D.K ∧ γ⁻¹ * inK D.K.toSubgroup q.φ ∈ ramificationClassKer S} l := by
  obtain ⟨τ, c, c', ε, a, ha, o⟩ := t.scalar hz h
  have sah {V : MatRep D.GK (ZMod p) k} {τ} (c : ∀ g, τ * g * τ⁻¹ * g⁻¹ ∈ ramificationClassKer S) (hs : Submodule.span k (Set.range V) = ⊤)
      (hH : ∀ g ∈ ramificationClassKer S, V g = 1) (hz : V τ = a • 1) : SahLemmaHypotheses V.lin (ramificationClassKer S) := by
    have e : ∀ g, V.lin g = toLin' (V g) := fun _ => rfl
    refine ⟨normal_ramificationClassKer, fun g hg => by rw [e, hH g hg, toLin'_one]; rfl,
      ArtinSoluble.R.Nine.span_of_smul toLin' hs fun g => ⟨g, 1, one_ne_zero, by rw [e, one_smul]⟩, τ, c, ?_⟩
    have := (sub_ne_zero.mpr fun h : a = 1 => o (h ▸ .one)).isUnit.map (algebraMap k (Module.End k (ZMod p → k)))
    rw [map_sub, map_one] at this
    rw [e, hz, map_smul, toLin'_one]; exact this
  exact seesPairs (K := D.K) t.tame.odd t.twRep t.deepCoset (sah c t.spans (fun _ => t.triv) ha)
    (sah c' (ArtinSoluble.R.Nine.span_of_smul (transposeLinearEquiv _ _ k k) t.spans
      fun g => ⟨g⁻¹, _, (epsChar _ A k g⁻¹).ne_zero, by rw [MatRep.tate_apply, inv_inv]; rfl⟩)
      (fun g hg => by simp [MatRep.tate_apply, t.triv (inv_mem hg), epsChar_eq_one (cyclotomic_eq_one_of_mem_ramificationClassKer hg)])
      (by simp [MatRep.tate_apply, ha, epsChar_eq_one ε])) (fun _ => t.coset) t.twLine
end

theorem exists_isUnit (t : Tied θ ρ γ A x r l e v) {k : Type} [Field k] (f : R →+* k) (gen : ∀ z ∈ S.S \ pPlaces p, Gen (RingHom.ker (f.comp x)) z)
    {V : MatRep D.GK (ZMod p) R} (tr : ∀ g, (V g).trace = (r g).trace) {c} (hc : Indep (K := D.K) A (tw x θ.b V) c)
    (h : ∀ (n : ℕ) (Q : Fin n → Marked p) (ℓ : Fin n → ZMod p → R), θ.Through x Q → (∀ i, IsLineMat 1 (tw x θ.b V (inK D.K (Q i).φ)) (ℓ i) 0 0) →
      ∀ M : LModel (K := D.K) A (tw x θ.b V) S.S Q, ∃ u : Rˣ, θ.IsKurihara₂ x Q (u • M.num Q ℓ c)) : ∃ I, IsUnit (v I) := by
  let _ := (f.comp (algebraMap A R)).toAlgebra
  have t' := t.map (.id A) f fun _ => rfl
  obtain ⟨τ, ad⟩ := t'.adapted gen
  obtain ⟨n, Q, hQ, -, sep⟩ := ad.exists_separates S.level.toIsPrimeSet
  obtain ⟨M, u, -, hM⟩ := t.kurihara₂ n Q hQ
  obtain ⟨P, hP, cj⟩ := t.irr.conj tr
  obtain ⟨P', hP⟩ := hP.exists_left_inv
  replace cj (g) : tw x θ.b V g * P = P * tw x θ.b r g := by rw [tw_apply, tw_apply, smul_mul_assoc, mul_smul_comm, cj]
  obtain ⟨N, hN⟩ := exists_num_conj hP cj M
  obtain ⟨u', hu⟩ := h n Q (fun _ => l ᵥ* P') (t.thru hQ) (fun i => by
    have := (t.lines hQ i).conj hP
    rwa [← cj, mul_one, mul_assoc, mul_eq_one_comm.1 hP, mul_one] at this) N
  obtain ⟨e', v', he', ⟨I, hI⟩, hv⟩ := exists_unimod t.tame t.twRep t.hasNoResidualInvariantsAboveP₂ (indep_conj hP cj hc) M fun _ => l
  choose m _ hm using fun J : Fin _ ↪o _ => (he'.forms_eq t.tame t.twRep t.hasNoResidualInvariantsAboveP₂ hQ.toIsNew (t.lines hQ) M).1.le
    (show M.num Q (fun _ => l) (e ∘ J) ∈ _ from ⟨M, _, fun _ => Vec.indep_mem t.indep _, rfl⟩)
  have hv₁ : M.delta (fun _ => l) e v = M.delta (fun _ => l) e' (∑ J, v J • m J) := by simp only [map_sum, map_smul, hm]; rfl
  suffices IsUnit ((∑ J, v J • m J) I) by
    rw [Finset.sum_apply] at this
    exact (exists_of_isUnit_sum this).imp fun _ h => isUnit_of_mul_isUnit_left h.2
  generalize ∑ J, v J • m J = v at hv₁
  have eq := (t.thru hQ).unique hM hu
  rw [hN, hv, hv₁, Units.smul_def, ← map_smul, ← map_smul] at eq
  obtain ⟨M', hM'⟩ := exists_delta_map t.twRep (.id A) f (fun _ => rfl) S.level M
  rw [tw_map] at sep
  have inj : Function.Injective (M'.delta (fun _ => f ∘ l) (Chain.map f ∘ e')) :=
    (sep M' _ (he'.map (.id A) f fun _ => rfl)).fintypeLinearCombination_injective
  have := congrFun (@inj (f ∘ (u • v)) (f ∘ (u'.1 • v')) (by rw [hM', hM', eq])) I
  refine isUnit_of_mul_isUnit_right (x := u) ((isUnit_or_isUnit_of_isUnit_add (b := u' * v' I - u * v I) ?_).resolve_right fun a => ?_)
  · simpa using hI
  · exact (a.map f).ne_zero (by rw [map_sub, sub_eq_zero]; exact this.symm)

theorem exists_dvd [IsNoetherianRing R] {a} (t : Tied θ ρ γ A x r l e (plucker₂ a)) (ha : ∃ I, IsUnit (plucker₂ a I)) {w} {τ φ : D.GK}
    (hw : Marked.IsDeep ⟨w, τ, φ⟩ D.K) (hR : w ∈ D.R) (gen : ∀ z ∈ (S.S \ pPlaces p) \ w.prime D.K, Gen ((maximalIdeal R).comap x) z)
    (hτ : ∃ N, (tw x θ.b r τ - 1) * N * (tw x θ.b r τ - 1) = tw x θ.b r τ - 1) :
    ∃ (n : ℕ) (Q : Fin n → Marked p) (d : _), θ.Through x Q ∧ θ.IsKurihara₂ x Q d ∧
      ∀ N N', d .univ ∣ (N * (tw x θ.b r τ - 1) + N' * (tw x θ.b r φ - 1)).det := by
  have t' := t.map (.id A) (residue R) fun _ => rfl
  have gen' : ∀ z ∈ (S.S \ pPlaces p) \ w.prime D.K, Gen (RingHom.ker ((residue R).comp x)) z := by rwa [← RingHom.comap_ker, ker_residue]
  obtain ⟨z, hz⟩ := t.ne
  have hz₁ : z ∈ (S.S \ pPlaces p) \ w.prime D.K :=
    ⟨⟨hz.1, fun h => hz.2 (.inl h)⟩, fun h => hz.2 (System.prime_subset D.isGoodModulus_basePlaces.stable (.inr hR) h)⟩
  obtain ⟨n, Q, h𝒞, new, kill⟩ := exists_kill (K := D.K) (t'.sees hz.2 (gen' z hz₁)) (ArtinSoluble.R.Main.side_le D.toR false) t.tame t'.twRep t'.hasNoResidualInvariantsAboveP₂ hw
    (fun x hx => (D.mem_Kω.mp (D.K1_le_Kω (D.K1_fixed x (hw.moving.toAbsoluteGalois_eq_one_of_mem_inertia hx)))).1) (t.good.R_subset hR)
    (fun v hv => t'.inv fun h => gen' v ⟨⟨hv.1, h⟩, hv.2⟩) t'.indep (a := a.map (residue R))
    (ha.elim fun I hI h => (hI.map (residue R)).ne_zero ((RingHom.map_det _ _).trans (congrFun h I)))
  have hQ : InCoset (K := D.K) S.S Q (ramificationClassKer S) γ := ⟨new, fun i => (h𝒞 i).1, fun i => (h𝒞 i).2⟩
  obtain ⟨M, u, hu, hM⟩ := t.kurihara₂ n Q hQ
  refine ⟨n, Q, _, t.thru hQ, hM, fun N N' => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, hu.mul_left_dvd, delta_pluckerVector_eq_num, Point.num_eq]
  have fτ : τ • w = w := Place.mem_D.1 (w.I_le_D hw.isTau.1.1)
  have : IsLocalHom (algebraMap R (ResidueField R)) := inferInstanceAs (IsLocalHom (residue R))
  refine det_dvd (K := D.K) (Z := S.S \ pPlaces p) (k := ResidueField R) hz₁ (fun z hz => ?_) hτ ?_
    (fun g w hw => ⟨S.level.stable g g.2 w hw.1, fun h => hw.2 (Place.smul_mem_pPlaces.1 h)⟩) Set.diff_subset
    ⟨t.good.R_subset hR, hw.moving.not_mem_pPlaces⟩ fτ
    (fun z hz => or_iff_not_imp_right.2 fun h => ⟨hz, fun ⟨g, hg, e⟩ => h ⟨⟨g, hg⟩, e⟩⟩)
    (fun i => Point.mem_closed'.1 (Point.rows_closed t.twRep new (t.lines hQ)
      (fun k => sum_mem fun i _ => Submodule.smul_mem _ _ (Point.mem_cycles_of_indep t.indep i)) _ i))
    (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨τ, fτ, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨φ, Place.mem_D.1 hw.isFrob.mem_D, rfl⟩))) M
  · obtain ⟨g, hg, h⟩ := gen z hz
    obtain ⟨P, hP, e⟩ := t.exists_poly g
    exact ⟨g, Place.mem_D.1 (z.I_le_D hg), IsUnit.sub_iff.1 ((isUnit_iff_isUnit_det _).2 (e ▸ not_not.1 (h P hP)))⟩
  rw [show (tw x θ.b r).base (ResidueField R) = _ from (tw_map θ.b (residue R)).symm]
  have rep := t'.twRep
  have lines := t'.lines hQ
  have indep := t'.indep
  generalize tw ((residue R).comp x) θ.b (r.map (residue R)) = W at kill rep lines indep
  rintro h hh ⟨y, hy⟩ hc
  refine Bundle.mem_range_iff.1 ((Submodule.sub_mem_iff_left _ (LinearMap.mem_range_self _ y)).1 (kill _ (Submodule.sub_mem _ hh
    ((rep.mono Set.subset_union_left).range_cobd_le _ ⟨y, rfl⟩)) (by rw [inK_coe]; exact sub_eq_zero.2 hy) (fun i => ?_) (funext fun k => ?_)))
  · have : (residue R ∘ l) ⬝ᵥ h (inK D.K (Q i).φ) = 0 := by simpa [Point.rows, dotProduct, Algebra.smul_def] using hc (.inr i)
    simp [this, dotProduct_mulVec, (lines i).vecMul_φ]
  simp only [← Point.ev_apply, map_sub, Point.mem_closed.1 (Point.cycles_le_closed (Point.mem_cycles_of_indep indep _)), sub_zero]
  refine .trans ?_ (hc (.inl k))
  rw [Point.rows, Sum.elim_inl, ← Finsupp.sum_finset_sum_index (by simp) (by simp [add_smul, Finset.sum_add_distrib])]
  rw [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Point.ev_apply, Chain.map, Finsupp.sum_mapRange_index, Finsupp.sum_smul_index', Finsupp.mul_sum, dotProduct, Finset.mul_sum,
    Algebra.smul_def (A := ResidueField R), mul_assoc]

end Tied
end ArtinSoluble.L.Rep.Patch
