import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Fields
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.Moving
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.LinePassage
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.EulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Congruences
namespace ArtinSoluble.G
open R Iwasawa
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι : Type} {χ χ' η : C.UnitValuedFunctions} {w : ι → Place p}
  {c : ι → ι} {v : Place p}
namespace Calc
open Polynomial in
theorem exists_roots (Y : Ctx D) {H : Y.O[X]} (h0 : H.coeff 0 = 1) (hd : H.natDegree ≤ p) :
    ∃ α : ZMod p → Y.O, H = ∏ i, (1 - Polynomial.C (α i) * X) := by
  have c : (H.reflect p).coeff p = 1 := by simpa using h0
  have le : (H.reflect p).natDegree ≤ p := natDegree_reflect_le.trans (max_le le_rfl hd)
  have m := monic_of_natDegree_le_of_coeff_eq_one _ le c
  have d := natDegree_eq_of_le_of_coeff_ne_zero le (c ▸ one_ne_zero)
  have e : H = (H.reflect p).reverse := by rw [reverse, d, reflect_reflect]
  generalize H.reflect p = P at m d e
  have s : P.Splits := Splits.of_splits_map_of_injective Y.inc_injective (IsAlgClosed.splits _) fun a ha =>
    IsIntegrallyClosed.isIntegral_iff.1 ⟨P, m, by rw [← eval_map]; exact isRoot_of_mem_roots ha⟩
  classical
  have k : ZMod p ≃ P.roots := Fintype.equivOfCardEq (by simp [← s.natDegree_eq_card_roots, d])
  have : P = ∏ i, (X - Polynomial.C (k i : Y.O)) := by
    exact (s.eq_prod_roots_of_monic m).trans ((k.prod_comp fun a => X - Polynomial.C (a : Y.O)).trans
      (congrArg Multiset.prod (Multiset.map_univ P.roots fun a => X - Polynomial.C a))).symm
  let r : Y.O[X] →* Y.O[X] := ⟨⟨reverse, by simp [reverse]⟩, reverse_mul_of_domain⟩
  exact ⟨fun i => k i, e.trans ((congrArg r this).trans ((map_prod r _ _).trans (Finset.prod_congr rfl fun i _ => by simp [r, reverse])))⟩

variable {b : Bool} {S : Set (Place p)} {f : Iwasawa C.X.Λ (Cl L.toSubgroup S) →ₐ[C.X.Λ] C.O} {φ : 𝔾 p}
theorem subset_of_isPoint (h : C.IsPoint L b S χ f) : D.pR ⊆ S := Set.union_subset h.level.2 h.R_subset
theorem line_notMem (h : Line D v) : v ∉ D.pR := fun k => k.elim h.deep.1.not_mem_pPlaces h.notMem
theorem isChar' (h : C.IsPoint L b S χ f) : C.IsChar' L χ := by
  cases b
  exacts [.inl ⟨S, f, h⟩, .inr ⟨h.branch rfl, S, f, h.1, h.2, nofun, h.small, h.eq⟩]
theorem unr (h : C.IsPoint L b S χ f) (hv : v ∉ S) : C.Unr L χ v := fun g a k => by
  have := (h.eq g k).symm
  rw [cl_eq_one_of_mem_I hv a, map_one, map_one] at this
  cases b
  · exact Units.ext this
  · simpa [Char.om_eq_one_of_mem (D.K1_le_Kω (D.K1_unram v ⟨a, D.K_le_F ((h.branch rfl).le k)⟩))] using this
theorem normRel (h : C.IsPoint L b S χ f) (hL : Reached D L) (e) : (C.I.sys e b L hL.le_K).NormRel S := by
  refine .mono ?_ h.level (subset_of_isPoint h)
  cases b
  · exact C.I.normRel e L _ hL
  obtain rfl := h.branch rfl
  simp only [Measures.sys, C.I.Θ_K, C.I.H_K]; exact C.I.laws.Z1 e true
theorem sys_H (hL : L ≤ D.K) (hv : v ∉ pPlaces p) (hφ : v.IsFrob L φ) (e b) :
    (C.I.sys e b L hL).H v = D.eulerPoly b ⟨φ, hL hφ.1⟩ (C.I.H L v) :=
  D.eulerPoly_congr hv (D.isFrob_someFrob L hL v) hφ _ _
theorem roots (hL : Reached D L) (hv : v ∉ D.pR) {α : ZMod p → C.O} (h : (C.X.H v).map (algebraMap C.X.Λ C.O) = ∏ i, (1 - Polynomial.C (α i) * .X)) :
    (C.I.H L v).map (algebraMap C.X.Λ C.O) = ∏ i, (1 - Polynomial.C (α i ^ (v.resDeg L / v.resDeg D.K)) * .X) := by
  apply Polynomial.map_injective _ C.inc_injective
  rw [Polynomial.map_map, C.I.roots L hL v hv C.Ω (C.inc.comp (algebraMap _ _)) (fun i => C.inc (α i)) (C.inc_injective.comp C.injective)
    (by rw [← Polynomial.map_map, h]; simp [Polynomial.map_prod])]
  simp [Polynomial.map_prod]
theorem exists_roots' (C : Ctx D) (hv : v ∉ D.pR) : ∃ α : ZMod p → C.O, (C.X.H v).map (algebraMap C.X.Λ C.O) = ∏ i, (1 - Polynomial.C (α i) * .X) :=
  exists_roots C (by simp [C.I.laws.H_coeff_zero v hv]) (Polynomial.natDegree_map_le.trans (C.I.laws.H_natDegree v hv))
theorem branch_mul (h : C.IsPoint L b S χ f) (g : D.GK) (hg : g.1 ∈ L) :
    algebraMap _ C.O (D.branch C.X.Λ b g).1 * f (of _ (cl L S g)) = χ g := by
  rw [h.eq g hg]
  cases b
  · simp [Setting.branch]
  · rcases Int.units_eq_one_or (D.ω g) with e | e <;> simp [Setting.branch, Setting.ωK, Ctx.om, e]

theorem poly (h : C.IsPoint L b S χ f) (hL : Reached D L) (hv : v ∉ D.pR) (hφ : v.IsFrob L φ) {α : ZMod p → C.O}
    (hα : (C.X.H v).map (algebraMap C.X.Λ C.O) = ∏ i, (1 - Polynomial.C (α i) * .X)) (e) :
    ∃ (β : ZMod p → C.O) (s : C.O), ((C.I.sys e b L hL.le_K).H v).map (algebraMap C.X.Λ C.O) = ∏ i, (1 - Polynomial.C (β i) * .X) ∧
      (∀ i, β i * f (of _ (cl L S φ)) = s * (α i ^ (v.resDeg L / v.resDeg D.K) * χ φ)) ∧ C.red s = 1 ∧ (eps p φ = 1 → s = 1) := by
  let g : D.GK := ⟨φ, hL.le_K hφ.1⟩
  let s := algebraMap _ C.O (algebraMap ℤ_[p] C.X.Λ (D.sqrtEps g))
  refine ⟨fun i => α i ^ (v.resDeg L / v.resDeg D.K) * (s * algebraMap _ C.O (D.branch C.X.Λ b g).1), s, ?_, fun i => ?_, ?_, fun e => ?_⟩
  · rw [sys_H _ (fun k => hv (.inl k)) hφ, Setting.eulerPoly, Polynomial.map_comp, roots hL hv hα, Polynomial.prod_comp]
    rw [Polynomial.map_mul, Polynomial.map_C]; simp [s, g, mul_assoc]
  · rw [← branch_mul h g hφ.1]; ring
  · obtain ⟨k, e⟩ : (p : ℤ_[p]) ∣ D.sqrtEps g - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [D.sqrtEps_spec.2.1 g]
    simp [s, eq_add_of_sub_eq e]
  · simp [s, D.sqrtEps_eq_one (g := g) e]

theorem apply_aeval (x) (P : Polynomial C.X.Λ) : f (Polynomial.aeval x P) = (P.map (algebraMap C.X.Λ C.O)).eval (f x) := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply]

theorem isUnit_euler (h : C.IsPoint L b S χ f) (hL : Reached D L) (hv : v ∉ S) (hφ : v.IsFrob L φ)
    (m : ∀ j, Char.wt χ j (φ ^ (2 * p)) ≠ 1) (e) : IsUnit (f ((C.I.sys e b L hL.le_K).euler S v φ)) := by
  have nR : v ∉ D.pR := fun k => hv (subset_of_isPoint h k)
  obtain ⟨α, hα⟩ := exists_roots' C nR
  obtain ⟨β, s, hβ, k, s1, -⟩ := poly h hL nR hφ hα e
  rw [System.euler, apply_aeval, hβ, Polynomial.eval_prod]
  refine IsUnit.prod_univ_iff.2 fun i => (C.isUnit_iff _).2 fun z => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, k, map_sub, map_one,
    map_mul, s1, one_mul, map_pow, sub_eq_zero] at z
  have fr := D.isFrob_someFrob D.K le_rfl v
  generalize D.someFrob D.K le_rfl v = ψ at fr
  have I := fr.of_le hφ hL.le_K
  have n0 := Nat.div_pos (Nat.le_of_dvd (v.resDeg_pos L) (v.resDeg_dvd (K := D.K.toSubgroup) hL.le_K)) (v.resDeg_pos D.K)
  generalize v.resDeg L / v.resDeg D.K = n at z I n0
  have a0 : C.red (α i) ≠ 0 := fun e => by simp [e, n0.ne'] at z
  let V := D.V (Char.θ C).toHomUnits
  have eV : (C.X.V ψ).map C.bar = V ψ := by
    rw [Slice.V_eq]; ext a b
    exact (apply_ite C.bar _ _ _).trans (if_congr .rfl rfl (map_zero _))
  obtain ⟨y, y0, hy⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 - (C.red (α i))⁻¹ • V ψ)).2 (by
    rw [← eV, ← LawsAux.eval₂_charpolyRev, ← C.I.laws.H_axis v nR ψ fr, Polynomial.eval₂_map,
      show C.bar.comp (Ideal.Quotient.mk _) = C.red.comp (algebraMap C.X.Λ _) from rfl, ← Polynomial.eval₂_map, hα, Polynomial.eval₂_finset_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a0]))
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero, eq_inv_smul_iff₀ a0] at hy
  have pw : ∀ m : ℕ, (V ψ ^ m).mulVec y = C.red (α i) ^ m • y := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mulVec_mulVec, ← hy, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  let g : D.GK := ⟨φ, hL.le_K hφ.1⟩
  have eg : V g = V ψ ^ n := by
    rw [← mul_inv_cancel_left (ψ ^ n) g, map_mul, D.V_unram (g := (ψ ^ n)⁻¹ * g) _ (fun k => nR (.inl k)) I.1, mul_one, map_pow]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 y0
  have := congrFun (pw (n * (2 * p))) j
  rw [pow_mul, ← eg, ← map_pow, D.V_K1 (g := g ^ (2 * p)) _ (Char.pow_mem_K1 g.2), Matrix.mulVec_diagonal] at this
  have : Char.θ C (D.ξ j (φ ^ (2 * p))) = C.red (α i) ^ (n * (2 * p)) := mul_right_cancel₀ hj this
  apply m j
  rw [Char.wt, this, Char.pow' (isChar' h) hφ.1, Units.val_pow_eq_pow_val, map_pow, pow_mul _ n, ← mul_pow, mul_comm, ← z, one_pow]

theorem moves_frob (h : C.IsChar' L χ) (hL : L ≤ D.K) (hv : v ∉ pPlaces p) (u : C.Unr L χ v) (m : C.Moves L χ v) (hφ : v.IsFrob L φ) (j) :
    Char.wt χ j (φ ^ (2 * p)) ≠ 1 := fun e => by
  let M := L ⊓ D.K1
  let k : M.toSubgroup →* C.κ := ⟨⟨fun g => Char.wt χ j g, by simpa using Char.wt_pow h (one_mem _) (one_mem _) j 0⟩, fun a b => by
    simp [Char.wt, Char.mul' h a a.2.1 b b.2.1, D.ξ_mul_K1 (hL a.2.1) b.2.2, mul_mul_mul_comm]⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Subgroup (𝔾 p), ∀ x, x ∈ Z ↔ x ∈ M ∧ Char.wt χ j x = 1 :=
    ⟨k.ker.map M.toSubgroup.subtype, fun x => ⟨by rintro ⟨x, h, rfl⟩; exact ⟨x.2, h⟩, fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩⟩
  have fr := hφ.pow (L := M) inf_le_left fun x h => ⟨h.2, D.K1_unram v ⟨h.1, D.K_le_F (hL h.2)⟩⟩
  obtain ⟨g, a, b, c, n⟩ := m
  refine n j ((hZ g).1 (fr.D_le ?_ (fun x h => (hZ x).2 ⟨h.2, ?_⟩) ((hZ _).2 ⟨fr.1, ?_⟩) ⟨a, b, c⟩)).2
  · convert M.isClosed.sdiff (Char.isOpen_wt h j) using 1
    ext x; simp +contextual [hZ, M]
  · simp [Char.wt, u x h.1 h.2.1, D.ξ_unram j v hv x h.1 (hL h.2.1)]
  · obtain ⟨R, s, m⟩ := Char.wt_mem h fr.1.1 fr.1.2
    refine Char.eq_one_of_pow (mul_ne_zero two_ne_zero hp.out.ne_zero) (m j) ?_
    rw [← Char.wt_pow h fr.1.1 fr.1.2, pow_right_comm, Char.wt_pow h (pow_mem hφ.1 _) (Char.pow_mem_K1 (hL hφ.1)), e, one_pow]

theorem kuriharaRichHypotheses_of_reached (h : C.IsPoint L b S χ f) (hL : Reached D L) (nd : C.Nondeg L χ) (e) : (C.I.sys e b L hL.le_K).KuriharaRichHypotheses S f.toRingHom := by
  have th := (Char.Thick.iInter (Char.thick_wt hL.le_K hL.rot_surj (isChar' h) nd)).dense
  refine ⟨D.p_ne_two, D.K_complex.mono hL.le_K, normRel h hL e, .isRichPrimeClass_of_frobenius_mem (.of_dense th) h.level fun a ha aL q d _ n r =>
    isUnit_euler h hL n d.isFrob (fun j => ?_) e⟩
  rw [← mul_inv_cancel_left a q.φ]
  generalize a⁻¹ * q.φ = z at r
  have k := Setting.PointWeights.wt_ramKer (D := D) (ramKer_mono hL.le_K h.level.2 r)
  have zL := ramKer_le L S r
  have one : ∀ j, Char.wt χ j z = 1 := fun j => by
    rw [Char.wt, show D.ξ j z = 1 from congrArg Prod.fst (k j).2, ← branch_mul h ⟨z, hL.le_K zL⟩ zL, cl_eq_one_of_mem_ramKer r,
      D.branch_Kω b (D.K1_le_Kω (k j).1)]; simp
  simpa [Char.wt_mul_pow hL.le_K (isChar' h) aL zL (k j).1, one] using (Set.mem_iInter.1 ha j).2
end Calc

namespace Ctx
theorem IsPoint.isUnit_euler {b S f} (h : C.IsPoint L b S χ f) (hL : Reached D L) (hv : v ∉ S) (m : C.Moves L χ v) {φ} (hφ : v.IsFrob L φ) (e) :
    IsUnit (f ((C.I.sys e b L hL.le_K).euler S v φ)) :=
  Calc.isUnit_euler h hL hv hφ (Calc.moves_frob (Calc.isChar' h) hL.le_K (fun k => hv (h.level.2 k)) (Calc.unr h hv) m hφ) e

theorem IsPoint.line {b S f} (h : C.IsPoint L b S χ f) (hL : Reached D L) (hv : v ∉ S) (t : C.Through L χ v) (e) :
    f ((C.I.sys e b L hL.le_K).euler S v (C.mark L v).φ) = 0 ∧ IsUnit (f ((C.I.sys e b L hL.le_K).cofactor S (C.mark L v))) := by
  have d := C.mark_isDeep hL.le_K t.line t.unram
  obtain ⟨α, hα, α0, sim⟩ := C.root_spec t.line
  obtain ⟨β, s, hβ, k, -, s1⟩ := Calc.poly h hL (Calc.line_notMem t.line) d.isFrob hα e
  have dv := Char.deg_dvd (C := C) hL.le_K t.line t.unram
  have r : v.resDeg L = v.resDeg D.K * deg D.K L v :=
    Place.Aux.resDeg_eq (C.isDeep t.line).isFrob hL.le_K (inf_le_left.trans t.unram) fun n => (dv n).symm
  simp only [s1 (d.deep.2 ⟨d.isFrob.mem_D, d.isFrob.1⟩), one_mul, r, Nat.mul_div_cancel_left _ (v.resDeg_pos D.K)] at k
  have k0 : β 0 * f (of _ (cl L S (C.mark L v).φ)) = 1 := by rw [k, α0]; exact congrArg Units.val t.eq
  have u : IsUnit ((∏ i ∈ {0}ᶜ, (1 - Polynomial.C (β i) * .X : Polynomial C.O)).eval (f (of _ (cl L S (C.mark L v).φ)))) := by
    rw [Polynomial.eval_prod]
    refine IsUnit.prod_iff.2 fun i hi => (C.isUnit_iff _).2 fun z => (by simpa using hi : i ≠ 0) (sim i ?_)
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at z
    rw [← k0, k, k, map_sub, sub_eq_zero, map_mul, map_mul, ((Units.isUnit _).map C.red).mul_left_inj, map_pow, map_pow] at z
    obtain ⟨U, hU, le⟩ := exists_isGalPExt_subset (p := p) (H := D.Kω.toSubgroup) D.Kω.isOpen L.isOpen hL.N_le
    obtain ⟨n, hn⟩ := hU.pow_mem
    obtain ⟨m, hm⟩ := (dv (2 * p ^ n)).2 (by rw [pow_mul, sq]; exact le (hn _ (Fld.sq_mem (D.setting_le_conjugationFixedField (C.isDeep t.line).isFrob.1))))
    apply iterateFrobenius_inj C.κ p n
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_mul, hm, pow_mul, pow_mul, z]
  rw [System.euler, System.cofactor, Calc.apply_aeval, Calc.apply_aeval, Polynomial.map_mul, ← Polynomial.derivative_map,
    show (C.mark L v).w = v from rfl, hβ, Fintype.prod_eq_mul_prod_compl 0]
  simp [k0, u, IsUnit.of_mul_eq_one _ k0, IsUnit.of_mul_eq_one_right _ k0]

theorem _root_.ArtinSoluble.G.Calc.through {b S f} (h : C.IsPoint L b S χ f) (hL : Reached D L) (nd : C.Nondeg L χ) (d : Distinct L w)
    (t : ∀ i, C.Through L χ (w i)) (hS : ∀ i, w i ∉ S) (e) : (C.I.sys e b L hL.le_K).Through S (fun i => C.mark L (w i)) f.toRingHom :=
  ⟨Calc.kuriharaRichHypotheses_of_reached h hL nd e, fun i => mark_isDeep hL.le_K (t i).line (t i).unram, hS, fun i j g a b => d i j ⟨g, a, b⟩,
    fun i => (h.line hL (hS i) (t i) e).1, fun i => (h.line hL (hS i) (t i) e).2⟩
end Ctx
end ArtinSoluble.G
