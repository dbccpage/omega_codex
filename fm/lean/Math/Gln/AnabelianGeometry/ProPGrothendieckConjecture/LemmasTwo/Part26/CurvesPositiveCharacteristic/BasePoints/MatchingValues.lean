import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C PowerSeries Finsupp
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
theorem exists_ringEquiv_of_ker_eq {R F : Type} [CommRing R] [Field F] (φ ψ : R →+* F) (e : RingHom.ker φ = RingHom.ker ψ) (h : ∀ S : Subfield F, (∀ r, φ r ∈ S) ∨ (∀ r, ψ r ∈ S) → ∀ a, a ∈ S) :
    ∃ β : F ≃+* F, ∀ r, β (φ r) = ψ r := by
  have : IsFractionRing φ.range F := .of_field _ _ fun z => by
    obtain ⟨a, u, b, v, rfl⟩ := Subfield.mem_closure_iff.1 (h (.closure φ.range) (.inl fun r => Subfield.subset_closure ⟨r, rfl⟩) z)
    rw [Subring.closure_eq] at u v
    exact ⟨⟨a, u⟩, ⟨b, v⟩, rfl⟩
  let χ := φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨ψ, φ.ker_rangeRestrict.trans_le e.le⟩
  have c : ∀ r, χ (φ.rangeRestrict r) = ψ r := fun r => RingHom.liftOfRightInverse_comp_apply _ _ _ _ r
  have i : Function.Injective χ := (injective_iff_map_eq_zero _).2 (φ.rangeRestrict_surjective.forall.2 fun r o => Subtype.ext (e.ge ((c r).symm.trans o)))
  have q : ∀ r, IsFractionRing.lift i (φ r) = ψ r := fun r => (IsFractionRing.lift_algebraMap i (φ.rangeRestrict r)).trans (c r)
  exact ⟨.ofBijective (IsFractionRing.lift (K := F) i) ⟨RingHom.injective _, h (RingHom.fieldRange _) (.inr fun r => ⟨_, q r⟩)⟩, q⟩
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k}
omit [IsAlgClosed k] in
theorem valueAtPlace_mul {W : Place k Y.F} {a b : Y.F} {c d : k} (h : HasValueAtPlace₉ W a c) (h' : HasValueAtPlace₉ W b d) : HasValueAtPlace₉ W (a * b) (c * d) := by
  have l := fun c => (W.1.valuation_le_one_iff _).2 (W.2.1 c)
  have := W.1.valuation.map_add_le h'.le (l d)
  rw [sub_add_cancel] at this
  rw [HasValueAtPlace₉, show a * b - algebraMap k _ (c * d) = (a - algebraMap k _ c) * b + (b - algebraMap k _ d) * algebraMap k _ c by rw [map_mul]; ring]
  exact W.1.valuation.map_add_lt (by rw [map_mul]; exact mul_lt_one_of_lt_of_le h this) (by rw [map_mul]; exact mul_lt_one_of_lt_of_le h' (l c))
def matchingValuePairs (W W' : Place k Y.F) (σ : k ≃+* k) : Subring (Y.F × Y.F) where
  carrier := {z | ∃ c, HasValueAtPlace₉ W z.1 c ∧ HasValueAtPlace₉ W' z.2 (σ c)}
  mul_mem' := fun ⟨c, a, b⟩ ⟨d, e, f⟩ => ⟨c * d, valueAtPlace_mul a e, map_mul σ c d ▸ valueAtPlace_mul b f⟩
  one_mem' := ⟨1, by simp [HasValueAtPlace₉], by simp [HasValueAtPlace₉]⟩
  zero_mem' := ⟨0, by simp [HasValueAtPlace₉], by simp [HasValueAtPlace₉]⟩
  add_mem' := fun ⟨c, a, b⟩ ⟨d, e, f⟩ => ⟨c + d, by simpa only [HasValueAtPlace₉, map_add, Prod.fst_add, add_sub_add_comm] using W.1.valuation.map_add_lt a e,
    by simpa only [HasValueAtPlace₉, map_add, Prod.snd_add, add_sub_add_comm] using W'.1.valuation.map_add_lt b f⟩
  neg_mem' := fun ⟨c, a, b⟩ => ⟨-1 * c, by simpa using valueAtPlace_mul (a := -1) (c := -1) (by simp [HasValueAtPlace₉]) a, by simpa using valueAtPlace_mul (a := -1) (c := -1) (by simp [HasValueAtPlace₉]) b⟩
theorem valueAtPlace_zero_of_mem_matchingValuePairs {W W' : Place k Y.F} {σ : k ≃+* k} {a b : Y.F} (h : (a, b) ∈ matchingValuePairs W W' σ) (l : HasValueAtPlace₉ W a 0) : HasValueAtPlace₉ W' b 0 := by
  obtain ⟨c, u, v⟩ := h
  have := W.1.valuation.map_sub_lt l u
  rw [map_zero, sub_zero, sub_sub_cancel, val_lt_one_iff, ord_const] at this
  obtain rfl : c = 0 := by simpa using this
  rwa [map_zero] at v
variable {I : Type} (z : I → Y.F)
abbrev twistedEvalHom (σ : k ≃+* k) : MvPolynomial I k →+* Y.F := MvPolynomial.eval₂Hom ((algebraMap k _).comp σ.toRingHom) z
theorem exists_twistedEvalHom_mem_riemannRochSpace {D : Dv k Y.F} (d : 0 ≤ D) (h : ∀ i, z i ∈ LL D) (P : MvPolynomial I k) : ∃ e : ℕ, ∀ σ, twistedEvalHom z σ P ∈ RiemannRochSubmodule₅ (e • D) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun σ => (mem_riemannRochSpace _ _).2 (.inr fun V => by simp [ord_const])⟩
  | add P Q a b =>
    obtain ⟨e, a⟩ := a
    obtain ⟨f, b⟩ := b
    exact ⟨e + f, fun σ => map_add (twistedEvalHom z σ) P Q ▸ add_mem (riemannRochSpace_mono₁₂ (nsmul_le_nsmul_left d (e.le_add_right f)) (a σ)) (riemannRochSpace_mono₁₂ (nsmul_le_nsmul_left d (f.le_add_left e)) (b σ))⟩
  | mul_X P i a =>
    obtain ⟨e, a⟩ := a
    refine ⟨e + 1, fun σ => (mem_riemannRochSpace _ _).2 (or_iff_not_imp_left.2 fun o V => ?_)⟩
    rw [map_mul, MvPolynomial.eval₂Hom_X'] at o ⊢
    rw [ord_mul V (left_ne_zero_of_mul o) (right_ne_zero_of_mul o), succ_nsmul, Finsupp.add_apply, neg_add]
    exact add_le_add (((mem_riemannRochSpace _ _).1 (a σ)).resolve_left (left_ne_zero_of_mul o) V) ((h i).resolve_left (right_ne_zero_of_mul o) V)
theorem ker_twistedEvalHom_le [Finite I] {D : Dv k Y.F} (d : 0 ≤ D) (h : ∀ i, z i ∈ LL D) : ∃ J, ∀ (t : Y.F →ₐ[k] Y.F⟦X⟧) W W' σ, D W' = 0 → (∀ a ∈ W'.1, ∀ m : ℕ, (∀ r < m, HasValueAtPlace₉ W' (coeff r (t a)) 0) → OrderAtPlaceBound W' m a) →
    (∀ j, ∀ i ≤ J, (coeff i (t (z j)), coeff i (t (z j))) ∈ matchingValuePairs W W' σ) → RingHom.ker (twistedEvalHom z (.refl k)) ≤ RingHom.ker (twistedEvalHom z σ) := by
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (RingHom.ker (twistedEvalHom z (.refl k)))
  choose e he using exists_twistedEvalHom_mem_riemannRochSpace z d h
  refine ⟨G.sup fun P => (deg (e P • D)).toNat, fun t W W' σ d0 a b => hG ▸ Submodule.span_le.2 fun P m => by_contra fun o => ?_⟩
  have l := Finset.le_sup (f := fun P => (deg (e P • D)).toNat) m
  generalize (G.sup fun P => (deg (e P • D)).toNat) = J at b l
  have key : ∀ P, ∀ i ≤ J, (coeff i (t (twistedEvalHom z (.refl k) P)), coeff i (t (twistedEvalHom z σ P))) ∈ matchingValuePairs W W' σ := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c =>
      intro i _
      simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, t.commutes, PowerSeries.algebraMap_apply, coeff_C]
      split_ifs
      exacts [⟨c, by simp [HasValueAtPlace₉], by simp [HasValueAtPlace₉]⟩, zero_mem _]
    | add P Q u v => exact fun i l => by simp only [map_add]; exact add_mem (u i l) (v i l)
    | mul_X P j u =>
      intro i l
      simp only [map_mul, MvPolynomial.eval₂Hom_X', coeff_mul, prod_mk_sum]
      exact sum_mem fun q w => mul_mem (u _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 w; omega)) (b j _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 w; omega))
  have u := ((mem_riemannRochSpace _ _).1 (he P σ)).resolve_left o
  have v := (a _ ((mem_iff_ord _ _).2 (by simpa [d0] using u W')) (J + 1) fun r w => valueAtPlace_zero_of_mem_matchingValuePairs (key P r (Nat.le_of_lt_succ w)) (by
    rw [show twistedEvalHom z (.refl k) P = 0 from hG.le (Submodule.subset_span m)]; simp [HasValueAtPlace₉])).resolve_left o
  have := deg_mono (D := single W' (ord W' (twistedEvalHom z σ P))) (E := e P • D + dv k (twistedEvalHom z σ P)) (Finsupp.le_def.2 fun V => by
    rw [single_apply, Finsupp.add_apply, principalDivisor_apply₂]
    split_ifs with q
    · simp [← q, d0]
    · exact neg_le_iff_add_nonneg'.1 (u V))
  rw [deg_single, deg_add, deg_principal_divisor_eq_zero₃] at this
  omega
theorem equalJets_of_ratiosAndCoordinates (hs : HS) (_ : OperatorOnForms) (_ : CurvePullbackStatement) (vb : RatiosAndCoordinates) : EqualJets := by
  intro p _ k _ _ _ Y d x dx g t₀ K hg ht hK M va
  obtain ⟨fin, gen, -⟩ := vb p k Y d x dx g t₀ K hg ht hK M va
  have mK : ∀ {m}, m ∈ M → m ≠ 0 → ∀ V, -K V ≤ ord V m := fun a b => (va.1 a).1.resolve_left b
  have zL : ∀ {m}, m ≠ 0 → ∀ i : M, i.1 / m ∈ LL (K + dv k m) := fun {m} b i => or_iff_not_imp_left.2 fun o V => by
    have := mK i.2 (div_ne_zero_iff.1 o).1 V
    rw [ord_div V (div_ne_zero_iff.1 o).1 b, Finsupp.add_apply, principalDivisor_apply₂]
    omega
  choose! J hJ using fun (m : M) (b : m.1 ≠ 0) => ker_twistedEvalHom_le (fun i : M => i.1 / m.1) (D := K + dv k m.1) (fun V => neg_le_iff_add_nonneg'.1 (mK m.2 b V)) (zL b)
  obtain ⟨J₀, h0⟩ := (Set.finite_range J).bddAbove
  refine ⟨J₀, fun m mM y t W W' σ c m0 _ ty o o' u u' h => ?_⟩
  have dy : d y ≠ 0 := by simpa using (hK W _ u).1
  have H := ((hs p k Y ((d y)⁻¹ • d) y (inv_mul_cancel₀ dy)).2.2.2.2 t ty).2
  have D0 : ∀ V, ord V m = -K V → (K + dv k m) V = 0 := fun V e => by rw [Finsupp.add_apply, principalDivisor_apply₂, e, add_neg_cancel]
  have j : ∀ n : M, ∀ i ≤ J₀, (coeff i (t (n / m)), coeff i (t (n / m))) ∈ matchingValuePairs W W' σ := fun n i l =>
    (exists_value_thm W ((H W c u _ ((zL m0 n).elim (fun e => e ▸ zero_mem _) fun e => (mem_iff_ord _ _).2 (by simpa only [D0 W o, neg_zero] using e W))).1 i)).imp fun a e => ⟨e, h n n.2 i l a e⟩
  have l := h0 ⟨⟨m, mM⟩, rfl⟩
  have k1 := hJ ⟨m, mM⟩ m0 t W W' σ (D0 _ o') (fun a b n => ((H W' _ u' a b).2 n).2) fun n i e => j n i (e.trans l)
  have k2 := hJ ⟨m, mM⟩ m0 t W' W σ.symm (D0 _ o) (fun a b n => ((H W _ u a b).2 n).2) fun n i e => (j n i (e.trans l)).elim fun a b => ⟨σ a, b.2, (σ.symm_apply_apply a).symm ▸ b.1⟩
  have G : ∀ (τ : k ≃+* k) (S : Subfield Y.F), (∀ r, twistedEvalHom (fun i : M => i.1 / m) τ r ∈ S) → ∀ a, a ∈ S := fun τ S s a => by
    have s1 : ∀ n ∈ M, n / m ∈ S := fun n w => by simpa using s (.X ⟨n, w⟩)
    refine (IntermediateField.adjoin_le_iff (T := S.toIntermediateField fun c => by simpa using s (.C (τ.symm c)))).2 ?_ (gen.ge trivial)
    rintro _ ⟨a, b, c, e, rfl⟩
    exact div_div_div_cancel_right₀ m0 a c ▸ S.div_mem (s1 a b) (s1 c e)
  obtain ⟨β, hβ⟩ := exists_ringEquiv_of_ker_eq _ _ (k1.antisymm fun P e => by
    have := k2 (x := MvPolynomial.map σ.toRingHom P) (by rw [RingHom.mem_ker, MvPolynomial.eval₂Hom_map_hom]; exact e)
    rw [RingHom.mem_ker, MvPolynomial.eval₂Hom_map_hom, RingHom.comp_assoc, RingEquiv.symm_toRingHom_comp_toRingHom] at this
    exact this) fun S s => s.elim (G _ S) (G _ S)
  have se : IsSemilinearOver β σ := fun c => by simpa using hβ (.C c)
  have b1 : ∀ n ∈ M, β (n / m) = n / m := fun n w => by simpa only [MvPolynomial.eval₂Hom_X'] using hβ (.X ⟨n, w⟩)
  let V : Place k Y.F := ⟨W'.1.comap β.toRingHom, fun c => show β _ ∈ W'.1 from se c ▸ W'.2.1 _, fun e => W'.2.2 (top_unique fun a _ => β.apply_symm_apply a ▸ (e.ge trivial : β.symm a ∈ _))⟩
  refine ⟨β, se, ?_, fun a => (?_ : W = V) ▸ Iff.rfl⟩
  · rintro _ ⟨a, b, c, e, rfl⟩
    rw [← div_div_div_cancel_right₀ m0 a c, map_div₀, b1 a b, b1 c e]
  by_contra ne
  obtain ⟨f, f1, f2, f3⟩ := (va.2 W V).2
  have f0 : f ≠ 0 := fun e => f3 (.inl e)
  replace f2 := f2.resolve_left f0
  have q : (f / m, f / m) ∈ matchingValuePairs W V (.refl k) := by
    clear f0 f2 f3
    induction f1 using Submodule.span_induction with
    | mem n w =>
      obtain ⟨a, e, e'⟩ := j ⟨n, w⟩ 0 J₀.zero_le
      simp only [coeff_zero_eq_constantCoeff, ty.1] at e e'
      refine ⟨a, e, ?_⟩
      rw [HasValueAtPlace₉, ← b1 n w, ← se, ← map_sub, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, _root_.map_eq_zero, ← map_inv₀] at e'
      exact (ValuationSubring.mem_nonunits_iff _).1 ((ValuationSubring.mem_nonunits_iff_or _).2 e')
    | zero => rw [zero_div]; exact zero_mem _
    | add a b _ _ u v => rw [add_div]; exact add_mem u v
    | smul a b _ u => rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (show (algebraMap k _ a, algebraMap k _ a) ∈ matchingValuePairs W V (.refl k) from ⟨a, by simp [HasValueAtPlace₉], by simp [HasValueAtPlace₉]⟩) u
  have ev : ∀ U : Place k Y.F, HasValueAtPlace₉ U (f / m) 0 ↔ 1 ≤ ord U f - ord U m := fun U => by
    rw [HasValueAtPlace₉, map_zero, sub_zero, val_lt_one_iff, ord_div U f0 m0, or_iff_right (div_ne_zero f0 m0)]
  have r := (ev V).1 (valueAtPlace_zero_of_mem_matchingValuePairs q ((ev W).2 (by have := f2 W; rw [Finsupp.sub_apply, single_eq_same] at this; omega)))
  refine f3 (.inr fun U => ?_)
  have r1 := f2 U
  have r2 := mK mM m0 V
  rw [Finsupp.sub_apply, single_apply]
  split_ifs with e
  · rw [← e, Finsupp.sub_apply, single_eq_of_ne' ne]
    omega
  · rwa [sub_zero]
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
