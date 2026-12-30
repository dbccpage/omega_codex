import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.AnalyticGerms
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarPartsDefs

noncomputable section
open Matrix Filter Topology Function

namespace ArtinSoluble.Z.K.Fr
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ} {o : Fin d ≃ J} {x : J → ℂ} {Q : (J → ℂ) → ℂ}

def fac (m : J → ℕ) : ℂ := ∏ j, (-1) ^ m j * ((m j).factorial : ℂ)

theorem polar_iff' (F : AnalyticAtSubalgebra x) (a : J → AnalyticAtSubalgebra x) : Polar o F (fun i => a (o i)) x Q ↔
    ∃ (r : ℕ) (q : (J → Fin (r + 1)) → ℂ) (C : Matrix J J (Og x)), (∀ u, Q u = ∑ m, q m * ∏ j, u j ^ (m j).1) ∧
      C *ᵥ gm ∘ a = (co x).w ^ (r + 1) ∧
      gm F * C.det - ∑ m, (q m * fac (m ·)) • mon (co x).w (r - m ·) ∈ sp ((co x).w ^ (r + 1)) := by
  refine exists₂_congr fun r q => ?_
  have k1 : ∀ C : Matrix J J (AnalyticAtSubalgebra x), gm.mapMatrix C *ᵥ gm ∘ a = (co x).w ^ (r + 1) ↔
      ∀ᶠ z in 𝓝 x, ∀ i, (z - x) (o i) ^ (r + 1) = ∑ j, (C (o i) (o j)).1 z * (a (o j)).1 z := fun C => by
    rw [eventually_all, eq_comm, funext_iff, o.surjective.forall]
    exact forall_congr' fun i => by
      simpa [co_w, mulVec, dotProduct, ← o.sum_comp] using gm_eq (F := W x (o i) ^ (r + 1)) (G := ∑ j, C (o i) j * a j)
  have k2 : ∀ (C : Matrix J J (AnalyticAtSubalgebra x)) (G : J → AnalyticAtSubalgebra x), ∑ j, gm (G j) * ((co x).w ^ (r + 1)) j =
      gm F * (gm.mapMatrix C).det - ∑ m, (q m * fac (m ·)) • mon (co x).w (r - m ·) ↔
      ∀ᶠ z in 𝓝 x, F.1 z * (of fun i j => (C (o i) (o j)).1 z).det =
        ∑ m, q m * ∏ j, (-1) ^ (m j).1 * ((m j).1.factorial : ℂ) * (z - x) j ^ (r - m j) + ∑ j, (G j).1 z * (z - x) j ^ (r + 1) := by
    intro C G
    have : ∀ z, C.det.1 z = (of fun i j => (C (o i) (o j)).1 z).det := fun z =>
      (((Pi.evalAlgHom ℂ _ z).comp (AnalyticAtSubalgebra x).val).map_det C).trans (det_submatrix_equiv_self o _).symm
    rw [eq_comm, sub_eq_iff_eq_add', ← AlgHom.map_det]
    simpa [co_w, mon, this, fac, Finset.prod_mul_distrib, mul_assoc] using
      gm_eq (F := F * C.det) (G := ∑ m, (q m * fac (m ·)) • mon (W x) (r - m ·) + ∑ j, G j * W x j ^ (r + 1))
  constructor
  · rintro ⟨C, G, hC, hG, e, h⟩
    let D : Matrix J J (AnalyticAtSubalgebra x) := of fun i j => ⟨_, hC (o.symm i) (o.symm j)⟩
    exact ⟨_, e, (k1 D).2 (h.mono fun z a => by simpa [D] using a.1),
      mem_spanRange_iff.2 ⟨_, (k2 D fun j => ⟨_, hG j⟩).2 (h.mono fun z a => by simpa [D] using a.2)⟩⟩
  · rintro ⟨C, e, h, m⟩
    obtain ⟨G, m⟩ := gm_surj.comp_left.exists.1 (mem_spanRange_iff.1 m)
    obtain ⟨C, rfl⟩ : ∃ D, gm.mapMatrix D = C := gm_surj.comp_left.comp_left C
    exact ⟨fun i j => C (o i) (o j), fun j => G j, fun _ _ => an _, fun _ => an _, e, ((k1 C).1 h).and ((k2 C G).1 m)⟩

def Pol (F : Og x) (a : J → Og x) (Q : (J → ℂ) → ℂ) : Prop := (co x).Par a ∧ ∀ u, Q u = (co x).res a (F * gm (ExponentialGerm x u))

theorem polar_iff (F : AnalyticAtSubalgebra x) (a : J → AnalyticAtSubalgebra x) : Polar o F (fun i => a (o i)) x Q ↔ Pol (gm F) (gm ∘ a) Q := by
  rw [polar_iff']
  generalize gm F = F, gm ∘ a = a
  have k : ∀ {r : ℕ} (q : (J → Fin (r + 1)) → ℂ) {C : Matrix J J (Og x)}, C *ᵥ a = (co x).w ^ (r + 1) →
      F * C.det - ∑ m, (q m * fac (m ·)) • mon (co x).w (r - m ·) ∈ sp ((co x).w ^ (r + 1)) →
      ∀ u, (co x).res a (F * gm (ExponentialGerm x u)) = ∑ m, q m * ∏ j, u j ^ (m j).1 := fun q C h m u => by
    have := (co x).top_mem (Ideal.mul_mem_right (gm (ExponentialGerm x u)) _ m)
    rw [sub_mul, _root_.map_sub, sub_eq_zero] at this
    rw [(co x).res_eq h, mul_right_comm, this, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [smul_mul_assoc, _root_.map_smul, ← top_exp (x := x) fun j => (m j).is_le]; exact mul_assoc _ _ _
  refine ⟨fun ⟨r, q, C, e, h, m⟩ => ⟨⟨r, C, h⟩, fun u => (e u).trans (k q h m u).symm⟩, fun ⟨⟨r, C, h⟩, e⟩ =>
    ⟨r, fun m => (co x).top r (F * C.det * mon (co x).w (m ·)) / fac (m ·), C,
      (and_iff_right_of_imp fun m u => (e u).trans (k _ h m.2 u)).2 ⟨h, ?_⟩⟩⟩
  have : ∀ m : J → ℕ, fac m ≠ 0 := by simp [fac, Finset.prod_eq_zero_iff, Nat.factorial_ne_zero]
  simpa only [div_mul_cancel₀ _ (this _)] using (co x).expand r (F * C.det)

variable {F F' : Og x} {a b : J → Og x}

theorem isUnit_gm {F : AnalyticAtSubalgebra x} (h : F.1 x ≠ 0) : IsUnit (gm F) := .of_mul_eq_one (gm ⟨_, (an F).inv h⟩) <| by
  rw [← _root_.map_mul, ← _root_.map_one gm, gm_eq]
  exact ((an F).continuousAt.eventually_ne h).mono fun _ => mul_inv_cancel₀

theorem sat_of_unit {j} (h : IsUnit (a j)) (F) : F ∈ sat a := ⟨0, by rw [pow_one]; exact Ideal.mem_of_dvd _ h.dvd (mem_spanRange_self a j)⟩

theorem Pol.mem_sat (h : Pol F a 0) : F ∈ sat a := by
  obtain ⟨F, rfl⟩ := gm_surj F
  obtain ⟨a, rfl⟩ := gm_surj.comp_left a
  obtain ⟨r, q, C, e, h, m⟩ := (polar_iff' (o := (Fintype.equivFin J).symm) F a).1 ((polar_iff F a).2 h)
  by_cases! z : ∃ j, (a j).1 x ≠ 0
  · exact sat_of_unit (a := gm ∘ a) (isUnit_gm z.choose_spec) _
  have : ∑ m : J → Fin (r + 1), MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (Fin.val ∘ m)) (q m) = 0 :=
    MvPolynomial.funext fun u => by simpa [MvPolynomial.eval_monomial] using (e u).symm
  have q0 : ∀ m, q m = 0 := fun m => by
    simpa [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial, Fin.val_injective.comp_left.eq_iff] using
      congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (Fin.val ∘ m))) this
  refine Fr.mem_sat h (fun j => spanRange_le (a := gm ∘ W x) (I := (sp ((co x).w ^ (r + 1))).radical)
    (fun j => ⟨r + 1, mem_spanRange_self ((co x).w ^ (r + 1)) j⟩) ?_) (by simpa [q0] using m)
  exact mem_spanRange_iff.2 ⟨_, (hadamard (a j)).choose_spec.2.trans (by simp [z])⟩

theorem Pol.congr (h : Pol F a Q) (c : ℂ) (m : F' - c • F ∈ sp a) : Pol F' a fun u => c * Q u := ⟨h.1, fun u => by
  have := h.1.res_mem (Ideal.mul_mem_right (gm (ExponentialGerm x u)) _ m)
  rw [sub_mul, _root_.map_sub, sub_eq_zero] at this
  simp [this, h.2]⟩

theorem sp_eq {a : J → AnalyticAtSubalgebra x} (z : ∀ j, (a j).1 x = 0) (h : LinearIndependent ℂ fun j => fderiv ℂ (a j).1 x) : sp (gm ∘ a) = sp (co x).w := by
  choose C d e using fun j => hadamard (a j)
  simp only [z, zero_smul, sub_zero] at e
  have u : (of C).det.1 x ≠ 0 := (((Pi.evalAlgHom ℂ _ x).comp (AnalyticAtSubalgebra x).val).map_det (of C)).trans_ne fun k => by
    obtain ⟨v, n, hv⟩ := exists_vecMul_eq_zero_iff.2 k
    exact n (funext (Fintype.linearIndependent_iff.1 h v (ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ J).ext fun j => by
      simpa [vecMul, dotProduct, d] using congrFun hv j))))
  refine (spanRange_le fun j => mem_spanRange_iff.2 ⟨_, e j⟩).antisymm fun g m => (Ideal.unit_mul_mem_iff_mem _ (isUnit_gm u)).1 ?_
  rw [AlgHom.map_det]
  exact ArtinSoluble.C.Rec.Div.det_mul_mem _ _ (fun j => (congrArg (· ∈ sp (gm ∘ a)) (e j)).mpr (mem_spanRange_self (gm ∘ a) j)) m

theorem exists_pol (h : sp a = sp (co x).w) (e : J → ℕ) : ∃ F, Pol F (a ^ (∑ j, e j + 1)) fun u => ∏ j, u j ^ e j := by
  obtain ⟨C, hC⟩ := exists_mat (a := fun j => (co x).w j ^ (e j + 1)) (b := a ^ (∑ j, e j + 1)) fun i => by
    obtain ⟨c, hc⟩ := mem_spanRange_iff.1 (h.le (mem_spanRange_self a i))
    rw [Pi.pow_apply, ← hc]
    induction (Finset.univ : Finset J) using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact Ideal.add_pow_mem_of_pow_mem_of_le (m := e j + 1) _
        (by rw [mul_pow]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)) ih (by omega)
  have le : ∀ j, e j ≤ ∑ j, e j := fun j => Finset.single_le_sum (by simp) (Finset.mem_univ j)
  generalize ∑ j, e j = N at *
  have p : (co x).Par a := exists_pow fun j => Ideal.le_radical (h.ge (mem_spanRange_self _ j))
  refine ⟨fac e • C.det, p.pow _, fun u => ?_⟩
  rw [smul_mul_assoc, _root_.map_smul, mul_comm, (p.pow _).transform hC,
    (co x).res_eq (C := diagonal fun j => (co x).w j ^ (N - e j)) (r := N)
      (funext fun j => by simp [mulVec_diagonal, ← pow_add, ← add_assoc, le]), det_diagonal, mul_comm]
  exact (top_exp le u).symm

theorem lift {A : Type} {S : A → Prop} (o : Fin d ≃ J) {a : Fin d → A} (h : ∀ i, S (a i)) : ∃ b : J → Subtype S, a = fun i => (b (o i)).1 :=
  ⟨fun j => ⟨_, h (o.symm j)⟩, by simp⟩

theorem push_polar (F : AnalyticAtSubalgebra x) (a : J → AnalyticAtSubalgebra x) (h : Polar o F (fun i => a (o i)) x Q) (γ : GL J ℂ) :
    Polar o (fun z => F.1 (γ⁻¹.val *ᵥ z)) (fun i z => (a (o i)).1 (γ⁻¹.val *ᵥ z)) (γ.val *ᵥ x) fun u => γ.val.det * Q (u ᵥ* γ.val) := by
  have g : AnalyticAt ℂ (γ⁻¹.val *ᵥ ·) (γ.val *ᵥ x) := γ⁻¹.val.mulVecLin.toContinuousLinearMap.analyticAt _
  have e : γ⁻¹.val *ᵥ γ.val *ᵥ x = x := by rw [mulVec_mulVec, γ.inv_mul, one_mulVec]
  obtain ⟨φ, hφ⟩ := exists_comp g e
  let c (F : AnalyticAtSubalgebra x) : AnalyticAtSubalgebra (γ.val *ᵥ x) := ⟨_, (an F).comp_of_eq g e⟩
  obtain ⟨p, q⟩ := (polar_iff F a).1 h
  obtain ⟨p', q'⟩ := p.map (R' := co _) φ γ (funext fun j => (hφ (W x j) (∑ i, γ⁻¹.val j i • W _ i) fun z =>
    Eq.trans (b := (γ⁻¹.val *ᵥ (z - γ.val *ᵥ x)) j) (by rw [mulVec_sub, e]; rfl) (by simp; rfl)).trans
      ((map_sum ..).trans (Finset.sum_congr rfl fun i _ => (_root_.map_smul ..).trans (Algebra.smul_def _ _))))
  refine (polar_iff (c F) (c ∘ a)).2 ?_
  rw [← hφ F (c F) fun _ => rfl, ← show φ ∘ gm ∘ a = gm ∘ c ∘ a from funext fun j => hφ _ _ fun _ => rfl]
  refine ⟨p', fun u => ?_⟩
  rw [← hφ (ExponentialGerm x (u ᵥ* γ.val)) (ExponentialGerm _ u) fun z => by
    rw [Ex_apply, Ex_apply, ← dotProduct_mulVec, mulVec_sub, mulVec_mulVec, γ.mul_inv, one_mulVec], ← _root_.map_mul, q', ← q]

theorem translate {F F' a a' l} (h : Polar o F a (x + l) Q) (e : ∀ᶠ z in 𝓝 x, F (z + l) = F' z ∧ ∀ i, a i (z + l) = a' i z) :
    Polar o F' a' x Q := by
  obtain ⟨r, q, C, G, hC, hG, hQ, h⟩ := h
  have t : AnalyticAt ℂ (· + l) x := by fun_prop
  refine ⟨r, q, fun i j z => C i j (z + l), fun j z => G j (z + l), fun i j => (hC i j).comp_of_eq t rfl, fun j => (hG j).comp_of_eq t rfl, hQ, ?_⟩
  filter_upwards [t.continuousAt.eventually h, e] with z a b
  simpa only [b, add_sub_add_right_eq_sub] using a

theorem translate_iff {F F' : _ → ℂ} {a a' : Fin d → _ → ℂ} {l} (e : ∀ᶠ z in 𝓝 x, F (z + l) = F' z ∧ ∀ i, a i (z + l) = a' i z) :
    Polar o F a (x + l) Q ↔ Polar o F' a' x Q :=
  ⟨(translate · e), fun h => translate (F := F') (a := a') (l := -l) (by rwa [add_neg_cancel_right]) (by
    rw [← map_add_right_nhds, eventually_map]; exact e.mono fun z a => by simp [a])⟩

end ArtinSoluble.Z.K.Fr
