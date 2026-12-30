import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.Existence
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
local notation:10000 n "!" => Nat.factorial n
open ArtinSoluble.L.Op (IsThetaAdmissible IsForm frac)
open ArtinSoluble.L.Op.Ker (kr sqf isForm_squareForm herm_squareForm)
open ArtinSoluble.Z.K.Katz (bx pe padicEmb_eq_padicEmbHom padicEmbHom_algebraMap)
variable {E J : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] {O U : Set (J → Af E)}
  {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData E p) {χ : Eˣ →* Witt p} {μ : Set (Af E) → Witt p} {m : Set (J → Af E) → Witt p}

def eis (H : J → Matrix J J ℂ) (Q : MvPolynomial J ℂ) (U : Set (J → Af E)) : ℂ_[p] := X.ι (theta X H Q 1 U) / om X ^ Fintype.card J

def poly (Q : MvPolynomial J ℂ) (y : J → Af E) : ℂ_[p] := Q.eval₂ X.ι fun i => om X * pe X (sg X) (y i)

def subst (γ : GL J E) : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial J ℂ := MvPolynomial.bind₁ fun j => ∑ i, .X i * .C (sg X (γ.val i j))

theorem omega_ne_zero₃ : om X ≠ 0 := X.Ω_ne_zero _

theorem continuous_poly (Q : MvPolynomial J ℂ) : Continuous (poly X Q) := by
  unfold poly; simp only [← MvPolynomial.eval_map]; exact (MvPolynomial.continuous_eval _).comp (by fun_prop)

theorem eval_subst (γ : GL J E) (Q u) : (subst X γ Q).eval u = Q.eval (u ᵥ* γ.val.map (sg X)) :=
  (MvPolynomial.eval₂Hom_bind₁ ..).trans (congrArg (MvPolynomial.eval · Q) (funext fun j => by simp [vecMul, dotProduct]))

theorem tendsto_prod {I Z : Type} {l : Filter Z} (s : Finset I) {a b : I → Z → ℂ_[p]} {C : I → ℝ} (le : ∀ i z, ‖b i z‖ ≤ C i)
    (h : ∀ i, Tendsto (fun z => a i z - b i z) l (𝓝 0)) : Tendsto (fun z => ∏ i ∈ s, a i z - ∏ i ∈ s, b i z) l (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons i s n ih =>
    have := (((h i).mul ih).add (ih.zero_mul_isBoundedUnder_le (g := b i) (isBoundedUnder_of ⟨_, le i⟩))).add
      ((h i).zero_mul_isBoundedUnder_le (g := fun z => ∏ i ∈ s, b i z) (isBoundedUnder_of ⟨∏ i ∈ s, C i, fun z =>
        (norm_prod _ _).trans_le (Finset.prod_le_prod₀ (by simp) fun i _ => le i z)⟩))
    simp only [mul_zero, add_zero, Finset.prod_cons] at this ⊢
    exact this.congr fun z => by ring

variable {X} (q : IsQuad X χ)
include q

theorem pe_idem_conn_eq_one : pe X (sg X) (idem X.conn) = 1 := (ArtinSoluble.Z.K.Katz.padicEmbHom_idem_conn X q.split _).trans (if_pos (auxElement_mem X))

theorem poly_subst (γ : GL J E) (Q y) : poly X (subst X γ Q) (act X.conn γ y) = poly X Q y := by
  refine (MvPolynomial.eval₂Hom_bind₁ ..).trans (congrArg (MvPolynomial.eval₂ X.ι · Q) (funext fun j => ?_))
  have := congrArg (pe X (sg X)) (act_x X.conn γ⁻¹ (act X.conn γ y) j)
  simp only [act_inv_act, _root_.map_mul, pe_idem_conn_eq_one q, one_mul, inv_inv, pair, map_sum, padicEmbHom_algebraMap] at this
  simp only [this, map_sum, _root_.map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun i => by ring

theorem dens_one (h : IsKatz X μ) {y : Unit → Af E} (hy : y ∈ punct X.conn) (r : Unit → ℕ) :
    Dens (eis X std (mon r)) (fun U => μ {a | (fun _ => a) ∈ U}) (poly X (mon r) y) y := by
  classical
  obtain ⟨m, d, hμ, h⟩ := h
  refine Tendsto.congr' ?_ (meas_dens d univ_mem (continuous_poly X (mon r)).continuousOn)
  filter_upwards [eventually_sub ((isOpen_punct _).mem_nhds hy)] with z s
  have t := (isTest_box₂ s).image (Homeomorph.funUnique Unit (Af E)) (O' := punct X.conn) fun _ => punct_unit.1
  rw [Homeomorph.image_eq_preimage_symm] at t
  refine congrArg₂ _ ?_ (congrArg _ (hμ _ t).symm)
  have ne : ComplexEmbedding.conjugate (sg X) ≠ sg X := not_isReal_sg X
  have := h _ _ z.1.factorial_ne_zero s fun i σ => if σ = sg X then r i else 0
  rw [katz_box q _ z.1.factorial_ne_zero, ArtinSoluble.Z.K.Katz.test_eq _ _ q.split, CMTypeData.per, prod_Φ q] at this
  rw [show poly X (mon r) = fun y => om X ^ r () * ArtinSoluble.Z.K.Katz.monom X (fun i σ => if σ = sg X then r i else 0) y from
    funext fun y => by rw [ArtinSoluble.Z.K.Katz.monom, prod_Φ q]; simp [poly, mon, ne, mul_pow], meas_mul, this]
  have := omega_ne_zero₃ X
  simp [ne, q.b, padicEmb_eq_padicEmbHom, eis, mon, show X.Ω ⟨_, auxElement_mem X⟩ = om X from rfl]
  field_simp; ring

variable [Nonempty J] {H H' : J → Matrix J J ℂ}

theorem eis_dist {W : J → _} (hH : ∀ i, IsForm (sg X) (W i) (H i)) (f : ∀ U, IsTest O U → IsThetaAdmissible 1 (.range W) (four X.conn U)) (Q) :
    IsDist O (eis X H Q) := fun U V u v d => by simp only [eis, theta_dist q hH f Q 1 U V u v d, _root_.map_add, add_div]

theorem eis_act (γ : GL J E) (h : ∀ i z w, herm (H' i) (γ.val.map (sg X) *ᵥ z) (γ.val.map (sg X) *ᵥ w) = herm (H i) z w) (Q U) :
    eis X H Q U = χ γ.det * eis X H' (subst X γ Q) (act X.conn γ '' U) := by
  rw [eis, theta_act q γ h fun u => (eval_subst X γ Q u).symm, mul_div_assoc, eis]

omit q in
theorem herm_vecMul (σ : E →+* ℂ) (A : Matrix J J E) (ξ z w) : herm (sqf σ ξ) (A.map σ *ᵥ z) (A.map σ *ᵥ w) = herm (sqf σ (ξ ᵥ* A)) z w := by
  simp only [herm_squareForm, dotProduct_mulVec, show σ ∘ (ξ ᵥ* A) = _ from funext (σ.map_vecMul A ξ)]

theorem pow_moment (h : IsKatz X μ) (hm : IsPow X.conn μ m) (t : IsTest (Set.univ.pi fun _ => punct X.conn) U) (Q) :
    integ m (U.indicator (poly X Q)) = eis X std Q U := by
  induction Q using MvPolynomial.induction_on' with
  | add Q R a b =>
    rw [show poly X (Q + R) = poly X Q + poly X R by ext; simp [poly], Set.indicator_add', _root_.map_add, a, b]
    simp only [eis, theta_add q (form_std _) (fair_range_kr_one_four t), _root_.map_add, add_div]
  | monomial r c =>
    rw [show MvPolynomial.monomial r c = .C c * mon r by simp [MvPolynomial.monomial_eq, mon],
      show poly X (.C c * mon r) = fun y => X.ι c * poly X (mon r) y by ext; simp [poly], meas_mul, eis, theta_smul, _root_.map_mul, mul_div_assoc]
    refine congrArg _ (integ_eq hm.dist (eis_dist q (form_std _) (fun _ => fair_range_kr_one_four) (mon r)) t (continuous_poly X _).continuousOn fun y hy => ?_)
    have T (i : J) := (tendsto_id (x := (atTop : Filter ℕ))).prodMap ((show Continuous fun (x : J → Af E) (_ : Unit) => x i by fun_prop).tendsto y)
    have pu (i : J) : (fun _ : Unit => y i) ∈ punct X.conn := punct_unit.2 (t.3 hy i trivial)
    have := fun i => Tendsto.comp (dens_one q h (pu i) fun _ => r i) (T i)
    simp only [Function.comp_def, Prod.map, id] at this
    refine (tendsto_prod .univ (C := fun i => ‖poly X (mon fun _ : Unit => r i) fun _ => y i‖ * 1) ?_ this).congr' ?_
    · exact fun i z => norm_mul_le_of_le le_rfl (ArtinSoluble.Z.K.Witt.norm_le _)
    filter_upwards [eventually_all.2 fun i => (T i).eventually (eventually_sub ((isOpen_punct _).mem_nhds (pu i)))] with z s
    rw [Finset.prod_mul_distrib, ← SubmonoidClass.coe_finset_prod, ← hm.pi]
    · refine congrArg₂ _ (by simp [eis, theta_box]) (congrArg₂ _ (by simp [poly, mon]) (congrArg _ (congrArg m ?_)))
      ext; simp [box]
    · intro i
      have t := (isTest_box₂ (s i)).image (Homeomorph.funUnique Unit (Af E)) (O' := punct X.conn) fun _ => punct_unit.1
      rwa [Homeomorph.image_eq_preimage_symm] at t

omit q [Nonempty J] in
theorem symbol_dist {P} (hm : IsPow P μ m) (ξ : Matrix J J E) : IsDist (general P (.range ξ)) (symbol P χ m ξ) := by
  unfold symbol; split_ifs with u
  exacts [(hm.dist.image (actHomeomorph P u.unit) fun y => (general_gl u.unit y).1).const_mul _, .zero]

theorem symbol_moment (h : IsKatz X μ) (hm : IsPow X.conn μ m) (ξ : Matrix J J E) (t : IsTest (general X.conn (.range ξ)) U) (Q) :
    integ (symbol X.conn χ m ξ) (U.indicator (poly X Q)) = eis X (fun i => sqf (sg X) (ξ i)) Q U := by
  by_cases u : IsUnit ξ
  · have s : Set.MapsTo (actHomeomorph X.conn u.unit) (general X.conn (.range ξ)) _ := fun y => (general_gl u.unit y).1
    rw [eis_act q u.unit (H' := std) fun i z w => by rw [← squareForm_one_eq_std (sg X), herm_vecMul, ← mul_apply_eq_vecMul, one_mul]; rfl,
      show poly X Q = poly X (subst X u.unit Q) ∘ actHomeomorph X.conn u.unit from funext fun y => (poly_subst q _ Q y).symm,
      integ_map _ _ hm.dist s t (continuous_poly X _).continuousOn fun V _ => dif_pos u, pow_moment q h hm (t.image _ s)]
    rfl
  obtain ⟨f, f0, k⟩ := exists_mulVec_eq_zero_iff.2 (show ξ.det = 0 by simpa [isUnit_iff_isUnit_det] using u)
  rw [show symbol X.conn χ m ξ = 0 from funext fun _ => dif_neg u, eis, theta, ArtinSoluble.L.Op.gauss_degenerate (fun i => isForm_squareForm (sg X) (ξ i))
    ((Submodule.ne_bot_iff _).2 ⟨f, (Submodule.mem_iInf _).2 (congrFun k), f0⟩)]
  simp

omit q [Nonempty J] in
theorem general_anti {P} {Ξ Ξ' : Set (J → E)} (s : Ξ ⊆ Ξ') : general P Ξ' ⊆ general P Ξ := fun _ h => ⟨fun ξ m => h.1 ξ (s m), fun T l => h.2 T (l.trans s)⟩

theorem isSczech (h : IsKatz X μ) : IsSczechRelation X.conn χ μ := by
  have d : IsDist (punct X.conn) μ := fun U V u v d => Subtype.ext <| by
    obtain ⟨m, -, e, -⟩ := h
    rw [Subring.coe_add, e _ u, e _ v, e _ (u.union v), Set.indicator_union_of_disjoint d]; exact m.map_add _ _
  refine ⟨Subtype.ext (by rw [eps_eq q, finitePlace_mk_prime q.rank q.split]; simp), d, fun n => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : Set (Fin n → Af E) → _, IsPow X.conn μ m := (IsDist.exists_pi fun _ => d).imp fun _ h => ⟨h.1, h.2⟩
  refine ⟨m, hm, fun ξ U t => ?_⟩
  obtain _ | n := n
  · obtain rfl : U = ∅ := Set.eq_empty_of_forall_notMem fun y hy => (t.3 hy).1 _ ⟨0, rfl⟩ (by simp [pair])
    simp only [(symbol_dist hm _).empty, mul_zero, Finset.sum_const_zero]
  have e := congrArg (X.ι · / om X ^ Fintype.card (Fin (n + 1)))
    (ArtinSoluble.L.Op.gauss_cob q.rank (not_isReal_sg X) (.refl _) (fun i => isForm_squareForm (sg X) (ξ i)) (fair_range_kr_four_of_general t) 1 1)
  simp only [map_sum, _root_.map_zero, zero_div, Finset.sum_div] at e
  refine Subtype.ext ((map_sum (Witt p).subtype _ _).trans ((Fintype.sum_congr _ _ fun i => ?_).trans e))
  have t' := t.mono (general_anti (Set.range_comp_subset_range i.succAbove ξ))
  have := symbol_moment q h hm (.of (ξ ∘ i.succAbove)) t' 1
  rw [show poly X (1 : MvPolynomial (Fin (n + 1)) ℂ) = 1 by ext; simp [poly], integ_one (symbol_dist hm (.of (ξ ∘ i.succAbove))) t'] at this
  simp only [_root_.map_mul, _root_.map_pow, _root_.map_neg, _root_.map_one, mul_div_assoc]
  exact congrArg _ this

end ArtinAllFields.Kron.KroneckerKatzMeasure
