import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.LocalParameters
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open Matrix Filter Topology Set
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.ResidueDiscFormalGroup
set_option linter.unusedSectionVars false
variable {J J' : Type} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}
  {L L' : Submodule ℤ (J → ℂ)} {L₁ : Submodule ℤ (J' → ℂ)} {H : Matrix J J ℂ} {θ F G : (J → ℂ) → ℂ} {x y : J → ℂ} {δ : ℂ}
  [Gd ι L] {s : J → (J → ℂ) → ℂ} {K : ℕ}
open MvPolynomial

variable (ι) in
def small : Ideal (complexPadicIntegers ι) := ⟨⟨⟨{a | ‖ι a‖ < 1}, add_lt⟩, by simp⟩, fun a _ h => (mul_le a.2).trans_lt h⟩
theorem mem_small {a} : a ∈ small ι ↔ ‖ι a‖ < 1 := .rfl
instance : (small ι).IsPrime := ⟨by simp [Ideal.eq_top_iff_one, mem_small], fun {a b} => by
  simp only [mem_small, Subring.coe_mul, map_mul, norm_mul]; contrapose!; exact fun h => one_le_mul_of_one_le_of_one_le h.1 h.2⟩

variable (ι L)
def stalk := stalkAt ι (zero_tors (L := L))
def aug : Ideal (stalk ι L) := RingHom.ker ((Pi.evalRingHom _ 0).comp (stalk ι L).val.toRingHom)
def ord (K : ℕ) : Ideal (stalk ι L) := aug ι L ^ K ⊔ (small ι).map (algebraMap _ _)
variable {ι L} {f : stalk ι L}
theorem mem_aug : f ∈ aug ι L ↔ f.1 0 = 0 := .rfl
theorem reg (f : stalk ι L) : At ι L 0 f := f.2
def At.el (h : At ι L 0 G) : stalk ι L := ⟨G, h⟩
@[simp] theorem coe_stalkElement (h : At ι L 0 G) : h.el.1 = G := rfl
def At.val (h : At ι L x G) : complexPadicIntegers ι := ⟨G x, h.le⟩
@[simp] theorem coe_val (h : At ι L x G) : h.val.1 = G x := rfl
@[scoped simp] theorem algebraMap_ints_eq_coe (a : complexPadicIntegers ι) : algebraMap _ ℂ a = a := rfl
theorem sub_aug (f : stalk ι L) : f - algebraMap _ _ (reg f).val ∈ aug ι L := sub_self (f.1 0)

theorem exists_sq {f f' : stalk ι L} (z : f.1 0 = f'.1 0) (d : dd f.1 = dd f'.1) :
    ∃ g t : J → stalk ι L, (∀ a, g a ∈ aug ι L ∧ t a ∈ aug ι L) ∧ f = f' + ∑ a, g a * t a := by
  have T := par ι L
  obtain ⟨g, hg, e⟩ := T.span ((reg f).sub (reg f'))
  have := differential_eq_vecMul_of_sum (G := fun z => f.1 z - f'.1 z) hg T.reg T.zero e
  rw [differentialAtZero_sub (reg f) (reg f'), d, sub_self] at this
  exact ⟨fun a => (hg a).el, fun a => (T.reg a).el, fun a => ⟨congrFun (eq_zero_of_vecMul_eq_zero T.ne this.symm) a, T.zero a⟩, by ext; simp [← e, z]⟩

variable (ι L s) in
structure Coords : Prop where
  reg : ∀ a, At ι L 0 (s a)
  zero : ∀ a, s a 0 = 0
  span : ∀ {G}, At ι L 0 G → ∃ c : J → complexPadicIntegers ι, dd G = (fun a => (c a).1) ᵥ* of fun a => dd (s a)

theorem Par.coords (T : Par ι L) : Coords ι L T.t :=
  ⟨T.reg, T.zero, fun a => (T.span a).elim fun _ h => ⟨fun a => (h.1 a).val, differential_eq_vecMul_of_sum h.1 T.reg T.zero h.2⟩⟩

theorem slope_lim (h : At ι L 0 G) (z : G 0 = 0) (v : J → ℂ) : Tendsto (fun e : ℂ => G (e • v) / e) (𝓝[≠] 0) (𝓝 (dd G ⬝ᵥ v)) := by
  simpa [fderiv_eq, z, div_eq_inv_mul] using (h.diff.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero

theorem pow_lim (h : f ∈ aug ι L ^ (K + 1)) (v : J → ℂ) : Tendsto (fun e : ℂ => f.1 (e • v) / e ^ K) (𝓝[≠] 0) (𝓝 0) := by
  induction K generalizing f with
  | zero =>
    rw [zero_add, pow_one, mem_aug] at h
    simpa [h, Function.comp_def] using (reg f).diff.continuousAt.tendsto.comp ((tendsto_id'.2 (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := {0}ᶜ))).zero_smul_const v)
  | succ K ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by simpa [add_div] using ha.add hb
    simpa [div_mul_div_comm, pow_succ] using (ih ha).mul (slope_lim (reg b) hb v)

namespace Coords
variable (h : Coords ι L s)
include h

def poly : MvPolynomial J (complexPadicIntegers ι) →ₐ[complexPadicIntegers ι] stalk ι L := aeval fun a => (h.reg a).el

theorem ne : jac s ≠ 0 := by
  choose c e using fun a => h.span ((par ι L).reg a)
  exact right_ne_zero_of_mul (a := (of fun a b => (c a b).1).det) (by rw [jac, ← det_mul]; exact (congrArg det (funext e)).symm.trans_ne (par ι L).ne)

theorem linear (f : stalk ι L) : ∃ (c : J → complexPadicIntegers ι) (g t : J → stalk ι L), (∀ a, g a ∈ aug ι L ∧ t a ∈ aug ι L) ∧
    f - algebraMap _ _ (ResidueDiscFormalGroup.reg f).val = ∑ a, c a • (h.reg a).el + ∑ a, g a * t a := by
  obtain ⟨c, e⟩ := h.span (ResidueDiscFormalGroup.reg f)
  refine ⟨c, exists_sq (by simp [h.zero]) ((differential_sub_const (G := f.1) (δ := f.1 0)).trans ?_)⟩
  rw [e, show (∑ a, c a • (h.reg a).el).1 = fun z => ∑ a, c a * s a z by ext; simp [Subring.smul_def], differentialAtZero_sum fun a => (h.reg a).smul (c a).2]
  ext; simp [differentialAtZero_const_mul (h.reg _), vecMul, dotProduct]

theorem nakayama : ∃ u, At ι L 0 u ∧ u 0 = 1 ∧ ∀ {G}, At ι L 0 G → ∃ g : J → _, (∀ a, At ι L 0 (g a)) ∧ ∀ z, u z * (G z - G 0) = ∑ a, g a z * s a z := by
  have T := par ι L
  have fg : (aug ι L).FG := by
    rw [show aug ι L = .span (range fun a => (T.reg a).el) from le_antisymm (fun f z => (T.span (ResidueDiscFormalGroup.reg f)).elim fun g k =>
      Ideal.mem_span_range_iff_exists_fun.2 ⟨fun a => (k.1 a).el, by ext; simp [← k.2, mem_aug.1 z]⟩) (Ideal.span_le.2 (range_subset_iff.2 T.zero))]
    exact Submodule.fg_span (finite_range _)
  obtain ⟨u, u1, k⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := aug ι L) (N := Ideal.span (range fun a => (h.reg a).el)) fg le_rfl fun f z => by
    obtain ⟨c, g, t, m, e⟩ := h.linear f
    rw [show (ResidueDiscFormalGroup.reg f).val = 0 from Subtype.ext z, map_zero, sub_zero] at e
    rw [e]
    exact Submodule.add_mem_sup (sum_mem fun a _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨a, rfl⟩)) (sum_mem fun a _ => Ideal.mul_mem_mul (m a).1 (m a).2)
  refine ⟨u, u.2, sub_eq_zero.1 (mem_aug.1 u1), fun a => ?_⟩
  obtain ⟨g, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (k ⟨_, sub_aug a.el, rfl⟩)
  exact ⟨_, fun a => ResidueDiscFormalGroup.reg (g a), fun z => by simpa using congrArg (·.1 z) e.symm⟩

theorem expand (K : ℕ) (f : stalk ι L) : ∃ P, f - h.poly P ∈ aug ι L ^ (K + 1) := by
  induction K generalizing f with
  | zero => exact ⟨C (ResidueDiscFormalGroup.reg f).val, by simpa using sub_aug f⟩
  | succ K ih =>
    choose P hP using ih
    obtain ⟨c, g, t, m, e⟩ := h.linear f
    use C (ResidueDiscFormalGroup.reg f).val + ∑ a, c a • X a + ∑ a, P (g a) * P (t a)
    rw [map_add, map_add, add_assoc (h.poly _), ← sub_sub, algHom_C, e, show h.poly (∑ a, c a • X a) = ∑ a, c a • (h.reg a).el by simp [poly],
      add_sub_add_left_eq_sub, map_sum, ← Finset.sum_sub_distrib, pow_succ]
    refine sum_mem fun a _ => ?_
    convert add_mem (Ideal.mul_mem_mul (hP (g a)) (m a).2) (Ideal.mul_mem_mul (hP (t a)) (sub_mem (m a).1 (Ideal.pow_le_self K.succ_ne_zero (hP (g a))))) using 1
    rw [map_mul]; ring

theorem unique {P} (m : h.poly P ∈ aug ι L ^ K) : P ∈ idealOfVars J (complexPadicIntegers ι) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    specialize ih (Ideal.pow_le_pow_right K.le_succ m)
    suffices homogeneousComponent K P = 0 by
      rw [CompatibilityTheory.MvPolynomial.mem_pow_idealOfVars_iff'] at ih ⊢
      exact fun d l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (ih d) fun e => by simpa [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, e] using congrArg (coeff d) this
    refine MvPolynomial.funext fun w => Subtype.ext ?_
    obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h.ne.isUnit) fun a => w a
    have hv a : dd (s a) ⬝ᵥ v = w a := congrFun hv a
    rw [map_zero]
    refine tendsto_nhds_unique ?_ (pow_lim m v)
    simp only [CompatibilityTheory.MvPolynomial.homogeneousComponent_apply, Finset.sum_filter, poly, aeval_def, CompatibilityTheory.MvPolynomial.eval₂_eq', map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_div]
    refine tendsto_finsetSum _ fun d hd => ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ((mem_pow_idealOfVars_iff _ _).1 ih d hd)
    have := ((tendsto_finsetProd .univ fun a _ => (slope_lim (h.reg a) (h.zero a) v).pow (d a)).const_mul (P.coeff d).1).mul ((tendsto_id'.2 nhdsWithin_le_nhds).pow j)
    refine (this.congr' (eventually_mem_nhdsWithin.mono fun e (he : e ≠ 0) => ?_)).trans_eq ?_
    · simp [div_pow, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, hj, pow_add]; field_simp
    · by_cases j0 : j = 0 <;> simp [hj, j0, hv, eval_monomial]

theorem unique_mod {P} {𝔟 : Ideal (MvPolynomial J (complexPadicIntegers ι))} (m : h.poly P ∈ aug ι L ^ K ⊔ 𝔟.map h.poly.toRingHom) : P ∈ idealOfVars J (complexPadicIntegers ι) ^ K ⊔ 𝔟 := by
  rw [sup_comm, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_map, Ideal.mem_map_iff_of_surjective] at m
  · obtain ⟨Q, hQ, e⟩ := m
    exact Submodule.mem_sup.2 ⟨P - Q, h.unique (by rw [map_sub]; exact Ideal.Quotient.eq.1 e.symm), Q, hQ, by simp⟩
  · exact Ideal.Quotient.mk_surjective.forall.2 fun f => (h.expand K f).imp fun P m => (Ideal.Quotient.eq.2 (Ideal.pow_le_pow_right K.le_succ m)).symm

theorem eq_zero {u : J → complexPadicIntegers ι} (hu : ∀ a, ‖ι (u a)‖ < 1) {c : complexPadicIntegers ι} (g : J → stalk ι L)
    (m : ∀ K : ℕ, algebraMap _ _ c - ∑ a, g a * ((h.reg a).el - algebraMap _ _ (u a)) ∈ aug ι L ^ K) : c.1 = 0 := by
  refine (map_eq_zero ι).1 (norm_le_zero_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg fun a => ι (u a)) ((pi_norm_lt_iff one_pos).2 hu)) fun K => ?_))
  obtain ⟨P, hP, Q, hQ : eval u Q = 0, e⟩ := Submodule.mem_sup.1 <| h.unique_mod (P := C c) (𝔟 := RingHom.ker (eval u)) <| by
    rw [algHom_C]
    refine Submodule.mem_sup.2 ⟨_, m K, _, ?_, sub_add_cancel _ _⟩
    refine sum_mem fun a _ => Ideal.mul_mem_left _ _ ?_
    convert Ideal.mem_map_of_mem h.poly.toRingHom (I := RingHom.ker (eval u)) (x := X a - C (u a)) (by simp) using 1
    simp [poly]
  rw [show c = eval u P by simpa [hQ] using congrArg (eval u) e.symm, eval_eq']
  push_cast
  refine sum_le (by positivity) fun d hd => (mul_le (P.coeff d).2).trans (le_trans ?_
    (pow_le_pow_of_le_one (norm_nonneg _) ((pi_norm_lt_iff one_pos).2 hu).le ((mem_pow_idealOfVars_iff _ _).1 hP d hd)))
  simp only [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, map_prod, norm_prod, map_pow, norm_pow]
  gcongr with a; exact norm_le_pi_norm (fun a => ι (u a)) a

theorem mem_ord {P} : h.poly P ∈ ord ι L K ↔ K ≤ (P.map (Ideal.Quotient.mk (small ι))).toMvPowerSeries.order := by
  have e : (small ι).map (algebraMap _ (stalk ι L)) = ((small ι).map C).map h.poly.toRingHom := by rw [Ideal.map_map, ← h.poly.comp_algebraMap]; rfl
  trans P ∈ idealOfVars J (complexPadicIntegers ι) ^ K ⊔ (small ι).map C
  · rw [ord, e]
    refine ⟨h.unique_mod, fun m => SetLike.le_def.1 ?_ (Ideal.mem_map_of_mem h.poly.toRingHom m)⟩
    rw [Ideal.map_sup, Ideal.map_pow]
    exact sup_le_sup_right (Ideal.pow_right_mono (Ideal.map_le_of_le_comap (Ideal.span_le.2 (range_subset_iff.2 fun a => by simp [poly, mem_aug, h.zero]))) _) _
  have := Ideal.comap_map_of_surjective' _ (map_surjective _ (Ideal.Quotient.mk_surjective (I := small ι))) (idealOfVars J (complexPadicIntegers ι) ^ K)
  rw [ker_map, Ideal.mk_ker, Ideal.map_pow, Ideal.map_span, ← range_comp] at this
  simp only [Function.comp_def, map_X] at this
  rw [← this, Ideal.mem_comap, mem_pow_idealOfVars_iff']
  exact ⟨fun k => MvPowerSeries.nat_le_order k, fun k d l => MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.2 l).trans_le k)⟩
end Coords

theorem ord_of_pow {M N : ℕ} (l : M * K < N) (l' : K ≤ N) (m : f ^ M ∈ ord ι L N) : f ∈ ord ι L K := by
  have h := (par ι L).coords
  obtain ⟨P, e⟩ := h.expand N f
  have k {K} (l : K ≤ N) (M : ℕ) : f ^ M ∈ ord ι L K ↔ h.poly (P ^ M) ∈ ord ι L K := by
    simp only [← Ideal.Quotient.eq_zero_iff_mem, map_pow, (Ideal.Quotient.eq (I := ord ι L K)).2 (Ideal.mem_sup_left (Ideal.pow_le_pow_right (by omega) e))]
  rw [← pow_one f, k l', pow_one, h.mem_ord]
  rw [k le_rfl, h.mem_ord, map_pow, MvPolynomial.coe_pow] at m
  generalize (P.map (Ideal.Quotient.mk (small ι))).toMvPowerSeries = F at m ⊢
  have (M : ℕ) : (F ^ M).order = M * F.order := by
    induction M with
    | zero => simp [MvPowerSeries.order]
    | succ M ih => simp [pow_succ, MvPowerSeries.order_mul, ih, add_mul]
  by_contra! n
  exact l.not_ge (by exact_mod_cast (m.trans (this M).le).trans (mul_le_mul' le_rfl n.le))

theorem small_of_ord (m : ∀ K, f ∈ ord ι L K) : ∀ᶠ y in specialFibreZariskiNhds ι L 0, ‖ι (f.1 y)‖ < 1 := by
  obtain ⟨R, _, π, surj, ker⟩ : ∃ (R : Type) (_ : CommRing R) (π : stalk ι L →+* R), Function.Surjective π ∧ ∀ f, π f = 0 ↔ ∀ᶠ y in specialFibreZariskiNhds ι L 0, ‖ι (f.1 y)‖ < 1 := by
    let N : Ideal (stalk ι L) :=
      { carrier := {f | ∀ᶠ y in specialFibreZariskiNhds ι L 0, ‖ι (f.1 y)‖ < 1}
        zero_mem' := by simp
        add_mem' := fun a b => by rw [mem_setOf_eq] at *; filter_upwards [a, b] with _ using add_lt
        smul_mem' := fun a _ b => ((reg a).ev.and b).mono fun _ h => (mul_le h.1.le).trans_lt h.2 }
    exact ⟨_ ⧸ N, inferInstance, Ideal.Quotient.mk N, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have eq {f g : stalk ι L} (h : ∀ᶠ y in specialFibreZariskiNhds ι L 0, f.1 y = g.1 y) : π f = π g := by
    rw [← sub_eq_zero, ← map_sub, ker]; exact h.mono fun y e => by simp [e]
  have one {G} (a : At ι L 0 G) (u : ‖ι (G 0)‖ = 1) : ∀ᶠ y in specialFibreZariskiNhds ι L 0, G y ≠ 0 := by
    refine ((a.add (a.const norm_p.le)).inv (unit_of_sub (by simpa only [add_sub_cancel_left] using norm_p) u)).ev.mono fun y k z => (norm_p (ι := ι)).not_ge ?_
    simpa only [z, zero_add, map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero ι).2 (p_ne (p := p))))] using k.le
  have unit (f : stalk ι L) (u : ‖ι (f.1 0)‖ = 1) : IsUnit (π f) := .of_mul_eq_one (π ((reg f).inv u).el) <| by
    rw [← map_mul, ← π.map_one]; exact eq ((one (reg f) u).mono fun _ => mul_inv_cancel₀)
  have sm a (h : a ∈ small ι) : π.comp (algebraMap _ _) a = 0 := (ker _).2 (.of_forall fun _ => h)
  have : IsNoetherianRing R := by
    obtain ⟨c, c0⟩ := exists_tube ι (zero_tors (L := L))
    obtain ⟨S, hS⟩ := (facts ι L).fg c
    let res : stalk ι L →ₐ[complexPadicIntegers ι] c.gen → ℂ := Pi.algHom _ _ fun z => (Pi.evalAlgHom _ _ z.1).comp (stalk ι L).val
    have le : c.ring ≤ res.range := Algebra.adjoin_le (image_subset_iff.2 fun G h => ⟨(at_ind h c0).el, funext fun z => indicator_of_mem z.2 G⟩)
    choose g hg using fun a : S => res.mem_range.1 (le (hS ▸ Algebra.subset_adjoin a.2))
    have le : c.ring ≤ (res.comp (aeval g)).range := hS ▸ Algebra.adjoin_le fun a h => ⟨X ⟨a, h⟩, by simp [hg]⟩
    have : (small ι).IsMaximal := Ideal.isMaximal_iff.2 ⟨by simp [mem_small], fun I a _ n h => by
      have u : ‖ι a‖ = 1 := eq_of_le_of_not_lt a.2 n
      convert I.mul_mem_left ⟨a.1⁻¹, show ‖ι a.1⁻¹‖ ≤ 1 by simp [u]⟩ h; ext; simp [ne_of_norm u]⟩
    have : IsNoetherianRing (complexPadicIntegers ι ⧸ small ι) := letI := Ideal.Quotient.field (small ι); inferInstance
    let φ := eval₂Hom (Ideal.Quotient.lift (small ι) _ sm) (π ∘ g)
    refine (isNoetherianRing_iff_ideal_fg R).2 fun I => ?_
    suffices I ≤ (I.comap φ).map φ from Ideal.map_comap_le.antisymm this ▸ Ideal.FG.map (IsNoetherian.noetherian _) φ
    refine surj.forall.2 fun f hf => ?_
    obtain ⟨u, per, fn, u1, k⟩ := (reg f).denom c0
    obtain ⟨P, hP⟩ := le (Algebra.subset_adjoin ⟨_, k, rfl⟩)
    have : φ (P.map (Ideal.Quotient.mk _)) = π (at_of_fn fn c0 per).el * π f := by
      rw [← map_mul, eval₂Hom_map_hom]
      exact (map_aeval g π P).symm.trans <| eq <| (one (at_ind fn c0) (by rwa [indicator_of_mem (c.tube_subset_gen c0)])).mono
        fun y n => congrFun hP ⟨y, mem_of_indicator_ne_zero n⟩
    rw [← Ideal.unit_mul_mem_iff_mem _ (unit (at_of_fn fn c0 per).el u1), ← this]
    exact Ideal.mem_map_of_mem _ (by rw [Ideal.mem_comap, this]; exact I.mul_mem_left _ hf)
  obtain ⟨⟨_, h⟩, e⟩ := (((aug ι L).map π).mem_iInf_smul_pow_eq_bot_iff (π f)).1 <| Ideal.mem_iInf.2 fun K => by
    have := Ideal.mem_map_of_mem π (m K)
    rw [ord, Ideal.map_sup, Ideal.map_pow, Ideal.map_map, (Ideal.map_eq_bot_iff_le_ker (π.comp _)).2 sm] at this
    simpa using this
  obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective π surj).1 h
  exact (ker f).1 ((unit (1 - r) (by simp [mem_aug.1 hr])).mul_right_eq_zero.1 (by simpa [sub_mul, sub_eq_zero] using e.symm))

end ArtinSoluble.Z.K.ResidueDiscFormalGroup
