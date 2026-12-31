import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalStatements
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.FlatSections
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} (𝔣 : Fam n v)
abbrev LL := ∀ i, GL (𝔣.β.B i) (Fv F v)
def dl : Representation ℂ (LL 𝔣) 𝔣.Y where
  toFun b := PiTensorProduct.map fun i => (𝔣.δ i).π (b i)
  map_one' := by simp only [Pi.one_apply, map_one]; exact PiTensorProduct.map_one
  map_mul' a b := by simp only [Pi.mul_apply, map_mul]; exact PiTensorProduct.map_mul _ _
theorem tensorRep_apply₂ (b : LL 𝔣) : dl 𝔣 b = PiTensorProduct.map fun i => (𝔣.δ i).π (b i) := rfl
def tB (μ : Fin n → ℤ) : LL 𝔣 := fun i =>
  ⟨diagonal fun a => (unif v ^ μ a.1).val, diagonal fun a => ((unif v ^ μ a.1)⁻¹).val,
    by simp only [diagonal_mul_diagonal, Units.mul_inv, diagonal_one],
    by simp only [diagonal_mul_diagonal, Units.inv_mul, diagonal_one]⟩
theorem tB_val_eq_diagonal_unif_zpow (μ : Fin n → ℤ) (i) : (tB 𝔣 μ i).val = diagonal fun a => (unif v ^ μ a.1).val := rfl
theorem dl_tprod_eq_tprod_apply (b : LL 𝔣) (x) : dl 𝔣 b (PiTensorProduct.tprod ℂ x) =
    PiTensorProduct.tprod ℂ fun i => (𝔣.δ i).π (b i) (x i) := PiTensorProduct.map_tprod _ _
theorem cof_tprod (y x) : 𝔣.cof y (PiTensorProduct.tprod ℂ x) = ∏ i, (𝔣.δ i).ip (y i) (x i) := by
  simp [Fam.cof]
theorem norm_inner_le_add_re_self {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SqInt v ι) (y x : δ.V) :
    ‖δ.ip y x‖ ≤ (δ.ip y y).re + (δ.ip x x).re := by
  have H : ∀ u : ℂ, 0 ≤ (δ.ip (y + u • x) (y + u • x)).re := fun u => by
    by_cases h : y + u • x = 0
    · simp [h]
    · exact (δ.ip_pos _ h).le
  have h1 := H 1; have h2 := H (-1); have h3 := H Complex.I; have h4 := H (-Complex.I)
  have i0 : (δ.ip x x).im = 0 := by
    have := congrArg Complex.im (δ.ip_symm x x); simp at this; linarith
  simp only [map_add, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, map_smul,
    δ.ip_symm y x] at h1 h2 h3 h4
  simp [i0] at h1 h2 h3 h4
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  cases abs_cases (δ.ip y x).re <;> cases abs_cases (δ.ip y x).im <;> linarith
theorem cof_bdd (y) (w : 𝔣.Y) : ∃ C : ℝ, ∀ b, ‖𝔣.cof y (dl 𝔣 b w)‖ ≤ C := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    refine ⟨‖r‖ * ∏ i, (((𝔣.δ i).ip (y i) (y i)).re + ((𝔣.δ i).ip (x i) (x i)).re), fun b => ?_⟩
    rw [map_smul, map_smul, dl_tprod_eq_tprod_apply, cof_tprod, norm_smul, norm_prod]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
      (norm_nonneg _)
    simpa [(𝔣.δ i).ip_inv] using norm_inner_le_add_re_self (𝔣.δ i) (y i) ((𝔣.δ i).π (b i) (x i))
  | add a b ha hb =>
    obtain ⟨C, hC⟩ := ha; obtain ⟨C', hC'⟩ := hb
    exact ⟨C + C', fun g => by
      rw [map_add, map_add]; exact (norm_add_le _ _).trans (add_le_add (hC g) (hC' g))⟩
theorem tensorRep_eventually_fixes (w : 𝔣.Y) : ∀ᶠ b in 𝓝 (1 : LL 𝔣), dl 𝔣 b w = w := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    have : ∀ᶠ b in 𝓝 (1 : LL 𝔣), ∀ i, (𝔣.δ i).π (b i) (x i) = x i := eventually_all.2 fun i =>
      ((continuous_apply i).tendsto' (1 : LL 𝔣) 1 rfl).eventually (p := fun g => (𝔣.δ i).π g (x i) = x i)
        (((𝔣.δ i).smooth (x i)).mem_nhds (by simp))
    exact this.mono fun b hb => by rw [map_smul, dl_tprod_eq_tprod_apply]; simp only [hb]
  | add a b ha hb => filter_upwards [ha, hb] with g h h'; rw [map_add, h, h']
theorem ann_prod {R Y ι : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup Y] [Module ℂ Y] [Fintype ι]
    (Φ : R →ₐ[ℂ] Module.End ℂ Y) (x : ι → R) (W : Submodule ℂ Y)
    (h : ∀ i, ∃ p : Polynomial ℂ, p.Monic ∧ ∀ y, Polynomial.aeval (Φ (x i)) p y ∈ W) :
    ∃ p : Polynomial ℂ, p.Monic ∧ ∀ y, Polynomial.aeval (Φ (∏ i, x i)) p y ∈ W := by
  let I : Ideal R :=
    { carrier := {a | ∀ y, Φ a y ∈ W}
      zero_mem' := fun y => by simp
      add_mem' := fun a b y => by rw [map_add]; exact W.add_mem (a y) (b y)
      smul_mem' := fun c a h y => by rw [smul_eq_mul, mul_comm, map_mul]; exact h _ }
  have k : ∀ (a : R) (p : Polynomial ℂ), Polynomial.aeval (Ideal.Quotient.mkₐ ℂ I a) p = 0 ↔
      ∀ y, Polynomial.aeval (Φ a) p y ∈ W := fun a p => by
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply]
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨p, hp, e⟩ := IsIntegral.prod (R := ℂ) (s := Finset.univ) (fun i => Ideal.Quotient.mkₐ ℂ I (x i))
    fun i _ => let ⟨p, hp, e⟩ := h i; ⟨p, hp, (k _ p).2 e⟩
  rw [← map_prod] at e
  exact ⟨p, hp, (k _ p).1 e⟩
theorem aeval_inter {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : V →ₗ[ℂ] W) {T : Module.End ℂ V} {T' : Module.End ℂ W} (h : ∀ x, T' (A x) = A (T x))
    (p : Polynomial ℂ) (x : V) : Polynomial.aeval T' p (A x) = A (Polynomial.aeval T p x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval T), Polynomial.aeval_X,
      Polynomial.aeval_X, Module.End.mul_apply, Module.End.mul_apply, h, ih]
theorem tensorRep_mulSingle_tprod_update (i) (g) (x) (y : (𝔣.δ i).V) :
    dl 𝔣 (Pi.mulSingle i g) (PiTensorProduct.tprod ℂ (Function.update x i y)) =
      PiTensorProduct.tprod ℂ (Function.update x i ((𝔣.δ i).π g y)) := by
  rw [dl_tprod_eq_tprod_apply]; congr 1; funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]
theorem exists_annihilator_bound_of_casselman (hc : CasselmanCriterionGL v) (hm : StMod n v) (μ : Fin n → ℤ) (i) : ∃ B,
    AnnBd (𝔣.δ i).π (unipotentRadicalGL (fun a => μ a.1) (Fv F v)) (tB 𝔣 μ i) B :=
  let ⟨c, h, _⟩ := hm.2 _ (fun a : 𝔣.β.B i => μ a.1) (tB 𝔣 μ i) rfl
  ⟨_, hc _ (𝔣.δ i) _ _ c rfl h⟩
theorem exists_aeval_dl_tB_mem_span_radGL_sub (hc : CasselmanCriterionGL v) (hm : StMod n v) (μ : Fin n → ℤ) : ∃ p : Polynomial ℂ, p.Monic ∧
    ∀ y, Polynomial.aeval (dl 𝔣 (tB 𝔣 μ)) p y ∈ Submodule.span ℂ {x | ∃ u : LL 𝔣,
      (∀ i, u i ∈ unipotentRadicalGL (fun a => μ a.1) (Fv F v)) ∧ ∃ y', x = dl 𝔣 u y' - y'} := by
  let φ : Multiplicative 𝔣.Ch →* LL 𝔣 :=
    { toFun := fun e i => tB 𝔣 μ i ^ e.toAdd i
      map_one' := by funext i; simp
      map_mul' := fun a b => by funext i; simp [_root_.zpow_add] }
  let ρ : Representation ℂ (Multiplicative 𝔣.Ch) 𝔣.Y := (dl 𝔣).comp φ
  let e : Fin 𝔣.β.r → Multiplicative 𝔣.Ch := fun i => .ofAdd (Pi.single i 1)
  have e1 : ρ.asAlgebraHom (∏ i, MonoidAlgebra.of ℂ _ (e i)) = dl 𝔣 (tB 𝔣 μ) := by
    rw [← map_prod, Representation.asAlgebraHom_of]
    change dl 𝔣 (φ _) = _
    congr 1; funext i
    change tB 𝔣 μ i ^ (∏ i, e i).toAdd i = _
    simp [e, toAdd_prod, Pi.single_apply]
  rw [← e1]
  refine ann_prod _ _ _ fun i => ?_
  obtain ⟨B, p, hp, -, h⟩ := exists_annihilator_bound_of_casselman 𝔣 hc hm μ i
  have e2 : ρ (e i) = dl 𝔣 (Pi.mulSingle i (tB 𝔣 μ i)) := by
    change dl 𝔣 (φ _) = _
    congr 1; funext j
    change tB 𝔣 μ j ^ (e i).toAdd j = _
    by_cases h : j = i
    · subst h; simp [e]
    · simp [e, h]
  refine ⟨p, hp, fun y => ?_⟩
  rw [Representation.asAlgebraHom_of, e2]
  induction y using PiTensorProduct.induction_on with
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul_tprod r x =>
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    let A := (PiTensorProduct.tprod ℂ (s := fun j => (𝔣.δ j).V)).toLinearMap x i
    have : PiTensorProduct.tprod ℂ x = A (x i) := by simp [A]
    rw [this, aeval_inter A (fun y => tensorRep_mulSingle_tprod_update 𝔣 i _ x y)]
    refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_) (Submodule.mem_map_of_mem (h _))
    rintro _ ⟨u, hu, y, rfl⟩
    refine Submodule.subset_span ⟨Pi.mulSingle i u, fun j => ?_, A y, ?_⟩
    · by_cases h : j = i
      · subst h; simpa using hu
      · simp [h]
    · rw [map_sub]; exact congrArg (· - A y) (tensorRep_mulSingle_tprod_update 𝔣 i u x y).symm
theorem exists_eig {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (s : Multiset ℂ)
    {x : V} (hx : x ≠ 0) (h : Polynomial.aeval T (s.map fun a => Polynomial.X - Polynomial.C a).prod x = 0) :
    ∃ (a : ℂ) (y : V), y ≠ 0 ∧ T y = a • y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd (by simpa using h) hx
  | cons a s ih =>
    by_cases e : Polynomial.aeval T (s.map fun a => Polynomial.X - Polynomial.C a).prod x = 0
    · exact ih e
    · rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply] at h
      exact ⟨a, _, e, by simpa [sub_eq_zero] using h⟩
theorem exists_tensorRep_central_scalar (hc : CasselmanCriterionGL v) (hm : StMod n v) (l : 𝔣.Ch) :
    ∃ ω : ℂ, ω ≠ 0 ∧ ∀ y, dl 𝔣 (tB 𝔣 (𝔣.up l)) y = ω • y := by
  have H : ∀ i, ∃ ω : ℂ, ω ≠ 0 ∧ ∀ y, (𝔣.δ i).π (tB 𝔣 (𝔣.up l) i) y = ω • y := fun i => by
    obtain ⟨B, p, hp, -, h⟩ := exists_annihilator_bound_of_casselman 𝔣 hc hm (𝔣.up l) i
    have u : ∀ a : 𝔣.β.B i, 𝔣.up l a.1 = l i := fun a => congrArg l a.2
    obtain ⟨x, hx⟩ := have := (𝔣.δ i).irr.1; exists_ne (0 : (𝔣.δ i).V)
    have h0 := h x
    rw [Submodule.span_eq_bot.2, Submodule.mem_bot,
      (IsAlgClosed.splits p).eq_prod_roots_of_monic hp] at h0
    · obtain ⟨a, y, hy, e⟩ := exists_eig _ _ hx h0
      have c : ∀ g, g * tB 𝔣 (𝔣.up l) i = tB 𝔣 (𝔣.up l) i * g := fun g => by
        ext a b; simp [tB_val_eq_diagonal_unif_zpow, u, mul_comm]
      rcases (𝔣.δ i).irr.2 (Module.End.eigenspace ((𝔣.δ i).π (tB 𝔣 (𝔣.up l) i)) a) (fun g ξ hξ => by
        rw [Module.End.mem_eigenspace_iff] at hξ ⊢
        rw [← Module.End.mul_apply, ← map_mul, ← c, map_mul, Module.End.mul_apply, hξ, map_smul])
        with e' | e'
      · exact absurd (e' ▸ Module.End.mem_eigenspace_iff.2 e : y ∈ (⊥ : Submodule ℂ _)) hy
      · refine ⟨a, ?_, fun y => Module.End.mem_eigenspace_iff.1 (e' ▸ Submodule.mem_top)⟩
        rintro rfl
        have := congrArg ((𝔣.δ i).π (tB 𝔣 (𝔣.up l) i)⁻¹) e
        rw [← Module.End.mul_apply, ← map_mul] at this
        exact hy (by simpa using this)
    · rintro _ ⟨g, hg, y, rfl⟩
      have : g = 1 := Units.ext (Matrix.ext fun a b => mem_unipotentRadicalGL.1 hg a b (by simp only [u, le_refl]))
      simp [this]
  choose ω h0 h using H
  refine ⟨∏ i, ω i, Finset.prod_ne_zero_iff.2 fun i _ => h0 i, fun y => ?_⟩
  induction y using PiTensorProduct.induction_on with
  | add a b ha hb => rw [map_add, ha, hb, smul_add]
  | smul_tprod r x =>
    rw [map_smul, dl_tprod_eq_tprod_apply, smul_comm]; simp only [h]
    rw [MultilinearMap.map_smul_univ]
end SymplecticTransfer.G4
