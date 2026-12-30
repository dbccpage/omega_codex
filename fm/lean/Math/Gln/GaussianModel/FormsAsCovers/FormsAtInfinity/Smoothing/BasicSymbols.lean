import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.Symbol
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.FibreAction

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Topology Matrix
open scoped ContDiff

variable {n : ℕ} {ι : Type} {x : Point n} {l : ℝ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def gm (x : Point n) : Mat n := .of x.1

def mk (G : Mat n) (p a : Fin n → ℂ) : Point n := (fun i k => G i k, p, a)

lemma gm_apply (i k) : gm x i k = x.1 i k := rfl
@[simp] lemma gm_mk (G : Mat n) (p a) : gm (mk G p a) = G := rfl
@[simp] lemma mk_p (G : Mat n) (p a) : (mk G p a).2.1 = p := rfl
@[simp] lemma mk_a (G : Mat n) (p a) : (mk G p a).2.2 = a := rfl
@[simp] lemma gm_add (u : Point n) : gm (x + u) = gm x + gm u := rfl
@[simp] lemma gm_sub (u : Point n) : gm (x - u) = gm x - gm u := rfl
@[simp] lemma gm_zero : gm (0 : Point n) = 0 := rfl
@[simp] lemma gm_smul (c : ℂ) : gm (c • x) = c • gm x := rfl
@[simp] lemma gm_sum {κ} (s : Finset κ) (u : κ → Point n) : gm (∑ a ∈ s, u a) = ∑ a ∈ s, gm (u a) :=
  map_sum (AddMonoidHom.mk' gm fun _ _ => rfl) _ _

lemma point_ext₂ {u : Point n} (g : gm x = gm u) (p : x.2.1 = u.2.1) (a : x.2.2 = u.2.2) : x = u := Prod.ext g (Prod.ext p a)

@[simp] lemma gm_natAt (ξ) : gm (natAt l x ξ) = gm x * gm ξ := rfl
@[simp] lemma natAt_p (ξ) : (natAt l x ξ).2.1 = (l : ℂ)⁻¹ • gm x *ᵥ ξ.2.1 := funext fun _ => div_eq_inv_mul ..
@[simp] lemma natAt_a (ξ) : (natAt l x ξ).2.2 = (l : ℂ) • ξ.2.2 := rfl
@[simp] lemma gm_tameAt (ξ) : gm (tameAt l x ξ) = gm ξ * gm x + (l : ℂ) • vecMulVec x.2.1 ξ.2.1 := by
  ext; simp [gm, tameAt_apply, Matrix.mul_apply, vecMulVec_apply, mul_assoc]
@[simp] lemma tameAt_p (ξ) : (tameAt l x ξ).2.1 = gm ξ *ᵥ x.2.1 := rfl
@[simp] lemma tameAt_a (ξ) : (tameAt l x ξ).2.2 = (l : ℂ) • ξ.2.2 := rfl

lemma gm_inv (hx : x ∈ dom n) : gm x * (gm x)⁻¹ = 1 := Newton.mul_inv hx
lemma inv_gm (hx : x ∈ dom n) : (gm x)⁻¹ * gm x = 1 := Newton.inv_mul hx

lemma wirtinger_of_hasDerivAt_line {F : Point n → ℂ} {u c} (f : DifferentiableAt ℝ F x)
    (h : HasDerivAt (fun t : ℂ => F (x + t • u)) c 0) (e) : wirtingerDeriv e F x u = if e then 0 else c := by
  have d := h.hasFDerivAt.restrictScalars ℝ
  rw [wirtinger_eq_of_eq_on_line (w := (1 : ℂ)) f d.differentiableAt (by simp), wirtingerDeriv, d.fderiv]
  cases e <;> simp [← mul_assoc]; ring

lemma line_inv (hx : x ∈ dom n) (u : Point n) (k i) :
    HasDerivAt (fun t : ℂ => (gm (x + t • u))⁻¹ k i) (-((gm x)⁻¹ * (gm u * (gm x)⁻¹)) k i) 0 := by
  have t : Filter.Tendsto (fun t : ℂ => x + t • u) (𝓝[≠] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (tendsto_finsetSum univ fun j _ => ((((invEntryCoef k j).smooth x hx).continuousAt.tendsto.comp t).mul_const
    ((gm u * (gm x)⁻¹) j i))).neg.congr' ?_
  filter_upwards [t (isOpen_dom.mem_nhds hx), self_mem_nhdsWithin] with c m (z : c ≠ 0)
  have e : (gm x)⁻¹ = (gm (x + c • u))⁻¹ * ((gm x + c • gm u) * (gm x)⁻¹) := by
    rw [← Matrix.mul_assoc, ← gm_smul, ← gm_add, inv_gm m, Matrix.one_mul]
  rw [Matrix.add_mul, gm_inv hx, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at e
  change -((gm (x + c • u))⁻¹ * (gm u * (gm x)⁻¹)) k i = _
  rw [zero_add, zero_smul, add_zero, congr($e k i)]
  simp [z]

lemma smooth_atom (a : Atom n) : Smooth (atom a l) := fun x hx => by
  have m (e : Bool) (i k : Fin n) : ContDiffAt ℝ ∞ (fun x => mat e x i k) x := by
    cases e; exacts [(gC i k).smooth x hx, (invEntryCoef k i).smooth x hx]
  cases a
  · exact (m _ _ _).div_const _
  · exact (((m _ _ _).mul (m _ _ _)).sub ((m _ _ _).mul (m _ _ _))).div_const _
  · exact contDiffAt_const.mul (.sum fun i _ => (m true _ _).mul ((pC i).smooth x hx))
  · exact ((αC _).smooth x hx).div_const _
  · exact (pC _).smooth x hx

variable [Scale ι]

def AtomFamily₂ (a : Atom n) (z : Pt ι n) : ℂ := atom a (lam z.1) z.2.1

def nat (z : Pt ι n) (s : Fin n → ℂ) : Fin n → ℂ := (lam z.1 : ℂ) • (gm z.2.1)⁻¹ *ᵥ s

lemma gm_nat {z : Pt ι n} (h : z.2.1 ∈ dom n) (s) : gm z.2.1 *ᵥ nat z s = (lam z.1 : ℂ) • s := by
  simp [nat, mulVec_smul, gm_inv h]

lemma gm_field (d) {z : Pt ι n} (h : z.2.1 ∈ dom n) :
    gm (field d z).1 = gm d.1 * gm z.2.1 + gm z.2.1 * (vecMulVec (nat z z.2.1.2.1) d.1.2.1 + gm d.2.1) := by
  simp [field, Matrix.mul_add, mul_vecMulVec, gm_nat h, add_assoc]

@[fun_prop] theorem sym_at (a : Atom n) : Sym (AtomFamily₂ (ι := ι) a) := by
  intro k
  induction k generalizing a with
  | zero => exact ⟨smooth_of_forall_smooth (h := fun i : ι => atom a (lam i)) fun _ => smooth_atom a, fun H => ⟨H, fun z w => w.1.atom a⟩⟩
  | succ k h =>
  refine ⟨h a, fun e d => ?_⟩
  have sum {F : Fin n → Pt ι n → ℂ} (f : ∀ a, IsSymbolUpToOrder k (F a)) : IsSymbolUpToOrder k fun z => ∑ a, F a z := by
    simpa only [Finset.sum_fn] using Finset.sum_induction F (IsSymbolUpToOrder k) (s := univ) (fun _ _ => .add) (.const 0) fun a _ => f a
  suffices ∃ F, IsSymbolUpToOrder k F ∧ ∀ z : Pt ι n, z.2.1 ∈ dom n →
      HasDerivAt (fun t : ℂ => atom a (lam z.1) (z.2.1 + t • (field d z).1)) (F z) 0 by
    obtain ⟨F, f, k⟩ := this
    refine ((IsSymbolUpToOrder.const (if e then 0 else 1)).mul f).congr fun z m => ?_
    refine (der_plain (h := fun i : ι => atom a (lam i)) (fun _ => smooth_atom a) m _ _).trans ?_
    simp [wirtinger_of_hasDerivAt_line ((smooth_atom a).diff m) (k z m)]
  let B (z : Pt ι n) := vecMulVec (nat z z.2.1.2.1) d.1.2.1 + gm d.2.1
  have b (i j : Fin n) : IsSymbolUpToOrder k (B · i j) := ((h (.pi i)).mul (.const _)).add (.const _)
  have inv {z : Pt ι n} (m : z.2.1 ∈ dom n) (j i) : HasDerivAt (fun t : ℂ => (gm (z.2.1 + t • (field d z).1))⁻¹ j i)
      (-((gm z.2.1)⁻¹ * gm d.1 + B z * (gm z.2.1)⁻¹) j i) 0 := by
    convert line_inv m _ j i using 2
    rw [gm_field d m, Matrix.add_mul _ (gm z.2.1 * _), Matrix.mul_assoc, gm_inv m, Matrix.mul_add (gm z.2.1)⁻¹]
    simp only [← Matrix.mul_assoc, inv_gm m, Matrix.one_mul, Matrix.mul_one, B]
  have main (e : Bool) : ∃ (P : Mat n) (Q : Pt ι n → Mat n), (∀ i j, IsSymbolUpToOrder k (Q · i j)) ∧ ∀ z : Pt ι n, z.2.1 ∈ dom n →
      ∀ i j, HasDerivAt (fun t : ℂ => mat e (z.2.1 + t • (field d z).1) i j)
        (∑ a, (P i a * mat e z.2.1 a j + mat e z.2.1 i a * Q z a j)) 0 := by
    cases e
    · refine ⟨gm d.1, B, b, fun z m i j => ?_⟩
      refine ((hasDerivAt_mul_const (gm (field d z).1 i j)).const_add (z.2.1.1 i j)).congr_deriv ?_
      rw [gm_field d m, sum_add_distrib]; rfl
    · refine ⟨-(gm d.1)ᵀ, fun z => -(B z)ᵀ, fun i j => ((IsSymbolUpToOrder.const (-1)).mul (b j i)).congr (by simp),
        fun z m i j => (inv m j i).congr_deriv ?_⟩
      simp [Matrix.mul_apply, mat, gm, sum_add_distrib, mul_comm, add_comm]
  cases a with
  | entry e i j =>
    obtain ⟨P, Q, q, k⟩ := main e
    refine ⟨_, sum fun a => ((IsSymbolUpToOrder.const (P i a)).mul (h (.entry e a j))).add ((h (.entry e i a)).mul (q a j)),
      fun z m => ((k z m i j).div_const _).congr_deriv ?_⟩
    rw [sum_div]; exact sum_congr rfl fun _ _ => by simp only [AtomFamily₂, atom]; ring
  | minor e i j u v =>
    obtain ⟨P, Q, q, k⟩ := main e
    refine ⟨_, sum fun a => (((IsSymbolUpToOrder.const (P i a)).mul (h (.minor e a j u v))).add
      ((IsSymbolUpToOrder.const (P j a)).mul (h (.minor e i a u v)))).add
      (((h (.minor e i j a v)).mul (q a u)).add ((h (.minor e i j u a)).mul (q a v))), fun z m =>
      ((((k z m i u).fun_mul (k z m j v)).fun_sub ((k z m i v).fun_mul (k z m j u))).div_const _).congr_deriv ?_⟩
    simp only [zero_smul, add_zero, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun _ _ => by simp only [AtomFamily₂, atom]; ring
  | pi j =>
    refine ⟨_, (IsSymbolUpToOrder.const (d.2.1.2.1 j)).add ((IsSymbolUpToOrder.const (-1)).mul (sum fun a => (b j a).mul (h (.pi a)))), fun z m =>
      ((HasDerivAt.fun_sum fun i _ => (inv m j i).fun_mul ((hasDerivAt_mul_const ((field d z).1.2.1 i)).const_add
        (z.2.1.2.1 i))).const_mul _).congr_deriv ?_⟩
    simp only [zero_smul, zero_mul, add_zero, sum_add_distrib, neg_mul, sum_neg_distrib, one_mul]
    change _ * (-(_ *ᵥ z.2.1.2.1) j + ((gm z.2.1)⁻¹ *ᵥ (field d z).1.2.1) j) = _ + -(B z *ᵥ nat z z.2.1.2.1) j
    generalize B z = C
    simp [field, nat, add_mulVec, mulVec_add, mulVec_smul, inv_gm m]
    field_simp [lam_ne z.1]; ring
  | alpha j =>
    refine ⟨_, .const (d.1.2.2 j + d.2.1.2.2 j), fun z m =>
      (((hasDerivAt_mul_const ((field d z).1.2.2 j)).const_add (z.2.1.2.2 j)).div_const _).congr_deriv ?_⟩
    simp [field]; field_simp [lam_ne z.1]
  | p j =>
    refine ⟨_, sum fun a => ((IsSymbolUpToOrder.const (d.1.1 j a)).mul (h (.p a))).add ((h (.entry false j a)).mul (.const (d.2.1.2.1 a))),
      fun z m => ((hasDerivAt_mul_const ((field d z).1.2.1 j)).const_add (z.2.1.2.1 j)).congr_deriv ?_⟩
    simp [field, tameAt_apply, natAt_apply, AtomFamily₂, atom, mat, sum_add_distrib, sum_div, div_mul_eq_mul_div]

@[fun_prop] def IsVectorSymbol (s : Pt ι n → Fin n → ℂ) : Prop := ∀ i, Sym fun z => s z i
@[fun_prop] def SymM (A : Pt ι n → Mat n) : Prop := ∀ i k, Sym fun z => A z i k

section
variable {s t : Pt ι n → Fin n → ℂ} {A B : Pt ι n → Mat n} {c : Pt ι n → ℂ}

@[fun_prop] lemma IsVectorSymbol.const (s : Fin n → ℂ) : IsVectorSymbol fun _ : Pt ι n => s := fun _ => .const _
@[fun_prop] lemma SymM.const (A : Mat n) : SymM fun _ : Pt ι n => A := fun _ _ => .const _
@[fun_prop] lemma IsVectorSymbol.add (a : IsVectorSymbol s) (b : IsVectorSymbol t) : IsVectorSymbol fun z => s z + t z := fun i => (a i).add (b i)
@[fun_prop] lemma IsVectorSymbol.sub (a : IsVectorSymbol s) (b : IsVectorSymbol t) : IsVectorSymbol fun z => s z - t z := fun i => (a i).sub (b i)
@[fun_prop] lemma IsVectorSymbol.neg (a : IsVectorSymbol s) : IsVectorSymbol fun z => -s z := fun i => (a i).neg
@[fun_prop] lemma IsVectorSymbol.smul (h : Sym c) (a : IsVectorSymbol s) : IsVectorSymbol fun z => c z • s z := fun i => h.mul (a i)
@[fun_prop] lemma SymM.add (a : SymM A) (b : SymM B) : SymM fun z => A z + B z := fun i k => (a i k).add (b i k)
@[fun_prop] lemma SymM.sub (a : SymM A) (b : SymM B) : SymM fun z => A z - B z := fun i k => (a i k).sub (b i k)
@[fun_prop] lemma SymM.neg (a : SymM A) : SymM fun z => -A z := fun i k => (a i k).neg
@[fun_prop] lemma SymM.smul (h : Sym c) (a : SymM A) : SymM fun z => c z • A z := fun i k => h.mul (a i k)
@[fun_prop] lemma IsVectorSymbol.dot (a : IsVectorSymbol s) (b : IsVectorSymbol t) : Sym fun z => s z ⬝ᵥ t z := .sum _ fun i => (a i).mul (b i)
@[fun_prop] lemma SymM.mulVec (a : SymM A) (b : IsVectorSymbol t) : IsVectorSymbol fun z => A z *ᵥ t z := fun i => IsVectorSymbol.dot (a i) b
@[fun_prop] lemma IsVectorSymbol.vecMul (b : IsVectorSymbol t) (a : SymM A) : IsVectorSymbol fun z => t z ᵥ* A z := fun k => b.dot (a · k)
@[fun_prop] lemma SymM.mul (a : SymM A) (b : SymM B) : SymM fun z => A z * B z := fun i k => IsVectorSymbol.dot (a i) (b · k)
@[fun_prop] lemma IsVectorSymbol.outer (a : IsVectorSymbol s) (b : IsVectorSymbol t) : SymM fun z => vecMulVec (s z) (t z) := fun i k => (a i).mul (b k)

lemma SymM.adjugate (a : SymM A) : SymM fun z => (A z).adjugate := fun i k => by
  simp only [adjugate_apply, det_apply', updateRow_apply]
  exact .sum _ fun _ => (Sym.const _).mul (.prod _ fun _ => .ite _ (.const _) (a _ _))

def IsPointSymbol (ξ : Pt ι n → Point n) : Prop := SymM (fun z => gm (ξ z)) ∧ IsVectorSymbol (fun z => (ξ z).2.1) ∧ IsVectorSymbol fun z => (ξ z).2.2

lemma IsPointSymbol.mk (a : SymM A) (b : IsVectorSymbol s) (c : IsVectorSymbol t) : IsPointSymbol fun z => mk (A z) (s z) (t z) := ⟨a, b, c⟩

lemma IsPointSymbol.coord {ξ : Pt ι n → Point n} (h : IsPointSymbol ξ) : ∀ a, Sym fun z => coord (ξ z) a
  | .inl a => h.1 a.1 a.2
  | .inr (.inl i) => h.2.1 i
  | .inr (.inr i) => h.2.2 i

lemma IsPointSymbol.span {ξ : Pt ι n → Point n} (h : IsPointSymbol ξ) {S : Set (Pt ι n → Point n)} (L : Pt ι n → Point n →ₗ[ℂ] Point n)
    (g : ∀ η, Span S fun z => L z η) : Span S fun z => L z (ξ z) :=
  (Span.sum univ fun a => (g (axis a)).smul (h.coord a)).congr fun z _ => by simp only [← map_smul, ← map_sum, sum_axis]

end

def pS (z : Pt ι n) : Fin n → ℂ := z.2.1.2.1
def aS (z : Pt ι n) : Fin n → ℂ := (lam z.1 : ℂ)⁻¹ • z.2.1.2.2
def gS (z : Pt ι n) : Mat n := (lam z.1 : ℂ)⁻¹ • gm z.2.1
def iS (z : Pt ι n) : Mat n := (lam z.1 : ℂ)⁻¹ • (gm z.2.1)⁻¹
def kS (z : Pt ι n) : ℂ := (lam z.1 : ℂ)⁻¹

@[fun_prop] lemma sym_p : IsVectorSymbol (pS (ι := ι) (n := n)) := fun i => sym_at (.p i)
@[fun_prop] lemma sym_a : IsVectorSymbol (aS (ι := ι) (n := n)) := fun i => (sym_at (.alpha i)).congr fun _ _ => inv_mul_eq_div ..
@[fun_prop] lemma sym_g : SymM (gS (ι := ι) (n := n)) := fun i k => (sym_at (.entry false i k)).congr fun _ _ => inv_mul_eq_div ..
@[fun_prop] lemma sym_i : SymM (iS (ι := ι) (n := n)) := fun i k => (sym_at (.entry true k i)).congr fun _ _ => inv_mul_eq_div ..
@[fun_prop] lemma sym_k : Sym (kS (ι := ι) (n := n)) := .index (fun i : ι => (lam i : ℂ)⁻¹) 1 fun i => by
  simpa using inv_le_one_of_one_le₀ ((Scale.one_le i).trans (le_abs_self _))

@[fun_prop] def HasSymbolNaturalCoords (s : Pt ι n → Fin n → ℂ) : Prop := IsVectorSymbol fun z => nat z (s z)

section
variable {s t : Pt ι n → Fin n → ℂ} {c : Pt ι n → ℂ}

@[fun_prop] lemma nat_p : HasSymbolNaturalCoords (pS (ι := ι) (n := n)) := fun k => sym_at (.pi k)
@[fun_prop] lemma HasSymbolNaturalCoords.nat (a : HasSymbolNaturalCoords s) : IsVectorSymbol fun z => nat z (s z) := a

lemma IsVectorSymbol.congr (a : IsVectorSymbol s) (e : ∀ z : Pt ι n, z.2.1 ∈ dom n → t z = s z) : IsVectorSymbol t :=
  fun i => (a i).congr fun z m => by rw [e z m]

@[fun_prop] lemma HasSymbolNaturalCoords.sub (a : HasSymbolNaturalCoords s) (b : HasSymbolNaturalCoords t) : HasSymbolNaturalCoords fun z => s z - t z :=
  (IsVectorSymbol.sub a b).congr fun _ _ => by simp [Tail.nat, mulVec_sub, smul_sub]

@[fun_prop] lemma HasSymbolNaturalCoords.smul (h : Sym c) (a : HasSymbolNaturalCoords s) : HasSymbolNaturalCoords fun z => c z • s z :=
  (IsVectorSymbol.smul h a).congr fun z _ => by simp only [Tail.nat, mulVec_smul, smul_comm (c z)]

lemma HasSymbolNaturalCoords.sum {s : Fin n → Pt ι n → Fin n → ℂ} (a : ∀ j, HasSymbolNaturalCoords (s j)) : HasSymbolNaturalCoords fun z => ∑ j, s j z := fun k =>
  (Sym.sum univ (a · k)).congr fun _ _ => by simp [Tail.nat, mulVec_sum, mul_sum]

lemma HasSymbolNaturalCoords.sym (a : HasSymbolNaturalCoords s) : IsVectorSymbol s := (sym_g.mulVec a).congr fun z m => by
  simp only [gS, smul_mulVec, gm_nat m, inv_smul_smul₀ (lam_ne z.1)]

end

end FormsAsCovers.Infinity.Tail
