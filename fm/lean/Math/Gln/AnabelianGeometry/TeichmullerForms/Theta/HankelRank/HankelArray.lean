import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.ZeroOneLaw

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open MeasureTheory Filter Topology Nil MvPolynomial

theorem exists_linear_of_multilinear {Z ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {𝓕 : Filter Z} [𝓕.NeBot] (v : Z → κ → ι → Qbar) {q : (κ → ι) → Qbar} (hq : q ≠ 0)
    (h : ∀ᶠ z in 𝓕, ∑ μ, q μ * ∏ n, v z n (μ n) = 0) :
    ∃ (n : κ) (P : ι → MvPolynomial ({n' // n' ≠ n} × ι) Qbar),
      (∃ l, ∃ᶠ z in 𝓕, (P l).eval (fun a => v z a.1 a.2) ≠ 0) ∧
      ∀ᶠ z in 𝓕, ∑ l, (P l).eval (fun a => v z a.1 a.2) * v z n l = 0 := by
  by_contra hP
  refine hq (funext fun ν => ?_)
  let δ (n : κ) (l : ι) : Qbar := if l = ν n then 1 else 0
  let w (s : Finset κ) (z : Z) (n : κ) (l : ι) : Qbar := if n ∈ s then δ n l else v z n l
  suffices ∀ s, ∀ᶠ z in 𝓕, ∑ μ, q μ * ∏ n, w s z n (μ n) = 0 by
    simpa [w, δ, Finset.prod_boole, ← funext_iff] using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simpa [w] using h
  | insert n s hn ih =>
    let P (l : ι) : MvPolynomial ({n' // n' ≠ n} × ι) Qbar := ∑ μ : κ → ι with μ n = l,
      C (q μ) * ∏ a : {n' // n' ≠ n}, if a.1 ∈ s then C (δ a (μ a)) else X (a, μ a)
    have key (t : Finset κ) (ht : ∀ a : {n' // n' ≠ n}, a.1 ∈ t ↔ a.1 ∈ s) (z : Z) :
        ∑ μ, q μ * ∏ n, w t z n (μ n) = ∑ l, (P l).eval (fun a => v z a.1 a.2) * w t z n l := by
      simp only [← Finset.sum_fiberwise .univ (fun μ : κ → ι => μ n), P, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun μ hμ => ?_
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ n, (Finset.mem_filter.1 hμ).2]
      simp only [w, ht, map_mul, map_prod, apply_ite (eval _), eval_C, eval_X]
      ring
    simp only [key s fun _ => .rfl] at ih
    simp only [key (insert n s) fun a => by simp [a.2]]
    by_contra h
    exact hP ⟨n, P, ⟨ν n, by simpa [w, δ] using h⟩, by simpa [w, hn] using ih⟩

variable {p : ℕ} [Fact p.Prime] {U ι J : Type} [NormedAddCommGroup U] {I : ℕ}

theorem tendsto_arrayPoint (n : Fin I × Fin I) (j : J) :
    Tendsto (arrayPoint n j) (conull (ArraySpace U J I)) (conull U) :=
  (map_conull (.mk' (arrayPoint (U := U) n j) fun _ _ => by simp [arrayPoint]; abel)
    fun u => ⟨(fun _ => u, 0), by simp [arrayPoint]⟩).le

def arrayShift (n : Fin I × Fin I) : U × U →+ ArraySpace U J I :=
  .mk' (fun x => (0, Pi.single n.1 x.1, Pi.single n.2 x.2)) (by simp [Pi.single_add])

theorem arrayPoint_arrayShift (n a : Fin I × Fin I) (j : J) (x : U × U) (z : ArraySpace U J I) :
    arrayPoint a j (arrayShift n x + z) =
      (if a.1 = n.1 then x.1 else 0) + (if a.2 = n.2 then x.2 else 0) + arrayPoint a j z := by
  simp [arrayPoint, arrayShift, Pi.single_apply]
  abel

theorem HasRelation.exists_linear [Fintype ι] [DecidableEq ι] {h : ι → U → Qbar} {j : ι → J}
    (hr : HasRelation h j) :
    ∃ (I : ℕ) (n : Fin I × Fin I) (P : ι → MvPolynomial ({n' // n' ≠ n} × ι) Qbar),
      (∃ l, ∃ᶠ z in conull (ArraySpace U J I),
        (P l).eval (fun a => h a.2 (arrayPoint a.1.1 (j a.2) z)) ≠ 0) ∧
      ∀ᶠ z in conull (ArraySpace U J I),
        ∑ l, (P l).eval (fun a => h a.2 (arrayPoint a.1.1 (j a.2) z)) * h l (arrayPoint n (j l) z) = 0 :=
  let ⟨I, _, hq, hr⟩ := hr
  ⟨I, exists_linear_of_multilinear (fun z n l => h l (arrayPoint n (j l) z)) hq hr⟩

variable [NormedSpace ℚ_[p] U]

variable (p U) in
def arrayMap (n : Fin I × Fin I) (j : J) : ArraySpace U J I →ₗ[ℚ_[p]] U where
  toFun := arrayPoint n j
  map_add' _ _ := by simp [arrayPoint]; abel
  map_smul' := by simp [arrayPoint]

variable [FiniteDimensional ℚ_[p] U] {f : U → Qbar}

theorem IsFraction.array [Fintype J] (hf : IsFraction p f) (n : Fin I × Fin I) (j : J) :
    IsFraction p fun z => f (arrayPoint n j z) := hf.comp (arrayMap p U n j)

theorem HasRelation.hasAdditionTheorem {h : Fin 2 → U → Qbar} (hr : HasRelation h fun _ => ())
    (hf : IsFraction p f) (hh : ∀ᶠ y in conull U, h 1 y ≠ 0 ∧ f y = h 0 y / h 1 y) :
    HasAdditionTheorem f := by
  let g : Fin 2 → U → Qbar := ![f, fun _ => 1]
  have hg : ∀ l, IsFraction p (g l) := Fin.forall_fin_two.2 ⟨hf, isFraction_const p 1⟩
  have hr : HasRelation g fun _ => () := by
    obtain ⟨I, q, hq, hr⟩ := hr
    refine ⟨I, q, hq, ?_⟩
    filter_upwards [hr, eventually_all.2 fun n => (tendsto_arrayPoint n ()).eventually hh] with z hr hz
    have this (n) : ∀ l, g l (arrayPoint n () z) = h l (arrayPoint n () z) / h 1 (arrayPoint n () z) :=
      Fin.forall_fin_two.2 ⟨(hz n).2, (div_self (hz n).1).symm⟩
    simp only [this, Finset.prod_div_distrib, ← mul_div_assoc, ← Finset.sum_div, hr, zero_div]
  obtain ⟨I, n, P, ⟨l, hl⟩, hr⟩ := hr.exists_linear
  let c (l : Fin 2) (z : ArraySpace U Unit I) := (P l).eval fun a => g a.2 (arrayPoint a.1.1 () z)
  have hc : ∀ᶠ z in conull _, c 0 z ≠ 0 ∧ f (arrayPoint n () z) = -c 1 z / c 0 z := by
    filter_upwards [hr, (IsFraction.eval (fun a : {n' // n' ≠ n} × Fin 2 => (hg a.2).array a.1.1 ())
      (P l)).eventually_ne_zero hl] with z hr (hl : c l z ≠ 0)
    have hr : c 0 z * f (arrayPoint n () z) + c 1 z * 1 = 0 := (Fin.sum_univ_two _).symm.trans hr
    have h0 : c 0 z ≠ 0 := fun h0 =>
      hl ((Fin.forall_fin_two (p := (c · z = 0))).2 ⟨h0, by simpa [h0] using hr⟩ l)
    exact ⟨h0, eq_div_of_mul_eq h0 (by linear_combination hr)⟩
  obtain ⟨z, hz⟩ := (eventually_frequently_of_prod <| eventually_comp_conull hc
    ((arrayShift n).coprod (.id _)) fun z => ⟨(0, z), by simp⟩).exists
  let z' := arrayShift n (-arrayPoint n () z, 0) + z
  let v (x : U × U) := Sum.elim (fun a => f (x.1 + a)) fun b => f (x.2 + b)
  have hv : ∀ a, IsFraction p (v · a)
    | .inl a => (hf.translate a).comp (.fst ℚ_[p] U U)
    | .inr a => (hf.translate a).comp (.snd ℚ_[p] U U)
  have : ∀ a : {n' // n' ≠ n} × Fin 2, ∃ Q : MvPolynomial (U ⊕ U) Qbar,
      ∀ x, Q.eval (v x) = g a.2 (arrayPoint a.1.1 () (arrayShift n x + z')) := by
    refine Prod.forall.2 fun ⟨a, ha⟩ => Fin.forall_fin_two.2 ⟨?_, 1, by simp [g]⟩
    simp only [arrayPoint_arrayShift]
    split_ifs with h1 h2
    · exact absurd (Prod.ext h1 h2) ha
    · exact ⟨X (.inl (arrayPoint a () z')), by simp [v, g]⟩
    · exact ⟨X (.inr (arrayPoint a () z')), by simp [v, g]⟩
    · exact ⟨C _, fun _ => eval_C _⟩
  choose Q hQ using this
  have he (l x) : (bind₁ Q (P l)).eval (v x) = c l (arrayShift n x + z') := by
    simp only [c, ← hQ]
    exact eval₂Hom_bind₁ ..
  have hz : ∃ᶠ x in conull (U × U), (bind₁ Q (P 0)).eval (v x) ≠ 0 ∧
      f (x.1 + x.2) = (-bind₁ Q (P 1)).eval (v x) / (bind₁ Q (P 0)).eval (v x) := by
    refine (tendsto_add_conull (-(-arrayPoint n () z, (0 : U)))).frequently (hz.mono fun x hx => ?_)
    simp only [map_neg, he, z', map_add, add_assoc, neg_add_cancel_left]
    simpa [arrayPoint_arrayShift, add_right_comm x.1] using hx
  exact ⟨_, _, ((IsFraction.eval hv _).eventually_ne_zero (hz.mono fun _ => And.left)).and <|
    (hf.comp (.fst ℚ_[p] U U + .snd ℚ_[p] U U)).eventually_eq ((IsFraction.eval hv _).div (.eval hv _))
      (hz.mono fun _ => And.right)⟩

end MainClauses.AnabelianReciprocity.Forms.Theta
