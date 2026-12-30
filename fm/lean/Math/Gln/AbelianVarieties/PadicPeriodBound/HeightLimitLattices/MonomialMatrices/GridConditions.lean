import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Substitution
import Gln.AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength
import Gln.AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
import Gln.AbcConjecture.Foundations.HarderNarasimhan.DirectSum

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ta
open FiniteLengthSystem PP ValLat
variable {V Z K I I' : Type} [Fintype V] [DecidableEq V] [Field Z] [Field K] [Fintype I] [Fintype I']

theorem tri [DecidableEq I] {u : I → V → ℕ} (hu : Function.Injective u) (hl : ∀ e y, y ≤ u e → ∃ f, u f = y)
    (hc : ∀ s v i, i < u s v → (u s v : Z) ≠ i) (V₁ : Set V) (c : I → V → Z) (c0 : ∀ s, ∀ v ∉ V₁, c s v = 0)
    (c1 : ∀ s s', (∀ v ∉ V₁, u s v = u s' v) → c s = c s') :
    IsUnit (Matrix.of fun s e => ∏ v, ((u s v : Z) + c s v) ^ u e v) := by
  classical
  let q : I → V → Polynomial Z := fun e v => ∏ i ∈ Finset.range (u e v), (Polynomial.X - Polynomial.C (i + c e v))
  have dq : ∀ e v, (q e v).natDegree = u e v := fun e v => by
    rw [Polynomial.natDegree_finset_prod_X_sub_C_eq_card, Finset.card_range]
  let D : Matrix I I Z := fun f e => ∏ v, (q e v).coeff (u f v)
  generalize hE : (Matrix.of fun s e => ∏ v, ((u s v : Z) + c s v) ^ u e v) = E
  have hD : ∀ s e, (E * D) s e = ∏ v, ∏ i ∈ Finset.range (u e v), ((u s v : Z) + c s v - (i + c e v)) := fun s e => by
    have : ∀ v, ∏ i ∈ Finset.range (u e v), ((u s v : Z) + c s v - (i + c e v)) =
        ∑ k ∈ Finset.range (u e v + 1), (q e v).coeff k * (u s v + c s v) ^ k := fun v => by
      rw [← Polynomial.eval_eq_sum_range' (by rw [dq]; omega)]
      simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp only [this]
    rw [Finset.prod_univ_sum, Finset.sum_subset (s₂ := Finset.univ.image u), Finset.sum_image hu.injOn, ← hE, Matrix.mul_apply]
    · exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, mul_comm]; rfl
    · intro y hy
      simpa using hl e y fun v => by simpa [Nat.lt_succ_iff] using Fintype.mem_piFinset.1 hy v
    · intro y _ hy
      rw [Fintype.mem_piFinset] at hy
      push Not at hy
      obtain ⟨v, hv⟩ := hy
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [dq]; simpa using hv), zero_mul]
  have : IsUnit (E * D) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun x hx => funext fun s => ?_
    induction s using (InvImage.wf (fun s => toLex (∑ v with v ∉ V₁, u s v, ∑ v, u s v)) wellFounded_lt).induction with
    | _ s ih =>
    have e := congrFun hx s
    change ∑ e, _ * x e = 0 at e
    rw [Finset.sum_eq_single s] at e
    · refine (mul_eq_zero.1 e).resolve_left ?_
      rw [hD]
      refine Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 fun i hi => ?_
      rw [add_sub_add_right_eq_sub]
      exact sub_ne_zero.2 (hc _ _ _ (Finset.mem_range.1 hi))
    · intro b _ hb
      by_cases l : ∃ v, u s v < u b v ∧ c s v = c b v
      · obtain ⟨v, hv, k⟩ := l
        rw [hD, Finset.prod_eq_zero (Finset.mem_univ v) (Finset.prod_eq_zero (Finset.mem_range.2 hv)
          (by rw [k, sub_self])), zero_mul]
      have l' : ∀ v, c s v = c b v → u b v ≤ u s v := fun v k => not_lt.1 fun a => l ⟨v, a, k⟩
      refine mul_eq_zero_of_right _ (ih b (Prod.Lex.toLex_lt_toLex.2 ?_))
      by_cases k : ∀ v ∉ V₁, u s v = u b v
      · refine .inr ⟨Finset.sum_congr rfl fun v hv => (k v (Finset.mem_filter.1 hv).2).symm, ?_⟩
        have l'' := fun v => l' v (congrFun (c1 _ _ k) v)
        refine Finset.sum_lt_sum (fun v _ => l'' v) ?_
        by_contra! k
        exact hb (hu (funext fun v => le_antisymm (l'' v) (k v (Finset.mem_univ _))))
      · push Not at k
        obtain ⟨v, hv, k⟩ := k
        have l'' := fun v hv => l' v ((c0 s v hv).trans (c0 b v hv).symm)
        exact .inl (Finset.sum_lt_sum (fun v hv => l'' v (Finset.mem_filter.1 hv).2)
          ⟨v, by simpa using hv, (l'' v hv).lt_of_ne k.symm⟩)
    · simp
  rw [Matrix.isUnit_iff_isUnit_det] at this ⊢
  rw [Matrix.det_mul] at this
  exact isUnit_of_mul_isUnit_left this

variable {M : FiniteLengthSystem.{0} K}
theorem subobject_length_mono₂ {A B : M.Sub I} (h : A ≤ B) : lg A ≤ lg B := length_strictMono.monotone h
theorem length_inf_comap (t : Matrix I' I K) (A : M.Sub I) (B : M.Sub I') :
    lg (A ⊓ B.comap t : M.Sub I) = lg A - rel (A.map t : M.Sub I') B := by
  have a := length_eq_map_add_ker t A
  have b := length_eq_map_add_ker t (A ⊓ B.comap t : M.Sub I)
  rw [Sub.map_inf_comap, inf_assoc, ← Sub.comap_inf, inf_bot_eq] at b
  change _ = _ - (lg _ - lg (M := M) (A.map t ⊓ B))
  linarith
theorem length_le_length_comap (t : Matrix I' I K) (h : card I = card I') (B : M.Sub I') : lg B ≤ lg (B.comap t : M.Sub I) := by
  have a := length_inf_comap t ⊤ B
  have b := rel_mono_left (le_top : ((⊤ : M.Sub I).map t : M.Sub I') ≤ ⊤) B
  rw [top_inf_eq, length_top_eq, h] at a
  rw [rel, rel, top_inf_eq, val_eq_length ⊤, length_top_eq, val_eq_length B] at b
  rw [rel] at a
  linarith
theorem length_comap_le [DecidableEq I] {t : Matrix I I K} (h : IsUnit t) (B : M.Sub I) : lg (B.comap t : M.Sub I) ≤ lg B := by
  rw [← length_map_of_ker (Sub.ker_eq_bot (Matrix.nonsing_inv_mul t ((Matrix.isUnit_iff_isUnit_det t).1 h)))]
  exact subobject_length_mono₂ (Sub.map_comap_le _ _)
theorem rel_comap (t : Matrix I' I K) (A B : M.Sub I') : rel (A.comap t : M.Sub I) (B.comap t) ≤ rel A B := by
  rw [rel, val_eq_length, val_eq_length, length_inf_comap, sub_sub_cancel]
  exact rel_mono_left (Sub.map_comap_le _ _) _

variable (ι : Z →+* K) (z : (V → Z) → M.Sub Unit)
def rw1 (u : I → V → ℕ) (x : V → Z) : Matrix Unit I K := fun _ e => ι (∏ v, x v ^ u e v)
def PolynomialsWithValuesIn (u : I → V → ℕ) (X : Set (V → Z)) : M.Sub I := ⨅ x : X, (z x).comap (rw1 ι u x)
variable {ι z}
omit [DecidableEq V] in
theorem le_gridCondition_iff {u : I → V → ℕ} {X A} : A ≤ PolynomialsWithValuesIn ι z u X ↔ ∀ x ∈ X, A ≤ (z x).comap (rw1 ι u x) := by
  rw [PolynomialsWithValuesIn, le_iInf_iff, Subtype.forall]
omit [DecidableEq V] in
theorem gridCondition_le (u : I → V → ℕ) {X x} (h : x ∈ X) : PolynomialsWithValuesIn ι z u X ≤ (z x).comap (rw1 ι u x) := le_gridCondition_iff.1 le_rfl x h
omit [DecidableEq V] in
theorem gridCondition_anti {u : I → V → ℕ} {X X'} (h : X ⊆ X') : PolynomialsWithValuesIn ι z u X' ≤ PolynomialsWithValuesIn ι z u X :=
  le_gridCondition_iff.2 fun x hx => le_gridCondition_iff.1 le_rfl x (h hx)
omit [DecidableEq V] in
theorem gridCondition_range (u : I → V → ℕ) (x : I' → V → Z) : PolynomialsWithValuesIn ι z u (Set.range x) =
    (HarderNarasimhan.directSumSub fun s => z (x s)).comap (Matrix.of fun s e => ι (∏ v, x s v ^ u e v)) := by
  refine le_antisymm (fun f hf => (HarderNarasimhan.mem_directSumSub _ _).2 fun s => ?_) (le_gridCondition_iff.2 ?_)
  · exact gridCondition_le u (Set.mem_range_self s) hf
  · rintro _ ⟨s, rfl⟩ f hf
    exact (HarderNarasimhan.mem_directSumSub _ _).1 hf s
theorem mul_pickMatrix_transpose {J : Type} (t : Matrix J I K) (f : I' → I) : t * (selectionMatrix₂ K f)ᵀ = t.submatrix id f := by
  rw [← Matrix.transpose_transpose t, ← Matrix.transpose_mul, selectionMatrix_mul₂]; rfl
omit [DecidableEq V] in
theorem gridCondition_comap (u : I → V → ℕ) (f : I' → I) (X) : (PolynomialsWithValuesIn ι z u X).comap (selectionMatrix₂ K f)ᵀ = PolynomialsWithValuesIn ι z (u ∘ f) X := by
  rw [PolynomialsWithValuesIn, FiniteLengthSystem.comap_iInf]
  exact iInf_congr fun x => by rw [Sub.comap_comap, mul_pickMatrix_transpose]; rfl
omit [DecidableEq V] in
theorem length_gridCondition_le [DecidableEq I] {u : I → V → ℕ} {x : I → V → Z} (h : IsUnit (Matrix.of fun s e => ∏ v, x s v ^ u e v))
    {p : ℝ} (hp : ∀ x, lg (z x) ≤ p) : lg (PolynomialsWithValuesIn ι z u (Set.range x)) ≤ card I * p := by
  rw [gridCondition_range]
  refine (length_comap_le (h.map ι.mapMatrix) _).trans ?_
  rw [HarderNarasimhan.length_directSumSub]
  simpa using Finset.sum_le_card_nsmul Finset.univ _ p fun s _ => hp (x s)
omit [DecidableEq V] in
theorem le_length_gridCondition (u : I → V → ℕ) (x : I → V → Z) {p : ℝ} (hp : ∀ x, p ≤ lg (z x)) :
    card I * p ≤ lg (PolynomialsWithValuesIn ι z u (Set.range x)) := by
  rw [gridCondition_range]
  refine le_trans ?_ (length_le_length_comap _ rfl _)
  rw [HarderNarasimhan.length_directSumSub]
  simpa using Finset.card_nsmul_le_sum Finset.univ _ p fun s _ => hp (x s)
omit [DecidableEq V] in
theorem blocks {J : Type} [Fintype J] {u : I → V → ℕ} {u₀ : I' → V → ℕ} {w : J → V → ℕ} {f : I' × J → I}
    (hf : Function.Injective f) (h : ∀ e β, u (f (e, β)) = u₀ e + w β) (X) :
    card J * lg (PolynomialsWithValuesIn ι z u₀ X) ≤ lg (PolynomialsWithValuesIn ι z u X) := by
  classical
  have a : (Sub.pi fun _ : J => PolynomialsWithValuesIn ι z u₀ X).map (selectionMatrix₂ K f)ᵀ ≤ PolynomialsWithValuesIn ι z u X := by
    rw [Sub.map_le_iff, gridCondition_comap, le_gridCondition_iff]
    intro x hx g hg
    have : act M.W (rw1 ι (u ∘ f) x) g = ∑ β, ι (∏ v, x v ^ w β v) • act M.W (rw1 ι u₀ x) fun e => g (e, β) := by
      funext k
      simp only [act_apply, Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, rw1,
        Function.comp, h, Pi.add_apply, pow_add, Finset.prod_mul_distrib, map_mul, mul_comm]
    rw [Sub.mem_comap, this]
    exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (gridCondition_le u₀ hx (Sub.mem_pi.1 hg β))
  have := subobject_length_mono₂ a
  rw [length_map_of_ker (Sub.ker_eq_bot (selectionMatrix_mul_transpose hf)), length_pi₂] at this
  simpa using this

abbrev ExponentBox₇ (d : V → ℕ) := ∀ v, Fin (d v)
def bu (d : V → ℕ) (e : ExponentBox₇ d) (v : V) : ℕ := e v
def OneVariableCondition (ι : Z →+* K) (z : (V → Z) → M.Sub Unit) (m n : ℕ) (l : ℝ) : Prop := ∀ v x (S : Finset Z), S.card ≤ n →
  ∃ Γ : M.Sub (Fin m), l ≤ lg Γ ∧ ∀ s ∈ S, Γ ≤ (z (Function.update x v s)).comap fun _ (i : Fin m) => ι s ^ (i : ℕ)

theorem lines {n : ℕ} {l : ℝ} (d : V → ℕ) (v : V) (h : OneVariableCondition ι z (d v) n l) (G : ExponentBox₇ (Function.update d v 1) → V → Z)
    (S : ExponentBox₇ (Function.update d v 1) → Finset Z) (hS : ∀ y, (S y).card ≤ n) {X : Set (V → Z)}
    (hX : ∀ x ∈ X, ∃ y, ∃ s ∈ S y, x = Function.update (G y) v s) :
    card (ExponentBox₇ (Function.update d v 1)) * l ≤ lg (PolynomialsWithValuesIn ι z (bu d) X) ∧ card (ExponentBox₇ d) = d v * card (ExponentBox₇ (Function.update d v 1)) := by
  have cd : card (ExponentBox₇ d) = d v * card (ExponentBox₇ (Function.update d v 1)) := by
    simp only [card_pi, card_fin]
    rw [Finset.prod_update_of_mem (Finset.mem_univ v), one_mul, Finset.sdiff_singleton_eq_erase, Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine ⟨?_, cd⟩
  choose Γ hl hΓ using fun y => h v (G y) (S y) (hS y)
  let t : Matrix (Fin (d v) × ExponentBox₇ (Function.update d v 1)) (ExponentBox₇ d) K := fun p e =>
    if e v = p.1 then ι (∏ v' ∈ Finset.univ.erase v, G p.2 v' ^ bu d e v') else 0
  refine le_trans ?_ ((length_le_length_comap t (by rw [cd, card_prod, card_fin]) (Sub.pi Γ)).trans (subobject_length_mono₂ (le_gridCondition_iff.2 fun x hx g hg => ?_)))
  · rw [length_pi₂]
    simpa using Finset.card_nsmul_le_sum Finset.univ _ l fun y _ => hl y
  · obtain ⟨y, s, hs, rfl⟩ := hX x hx
    have := Sub.mem_comap.1 (hΓ y s hs (Sub.mem_pi.1 hg y))
    refine Sub.mem_comap.2 ?_
    convert this using 1
    funext k
    change ∑ e, _ • g e = ∑ i : Fin (d v), ι s ^ (i : ℕ) • ∑ e, t (i, y) e • g e
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_smul, Finset.sum_eq_single (e v) (fun i _ hi => by simp [t, hi.symm]) (by simp)]
    congr 1
    rw [rw1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), map_mul, Function.update_self, map_pow,
      Finset.prod_congr rfl fun v' hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]]
    simp [t, bu]
end Ta
end HeightLimitLattices
