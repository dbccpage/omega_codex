import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.CompositionFactors
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution
variable {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] {H : Set (FractionFieldGaloisGroup A)}
theorem SS_of_simple {X : LadicGaloisSystem l A} (hs : X.Simple) (hH : IsConjugationStable H) : HasStableComplements₅ H X := fun W hW => by
  have : Nonempty (Fin X.d) := ⟨⟨0, hs.1⟩⟩
  have sup : ∀ U V, IsStableRowSubspace H X U → IsStableRowSubspace H X V → IsStableRowSubspace H X (U ⊔ V) := fun U V a b g hg v hv => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
    rw [add_vecMul]; exact Submodule.add_mem_sup (a g hg x hx) (b g hg y hy)
  obtain ⟨W', ⟨a1, a2⟩, hm⟩ := set_has_maximal_iff_noetherian.2 inferInstance {W' | IsStableRowSubspace H X W' ∧ Disjoint W W'} ⟨⊥, fun g _ v hv => by simp_all, disjoint_bot_right⟩
  refine ⟨W', ⟨a2, codisjoint_iff.2 ?_⟩, a1⟩
  obtain ⟨V, ⟨b1, b2⟩, hn⟩ := IsArtinian.set_has_minimal {V | IsStableRowSubspace H X V ∧ V ≠ ⊥} ⟨⊤, fun _ _ _ _ => trivial, top_ne_bot⟩
  have st : ∀ g U, IsStableRowSubspace H X U → IsStableRowSubspace H X (U.comap (M X g).vecMulLinear) := fun g U a h hh v hv => by
    simpa [← map_mul, mul_assoc] using a _ (hH g⁻¹ h hh) _ hv
  have key : ∀ g, V ≤ (W ⊔ W').comap (M X g).vecMulLinear := fun g => by
    by_contra hc
    have d : Disjoint (W ⊔ W') (V.comap (M X g⁻¹).vecMulLinear) := by
      have : V ⊓ (W ⊔ W').comap (M X g).vecMulLinear = ⊥ := not_not.1 fun h => hn (V ⊓ (W ⊔ W').comap (M X g).vecMulLinear) ⟨fun h hh v hv => ⟨b1 h hh v hv.1, st g _ (sup _ _ hW a1) h hh v hv.2⟩, h⟩ (inf_lt_left.2 hc)
      refine Submodule.disjoint_def.2 fun v h1 h2 => ?_
      have h3 : v ᵥ* M X g⁻¹ = 0 := this.le ⟨h2, by simpa [← map_mul] using h1⟩
      simpa [← map_mul] using congrArg (· ᵥ* M X g) h3
    refine hm _ ⟨sup _ _ a1 (st g⁻¹ V b1), a2.disjoint_sup_right_of_disjoint_sup_left d⟩ (left_lt_sup.2 fun h => hc fun v hv => Submodule.mem_sup_right (h ?_))
    simpa [← map_mul] using hv
  rcases irr hs.2 (⨅ g, (W ⊔ W').comap (M X g).vecMulLinear) (by
    rintro _ ⟨g, rfl⟩ v hv
    simp only [Submodule.mem_iInf] at hv ⊢
    intro h; simpa [M_eq] using hv (g * h)) with h | h
  · exact absurd (eq_bot_iff.2 ((le_iInf key).trans h.le)) b2
  · exact eq_top_iff.2 fun v _ => by simpa using (Submodule.mem_iInf _).1 (h.ge (Submodule.mem_top (x := v))) 1
def pw (X : LadicGaloisSystem l A) : ℕ → LadicGaloisSystem l A
  | 0 => LocalSystemEquidistribution.one l A
  | k + 1 => tensorSystem X (pw X k)
def pwL (L : List (LadicGaloisSystem l A)) : ℕ → List (LadicGaloisSystem l A)
  | 0 => [LocalSystemEquidistribution.one l A]
  | k + 1 => L.flatMap fun X => (pwL L k).map (tensorSystem X)
theorem power_mem_aux {X : LadicGaloisSystem l A} {L} (h : X ∈ L) (k : ℕ) : pw X k ∈ pwL L k := by
  induction k with
  | zero => exact List.mem_singleton_self _
  | succ k ih => exact List.mem_flatMap.2 ⟨X, h, List.mem_map_of_mem ih⟩
theorem tensorPowerList_induction (p : LadicGaloisSystem l A → Prop) (h1 : p (LocalSystemEquidistribution.one l A)) (h2 : ∀ X Y, p X → p Y → p (tensorSystem X Y)) {L} (h : ∀ X ∈ L, p X) (k : ℕ) : ∀ X ∈ pwL L k, p X := by
  induction k with
  | zero => simpa [pwL]
  | succ k ih =>
    intro Z hZ
    obtain ⟨X, a, b⟩ := List.mem_flatMap.1 hZ
    obtain ⟨Y, c, rfl⟩ := List.mem_map.1 b
    exact h2 X Y (h X a) (ih Y c)
def tl (L : List (LadicGaloisSystem l A)) (g : FractionFieldGaloisGroup A) : PadicAlgCl l := (L.map fun X => (M X g).trace).sum
theorem tl_pwL_eq_pow (L : List (LadicGaloisSystem l A)) (g) (k : ℕ) : tl (pwL L k) g = tl L g ^ k := by
  induction k with
  | zero => simp [tl, pwL, tr_unit]
  | succ k ih =>
    rw [pow_succ', ← ih, pwL]
    generalize pwL L k = L'
    clear ih
    induction L with
    | nil => simp [tl]
    | cons X L ih => simp only [tl, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul] at *; simp [ih, Function.comp_def, trace_tensorSystem₂, List.sum_map_mul_left]
theorem roots_tensorPower_eq_pow {X : LadicGaloisSystem l A} {g la} (h : ∀ x ∈ rt X g, x = la) (k : ℕ) : ∀ x ∈ rt (pw X k) g, x = la ^ k := by
  induction k with
  | zero => simp [pw, rt_one_eq_singleton]
  | succ k ih =>
    intro z hz
    rw [pw, eigenvalues_tensorSystem, mem_pairwiseMul] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    rw [h x hx, ih y hy, pow_succ']
theorem exists_equiv_M_pw_eq_prod (X : LadicGaloisSystem l A) (k : ℕ) : ∃ ε : (Fin k → Fin X.d) ≃ Fin (pw X k).d, ∀ g i j, M (pw X k) g (ε i) (ε j) = ∏ s, M X g (i s) (j s) := by
  induction k with
  | zero => exact ⟨Equiv.ofUnique _ (Fin 1), fun g i j => rfl⟩
  | succ k ih =>
    obtain ⟨ε, h⟩ := ih
    refine ⟨((Fin.consEquiv fun _ => Fin X.d).symm.trans ((Equiv.refl _).prodCongr ε)).trans finProdFinEquiv, fun g i j => ?_⟩
    rw [Fin.prod_univ_succ, ← h]
    change kr (M X g) (M (pw X k) g) (finProdFinEquiv _) (finProdFinEquiv _) = _
    simp [kr]; exact Or.inl rfl
theorem minor {E : Type} [Field E] {k d : ℕ} (U : Matrix (Fin k) (Fin d) E) (Y : Matrix (Fin d) (Fin k) E) :
    ∑ f : Fin k → Fin d, (U.submatrix id f).det * ∏ s, Y (f s) s = (U * Y).det := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp [mul_assoc]
def Eig {ι : Type} (X : LadicGaloisSystem l A) (φ : ι → FractionFieldGaloisGroup A) (χ : ι → PadicAlgCl l) : Prop := ∃ v ≠ 0, ∀ g, v ᵥ* M X (φ g) = χ g • v
theorem eig_det {ι : Type} (X : LadicGaloisSystem l A) (φ : ι → FractionFieldGaloisGroup A) {k : ℕ} (S : ι → Matrix (Fin k) (Fin k) (PadicAlgCl l)) (U : Matrix (Fin k) (Fin X.d) (PadicAlgCl l))
    (U' : Matrix (Fin X.d) (Fin k) (PadicAlgCl l)) (h : U * U' = 1) (h' : ∀ g, S g * U = U * M X (φ g)) : Eig (pw X k) φ fun g => (S g).det := by
  obtain ⟨ε, hε⟩ := exists_equiv_M_pw_eq_prod X k
  refine ⟨fun i => (U.submatrix id (ε.symm i)).det, fun e => ?_, fun g => funext (ε.surjective.forall.2 fun j => ?_)⟩
  · have := minor U U'
    rw [h, det_one, Finset.sum_eq_zero fun f _ => by rw [show (U.submatrix id f).det = 0 by simpa using congrFun e (ε f), zero_mul]] at this
    exact zero_ne_one this
  · have := minor U ((M X (φ g)).submatrix id j)
    rw [show U * (M X (φ g)).submatrix id j = S g * U.submatrix id j from congrArg (submatrix · id j) (h' g).symm, det_mul] at this
    simp only [vecMul, dotProduct, ← ε.sum_comp, hε]
    simpa using this
theorem Eig.pw {ι : Type} {X : LadicGaloisSystem l A} {φ : ι → FractionFieldGaloisGroup A} {χ} (h : Eig X φ χ) (k : ℕ) : Eig (pw X k) φ fun g => χ g ^ k := by
  obtain ⟨ε, hε⟩ := exists_equiv_M_pw_eq_prod X k
  obtain ⟨v, h0, h⟩ := h
  refine ⟨fun i => ∏ s, v (ε.symm i s), fun e => h0 (funext fun i => ?_), fun g => funext (ε.surjective.forall.2 fun j => ?_)⟩
  · have := congrFun e (ε fun _ => i)
    simp at this; exact this.1
  · simp only [vecMul, dotProduct, ← ε.sum_comp, hε, ← Finset.prod_mul_distrib, Equiv.symm_apply_apply, Pi.smul_apply]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun s t => v t * M X (φ g) t (j s)]
    refine (Finset.prod_congr rfl fun s _ => congrFun (h g) (j s)).trans ?_
    simp [Finset.prod_mul_distrib]
theorem unif (Z : LadicGaloisSystem l A) (H : Set (FractionFieldGaloisGroup A)) : ∃ N, 1 ≤ N ∧ ∀ v ≠ 0, ∀ m, 1 ≤ m → (∀ h ∈ H, ∃ c : PadicAlgCl l, c ^ m = 1 ∧ v ᵥ* M Z h = c • v) → ∀ h ∈ H, ∀ c : PadicAlgCl l, v ᵥ* M Z h = c • v → c ^ N = 1 := by
  obtain ⟨t, t1, t2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := PadicAlgCl l) (Set.range fun h : H => M Z h)).1 (IsNoetherian.noetherian _)
  choose σ hσ using fun Y : t => t1 Y.2
  have fin : {χ : H → PadicAlgCl l | Eig Z Subtype.val χ}.Finite := by
    refine Set.Finite.of_finite_image (f := (· ∘ σ)) ((Set.Finite.pi' fun Y : t => (rt Z (σ Y)).finite_toSet).subset ?_) ?_
    · rintro _ ⟨χ, ⟨v, a, b⟩, rfl⟩ Y; exact eig.2 ⟨v, a, b _⟩
    · rintro χ ⟨v, a, b⟩ χ' ⟨v', a', b'⟩ e
      have : ∀ Y ∈ Submodule.span (PadicAlgCl l) (t : Set (Matrix (Fin Z.d) (Fin Z.d) (PadicAlgCl l))), ∃ c : PadicAlgCl l, v ᵥ* Y = c • v ∧ v' ᵥ* Y = c • v' := fun Y hY => by
        induction hY using Submodule.span_induction with
        | mem x hx =>
          have := hσ ⟨x, hx⟩
          exact ⟨_, (congrArg (v ᵥ* ·) this).symm.trans (b _), (congrArg (v' ᵥ* ·) this).symm.trans ((b' _).trans (congrArg (· • v') (congrFun e ⟨x, hx⟩).symm))⟩
        | zero => exact ⟨0, by simp⟩
        | add x y _ _ p q => obtain ⟨c, p⟩ := p; obtain ⟨d, q⟩ := q; exact ⟨c + d, by simp [vecMul_add, add_smul, p, q]⟩
        | smul r x _ p => obtain ⟨c, p⟩ := p; exact ⟨r * c, by simp [vecMul_smul, mul_smul, p]⟩
      ext h
      obtain ⟨c, p, q⟩ := this (M Z h) (t2 ▸ Submodule.subset_span ⟨h, rfl⟩)
      exact (smul_left_injective _ a ((b h).symm.trans p)).trans (smul_left_injective _ a' ((b' h).symm.trans q)).symm
  refine ⟨∏ χ ∈ fin.toFinset, max 1 (orderOf χ), Finset.one_le_prod' fun _ _ => le_max_left _ _, fun v h0 m hm h g hg c e => ?_⟩
  choose χ a b using fun g : H => h g g.2
  have h1 : 0 < orderOf χ := (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, funext a⟩).orderOf_pos
  have h2 := Finset.dvd_prod_of_mem (a := χ) (fun χ => max 1 (orderOf χ)) ((fin.mem_toFinset (a := χ)).2 ⟨v, h0, b⟩)
  simp only [max_eq_right (show 1 ≤ orderOf χ from h1)] at h2
  rw [show c = χ ⟨g, hg⟩ from smul_left_injective _ h0 (e.symm.trans (b ⟨g, hg⟩))]
  exact congrFun (orderOf_dvd_iff_pow_eq_one.1 h2) ⟨g, hg⟩
def Sub (S Z : LadicGaloisSystem l A) : Prop := ∃ (U : Matrix (Fin S.d) (Fin Z.d) (PadicAlgCl l)) (U' : Matrix (Fin Z.d) (Fin S.d) (PadicAlgCl l)), U * U' = 1 ∧ ∀ g, M S g * U = U * M Z g
theorem Sub.refl (Z : LadicGaloisSystem l A) : Sub Z Z := ⟨1, 1, by simp, by simp⟩
theorem Sub.ex {T S Z Q : LadicGaloisSystem l A} (h : Sub T S) (x : ExtensionSplitOnSubset H Z S Q) : Sub T Z := by
  obtain ⟨U, U', a, b⟩ := h
  exact ⟨U * x.I, x.I' * U', by rw [Matrix.mul_assoc, ← Matrix.mul_assoc x.I, x.ii, Matrix.one_mul, a], fun g => by
    rw [← Matrix.mul_assoc, b, Matrix.mul_assoc, x.hI, Matrix.mul_assoc]⟩
theorem Sub.ker {S Z : LadicGaloisSystem l A} (h : Sub S Z) : Ker Z S := fun g e => by
  obtain ⟨U, U', a, b⟩ := h
  simpa [e, Matrix.mul_assoc, a] using congrArg (· * U') (b g)
theorem Sub.le {S Z : LadicGaloisSystem l A} (h : Sub S Z) : S.d ≤ Z.d := by
  obtain ⟨U, U', a, -⟩ := h
  simpa [a] using (rank_mul_le_left U U').trans (rank_le_card_width U)
end PadicSections.G.FunctionFieldLanglands.GenericPurity
