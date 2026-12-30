import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.MonodromyFiltrationTraces

open Module LinearMap Submodule
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection.ClassesLc
variable {G V V' : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
  {U W : Submodule ℂ V}

variable (ρ) in
def Cont : Prop := ∀ x (l : Dual ℂ V), Continuous fun g => l (ρ g x)
theorem Cont.sub (c : Cont ρ) (i : Inv ρ U) : Cont (ρ.subrepresentation U i) := fun y l => by
  obtain ⟨l, rfl⟩ := l.exists_extend
  exact c y l
variable (ρ W) in
def IsContinuousSemisimple : Prop := IsSemisimpleSubspace ρ W ∧ ∀ x ∈ W, ∀ l : Dual ℂ V, Continuous fun g => l (ρ g x)
theorem IsContinuousSemisimple.cont (h : IsContinuousSemisimple ρ ⊤) : Cont ρ := fun x => h.2 x trivial
theorem IsContinuousSemisimple.bot : IsContinuousSemisimple ρ ⊥ := ⟨.bot, fun x h l => by simp_all [continuous_const]⟩
theorem IsContinuousSemisimple.sup (h : IsContinuousSemisimple ρ U) (h' : IsContinuousSemisimple ρ W) : IsContinuousSemisimple ρ (U ⊔ W) := ⟨h.1.sup h'.1, fun x a l => by
  obtain ⟨y, b, z, c, rfl⟩ := mem_sup.1 a
  simpa only [map_add] using (h.2 y b l).fun_add (h'.2 z c l)⟩
theorem IsContinuousSemisimple.range {c : G → ℂ} {f : V →ₗ[ℂ] V'} (h : IsContinuousSemisimple ρ ⊤) (H : Hom ρ ρ' c f) (c0 : ∀ g, c g ≠ 0) (cc : Continuous c) : IsContinuousSemisimple ρ' (range f) := ⟨range_eq_map f ▸ h.1.map H c0, by
  rintro _ ⟨x, rfl⟩ l
  simpa [H _ x] using cc.fun_mul (h.cont x (l ∘ₗ f))⟩

def Real (χ : G → ℂ) (τ : ℕ → G → ℂ) : Prop := ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V) (ρ : Representation ℂ G V) (N : End ℂ V),
  IsContinuousSemisimple ρ ⊤ ∧ Hom ρ ρ χ N ∧ ∀ k g, tr (ρ g) (lay N k) = τ k g
theorem Real.zero {χ : G → ℂ} : Real χ 0 := ⟨Unit, inferInstance, inferInstance, inferInstance, 1, 0, Subsingleton.elim ⊥ (⊤ : Submodule ℂ Unit) ▸ .bot, fun _ _ => rfl,
  fun _ _ => Subsingleton.elim ⊥ (lay 0 _ : Submodule ℂ Unit) ▸ tr_bot⟩
theorem Real.add {χ : G → ℂ} (c0 : ∀ g, χ g ≠ 0) {τ τ' : ℕ → G → ℂ} : Real χ τ → Real χ τ' → Real χ (τ + τ') := by
  rintro ⟨V, _, _, _, ρ, N, h, H, e⟩ ⟨V', _, _, _, ρ', N', h', H', e'⟩
  have a : Hom ρ (ρ.prod ρ') 1 (inl ℂ V V') := hom_one.2 fun g x => by simp [Representation.prod]
  have b : Hom ρ' (ρ.prod ρ') 1 (inr ℂ V V') := hom_one.2 fun g x => by simp [Representation.prod]
  have c : Hom (ρ.prod ρ') (ρ.prod ρ') χ (N.prodMap N') := fun g x => Prod.ext (H g x.1) (H' g x.2)
  refine ⟨V × V', _, _, inferInstance, ρ.prod ρ', N.prodMap N', sup_range_inl_inr (R := ℂ) (M := V) (M₂ := V') ▸ (h.range a (by simp) continuous_const).sup (h'.range b (by simp) continuous_const), c, fun k g => ?_⟩
  have p : N.prodMap N' ^ k = (N ^ k).prodMap (N' ^ k) := (map_pow (prodMapRingHom ℂ V V') (N, N') k).symm
  have q : lay (N.prodMap N') k = (lay N k).prod (lay N' k) := by rw [lay, p, ker_prodMap, range_prodMap, prod_inf_prod]; rfl
  rw [tr_map (A' := ρ' g) (snd ℂ V V') one_ne_zero (fun _ => (one_smul ..).symm) (c.lay c0 k g), q, prod_map_snd, ker_snd, range_eq_map, map_inl, prod_inf_prod, top_inf_eq, bot_inf_eq, ← map_inl,
    tr_inj _ one_ne_zero (a g) (H.lay c0 k g) (by simp), e, e']
  simp
variable {χ : G →* ℂ} (cχ : Continuous χ) [FiniteDimensional ℂ V]
omit [TopologicalSpace G] in
theorem ne_zero (g : G) : χ g ≠ 0 := ((Group.isUnit g).map χ).ne_zero
include cχ
theorem IsContinuousSemisimple.real (h : IsContinuousSemisimple ρ ⊤) (k : ℕ) : Real χ fun j g => if j ≤ k then trace ℂ V (ρ g) else 0 := by
  let π : Representation ℂ G (Fin (k + 1) → V) := ⟨⟨fun g => pi fun i => (χ g)⁻¹ ^ i.val • ρ g ∘ₗ proj i, by ext; simp⟩, fun g g' => by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp [mul_pow, smul_smul, mul_comm]⟩
  let N : End ℂ (Fin (k + 1) → V) := pi fun i => if h : i + 1 < k + 1 then proj ⟨i + 1, h⟩ else 0
  have eπ g x i : π g x i = (χ g)⁻¹ ^ i.val • ρ g (x i) := rfl
  have e1 x i : N x i = if h : i + 1 < k + 1 then x ⟨i + 1, h⟩ else 0 := by simp only [N, pi_apply]; split_ifs <;> rfl
  have eN j x i : (N ^ j) x i = if h : i + j < k + 1 then x ⟨i + j, h⟩ else 0 := by
    induction j generalizing x with
    | zero => simp [i.is_le]
    | succ j ih => rw [pow_succ, End.mul_apply, ih]; simp only [e1]; split_ifs <;> first | rfl | omega
  have a (i : Fin (k + 1)) : Hom ρ π (fun g => (χ g)⁻¹ ^ i.val) (single ℂ (fun _ => V) i) := fun g x => funext fun j => by
    rcases eq_or_ne j i with rfl | n
    · simp [eπ]
    · simp [eπ, n]
  refine ⟨_, _, _, inferInstance, π, N, ?_, fun g x => funext fun i => ?_, fun j g => ?_⟩
  · rw [← iSup_range_single, ← Finset.sup_univ_eq_iSup]
    exact Finset.sup_induction .bot (fun _ p _ q => p.sup q) fun i _ => h.range (a i) (by simp [ne_zero]) ((cχ.inv₀ ne_zero).pow _)
  · simp only [eπ, e1, Pi.smul_apply]
    split_ifs <;> simp [pow_succ', mul_smul, ne_zero]
  · beta_reduce
    split_ifs with le
    · have : lay N j = map (single ℂ (fun _ => V) 0) ⊤ := le_antisymm (fun x p => ⟨x 0, trivial, funext fun i => by
          cases i using Fin.cases with
          | zero => simp
          | succ i => simpa [e1, Fin.succ] using (congrFun (mem_ker.1 p.1) i.castSucc).symm⟩) (by
        rintro _ ⟨x, -, rfl⟩
        refine ⟨funext fun i => by simp [e1], Pi.single ⟨j, by omega⟩ x, funext fun i => ?_⟩
        simp only [eN, coe_single, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
        split_ifs <;> first | rfl | omega)
      rw [this, tr_inj _ (by simp) (a 0 g) (by simp) (by simp [ker_single]), tr_top]; simp
    · rw [lay_eq_bot_of_pow_eq_zero (m := j) (LinearMap.ext fun x => funext fun i => (eN ..).trans (dite_eq_right (by omega))) le_rfl, tr_bot]
theorem Cont.real (k n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hn : finrank ℂ V = n) (c : Cont ρ) :
    Real χ fun j g => if j ≤ k then trace ℂ V (ρ g) else 0 := by
  induction n using Nat.strong_induction_on generalizing V with | _ n ih => ?_
  by_cases s : IsSemisimpleSubspace ρ ⊤
  · exact IsContinuousSemisimple.real cχ ⟨s, fun x _ => c x⟩ k
  obtain ⟨W, i, b, t⟩ : ∃ W, Inv ρ W ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra! f
    refine s (semisimple_top_iff.2 fun U i => ?_)
    rcases eq_or_ne U ⊥ with rfl | b
    exacts [⟨⊤, isCompl_bot_top, .top⟩, ⟨⊥, f U i b ▸ isCompl_top_bot, .bot⟩]
  have sum := W.finrank_quotient_add_finrank
  have pos : finrank ℂ W ≠ 0 := mt finrank_eq_zero.1 b
  have B := ih _ (by omega) (V ⧸ W) (ρ.quotient W i) rfl fun y l => by
    obtain ⟨y, rfl⟩ := W.mkQ_surjective y
    exact c y (l.comp W.mkQ)
  convert (ih _ (hn ▸ finrank_lt t) W _ rfl (c.sub i)).add ne_zero B using 3 with j g
  simp only [Pi.add_apply]
  split_ifs
  exacts [ParameterSlopeDecomposition.trace_add W _ (i g), (add_zero _).symm]

end GeneralLinearForms.LocalBijection.ClassesLc
