import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.FinitePlaces
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.LocalComponentTwists
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.CuspForms
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.ExponentBound
section
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Lang
open PiTensorProduct Function
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {Y Z : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)]
def TensorLinearForms (l : ∀ i, Y i →ₗ[ℂ] ℂ) : (⨂[ℂ] i, Y i) →ₗ[ℂ] ℂ := lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap l)
theorem Dd_tprod_eq_prod (l : ∀ i, Y i →ₗ[ℂ] ℂ) (x : ∀ i, Y i) : TensorLinearForms l (tprod ℂ x) = ∏ i, l i (x i) := by simp [TensorLinearForms]
theorem Dd_map_eq_Dd_comp (l : ∀ i, Z i →ₗ[ℂ] ℂ) (A : ∀ i, Y i →ₗ[ℂ] Z i) (y) : TensorLinearForms l (map A y) = TensorLinearForms (fun i => l i ∘ₗ A i) y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x => simp [Dd_tprod_eq_prod]
  | add x y hx hy => simp [hx, hy]
theorem slice (l : ∀ i, Y i →ₗ[ℂ] ℂ) (i) (y : ⨂[ℂ] i, Y i) : ∃ x : Y i, ∀ μ, TensorLinearForms (update l i μ) y = μ x := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    refine ⟨(c * ∏ j ∈ Finset.univ.erase i, l j (x j)) • x i, fun μ => ?_⟩
    rw [map_smul, Dd_tprod_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, map_smul,
      Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]]
    simp only [smul_eq_mul]; ring
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, fun μ => by simp [ha, hb]⟩
theorem update_comp_update_linearMap (l : ∀ i, Z i →ₗ[ℂ] ℂ) (A : ∀ i, Y i →ₗ[ℂ] Z i) (i) (μ : Z i →ₗ[ℂ] ℂ) (B : Y i →ₗ[ℂ] Z i) :
    (fun j => update l i μ j ∘ₗ update A i B j) = update (fun j => l j ∘ₗ A j) i (μ ∘ₗ B) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [update_of_ne h]
theorem exists_tensor_submodule_preimage {κ : ι → Type} (b : ∀ i, Module.Basis (κ i) ℂ (Y i)) (U : ∀ i, Submodule ℂ (Y i)) (y : ⨂[ℂ] i, Y i)
    (h : ∀ i (p : ∀ j, κ j) (x : Y i), (∀ μ, TensorLinearForms (update (fun j => (b j).coord (p j)) i μ) y = μ x) → x ∈ U i) :
    ∃ w : ⨂[ℂ] i, U i, map (fun i => (U i).subtype) w = y := by
  choose P hP using fun i => (U i).subtype.exists_leftInverse_of_injective (U i).ker_subtype
  let Q : ∀ i, Y i →ₗ[ℂ] Y i := fun i => (U i).subtype ∘ₗ P i
  have co : ∀ (z : ⨂[ℂ] i, Y i) p, (Basis.piTensorProduct b).repr z p = TensorLinearForms (fun j => (b j).coord (p j)) z := fun z p => by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c x => simp [Dd_tprod_eq_prod]
    | add x y hx hy => simp [hx, hy]
  have one : ∀ i, map (update (fun j => (LinearMap.id : Y j →ₗ[ℂ] Y j)) i (Q i)) y = y := fun i =>
    (Basis.piTensorProduct b).repr.injective (Finsupp.ext fun p => by
      obtain ⟨x, hx⟩ := slice (fun j => (b j).coord (p j)) i y
      have e : Q i x = x := congrArg Subtype.val (LinearMap.congr_fun (hP i) ⟨x, h i p x hx⟩)
      have e2 := update_comp_update_linearMap (fun j => (b j).coord (p j)) (fun j => LinearMap.id) i ((b i).coord (p i)) (Q i)
      have e3 := hx ((b i).coord (p i))
      rw [update_eq_self i fun j => (b j).coord (p j)] at e2 e3
      rw [co, co, Dd_map_eq_Dd_comp, e2, e3]
      simp only [LinearMap.comp_id]
      rw [hx, LinearMap.comp_apply, e])
  have all : ∀ s : Finset ι, map (fun j => if j ∈ s then Q j else LinearMap.id) y = y := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      conv_rhs => rw [← ih, ← one i, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      congr 2; funext j
      by_cases e : j = i
      · subst e; simp [hi]
      · simp [e]
  refine ⟨map P y, ?_⟩
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  simpa using all Finset.univ
end
theorem exists_tensor_eval_eq {G W S : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, Fintype (S i)]
    (U : ∀ i, Submodule ℂ (G i → W i)) (Rel : ∀ i, G i → G i → Module.End ℂ (W i) → Prop)
    (r0 : ∀ i x, Rel i x x LinearMap.id) (s : ∀ i, S i → G i) (hs : ∀ i x, ∃ t B, Rel i x (s i t) B)
    (hU : ∀ i f, (∀ x x' B, Rel i x x' B → f x = B (f x')) → f ∈ U i)
    (ψ : (∀ i, G i) → ⨂[ℂ] i, W i) (hψ : ∀ g g' B, (∀ i, Rel i (g i) (g' i) (B i)) → ψ g = map B (ψ g')) :
    ∃ w : ⨂[ℂ] i, U i, ∀ g : ∀ i, G i, map (fun i => LinearMap.proj (g i) ∘ₗ (U i).subtype) w = ψ g := by
  classical
  choose c A hA using hs
  let R : ∀ i, (S i → W i) →ₗ[ℂ] (G i → W i) := fun i => LinearMap.pi fun x => A i x ∘ₗ LinearMap.proj (c i x)
  let u : ⨂[ℂ] i, (S i → W i) := ∑ t : ∀ i, S i, map (fun i => LinearMap.single ℂ (fun _ => W i) (t i)) (ψ fun i => s i (t i))
  have hu : ∀ t : ∀ i, S i, map (fun i => (LinearMap.proj (t i) : (S i → W i) →ₗ[ℂ] W i)) u = ψ fun i => s i (t i) := fun t => by
    simp only [u, map_sum, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    rw [Finset.sum_eq_single t]
    · simp [LinearMap.proj_comp_single_same]
    · intro t' _ ne
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
      have := (mapMultilinear ℂ W W).map_coord_zero (m := fun i => (LinearMap.proj (t i) : (S i → W i) →ₗ[ℂ] W i) ∘ₗ
        LinearMap.single ℂ (fun _ => W i) (t' i)) i (LinearMap.proj_comp_single_ne _ _ _ _ hi.symm)
      rw [mapMultilinear_apply] at this
      rw [this]; rfl
    · simp
  have hu2 : ∀ (t : ∀ i, S i) (B : ∀ i, Module.End ℂ (W i)),
      map (fun i => B i ∘ₗ (LinearMap.proj (t i) : (S i → W i) →ₗ[ℂ] W i)) u = map B (ψ fun i => s i (t i)) := fun t B => by
    rw [PiTensorProduct.map_comp, LinearMap.comp_apply, hu]
  let b := fun i => Module.Basis.ofVectorSpace ℂ (W i)
  obtain ⟨w, hw⟩ := exists_tensor_submodule_preimage (fun i => Pi.basis fun _ : S i => b i) (fun i => (U i).comap (R i)) u fun i p x hx => by
    let l := fun j => (b j).coord (p j).2
    let g := fun j => s j (p j).1
    have k : ∀ a μ, μ (R i x a) = TensorLinearForms (update l i μ) (ψ (update g i a)) := fun a μ => by
      have e := hx (μ ∘ₗ A i a ∘ₗ LinearMap.proj (c i a))
      rw [hψ (update g i a) (fun j => s j (update (fun j => (p j).1) i (c i a) j))
        (update (fun j => LinearMap.id) i (A i a)) (fun j => by
          by_cases h : j = i
          · subst h; simpa using hA j a
          · simpa [update_of_ne h, g] using r0 j _), ← hu2, Dd_map_eq_Dd_comp]
      refine e.symm.trans ?_
      congr 2; funext j
      by_cases h : j = i
      · subst h; simp
      · ext1 z; ext y; simp [update_of_ne h, l]
    refine hU i _ fun a a' B r => ?_
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro μ
    rw [map_sub, k, ← LinearMap.comp_apply μ B, k, hψ (update g i a) (update g i a')
      (update (fun j => LinearMap.id) i B) (fun j => by
        by_cases h : j = i
        · subst h; simpa using r
        · simpa [update_of_ne h] using r0 j _), Dd_map_eq_Dd_comp, update_comp_update_linearMap]
    simp
  refine ⟨map (fun i => (R i).restrict (p := (U i).comap (R i)) (q := U i) fun _ h => h) w, fun g => ?_⟩
  rw [hψ g (fun i => s i (c i (g i))) (fun i => A i (g i)) fun i => hA i _, ← hu2, ← hw, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  rfl
end InducedModule.Lang
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Lang
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymplecticTransfer hiding IndS
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem iwasawa_decomposition_blocks (β : Blocks n) (g : GLv (Fin n) v) : ∃ l p, ∃ k ∈ IntegralGLSubgroup v (Fin n), β.HasLeviComponent l p ∧ g = p * k := by
  obtain ⟨u, μ, k, hk, hu, e⟩ := iwasawa_GL g
  obtain ⟨l, hl⟩ := β.exists_hasLeviComponent (p := u * tμ n v μ) fun a b h => by
    have : b < a := not_le.1 fun c => (β.mono c).not_gt h
    have := hu a b this.le
    rw [Matrix.one_apply_ne (ne_of_gt ‹b < a›)] at this
    simp [tμ, diagonalGL_val, this]
  exact ⟨l, _, k, hk, hl, e⟩
theorem exists_tensor_induced_eval_eq {r : ℕ} {m : Fin r → ℕ} (β' : ∀ i, Blocks (m i)) (σ : ∀ i j, Rp (GLv ((β' i).B j) v)) (M : ℕ)
    (ψ : (∀ i, GLv (Fin (m i)) v) → ⨂[ℂ] i, ⨂[ℂ] j, (σ i j).Y)
    (h1 : ∀ (L : ∀ i j, GLv ((β' i).B j) v) p x, (∀ i, (β' i).HasLeviComponent (L i) (p i)) → ψ (p * x) = map (fun i => act (β' i) (σ i) 0 (L i)) (ψ x))
    (h2 : ∀ j x, (∀ i, j i ∈ PrincipalCongruenceSubgroupGL v _ M) → ψ (x * j) = ψ x) :
    ∃ w : ⨂[ℂ] i, ParabolicInducedSpace (β' i) (σ i) 0, ∀ g : ∀ i, GLv (Fin (m i)) v,
      map (fun i => LinearMap.proj (g i) ∘ₗ (ParabolicInducedSpace (β' i) (σ i) 0).subtype) w = ψ g := by
  choose T _ hT using fun i => cover_cosets (principalCongruenceSubgroupGL_open (v := v) (ι := Fin (m i)) M) integralGLSubgroup_compact
  refine exists_tensor_eval_eq (S := fun i => T i) _ (fun i x x' B => ∃ l p, ∃ j ∈ PrincipalCongruenceSubgroupGL v _ M, (β' i).HasLeviComponent l p ∧ x = p * x' * j ∧
    B = act (β' i) (σ i) 0 l) (fun i x => ⟨1, 1, 1, one_mem _, Blocks.HasLeviComponent.one, by simp,
      LinearMap.ext fun y => (act_one _ _ _ y).symm⟩) (fun i t => t.1) (fun i x => ?_) (fun i f hf => ?_) ψ fun g g' B h => ?_
  · obtain ⟨l, p, k, hk, hl, rfl⟩ := iwasawa_decomposition_blocks (β' i) x
    obtain ⟨t, ht, e⟩ := hT i k hk
    exact ⟨⟨t, ht⟩, _, l, p, _, e, hl, by simp [mul_assoc], rfl⟩
  · refine mem_I.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, principalCongruenceSubgroupGL_open M, fun j hj => funext fun g => ?_⟩, fun l p g e =>
      hf _ _ _ ⟨l, p, 1, one_mem _, e, by simp, rfl⟩⟩
    exact (hf (g * j) g _ ⟨1, 1, j, hj, Blocks.HasLeviComponent.one, by simp, rfl⟩).trans (act_one _ _ _ _)
  · choose l p j hj hl e1 e2 using h
    rw [show g = p * g' * j from funext e1, h2 _ _ hj, h1 l _ _ hl, funext e2]
theorem levi_K (β : Blocks n) {M : ℕ} {l : ∀ i, GLv (β.B i) v} (h : ∀ i, l i ∈ PrincipalCongruenceSubgroupGL v _ M) : β.levi l ∈ PrincipalCongruenceSubgroupGL v _ M := by
  have c : ∀ {l : ∀ i, GLv (β.B i) v}, (∀ i, Cong v M (l i).val) → Cong v M (β.levi l).val := fun {l} h a b => by
    by_cases e : β.blk b = β.blk a
    · simpa [Blocks.levi_val, Blocks.leviMatrix, e, one_apply, Subtype.ext_iff] using h _ ⟨a, rfl⟩ ⟨b, e⟩
    · have : a ≠ b := fun c => e (by rw [c])
      simp [Blocks.levi_val, Blocks.leviMatrix, e, one_apply_ne this, pow_nonneg (residueCard_pos₃ v).le]
  exact ⟨c fun i => (h i).1, by rw [← map_inv]; exact c fun i => (h i).2⟩
theorem rx_mem_principalCongruenceSubgroup {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) {M : ℕ} {j : GLv ι' v}
    (h : j ∈ PrincipalCongruenceSubgroupGL v _ M) : rx e j ∈ PrincipalCongruenceSubgroupGL v _ M := by
  have c : ∀ {j : GLv ι' v}, Cong v M j.val → Cong v M (rx e j).val := fun {j} h a b => by
    simpa [reindexGL_val₅, one_apply] using h (e.symm a) (e.symm b)
  exact ⟨c h.1, by rw [← map_inv]; exact c h.2⟩
section
variable {β : Blocks n} {m : Fin β.r → ℕ} {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)}
  {γ : Blocks n} {o : Fin γ.r ≃ Σ i, Fin (β' i).r}
  (h1 : ∀ i a, o (γ.blk (e i a).1) = ⟨i, (β' i).blk a⟩)
  (h2 : ∀ k k', k < k' ↔ (o k).1 < (o k').1 ∨ (o k).1 = (o k').1 ∧ (o k).2.val < (o k').2.val)
  {f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2} (hf : ∀ k a, (e _ (f k a).1).1 = a.1)
include h1 h2 hf
theorem exists_inParabolic_stages_of_refinement {l} {p : GLv (Fin n) v} (hp : γ.HasLeviComponent l p) : ∃ (M : _) (L : ∀ i j, GLv ((β' i).B j) v), β.HasLeviComponent M p ∧
    (∀ i, (β' i).HasLeviComponent (L i) (rx (e i).toEquiv.symm (M i))) ∧ ∀ k, rx (f k) (l k) = L (o k).1 (o k).2 := by
  obtain ⟨M, hM⟩ := β.exists_hasLeviComponent (p := p) fun a b h => hp.1 a b (by
    obtain ⟨i, a, rfl⟩ := ex_e e a; obtain ⟨j, b, rfl⟩ := ex_e e b
    rw [h2, h1, h1]; left; rwa [(e i a).2, (e j b).2] at h)
  have ev : ∀ i a b, (rx (e i).toEquiv.symm (M i)).val a b = p.val (e i a).1 (e i b).1 := fun i a b =>
    (hM.2 i _ _).symm
  choose L hL using fun i => (β' i).exists_hasLeviComponent (p := rx (e i).toEquiv.symm (M i)) fun a b h =>
    (ev i a b).trans (hp.1 _ _ (by rw [h2, h1, h1]; exact .inr ⟨rfl, h⟩))
  exact ⟨M, L, hM, hL, fun k => Units.ext (Matrix.ext fun a b => by
    rw [reindexGL_val₅, ← hp.2, ← hf, ← hf, ← (hL _).2, ev]; simp)⟩
theorem exists_inParabolic_refinement_of_stages {M} {L : ∀ i j, GLv ((β' i).B j) v} {p : GLv (Fin n) v} (hM : β.HasLeviComponent M p) (hL : ∀ i, (β' i).HasLeviComponent (L i) (rx (e i).toEquiv.symm (M i))) :
    ∃ l, γ.HasLeviComponent l p ∧ ∀ k, rx (f k) (l k) = L (o k).1 (o k).2 := by
  obtain ⟨l, hl⟩ := γ.exists_hasLeviComponent (p := p) fun a b h => by
    obtain ⟨i, a, rfl⟩ := ex_e e a; obtain ⟨j, b, rfl⟩ := ex_e e b
    rw [h2, h1, h1] at h
    rcases h with h | ⟨h, h'⟩
    · exact hM.1 _ _ (by rwa [(e i a).2, (e j b).2])
    · obtain rfl : j = i := h
      exact (hM.2 j _ _).trans ((hL j).1 a b h')
  obtain ⟨M', L', a, b, c⟩ := exists_inParabolic_stages_of_refinement h1 h2 hf hl
  obtain rfl := hM.unique a
  obtain rfl : L = L' := funext fun i => (hL i).unique (b i)
  exact ⟨l, hl, c⟩
theorem act_nest (σ : ∀ i j, Rp (GLv ((β' i).B j) v)) (N : (⨂[ℂ] i, ⨂[ℂ] j, (σ i j).Y) ≃ₗ[ℂ] ⨂[ℂ] k, (σ (o k).1 (o k).2).Y)
    (hN : ∀ (A : ∀ i j, (σ i j).Y →ₗ[ℂ] (σ i j).Y) y,
      N (map (fun i => map (A i)) y) = map (fun k => A (o k).1 (o k).2) (N y))
    {l} {L : ∀ i j, GLv ((β' i).B j) v} {M : ∀ i, GLv (Fin (m i)) v} (hL : ∀ i, (β' i).HasLeviComponent (L i) (M i)) (lk : ∀ k, rx (f k) (l k) = L (o k).1 (o k).2) (y) :
    act γ (fun k => reidx (f k) (σ _ _)) 0 l (N y) =
      (∏ i, (‖(M i).val.det‖ : ℂ) ^ β.rho i) • N (map (fun i => act (β' i) (σ i) 0 (L i)) y) := by
  have e1 : ∀ i, (‖(M i).val.det‖ : ℂ) ^ β.rho i • act (β' i) (σ i) 0 (L i) =
      map (fun j => (‖(L i j).val.det‖ : ℂ) ^ (β.rho i + (β' i).rho j) • (σ i j).π (L i j)) := fun i => by
    rw [AutomorphicRepresentationsGL.Lc.map_smul', act, smul_smul, (hL i).det, norm_prod, cpow_prod _ _ fun _ => norm_nonneg _, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [← Complex.cpow_add _ _ (norm_det_ne_zero _)]; simp
  rw [← map_smul, ← LinearMap.smul_apply, ← AutomorphicRepresentationsGL.Lc.map_smul']
  simp only [e1]
  rw [hN, act, ← AutomorphicRepresentationsGL.Lc.map_smul']
  congr 2; funext k
  rw [← lk, det_reindexGL₂, ← rho_split h1 h2]; simp; rfl
end
end InducedModule.Lang
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace InducedModule.Lang
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymplecticTransfer hiding IndS
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
def cM {r : ℕ} {ι : Fin r → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (z : Fin r → ℂ) (x : ∀ i, GLv (ι i) v) : ℂ :=
  ∏ i, (‖(x i).val.det‖ : ℂ) ^ z i
section
variable {r : ℕ} {ι : Fin r → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (z : Fin r → ℂ) (x y : ∀ i, GLv (ι i) v)
theorem cM_ne : cM z x ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ e => norm_det_ne_zero _ ((Complex.cpow_eq_zero_iff _ _).1 e).1
theorem cM_mul : cM z (x * y) = cM z x * cM z y := by
  simp only [cM, ← Finset.prod_mul_distrib, Pi.mul_apply, Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul]
  exact Finset.prod_congr rfl fun i _ => Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) _
theorem cM_K {M} (h : ∀ i, x i ∈ PrincipalCongruenceSubgroupGL v _ M) : cM z x = 1 := by simp [cM, fun i => norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ M (h i))]
end
section
variable {β : Blocks n} {m : Fin β.r → ℕ} {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)}
  {γ : Blocks n} {o : Fin γ.r ≃ Σ i, Fin (β' i).r}
  (h1 : ∀ i a, o (γ.blk (e i a).1) = ⟨i, (β' i).blk a⟩)
  (h2 : ∀ k k', k < k' ↔ (o k).1 < (o k').1 ∨ (o k).1 = (o k').1 ∧ (o k).2.val < (o k').2.val)
  {f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2} (hf : ∀ k a, (e _ (f k a).1).1 = a.1)
  {π : ∀ i, Rp (GLv (β.B i) v)} {σ : ∀ i j, Rp (GLv ((β' i).B j) v)} {τ : ∀ k, Rp (GLv (γ.B k) v)}
  {N : (⨂[ℂ] i, ⨂[ℂ] j, (σ i j).Y) ≃ₗ[ℂ] ⨂[ℂ] k, (τ k).Y}
  (hN : ∀ {l} {L : ∀ i j, GLv ((β' i).B j) v} {M : ∀ i, GLv (Fin (m i)) v}, (∀ i, (β' i).HasLeviComponent (L i) (M i)) →
    (∀ k, rx (f k) (l k) = L (o k).1 (o k).2) → ∀ y,
    act γ τ 0 l (N y) = cM β.rho M • N (map (fun i => act (β' i) (σ i) 0 (L i)) y))
  {T : ∀ i, (π i).Y →ₗ[ℂ] (GLv (Fin (m i)) v → ⨂[ℂ] j, (σ i j).Y)} {q : ∀ i, (π i).Y →ₗ[ℂ] ⨂[ℂ] j, (σ i j).Y}
  (hq : ∀ i g y, q i ((π i).π g y) = T i y (rx (e i).toEquiv.symm g))
theorem act_Q (M y) : N (map q (act β π 0 M y)) = cM β.rho (fun i => rx (e i).toEquiv.symm (M i)) •
      N (map (fun i => q i ∘ₗ (π i).π (M i)) y) := by
  rw [act, LinearMap.smul_apply, map_smul, map_smul, PiTensorProduct.map_comp]
  simp only [cM, det_reindexGL₂, Pi.zero_apply, zero_add]; rfl
include hq in
theorem uniq (hπ : ∀ i, (π i).Good) (Ti : ∀ i, Function.Injective (T i)) (y)
    (hy : ∀ l, N (map q (act β π 0 l y)) = 0) : y = 0 := by
  refine tensor_eq_zero_of_forall_map_eq_zero (fun i => (π i).π) (fun i => (hπ i).2) (fun i T hT => ?_) (map q) (fun c => ?_) fun l => ?_
  · obtain ⟨c, hc⟩ := (LocalHarmonicAnalysis.Jac.glD v _).schur (hπ i).1 (hπ i).2 T fun g => LinearMap.ext (hT g)
    exact ⟨c, fun x => by simp [hc]⟩
  · have : ∀ i, ∃ y, q i y ≠ 0 := fun i => by
      by_contra! c
      obtain ⟨y, hy⟩ := @exists_ne _ (hπ i).2.1 0
      refine hy (Ti i (funext fun g => ?_))
      have := hq i (rx (e i).toEquiv g) y
      rw [c, show rx (e i).toEquiv.symm (rx (e i).toEquiv g) = g from rx_rx_symm (e i).toEquiv.symm g] at this
      simp [← this]
    choose y hy using this
    exact tprod_ne (y := fun i => q i (y i)) hy (by rw [← map_tprod]; simpa using LinearMap.congr_fun c (tprod ℂ y))
  · have := N.map_eq_zero_iff.1 (hy l)
    rw [act, LinearMap.smul_apply, map_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (cM_ne (fun i => (0 : Fin β.r → ℂ) i + β.rho i) l)
include h1 h2 hf hN hq
theorem slice_ex (V : ∀ i, ParabolicInducedSpace (β' i) (σ i) 0 →ₗ[ℂ] (π i).Y) (hV : ∀ i u, T i (V i u) = u.1) {φ} (hφ : φ ∈ ParabolicInducedSpace γ τ 0) (g) :
    ∃ y, ∀ l, N (map q (act β π 0 l y)) = φ (β.levi l * g) := by
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL (((mem_I.1 hφ).1.rt g).mem_nhds (show rt 1 (rt g φ) = rt g φ from rightTranslate_one₃ _))
  let lv : (∀ i, GLv (Fin (m i)) v) → GLv (Fin n) v := fun x => β.levi fun i => rx (e i).toEquiv (x i)
  have lm : ∀ x y, lv (x * y) = lv x * lv y := fun x y => by
    rw [← map_mul]; exact congrArg β.levi (funext fun i => map_mul _ _ _)
  obtain ⟨w, hw⟩ := exists_tensor_induced_eval_eq β' σ M (fun x => (cM β.rho x)⁻¹ • N.symm (φ (lv x * g))) (fun L p x hL => by
    obtain ⟨l, hl, lk⟩ := exists_inParabolic_refinement_of_stages h1 h2 hf (L := L) (Blocks.hasLeviComponent_levi fun i => rx (e i).toEquiv (p i)) fun i => by
      rw [show rx (e i).toEquiv.symm (rx (e i).toEquiv (p i)) = p i from rx_rx_symm (e i).toEquiv.symm _]; exact hL i
    have := hN hL lk (N.symm (φ (lv x * g)))
    rw [N.apply_symm_apply] at this
    rw [lm, mul_assoc, (mem_I.1 hφ).2 l _ _ hl, cM_mul, map_smul, this, map_smul, N.symm_apply_apply, smul_smul]
    congr 1
    have := cM_ne β.rho p
    field_simp) fun j x hj => by
      have : φ (lv x * lv j * g) = φ (lv x * g) := congrFun (hM (lv j) (levi_K β fun i => rx_mem_principalCongruenceSubgroup _ (hj i))) (lv x)
      rw [cM_mul, cM_K _ j hj, mul_one, lm, this]
  refine ⟨map V w, fun l => ?_⟩
  rw [act_Q (e := e), ← LinearMap.comp_apply (map _), ← PiTensorProduct.map_comp]
  have e1 : (fun i => (q i ∘ₗ (π i).π (l i)) ∘ₗ V i) = fun i => LinearMap.proj (rx (e i).toEquiv.symm (l i)) ∘ₗ
      (ParabolicInducedSpace (β' i) (σ i) 0).subtype := funext fun i => LinearMap.ext fun u => by
    show q i ((π i).π _ _) = _
    rw [hq, hV]; rfl
  rw [e1, hw, map_smul, N.apply_symm_apply, smul_inv_smul₀ (cM_ne _ _)]
  simp only [lv, rx_rx_symm]
theorem compLeft_mem_induced (Tm : ∀ i y, T i y ∈ ParabolicInducedSpace (β' i) (σ i) 0) {φ} (hφ : φ ∈ ParabolicInducedSpace β π 0) :
    (N.toLinearMap ∘ₗ map q).compLeft _ φ ∈ ParabolicInducedSpace γ τ 0 := mem_I.2 ⟨(mem_I.1 hφ).1.comp (N.toLinearMap ∘ₗ map q), fun l p g hp => by
  obtain ⟨M, L, hM, hL, lk⟩ := exists_inParabolic_stages_of_refinement h1 h2 hf hp
  show N (map q (φ (p * g))) = act γ τ 0 l (N (map q (φ g)))
  have : (fun i => q i ∘ₗ (π i).π (M i)) = fun i => act (β' i) (σ i) 0 (L i) ∘ₗ q i := funext fun i =>
    LinearMap.ext fun y => (hq i _ y).trans (by
      have a := hq i 1 y
      rw [map_one, map_one, Module.End.one_apply] at a
      simpa [a] using (mem_I.1 (Tm i y)).2 _ _ 1 (hL i))
  rw [(mem_I.1 hφ).2 M p g hM, act_Q (e := e), hN hL lk, this, PiTensorProduct.map_comp]; rfl⟩
theorem onto (hπ : ∀ i, (π i).Good) (Ti : ∀ i, Function.Injective (T i))
    (V : ∀ i, ParabolicInducedSpace (β' i) (σ i) 0 →ₗ[ℂ] (π i).Y) (hV : ∀ i u, T i (V i u) = u.1) {φ} (hφ : φ ∈ ParabolicInducedSpace γ τ 0) :
    φ ∈ (ParabolicInducedSpace β π 0).map ((N.toLinearMap ∘ₗ map q).compLeft _) := by
  choose Φ hΦ using slice_ex h1 h2 hf @hN hq V hV hφ
  have u2 : ∀ g y, (∀ l, N (map q (act β π 0 l y)) = φ (β.levi l * g)) → Φ g = y := fun g y hy =>
    sub_eq_zero.1 (uniq (N := N) hq hπ Ti _ fun l => by rw [map_sub, map_sub, map_sub, hΦ, hy, sub_self])
  refine ⟨Φ, mem_I.2 ⟨?_, fun M p g hM => u2 _ _ fun l => ?_⟩, funext fun g => ?_⟩
  · obtain ⟨J, hJ, hj⟩ := smooth_iff_exists_open_subgroup.1 (mem_I.1 hφ).1
    exact smooth_iff_exists_open_subgroup.2 ⟨J, hJ, fun j h => funext fun g => u2 _ _ fun l => by
      rw [hΦ, ← mul_assoc]; exact (congrFun (hj j h) _).symm⟩
  · have a : β.HasLeviComponent (l * M * (l * M)⁻¹) (β.levi l * p * (β.levi (l * M))⁻¹) :=
      ((Blocks.hasLeviComponent_levi l).mul hM).mul (Blocks.hasLeviComponent_levi _).inv
    rw [mul_inv_cancel] at a
    obtain ⟨l', hl, lk⟩ := exists_inParabolic_refinement_of_stages h1 h2 hf (L := 1) a fun i => by
      rw [Pi.one_apply, Pi.one_apply, map_one]; exact Blocks.HasLeviComponent.one
    obtain rfl : l' = 1 := funext fun k => by
      have := congrArg (rx (f k).symm) (lk k)
      rwa [show rx (f k).symm (rx (f k) (l' k)) = l' k from rx_rx_symm (f k).symm _, Pi.one_apply, Pi.one_apply, map_one] at this
    have := (mem_I.1 hφ).2 _ _ (β.levi (l * M) * g) hl
    rw [act_one] at this
    rw [← act_mul, hΦ, ← this]; congr 1; group
  · have := hΦ g 1
    rwa [act_one, map_one, one_mul] at this
end
theorem stage2 {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} (hπ : ∀ i, (π i).Good) {m : Fin β.r → ℕ}
    (e : ∀ i, Fin (m i) ≃o β.B i) (β' : ∀ i, Blocks (m i)) (σ : ∀ i j, Rp (GLv ((β' i).B j) v))
    (ir : ∀ i, IrrFn (ParabolicInducedSpace (β' i) (σ i) 0))
    (h : ∀ i, Emb (ParabolicInducedSpace (β' i) (σ i) 0) (reidx (e i).toEquiv (π i))) :
    ∃ (γ : Blocks n) (o : Fin γ.r ≃ Σ i, Fin (β' i).r) (f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2),
      (∀ k k', k < k' ↔ (o k).1 < (o k').1 ∨ (o k).1 = (o k').1 ∧ (o k).2.val < (o k').2.val) ∧
      ∀ τ, Quo (ParabolicInducedSpace β π 0) τ → Quo (ParabolicInducedSpace γ (fun k => reidx (f k) (σ _ _)) 0) τ := by
  obtain ⟨γ, o, h1, h2⟩ := refine β e β'
  choose f hf using ex_f h1
  obtain ⟨T, Ti, Tm, Te⟩ : ∃ T : ∀ i, (π i).Y →ₗ[ℂ] (GLv (Fin (m i)) v → ⨂[ℂ] j, (σ i j).Y),
      (∀ i, Function.Injective (T i)) ∧ (∀ i y, T i y ∈ ParabolicInducedSpace (β' i) (σ i) 0) ∧
      ∀ i g y, T i ((π i).π (rx (e i).toEquiv g) y) = rt g (T i y) := by
    choose T a b c using h
    exact ⟨T, a, b, c⟩
  have Tr : ∀ i, LinearMap.range (T i) = ParabolicInducedSpace (β' i) (σ i) 0 := fun i =>
    ((ir i).2 _ (by rintro _ ⟨y, rfl⟩; exact Tm i y) (by rintro g _ ⟨y, rfl⟩; exact ⟨_, Te i g y⟩)).resolve_left fun c => by
      obtain ⟨y, hy⟩ := @exists_ne _ (hπ i).2.1 0
      exact hy (Ti i ((c.le ⟨y, rfl⟩).trans (map_zero _).symm))
  obtain ⟨V, hV⟩ : ∃ V : ∀ i, ParabolicInducedSpace (β' i) (σ i) 0 →ₗ[ℂ] (π i).Y, ∀ i u, T i (V i u) = u.1 :=
    ⟨fun i => ((LinearEquiv.ofInjective _ (Ti i)).trans (LinearEquiv.ofEq _ _ (Tr i))).symm.toLinearMap, fun i u =>
    congrArg Subtype.val (((LinearEquiv.ofInjective _ (Ti i)).trans (LinearEquiv.ofEq _ _ (Tr i))).apply_symm_apply u)⟩
  obtain ⟨N, hN⟩ := nest (fun i j => (σ i j).Y) o
  have hq : ∀ i g y, (LinearMap.proj 1 ∘ₗ T i) ((π i).π g y) = T i y (rx (e i).toEquiv.symm g) := fun i g y => by
    have := congrFun (Te i (rx (e i).toEquiv.symm g) y) 1
    rw [rx_rx_symm] at this
    simpa [rt] using this
  have hN' := @act_nest _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ hf σ N hN
  refine ⟨γ, o, f, h2, fun ρ hρ => ?_⟩
  have on := le_antisymm (a := (ParabolicInducedSpace β π 0).map _) (b := ParabolicInducedSpace γ (fun k => reidx (f k) (σ _ _)) 0)
    (by rintro _ ⟨φ, hφ, rfl⟩; exact compLeft_mem_induced h1 h2 hf (τ := fun k => reidx (f k) (σ _ _)) (N := N) @hN' hq Tm hφ)
    fun φ hφ => onto h1 h2 hf (τ := fun k => reidx (f k) (σ _ _)) (N := N) @hN' hq hπ Ti V hV hφ
  rw [← on]
  exact quo_map _ (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0) (fun φ hφ h0 => funext fun g => uniq (τ := fun k => reidx (f k) (σ _ _))
    (N := N) hq hπ Ti _ fun l => by
    rw [← (mem_I.1 hφ).2 l _ g (Blocks.hasLeviComponent_levi l)]; exact congrFun h0 _) (fun _ _ => rfl) hρ
end InducedModule.Lang
namespace InducedModule
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc SymmetricPowerDeduction.Loc WeilDeligneTheory
theorem langF : FinitePlaceLanglandsQuotient := fun W P x n β π h0 hp ρ gρ qρ => by
  have h := fun i => (h0 i).1
  let e := fun i => monoEquivOfFin (β.B i) rfl
  choose β' a σ e1 g m using fun i => std W P ((isRec P.ht x).dim _ _ (h i))
  have ir : ∀ i, IrrFn (ParabolicInducedSpace (β' i) (σ i) 0) := fun i =>
    ((P.z1 x _ (β' i) (σ i)).2 (a i) (g i) (m i)).2.2 (by rw [← e1]; exact (h0 i).2)
  obtain ⟨γ, o, f, h2, L⟩ := Lang.stage2 h e β' σ ir fun i => by
    obtain ⟨⟨ρ, gρ, q⟩, -⟩ := (P.z1 x _ (β' i) (σ i)).2 (a i) (g i) (m i)
    have := gρ.2.1
    refine emb_iso (quo_emb (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (ir i) q) ((isRec P.ht x).inj _ _ _ gρ (good_reidx _ (h i)) ?_)
    rw [rec_reidx P _ (h i), (isRec P.ht x).lang _ _ _ _ ρ (g i) (m i) gρ q, e1]
  have e2 : ∑ k, ({a (o k).1 (o k).2} : Par x) = ∑ i, rec' x _ (π i) := by
    simp only [e1]
    rw [Equiv.sum_comp o fun k => ({a k.1 k.2} : Par x), Fintype.sum_sigma]
  have g2 : ∀ k, (reidx (f k) (σ _ _)).Good ∧ rec' x _ (reidx (f k) (σ _ _)) = {a (o k).1 (o k).2} := fun k =>
    ⟨good_reidx _ (g _ _).1, (rec_reidx P _ (g _ _).1).trans (g _ _).2⟩
  have m2 : ∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (a (o i).1 (o i).2) (a (o j).1 (o j).2) := fun i j l => by
    have := (h2 i j).1 l
    generalize o i = s at this ⊢; generalize o j = t at this ⊢
    obtain ⟨s, s'⟩ := s; obtain ⟨t, t'⟩ := t
    rcases this with c | ⟨c, c'⟩
    · exact hp s t c _ (e1 s ▸ AutomorphicComparison.mem_sum_sing.2 ⟨s', rfl⟩) _ (e1 t ▸ AutomorphicComparison.mem_sum_sing.2 ⟨t', rfl⟩)
    · obtain rfl : s = t := c
      exact m s s' t' c'
  exact ((isRec P.ht x).lang _ _ _ _ ρ g2 m2 gρ (L ρ qρ)).trans e2
end InducedModule
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace InducedModule.Lang
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc SymmetricPowerDeduction.Loc
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pull gm gm_gm gm_surj)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepComparison (HasDeterminantExponent ExtendsToCompletion)
open WeilDeligneDictionary (ptOf)
open CharactersWithLocalConditions (Fld)
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L}
  {n : ℕ} {c : Fv K v ≃+* Fv L w} {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) w)} {z : Fin β.r → ℂ}
theorem rightInvariant_map_funLeft {X : Type} [AddCommGroup X] [Module ℂ X] {A : Submodule ℂ (GLv (Fin n) w → X)} (h : IsRightInvariantSpace A) :
    IsRightInvariantSpace (A.map (LinearMap.funLeft ℂ X (gm c))) := by
  rintro g _ ⟨f, hf, rfl⟩
  exact ⟨_, h (gm c g) f hf, funext fun u => congrArg f (map_mul (gm c) u g).symm⟩
theorem subquotient_induced_pullback (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) w)} :
    IsSubquotientRep (ParabolicInducedSpace β π z) ρ → IsSubquotientRep (ParabolicInducedSpace β (fun i => pull c (π i)) z) (pull c ρ) := fun ⟨A, a, b, T, d, e⟩ => by
  have k : ∀ f : GLv (Fin n) w → _, T ((f ∘ gm c) ∘ gm c.symm) = T f := fun f =>
    congrArg T (funext fun g => congrArg f (gm_gm g))
  refine ⟨A.map (LinearMap.funLeft ℂ _ (gm c)), ?_, rightInvariant_map_funLeft b, T ∘ₗ LinearMap.funLeft ℂ _ (gm c.symm),
    eq_top_iff.2 fun y _ => ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; exact h.ind (a hf)
  · obtain ⟨f, hf, rfl⟩ := d.ge (Submodule.mem_top (x := y))
    exact ⟨_, ⟨f, hf, rfl⟩, k f⟩
  · rintro g _ ⟨f, hf, rfl⟩
    refine Eq.trans ?_ ((k _).trans ((e (gm c g) f hf).trans (congrArg _ (k f).symm)))
    exact congrArg T (funext fun u => congrArg f (map_mul (gm c) _ g))
theorem irr_pull (h : IsNormPreservingLocalIso c) (g : ∀ i, (π i).Good) (ir : IrrFn (ParabolicInducedSpace β (fun i => pull c (π i)) z)) : IrrFn (ParabolicInducedSpace β π z) := by
  have inj : ∀ f f' : GLv (Fin n) w → ⨂[ℂ] i, (π i).Y, f ∘ gm c = f' ∘ gm c → f = f' := fun f f' e => funext fun u => by
    obtain ⟨u, rfl⟩ := gm_surj (c := c) u; exact congrFun e u
  refine ⟨ind_ne g, fun I a b => (ir.2 (I.map (LinearMap.funLeft ℂ _ (gm c))) ?_ (rightInvariant_map_funLeft b)).imp
    (fun e => eq_bot_iff.2 fun f hf => inj f 0 (e.le ⟨f, hf, rfl⟩)) fun e => a.antisymm fun f hf => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; exact h.ind (a hf)
  · obtain ⟨f', a, b⟩ := e.ge (h.ind hf)
    rwa [← inj f' f b]
end
theorem no_prec {l : SymmetricPowerDeduction.Loc} {a b : l.Irr × ℝ} {s t : ℝ} (ha : |a.2 - s| < 1 / 2) (hb : |b.2 - t| < 1 / 2) (h : t ≤ s) :
    ¬ ZelevinskySegmentPrecedes a b := by
  rintro ⟨-, k, h1, -, h2, h3⟩
  have := abs_lt.1 ha; have := abs_lt.1 hb
  have h3 : (l.len a.1 : ℝ) + 1 ≤ k + l.len b.1 := by exact_mod_cast h3
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
  linarith
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {σ : k ≃+* K} {v : Pl K}
theorem rec_loc (S : SupercuspidalCorrespondenceExists) {n : ℕ} {π' : Cusp k (Fin n)} {π : Cusp K (Fin n)} (hc : IsConj σ π' π) {c} (E : ExtendsToCompletion σ v c) :
    rec' (ptOf σ v) _ (pull c (π.loc v)) = π'.par (ptOf σ v) := by
  obtain ⟨c0, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (AutomorphicRepresentationsGL.plE σ v) v hc (AutomorphicRepresentationsGL.over_placeTransport σ v)
  obtain rfl : c = c0 := WeilDeligneDictionary.LocalComponentParameter.c_eq E.1.cont c1.continuous fun a => (E.2 a a rfl).trans (c2 a).symm
  exact WeilDeligneDictionary.LocalComponentParameter.rec_iso S _ c3.1 ((LocalHarmonicAnalysis.locAll.1 k n π' (AutomorphicRepresentationsGL.plE σ v)).2.2.1 _ c3)
theorem near (S : SupercuspidalCorrespondenceExists) {n : ℕ} (hn : 0 < n) {π' : Cusp k (Fin n)} {π : Cusp K (Fin n)} (hc : IsConj σ π' π) {x : ℝ}
    (e : HasDeterminantExponent π x) : ∀ a ∈ π'.par (ptOf σ v), |a.2 - x| < 1 / 2 := fun a ha => by
  have := LocalHarmonicAnalysis.cuspidal_exponents_small LocalCoefficients.wlf (LocalLanglandsCorrespondence.recs.locP S) LocalHarmonicAnalysis.locAll.1 (ptOf σ v) n _ hn
    ((AutomorphicRepComparison.CuspFormModelComparison.conj_unit (AutomorphicRepComparison.CuspFormModelComparison.conj_twAbs hc _)).1 e)
  rw [WeilDeligneDictionary.LocalComponentParameter.tw_par S] at this
  exact this _ (Multiset.mem_map_of_mem _ ha)
variable {r : ℕ} {m : Fin r → ℕ} (h : ∀ i, 0 < m i) {π : ∀ i, Cusp K (Fin (m i))} {π' : ∀ i, Cusp k (Fin (m i))}
theorem good_R (i) : (locR π h v i).Good := good_reidx _ (LocalHarmonicAnalysis.locAll.1 K _ (π i) v).1.1
theorem rec_R (S : SupercuspidalCorrespondenceExists) (hc : ∀ i, IsConj σ (π' i) (π i)) {c} (E : ExtendsToCompletion σ v c) (i) :
    rec' (ptOf σ v) _ (pull c (locR π h v i)) = (π' i).par (ptOf σ v) := by
  rw [← rec_loc S (hc i) E]
  exact ((isRec (LocalLanglandsCorrespondence.recs.locP S).ht _).iso _ _ (blockOrderIso h i).symm.toEquiv _ _ (E.1.good (LocalHarmonicAnalysis.locAll.1 K _ (π i) v).1.1)
    ⟨.refl _ _, fun g y => rfl⟩).symm
theorem model (K : Type) [Field K] [NumberField K] (v : Pl K) :
    ∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* K) (c : _), ExtendsToCompletion σ v c := by
  let i : K →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : K ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have : NumberField i.fieldRange := NumberField.of_ringEquiv K _ s
  obtain ⟨c, c1, c2⟩ := (over_placeTransport s.symm v).equiv
  refine ⟨i.fieldRange, this, s.symm, c, ⟨c1.norm_map_of_map_zero (map_zero _), (Over.residue_card_eq_of_over (over_placeTransport _ v)).symm⟩,
    fun a b e => ?_⟩
  obtain rfl : a = b := Subtype.ext e
  exact c2 a
end InducedModule.Lang
namespace InducedModule
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc SymmetricPowerDeduction.Loc Lang
theorem asLq : AsLq := fun LF S K _ _ r m h π v => by
  have P := LocalLanglandsCorrespondence.recs.locP S
  refine ⟨fun τ g s k _ σ π' c hc E => ?_, fun x hx an => ?_⟩
  · rw [supp LocalCoefficients.wlf P _ _ _ _ (fun i => E.1.good (good_R h i)) (E.1.good g) (subquotient_induced_pullback E.1 s)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rec_tw LocalCoefficients.wlf P (E.1.good (good_R h i)), rec_R h S hc E]
    exact WeilDeligneDictionary.LocalComponentParameter.twistParameter_zero _
  have A : ∀ τ : Rp (GLv (Fin (∑ i, m i)) v), τ.Good → Quo (localInducedModule π h v) τ →
      ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* K) (π' : ∀ i, Cusp k (Fin (m i))) c, (∀ i, IsConj σ (π' i) (π i)) →
        AutomorphicRepComparison.ExtendsToCompletion σ v c → rec' (WeilDeligneDictionary.ptOf σ v) _ (AutomorphicRepresentationsGL.Ld.pull c τ) = ∑ i, (π' i).par (WeilDeligneDictionary.ptOf σ v) :=
    fun τ g q k _ σ π' c hc E => by
      have N := fun i => near (v := v) S (h i) (hc i) (hx i)
      rw [LF LocalCoefficients.wlf P (WeilDeligneDictionary.ptOf σ v) _ (blks h) (fun i => AutomorphicRepresentationsGL.Ld.pull c (locR π h v i))
        (fun i => ⟨E.1.good (good_R h i), by
          rw [rec_R h S hc E]; exact fun a ha b hb => no_prec (N i a ha) (N i b hb) le_rfl⟩)
        (fun i j l => by
          rw [rec_R h S hc E, rec_R h S hc E]; exact fun a ha b hb => no_prec (N i a ha) (N j b hb) (an l.le))
        _ (E.1.good g) (E.1.quo q)]
      exact Finset.sum_congr rfl fun i _ => rec_R h S hc E i
  obtain ⟨k, _, σ, c, E⟩ := model K v
  let π' : ∀ i, Cusp k (Fin (m i)) := fun i => ⟨_, isCusp_map_adelicTransport σ (π i).2⟩
  have hc : ∀ i, IsConj σ (π' i) (π i) := fun i => (isConj_iff σ).2 rfl
  refine ⟨fun τ g q => ⟨fun s => ?_, A τ g q⟩, fun e => ?_⟩
  · refine RamanujanSelberg.CompletionIsometryTransport.sph_iso (RamanujanSelberg.CompletionIsometryTransport.pp τ) (RamanujanSelberg.CompletionIsometryTransport.sph_pull E.1.symm ((P.cas (WeilDeligneDictionary.ptOf σ v) _ _ (E.1.good g)).2 ?_))
    rw [A τ g q k σ π' c hc E, AutomorphicComparison.unr_sum]
    intro i
    rw [← rec_loc S (hc i) E]
    exact (P.cas (WeilDeligneDictionary.ptOf σ v) _ _ (E.1.good (LocalHarmonicAnalysis.locAll.1 K _ (π i) v).1.1)).1 (RamanujanSelberg.CompletionIsometryTransport.sph_pull E.1 (s i))
  · refine irr_pull E.1 (good_R h) (zelevinsky_irreducible_induced_and_rec_eq_sum (x := WeilDeligneDictionary.ptOf σ v) LocalCoefficients.wlf P (fun i => E.1.good (good_R h i)) fun a ha b hb => ?_).1
    obtain ⟨i, -, ha⟩ := Multiset.mem_sum.1 ha
    obtain ⟨j, -, hb⟩ := Multiset.mem_sum.1 hb
    rw [rec_R h S hc E] at ha hb
    exact no_prec (near S (h i) (hc i) (hx i) a ha) (near S (h j) (hc j) (hx j) b hb) (e j i).le
end InducedModule
end
end
