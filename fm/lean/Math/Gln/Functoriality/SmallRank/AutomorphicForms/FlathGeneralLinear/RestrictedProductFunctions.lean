import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RestrictedProductData
open SymplecticTransfer AdelicSymplecticBasics
variable {I : Type} {G : I → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] {H : Type} [Group H]
  [TopologicalSpace H] (R : RestrictedProductData I G H)
def upd (h : H) (v : I) (g : G v) : H := h * (R.emb v (R.ev v h))⁻¹ * R.emb v g
@[simp] theorem eval_update_self (h v g) : R.ev v (R.upd h v g) = g := by simp [upd, R.ev_emb]
theorem eval_update_of_ne (h) {v v'} (g) (e : v' ≠ v) : R.ev v' (R.upd h v g) = R.ev v' h := by simp [upd, R.ev_ne _ _ _ e]
theorem update_eval_self (h v) : R.upd h v (R.ev v h) = h := by simp [upd]
theorem update_update_same (h v g g') : R.upd (R.upd h v g) v g' = R.upd h v g' := by simp [upd, R.ev_emb]
theorem restrictedProduct_update_comm (h) {v v'} (g g') (e : v' ≠ v) : R.upd (R.upd h v g) v' g' = R.upd (R.upd h v' g') v g :=
  R.ext _ _ fun w => by
    by_cases a : w = v
    · subst a; rw [R.eval_update_of_ne _ _ e.symm, eval_update_self, eval_update_self]
    by_cases b : w = v'
    · subst b; rw [R.eval_update_of_ne _ _ e, eval_update_self, eval_update_self]
    · simp only [R.eval_update_of_ne _ _ a, R.eval_update_of_ne _ _ b]
theorem mul_update_eq_update_mul_update (h k v g) : R.upd (h * k) v g = R.upd h v g * R.upd k v 1 := R.ext _ _ fun w => by
  by_cases a : w = v
  · subst a; simp
  · simp only [R.eval_update_of_ne _ _ a, map_mul]
theorem update_mul_eq_update_mul_embedding (h v g k) : R.upd h v (g * k) = R.upd h v g * R.emb v k := by simp [upd, mul_assoc]
theorem restrictedProduct_update_one (v) : R.upd 1 v 1 = 1 := by simp [upd]
theorem exists_cut (S : Finset I) (h : H) : ∃ h', (∀ v ∉ S, R.ev v h' = R.ev v h) ∧ ∀ v ∈ S, R.ev v h' = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨h, by simp⟩
  | insert a S ha ih =>
    obtain ⟨h', h1, h2⟩ := ih
    refine ⟨R.upd h' a 1, fun v hv => ?_, fun v hv => ?_⟩
    · rw [Finset.mem_insert, not_or] at hv
      rw [R.eval_update_of_ne _ _ hv.1, h1 v hv.2]
    · by_cases e : v = a
      · subst e; simp
      · rw [R.eval_update_of_ne _ _ e, h2 v ((Finset.mem_insert.1 hv).resolve_left e)]
theorem fp_S [DecidableEq I] {g : I → ℂ} (hg : ∀ᶠ v in cofinite, g v = 1) (S : Finset I) :
    ∏ᶠ v, g v = (∏ v ∈ S, g v) * ∏ᶠ v, if v ∈ S then 1 else g v := by
  have : g = fun v => (if v ∈ S then g v else 1) * if v ∈ S then 1 else g v := funext fun v => by split_ifs <;> simp
  conv_lhs => rw [this]
  have a : (Function.mulSupport fun v => if v ∈ S then g v else 1) ⊆ S := fun v hv => by
    by_contra e; exact hv (if_neg e)
  rw [finprod_mul_distrib (S.finite_toSet.subset a)
    ((Filter.eventually_cofinite.1 hg).subset fun v hv e => hv (by simp only [e, ite_self])),
    finprod_eq_prod_of_mulSupport_subset (s := S) _ a]
  exact congrArg (· * _) (Finset.prod_congr rfl fun v hv => if_pos hv)
theorem sph_one {G : Type} [Group G] {K : Subgroup G} {W : G → ℂ} (h : Sph K W) {k} (hk : k ∈ K) : W k = 1 := by
  have := congrFun (h.2 k hk) 1
  rwa [rt, one_mul, h.1] at this
theorem ae_one {W : ∀ v, G v → ℂ} (hW : ∀ᶠ v in cofinite, Sph (R.Kc v 0) (W v)) (h : H) :
    ∀ᶠ v in cofinite, W v (R.ev v h) = 1 := (hW.and (R.ae h)).mono fun v e => sph_one e.1 e.2
theorem base [DecidableEq I] {S : Finset I} {W : ∀ v, G v → ℂ} {f : H → ℂ} (h1 : ∀ v ∉ S, Sph (R.Kc v 0) (W v))
    (h2 : ∀ v ∉ S, ∀ h, f h = W v (R.ev v h) * f (R.upd h v 1))
    (h3 : ∀ k, (∀ v ∉ S, R.ev v k ∈ R.Kc v 0) → (∀ v ∈ S, R.ev v k = 1) → f k = f 1) (h : H)
    (hh : ∀ v ∈ S, R.ev v h = 1) : f h = f 1 * ∏ᶠ v, if v ∈ S then 1 else W v (R.ev v h) := by
  have key : ∀ T : Finset I, ∀ h, (∀ v ∈ S, R.ev v h = 1) → (∀ v ∉ T, R.ev v h ∈ R.Kc v 0) →
      f h = f 1 * ∏ v ∈ T, if v ∈ S then 1 else W v (R.ev v h) := fun T => by
    induction T using Finset.induction_on with
    | empty => intro h a b; simpa using h3 h (fun v _ => b v (by simp)) a
    | insert a T ha ih =>
      intro h b c
      rw [Finset.prod_insert ha]
      split_ifs with e
      · rw [one_mul]
        refine ih h b fun v hv => ?_
        by_cases o : v = a
        · subst o; rw [b v e]; exact one_mem _
        · exact c v (by simp [o, hv])
      · rw [h2 a e h, ih (R.upd h a 1) (fun v hv => by rw [R.eval_update_of_ne _ _ (fun o : v = a => e (o ▸ hv)), b v hv]) fun v hv => by
          by_cases o : v = a
          · subst o; simp
          · rw [R.eval_update_of_ne _ _ o]; exact c v (by simp [o, hv]), mul_left_comm]
        congr 2
        exact Finset.prod_congr rfl fun v hv => by rw [R.eval_update_of_ne _ _ fun o : v = a => ha (o ▸ hv)]
  rw [key (Filter.eventually_cofinite.1 (R.ae h)).toFinset h hh fun v hv => by simpa using hv,
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_]
  by_contra e
  refine hv ?_
  dsimp only
  split_ifs with o
  · rfl
  · exact sph_one (h1 v o) (by simpa using e)
theorem span_lem (V : ∀ v, Submodule ℂ (G v → ℂ)) [∀ v, FiniteDimensional ℂ (V v)] (S : Finset I) :
    ∀ (W : ∀ v, G v → ℂ) (f : H → ℂ), (∀ v ∉ S, Sph (R.Kc v 0) (W v)) →
    (∀ v ∈ S, ∀ h, (fun g => f (R.upd h v g)) ∈ V v) → (∀ v ∉ S, ∀ h, f h = W v (R.ev v h) * f (R.upd h v 1)) →
    (∀ h k, (∀ v ∉ S, R.ev v k ∈ R.Kc v 0) → (∀ v ∈ S, R.ev v k = 1) → f (h * k) = f h) →
    f ∈ Submodule.span ℂ {P | ∃ W' : ∀ v, G v → ℂ, (∀ v ∈ S, W' v ∈ V v) ∧ (∀ v ∉ S, W' v = W v) ∧
      P = fun h => ∏ᶠ v, W' v (R.ev v h)} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro W f h1 _ h2 h3
    have : f = f 1 • fun h => ∏ᶠ v, W v (R.ev v h) := funext fun h => by
      simpa using R.base h1 h2 (fun k a b => by simpa using h3 1 k a b) h (by simp)
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨W, by simp, by simp, rfl⟩)
  | insert a S ha ih =>
    intro W f h1 h0 h2 h3
    have ne : ∀ v ∈ S, v ≠ a := fun v hv o => ha (o ▸ hv)
    have s1 : ∀ v ∉ S, Sph (R.Kc v 0) (Function.update W a 1 v) := fun v hv => by
      by_cases o : v = a
      · subst o; rw [Function.update_self]; exact ⟨rfl, fun _ _ => rfl⟩
      · rw [Function.update_of_ne o]; exact h1 v (by simp [o, hv])
    have k := fun x => ih (Function.update W a 1) (fun h => f (R.upd h a x)) s1
      (fun v hv h => by
        simp only [R.restrictedProduct_update_comm h _ x (ne v hv).symm]; exact h0 v (Finset.mem_insert_of_mem hv) _)
      (fun v hv h => by
        by_cases o : v = a
        · subst o; simp [update_update_same]
        · rw [Function.update_of_ne o, h2 v (by simp [o, hv]) (R.upd h a x), R.eval_update_of_ne _ _ o, R.restrictedProduct_update_comm _ _ _ o])
      (fun h k b c => by
        rw [mul_update_eq_update_mul_update]
        refine h3 _ _ (fun v hv => ?_) fun v hv => ?_
        · rw [Finset.mem_insert, not_or] at hv
          rw [R.eval_update_of_ne _ _ hv.1]; exact b v hv.2
        · by_cases o : v = a
          · subst o; simp
          · rw [R.eval_update_of_ne _ _ o, c v ((Finset.mem_insert.1 hv).resolve_left o)])
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : V a => x.1)) := by
      rw [show (Set.range fun x : V a => x.1) = V a from Subtype.range_coe, Submodule.span_eq]; infer_instance
    obtain ⟨m, t, c, hc⟩ := E4.exists_lagrange_dual_expansion fun x : V a => x.1
    have e : f = ∑ j, ∑ x ∈ (c j).support, c j x • ((fun h => (t j).1 (R.ev a h)) * fun h => f (R.upd h a x)) :=
      funext fun h => by
        have := congrFun (hc _ (Submodule.subset_span ⟨⟨_, h0 a (Finset.mem_insert_self _ _) h⟩, rfl⟩)) (R.ev a h)
        simp only [update_eval_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sum, Finset.sum_mul] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
        rw [this]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    refine sum_mem fun j _ => sum_mem fun x _ => Submodule.smul_mem _ _ ?_
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ p q => by rw [mul_add]; exact add_mem p q)
      (fun c a _ p => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ p) (k x)
    rintro _ ⟨W', p1, p2, rfl⟩
    have ae : ∀ᶠ v in cofinite, Sph (R.Kc v 0) (W' v) :=
      S.eventually_cofinite_notMem.mono fun v hv => p2 v hv ▸ s1 v hv
    refine Submodule.subset_span ⟨Function.update W' a (t j).1, fun v hv => ?_, fun v hv => ?_, funext fun h => ?_⟩
    · by_cases o : v = a
      · subst o; simp
      · rw [Function.update_of_ne o]; exact p1 v ((Finset.mem_insert.1 hv).resolve_left o)
    · rw [Finset.mem_insert, not_or] at hv
      rw [Function.update_of_ne hv.1, p2 v hv.2, Function.update_of_ne hv.1]
    · rw [Pi.mul_apply, fp_S (R.ae_one ae h) {a}, fp_S (g := fun v => Function.update W' a (t j).1 v (R.ev v h)) (((R.ae_one ae h).and (eventually_cofinite_ne a)).mono
        fun v e => by rw [Function.update_of_ne e.2, e.1]) {a}]
      simp only [Finset.prod_singleton, Function.update_self, p2 a ha, Pi.one_apply, one_mul, Finset.mem_singleton]
      congr 2; funext v
      split_ifs with o
      · rfl
      · rw [Function.update_of_ne o]
end LocalHarmonicAnalysis.RestrictedProductData
