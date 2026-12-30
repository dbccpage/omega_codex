import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocalToGlobal

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Filter Function
open scoped Classical
variable {p n : ℕ} {B M : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [AddCommGroup M] {ρ : Representation ℤ B M} (F : Subgroup B)
abbrev Sc := {y : B ⧸ F → B // ∀ q, (y q : B ⧸ F) = q}
instance : MulAction B (Sc F) where
  smul b y := ⟨fun q => b * y.1 (b⁻¹ • q), fun q => (congrArg (b • ·) (y.2 (b⁻¹ • q))).trans (smul_inv_smul b q)⟩
  one_smul y := Subtype.ext (funext fun q => show 1 * y.1 (1⁻¹ • q) = _ by simp)
  mul_smul a b y := Subtype.ext (funext fun q => show a * b * y.1 ((a * b)⁻¹ • q) = a * (b * y.1 (b⁻¹ • a⁻¹ • q)) by simp [mul_smul, mul_assoc])
variable {F}
theorem continuous_apply_inv_smul [DiscreteTopology (B ⧸ F)] {X A : Type} [TopologicalSpace X] [TopologicalSpace A] {b : X → B} {y : X → B ⧸ F → A} (cb : Continuous b) (cy : Continuous y) (q) : Continuous fun x => y x ((b x)⁻¹ • q) :=
  (continuous_prod_of_discrete_left.2 fun q => continuous_apply q : Continuous fun a : (B ⧸ F) × (B ⧸ F → A) => a.2 a.1).comp ((cb.inv.smul continuous_const).prodMk cy)
instance [DiscreteTopology (B ⧸ F)] : ContinuousSMul B (Sc F) := ⟨(continuous_pi fun q => continuous_fst.mul (continuous_apply_inv_smul continuous_fst (continuous_subtype_val.comp continuous_snd) q)).subtype_mk _⟩
def rt (q : B ⧸ F) (u : F) (y : Sc F) : Sc F := ⟨update y.1 q (y.1 q * u), fun r => by
  by_cases h : r = q
  · rw [h, update_self, QuotientGroup.mk_mul_of_mem _ u.2, y.2]
  · rw [update_of_ne h, y.2]⟩
theorem continuous_rightTranslate₂ (q : B ⧸ F) : Continuous fun a : F × Sc F => rt q a.1 a.2 :=
  continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_snd).update q (((continuous_apply q).comp (continuous_subtype_val.comp continuous_snd)).mul (continuous_subtype_val.comp continuous_fst)))
section
omit [TopologicalSpace B] [IsTopologicalGroup B]
theorem rightTranslate_mul₈ (q : B ⧸ F) (u v : F) (y) : rt q (u * v) y = rt q v (rt q u y) := Subtype.ext (by simp [rt, mul_assoc])
theorem rightTranslate_one₁₄ (q : B ⧸ F) (y) : rt q 1 y = y := Subtype.ext (by simp [rt])
theorem rightTranslate_comm₂ {q r : B ⧸ F} (h : q ≠ r) (u v : F) (y) : rt q u (rt r v y) = rt r v (rt q u y) := Subtype.ext (by simp [rt, h, h.symm, update_comm h])
theorem inv_smul_rightTranslate (b : B) (q : B ⧸ F) (u : F) (y) : b⁻¹ • rt q u y = rt (b⁻¹ • q) u (b⁻¹ • y) := Subtype.ext (funext fun r => by
  change b⁻¹ * update y.1 q _ (b⁻¹⁻¹ • r) = update (fun q => b⁻¹ * y.1 (b⁻¹⁻¹ • q)) _ (b⁻¹ * y.1 (b⁻¹⁻¹ • b⁻¹ • q) * u) r
  by_cases h : r = b⁻¹ • q
  · simp [h, mul_assoc]
  · rw [update_of_ne h, update_of_ne fun e => h (by simp [← e])])
end
variable (M) in
def rr (q : B ⧸ F) : Representation ℤ F (LocallyConstant (Sc F) M) where
  toFun u := LocallyConstant.comapₗ ℤ ⟨rt q u, (continuous_rightTranslate₂ q).comp (continuous_const.prodMk continuous_id)⟩
  map_one' := by ext f y; exact congrArg f (rightTranslate_one₁₄ q y)
  map_mul' u v := by ext f y; exact congrArg f (rightTranslate_mul₈ q u v y)
variable (x : Fin n → F)
def ee (q : B ⧸ F) (j : Option (Fin n)) : Module.End ℤ (LocallyConstant (Sc F) M) := j.elim 1 fun j => rr M q (x j) - 1
theorem rr_commute_of_ne {q r : B ⧸ F} (h : q ≠ r) (u v : F) : Commute (rr M q u) (rr M r v) := by ext f y; exact congrArg f (rightTranslate_comm₂ h u v y).symm
theorem cosetOperator_commute_action {q r : B ⧸ F} (h : q ≠ r) (j) (v : F) : Commute (ee (M := M) x q j) (rr M r v) := by cases j; exacts [.one_left _, (rr_commute_of_ne h _ _).sub_left (.one_left _)]
theorem cosetOperator_commute_cosetOperator {q r : B ⧸ F} (h : q ≠ r) (i j) : Commute (ee (M := M) x q i) (ee (M := M) x r j) := by cases j; exacts [.one_right _, (cosetOperator_commute_action x h _ _).sub_right (.one_right _)]
variable [Fintype (B ⧸ F)]
def dd (a : B ⧸ F → Option (Fin n)) : Module.End ℤ (LocallyConstant (Sc F) M) := Finset.univ.noncommProd (fun q => ee (M := M) x q (a q)) fun _ _ _ _ h => cosetOperator_commute_cosetOperator x h _ _
theorem productOperator_update (a : B ⧸ F → Option (Fin n)) (q) : dd (M := M) x a = ee (M := M) x q (a q) * dd (M := M) x (update a q none) ∧ dd (M := M) x a = dd (M := M) x (update a q none) * ee (M := M) x q (a q) := by
  have e : dd (M := M) x (update a q none) = (Finset.univ.erase q).noncommProd (fun q => ee (M := M) x q (a q)) fun _ _ _ _ h => cosetOperator_commute_cosetOperator x h _ _ := by
    refine (Finset.mul_noncommProd_erase _ (Finset.mem_univ q) _ _).symm.trans ?_
    rw [update_self]
    exact (one_mul _).trans (Finset.noncommProd_congr rfl (fun r m => by rw [update_of_ne (Finset.ne_of_mem_erase m)]) _)
  rw [e]; exact ⟨(Finset.mul_noncommProd_erase _ (Finset.mem_univ q) _ _).symm, (Finset.noncommProd_erase_mul _ (Finset.mem_univ q) _ _).symm⟩
def sz (a : B ⧸ F → Option (Fin n)) : ℕ := (Finset.univ.filter (a · ≠ none)).card
omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem sz_up {a : B ⧸ F → Option (Fin n)} {q} (h : a q ≠ none) : sz a = sz (update a q none) + 1 := by
  rw [sz, sz, ← Finset.card_erase_add_one (a := q) (by simpa)]; congr 2; ext r; by_cases e : r = q <;> simp [e]
omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem sz_ind {P : (B ⧸ F → Option (Fin n)) → Prop} (h0 : P fun _ => none) (h : ∀ a q j, a q = some j → P (update a q none) → P a) (a) : P a := by
  induction' e : sz a with m ih generalizing a
  · exact (funext fun q => by_contra fun o => by simp [sz_up o] at e : a = fun _ => none) ▸ h0
  obtain ⟨q, o⟩ := Finset.card_pos.1 (e ▸ m.succ_pos : 0 < sz a)
  have o := (Finset.mem_filter.1 o).2
  exact (Option.ne_none_iff_exists'.1 o).elim fun j r => h a q j r (ih _ (by have := sz_up o; omega))
theorem productOperator_zero : dd (M := M) x (fun _ => none) = 1 := (Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ => rfl).trans (one_pow _)
theorem productOperator_smul [DiscreteTopology (B ⧸ F)] (b : B) (a : B ⧸ F → Option (Fin n)) (f) : dd (M := M) x a (fn (Sc F) ρ b f) = fn (Sc F) ρ b (dd (M := M) x (fun q => a (b⁻¹⁻¹ • q)) f) := by
  induction a using sz_ind with
  | h0 => simp [productOperator_zero]
  | h a q j e ih =>
    rw [(productOperator_update (M := M) x a q).1, (productOperator_update (M := M) x (fun q => a (b⁻¹⁻¹ • q)) (b⁻¹ • q)).1, Module.End.mul_apply, Module.End.mul_apply, ih, inv_smul_smul, e,
      show update (fun q => a (b⁻¹⁻¹ • q)) (b⁻¹ • q) none = fun r => update a q none (b⁻¹⁻¹ • r) from funext fun r => by simp [update_apply, eq_inv_smul_iff]]
    generalize dd (M := M) x (fun r => update a q none (b⁻¹⁻¹ • r)) f = φ
    ext y; change ρ b (φ (b⁻¹ • rt q (x j) y)) - ρ b (φ _) = ρ b (φ (rt _ _ _) - φ _)
    rw [inv_smul_rightTranslate, map_sub]; rfl
theorem coset_system_induction (de : Dense (Subgroup.closure (Set.range x) : Set F)) {f : LocallyConstant (Sc F) M} (J : Finset (B ⧸ F)) (h : ∀ q ∈ J, ∀ j, ee (M := M) x q (some j) f = 0) (y y' : Sc F) (e : ∀ q ∉ J, y.1 q = y'.1 q) : f y = f y' := by
  induction J using Finset.induction_on generalizing y with
  | empty => rw [Subtype.ext (funext fun q => e q (by simp) : y.1 = y'.1)]
  | insert q J _ ih =>
    have : ∀ u, f (rt q u y) = f y := fun u => de.induction (P := fun u => f (rt q u y) = f y) (fun u m => DFunLike.congr_fun (show rr M q u f = f from
      (closure_le ((stabilizer _ f).comap (rr M q).toHomUnits)).2 (by rintro _ ⟨j, rfl⟩; exact sub_eq_zero.1 (h q (by simp) j)) m) y) ((f.2.comp_continuous ((continuous_rightTranslate₂ q).comp (continuous_id.prodMk continuous_const))).isClosed_fiber _) u
    rw [← this ⟨(y.1 q)⁻¹ * y'.1 q, QuotientGroup.eq.1 ((y.2 q).trans (y'.2 q).symm)⟩]
    refine ih (fun r m => h r (by simp [m])) _ fun r m => ?_
    by_cases o : r = q
    · simp [rt, o]
    · simp [rt, o, e r (by simp [o, m])]
variable [CompactSpace (Sc F)] (de : Dense (Subgroup.closure (Set.range x) : Set F)) (tM : ∀ f : LocallyConstant (Sc F) M, ∃ k, p ^ k • f = 0)
  (fz : ∀ τ : Representation ℤ F (LocallyConstant (Sc F) M), IsSmoothPrimaryTorsion p τ → ∀ a, ∃ d, Z1 ⊤ τ d ∧ d ∘ x = a)
include de tM fz
omit [Fintype (B ⧸ F)] in
theorem exists_coset_system_solution_single (q j) (φ : LocallyConstant (Sc F) M) : ∃ f, (∀ i, ee (M := M) x q (some i) f = if i = j then φ else 0) ∧ ∀ r ≠ q, ∀ i, ee (M := M) x r (some i) φ = 0 → ee (M := M) x r (some i) f = 0 := by
  obtain ⟨d, hd, e⟩ := fz (rr M q) (fun f => ⟨by
    convert (isLocallyConstant_of_uncurry (f := fun u y => f (rt q u y)) (f.2.comp_continuous (continuous_rightTranslate₂ q))).isOpen_fiber f using 3; exact DFunLike.ext'_iff, tM f⟩) fun i => if i = j then φ else 0
  obtain ⟨ld, cd⟩ := z1_top.1 hd
  let v : Sc F → F := fun y => ⟨q.out⁻¹ * y.1 q, QuotientGroup.eq.1 (q.out_eq.trans (y.2 q).symm)⟩
  have cv : Continuous v := (continuous_const.mul ((continuous_apply q).comp continuous_subtype_val)).subtype_mk _
  refine ⟨⟨fun y => -d (v y)⁻¹ y, ((isLocallyConstant_uncurry ld).comp_continuous (cv.inv.prodMk continuous_id)).neg⟩, fun i => LocallyConstant.ext fun y => ?_, fun r n i h => LocallyConstant.ext fun y => ?_⟩
  · have a : d (x i * (v (rt q (x i) y))⁻¹) y = d (x i) y + d (v (rt q (x i) y))⁻¹ (rt q (x i) y) := DFunLike.congr_fun (cd _ _) y
    rw [show x i * (v (rt q (x i) y))⁻¹ = (v y)⁻¹ from Subtype.ext (by simp [v, rt, mul_assoc])] at a
    change -d (v (rt q (x i) y))⁻¹ (rt q (x i) y) - -d (v y)⁻¹ y = _
    rw [a, ← congrFun e i]; simp
  · have k : ∀ u, ee (M := M) x r (some i) (d u) = 0 := fun u => de.induction (P := fun u => ee (M := M) x r (some i) (d u) = 0) (fun u m => by
      have c : ∀ u f, ee (M := M) x r (some i) (rr M q u f) = rr M q u (ee (M := M) x r (some i) f) := fun u f => LinearMap.congr_fun (cosetOperator_commute_action x n (some i) u) f
      induction m using closure_induction with
      | mem u m => obtain ⟨l, rfl⟩ := m; rw [show d (x l) = _ from congrFun e l]; split_ifs; exacts [h, map_zero _]
      | one => rw [hd.one, map_zero]
      | mul u w _ _ a b => rw [cd, map_add, c, a, b, map_zero, add_zero]
      | inv u _ a => simpa [hd.one, c, a] using (congrArg (ee (M := M) x r (some i)) (cd u⁻¹ u)).symm) ((ld.comp _).isClosed_fiber _) u
    change -d (v (rt r (x i) y))⁻¹ (rt r (x i) y) - -d (v y)⁻¹ y = 0
    rw [show v (rt r (x i) y) = v y from Subtype.ext (by simp [v, rt, n.symm]), neg_sub_neg, sub_eq_zero]
    exact (sub_eq_zero.1 (DFunLike.congr_fun (k _) y)).symm
theorem exists_productOperator_solution (a : B ⧸ F → Option (Fin n)) (φ : LocallyConstant (Sc F) M) : ∃ f, dd (M := M) x a f = φ ∧ ∀ r i, (a r = none → ee (M := M) x r (some i) φ = 0) → a r ≠ some i → ee (M := M) x r (some i) f = 0 := by
  induction a using sz_ind generalizing φ with
  | h0 => exact ⟨φ, by simp [productOperator_zero], fun r i h _ => h rfl⟩
  | h a q j e ih =>
    obtain ⟨g, g1, g2⟩ := exists_coset_system_solution_single x de tM fz q j φ
    obtain ⟨f, f1, f2⟩ := ih g
    refine ⟨f, by rw [(productOperator_update (M := M) x a q).1, Module.End.mul_apply, f1, e, g1, if_pos rfl], fun r i h o => ?_⟩
    by_cases c : r = q
    · exact f2 r i (fun _ => by rw [c, g1, if_neg fun t => o (by rw [c, e, t])]) (by simp [c])
    · exact f2 r i (fun t => g2 r c i (h (by rwa [update_of_ne c] at t))) (by rwa [update_of_ne c])
end ProPGrothendieck.SO.V
