import Gln.GaussianModel.Arakelov.IntegralModels.SegreForm
import Gln.GaussianModel.Arakelov.IntegralModels.InvertibleIdeals
import Gln.GaussianModel.Arakelov.Digits.Basic
import Gln.GaussianModel.Arakelov.FlagBundles.FirstChernClass

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Statement.Model
open GaussianVarieties GaussianVarieties.Statement Arakelov.Flag RamanujanBound RamanujanBound.Variety Function Finset Filter
open MvPolynomial hiding funext funext_iff X
open Weil (LiesOnLine₂ obj form aeval_smul)
open scoped CategoryTheory
variable {X : Factor} (𝒳 : Model X)

abbrev Corner := ∀ i, (𝒳.target i).Var

def word (j : 𝒳.Corner) : 𝒳.Poly ℤ := ∏ i, .X ⟨i, j i⟩

theorem word_mem (j) : 𝒳.word j ∈ 𝒳.forms ℤ 1 := forms.cast (forms.prod_mem _ fun _ _ => forms.X_mem _) (by simpa using sum_hyper 1)

set_option maxHeartbeats 400000 in
theorem exists_image : ∃ (Z : Factor) (f : Morphism X Z) (g : Morphism Z X) (F : Z.Var → 𝒳.Poly ℤ), Z.d = X.d ∧ LeftInverse g f ∧ LeftInverse f g ∧ (∀ j, F j ∈ 𝒳.forms ℤ 1) ∧
    (∀ x, ∃ c ≠ 0, ∀ j, aeval (𝒳.coords x) (F j) = c * (f x).1.rep j) ∧
    ∃ c ≠ (0 : ℤ), ∀ j, ∃ p : MvPolynomial _ ℤ, p.IsHomogeneous 1 ∧ ∀ x, aeval (ev F (𝒳.coords x)) p = c * aeval (𝒳.coords x) (𝒳.word j) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒳.Corner
  let s (v : 𝒳.Var → Qbar) (k) := ∏ i, v ⟨i, e.symm k i⟩
  let S := {p : MvPolynomial (Fin n) ℤ | (∃ m, p.IsHomogeneous m) ∧ ∀ x, aeval (s (𝒳.coords x)) p = 0}
  let row (j : 𝒳.Corner) (t : 𝒳.Var) := e (update j t.1 t.2)
  have val (v j t) : s v (row j t) = (∏ i ∈ univ.erase t.1, v ⟨i, j i⟩) * v t :=
    (prod_erase_mul _ _ (mem_univ t.1)).symm.trans congr($(prod_congr rfl fun i m => by simp [row, ne_of_mem_erase m]) * $(by simp [row]))
  have mem (x) (t : Qbar) : t • s (𝒳.coords x) ∈ cone Qbar S := fun p ⟨⟨_, d⟩, z⟩ => (aeval_smul d t _).trans (by rw [z, mul_zero])
  have ne (x) : s (𝒳.coords x) ≠ 0 := have ⟨j, z⟩ := Classical.skolem.1 fun i => Weil.exists_rep (𝒳.map i x); ne_iff.2 ⟨e j, by simpa [s, prod_eq_zero_iff] using z⟩
  have onto {z} (m : z ∈ cone Qbar S) (n : z ≠ 0) : ∃ (x : _) (t : Qbar), z = t • s (𝒳.coords x) := by
    obtain ⟨j, n : _ ≠ (0 : Qbar)⟩ := e.surjective.exists.1 (ne_iff.1 n)
    obtain ⟨x, h⟩ := (𝒳.mem_points (v := z ∘ row j)).1 ⟨fun i => ⟨⟨i, j i⟩, rfl, by simpa [row]⟩, 𝒳.span_forms.ge.trans <| Ideal.span_le (I := RingHom.ker (aeval (z ∘ row j))) |>.2
      fun p ⟨i, _, d⟩ => (aeval_rename ..).symm.trans (m _ ⟨⟨_, (forms.isHomogeneous d).rename_isHomogeneous⟩, fun x =>
        (aeval_rename ..).trans (mem_ideal_on.1 i x _ fun i => ⟨∏ k ∈ univ.erase i, 𝒳.coords x ⟨k, j k⟩, fun l => val (𝒳.coords x) j ⟨i, l⟩⟩)⟩)⟩
    choose t k using (h · |>.2)
    refine ⟨x, z (e j) * (∏ i, t i) / ∏ _ : 𝒳.ι, z (e j), funext (e.surjective.forall.2 fun l => ?_)⟩
    have d {σ : Type} (k : σ) (f : 𝒳.ι → σ) := (isHomogeneous_X ℤ k).mul (.prod univ _ _ fun i _ => isHomogeneous_X ℤ (f i))
    have := m _ ⟨⟨_, (d (e l) fun _ => e j).sub (d (e j) fun i => row j ⟨i, l i⟩)⟩, fun x => by
      have := fun i => val (𝒳.coords x) j ⟨i, j i⟩
      simp only [row, update_eq_self] at this
      simp only [map_sub, map_mul, map_prod, aeval_X, val, prod_congr rfl fun i _ => this i, prod_mul_distrib]; simp [s]; ring⟩
    simp only [map_sub, map_mul, map_prod, aeval_X, show ∀ i l, z (row j ⟨i, l⟩) = _ from k, prod_mul_distrib] at this
    simp [s] at this ⊢; field_simp; linear_combination this
  obtain ⟨i, g, left⟩ := 𝒳.embeds
  have loc : Loc (ent (s <| 𝒳.coords ·)) := (prod_induction (s := univ) _ Free (fun _ _ => .mul) .one fun i _ => (Free.linear.back (𝒳.map i)).pow _).1.mono <| ent_le.2 fun k =>
    Set.mem_of_eq_of_mem (by simp [s, word]) (aeval_mem_prod (b := Sigma.fst) (S := fun i => back (𝒳.map i) (linear _)) (v := 𝒳.coords)
      (fun t => ⟨_, mem_ent (·.1.rep) t.2, rfl⟩) (forms.map_mem (𝒳.word_mem (e.symm k)) (algebraMap ℤ ℚ)))
  have lies (x) (t : Qbar) (j) : LiesOnLine₂ (fun l => (t • s (𝒳.coords x)) (row j ⟨i, l⟩)) (𝒳.map i x) := ⟨t * ∏ k ∈ univ.erase i, 𝒳.coords x ⟨k, j k⟩, fun l => by simp [val, mul_assoc]⟩
  obtain ⟨Z, c, Φ, Ψ, dim, a, b⟩ := exists_factor (d := X.d) (S := S) (fun _ => And.left) fun z m n => by
    obtain ⟨x, t, rfl⟩ := onto m n
    obtain ⟨j, n⟩ := e.surjective.exists.1 (ne_iff.1 n)
    obtain ⟨d, pos, G, u, y, p⟩ := ((eventually_gt_atTop 0).and ((back_ent (v := (·.1.rep)) g ▸ Free.linear.1.back g).eventually (𝒳.map i x))).exists
    obtain ⟨d', pos', F, v, z, q⟩ := ((eventually_gt_atTop 0).and (loc.eventually x)).exists
    have A (x) (t : Qbar) : ev (rename (row j ⟨i, ·⟩) <| G ·) (t • s (𝒳.coords x)) = ((t * ∏ k ∈ univ.erase i, 𝒳.coords x ⟨k, j k⟩) ^ d * u (𝒳.map i x) * x.1.rep ·) := by
      ext l; simp only [ev, aeval_rename, comp_def, Pi.smul_apply, val, smul_eq_mul, ← mul_assoc]; erw [aeval_smul (p l).1, (p l).2 (𝒳.map i x), left, mul_assoc]
    have B (x : X.points Qbar) (t) : ev F (t * x.1.rep ·) = (t ^ d' * v x) • s (𝒳.coords x) := by ext l; rw [ev, aeval_smul (q l).1, (q l).2, ← mul_assoc]; rfl
    refine ⟨X, d, d', (rename (row j ⟨i, ·⟩) <| G ·), F, rfl, ⟨by omega, fun _ => (p _).1.rename_isHomogeneous, fun z m n => ?_⟩, ⟨by omega, (q · |>.1), fun z m n => ?_⟩, ?_⟩
    · obtain ⟨x, t, rfl⟩ := onto m n; rw [A, B]; exact ⟨rep_mem x _, _ / t, (div_mul_cancel₀ _ (left_ne_zero_of_smul n)).symm ▸ mul_smul ..⟩
    · obtain ⟨x, t, rfl⟩ := exists_point m n; rw [B, A]
      exact ⟨mem x _, _ / t, funext fun _ => by rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc _ t, div_mul_cancel₀ _ (left_ne_zero_of_smul (b := x.1.rep) n)]⟩
    rw [A, B]; simp [s, prod_eq_zero_iff] at n; simp [ne, n, y, z, prod_eq_zero_iff]
  have one (x) := one_smul Qbar (s _) ▸ mem x 1
  obtain ⟨f, o⟩ := exists_morphism (v := (ev Φ <| s <| 𝒳.coords ·)) (free_ent.2 ⟨loc.mono ((ent_le.2 fun j => aeval_mem_pow (a.homogeneous j)).trans (pow_one _).le),
    fun x => a.ev_ne b (one x) (ne x)⟩) fun x => (a.maps _ (one x) (ne x)).1
  choose t k using o
  have nz (x) : t x ≠ 0 := left_ne_zero_of_smul ((funext (k x)).symm.trans_ne (a.ev_ne b (one x) (ne x)))
  have surj : Surjective f := fun y => by
    obtain ⟨m, q⟩ := b.maps _ y.2 y.1.rep_nonzero
    obtain ⟨x, u, e⟩ := onto m (b.ev_ne a y.2 y.1.rep_nonzero)
    exact ⟨x, (point_eq (J := Unit) (v := fun _ => (c : Qbar)) (w := fun _ => u * t x) (by simp [funext_iff, a.ne_zero]) fun j _ => by
      have := (congrFun q j).symm.trans (congr(ev Φ $e j).trans (aeval_smul (a.homogeneous j) u (s (𝒳.coords x)))); rw [show aeval _ (Φ j) = _ from k x j] at this; simp at this; linear_combination this).1.symm⟩
  have inv (x l) : t x * ev Ψ (f x).1.rep l = c * s (𝒳.coords x) l := by
    simpa [funext (k x), ev.eq_1 Ψ, aeval_smul (b.homogeneous l)] using congrFun (a.maps _ (one x) (ne x)).2 l
  have on' (x j) : LiesOnLine₂ (fun l => ev Ψ (f x).1.rep (row j ⟨i, l⟩)) (𝒳.map i x) := (lies x c j).mul (t x)⁻¹ (by simp [← inv, nz])
  have some (x) : ∃ j l, ev Ψ (f x).1.rep (row j ⟨i, l⟩) ≠ 0 :=
    (e.surjective.exists.1 (ne_iff.1 (b.ev_ne a (f x).2 (f x).1.rep_nonzero))).imp fun j n => ⟨j i, by simpa [row] using n⟩
  let u : Morphism Z (𝒳.target i) := ⟨𝒳.map i ∘ surjInv surj, surj.forall.2 fun x => have ⟨j, n⟩ := some x
    ⟨1, fun l => (Ψ (row j ⟨i, l⟩)).map (algebraMap ℤ ℚ), fun _ => (b.homogeneous _).map _, by simpa only [aeval_map_algebraMap] using! n,
      fun y => by simpa only [surjInv_eq, aeval_map_algebraMap] using! on' (surjInv surj y) j⟩⟩
  have inj : Injective f := fun x y q => have ⟨j, n⟩ := some x; LeftInverse.injective left ((on' x j).unique (q ▸ on' y j) n)
  have right : LeftInverse f (Weil.comp g u) := fun y => (congrArg f (left _)).trans (surjInv_eq ..)
  have eq (x) : ev (aeval (𝒳.word ∘ e.symm) <| Φ ·) (𝒳.coords x) = ev Φ (s (𝒳.coords x)) := funext fun j => (aeval_ev ..).trans (by congr 2; ext; simp [ev, word, s])
  exact ⟨Z, f, _, (aeval (𝒳.word ∘ e.symm) <| Φ ·), dim, right.rightInverse_of_injective inj, right, fun j => forms.cast (forms.homogeneous (a.homogeneous j) fun _ => 𝒳.word_mem _) (one_smul ..),
    fun x => ⟨t x, nz x, fun j => (congrFun (eq x) j).trans (k x j)⟩, c, a.ne_zero, fun j => ⟨_, b.homogeneous (e j), fun x =>
      eq x ▸ (congrFun (a.maps _ (one x) (ne x)).2 _).trans (by simp [s, word])⟩⟩

variable {𝒳} in
theorem reduce_ext {a f g} (p : f ∈ 𝒳.forms Qbar a) (q : g ∈ 𝒳.forms Qbar a) (h : ∀ x, aeval (𝒳.coords x) f = aeval (𝒳.coords x) g) : 𝒳.reduce Qbar f = 𝒳.reduce Qbar g := by
  refine Ideal.Quotient.eq.2 ((𝒳.mem_idealOver Qbar).2 fun v m => ?_)
  obtain ⟨x, k⟩ := 𝒳.mem_points.1 m
  choose n t e using k
  obtain rfl : v = fun s => t s.1 * 𝒳.coords x s := funext fun s => e s.1 s.2
  exact (forms.scale (sub_mem p q) (fun i => (n i).elim fun _ => left_ne_zero_of_mul) _).trans (by rw [map_sub, h, sub_self, mul_zero])

theorem exists_words (g : ℕ) {m : 𝒳.Var →₀ ℕ} (h : ∀ i, ∑ l, m ⟨i, l⟩ = g) : ∃ w : 𝒳.Corner → ℕ, ∑ j, w j • ∑ i, Finsupp.single ⟨i, j i⟩ 1 = m := by
  induction g generalizing m with
  | zero => exact ⟨0, Finsupp.ext fun s => by simp [sum_eq_zero_iff.1 (h s.1) s.2]⟩
  | succ g ih =>
    choose j _ n using fun i => exists_ne_zero_of_sum_ne_zero ((h i).trans_ne g.succ_ne_zero)
    have val (i l) : (∑ i, Finsupp.single (α := 𝒳.Var) ⟨i, j i⟩ 1) ⟨i, l⟩ = if j i = l then 1 else 0 := by
      rw [Finsupp.finsetSum_apply, Fintype.sum_eq_single i] <;> simp +contextual [Finsupp.single_apply]
    obtain ⟨m, rfl⟩ := exists_add_of_le (a := ∑ i, Finsupp.single ⟨i, j i⟩ 1) (b := m) fun ⟨i, l⟩ => by have := n i; rw [val]; grind
    obtain ⟨w, rfl⟩ := @ih m fun i => by have := h i; simp only [Finsupp.add_apply, val, sum_add_distrib] at this; simpa [add_comm 1] using this
    exact ⟨Pi.single j 1 + w, by simp [add_smul, sum_add_distrib, Pi.single_apply]⟩

instance : Nonempty 𝒳.Segre := by
  classical
  obtain ⟨Z, f, g, F, dim, left, right, mem, value, c, ne, gen⟩ := 𝒳.exists_image
  let G (j) : 𝒳.Poly Qbar := (F j).map (algebraMap ..)
  have deg {n} {p : MvPolynomial _ Qbar} (d : p.IsHomogeneous n) : aeval G p ∈ 𝒳.forms Qbar (n • 1) := forms.homogeneous d fun j => forms.map_mem (mem j) _
  have val (x) (p : MvPolynomial _ Qbar) : aeval (𝒳.coords x) (aeval G p) = aeval (ev F (𝒳.coords x)) p := by simp only [comp_aeval_apply, G, aeval_map_algebraMap]; rfl
  have zero {n} {p : MvPolynomial _ Qbar} (d : p.IsHomogeneous n) : 𝒳.reduce Qbar (aeval G p) = 0 ↔ ∀ y : Z.points Qbar, aeval y.1.rep p = 0 := by
    refine .trans (b := ∀ x, aeval (𝒳.coords x) (aeval G p) = 0) ⟨fun z x => (𝒳.mem_idealOver Qbar).1 (reduce_eq_zero.1 z) _ (𝒳.coords_mem x), reduce_ext (deg d) (zero_mem _)⟩
      (.trans (forall_congr' fun x => ?_) right.surjective.forall.symm)
    obtain ⟨t, n, e⟩ := value x
    rw [val, show ev F _ = _ from funext e, aeval_smul d]; simp [n]
  obtain ⟨φ, e⟩ : ∃ φ : (obj Z).var.A →ₐ[Qbar] (𝒳.var Qbar).A, ∀ p, φ (aeval (form (𝟙 (obj Z))) p) = 𝒳.reduce Qbar (aeval (R := Qbar) G p) :=
    ⟨_, AlgHom.liftOfSurjective_apply _ form_surjective ((𝒳.reduce Qbar).comp (aeval G)) <| ker_form.trans_le <| Ideal.span_le.2 <| Set.forall_mem_image.2 fun p m =>
      (zero ((Z.homogeneous m).choose_spec.map _)).2 fun y => (aeval_map_algebraMap Qbar _ p).trans (y.2 p m)⟩
  let δ : (Unit → ℤ) →+ 𝒳.ι → ℤ := (LinearMap.funLeft ℤ ℤ fun _ => ()).toAddMonoidHom
  have hom {d x} (m : x ∈ (obj Z).var.deg d) : φ x ∈ (𝒳.var Qbar).deg (δ d) ∧ (φ x = 0 → x = 0) := by
    obtain ⟨n, rfl⟩ := exists_degree d
    obtain ⟨p, h, z, rfl⟩ := Weil.exists_poly m
    obtain l | l := lt_or_ge n 0; · simp [z l]
    rw [e]
    exact ⟨⟨_, forms.cast (deg h) (funext fun _ => congrArg (· * 1) (Int.toNat_of_nonneg l)), rfl⟩,
      fun z => ext_coords fun w => have ⟨_, _, q⟩ := Base.exists_value w; by rw [q h, (zero h).1 z, mul_zero, map_zero]⟩
  have pre (j : 𝒳.Corner) : ∃ y, φ y = 𝒳.reduce Qbar (∏ i, .X ⟨i, j i⟩) := have ⟨p, d, k⟩ := gen j
    ⟨_, (e ((c : Qbar)⁻¹ • p.map (algebraMap ..))).trans <| reduce_ext (deg (Submodule.smul_mem (homogeneousSubmodule ..) _ (d.map _)))
      (by simpa [word] using forms.map_mem (𝒳.word_mem j) (algebraMap ℤ Qbar)) fun x => by rw [val, map_smul, aeval_map_algebraMap, k]; simp [word, ne]⟩
  choose y pre using pre
  have proj (d x) : φ ((obj Z).var.O.proj d x) = (𝒳.var Qbar).O.proj (δ d) (φ x) :=
    (Mod.proj_comm (obj Z).var.O (𝒳.var Qbar).O (F := (obj Z).var.O →+ (𝒳.var Qbar).O) φ.toAddMonoidHom (e := δ)
      (fun _ _ q => funext fun ⟨⟩ => congrFun q (Classical.arbitrary _)) (fun _ _ m => (hom m).1) ..).symm
  have inj : Injective φ := (injective_iff_map_eq_zero _).2 fun x z =>
    ((obj Z).var.O.sum_proj x).symm.trans (sum_eq_zero fun d _ => (hom ((obj Z).var.O.proj_mem d x)).2 (by rw [proj, z, map_zero]))
  have this (m) : ∃ (w : 𝒳.Corner → ℕ) (t : Bool), (∀ j, w j ≤ Finsupp.degree m) ∧
      φ (cond t 1 0 * ∏ j, y j ^ w j) = if Finsupp.weight (hyper ·.1) m ∈ Set.range δ then 𝒳.reduce Qbar (monomial m 1) else 0 := by
    split_ifs with h; swap; · exact ⟨0, false, by simp⟩
    obtain ⟨d, h⟩ := h; obtain ⟨i⟩ : Nonempty 𝒳.ι := inferInstance
    obtain ⟨w, rfl⟩ := 𝒳.exists_words (d ()).toNat (m := m) fun i => by
      rw [show d () = (∑ l, m ⟨i, l⟩ : ℕ) from (congrFun h i).trans (by
        rw [Finsupp.weight_eq_sum, Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single i] <;> simp +contextual [hyper]), Int.toNat_natCast]
    refine ⟨w, true, fun j => .trans ?_ (Finsupp.degree_mono (single_le_sum (by simp) (mem_univ j))), ?_⟩
    · simpa using Nat.le_mul_of_pos_right _ Fintype.card_pos
    simp [pre, monomial_sum_one, smul_sum, ← X_pow_eq_monomial, prod_pow]
  choose w t short key using this
  let ρ := (basisMonomials 𝒳.Var Qbar).constr Qbar fun m => cond (t m) 1 0 * ∏ j, y j ^ w m j
  have mono (m c) : ρ (monomial m c) = c • (cond (t m) 1 0 * ∏ j, y j ^ w m j) :=
    (congrArg ρ (by simp [smul_monomial])).trans ((ρ.map_smul c _).trans (congrArg _ (Module.Basis.constr_basis _ _ _ m)))
  have part {a p} (h : p ∈ 𝒳.forms Qbar a) : φ (ρ p) = if a ∈ Set.range δ then 𝒳.reduce Qbar p else 0 := by
    rw [p.as_sum]; simp only [map_sum, ite_sum_zero]
    exact sum_congr rfl fun m i => by rw [mono, map_smul, key, show m.weight (hyper ·.1) = a from h (mem_support_iff.1 i), smul_ite_zero, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  let r : (𝒳.var Qbar).A →ₗ[Qbar] _ := ((𝒳.idealOver Qbar).restrictScalars Qbar).liftQ ρ fun p m => by
    rw [← sum_weightedHomogeneousComponent (hyper ·.1) p, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p)]
    refine sum_mem fun a _ => inj ((part (weightedHomogeneousComponent_mem ..)).trans (.trans (ite_eq_right_iff.2 fun _ => reduce_eq_zero.2 ?_) (map_zero _).symm))
    rw [Submodule.restrictScalars_mem] at m; rw [mem_idealOver] at m ⊢
    refine fun v i => aeval_component (fun t => m _ (𝒳.mem_points.2 ((𝒳.mem_points.1 i).imp fun x h i => ⟨by simpa using (h i).1, (h i).2.mul (t i) fun _ => rfl⟩))) a
  have back {d x} (m : x ∈ (𝒳.var Qbar).deg (δ d)) : φ (r x) = x := have ⟨p, h, e⟩ := m; e ▸ (part h).trans (ite_eq_left ⟨d, rfl⟩)
  let M : Map (𝒳.var Qbar) (obj Z).var := ⟨φ, δ, (hom · |>.1), fun x m => ?_⟩
  · have : M.Linear := ⟨φ.commutes⟩
    refine ⟨Z, dim, f, g, left, right, F, mem, value, M, fun _ => rfl, fun j => by simpa using! e (.X j), r,
      (obj Z).var.O.induction (P := fun x => r (φ x) = x) (fun _ _ m => inj (back (hom m).1)) (by simp +contextual), fun d x m => ⟨?_, back (d := d) m⟩, fun {I u x} h => ?_⟩
    · exact inj ((proj d (r x)).trans (by rw [back (d := d) m]; exact Mod.proj_of_mem (𝒳.var Qbar).O m)) ▸ (obj Z).var.O.proj_mem d (r x)
    obtain ⟨p, k, e⟩ := h.lift (φ := (𝒳.reduce Qbar).toRingHom) (𝒳.reduce_surjective _)
    obtain rfl := funext e
    refine k.monomials (fun _ => ρ.toAddMonoidHom) fun e m c s d => (d.smul ((Digits.finite (cond · 1 0) (t <| m ·)).mul ?_)).congr fun i => (mono (m i) _).symm
    induction (univ : Finset 𝒳.Corner) using Finset.cons_induction with
    | empty => exact .const 1
    | cons j _ _ ih => simpa only [prod_cons] using (Digits.power (y j) (s.mono fun i => short _ j)).mul ih
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  refine fun I ⟨l, h⟩ => by_contra fun n => ?_
  choose j n using fun i => not_forall.1 fun k => n ((𝒳.system Qbar i).irr_le.trans (h.radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 k))) m)
  have := l <| Ideal.mem_map_of_mem _ <| show (obj Z).var.O.proj (1 : Unit → ℤ) (y j) ∈ (obj Z).var.irr by
    obtain ⟨p, d, -, e⟩ := Weil.exists_poly (P := Z) (n := 1) ((obj Z).var.O.proj_mem (1 : Unit → ℤ) (y j))
    exact e ▸ (Submodule.span_le (p := ((obj Z).var.irr.restrictScalars Qbar).comap (aeval (form (𝟙 _))).toLinearMap)).2
      (Set.range_subset_iff.2 fun j => by simpa using Weil.coord_mem_irr Z j) (homogeneousSubmodule_one_eq_span_X.le d)
  erw [proj, pre, Mod.proj_of_mem (𝒳.var Qbar).O ⟨_, by simpa [word] using! forms.map_mem (𝒳.word_mem j) (algebraMap ℤ Qbar), rfl⟩,
    map_prod (𝒳.reduce Qbar), h.prod_mem_iff] at this
  exact n _ this.choose_spec.2

end Arakelov.Statement.Model
