import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GenericTwists.RiemannIntegral
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GenericTwists
open ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Submodule
open MC (𝕆)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {O G H ι κ X : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {E : Scal O} {R : ArtinLocalAlgebra E.κ} [Fintype ι] [Fintype κ] [AddCommGroup X] [Module E.Λ X]

theorem exists_coords [Module.Finite E.Λ X] (i : X →ₗ[E.Λ] R) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → R) (l : ι → X →ₗ[E.Λ] E.Λ), LinearIndependent E.Λ r ∧ ∀ x, i x = ∑ j, l j x • r j := by
  obtain ⟨n, v, top⟩ := Module.Finite.exists_fin (R := E.Λ) (M := X)
  obtain ⟨s, li, h⟩ := exists_maximal_linearIndepOn E.Λ (i ∘ v)
  have (j : Fin n) : ∃ a : E.Λ, a ≠ 0 ∧ a • i (v j) ∈ span E.Λ (i ∘ v '' s) := if m : j ∈ s then ⟨1, one_ne_zero, subset_span ⟨j, m, (one_smul _ _).symm⟩⟩ else h j m
  choose a ne m using this
  obtain ⟨u, hu⟩ : IsUnit (algebraMap E.Λ R (∏ j, a j)) :=
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective E.Λ E.κ)).2 (Finset.prod_ne_zero_iff.2 fun j _ => ne j)).isUnit.map (algebraMap E.κ R)
  let f := LinearMap.mulLeft E.Λ u⁻¹.1
  have li : LinearIndependent E.Λ (f ∘ fun j : s => (i ∘ v) j) := LinearIndependent.map' li f (LinearMap.ker_eq_bot.2 u⁻¹.isUnit.mul_right_injective)
  have le : ⊤ ≤ (span E.Λ (.range (f ∘ fun j : s => (i ∘ v) j))).comap i := top ▸ span_le.2 (Set.range_subset_iff.2 fun j => by
    rw [Set.range_comp, span_image, ← Set.image_eq_range]
    refine ⟨(∏ j, a j) • i (v j), ?_, by rw [Algebra.smul_def, ← hu]; exact u.inv_mul_cancel_left _⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul]; exact smul_mem _ _ (m j))
  let i' := i.codRestrict _ fun x => Submodule.mem_comap.1 (le (x := x) trivial)
  refine ⟨s, inferInstance, _, fun j => (Module.Basis.span li).coord j ∘ₗ i', li, fun x => ?_⟩
  refine (congrArg Subtype.val ((Module.Basis.span li).sum_repr (i' x))).symm.trans ?_
  simp only [coe_sum, coe_smul, Module.Basis.span_apply]; rfl

theorem exists_indep {Y : Type} [AddCommMonoid Y] [Module R Y] (m : X → Y) (z : m 0 = 0) (lin : ∀ (a : E.Λ) x y, m (a • x + y) = algebraMap _ R a • m x + m y)
    {y} (h : y ∈ span R (.range m)) : ∃ (ι : Type) (_ : Fintype ι) (r : ι → R) (x : ι → X), LinearIndependent E.Λ r ∧ y = ∑ j, r j • m (x j) := by
  obtain ⟨n, c, g, rfl⟩ := mem_span_set'.1 h
  choose x hx using fun k => (g k).2
  obtain ⟨ι, _, r, l, li, e⟩ := exists_coords (E := E) (Fintype.linearCombination E.Λ c)
  have (a : Fin n → E.Λ) (s : Finset _) : m (∑ k ∈ s, a k • x k) = ∑ k ∈ s, algebraMap _ R (a k) • (g k).1 := by
    induction s using Finset.cons_induction <;> simp only [Finset.sum_empty, Finset.sum_cons, *]
  refine ⟨ι, inferInstance, r, fun j => ∑ k, l j (Pi.single k 1) • x k, li, ?_⟩
  simp only [this, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, mul_comm (r _), ← Algebra.smul_def, ← e]

variable (R) in
def inW : 𝕆 E.Λ →+* R ⊗[E.κ] E.W := Algebra.TensorProduct.includeRight.toRingHom.comp <|
  (Algebra.TensorProduct.includeRight (R := E.Λ) (A := E.κ)).toRingHom.comp (algebraMap _ (FractionRing (𝕆 E.Λ)))
theorem inW_eq_tmul (a : 𝕆 E.Λ) : inW R a = 1 ⊗ₜ ((1 : E.κ) ⊗ₜ algebraMap _ _ a) := rfl
theorem inW_algebraMap (a : E.Λ) : inW R (algebraMap _ _ a) = algebraMap R _ (algebraMap _ R a) := by
  rw [inW_eq_tmul, ← IsScalarTower.algebraMap_apply, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (algebraMap E.Λ E.κ a)).symm

theorem eq_zero_of_indep {r : ι → R} (li : LinearIndependent E.Λ r) {a : ι → 𝕆 E.Λ} (h : ∑ j, r j • inW R (a j) = 0) (j) : a j = 0 := by
  refine (IsFractionRing.to_map_eq_zero_iff (K := FractionRing (𝕆 E.Λ))).1 (Fintype.linearIndependent_iff.1
    (Module.Flat.linearIndependent_one_tmul (S := FractionRing (𝕆 E.Λ)) li) (fun j => algebraMap _ _ (a j)) ?_ j)
  have key (F : Type) [CommRing F] [Algebra E.Λ F] (a : ι → F) (h : ∑ j, r j • (1 : R) ⊗ₜ[E.κ] ((1 : E.κ) ⊗ₜ[E.Λ] a j) = 0) : ∑ j, a j • (1 : F) ⊗ₜ[E.Λ] r j = 0 := by
    simpa [TensorProduct.smul_tmul'] using congrArg (fun x => TensorProduct.comm _ _ _ (TensorProduct.AlgebraTensorModule.cancelBaseChange E.Λ E.κ E.κ R F x)) h
  exact key _ _ h

theorem hasCoeff_unique {v v' : R ⊗[E.κ] E.W} {c} (h : HasCoeff v c) (h' : HasCoeff v' c) : v = v' := by
  have key (V : Type) [CommRing V] [Algebra R V] (J : 𝕆 E.Λ →+* V) (hJ : ∀ a : E.Λ, J (algebraMap _ _ a) = algebraMap R _ (algebraMap _ R a)) (v v' : V) :
      letI N := span R (.range fun a : 𝕆 E.Λ => (J a, fun k => algebraMap E.Λ R (a.coeff k))); (v, c) ∈ N → (v', c) ∈ N → v = v' := fun h h' => by
    obtain ⟨ι, _, r, a, li, e⟩ := exists_indep (E := E) _ (by ext <;> simp [(MC.𝕆.isLinear_coeff _).map_zero]) (fun a x y => by
      ext
      · simp [Algebra.smul_def, hJ]
      · simp [(MC.𝕆.isLinear_coeff _).map_add, (MC.𝕆.isLinear_coeff _).map_smul, -algebraMap_smul]) (sub_mem h h')
    have (j : ι) : a j = 0 := MC.𝕆.ext fun k => (Fintype.linearIndependent_iff.1 li (fun j => (a j).coeff k) (by
      simpa [Prod.snd_sum, Algebra.smul_def, mul_comm] using congrArg (·.2 k) e.symm) j).trans (MC.𝕆.isLinear_coeff _).map_zero.symm
    simpa [Prod.fst_sum, this, sub_eq_zero] using congrArg Prod.fst e
  exact key _ (inW R) inW_algebraMap _ _ h h'

theorem integ_eq {θ : Meas R G} {F v c} (h : HasCoeff v c) {M : Submodule E.Λ R} (fg : M.FG)
    (l : ∀ (e : ℕ) (k), ∀ᶠ U : OpenSubgroup G in atBot, ∑ᶠ g : G ⧸ U.toSubgroup, F g.out * θ (U, g.out, k) - c k ∈ maximalIdeal E.Λ ^ e • M) : integ θ F = v := by
  have key {V : Type} [Nonempty V] {P : V → Prop} {v} (h : P v) (u : ∀ w, P w → w = v) : Classical.epsilon P = v := u _ (Classical.epsilon_spec ⟨v, h⟩)
  refine key ⟨c, h, M, fg, l⟩ fun w ⟨c', h', M', fg', l'⟩ => hasCoeff_unique h' ?_
  rwa [show c' = c from funext fun k => sub_eq_zero.1 (IsCont.krull (fg.sup fg') fun e => by
    obtain ⟨U, a, b⟩ := ((l e k).and (l' e k)).exists
    rw [ringJacobson_eq_maximalIdeal, smul_sup]; simpa using sub_mem_sup a b)]

section
variable {Λ : Type} [CommRing Λ] [IsCNL Λ]
theorem coeff_mem {e : ℕ} {a : 𝕆 Λ} (h : a ∈ maximalIdeal _ ^ e) (k) : a.coeff k ∈ maximalIdeal Λ ^ e :=
  MC.𝕆.mem_map_iff.1 (by rwa [Ideal.map_pow, ← MC.𝕆.maximalIdeal_eq]) k
theorem coeff_mul (c : Λ) (a : 𝕆 Λ) (k) : (algebraMap Λ _ c * a).coeff k = c * a.coeff k := by rw [← Algebra.smul_def]; exact (MC.𝕆.isLinear_coeff k).map_smul ..
theorem isCont_𝕆 {f : G → Λ} (c : IsCont Λ f) : IsCont (𝕆 Λ) fun g => algebraMap Λ (𝕆 Λ) (f g) :=
  have : IsLocalHom (algebraMap Λ (𝕆 Λ)) := ⟨fun _ u => by_contra fun n => MC.𝕆.maximalIdeal_eq.ge (Ideal.mem_map_of_mem _ n) u⟩
  c.localHom _
end

theorem integ_sum {θ : Meas R G} {F : G → R} {s : ι → R} {μ : ι → MC.𝔸 E.Λ G} {r : κ → R} {f : κ → G → E.Λ} (c : ∀ j, IsCont E.Λ (f j))
    (hθ : ∀ a, θ a = ∑ i, meas (μ i) a • s i) (hF : ∀ g, F g = ∑ j, f j g • r j) :
    integ θ F = ∑ a : ι × κ, (s a.1 * r a.2) • inW R (int (μ a.1) fun g => algebraMap _ _ (f a.2 g)) := by
  have H (a : ι × κ) := has_int (μ a.1) (isCont_𝕆 (c a.2))
  have co (t : ι × κ → R) (x : ι × κ → 𝕆 E.Λ) : HasCoeff (∑ a, t a • inW R (x a)) (∑ a, t a • fun k => algebraMap _ R ((x a).coeff k)) := by
    rw [HasCoeff, prod_mk_sum]
    exact Submodule.sum_mem _ fun a _ => smul_mem _ (t a) (subset_span (Set.mem_range_self (x a)))
  refine integ_eq (co _ _) (fg_span (Set.finite_range fun a : ι × κ => s a.1 * r a.2)) fun e k => (eventually_all.2 (H · e)).mono fun U h => ?_
  convert Submodule.sum_mem (t := .univ) _ fun a _ => smul_mem_smul (coeff_mem (h a) k) (subset_span (R := E.Λ) (Set.mem_range_self (f := fun a : ι × κ => s a.1 * r a.2) a)) using 1
  have sum (x : G ⧸ U.toSubgroup → 𝕆 E.Λ) : (∑ q, x q).coeff k = ∑ q, (x q).coeff k := map_sum (MC.𝕆.isLinear_coeff k).mk' _ _
  simp only [(MC.𝕆.isLinear_coeff (R := E.Λ) k).map_sub, sub_smul, Finset.sum_sub_distrib, riemannSum_apply, sum, coeff_mul, Finset.sum_smul, finsum_eq_sum_of_fintype, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine congrArg₂ _ (Finset.sum_congr rfl fun q _ => ?_) (Finset.sum_congr rfl fun a _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm)
  rw [hθ, hF, mul_comm, Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp only [smul_mul_smul_comm, meas, MC.co, QuotientGroup.out_eq', mul_comm (f _ _)]

theorem integ_sum' {θ : Meas R G} {s : ι → R} {μ : ι → MC.𝔸 E.Λ G} {f : G → E.Λ} (c : IsCont E.Λ f) (hθ : ∀ a, θ a = ∑ i, meas (μ i) a • s i) :
    integ θ (fun g => algebraMap _ R (f g)) = ∑ i, s i • inW R (int (μ i) fun g => algebraMap _ _ (f g)) := by
  rw [integ_sum (r := fun _ : Unit => 1) (fun _ => c) hθ (by simp [Algebra.smul_def]), Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, mul_one]

theorem meas_coords {θ : Meas R G} (h : IsMeas θ) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → R) (μ : ι → MC.𝔸 E.Λ G), LinearIndependent E.Λ s ∧ ∀ a, θ a = ∑ i, meas (μ i) a • s i := by
  obtain ⟨ι, _, s, μ, li, rfl⟩ := exists_indep (E := E) _ (by ext; simp [meas, MC.co, (MC.𝕆.isLinear_coeff _).map_zero]) (fun a x y => by
    ext b
    rw [← algebraMap_smul (𝕆 E.Λ) a x]
    simp [meas, MC.co, (MC.𝕆.isLinear_coeff _).map_add, coeff_mul, -algebraMap_smul]) h
  exact ⟨ι, inferInstance, s, μ, li, by simp [Algebra.smul_def, mul_comm]⟩

theorem cont_coords {F : G → R} (h : IsCont E.Λ F) : ∃ (ι : Type) (_ : Fintype ι) (r : ι → R) (f : ι → G → E.Λ), (∀ j, IsCont E.Λ (f j)) ∧ ∀ g, F g = ∑ j, f j g • r j := by
  obtain ⟨N, fg, m, -⟩ := id h
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨ι, _, r, l, -, e⟩ := exists_coords N.subtype
  exact ⟨ι, inferInstance, r, fun j g => l j ⟨F g, m g⟩, fun j => .map (.of_injective N.subtype N.injective_subtype h) _, fun g => e ⟨_, m g⟩⟩

include p in
theorem meas_push {θ : Meas R G} (h : IsMeas θ) {F : G → R} (c : IsCont E.Λ F) {φ : G → H} (cφ : Continuous φ) :
    ∃ ν : Meas R H, IsMeas ν ∧ ∀ K, IsCont E.Λ K → integ ν K = integ θ fun g => F g * K (φ g) := by
  obtain ⟨ι, _, s, μ, -, hθ⟩ := meas_coords h
  obtain ⟨κ, _, r, f, c, hF⟩ := cont_coords c
  choose ν hν using fun a : ι × κ => exists_push (μ a.1) (isCont_𝕆 (c a.2)) cφ
  refine ⟨∑ a : ι × κ, (s a.1 * r a.2) • algebraMap E.Λ R ∘ meas (ν a), Submodule.sum_mem _ fun a _ => smul_mem _ _ (subset_span ⟨_, rfl⟩), fun K d => ?_⟩
  obtain ⟨σ, _, t, k, d, hK⟩ := cont_coords d
  rw [integ_sum (s := fun a : ι × κ => s a.1 * r a.2) (μ := ν) d (fun b => by
      rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun a _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm) hK,
    integ_sum (r := fun a : κ × σ => r a.1 * t a.2) (fun a => (c a.1).mul ((d a.2).comp cφ)) hθ fun g => by
      simp only [hF, hK, Finset.sum_mul_sum, Fintype.sum_prod_type, smul_mul_smul_comm]]
  simp only [Fintype.sum_prod_type, fun a j => hν a _ (isCont_𝕆 (d j)), map_mul, mul_assoc]

theorem isMeas_of_finite {B : Type} [CommRing B] [IsCNL B] [Algebra E.Λ B] [Module.Finite E.Λ B] (i : B →ₗ[E.Λ] R) (θ : MC.𝔸 B G) : IsMeas (i ∘ meas θ) := by
  obtain ⟨ι, _, r, l, -, e⟩ := exists_coords i
  have (j : ι) (a : 𝕆 B) : ∃ b : 𝕆 E.Λ, ∀ k, b.coeff k = l j (a.coeff k) := MC.𝕆.exists_iff.2 fun e =>
    (form_cont (l j) e).elim fun n h => (MC.𝕆.exists_iff.1 ⟨a, fun _ => rfl⟩ n).mono fun _ => h _
  choose L hL using this
  let L' (j) : 𝕆 B →+ 𝕆 E.Λ := .mk' (L j) fun a b => by ext; simp only [hL, (MC.𝕆.isLinear_coeff _).map_add, map_add]
  rw [show i ∘ meas θ = ∑ j, r j • algebraMap E.Λ R ∘ meas (Iwasawa.mapAdd G (L' j) θ) by ext a; simp [e, meas, MC.co, L', hL, Algebra.smul_def, mul_comm]]
  exact Submodule.sum_mem _ fun a _ => smul_mem _ _ (subset_span ⟨_, rfl⟩)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GenericTwists
