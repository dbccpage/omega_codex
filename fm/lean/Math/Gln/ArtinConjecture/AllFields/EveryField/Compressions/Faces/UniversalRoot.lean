import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.MeasureDivisibilityDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GenericTwists.RiemannIntegral
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.EulerNormRelation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.JetLifting
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces.UniversalRootMinor
open ArtinSoluble ArtinSoluble.CA LocalAtP Filter IsLocalRing
open MC (𝕆 𝔸 measureRingMap)
open LocalAtP.TrivialZeros₂.GenericTwists (int Has has_int rs riemannSum_apply isCont_small)
open scoped LocalAtP.TrivialZeros₂.GenericTwists Polynomial
variable {p : ℕ} [Fact p.Prime] {B C T G : Type} [CommRing B] [CommRing C] [CommRing T] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem detect {X M I ι : Type} [AddCommGroup X] [Module B X] [AddCommGroup M] [Module B M] (c : I → X →ₗ[B] B)
    (h : ∀ (J : Ideal B) x, (∀ a, c a x ∈ J) → x ∈ J • (⊤ : Submodule B X)) (s : Finset ι) (m : ι → M) (x : ι → X)
    (z : ∀ a, ∑ i ∈ s, c a (x i) • m i = 0) (L : X →ₗ[B] B) : ∑ i ∈ s, L (x i) • m i = 0 := by
  induction s using Finset.cons_induction generalizing x with
  | empty => rfl
  | cons k s _ ih =>
    simp only [Finset.sum_cons] at z ⊢
    obtain ⟨y, e⟩ : ∃ y : ι → X, ∀ L : X →ₗ[B] B, L (x k) • m k = ∑ i ∈ s, L (y i) • m i := by
      refine Submodule.smul_induction_on (h ((∑ i ∈ s, (LinearMap.proj i : (ι → B) →ₗ[B] B).smulRight (m i)).range.comap (LinearMap.toSpanSingleton B M (m k))) (x k)
        fun a => ⟨fun i => -c a (x i), by simpa using neg_eq_of_add_eq_zero_left (z a)⟩) ?_ ?_
      · rintro b ⟨v, e⟩ x -
        exact ⟨fun i => v i • x, fun L => by simpa [Finset.smul_sum, smul_smul, mul_comm] using congr(L x • $e.symm)⟩
      · rintro _ _ ⟨y, a⟩ ⟨w, b⟩; exact ⟨y + w, by simp [add_smul, a, b, Finset.sum_add_distrib]⟩
    simp only [e, ← Finset.sum_add_distrib, ← add_smul, ← map_add] at z ⊢
    exact ih _ z

variable [IsCNL B] [IsCNL C]

variable (p) in
theorem complete [PComplete p B] (f : B →+* C) [IsLocalHom f] : PComplete p C := .of_mem (maximalIdeal _) (by simpa using map_nonunit f _ (PComplete.mem_maximalIdeal p B))

scoped instance : IsLocalHom (algebraMap C (𝕆 C)) := ⟨fun _ u => by_contra fun n => MC.𝕆.maximalIdeal_eq.ge (Ideal.mem_map_of_mem _ n) u⟩

theorem small_map {ψ : G →* Bˣ} (h : ∀ g, (ψ g).1 - 1 ∈ maximalIdeal B) (f : B →+* C) [IsLocalHom f] (g) :
    ((Units.map f.toMonoidHom).comp ψ g).1 - 1 ∈ maximalIdeal C := by simpa using map_nonunit f _ (h g)

section
include p
theorem kill [Algebra B C] [Module.Free B C] {j : B →+* T} (inj : Function.Injective j) {μ μ' : 𝔸 B G} (dv : Divides j μ μ') (L : 𝔸 B G → 𝕆 C)
    (add : ∀ x y, L (x + y) = L x + L y) (mul : ∀ (b : B) x, L (algebraMap (𝕆 B) _ (algebraMap B _ b) * x) = algebraMap C _ (algebraMap B C b) * L x)
    (z : ∀ ν, L (μ * ν) = 0) : L μ' = 0 := by
  ext k
  have lin := MC.𝕆.isLinear_coeff (R := C) k
  rw [lin.map_zero, ← Module.forall_dual_apply_eq_zero_iff B]
  intro l
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 dv
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra B T, j = algebraMap B T := ⟨j.toAlgebra, rfl⟩
  have sm (b : B) (x : 𝔸 B G) : b • x = algebraMap (𝕆 B) _ (algebraMap B _ b) * x := by rw [Algebra.smul_def, Iwasawa.algebraMap_apply]
  have l₁ (a) : IsLinearMap B fun x : 𝔸 B G => meas x a := ⟨(MC.BoundaryRing₂.cf a.1 a.2.1 a.2.2).map_add, fun b x => by
    rw [sm, meas, MC.co, Iwasawa.coeff_proj_algebraMap_mul, ← Algebra.smul_def]; exact (MC.𝕆.isLinear_coeff _).2 ..⟩
  have l₂ : IsLinearMap B fun x : 𝔸 B G => l ((L x).coeff k) := ⟨by simp [add, lin.1], fun b x => by rw [sm, mul, ← Algebra.smul_def, lin.2, algebraMap_smul, map_smul]⟩
  have := detect (fun a => (l₁ a).mk') (fun J x h => by rw [Ideal.smul_top_eq_map]; exact MC.mem_map_iff.2 fun U g k => h (U, g, k))
    c.support.insertNone (Option.elim · (-1 : T) c) (Option.elim · μ' (μ * ·)) (fun a => by
      simpa [Finsupp.sum, Algebra.smul_def, neg_add_eq_zero, mul_comm (c _)] using congrFun e.symm a) l₂.mk'
  exact inj (by simpa [z, lin.map_zero, Algebra.smul_def] using this)

theorem int_linear {f : G → C} (c : IsCont C f) : IsLinearMap C fun μ : Iwasawa C G => int μ f := by
  refine ⟨fun μ ν => TrivialZeros₂.GenericTwists.Has.eq fun e => ?_, fun a μ => TrivialZeros₂.GenericTwists.Has.eq fun e => ?_⟩
  · filter_upwards [has_int μ c e, has_int ν c e] with U a b
    simpa [riemannSum_apply, mul_add, Finset.sum_add_distrib, add_sub_add_comm] using add_mem a b
  · filter_upwards [has_int μ c e] with U h
    simpa [riemannSum_apply, mul_sub, Finset.mul_sum, mul_left_comm] using Ideal.mul_mem_left _ a h

theorem leibniz {f ψ : G → C} (c : IsCont C f) (d : IsCont C ψ) (h : ∀ a b, f (a * b) = f a * ψ b + ψ a * f b) (μ ν : Iwasawa C G) :
    int (μ * ν) f = int μ f * int ν ψ + int μ ψ * int ν f := TrivialZeros₂.GenericTwists.Has.eq fun e => by
  classical
  filter_upwards [has_int μ c e, has_int ν c e, has_int μ d e, has_int ν d e, TrivialZeros₂.GenericTwists.uniform c e, TrivialZeros₂.GenericTwists.uniform d e] with U
  simp only [← Ideal.Quotient.eq, map_add, map_mul]
  intro a₁ a₂ a₃ a₄ u v
  simp only [← a₁, ← a₂, ← a₃, ← a₄, riemannSum_apply, map_mul]
  induction Iwasawa.proj U μ using Iwasawa.Level.induction with
  | add x y a b => simp only [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib, map_add, a, b]; ring
  | single g a =>
    induction Iwasawa.proj U ν using Iwasawa.Level.induction with
    | add x y a b => simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib, map_add, a, b]; ring
    | single k b => rw [MonoidAlgebra.single_mul_single, ← QuotientGroup.mk_mul]; simp [-QuotientGroup.mk_mul, Finsupp.single_apply, u, v, h]; ring

theorem exists_val [PComplete p B] (f : C →+* B) [IsLocalHom f] {ψ : G →* Cˣ} (s : ∀ g, (ψ g).1 - 1 ∈ maximalIdeal C) : ∃ v : Iwasawa B G →+* B,
    (∀ μ, int μ (fun g => f (ψ g)) = v μ) ∧ (∀ a, v (algebraMap B _ a) = a) ∧ ∀ g, v (Iwasawa.of _ g) = f (ψ g) := by
  obtain ⟨η, s, e⟩ : ∃ η : G →* Bˣ, (∀ g, (η g).1 - 1 ∈ maximalIdeal B) ∧ ∀ g, f (ψ g) = η g := ⟨_, small_map s f, fun _ => rfl⟩
  simp only [e]
  exact ⟨ArtinAllFields.Pt.ofChr (.id B) η, fun μ => TrivialZeros₂.GenericTwists.int_char μ s, by simp, ArtinAllFields.Pt.ofChr_of (.id B) (MC.Det.small p s)⟩

theorem exists_ev [PComplete p C] {ψ : G →* Cˣ} (s : ∀ g, (ψ g).1 - 1 ∈ maximalIdeal C) : ∃ v : 𝔸 C G →+* 𝕆 C,
    (∀ μ, int μ (fun g => algebraMap C (𝕆 C) (ψ g)) = v μ) ∧ (∀ a, v (algebraMap (𝕆 C) _ a) = a) ∧ ∀ g, v (Iwasawa.of _ g) = algebraMap C _ (ψ g) :=
  exists_val (B := 𝕆 C) (algebraMap C (𝕆 C)) s
end

def Univ [Algebra B T] (Q : B[X]) (r : T) : Prop := ∀ {A : Type} [CommRing A] (f : B →+* A) a, Q.eval₂ f a = 0 → ∃ l : T →+* A, (∀ b, l (algebraMap B T b) = f b) ∧ l r = a

theorem mem_iff (f : B →+* T) {r} {M : Ideal T} (m : r ∈ M) (P : B[X]) : P.eval₂ f r ∈ M ↔ f (P.coeff 0) ∈ M := by
  simp only [← Ideal.Quotient.eq_zero_iff_mem] at m ⊢; simp [Polynomial.hom_eval₂, m]

theorem isLocal [Algebra B C] [IsLocalRing T] {r : C} (gen : r ∈ maximalIdeal C ∧ ∀ x, ∃ P : B[X], P.eval₂ (algebraMap B C) r = x) {l : C →+* T}
    (h : ∀ b, IsUnit (l (algebraMap B C b)) → IsUnit b) (m : l r ∈ maximalIdeal T) : IsLocalHom l := ⟨fun x u => by_contra fun n => by
  obtain ⟨P, rfl⟩ := gen.2 x
  rw [Polynomial.hom_eval₂] at u
  exact (mem_iff _ m P).2 (fun u => (mem_iff _ gen.1 P).1 n ((h _ u).map _)) u⟩

theorem exists_root {Q : B[X]} (mo : Q.Monic) {n} (h : Q.map (residue B) = .X ^ (n + 1)) : ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (_ : Algebra B C)
    (_ : Module.Free B C) (_ : IsLocalHom (algebraMap B C)) (r : C), (r ∈ maximalIdeal C ∧ ∀ x, ∃ P : B[X], P.eval₂ (algebraMap B C) r = x) ∧ Univ Q r ∧
      Q.eval₂ (algebraMap B C) r = 0 := by
  have := mo.finite_adjoinRoot
  have := (AdjoinRoot.lift (f := Q) (residue B) 0 (by rw [← Polynomial.eval_map, h]; simp)).domain_nontrivial
  have gen (x : AdjoinRoot Q) : ∃ P : B[X], P.eval₂ (algebraMap B _) (AdjoinRoot.root Q) = x := (AdjoinRoot.mk_surjective x).imp fun P => (AdjoinRoot.aeval_eq P).trans
  have a (M : Ideal (AdjoinRoot Q)) [M.IsMaximal] : M.comap (algebraMap B _) = maximalIdeal B := eq_maximalIdeal (M.isMaximal_under_of_isIntegral_of_isMaximal)
  have b (M : Ideal (AdjoinRoot Q)) [k : M.IsMaximal] : AdjoinRoot.root Q ∈ M := by
    obtain ⟨l, e⟩ : ∃ l : ResidueField B →+* _ ⧸ M, l.comp (residue B) = (Ideal.Quotient.mk M).comp (algebraMap B _) := ⟨Ideal.quotientMap M _ (a M).ge, rfl⟩
    have := congr(Polynomial.eval₂ l (Ideal.Quotient.mk M (AdjoinRoot.root Q)) $h.symm)
    rw [Polynomial.eval₂_map, e, ← Polynomial.hom_eval₂] at this
    simpa [Ideal.Quotient.eq_zero_iff_mem] using this
  obtain ⟨M, k⟩ := Ideal.exists_maximal (AdjoinRoot Q)
  have : IsLocalRing (AdjoinRoot Q) := .of_unique_max_ideal ⟨M, k, fun N (_ : N.IsMaximal) => Ideal.ext fun x => by
    obtain ⟨P, rfl⟩ := gen x
    rw [mem_iff _ (b M), mem_iff _ (b N), ← Ideal.mem_comap (K := N), ← Ideal.mem_comap (K := M), a, a]⟩
  exact ⟨_, _, isCNL_of_finite_of_isLocalRing (algebraMap B (AdjoinRoot Q)) (RingHom.finite_algebraMap.2 ‹_›), _, mo.free_adjoinRoot,
    ⟨fun x u => by_contra fun n => (a (maximalIdeal _)).ge n u⟩, _, ⟨b _, gen⟩, fun f a z => ⟨AdjoinRoot.lift f a z, by simp⟩, AdjoinRoot.eval₂_root Q⟩

variable {O : Type} [CommRing O] [IsScal p O]

section
variable {E : LocalAtP.Scal O} {R : ArtinLocalAlgebra E.κ} [Algebra O B] (y : Tay E B R) [IsLocalHom y.pt]

theorem tay_ring : ∃ (C : Subalgebra E.Λ R) (g : B →+* C), Module.Finite E.Λ C ∧ IsCNL C ∧ IsLocalHom g ∧ ∀ a, g a = y.f a :=
  let ⟨C, f, c, _, m, _, u, _⟩ := y.bdd.ring y.bdd
  ⟨C, y.f.toRingHom.codRestrict C m, f, c, ⟨fun a k => ((u ⟨_, m a⟩ _ (y.res a)).1 k).of_map y.pt _⟩, fun _ => rfl⟩

theorem tay_cont {f : G → B} (c : IsCont B f) : IsCont E.Λ fun g => y.f (f g) := by
  obtain ⟨C, g, _, _, _, e⟩ := tay_ring y
  exact ((Lat.cont_iff C).1 (c.localHom g)).congr fun _ => e _

theorem tay_adic : ∃ M : Submodule E.Λ R, M.FG ∧ ∀ e : ℕ, ∃ n : ℕ, ∀ a ∈ maximalIdeal B ^ n, y.f a ∈ maximalIdeal E.Λ ^ e • M := by
  obtain ⟨C, g, _, _, _, h⟩ := tay_ring y
  refine ⟨_, Module.Finite.fg_top.map C.val.toLinearMap, fun e => ?_⟩
  have : maximalIdeal C ≤ ((maximalIdeal E.Λ ^ e).map (algebraMap _ C)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨l, _⟩ => (eq_maximalIdeal (P.isMaximal_of_isIntegral_of_isMaximal_under (R := E.Λ) ?_)).ge
    rw [Ideal.under_def, ← (maximalIdeal.isMaximal _).eq_of_le Ideal.IsPrime.ne_top' (Ideal.IsPrime.le_of_pow_le (Ideal.map_le_iff_le_comap.1 l))]; infer_instance
  obtain ⟨n, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ((map_maximalIdeal_le g).trans this) (Ideal.fg_of_isNoetherianRing _)
  rw [← Ideal.map_pow] at l
  rw [← Submodule.map_smul'', Ideal.smul_top_eq_map]
  exact ⟨n, fun a m => ⟨_, l (Ideal.mem_map_of_mem g m), h a⟩⟩

theorem exists_tay [Algebra B C] [Algebra O C] [IsScalarTower O B C] {r : C} (gen : r ∈ maximalIdeal C ∧ ∀ x, ∃ P : B[X], P.eval₂ (algebraMap B C) r = x)
    {Q : B[X]} (u : Univ Q r) {α a} (sm : α - 1 ∈ maximalIdeal E.Λ) (res : R.r a = algebraMap _ _ α) (root : Q.eval₂ y.f.toRingHom (a - 1) = 0) :
    ∃ z : Tay E C R, IsLocalHom z.pt ∧ (∀ b, z.f (algebraMap B C b) = y.f b) ∧ z.f r = a - 1 := by
  have key (P : B[X]) : R.r (P.eval₂ y.f.toRingHom (a - 1)) = algebraMap _ _ (P.eval₂ y.pt.toRingHom (α - 1)) := by simp [Polynomial.eval₂_eq_sum_range, y.res, res]
  obtain ⟨f, f₁, f₂⟩ := u _ _ root
  obtain ⟨g, g₁, g₂⟩ := u y.pt.toRingHom (α - 1) (FaithfulSMul.algebraMap_injective _ E.κ (by rw [← key, root, map_zero, map_zero]))
  obtain ⟨D, fin, -, -, m, ma, -⟩ := y.bdd.ring (b := fun _ : Unit => a) ⟨fun _ => res, _, Submodule.fg_span_singleton a, fun _ => Submodule.mem_span_singleton_self a⟩
  refine ⟨⟨⟨f, by simp [IsScalarTower.algebraMap_apply O B C, f₁]⟩, ⟨g, by simp [IsScalarTower.algebraMap_apply O B C, g₁]⟩, fun x => ?_,
    D.toSubmodule, Module.Finite.iff_fg.1 fin, fun x => ?_⟩, ⟨(isLocal (l := g) gen (fun b u => .of_map y.pt b (by rwa [g₁] at u)) (by rwa [g₂])).1⟩, f₁, f₂⟩ <;>
    obtain ⟨P, rfl⟩ := gen.2 x
  · simp [Polynomial.eval₂_eq_sum_range, y.res, res, f₁, f₂, g₁, g₂]
  · change f _ ∈ D
    simp only [Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow, f₁, f₂]
    exact sum_mem fun _ _ => mul_mem (m _) (pow_mem (sub_mem (ma ()) (one_mem _)) _)

include p
theorem exists_integ [PComplete p B] : ∃ i : 𝕆 B →+* TensorProduct E.κ R E.W, ∀ (θ : 𝔸 B G) f, IsCont B f →
    integ (y.f ∘ meas θ) (fun g => y.f (f g)) = i (int θ fun g => algebraMap B _ (f g)) := by
  obtain ⟨M, fg, ad⟩ := tay_adic y
  have lim (θ : 𝔸 B G) {f : G → B} (c : IsCont B f) (e : ℕ) (k) : ∀ᶠ U : OpenSubgroup G in atBot,
      ∑ᶠ g : G ⧸ U.toSubgroup, y.f (f g.out) * (y.f ∘ meas θ) (U, g.out, k) - y.f ((int θ fun g => algebraMap B _ (f g)).coeff k) ∈ maximalIdeal E.Λ ^ e • M := by
    obtain ⟨n, h⟩ := ad e
    filter_upwards [has_int θ (c.localHom (algebraMap B (𝕆 B))) n] with U m
    rw [MC.𝕆.maximalIdeal_eq, ← Ideal.map_pow, MC.𝕆.mem_map_iff] at m
    have := h ((MC.𝕆.isLinear_coeff k).mk' _ _) (m k)
    simp only [riemannSum_apply, ← Algebra.smul_def, map_sub, map_sum, LinearMap.map_smul] at this
    simpa [finsum_eq_sum_of_fintype, meas, MC.co] using this
  have key (θ : 𝔸 B G) {f : G → B} (c : IsCont B f) : integ (y.f ∘ meas θ) (fun g => y.f (f g)) =
      Classical.epsilon (HasCoeff · fun k => y.f ((int θ fun g => algebraMap B _ (f g)).coeff k)) := by
    refine congrArg Classical.epsilon (funext fun v => propext ⟨fun ⟨d, h, N, fn, l⟩ => ?_, fun h => ⟨_, h, M, fg, lim θ c⟩⟩)
    refine (congrArg (HasCoeff v) (funext fun k => sub_eq_zero.1 (IsCont.krull (fg.sup fn) fun e => ?_))).mp h
    obtain ⟨U, a, b⟩ := ((lim θ c e k).and (l e k)).exists
    rw [ringJacobson_eq_maximalIdeal, Submodule.smul_sup]; simpa using Submodule.sub_mem_sup a b
  obtain ⟨φ, h, -⟩ := y.exists_ev (G := G) (ψ := 1) (.const 1)
  obtain ⟨v, a, b, -⟩ := exists_ev (C := B) (G := G) (ψ := 1) (by simp)
  refine ⟨φ.comp (algebraMap _ _), fun θ f c => ?_⟩
  rw [RingHom.comp_apply, ← h, show ⇑(1 : G →* R) = fun g => y.f ((1 : G →* Bˣ) g) by ext; simp, key θ c, key _ (f := fun g => (1 : G →* Bˣ) g) (.const 1), a, b]

theorem minor_jet [PComplete p B] [Algebra C B] [Module.Free C B] [IsLocalHom (algebraMap C B)] {j : C →+* T} (inj : Function.Injective j) {μ μ' : 𝔸 C G}
    (dv : Divides j μ μ') {ψ : G →* Bˣ} (s : ∀ g, (ψ g).1 - 1 ∈ maximalIdeal B) (z : int (measureRingMap (algebraMap C B) μ) (fun g => algebraMap B (𝕆 B) (ψ g)) = 0)
    (ξ η : G →ₜ* Multiplicative ℤ_[p]) :
    letI d (θ : 𝔸 C G) (ξ : G →ₜ* Multiplicative ℤ_[p]) := integ (y.f ∘ meas (measureRingMap (algebraMap C B) θ)) fun g => padicIntHom p O (ξ g).toAdd • y.f (ψ g)
    d μ' ξ * d μ η = d μ ξ * d μ' η := by
  obtain ⟨i, h⟩ := exists_integ (G := G) y
  have ex (ξ : G →ₜ* Multiplicative ℤ_[p]) : ∃ d : 𝔸 B G →ₗ[𝕆 B] 𝕆 B, (∀ θ, integ (y.f ∘ meas θ) (fun g => padicIntHom p O (ξ g).toAdd • y.f (ψ g)) = i (d θ)) ∧
      ∀ ν, d (measureRingMap (algebraMap C B) μ * ν) = d (measureRingMap (algebraMap C B) μ) * int ν fun g => algebraMap B (𝕆 B) (ψ g) := by
    have c := (IsCont.padic (PComplete.mem_maximalIdeal p B) ((algebraMap O B).comp (padicIntHom p O)) (f := fun g => (ξ g).toAdd) ξ.continuous).mul (isCont_small s)
    have c' := c.localHom (algebraMap B (𝕆 B))
    refine ⟨(int_linear c').mk', fun θ => .trans (by simp only [Algebra.smul_def, map_mul, RingHom.comp_apply, AlgHom.commutes]) (h θ _ c), fun ν => ?_⟩
    rw [IsLinearMap.mk'_apply, leibniz c' ((isCont_small s).localHom (algebraMap B (𝕆 B))) fun a b => by simp; ring, z, zero_mul, add_zero]; rfl
  obtain ⟨d, a, b⟩ := ex ξ
  obtain ⟨d', a', b'⟩ := ex η
  simp only [a, a', ← i.map_mul]
  refine congrArg i (sub_eq_zero.1 (kill inj dv (fun x => d (measureRingMap (algebraMap C B) x) * d' (measureRingMap (algebraMap C B) μ) -
    d (measureRingMap (algebraMap C B) μ) * d' (measureRingMap (algebraMap C B) x)) (fun _ _ => by simp only [map_add]; ring) (fun c x => ?_) fun _ => by simp only [map_mul, b, b']; ring))
  have : measureRingMap (algebraMap C B) (algebraMap (𝕆 C) _ (algebraMap C _ c) * x) = algebraMap B (𝕆 B) (algebraMap C B c) • measureRingMap (algebraMap C B) x := by
    rw [map_mul, measureRingMap, Iwasawa.mapCoeff_algebraMap, MC.BoundaryRing₂.mapAlg, Algebra.smul_def]
  simp only [this, LinearMap.map_smul, smul_eq_mul]; ring
end

open Gal RankInduction₂
variable {D : Setting p} {n : ℕ} {S : D.K.Lev} {k : Kind O D} (τ : Line k S) {χ : τ.T.LevelClassGroup →* Oˣ} (sm : Line.IsSmall χ)

theorem distinguished₂ (g : 𝕋 O D.K n →+* B) [IsLocalHom g] (q) : (((uT O D.K n).Q q).map g).Monic ∧ (((uT O D.K n).Q q).map g).map (residue B) = .X ^ (n + 1) := by
  have z (i) : residue B (g ((uT O D.K n).a q i)) = 0 := (residue_eq_zero_iff _).2 (map_nonunit g _ (Ser.X_mem _))
  exact ⟨(Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)).map g, by simp [Dat.Q, RankInduction₂.poly, Polynomial.map_sum, z]⟩

include sm
theorem exists_chr (i : O →+* C) [IsLocalHom i] {r} (m : r ∈ maximalIdeal C) : ∃ ψ : τ.T.LevelClassGroup →* Cˣ, (∀ g, (ψ g).1 - 1 ∈ maximalIdeal C) ∧
    (∀ g, τ.lam (τ.T'.toCl g) = 1 → (ψ (τ.T.toCl g)).1 = i (χ (τ.T.toCl g))) ∧ (ψ (τ.T.toCl (TrivialZeros₂.TrivialZeroProductFormula.elt τ))).1 = 1 + r := by
  have := complete p i
  obtain ⟨l, a, b⟩ : ∃ l : τ.T.LevelClassGroup →* Multiplicative ℤ_[p], (∀ g, τ.lam (τ.T'.toCl g) = 1 → l (τ.T.toCl g) = 1) ∧ l (τ.T.toCl (TrivialZeros₂.TrivialZeroProductFormula.elt τ)) = .ofAdd (1 : ℕ) := by
    obtain ⟨l, h⟩ : ∃ l : τ.T.LevelClassGroup →* Multiplicative ℤ_[p], ∀ g, l (τ.T.toCl g) = τ.lam (τ.T'.toCl g) := ⟨QuotientGroup.lift _ _ (TrivialZeros₂.TrivialZeroProductFormula.has_lam τ), fun _ => rfl⟩
    rw [TrivialZeros₂.TrivialZeroProductFormula.elt, Nat.cast_one, ← τ.lam_frob]; split_ifs
    exacts [⟨l, by simp [h]⟩, ⟨l⁻¹, by simp [h]⟩]
  have one (g) : residue C (i (χ g)) = 1 := by simpa [-residue_eq_zero_iff, sub_eq_zero] using (residue_eq_zero_iff _).2 (map_nonunit i _ (sm g))
  obtain ⟨e, _, -, eX, -⟩ := MC.Annihilation.exists_eval (x := i (χ (τ.T.toCl (TrivialZeros₂.TrivialZeroProductFormula.elt τ))⁻¹) * (1 + r) - 1)
    (by rw [← residue_eq_zero_iff] at m ⊢; rw [map_sub, map_mul, one]; simp [m])
  refine ⟨(Units.map i.toMonoidHom).comp χ * (Units.map e.toMonoidHom).comp ((MC.onePow C).comp l), fun g => ?_, fun g h => by simp [a g h], ?_⟩
  · have := map_nonunit e _ (MC.Det.onePow_sub (l g))
    rw [← residue_eq_zero_iff] at this ⊢; simpa [one] using this
  · change i (χ _) * e (MC.onePow C (l _)) = _
    rw [b, MC.Annihilation.onePow_nat, pow_one, map_add, map_one, eX, add_sub_cancel, ← mul_assoc, ← map_mul]; simp

theorem exists_zero [Algebra O B] {B₀ : Type} [CommRing B₀] [IsCNL B₀] [Algebra O B₀] [IsLocalHom (algebraMap O B₀)] (le : τ.T ≤ τ.T') (g : 𝕋 O D.K n →ₐ[O] B₀) [IsLocalHom g]
    (φ : B₀ →ₐ[O] B) [IsLocalHom φ.toRingHom] {j : B₀ →+* T} (inj : Function.Injective j) {μ : 𝔸 B₀ τ.T'.LevelClassGroup} (nm : Divides j (eulerAt k.dual g.toRingHom τ.T τ.q) (MC.down le μ)) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (_ : Algebra B C) (_ : Module.Free B C) (_ : IsLocalHom (algebraMap B C)) (r : C),
      (r ∈ maximalIdeal C ∧ ∀ x, ∃ P : B[X], P.eval₂ (algebraMap B C) r = x) ∧ Univ (((uT O D.K n).Q τ.q).map (φ.toRingHom.comp g.toRingHom)) r ∧
      ∃ ψ : τ.T'.LevelClassGroup →* Cˣ, (∀ g, (ψ g).1 - 1 ∈ maximalIdeal C) ∧ (∀ g, τ.lam (τ.T'.toCl g) = 1 → (ψ (τ.T'.toCl g)).1 = algebraMap B C (algebraMap O B (χ (τ.T.toCl g)))) ∧
        (ψ (τ.T'.toCl (TrivialZeros₂.TrivialZeroProductFormula.elt τ))).1 = 1 + r ∧ int (measureRingMap (algebraMap B C) (measureRingMap φ.toRingHom μ)) (fun g => algebraMap C (𝕆 C) (ψ g)) = 0 := by
  have : IsLocalHom g.toRingHom := ⟨fun a => .of_map g a⟩
  obtain ⟨C₀, _, _, _, _, _, r₀, gen₀, u₀, z₀⟩ := exists_root (distinguished₂ g.toRingHom τ.q).1 (distinguished₂ _ _).2
  obtain ⟨C, _, _, _, _, _, r, gen, u, z⟩ := exists_root (distinguished₂ (φ.toRingHom.comp g.toRingHom) τ.q).1 (distinguished₂ _ _).2
  rw [Polynomial.eval₂_map] at z z₀
  obtain ⟨l, l₁, l₂⟩ := u₀ ((algebraMap B C).comp φ.toRingHom) r (by rw [Polynomial.eval₂_map]; exact z)
  have := isLocal (l := l) gen₀ (fun b k => .of_map ((algebraMap B C).comp φ.toRingHom) b (l₁ b ▸ k)) (l₂ ▸ gen.1)
  have := complete p (algebraMap O B₀)
  have := complete p (algebraMap B₀ C₀)
  have := complete p l
  obtain ⟨ψ, s, ker, val⟩ := exists_chr τ sm ((algebraMap B₀ C₀).comp (algebraMap O B₀)) gen₀.1
  obtain ⟨π, dn, hπ⟩ : ∃ π : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup, MC.down le μ = Iwasawa.push _ π μ ∧ ∀ g, π (τ.T'.toCl g) = τ.T.toCl g :=
    ⟨Cl.map le_rfl le, rfl, fun g => by
      change Cl.map le_rfl le (toCl D.K.G τ.T'.set g) = toCl D.K.G τ.T.set g
      rw [← cl_coe, ← cl_coe]; exact Cl.map_cl _ _ g.2⟩
  have s' := small_map (ψ := ψ.comp π.toMonoidHom) (fun _ => s _) l
  refine ⟨C, _, ‹_›, _, ‹_›, ‹_›, r, gen, u, _, s', fun g h => by simp [hπ, ker g h, l₁], by simp [hπ, val, l₂], ?_⟩
  obtain ⟨v₀, -, a₀, b₀⟩ := exists_ev s
  obtain ⟨v, e, a, b⟩ := exists_ev s'
  have zero := kill inj nm (v₀.comp (measureRingMap (algebraMap B₀ C₀))) (map_add _) (fun _ _ => by simp [measureRingMap, a₀, MC.BoundaryRing₂.mapAlg]) fun ν => by
    rw [map_mul, eulerAt, Polynomial.hom_eval₂]
    refine mul_eq_zero_of_left (.trans ?_ ((congrArg (algebraMap C₀ (𝕆 C₀)) z₀).trans (map_zero _))) _
    rw [Polynomial.hom_eval₂]
    refine congrArg₂ (Polynomial.eval₂ · · _) (RingHom.ext fun x => ?_) ?_
    · simp only [RingHom.comp_apply, Iwasawa.algebraMap_apply (R := B₀), measureRingMap, Iwasawa.mapCoeff_algebraMap, a₀, MC.BoundaryRing₂.mapAlg]
    · rw [TrivialZeros₂.TrivialZeroProductFormula.elt] at val; simp [measureRingMap, b₀, val]
  have := MC.Det.hom_ext (φ := v.comp ((measureRingMap (algebraMap B C)).comp (measureRingMap φ.toRingHom)))
    (ψ := (MC.𝕆.map l).comp ((v₀.comp (measureRingMap (algebraMap B₀ C₀))).comp (Iwasawa.push _ π).toRingHom))
    (fun g => by simpa [measureRingMap, b] using small_map s' (algebraMap C (𝕆 C)) g) (fun x => by ext; simp [measureRingMap, a, a₀, l₁]) (by simp [measureRingMap, b, b₀, MC.BoundaryRing₂.mapAlg])
  rw [dn] at zero
  exact (e _).trans ((RingHom.congr_fun this μ).trans ((congrArg (MC.𝕆.map l) zero).trans (map_zero _)))

end ArtinAllFields.EF.Rat.CompressionFaces.UniversalRootMinor
