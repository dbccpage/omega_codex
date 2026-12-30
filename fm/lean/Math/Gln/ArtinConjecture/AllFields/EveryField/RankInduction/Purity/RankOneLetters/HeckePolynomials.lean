import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open CategoryTheory
open Pat (StageIndex₂ StageUltrafilter₃)
open Sh (StageRingProduct patchingFunctor FactorsThroughGerm)
open Sh.OperatorProjectors (hAlg)
variable {A : Type} [CommRing A]

section
variable {𝓞 Q 𝔗 V B H H' : Type*} [Ring 𝓞] [CommRing 𝔗] [Ring B] [Algebra A B] [AddCommGroup H] [Module A H] [AddCommGroup H'] [Module A H']
  (σ : Q → 𝓞) (x : Q → 𝔗) (t : V → 𝓞) (b : V → 𝔗)

def hk : Subsemiring (𝓞 × 𝔗) := .closure (.range (fun a => (σ a, x a)) ∪ .range fun v => (t v, b v))

variable {σ x t b} {g : 𝔗 →+* A} {e Z : 𝓞} {u : 𝔗} {s : Q}

theorem scalar_mem_hk (a) : (σ a, x a) ∈ hk σ x t b := Subsemiring.subset_closure (.inl ⟨a, rfl⟩)
theorem hecke_mem_hk (v) : (t v, b v) ∈ hk σ x t b := Subsemiring.subset_closure (.inr ⟨v, rfl⟩)

theorem val_cut (m : (e, u) ∈ hk σ x t b) (un : IsUnit u) (f : 𝓞 →+* B) (sc : ∀ a, f (σ a) = g (x a) • 1) (L : B →ₗ[A] A) (one : L 1 = 1)
    (eig : ∀ v Z, L (f (Z * t v)) = g (b v) * L (f Z) ∧ L (f (t v * Z)) = g (b v) * L (f Z)) (cut : L (f (e * Z * e)) = L (f (σ s * e))) :
    g u * L (f Z) = g (x s) := by
  have k {a} (m : a ∈ hk σ x t b) (Z) : L (f (Z * a.1)) = g a.2 * L (f Z) ∧ L (f (a.1 * Z)) = g a.2 * L (f Z) := by
    induction m using Subsemiring.closure_induction generalizing Z with
    | mem a m => obtain ⟨a, rfl⟩ | ⟨v, rfl⟩ := m; exacts [by simp [sc], eig v Z]
    | zero => simp
    | one => simp
    | add a c _ _ h k => simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add, h, k, and_self]
    | mul a c _ _ h k =>
      rw [Prod.fst_mul, Prod.snd_mul, ← mul_assoc Z, (k _).1, (h _).1, mul_assoc a.1, (h _).2, (k _).2, g.map_mul]
      constructor <;> ring
  have a := k m
  have c := k (scalar_mem_hk s)
  dsimp only at a c
  rw [(a _).1, (a _).2, (a _).1, ← one_mul (σ s), (c _).1, f.map_one, one, mul_one] at cut
  exact (un.map g).mul_left_cancel cut

variable (f : 𝓞 →+* Module.End A H) (sc : ∀ a, f (σ a) = g (x a) • 1) {N : Submodule A H} {π : H →ₗ[A] H'}
include sc

theorem eigen_on_submodule_of_mem_hecke {a} (m : a ∈ hk σ x t b) (eig : ∀ v, ∀ z ∈ N, f (t v) z ∈ N ∧ π (f (t v) z) = g (b v) • π z) : ∀ z ∈ N, f a.1 z ∈ N ∧ π (f a.1 z) = g a.2 • π z := by
  induction m using Subsemiring.closure_induction with
  | mem a m => obtain ⟨a, rfl⟩ | ⟨v, rfl⟩ := m; exacts [by simp +contextual [sc, N.smul_mem], eig v]
  | zero => simp
  | one => simp
  | add a c _ _ h k => exact fun z m => by simp [(h z m).2, (k z m).2, add_smul, N.add_mem (h z m).1 (k z m).1]
  | mul a c _ _ h k => exact fun z m => by simp [h _ (k z m).1, (k z m).2, mul_smul]

theorem eigen_of_mem_hecke {a} (m : a ∈ hk σ x t b) {z} (eig : ∀ v, f (t v) z = g (b v) • z) : f a.1 z = g a.2 • z := by
  refine (eigen_on_submodule_of_mem_hecke f sc (π := .id) m (fun v y h => ?_) z (Submodule.mem_span_singleton_self z)).2
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 h
  rw [map_smul, eig, smul_comm]; exact ⟨Submodule.smul_mem _ _ h, rfl⟩

theorem sub_cut (m : (e, u) ∈ hk σ x t b) (un : IsUnit u) (top : N.map π = ⊤) (eig : ∀ v, ∀ z ∈ N, f (t v) z ∈ N ∧ π (f (t v) z) = g (b v) • π z)
    {r : Module.End A H'} (h : ∀ z ∈ N, f Z z ∈ N ∧ π (f Z z) = r (π z)) (cut : f (e * Z * e) = f (σ s * e)) {θ : A} (v : g u * θ = g (x s)) : r = θ • 1 := by
  ext y
  obtain ⟨z, n, rfl⟩ := top.ge (Submodule.mem_top (x := y))
  have k := eigen_on_submodule_of_mem_hecke f sc m eig
  have c := congr(π ($cut z))
  dsimp only at k
  simp only [f.map_mul, Module.End.mul_apply, sc, LinearMap.smul_apply, Module.End.one_apply] at c ⊢
  rw [(k _ (h _ (k z n).1).1).2, (h _ (k z n).1).2, π.map_smul, (k z n).2, ← v, r.map_smul, mul_smul, smul_comm θ] at c
  simpa only [(un.map g).smul_left_cancel] using c
end

section
variable {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} {j : ℤ} (c : Vec Y j)

def lin : End Y →ₗ[A] A := ⟨⟨c.val, fun _ _ => c.ℓ.map_add _ _⟩, fun _ _ => c.ℓ.map_smul _ _⟩

theorem val_htpy {f g : Y ⟶ Y} (h : Homotopy f g) : c.val f = c.val g := by
  have z (y) : c.ℓ ((Y.d (j - 1) j).hom y) = 0 := LinearMap.congr_fun c.cocyc y
  rw [Vec.val, h.comm j, dNext_eq h.hom (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl), prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (j - 1) j by simp)]
  simp [c.cyc, z, Vec.val]

theorem exists_vec_val_homotopyEquiv (e : HomotopyEquiv Y Y') : ∃ c' : Vec Y' j, ∀ f, c'.val f = c.val (e.hom ≫ f ≫ e.inv) :=
  ⟨⟨(e.hom.f j).hom c.v, c.ℓ ∘ₗ (e.inv.f j).hom, congr($(e.hom.comm j (j + 1)).hom c.v).trans ((congrArg (e.hom.f _).hom c.cyc).trans (map_zero _)),
    LinearMap.ext fun y => congr(c.ℓ ($(e.inv.comm (j - 1) j).hom y)).symm.trans (LinearMap.congr_fun c.cocyc _), (val_htpy c e.homotopyHomInvId).trans c.one⟩, fun _ => rfl⟩

theorem vec_iff {ι : Type*} {f : Y ⟶ Y'} (h : Sh.IsHomotopyEquivalence f) {a : ι → _} {b} (k : Sh.Carries f a b) (val : ι → A) :
    (∃ c : Vec Y j, ∀ T, c.val (a T) = val T) ↔ ∃ c : Vec Y' j, ∀ T, c.val (b T) = val T := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨fun ⟨c, h⟩ => (exists_vec_val_homotopyEquiv c e).imp fun _ q T => ?_, fun ⟨c, h⟩ => (exists_vec_val_homotopyEquiv c e.symm).imp fun _ q T => ?_⟩
  · rw [q, ← reassoc_of% k T, val_htpy c (e.homotopyHomInvId.compLeft _), Category.comp_id, h]
  · refine (q _).trans (?_ : c.val (e.inv ≫ a T ≫ e.hom) = _)
    rw [k T, ← Category.assoc, val_htpy c (e.homotopyInvHomId.compRight _), Category.id_comp, h]
end

theorem kills_family {I Λ : Type} [CommRing Λ] [IsNoetherianRing Λ] (φ : (I → Λ) →+* A) {a : I → Λ} (h : ∀ i, φ (fun _ => a i) = 0) : φ a = 0 := by
  obtain ⟨n, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (RingHom.ker (φ.comp (Pi.constRingHom I Λ))))
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun Λ).1 (e.ge (h i))
  rw [show a = ∑ k, (c · k) * Pi.constRingHom I Λ (g k) from funext fun i => by simp [← hc], map_sum]
  exact Finset.sum_eq_zero fun k _ => (φ.map_mul _ _).trans (mul_eq_zero_of_right _ (e.le (Submodule.subset_span ⟨k, rfl⟩)))

section
variable {Q : Type} [CommRing Q] (x : Q →+* A) {Y : ArtinAllFields.OperatorCalculus.Cx Q} {j : ℤ}

theorem tens_congr (c : Vec ((ArtinAllFields.OperatorCalculus.tens x).cx.obj Y) j) {f g : Y ⟶ Y} {e : Q} (one : x e = 1)
    (h : ∀ y, ∃ z, (Y.d (j - 1) j).hom z = e • ((f.f j).hom y - (g.f j).hom y)) : c.val ((ArtinAllFields.OperatorCalculus.tens x).cx.map f) = c.val ((ArtinAllFields.OperatorCalculus.tens x).cx.map g) := by
  let := x.toAlgebra
  have k (l : A ⊗[Q] Y.X j →ₗ[A] A) (z : l ∘ₗ (Y.d (j - 1) j).hom.baseChange A = 0) : l ∘ₗ (f.f j).hom.baseChange A = l ∘ₗ (g.f j).hom.baseChange A := by
    ext y
    obtain ⟨w, h⟩ := h y
    have o : algebraMap Q A e = 1 := one
    simpa [h, Algebra.smul_def, o, TensorProduct.tmul_sub, sub_eq_zero] using LinearMap.congr_fun z (1 ⊗ₜ w)
  exact LinearMap.congr_fun (k c.ℓ c.cocyc) c.v

theorem tens_vec (m : Y.X j →ₛₗ[x] A) (v) (cyc : (Y.d j (j + 1)).hom v = 0) (co : ∀ y, m ((Y.d (j - 1) j).hom y) = 0) (one : m v = 1) :
    ∃ c : Vec ((ArtinAllFields.OperatorCalculus.tens x).cx.obj Y) j, ∀ f : Y ⟶ Y, c.val ((ArtinAllFields.OperatorCalculus.tens x).cx.map f) = m ((f.f j).hom v) := by
  let := x.toAlgebra
  obtain ⟨l, hl⟩ : ∃ l : A ⊗[Q] Y.X j →ₗ[A] A, ∀ y, l (1 ⊗ₜ y) = m y := ⟨LinearMap.liftBaseChange A ⟨m.toAddHom, m.map_smulₛₗ⟩, fun y => one_smul A (m y)⟩
  have a : (Y.d j (j + 1)).hom.baseChange A (1 ⊗ₜ v) = 0 := by simp [cyc]
  have b : l ∘ₗ (Y.d (j - 1) j).hom.baseChange A = 0 := by ext y; simp [hl, co]
  exact ⟨⟨(1 : A) ⊗ₜ[Q] v, l, a, b, (hl _).trans one⟩, fun _ => hl _⟩
end

variable {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* A} {Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} {j : ℤ} (top : ∀ i, (Y i).d j (j + 1) = 0)
include top

theorem patched_val_congr_of_eventually (ae : FactorsThroughGerm x) (c : Vec ((patchingFunctor x).obj Y) j) (f g : ∀ i, Y i ⟶ Y i) (h : ∀ᶠ i in StageUltrafilter₃, hAlg j (Y i) (f i) = hAlg j (Y i) (g i)) :
    c.val ((patchingFunctor x).map (X := Y) (Y := Y) f) = c.val ((patchingFunctor x).map (X := Y) (Y := Y) g) := by
  obtain ⟨s, m, h⟩ := h.exists_mem
  have k (i y) : ∃ z, ((Y i).d (j - 1) j).hom z = (if i ∈ s then 1 else 0 : R i.1) • (((f i).f j).hom y - ((g i).f j).hom y) := by
    obtain ⟨q, -, ex, nat⟩ := Sh.OperatorProjectors.exists_cls j _ (top i)
    refine (ex _).1 ?_
    split_ifs with m
    · rw [one_smul, q.map_sub, nat, nat, sub_eq_zero]; exact LinearMap.congr_fun (h i m) _
    · simp
  choose z k using k
  refine tens_congr x (Y := ArtinAllFields.OperatorCalculus.pi Y) c (f := ArtinAllFields.OperatorCalculus.piMap f) (g := ArtinAllFields.OperatorCalculus.piMap g) (e := fun i => if i ∈ s then 1 else 0) ?_ fun y => ⟨fun i => z i (y i), funext fun i => k i (y i)⟩
  rw [← x.map_one, ← sub_eq_zero, ← x.map_sub]
  exact ae _ (Filter.eventually_of_mem m fun i m => by simp [m])

theorem patched_vector_val_of_eventually_eq {I : ∀ i : StageIndex₂, Ideal (R i.1)} (kill : ∀ a : StageRingProduct R, (∀ᶠ i in StageUltrafilter₃, a i ∈ I i) → x a = 0) (m : ∀ i : StageIndex₂, (Y i).homology j →ₗ[R i.1] R i.1 ⧸ I i)
    (v : ∀ i, (Y i).homology j) (one : ∀ᶠ i in StageUltrafilter₃, m i (v i) = 1) : ∃ c : Vec ((patchingFunctor x).obj Y) j, ∀ (f g : ∀ i, Y i ⟶ Y i) (a : StageRingProduct R),
      (∀ᶠ i in StageUltrafilter₃, m i (hAlg j (Y i) (f i) (v i)) = a i • m i (hAlg j (Y i) (g i) (v i))) →
      c.val ((patchingFunctor x).map (X := Y) (Y := Y) f) = x a * c.val ((patchingFunctor x).map (X := Y) (Y := Y) g) := by
  let r : StageRingProduct R →+* ∀ i : StageIndex₂, R i.1 ⧸ I i := RingHom.pi fun i => (Ideal.Quotient.mk _).comp (Pi.evalRingHom _ i)
  have su : Function.Surjective r := Function.Surjective.piMap fun _ => Ideal.Quotient.mk_surjective
  obtain ⟨ξ, e⟩ : ∃ ξ : _ →+* A, ∀ a, ξ (r a) = x a :=
    ⟨r.liftOfSurjective su ⟨x, fun a h => kill a (.of_forall fun i => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun h i))⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  have cg : ∀ a b : ∀ i : StageIndex₂, R i.1 ⧸ I i, (∀ᶠ i in StageUltrafilter₃, a i = b i) → ξ a = ξ b := su.forall₂.2 fun a b h => by
    rw [e, e, ← sub_eq_zero, ← x.map_sub]; exact kill _ (h.mono fun i => Ideal.Quotient.eq.1)
  have sm (a : StageRingProduct R) (b : ∀ i : StageIndex₂, R i.1 ⧸ I i) : ξ (fun i => a i • b i) = x a * ξ b := by
    rw [← e, ← ξ.map_mul]; exact congrArg ξ (funext fun i => Algebra.smul_def _ _)
  choose q sj ex nat using fun i => Sh.OperatorProjectors.exists_cls j _ (top i)
  choose w hw using fun i => sj i (v i)
  obtain ⟨c, h⟩ := tens_vec x (Y := ArtinAllFields.OperatorCalculus.pi Y) (j := j) ⟨⟨fun y => ξ fun i => m i (q i (y i)), fun y z =>
      (congrArg ξ (funext fun i => (m i ∘ₗ q i).map_add (y i) (z i))).trans (ξ.map_add _ _)⟩, fun a y => (congrArg ξ (funext fun i => (m i ∘ₗ q i).map_smul (a i) (y i))).trans (sm _ _)⟩
    w (funext fun i => congr($(top i).hom (w i)))
    (fun y => (congrArg ξ (funext fun i => (congrArg (m i) ((ex i).apply_apply_eq_zero (y i))).trans (m i).map_zero)).trans ξ.map_zero)
    ((cg _ 1 (one.mono fun i h => (congrArg (m i) (hw i)).trans h)).trans ξ.map_one)
  replace h (f : ∀ i, Y i ⟶ Y i) : c.val ((patchingFunctor x).map (X := Y) (Y := Y) f) = ξ fun i => m i (hAlg j (Y i) (f i) (v i)) :=
    (h (ArtinAllFields.OperatorCalculus.piMap f)).trans (congrArg ξ (funext fun i => congrArg (m i) (hw i ▸ nat i (f i) (w i))))
  exact ⟨c, fun f g a k => (h f).trans (((cg _ _ k).trans (sm _ _)).trans (congrArg _ (h g).symm))⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
