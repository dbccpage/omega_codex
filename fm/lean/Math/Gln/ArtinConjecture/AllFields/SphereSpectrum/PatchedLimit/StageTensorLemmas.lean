import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.InducedChains
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FlatLemmas
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram mono)
open ArtinAllFields.Pat (StageIndex₂ Qt StageRing)
open ArtinAllFields.Cx (part IsClassFn)
open MonoidAlgebra (single mapRingHom)
namespace StageTensor
variable {p l N : ℕ} [Fact p.Prime] {W A A' Γ P : Type} [CommRing W] [CommRing A] [CommRing A']

section
variable [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup P] (q : Qt Γ l →* P)

structure Acts (w : W → A) (χ : Qt Γ l → A) (ρ : StageRing W Γ l →+* Module.End A (P → A)) : Prop where
  const : ∀ a f, ρ (algebraMap W _ a) f = w a • f
  of : ∀ t f x, ρ (ArtinAllFields.Pat.StageRing.of W t) f x = χ t * f (q t * x)

theorem exists_acts (w : W →+* A) (χ : Qt Γ l →* A) (z : (p : A) ^ (l + 1) = 0) : ∃ ρ, Acts q w χ ρ := by
  let w' : W ⧸ Ideal.span {(p : W) ^ (l + 1)} →+* A := Ideal.Quotient.lift _ w fun _ h => by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 h
    simp [z]
  let τ : Qt Γ l →* Module.End A (P → A) := ⟨⟨fun t => χ t • LinearMap.funLeft A A (q t * ·), by ext; simp⟩,
    fun s t => by ext; simp [mul_assoc, mul_left_comm]⟩
  obtain ⟨ρ, h⟩ : ∃ ρ : MonoidAlgebra _ (Qt Γ l) →+* Module.End A (P → A), ∀ t a, ρ (single t a) = w' a • τ t :=
    ⟨(MonoidAlgebra.lift A _ _ τ).toRingHom.comp (mapRingHom _ w'), by simp⟩
  exact ⟨ρ, fun a f => congr($(h 1 (Ideal.Quotient.mk _ a)) f).trans (by rw [map_one]; rfl), fun t f x => congr($(h t 1) f x).trans (by rw [map_one, one_smul]; rfl)⟩

variable {q} in
theorem Acts.map {P' : Type} [CommGroup P'] {q' : Qt Γ l →* P'} {w : W → A'} {χ ρ ρ'} (π : A' →+* A) (h : Acts q w χ ρ) (k : Acts q' (π ∘ w) (π ∘ χ) ρ')
    (m : P' → P) (hm : ∀ t x, m (q' t * x) = q t * m x) (r f) : π ∘ ρ r f ∘ m = ρ' r (π ∘ f ∘ m) := funext fun x => by
  refine MonoidAlgebra.induction_linear (motive := fun r => π (ρ r f (m x)) = ρ' r (π ∘ f ∘ m) x) r ?_ (fun a b c d => ?_) fun t a => ?_
  · erw [ρ.map_zero, ρ'.map_zero]; exact π.map_zero
  · erw [ρ.map_add, ρ'.map_add]; exact (π.map_add _ _).trans (congrArg₂ _ c d)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have : algebraMap W (StageRing W Γ l) a * (ArtinAllFields.Pat.StageRing.of W t).1 = single t (Ideal.Quotient.mk (.span {(p : W) ^ (l + 1)}) a) := (MonoidAlgebra.single_mul_single ..).trans (by simp)
  rw [← this, ρ.map_mul, ρ'.map_mul]
  simp [h.const, k.const, h.of, k.of, hm]
end

def vals (π : A' →+* A) : (P → A') →ₛₗ[π] P → A := ⟨⟨(π ∘ ·), fun _ _ => funext fun _ => π.map_add _ _⟩, fun _ _ => funext fun _ => π.map_mul _ _⟩

section
variable {j : ℕ} {B : Type} [CommGroup B] {π : A' →+* A} {β' : B →* A'} {β : B →* A} (th : IsThick p j π β' β)
include th

theorem flat {M : Type} [AddCommGroup M] [Module A' M] (_ : Module.Projective A' M) (x : M) (z : p • x = 0) : ∃ y, p ^ (j - 1) • y = x := by
  obtain ⟨s, h⟩ := Module.projective_def.1 ‹_›
  choose c e using fun m => th.flat (s x m) (by simpa using congr(s $z m))
  refine ⟨∑ m ∈ (s x).support, c m • m, .trans ?_ (h x)⟩
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, e, ← smul_assoc]

theorem ker {ρ : W →+* Module.End A' (P → A')} {ρ' : W →+* Module.End A (P → A)} {Y : OperatorCalculus.Cx W} {C : DGModule A'} {X : DGModule A} {b b'} (s : IsTens ρ Y C b)
    (t : IsTens ρ' Y X b') (h : ∀ r f, π ∘ ρ r f = ρ' r (π ∘ f)) (r : C →ₛₗ[π] X) (e : ∀ n y f, r (b n y f) = b' n y (π ∘ f)) (x) (z : r x = 0) : ∃ y, p • y = x := by
  let mk := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := C) p).range
  have su := th.surj.comp_left (α := P)
  have key (n y f) : mk (b n y (Function.surjInv su (π ∘ f))) = mk (b n y f) := by
    choose g k using fun x => (th.ker (Function.surjInv su (π ∘ f) x - f x)).1 (by rw [map_sub, sub_eq_zero]; exact congrFun (Function.surjInv_eq su _) x)
    refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨b n y g, ?_⟩
    rw [nsmulAddMonoidHom_apply, ← map_sub, ← map_nsmul]
    exact congrArg _ (funext fun x => by simp [k])
  obtain ⟨g, k⟩ := FlatTensorProducts.lift_add t (fun n => .mk' (fun f => .mk' (fun y => mk (b n y (Function.surjInv su f))) (by simp)) <|
    su.forall₂.2 fun f g => by ext y; simp [show π ∘ f + π ∘ g = π ∘ (f + g) from funext fun _ => (π.map_add _ _).symm, key, -map_comp_add])
    fun n r => su.forall.2 fun f y => by simp only [AddMonoidHom.mk'_apply, ← h, key]; rw [s.bal]
  have : g (r x) = mk x := s.ind (P := fun x => g (r x) = mk x) (by simp [e, k, key]) (by simp +contextual) x
  exact (QuotientAddGroup.eq_zero_iff x).1 (this.symm.trans (by rw [z, map_zero]))
end

theorem wt_chr [Algebra ℤ_[p] W] {E : ImagQuad p} {F : Fld E} (S : F.Lev) (a : StageIndex₂) (t) :
    ((F.side a.2).wt (S.st a.2) (ArtinAllFields.Pat.chr W (.id (S.Tor N)) a) t).1 = algebraMap W _ (algebraMap ℤ_[p] W
      ((F.side a.2).wt (R := ℤ_[p]) (S.st a.2) 1 (part (S.st a.2) ∘ t))) * (ArtinAllFields.Pat.StageRing.of W (toT S N a (part (S.st a.2) ∘ t))⁻¹).1 := by
  refine congrArg Units.val (?_ : _ = Units.map (algebraMap ℤ_[p] (StageRing W (S.Tor N) a.1)).toMonoidHom
    ((F.side a.2).wt (R := ℤ_[p]) (S.st a.2) 1 (part (S.st a.2) ∘ t)) * ArtinAllFields.Pat.StageRing.of W (toT S N a (part (S.st a.2) ∘ t))⁻¹)
  simp only [ArtinAllFields.Cx.Side.wt, toT, MonoidHom.finsetProd_apply, ← Finset.prod_inv_distrib, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : part (S.st a.2) (part (S.st a.2) (t i)) = part (S.st a.2) (t i) := Units.ext <| by
    rw [ArtinAllFields.Cx.Lc.val_part', ArtinAllFields.Cx.Lc.val_part', add_sub_cancel_left, smul_smul, ArtinAllFields.Cx.Lc.idem_sq]
  simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, map_inv, map_mul, map_pow, Pi.one_apply, one_mul,
    Pi.evalMonoidHom_apply, Function.comp_apply, this, MonoidHom.one_apply]
  rw [← mul_inv_rev, mul_assoc]; rfl

section
open ArtinAllFields.Cx
variable {K V V' ι : Type} [Field K] [NumberField K] [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A' V'] {X : ArtinAllFields.Cx.Side p K} {S : Set (ArtinAllFields.Cx.Pl K)}
  {U : Subgroup (GA K N)} {π : Submodule A (GA K N → V)} {π' : Submodule A' (GA K N → V')}

theorem coef_comp {f} (m : f ∈ ArtinAllFields.Cx.coef S U π) (w : V → V') (z : w 0 = 0) (h : ∀ f ∈ π, w ∘ f ∈ π') : w ∘ f ∈ ArtinAllFields.Cx.coef S U π' :=
  ⟨fun x => h _ (m.1 x), fun u h a => congrArg w (m.2.1 u h a), m.2.2.1.mono fun _ e a => congrArg w (e a),
    m.2.2.2.imp fun _ => .imp_right fun e a n => (congrArg w (e a n)).trans z⟩

variable (X S U) in
theorem isChange {φ : A →+* A'} (w : V →ₛₗ[φ] V') (τ : Representation A (SphereSpectrum.Torus K N) V) (τ' : Representation A' (SphereSpectrum.Torus K N) V')
    (e : ∀ t v, τ' t (w v) = w (τ t v)) : IsChange w (X.sys (ArtinAllFields.Cx.coef S U (SphereSpectrum.ind X S τ)) .univ) (X.sys (ArtinAllFields.Cx.coef S U (SphereSpectrum.ind X S τ')) .univ) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ m => coef_comp m w w.map_zero fun _ m b t h a => (e _ _).trans (congrArg w (m b t h a)),
    fun _ _ m => mem_vanish.2 fun a k => (congrArg w (mem_vanish.1 m a k)).trans w.map_zero⟩

theorem classFn {Y Y' : Type} {la : (Af K)ˣ → Y} (h : IsClassFn S la) (f : Y → Y') : IsClassFn S fun x => f (la x) :=
  ⟨h.smooth.comp f, fun _ _ => by rw [h.princ], fun _ _ u => by rw [h.unram _ _ u]⟩

variable [Algebra ℤ_[p] A]

theorem tensor_mem_induced_coefficients {δ : Fin N → (Af K)ˣ →* Aˣ} {ρ : A →+* Module.End A' V'} {τ : Representation A' (SphereSpectrum.Torus K N) V'}
    (e : ∀ t v, τ (part S ∘ t) (ρ (X.wt S δ t) v) = v) {f} (m : f ∈ X.ps A S δ) (v) : (fun a => ρ (f a) v) ∈ ArtinAllFields.Cx.coef S (cong p K N) (SphereSpectrum.ind X S τ) :=
  coef_comp m (ρ · v) (by simp) fun f m b t h a => by simp [m b t h a, e]

theorem zeta_sum [NeZero N] [Fintype ι] {c : Ker N N K A} (lev : IsLev p S) (nil : IsNilpotent (p : A)) (hc : X.IsKernel c) {la : ι → (Af K)ˣ → A}
    (cl : ∀ i, IsClassFn S (la i)) (r : ι → A) {la'} (e : ∀ x, la' x = ∑ i, r i * la i x) (y) :
    X.zeta S c la' (X.sys (ArtinAllFields.Cx.coef S (cong p K N) π) .univ) y = ∑ i, r i • X.zeta S c (la i) _ y := by
  classical
  have lin {u v} (a : IsClassFn S u) (b : IsClassFn S v) (r : A) :
      X.zeta S c (r • u + v) (X.sys (ArtinAllFields.Cx.coef S (cong p K N) π) .univ) y = r • X.zeta S c u _ y + X.zeta S c v _ y :=
    LinearMap.congr_fun ((X.isStdZ lev nil hc a).linear (X.isStdZ lev nil hc b) (.sys π .univ fun _ _ _ _ => trivial) r).1 y
  suffices ∀ s : Finset ι, IsClassFn S (∑ i ∈ s, r i • la i) ∧ X.zeta S c (∑ i ∈ s, r i • la i) _ y = ∑ i ∈ s, r i • X.zeta S c (la i) _ y by
    rw [← (this _).2, show la' = ∑ i, r i • la i from funext fun x => by simp [e]]
  intro s
  induction s using Finset.induction with
  | empty =>
    have z : IsClassFn S (0 : (Af K)ˣ → A) := ⟨.const _, fun _ _ => rfl, fun _ _ _ => rfl⟩
    exact ⟨z, by simpa using lin z z 1⟩
  | insert i s n h =>
    rw [Finset.sum_insert n, Finset.sum_insert n, ← h.2]
    exact ⟨⟨(cl i).smooth.comp₂ h.1.smooth (r i * · + ·), fun _ _ => congrArg₂ (r i * · + ·) ((cl i).princ ..) (h.1.princ ..),
      fun _ _ u => congrArg₂ (r i * · + ·) ((cl i).unram _ _ u) (h.1.unram _ _ u)⟩, lin (cl i) h.1 _⟩
end

end ArtinAllFields.SphereSpectrum.Lim.StageTensor
