import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.BoundaryHecke
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CentralCharacter
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open _root_.ArtinAllFields.Cx Ch ExactFreeChains Lc
open _root_.ArtinAllFields.EF.Op (IsZeta IsTwFn coeff)
open _root_.ArtinAllFields.EF.Op.Bd.CentralCharacter₄
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R R' W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  [AddCommGroup W] [Module R W] {X : Side p K} {S S' T : Set (Pl K)}

namespace PatchedKunneth.Bd
section
variable {M M₁ M₂ : Type} [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

theorem htpy_conj [DifferentialGrading M] [DifferentialGrading M₁] [DifferentialGrading M₂] {k} {t : M₁ →ₗ[R] M₂} {e : M →ₗ[R] M₁} {F : Module.End R M} {G : Module.End R M₁} {G' : Module.End R M₂} (ht : IsHom 0 t)
    (h : Htpy R k (e ∘ F) (G ∘ e)) (eq : G' ∘ₗ t = t ∘ₗ G) : Htpy R k ((t ∘ₗ e) ∘ₗ F) (G' ∘ₗ t ∘ₗ e) := by
  obtain ⟨H, dg, h⟩ := h
  rw [← LinearMap.comp_assoc e t G', eq]
  exact ⟨t ∘ₗ H, fun _ _ m => by simpa using ht.deg (dg m), fun x => by simpa [ht.comm] using congrArg t (h x)⟩

theorem sum_conj {ι : Type} [Fintype ι] (t : M₁ →ₗ[R] M₂) (r : R) (F : ι → Module.End R M) (G : ι → Module.End R M₁) (G' : ι → Module.End R M₂)
    (eq : ∀ a, G' a ∘ₗ t = t ∘ₗ G a) : (∑ a, TensorProduct.map (r • G' a) (F a)) ∘ₗ t.rTensor M = t.rTensor M ∘ₗ (r • ∑ a, TensorProduct.map (G a) (F a)) := by
  simp only [LinearMap.ext_iff, LinearMap.comp_apply] at eq
  exact TensorProduct.ext' fun x y => by simp [eq, Finset.smul_sum, TensorProduct.smul_tmul']
end

theorem cen_tw {π : Submodule R (GA K N → W)} {φ : R' →+* R} {𝒵 z k f} {ω : R'ˣ} (lev : IsLev p S) (h : HasCen X S π (Prod.map id φ '' 𝒵)) (hz : (z, ω⁻¹.val) ∈ insert 1 𝒵)
    (w : part (wild p K)ᶜ z = 1) (m : Face.tw k R X f ∈ coef S (cong p K N) π) (a) :
    f (a * X.nat (Cx.diag fun _ => z)) = (((eps p .univ R z ^ N) ^ k)⁻¹.val * φ ω) • f a := by
  have : φ ω⁻¹.val • Face.tw k R X f (a * X.nat (Cx.diag fun _ => z)) = Face.tw k R X f a := by
    obtain e | hz := hz
    · obtain ⟨rfl, e'⟩ := Prod.mk_eq_one.1 e
      rw [e', φ.map_one, one_smul, ← Pi.one_def, map_one, map_one, mul_one]
    · simpa only [Prod.map, id, one_mul, part_eq X lev w, map_one, mul_one] using h _ ⟨_, hz, rfl⟩ _ (m.1 a) 1
  change (ω.map φ.toMonoidHom)⁻¹ • eps p .univ R (X.cls _) ^ k • f _ = eps p .univ R (X.cls a) ^ k • f a at this
  change _ = (((eps p .univ R z ^ N) ^ k)⁻¹ * ω.map φ.toMonoidHom) • f a
  rw [smul_smul, ← eq_inv_smul_iff, smul_smul, X.cls.map_mul, cls_nat, det_diag, Fin.prod_const, map_mul, map_pow] at this
  refine this.trans (congrArg (· • f a) (Additive.ofMul.injective ?_))
  simp only [ofMul_mul, ofMul_inv, ofMul_pow]
  module

variable {χ : Kˣ →* R} {c : Ker N N K R} {la : (Af K)ˣ → R} (h : IsZeta X T χ c la) {Ψ : OrdinaryCoefficientSystem N K R W}
include h

theorem coeff_id (k : X.IsOrd T Ψ) : coeff X T c la (.id R) Ψ = X.zeta T c la Ψ := h.coeff_ringHom k (.id R)

theorem chainMap_zeta (le : S ⊆ T) : (Oper.zeta X S T c la).ch = fun C => X.zeta T c la (sy C) := by
  rw [Oper.zeta, ← funext fun C : X.Coef N R S => coeff_id h (isOrd le h.lev C)]
  exact Oper.chainMap_of (fun C => h.isHom _ (isOrd le h.lev C)) fun C C' _ k _ => h.natural _ (isOrd le h.lev C) (isOrd le h.lev C') le k

theorem zeta_push (le : S ⊆ T) (φ : R →+* R') (le' : S' ⊆ S) : (Oper.zeta X S T c la).push φ S' = Oper.zeta X S' T (φ ∘ c ·) (φ ∘ la) :=
  Oper.push_eq φ le' _ fun C C' w k x => by
    have o := isOrd le h.lev C
    have o' := isOrd (le'.trans le) h.lev C'
    simp only [chainMap_zeta h le, chainMap_zeta (h.map φ) (le'.trans le), ← coeff_id h o, ← h.coeff_ringHom o' φ]
    exact h.change (.id R) o o' k x

omit [Module R W] in
theorem lin_zeta [Module R' W] (le : S ⊆ T) (φ : R →+* R') (π : Submodule R' (GA K N → W)) {A} (su : X.IsSupp S A) :
    ((Oper.zeta X S T c la).push φ S).lin π A = X.zeta T (φ ∘ c ·) (φ ∘ la) _ ∧
      ∀ r : R, ((r • Oper.zeta X S T c la).push φ S).lin π A = φ r • X.zeta T (φ ∘ c ·) (φ ∘ la) _ := by
  have e (r : R) (Z : Oper N R X S) : (r • Z).push φ S = φ r • Z.push φ S := by
    rw [Algebra.smul_def, Algebra.smul_def, ← Oper.push_algebraMap φ (le_refl S)]; exact (Oper.pushHom φ le_rfl).map_mul _ _
  exact ⟨by rw [lin_eq _ _ su, zeta_push h le φ le_rfl, chainMap_zeta (h.map φ) le],
    fun r => by rw [lin_eq _ _ su, e, map_smul, zeta_push h le φ le_rfl, chainMap_zeta (h.map φ) le]; rfl⟩

theorem zeta_tw {Ψ' : OrdinaryCoefficientSystem N K R W} (o : X.IsOrd T Ψ) (o' : X.IsOrd T Ψ') {k} (m : Ψ'.IsMap Ψ id id (Face.tw k R X)) :
    X.zeta T c la Ψ ∘ₗ Ψ'.map Ψ id (Face.tw k R X) = Ψ'.map Ψ id (Face.tw k R X) ∘ₗ X.zeta T c (fun x => (eps p .univ R x⁻¹ : R) ^ k * la x) Ψ' := by
  have h' : IsZeta X T χ c _ := { h with cls := twFn_eps X h.lev h.nil h.cls k }
  have cl : IsClassFn T fun x => (eps p .univ R x : R) ^ k := by
    refine ⟨(eps_smooth _ h.nil).comp (·.val ^ k), fun x u => ?_, fun x u k => by rw [map_mul, eps_unit _ _ h.lev.2 k, mul_one]⟩
    rw [map_mul, show eps p .univ R (princ u) = 1 by simpa [eps] using eps_princ (p := p) (R := R) .univ u, mul_one]
  have := h'.twist (.id R) o o' (ξ := (Units.coeHom R).comp (eps p .univ R) ^ k) cl cl (fun _ _ => rfl) m
  rwa [show ((fun x => (eps p .univ R x⁻¹ : R) ^ k * la x) * fun x => (eps p .univ R x : R) ^ k) = la from funext fun x => by
    rw [Pi.mul_apply, mul_right_comm, ← mul_pow, map_inv, Units.inv_mul, one_pow, one_mul], coeff_id h o, coeff_id h' o'] at this
end PatchedKunneth.Bd

variable (X) (n n' : ℕ) [NeZero n] [NeZero n']

open PatchedKunneth.Bd in
theorem Oper.hasBd_zeta (b) : ∃ u : ℤ_[p]ˣ, ∀ (R Z : Type) [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] S T χ
    (c : ∀ N, [NeZero N] → Ker N N K R) (ι : Z → (Af K)ˣ × (Af K)ˣ) (m : Set Z → R), S ⊆ T → Continuous ι →
    (∀ z, part (wild p K)ᶜ (ι z).1 = 1 ∧ part (wild p K)ᶜ (ι z).2 = 1) → Kron.IsDist .univ m → EF.Op.Bd.HasFace X T b χ n n' (fun U => m (ι ⁻¹' U)) c →
    ∀ (ω₁ ω₂ : (Af K)ˣ → Rˣ) (𝒵₁ 𝒵₂ : Set ((Af K)ˣ × R)), (IsLocallyConstant fun z => (ω₁ (ι z).1).val * (ω₂ (ι z).2).val) →
    (∀ z, ((ι z).1, (ω₁ (ι z).1)⁻¹.val) ∈ insert 1 𝒵₁ ∧ ((ι z).2, (ω₂ (ι z).2)⁻¹.val) ∈ insert 1 𝒵₂) →
    ∀ la len (la₁ la₂ : ℕ → (Af K)ˣ → R), (∀ N [NeZero N], IsZeta X T χ (c N) la) → (∀ a, IsTwFn T χ (la₁ a) ∧ IsTwFn T χ (la₂ a)) →
    ∀ r, (∀ x y, (integ m fun z => (ω₁ (ι z).1).val * (ω₂ (ι z).2).val * la (x / (ι z).1 ^ n * (y / (ι z).2 ^ n'))) = r * ∑ a ∈ .range len, la₁ a x * la₂ a y) →
    (Oper.zeta X S T (c (n + n')) la).HasBd b 𝒵₁ 𝒵₂ len (fun a => (u.val • r) • Oper.zeta X S T (c n) (la₁ a)) fun a => Oper.zeta X S T (c n') (la₂ a) := by
  obtain ⟨u, B⟩ := EF.Op.Bd.boundary_smul n n' X b
  refine ⟨u, fun R Z _ _ _ _ _ S T χ c ι m le ct w ds fa ω₁ ω₂ 𝒵₁ 𝒵₂ lc mem la len la₁ la₂ ze cl r sum => ?_⟩
  rintro A W W₁ W₂ _ _ _ _ _ _ _ _ φ π σ μ π₀ π₁ π₂ _ st pr rfl t c₁ c₂ e i F hF
  have lev := (ze n).lev
  have z₁ (a) : IsZeta X T χ (c n) (la₁ a) := { ze n with cls := (cl a).1 }
  have z₂ (a) : IsZeta X T χ (c n') (la₂ a) := { ze n' with cls := (cl a).2 }
  replace B := B A W W₁ W₂ π σ μ π₁ π₂ S T st pr lev le _ (fun N _ => (φ ∘ c N ·)) _ (fun z => ((eps p .univ A z.1 ^ n) ^ n')⁻¹.val * φ (ω₁ z.1 * ω₂ z.2))
    (fun N _ => ((ze N).map φ).ker) (fa.map lev (ze n).nil (fun N _ => (ze N).ker) φ)
    ⟨Z, inferInstance, inferInstance, inferInstance, ι, _, ct, w, ds.map φ.toAddMonoidHom, rfl,
      ((eps_smooth .univ st.nil).comp_continuous ct.fst).comp₂ lc fun (a : Aˣ) b => ((a ^ n) ^ n')⁻¹.val * φ b, fun z => Subtype.forall'.2 fun f a => by
        obtain ⟨e, he⟩ := pr
        obtain ⟨f, rfl⟩ := e.surjective f
        induction f with
        | zero => simp
        | add f g h k => simp only [map_add, Submodule.coe_add, Pi.add_apply, smul_add, h, k]
        | tmul f g =>
          simp only [he, EF.Op.Bd.cen, Face.box_apply, Prod.fst_mul, Prod.snd_mul, cen_tw st.lev c₁ (mem z).1 (w z).1 (t.1 f.2),
            cen_tw (k := 0) (f := g.1) st.lev c₂ (mem z).2 (w z).2 (by convert g.2 using 1; ext; simp [Side.twist]),
            pow_zero, inv_one, Units.val_one, one_mul, map_smul, LinearMap.smul_apply, smul_smul, φ.map_mul]
          exact congrArg (· • _) (by ring)⟩
    (Fin len) (φ ∘ la) (fun a x => (eps p .univ A x⁻¹ : A) ^ n' * (φ ∘ la₁ a) x) (φ ∘ la₂ ·) ((ze n).map φ).cls
    (fun a => ⟨twFn_eps X lev st.nil ((z₁ a).map φ).cls n', ((z₂ a).map φ).cls⟩) (φ r) (fun x y => by
      have s := isSchwartz_of_isLocallyConstant_compact (lc.mul ((ze n).cls.1.comp_continuous (f := fun z => x / (ι z).1 ^ n * (y / (ι z).2 ^ n')) (by fun_prop)))
      refine .trans (congrArg (integ fun U => φ (m U)) (funext fun z => ?_)) ((integ_mapₛₗ ds s ((eps p .univ A x⁻¹ : A) ^ n' • φ.toSemilinearMap)).trans ?_)
      · have : ((eps p .univ A (ι z).1 ^ n) ^ n')⁻¹ * eps p .univ A (x / (ι z).1 ^ n)⁻¹ ^ n' = eps p .univ A x⁻¹ ^ n' := by
          rw [inv_div, div_eq_mul_inv, map_mul, map_pow, mul_pow, inv_mul_cancel_left]
        exact (mul_mul_mul_comm ..).trans (congrArg₂ (· * ·) (congrArg Units.val this) (φ.map_mul _ _).symm)
      · refine (congrArg ((eps p .univ A x⁻¹ : A) ^ n' * φ ·) (sum x y)).trans ?_
        simp only [φ.map_mul, map_sum, Finset.mul_sum, Finset.sum_range, Function.comp_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    (φ (u.val • r)) (by rw [Algebra.smul_def, Algebra.smul_def, φ.map_mul, EndMap.map_padic st.nil])
  have su (E) : X.IsSupp S (X.allow S (Face.types n n' E)) := X.isSupp_allow st.lev
  have s₀ : X.IsSupp S ∅ := fun _ => False.elim
  rw [(lin_zeta (ze _) le φ π (su _)).1] at hF
  obtain rfl : F = X.zeta T (φ ∘ c _ ·) (φ ∘ la) _ := cancel <| hF.trans <| by
    have o : X.IsOrd T (Face.ends X S π {b}) := (Side.IsPair.rel π _ _ (su _) (su _)).mono le lev.finite isLv_congruence_group
    have o' : X.IsOrd T (Face.high X S π {b}) := isOrd le lev ⟨W, π, _, su _⟩
    have e : locOp S (fun f : GA K (n + n') → W => f 1) = id := by ext; simp [locOp]
    have := ((ze _).map φ).natural (.id A) o o' le (e ▸ isMap_in π {b})
    rwa [e, coeff_id ((ze _).map φ) o, coeff_id ((ze _).map φ) o'] at this
  simp only [fun a => (lin_zeta (z₁ a) le φ π₀ s₀).2, fun a => (lin_zeta (z₂ a) le φ π₂ s₀).1]
  have tw (a) := zeta_tw (Ψ := Face.low X S π₀) (Ψ' := Face.low X S π₁) (k := n') ((z₁ a).map φ) (isOrd le lev ⟨W₁, π₀, ∅, s₀⟩) (isOrd le lev ⟨W₁, π₁, ∅, s₀⟩)
    (Face.isMap_tw st.isClassFn_tw fun _ m => t.1 m)
  refine htpy_conj (Face.isEquiv_tw (π₂ := π₂) st.isClassFn_tw t).1 B ?_
  rw [Finset.sum_range]
  exact sum_conj _ _ _ _ _ fun a : Fin len => tw a

end ArtinAllFields.EF.Sh
