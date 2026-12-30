import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.CyclicModule
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open CategoryTheory _root_.ArtinAllFields.Cx Function
open Sh (Oper functionChainComplex)
open Sh.OperatorProjectors (hAlg)
open MC.MainConjecturePropagation MC.MainConjecturePropagation.KatzOperator
open ArtinAllFields.Zeta (zetaOne)
variable {p N : ℕ} [Fact p.Prime] {K R M M' ι : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

def cf (w : R) : ℕ → R | 0 => 1 | 1 => -w | _ + 2 => 0

theorem map_coeff_one_sub_mul_X {A : Type} [CommRing A] (f : R →+* A) (w) : ∀ k, f (cf w k) = cf (f w) k | 0 => f.map_one | 1 => f.map_neg w | _ + 2 => f.map_zero

section
variable {S : Set ι} {I : Ideal R} {𝓞 : Type*} [Ring 𝓞] [Algebra R 𝓞]

theorem form_aux {Y : ArtinAllFields.OperatorCalculus.Cx R} (top : Y.d 0 (0 + 1) = 0) {U U' : ι → (Y ⟶ Y)} (hU : ∀ v ∉ S, U v = U' v) {w : ι → R} {P : (Y.X 0 →ₗ[R] R ⧸ I) → Prop}
    (h : ∃ m : Y.X 0 →ₗ[R] R ⧸ I, (∀ y, m (CyclicPatchedModules.dif Y (0 - 1) 0 y) = 0) ∧ (∃ y, m y = 1) ∧ (∀ v ∉ S, ∀ y, m ((U' v).f 0 y) = w v • m y) ∧ P m) :
    ∃ m : Y.homology 0 →ₗ[R] R ⧸ I, (∃ z, m z = 1) ∧ ∀ v ∉ S, ∀ z, m (hAlg 0 Y (U v) z) = w v • m z := by
  obtain ⟨m, md, ⟨y, one⟩, mh, -⟩ := h
  obtain ⟨π, sj, -, nat, lift⟩ := exists_top (M := R ⧸ I) Y top
  obtain ⟨m', e⟩ := lift m md
  exact ⟨m', ⟨_, (e y).trans one⟩, fun v h => sj.forall.2 fun y => (congrArg m' (nat (U v) y)).trans (by rw [e, e, hU v h, mh v h])⟩

def IsPair (S : Set ι) (f : 𝓞 →ₐ[R] Module.End R M) (t : ι → ℕ → 𝓞) (w : ι → Rˣ) (m : M →ₗ[R] R ⧸ I) (z : M) : Prop := m z = 1 ∧ ∀ v ∉ S, ∀ k Z,
  m (f (Z * t v k) z) = cf (w v).1 k • m (f Z z) ∧ m (f (t v k * Z) z) = cf (w v).1 k • m (f Z z)

theorem pair_aux (f : 𝓞 →ₐ[R] Module.End R M) (t : ι → ℕ → 𝓞) {w e} (c : IsCut S (fun v => f (t v 1)) w e) (zero : ∀ v ∉ S, t v 0 = 1) (big : ∀ v ∉ S, ∀ k, t v (k + 2) = 0)
    (h : ∃ m : M →ₗ[R] R ⧸ I, (∃ z, m z = 1) ∧ ∀ v ∉ S, ∀ z, m (f (t v 1) z) = -(w v).1 • m z) : ∃ (m : M →ₗ[R] R ⧸ I) (z : M), IsPair S f t w m z := by
  obtain ⟨m, ⟨z, one⟩, h⟩ := h
  refine ⟨m, e z, (c.form I m h z).trans one, fun v n k Z => ?_⟩
  have a : f (t v 1) (e z) = -(w v).1 • e z := LinearMap.congr_fun (c.hecke v n) z
  obtain _ | _ | k := k <;> simp [cf, zero v n, big v n, h v n, a]

def OnEig (S : Set ι) (t : ι → Module.End R M) (Z : Module.End R M) (c : R) : Prop := ∀ z, (∀ v ∉ S, ∃ w : Rˣ, IsNilpotent (w.1 - 1) ∧ t v z = -w.1 • z) → Z z = c • z

theorem OnEig.of_gen {t : ι → Module.End R M} {Z : Module.End R M} {c : R} (h : ∀ z, (∀ v ∉ S, z ∈ (t v).maxGenEigenspace (-1)) → Z z = c • z) : OnEig S t Z c :=
  fun z k => h z fun v n => by
    obtain ⟨w, nil, e⟩ := k v n
    obtain ⟨j, o⟩ := nil.neg
    refine (Module.End.mem_maxGenEigenspace ..).2 ⟨j, ?_⟩
    have pw (f : Module.End R M) (a : R) (e : f z = a • z) (j : ℕ) : (f ^ j) z = a ^ j • z := by
      induction j with
      | zero => simp
      | succ j h => rw [pow_succ, Module.End.mul_apply, e, map_smul, h, smul_smul, pow_succ']
    rw [pw _ (-(w.1 - 1)) _ j, o, zero_smul]
    rw [LinearMap.sub_apply, e, LinearMap.smul_apply, Module.End.one_apply]; module

theorem inv_sub_mem {a b : Rˣ} (h : a.1 - b.1 ∈ I) : a⁻¹.1 - b⁻¹.1 ∈ I :=
  Ideal.mem_of_dvd _ ⟨-(a⁻¹.1 * b⁻¹.1), by linear_combination b⁻¹.1 * a.mul_inv - a⁻¹.1 * b.mul_inv⟩ h

theorem OnEig.flip (f : 𝓞 →ₐ[R] Module.End R M) (f' : 𝓞 →ₐ[R] Module.End R M') (t : ι → 𝓞) (d : 𝓞 → 𝓞) {Z c} (h : OnEig S (fun v => f' (t v)) (f' Z) c)
    (e : Sh.OperatorProjectors.Eqv (fun Z => f (d Z)) fun Z => f' Z) (inv : ∀ v ∉ S, d (t v) * t v = 1) : OnEig S (fun v => f (t v)) (f (d Z)) c := fun z k => by
  obtain ⟨e, he⟩ := e
  dsimp only at he k
  refine e.injective ((he _ _).trans ((h _ fun v n => ?_).trans (e.map_smul _ _).symm))
  obtain ⟨w, nil, k⟩ := k v n
  refine ⟨w⁻¹, inv_sub_mem (I := nilradical R) (b := 1) nil, ?_⟩
  simpa [k, he, smul_smul] using congr(-w⁻¹.1 • e (f $(inv v n) z))
end

variable {X : Side p K} {S T : Set (Pl K)} {χ ψ : (Af K)ˣ →* Rˣ} {δ δ' : Fin 1 → (Af K)ˣ →* Rˣ} {Z : Oper 1 R X S} {c : R}

theorem null_symm {Z Z' : Oper N R X S} (h : (Z - Z').Null) : (Z' - Z).Null :=
  have e {H : Type 1} [Ring H] (a b : H) : -1 * (a - b) * 1 = b - a := by simp
  e Z Z' ▸ h.sandwich _ _

variable [Algebra ℤ_[p] R]

theorem exists_pair (g : IsGlob p S (δ 0) ψ) (κ : X.KroneckerData R) {e} (c : IsCut S (fun v => act X S δ (Oper.hecke X S v 1)) (fun v => ψ (unif v)) e) :
    ∃ (m : StageHomologyZero X S δ →ₗ[R] R ⧸ RankOneIdeal S (δ 0)) (z : StageHomologyZero X S δ), IsPair S (act X S δ) (Oper.hecke X S) (fun v => ψ (unif v)) m z :=
  pair_aux (act X S δ) (Oper.hecke X S) c (fun _ => MC.OperatorDuality.hecke_zero g.ok.lev) (fun _ h _ => MC.OperatorDuality.hecke_big g.ok.lev h (by omega))
    (form_aux (last X S δ) (U := fun v => (Oper.hecke X S v 1).on (X.principalSeriesAt R S δ) ∅) (fun _ hv => Sh.StageRingComparison.hecke_on δ g.ok.lev (Lw.supp_empty X) hv 1)
      (g.hasMass_zeta κ rfl le_rfl g.ok.lev (Pat.cls_const 1)))

variable (δ Z c) in
def Scal : Prop := OnEig S (fun v => act X S δ (Oper.hecke X S v 1)) (act X S δ Z) c

theorem Scal.of_gen (h : ∀ z, (∀ v ∉ S, z ∈ (H₀ ((Oper.hecke X S v 1).on (X.principalSeriesAt R S δ) ∅)).maxGenEigenspace (-1)) → H₀ (Z.on (X.principalSeriesAt R S δ) ∅) z = c • z) :
    Scal δ Z c := OnEig.of_gen h

theorem Scal.flip (h : Scal δ' Z c) (lev : IsLev p S) (nil : IsNilpotent (p : R)) (e : ∀ k, δ' k = (δ k.rev)⁻¹) : Scal δ Z.flip c :=
  (MC.OperatorDuality.exists_iso (X := X) lev nil e).elim fun f k => OnEig.flip (act X S δ) (act X S δ') (Oper.hecke X S · 1) (·.flip) h
    (Sh.OperatorProjectors.eqv_homologyMap_of_homotopyEquivalence 0 ⟨.ofIso f, rfl⟩ k) fun v n => (Sh.Oper.flip_hecke lev nil v le_rfl).trans (MC.OperatorDuality.hecke_zero lev n)

theorem glob_inv (g : IsGlob p S χ ψ) : IsGlob p S χ⁻¹ ψ⁻¹ := by
  refine ⟨⟨g.ok.lev, g.ok.nil, fun k => (g.ok.3 k).comp (·⁻¹)⟩, g.pic, Pat.cls_comp g.cls (·⁻¹), fun x => inv_sub_mem (I := nilradical R) (b := 1) (g.nil x),
    fun x => inv_sub_mem (Ideal.span_le.2 ?_ (g.eq x))⟩
  rintro _ ⟨u, h, rfl⟩
  exact inv_sub_mem (a := (χ (part S (princ u)))⁻¹) (b := 1) (Ideal.subset_span ⟨u, h, rfl⟩)

theorem scal_zeta (g : IsGlob p S (δ 0) ψ) (κ : X.KroneckerData R) {k} (e : Zeta.kernel κ 1 1 = k) {la} (le : S ⊆ T) (lev : IsLev p T) (cl : IsClassFn T la) :
    ∃ c, IsNilpotent (c - zetaOne κ T la) ∧ Scal δ (Oper.zeta X S T k la) c := by
  refine ⟨_, (Ideal.Quotient.eq (I := nilradical R)).1 ?_, .of_gen ((g.hasMass_zeta κ e le lev cl).onZero g fun v =>
    null_symm (Sh.Oper.hecke_zeta_le (Side.isStdZ lev g.ok.nil (e ▸ Zeta.isKernel κ 1 1) cl) g.ok.lev le v 1))⟩
  obtain ⟨κ', h⟩ := Zeta.exists_kernel_eq_map κ (Ideal.Quotient.mkₐ ℤ_[p] (nilradical R))
  refine (Zeta.zetaOne_map κ lev g.ok.nil _ (h 1 1) (Pat.cls_comp₂ cl (Pat.RankOne₂.cls_mono g.cls le) fun a b => a * b.1)).symm.trans
    ((congrArg _ (funext fun x => ?_)).trans (Zeta.zetaOne_map κ lev g.ok.nil _ (h 1 1) cl))
  simp only [Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, RingHom.map_mul, (Ideal.Quotient.eq (I := nilradical R)).2 (g.nil x), RingHom.map_one, mul_one]

theorem scal_flip_zeta (g : IsGlob p S (δ 0) ψ) (κ : X.KroneckerData R) {k} (e : Zeta.kernel κ 1 1 = k) {la} (le : S ⊆ T) (lev : IsLev p T) (cl : IsClassFn T la) :
    ∃ c, IsNilpotent (c - zetaOne κ T la) ∧ Scal δ (Oper.zeta X S T k la).flip c :=
  (scal_zeta (δ := fun _ => (δ 0)⁻¹) (glob_inv g) κ e le lev cl).imp fun _ h => ⟨h.1, h.2.flip g.ok.lev g.ok.nil fun k => by rw [Subsingleton.elim k.rev 0]⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
