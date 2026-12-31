import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.GradedSplitting
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.TateIntegral
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  {X : Side p K} {S T : Set (Pl K)} {φ : R →+* R'} {la : (Af K)ˣ → R}

theorem nil_map (nil : IsNilpotent (p : R)) (φ : R →+* R') : IsNilpotent (p : R') := by simpa using nil.map φ

theorem alg_map (nil : IsNilpotent (p : R)) (φ : R →+* R') (x) : φ (algebraMap ℤ_[p] R x) = algebraMap _ _ x := by
  obtain ⟨k, z⟩ := nil_map nil φ
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k x)
  rw [sub_eq_iff_eq_add.1 e]
  simp [z]

theorem eps_map (nil : IsNilpotent (p : R)) (φ : R →+* R') (T : Set (Pl K)) (x) : φ (eps p T R x) = eps p T R' x := alg_map nil φ _

theorem eps_one (X : Side p K) (ch : (p : R) = 0) (T : Set (Pl K)) (x) : eps p T R x = 1 := by
  obtain ⟨ζ, h⟩ := X.mu
  simpa [ch, sub_eq_zero] using X.dvd_eps (R := R) T (m := 1) (fun v _ => ⟨algebraMap K _ ζ, by rw [pow_one]; exact h.map_of_injective (RingHom.injective _)⟩) x

theorem exists_isKroneckerKernelImage (κ : X.KroneckerData R) (nil : IsNilpotent (p : R)) (φ : R →+* R') : ∃ κ', IsKroneckerKernelImage φ κ κ' := exists_kernel_eq_map κ ⟨φ, alg_map nil φ⟩

section
variable {Y Y' Y'' : Type} {a : (Af K)ˣ → Y} {b : (Af K)ˣ → Y'}

theorem cls_const (y : Y) : IsClassFn S fun _ => y := ⟨.const y, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem cls_map₂ (h : IsClassFn S a) (k : IsClassFn S b) (F : Y → Y' → Y'') : IsClassFn S fun x => F (a x) (b x) :=
  ⟨h.smooth.comp₂ k.smooth F, fun x u => by rw [h.princ, k.princ], fun x u m => by rw [h.unram x u m, k.unram x u m]⟩

theorem cls_map (h : IsClassFn S a) (F : Y → Y') : IsClassFn S fun x => F (a x) := cls_map₂ h h fun _ => F

theorem cls_shift (h : IsClassFn S a) (g : (Af K)ˣ) : IsClassFn S fun x => a (g * x) :=
  ⟨h.smooth.comp_continuous (continuous_const_mul g), fun x u => by rw [← mul_assoc, h.princ], fun x u m => by rw [← mul_assoc, h.unram _ u m]⟩

theorem cls_mono (h : IsClassFn S a) (le : S ⊆ T) : IsClassFn T a := ⟨h.smooth, h.princ, fun x u m => by
  rw [← h.unram x (part Tᶜ u) fun v _ => by rw [Lc.valuation_part]; split_ifs with k; exacts [m v k, rfl], part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 le)]⟩

theorem cls_eps (X : Side p K) (lev : IsLev p S) (nil : IsNilpotent (p : R)) : IsClassFn S (eps p (.univ : Set (Pl K)) R) := by
  have := X.totallyComplex
  refine ⟨eps_smooth _ nil, fun x u => ?_, fun x u k => by rw [map_mul, eps_unit _ _ lev.wild k, mul_one]⟩
  simpa [eps, Lc.part_empty] using eps_princ (p := p) (R := R) .univ u

theorem cls_decomp (X : Side p K) (fin : S.Finite) (h : IsClassFn S la) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → (Af K)ˣ → R) (g : ι → (Af K)ˣ),
    (∀ i, IsClassFn S (e i)) ∧ ∀ x y, la (x * y) = ∑ i, e i x * la (g i * y) := by
  obtain ⟨O, o, inv⟩ : ∃ O : Subgroup (Af K)ˣ, IsOpen (O : Set (Af K)ˣ) ∧ ∀ u ∈ O, ∀ x, la (x * u) = la x :=
    let ⟨_, k⟩ := (RankOneMeasure.eventually_inv X fin h).exists; ⟨_, RankOneMeasure.isOpen_lvl fin, k⟩
  let sh (x y : (Af K)ˣ) := la (x * y)
  have eq {u} (k : ∀ x, la (x * u) = la x) (x) : sh (x * u) = sh x := funext fun y => (congrArg la (mul_right_comm x u y)).trans (k _)
  have cl : IsClassFn S sh := ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ⟨_, o.preimage (continuous_const_mul x⁻¹), by simp,
    fun y m => by simpa using eq (inv _ m) x⟩, fun x u => eq (h.princ · u) x, fun x u m => eq (h.unram · u m) x⟩
  obtain ⟨F, hF⟩ := X.finite_classes (U := O.comap (X.cls (N := 1))) (o.preimage (Lc.continuous_cls X))
  have : Fintype (Set.range sh) := Set.Finite.fintype <| (F.finite_toSet.image fun a => sh (X.cls a)).subset <| Set.range_subset_iff.2 fun x => by
    obtain ⟨γ, u, m, k⟩ := hF (X.nat (Cx.diag fun _ => x))
    refine ⟨_, k, ?_⟩
    beta_reduce
    rw [map_mul, eq (inv _ m), map_mul, mul_comm, X.cls_emb, cl.princ, Lc.cls_nat, Lc.det_diag, Fin.prod_univ_one]
  refine ⟨_, this, fun i x => if i.1 = sh x then 1 else 0, Set.rangeSplitting sh, fun i => cls_map cl fun y => if i.1 = y then 1 else 0, fun x y => ?_⟩
  beta_reduce
  rw [Fintype.sum_eq_single (⟨_, x, rfl⟩ : Set.range sh) fun i ne => by rw [if_neg fun e => ne (Subtype.ext e), zero_mul], if_pos rfl, one_mul]
  exact (congrFun (Set.apply_rangeSplitting sh ⟨_, x, rfl⟩) y).symm

variable {M : Type} [AddCommGroup M] [Module R M] {F : ((Af K)ˣ → R) → M}
variable (S F) in
def Lin : Prop := ∀ a b, IsClassFn S a → IsClassFn S b → ∀ c : R, F (c • a + b) = c • F a + F b

theorem Lin.sum (h : Lin S F) {ι : Type} (s : Finset ι) (c : ι → R) {a : ι → (Af K)ˣ → R} (k : ∀ i, IsClassFn S (a i)) :
    F (fun x => ∑ i ∈ s, c i * a i x) = ∑ i ∈ s, c i • F (a i) := by
  refine And.right (a := IsClassFn S fun x => ∑ i ∈ s, c i * a i x) ?_
  induction s using Finset.cons_induction with
  | empty => exact ⟨cls_const 0, show F 0 = 0 by simpa using h 0 0 (cls_const 0) (cls_const 0) 1⟩
  | cons i s _ ih => simp only [Finset.sum_cons, ← ih.2]; exact ⟨cls_map₂ (k i) ih.1 (c i * · + ·), h _ _ (k i) ih.1 (c i)⟩

theorem Lin.smul (h : Lin S F) (c : R) (k : IsClassFn S la) : F (fun x => c * la x) = c • F la := by
  simpa using h.sum {()} (fun _ => c) fun _ => k

theorem lin_one (κ : X.KroneckerData R) (lev : IsLev p S) (nil : IsNilpotent (p : R)) : Lin S (zetaOne κ S) := fun _ _ a b => zetaOne_lin κ lev nil a b
end

variable {N : ℕ} {W W' : Type} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] {Ψ Ψ₁ Ψ₂ : OrdinaryCoefficientSystem N K R W} {Ψ' Ψ₁' : OrdinaryCoefficientSystem N K R' W'}
  {c : Ker N N K R} {w : W →ₛₗ[φ] W'} {v : Pl K}

variable (X S Ψ) in
structure Ord : Prop where
  pos : NeZero N
  lev : IsLev p S
  nil : IsNilpotent (p : R)
  ord : X.IsOrd S Ψ

namespace Ord
variable (h : Ord X S Ψ) (κ : X.KroneckerData R)
include h

theorem valid : Ψ.Valid :=
  have k {Ψ₁ Ψ₂ : OrdinaryCoefficientSystem N K R W} {U} (k : X.IsPair S U U Ψ₁ Ψ₂) : Ψ₁.Valid := by cases k; exacts [X.valid_sys, X.valid_rel]
  k h.ord

theorem dg : IsDifferentialGraded R Ψ.Ch := h.valid.isDifferentialGraded₂

theorem isMap_hecke (hv : v ∉ S) (i) : Ψ.IsMap Ψ id id (heckeP v i) :=
  have k {Ψ₁ Ψ₂ : OrdinaryCoefficientSystem N K R W} (k : X.IsPair S (cong p K N) (cong p K N) Ψ₁ Ψ₂) : Ψ₁.IsMap Ψ₂ id id (heckeP v i) := by
    cases k; exacts [X.isMap_hecke h.lev hv ‹_› i, HeckeOperators.isMap_rel X h.lev hv ‹_› ‹_› i]
  k h.ord

theorem hom_hecke (hv : v ∉ S) (i) : IsHom 0 (hecke v i Ψ) := (h.isMap_hecke hv i).isHom h.valid h.valid

theorem mono (lev : IsLev p T) (le : S ⊆ T) : Ord X T Ψ := have := h.pos; ⟨h.pos, lev, h.nil, h.ord.mono le lev.finite isLv_congruence_group⟩

theorem std (cl : IsClassFn S la) : X.IsStdZ S (kernel κ N N) la := have := h.pos; Side.isStdZ h.lev h.nil (isKernel κ N N) cl

theorem hom (cl : IsClassFn S la) : IsHom 0 (X.zeta S (kernel κ N N) la Ψ) := have := h.pos; (h.std κ cl).isHom h.ord

theorem lin (x) : Lin S fun la => X.zeta S (kernel κ N N) la Ψ x := fun _ _ a b r =>
  have := h.pos; LinearMap.congr_fun ((h.std κ a).linear (h.std κ b) h.ord r).1 x
end Ord

variable (X S) in
structure Comm (f : Ψ.Ch →ₗ[R] Ψ₁.Ch) : Prop where
  hom : IsHom 0 f
  zeta : ∀ {T c la}, X.IsStdZ T c la → S ⊆ T → ∀ x, f (X.zeta T c la Ψ x) = X.zeta T c la Ψ₁ (f x)
  hecke : ∀ {v}, v ∉ S → ∀ i x, f (hecke v i Ψ x) = hecke v i Ψ₁ (f x)

theorem comm_inc (h : Ord X S Ψ) (k : Ord X S Ψ₁) (m : Ψ.IsMap Ψ₁ id id id) : Comm X S (inc Ψ Ψ₁) where
  hom := m.isHom h.valid k.valid
  zeta z le x := by
    have := h.pos
    have e : locOp S (fun f : GA K N → W => f 1) = id := by funext f x; simp [locOp]
    have := z.natural (h.mono z.lev le).ord (k.mono z.lev le).ord le (φ := fun f => f 1) (by rwa [e]) (by rwa [e])
    rw [e] at this
    exact (LinearMap.congr_fun this x).symm
  hecke {v} hv i := LinearMap.congr_fun (f := inc Ψ Ψ₁ ∘ₗ hecke v i Ψ) (g := hecke v i Ψ₁ ∘ₗ inc Ψ Ψ₁) <| Sys.hom_ext fun s ne f a => by
    simp only [LinearMap.comp_apply, Cx.hecke, inc]
    rw [m.map_of a, (h.isMap_hecke hv i).map_of a, m.map_of ((h.isMap_hecke hv i).sub s ne f a), (k.isMap_hecke hv i).map_of (m.sub s ne f a)]; rfl

theorem Comm.of_surj {a : Ψ.Ch →ₗ[R] Ψ₁.Ch} {b : Ψ.Ch →ₗ[R] Ψ₂.Ch} {f : Ψ₁.Ch →ₗ[R] Ψ₂.Ch} (ha : Comm X S a) (hb : Comm X S b) (su : Function.Surjective a)
    (hf : IsHom 0 f) (e : ∀ x, f (a x) = b x) : Comm X S f :=
  ⟨hf, fun z le => su.forall.2 fun x => by rw [← ha.zeta z le, e, e, hb.zeta z le], fun hv i => su.forall.2 fun x => by rw [← ha.hecke hv, e, e, hb.hecke hv]⟩

variable (X S w Ψ Ψ') in
structure Chg : Prop extends IsChange w Ψ Ψ' where
  src : Ord X S Ψ
  tgt : Ord X S Ψ'

namespace Chg
variable (h : Chg X S Ψ Ψ' w)
include h

theorem hom : IsHom 0 (change w Ψ Ψ') := h.isHom h.src.valid h.tgt.valid

theorem zeta' (z : X.IsStdZ T c la) (le : S ⊆ T) (x) :
    X.zeta T (fun s U => φ (c s U)) (fun x => φ (la x)) Ψ' (change w Ψ Ψ' x) = change w Ψ Ψ' (X.zeta T c la Ψ x) := by
  have := h.src.pos
  have := z.change (h.src.mono z.lev le).ord (h.tgt.mono z.lev le).ord h.1 h.1 x
  rw [show φ ∘ (stdTest : Mat K N N → R) = stdTest from funext fun y => by simp only [Function.comp, stdTest, apply_ite φ, map_one, map_zero]] at this
  exact this

theorem zeta {κ : X.KroneckerData R} {κ'} (e : IsKroneckerKernelImage φ κ κ') (lev : IsLev p T) (le : S ⊆ T) (cl : IsClassFn T la) (x) :
    X.zeta T (kernel κ' N N) (fun x => φ (la x)) Ψ' (change w Ψ Ψ' x) = change w Ψ Ψ' (X.zeta T (kernel κ N N) la Ψ x) := by
  rw [funext₂ (e N N)]; exact h.zeta' ((h.src.mono lev le).std κ cl) le x

theorem map (k : Chg X S Ψ₁ Ψ₁' w) {a a'} (m : Ψ.IsMap Ψ₁ id id a) (m' : Ψ'.IsMap Ψ₁' id id a') (e : ∀ f, a' (w ∘ f) = w ∘ a f) (x) :
    Ψ'.map Ψ₁' id a' (change w Ψ Ψ' x) = change w Ψ₁ Ψ₁' (Ψ.map Ψ₁ id a x) := by
  induction x using Sys.Ch.ind' with
  | zero => simp only [map_zero]
  | add _ _ a b => simp only [map_add, a, b]
  | of s ne f a => rw [h.of a, m.map_of a, m'.map_of (h.sub s f a), k.of (m.sub s ne f a), e]

theorem hecke (hv : v ∉ S) (i x) : Cx.hecke v i Ψ' (change w Ψ Ψ' x) = change w Ψ Ψ' (Cx.hecke v i Ψ x) :=
  h.map h (h.src.isMap_hecke hv i) (h.tgt.isMap_hecke hv i) (fun f => funext fun a => by
    simp only [heckeP, Pi.smul_apply, Function.comp_apply, HeckeOperators.heckeT_out, map_zsmul, map_sum]) x

theorem comp {R'' W'' : Type} [CommRing R''] [AddCommGroup W''] [Module R'' W''] {φ' : R' →+* R''} {φ'' : R →+* R''} {w' : W' →ₛₗ[φ'] W''} {w'' : W →ₛₗ[φ''] W''}
    {Ψ'' : OrdinaryCoefficientSystem N K R'' W''} (k : Chg X S Ψ' Ψ'' w') (l : Chg X S Ψ Ψ'' w'') (e : ∀ x, w' (w x) = w'' x) (x) :
    change w' Ψ' Ψ'' (change w Ψ Ψ' x) = change w'' Ψ Ψ'' x := by
  induction x using Sys.Ch.ind with
  | add _ _ a b => simp only [map_add, a, b]
  | of s f a => rw [h.of a, l.of a, k.of (h.sub s f a)]; simp only [Function.comp_def, e]
end Chg

end ArtinAllFields.Zeta.FrameConstruction
