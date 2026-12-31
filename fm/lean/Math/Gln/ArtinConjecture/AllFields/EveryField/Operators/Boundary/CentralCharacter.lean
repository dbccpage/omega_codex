import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Kernel
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Zeta
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx Lc
open Kron (IsDist)
variable {p N M n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K A R W W₁ W₂ Z : Type} [Field K] [NumberField K] [CommRing A] [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup W] [Module R W] [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] [TopologicalSpace Z] (X : Side p K) {S S' : Set (Pl K)}

variable (S') in
def HasBdry (b : Bool) (π₁ : Submodule R (GA K n → W₁)) (π₂ : Submodule R (GA K n' → W₂)) (c : ∀ N, [NeZero N] → Ker N N K R) (la : (Af K)ˣ → R) (r : R) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module R W] π σ (μ : W₁ →ₗ[R] W₂ →ₗ[R] W) S, IsStep X S π σ → IsProd p S σ μ π₁ π₂ → S ⊆ S' →
    Htpy R (-(deg K * (n * n') : ℕ)) (Sh.Face.endMap X S b π σ μ π₁ π₂ {b} ∘ X.zeta S' (c _) la _)
      (⇑(r • TensorProduct.map (X.zeta S' (c n) (fun x => (eps p .univ R x⁻¹ : R) ^ n' * la x) (Sh.Face.low X S π₁)) (X.zeta S' (c n') la (Sh.Face.low X S π₂))) ∘
        Sh.Face.endMap X S b π σ μ π₁ π₂ {b})

structure Acts (ι : Z → (Af K)ˣ) (π : Submodule R (GA K N → W)) (ω : (Af K)ˣ →* Rˣ) : Prop where
  smooth : IsLocallyConstant (ω ∘ ι)
  eq : ∀ z, ∀ f ∈ π, f (X.nat (Cx.diag fun _ => ι z)) = (ω (ι z)).val • f 1

variable (p) in
def cenChar (N j : ℕ) (la ω : (Af K)ˣ →* Rˣ) : (Af K)ˣ →* Rˣ := ω * (eps p .univ R ^ j / la) ^ N

include X in
theorem smooth_cenChar (nil : IsNilpotent (p : R)) (N j) {ι : Z → (Af K)ˣ} (c : Continuous ι) {la ω : (Af K)ˣ →* Rˣ} (hl : IsLocallyConstant la)
    (h : IsLocallyConstant (ω ∘ ι)) : IsLocallyConstant (cenChar p N j la ω ∘ ι) :=
  h.mul (((eps_smooth .univ nil).comp₂ hl fun a b => (a ^ j / b) ^ N).comp_continuous c)

namespace CentralCharacter₄
theorem part_eq (lev : IsLev p S) {z : (Af K)ˣ} (h : part (wild p K)ᶜ z = 1) : part S (X.nat (Cx.diag fun _ : Fin N => z)) = X.nat (Cx.diag fun _ => z) := by
  have : part S z = z := by rw [← part_mul_compl (wild p K) z, h, mul_one, part_part, Set.inter_eq_right.2 lev.2]
  rw [← X.nat_part, part_diag, this]

theorem part_prod {ι : Type} [Fintype ι] (x : ι → (Af K)ˣ) (h : ∀ i, ∀ w ∉ S, ev w (x i).val = 1) : part Sᶜ (∏ i, x i) = 1 := idele_ext fun w => by
  rw [evalUnits_part, map_one, map_prod]
  split_ifs with m; exacts [Finset.prod_eq_one fun i _ => Units.ext (h i w m), rfl]

theorem isSchwartz_of_isLocallyConstant_compact [CompactSpace Z] {f : Z → W} (h : IsLocallyConstant f) : IsSch .univ f := ⟨h, .of_compactSpace _, by simp⟩

theorem smooth_pair {P : Type} {f g : (P → Z) → Rˣ} (h : IsLocallyConstant f) (k : IsLocallyConstant g) :
    IsLocallyConstant fun z : P → Z × Z => (f (Prod.fst ∘ z)).val * (g (Prod.snd ∘ z)).val :=
  (h.comp_continuous (Pi.continuous_postcomp continuous_fst)).comp₂ (k.comp_continuous (Pi.continuous_postcomp continuous_snd)) (·.val * ·.val)

theorem integ_mass (r : R) (f : (Af K)ˣ × (Af K)ˣ → R) : integ (KernelFaceDefs.mass r) f = r * f 1 :=
  (finsum_eq_single _ (f 1) fun w h => by simp [KernelFaceDefs.mass, h.symm]).trans (by simp [KernelFaceDefs.mass])

theorem classFn_val {la : (Af K)ˣ →* Rˣ} (h : IsClassFn S la) : IsClassFn S (la · |>.val) :=
  ⟨h.1.comp _, fun x u => congrArg _ (h.2 x u), fun x u k => congrArg _ (h.3 x u k)⟩

theorem twFn_mul {χ} {f la : (Af K)ˣ → R} (k : IsClassFn S f) (h : IsTwFn S χ la) : IsTwFn S χ fun x => f x * la x :=
  ⟨k.1.mul h.1, fun x u => by rw [k.2, h.2, mul_left_comm], fun x u m => by rw [k.3 x u m, h.3 x u m]⟩

theorem classFn_const (r : R) : IsClassFn S fun _ => r := ⟨.const r, fun _ _ => rfl, fun _ _ _ => rfl⟩

include X in
theorem twFn_eps (lev : IsLev p S) (nil : IsNilpotent (p : R)) {χ} {la : (Af K)ˣ → R} (h : IsTwFn S χ la) (j : ℕ) :
    IsTwFn S χ fun x => (eps p .univ R x⁻¹ : R) ^ j * la x := by
  simp only [map_inv]
  refine twFn_mul ⟨(eps_smooth .univ nil).comp (·⁻¹.val ^ j), fun x u => ?_, fun x u k => by rw [map_mul, eps_unit _ _ lev.2 k, mul_one]⟩ h
  rw [map_mul, show eps p .univ R (princ u) = 1 by simpa [eps] using eps_princ (p := p) (R := R) .univ u, mul_one]

theorem isUnit_integ [CommGroup Z] [CompactSpace Z] (φ : A →+* R) {κ : Set Z → A} (d : IsDist .univ κ)
    (inv : ∃ κ' : Set Z → A, IsDist .univ κ' ∧ ∀ U, IsClopen U → (integ κ fun z => κ' ((z * ·) ⁻¹' U)) = U.indicator 1 1) (ω : Z →* Rˣ)
    (h : IsLocallyConstant fun z => (ω z).val) : IsUnit (integ (fun U => φ (κ U)) fun z => (ω z).val) := by
  obtain ⟨κ', d', e⟩ := inv
  have D : IsDist .univ fun U => φ (κ U) := d.map φ.toAddMonoidHom
  have D' : IsDist .univ fun U => φ (κ' U) := d'.map φ.toAddMonoidHom
  let f (z) := (ω z).val
  have mul (z y) : f (z * y) = f z * f y := by simp [f]
  have s : IsSch .univ f := isSchwartz_of_isLocallyConstant_compact h
  have sw (w) : IsSch .univ fun z => κ' ((z * ·) ⁻¹' (f ⁻¹' {w})) := by
    simp only [Set.preimage_preimage, mul]; exact isSchwartz_of_isLocallyConstant_compact (s.smooth.comp fun r => κ' ((r * f ·) ⁻¹' {w}))
  have key (z) : integ (fun U => φ (κ' U)) f • f z = ∑ w ∈ s.finite.toFinset, w • φ (κ' ((z * ·) ⁻¹' (f ⁻¹' {w}))) := by
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← integ_smul D' s]
    simp only [smul_eq_mul, ← mul]
    exact (integ_eq_sum D'.empty (by simp)).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)
  refine .of_mul_eq_one_right (integ (fun U => φ (κ' U)) f) ((integ_smul D s _).symm.trans ?_)
  have one (w) : (integ (fun U => φ (κ U)) fun z => w • φ (κ' ((z * ·) ⁻¹' (f ⁻¹' {w})))) = if f 1 = w then w else 0 := by
    refine (integ_mapₛₗ d (sw w) (w • φ.toSemilinearMap)).trans ?_
    rw [e (f ⁻¹' {w}) (h.isClopen_fiber w)]; split_ifs with h <;> simp [h]
  simp only [key, integ_sum D fun w _ => ((sw w).comp φ φ.map_zero).const_smul w, one]
  rw [Finset.sum_ite_eq, if_pos (by simp)]; simp [f]

variable {X}

theorem cocycle_map [Algebra ℤ_[p] A] {c : Ker N N K A} (h : X.IsKernel c) (φ : A →ₐ[ℤ_[p]] R) : (zetaSite N X S 1).IsCocycle (dimX K N) (φ ∘ c ·) where
  nil := by ext; simp [h.nil]
  dist s a := ((h.dist s a).map φ.toAddMonoidHom).mono (Set.subset_univ _)
  supp s U a t d := by simp [h.supp s U a t.univ d]
  sym := by
    rintro _ ⟨γ, rfl⟩ s U a t
    have ori (a a' : GA K N) : X.orientationGenerator R a a' = φ (X.orientationGenerator A a a') := (φ.commutes _).symm
    simpa [ori] using congrArg φ (h.sym _ ⟨γ, rfl⟩ s U a t.univ)
  deg s l := by ext; simp [h.deg s (by convert l using 2 <;> simp [dimX] <;> ring)]
  closed s U a t := (ArtinSoluble.Z.K.map_cob φ.toAddMonoidHom (c · U) s).symm.trans (by rw [h.closed s U a t.univ, map_zero])

theorem zeta_smul {χ} {c : Ker n n K R} {la} (h : IsZeta X S χ c la) {Ψ : OrdinaryCoefficientSystem n K R W} (k : X.IsOrd S Ψ) (r : R) :
    X.zeta S c (fun x => r * la x) Ψ = r • X.zeta S c la Ψ := by
  have z {la} (l : IsTwFn S χ la) : coeff X S c la (.id R) Ψ = X.zeta S c la Ψ := IsZeta.coeff_ringHom { h with cls := l } k (.id R)
  rw [← z h.cls, ← z (twFn_mul (classFn_const r) h.cls), show (fun x => r * la x) = (r - 1) • la + la by ext; simp; ring, h.coeff_smul_add _ k h.cls,
    show (AddMonoidHom.id R).comp (.mulLeft (r - 1)) = (r - 2) • AddMonoidHom.id R + .id R by ext; simp; ring, h.linear _ _ k]
  module

theorem acts_coef {ι : Z → _} {π : Submodule R (GA K N → W)} {ω U f z} (h : Acts X ι π ω) (lev : IsLev p S) (w : part (wild p K)ᶜ (ι z) = 1) (m : f ∈ coef S U π) (a) :
    f (a * X.nat (Cx.diag fun _ => ι z)) = (ω (ι z)).val • f a := by
  simpa only [part_eq X lev w, map_one, mul_one] using h.eq z _ (m.1 a)
end CentralCharacter₄

section
variable {δ : Fin N → (Af K)ˣ →* Rˣ} {ι : Z → (Af K)ˣ}

theorem acts_flagged_wt_comp_const (h : IsChar p S δ) (c : Continuous ι) (w : ∀ z, part (wild p K)ᶜ (ι z) = 1) : Acts X ι (X.principalSeriesAt W S δ) ((X.wt S δ).comp (Pi.constMonoidHom _ _)) :=
  ⟨(BorelIwasawa.wt_smooth X h).comp_continuous (continuous_pi fun _ => c), fun z f m => by
    have := m _ (fun _ => ι z) (fun _ _ _ => rfl) 1
    rwa [one_mul, CentralCharacter₄.part_eq X h.lev (w z)] at this⟩

variable (S δ) in
def parChar (B : Sh.Blk N M K) (ξ : (Af K)ˣ →* Rˣ) : (Af K)ˣ →* Rˣ := (X.wt S δ).comp (.pi fun i : Fin N => part {v | ¬ B.Has v i}) /
  (∏ᶠ v ∈ B.V, (eps p {v} R ^ M) ^ if v ∈ X.P then B.o v else N - M - B.o v) / ξ

theorem acts_par (h : IsChar p S δ) (c : Continuous ι) (w : ∀ z, part (wild p K)ᶜ (ι z) = 1) {B : Sh.Blk N M K} (fin : B.V.Finite) {V : Rep.{0} R (GA K M)}
    {ξ : (Af K)ˣ →* Rˣ} (lc : IsLocallyConstant (ξ ∘ ι)) (e : ∀ z v, V.ρ (part B.V (X.nat (Cx.diag fun _ => ι z))) v = (ξ (ι z)).val • v) :
    Acts X ι (Sh.indSub (Sh.parRel X S δ B) V) (parChar X S δ B ξ) := by
  refine ⟨.div (.div ((BorelIwasawa.wt_smooth X h).comp_continuous (continuous_pi fun i : Fin N => (continuous_part {v | ¬ B.Has v i}).comp c)) (.comp_continuous
    (finprod_mem_induction (fun f : (Af K)ˣ →* Rˣ => IsLocallyConstant f) (.const 1) (fun _ _ a b => a.mul b) fun v _ => (eps_smooth {v} h.nil).comp fun a =>
      (a ^ M) ^ if v ∈ X.P then B.o v else N - M - B.o v) c)) lc,
    fun z f m => ?_⟩
  have tri : B.IsTri X (X.nat (Cx.diag fun _ => ι z)) (part B.V (X.nat (Cx.diag fun _ => ι z))) fun i => part {v | ¬ B.Has v i} (ι z) := by
    refine ⟨by rw [part_part, Set.inter_self], fun v m i j => ?_, fun v i k => by simp [ev_part, k], fun v i j _ k => ?_⟩ <;>
      simp only [nat_diag, part_diag, val_diag] <;> obtain rfl | ne := eq_or_ne i j
    · simp [ev_part, m]
    · simp [Sh.Blk.idx, Fin.val_inj, ne]
    · simp only [diagonal_apply_eq, ← val_evalUnits]; rw [and_self] at k; simp [k]
    · simp [ne]
  have := m.1 (X.nat (Cx.diag fun _ => ι z), part B.V (X.nat (Cx.diag fun _ => ι z)), ((parChar X S δ B ξ (ι z))⁻¹ / ξ (ι z)).val)
    ⟨_, (CentralCharacter₄.part_eq (N := N) X h.lev (w z)).symm ▸ tri, ?_⟩ 1
  · rw [← this]; simp only [e, one_mul, smul_smul, ← Units.val_mul, div_mul_cancel, mul_inv_cancel, Units.val_one, one_smul]
  simp only [parChar, MonoidHom.div_apply, inv_div, div_div_cancel_left, finprod_mem_eq_finite_toFinset_prod _ fin, MonoidHom.finsetProd_apply, MonoidHom.pow_apply]
  rw [div_eq_inv_mul]
  congr 1
  refine congrArg₂ _ rfl (Finset.prod_congr rfl fun v m => ?_)
  simp only [cls_part, cls_nat, det_diag, Fin.prod_const, map_pow, eps, MonoidHom.comp_apply, part_part, Set.singleton_inter_of_mem (fin.mem_toFinset.1 m)]
end

variable {X} in
theorem isCentral_mass (𝒮 : Submodule R (LA n n' K → W)) (r : R) : IsCentral X 𝒮 (KernelFaceDefs.mass r) 1 :=
  ⟨Unit, inferInstance, inferInstance, inferInstance, fun _ => 1, fun U => U.indicator (fun _ => r) (), continuous_const, by simp,
    fun _ _ _ _ d => congrFun (Set.indicator_union_of_disjoint d _) _, rfl, .const 1, fun _ f _ a => by simp [cen, ← Pi.one_def, ← Prod.one_eq_mk]⟩

variable (n n')

theorem boundary_smul (b) : ∃ u : ℤ_[p]ˣ, ∀ (R W W₁ W₂ : Type) [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] [AddCommGroup W₁] [Module R W₁]
    [AddCommGroup W₂] [Module R W₂] π (σ : Submodule R (LA n n' K → W)) (μ : W₁ →ₗ[R] W₂ →ₗ[R] W) π₁ π₂ S S', IsStep X S π σ → IsProd p S σ μ π₁ π₂ → IsLev p S' → S ⊆ S' →
    ∀ (χ : Kˣ →* R) (c : ∀ N, [NeZero N] → Ker N N K R) κ ω, (∀ N [NeZero N], (zetaSite N X S' χ).IsCocycle (dimX K N) (c N)) → HasFace X S' b χ n n' κ c →
    IsCentral X (lcoef p S σ) κ ω →
    ∀ (ι : Type) [Fintype ι] (la : (Af K)ˣ → R) (la₁ la₂ : ι → (Af K)ˣ → R), IsTwFn S' χ la → (∀ i, IsTwFn S' χ (la₁ i) ∧ IsTwFn S' χ (la₂ i)) →
    ∀ r, (∀ x y, (integ κ fun z => ω z * ((eps p .univ R (x / z.1 ^ n)⁻¹ : R) ^ n' * la (x / z.1 ^ n * (y / z.2 ^ n')))) = r * ∑ i, la₁ i x * la₂ i y) →
    ∀ r', r' = u.val • r → Htpy R (-(deg K * (n * n') : ℕ)) (Sh.Face.endMap X S b π σ μ π₁ π₂ {b} ∘ X.zeta S' (c _) la _)
      (⇑(r' • ∑ i, TensorProduct.map (X.zeta S' (c n) (la₁ i) (Sh.Face.low X S π₁)) (X.zeta S' (c n') (la₂ i) (Sh.Face.low X S π₂))) ∘
        Sh.Face.endMap X S b π σ μ π₁ π₂ {b}) := by
  obtain ⟨u, B⟩ := boundary n n' X b
  refine ⟨u, fun R W W₁ W₂ _ _ _ _ _ _ _ _ π σ μ π₁ π₂ S S' st pr lev le χ c κ ω hc fa ce ι _ la la₁ la₂ hl cl r sum r' e => ?_⟩
  have := B R W W₁ W₂ π σ μ π₁ π₂ S S' st pr lev le χ c κ ω hc fa ce ι la (fun i x => r * la₁ i x) la₂ hl (fun i => ⟨CentralCharacter₄.twFn_mul (CentralCharacter₄.classFn_const r) (cl i).1, (cl i).2⟩)
    fun x y => by simp only [sum, Finset.mul_sum, mul_assoc]
  have ord : X.IsOrd S' (Sh.Face.low X S π₁) := (Side.IsPair.sys π₁ ∅ fun _ => False.elim).mono le lev.finite isLv_congruence_group
  simp only [fun i => CentralCharacter₄.zeta_smul ⟨lev, st.nil, hc n, (cl i).1⟩ ord r, TensorProduct.map_smul_left] at this
  rwa [← Finset.smul_sum, smul_smul, ← Algebra.smul_def, ← e] at this

theorem CentralCharacter₄.boundary_tame (b) : ∃ u : ℤ_[p]ˣ, ∀ (A R W₁ W₂ P Z : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W₁] [Module R W₁]
    [AddCommGroup W₂] [Module R W₂] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (φ : A →+* R) (π₁ : Submodule R (GA K n → W₁)) (π₂ : Submodule R (GA K n' → W₂))
    S' χ (c : ∀ N, [NeZero N] → Ker N N K A) (ψ : (Af K)ˣ →* Aˣ) (ι : (P → Z) → (Af K)ˣ) (m m₀ : Set (P → Z × Z) → A) (r : A), Continuous ι → (∀ z, part (wild p K)ᶜ (ι z) = 1) →
    IsDist .univ m₀ → (∀ U, IsClopen U → m U = r * m₀ U) → (∀ N [NeZero N] la, IsClassFn S' la → IsZeta X S' χ (c N) (la * fun x => (ψ (part (wild p K)ᶜ x)).val)) →
    HasFace X S' b χ n n' (fun U => m ((fun z => (ι (Prod.fst ∘ z), ι (Prod.snd ∘ z))) ⁻¹' U)) c → ∀ la ω₁ ω₂ : (Af K)ˣ →* Rˣ, IsClassFn S' la → Acts X ι π₁ ω₁ → Acts X ι π₂ ω₂ →
    HasBdry X S' b π₁ π₂ (fun N _ => (φ ∘ c N ·)) (fun x => (la x).val * φ (ψ (part (wild p K)ᶜ x)).val) (u.val • (φ r *
      integ (fun U => φ (m₀ U)) fun z => (cenChar p n n' la ω₁ (ι (Prod.fst ∘ z))).val * (cenChar p n' 0 la ω₂ (ι (Prod.snd ∘ z))).val)) := by
  obtain ⟨u, B⟩ := boundary_smul n n' X b
  refine ⟨u, fun A R W₁ W₂ P Z _ _ _ _ _ _ _ _ _ _ _ φ π₁ π₂ S' χ c ψ ι m m₀ r ct w d eq ze fa la ω₁ ω₂ hl a₁ a₂ W _ _ π σ μ S st pr le => ?_⟩
  replace ze (N) [NeZero N] := ze N 1 (classFn_const 1)
  rw [one_mul] at ze
  have D₀ : IsDist .univ fun U => φ (m₀ U) := d.map φ.toAddMonoidHom
  have E (U) (t : Kron.IsTest .univ U) : φ (m U) = φ r * φ (m₀ U) := by rw [eq U t.isClopen, map_mul]
  have D : IsDist .univ fun U => φ (m U) := (D₀.const_mul (φ r)).congr E
  let ν : (Af K)ˣ →* Rˣ := la * (Units.map φ.toMonoidHom).comp (ψ.comp (part (wild p K)ᶜ))
  have tw : IsTwFn S' _ fun x => (ν x).val := twFn_mul (classFn_val hl) ((ze n).map φ).cls
  rw [← Fintype.sum_unique fun _ : Unit => TensorProduct.map _ _]
  refine B R W W₁ W₂ π σ μ π₁ π₂ S S' st pr (ze n).lev le _ (fun N _ => (φ ∘ c N ·)) _ (fun z => (ω₁ z.1).val * (ω₂ z.2).val) (fun N _ => ((ze N).map φ).ker)
    (fa.map (ze n).lev (ze n).nil (fun N _ => (ze N).ker) φ) ?_ Unit _ _ _ tw (fun _ => ⟨twFn_eps X (ze n).lev st.nil tw n', tw⟩) _ (fun x y => ?_) _ rfl
  · refine ⟨P → Z × Z, inferInstance, inferInstance, inferInstance, fun z => (ι (Prod.fst ∘ z), ι (Prod.snd ∘ z)), _, by fun_prop, fun z => ⟨w _, w _⟩, D, rfl,
      smooth_pair a₁.1 a₂.1, fun z => Subtype.forall'.2 fun f a => ?_⟩
    obtain ⟨e, he⟩ := pr
    obtain ⟨f, rfl⟩ := e.surjective f
    induction f with
    | zero => simp
    | add f g h k => simp only [map_add, Submodule.coe_add, Pi.add_apply, smul_add, h, k]
    | tmul f g => simp [he, cen, acts_coef a₁ st.lev (w _) f.2, acts_coef a₂ st.lev (w _) g.2, smul_smul, mul_comm]
  have s := isSchwartz_of_isLocallyConstant_compact (smooth_pair (smooth_cenChar X st.nil n n' ct hl.1 a₁.1) (smooth_cenChar X st.nil n' 0 ct hl.1 a₂.1))
  simp only [Function.comp_apply] at s
  rw [Fintype.sum_unique, ← smul_eq_mul (φ r), ← integ_mul_left D₀.empty s, ← integ_congr s fun U t _ => E U t, mul_comm, ← smul_eq_mul, ← integ_smul D s]
  have key (z z') : ω₁ (ι z) * ω₂ (ι z') * (eps p .univ R (x / ι z ^ n)⁻¹ ^ n' * ν (x / ι z ^ n * (y / ι z' ^ n'))) =
      eps p .univ R x⁻¹ ^ n' * ν x * ν y * (cenChar p n n' la ω₁ (ι z) * cenChar p n' 0 la ω₂ (ι z')) := by
    have e (z) : ν (ι z) = la (ι z) := by simp [ν, w]
    apply Additive.ofMul.injective
    simp only [cenChar, MonoidHom.mul_apply, MonoidHom.div_apply, MonoidHom.pow_apply, map_mul, map_div, map_inv, map_pow, e, ofMul_mul, ofMul_div, ofMul_inv, ofMul_pow]
    module
  exact congrArg (integ fun U => φ (m U)) (funext fun z => congrArg Units.val (key (Prod.fst ∘ z) (Prod.snd ∘ z)))

end ArtinAllFields.EF.Op.Bd
