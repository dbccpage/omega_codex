import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ConvolutionHomotopy
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaNaturality
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.HeckePolynomial
noncomputable section
open scoped Classical
open Matrix Function
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Cx
open Ch Lc
variable {p N : ℕ} [Fact p.Prime] {K R W M : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M]
  {X : Side p K} {S S' T : Set (Pl K)} {U U₁ U₂ : Subgroup (GA K N)} {π : Submodule R (GA K N → W)} {f : GA K N → W} {t : (Af K)ˣ} {e : GA K N → R}
  {χ : Kˣ →* R} {Ψ Ψ' : OrdinaryCoefficientSystem N K R W} {Φ Φ' : Mat K N N → R} {la : (Af K)ˣ → R} {c : Ker N N K R} {v : Pl K}
namespace Cv

theorem desc_eq {η : _ → _ → M} {F : Ψ.Ch →ₗ[R] M} (e : ∀ s, ∀ a ∈ Ψ.sub s, η s a = F (Ψ.of s a)) : Ψ.desc η = F := by
  have h : ∃ F : Ψ.Ch →ₗ[R] M, ∀ s, ∀ a ∈ Ψ.sub s, F (Ψ.of s a) = η s a := ⟨F, fun s a m => (e s a m).symm⟩
  rw [Sys.desc, dif_pos h]; exact Sys.hom_ext fun s _ a m => (h.choose_spec s a m).trans (e s a m)

theorem desc_congr {η η' : _ → _ → M} (e : ∀ s, ∀ a ∈ Ψ.sub s, η s a = η' s a) : Ψ.desc η = Ψ.desc η' := by simp +contextual only [Sys.desc, e]

theorem exists_op (h₁ : IsLevelSubgroup p U₁) (h₂ : IsLevelSubgroup p U₂) (le : T ⊆ S) (he : IsConv S U₁ U₂ t e) : ∃ (Q : Type) (_ : Fintype Q) (w : Q → R) (g : _),
    ∀ C : SupportedCoefficientModule N R X T, conv (W := C.W) S U₂ e = opG w g ∧ IsOp X S T U₂ U₁ C.π C.o C.A w g := by
  obtain ⟨Q, _, g, o, k⟩ := exists_sum h₂ he
  refine ⟨Q, ‹_›, fun i => e (g i), g, fun C => ?_⟩
  have : conv (W := C.W) S U₂ e = opG (fun i => e (g i)) g := by ext; rw [k, convolution_apply₂]
  exact ⟨this, h₁, le, o, fun f m => this ▸ conv_mem h₂ he m, C.supp₀, C.supp⟩

namespace SupportedCoefficientModule
variable (C : SupportedCoefficientModule N R X T)

theorem pair : X.IsPair' S T U₁ U₂ (C.lv S U₂) (C.lv S U₁) := by
  obtain ⟨C, _ | A₀, h⟩ := C
  exacts [.sys C.π C.A C.supp, .rel C.π A₀ C.A (h _ rfl) C.supp]

theorem isMap_conv (h₁ : IsLevelSubgroup p U₁) (h₂ : IsLevelSubgroup p U₂) (le : T ⊆ S) (he : IsConv S U₁ U₂ t e) : (C.lv S U₂).IsMap (C.lv S U₁) id id (conv S U₂ e) := by
  obtain ⟨Q, _, w, g, k⟩ := exists_op (X := X) h₁ h₂ le he
  rw [(k C).1]; exact (k C).2.isMap

theorem _root_.ArtinAllFields.Cx.isConv_hecke (lev : IsLev p S) (hv : v ∉ S) (i) : IsConv S (cong p K N) (cong p K N) (unif v ^ i)⁻¹ (heckeFn p R S v i) :=
  ⟨by simp [unif, part_part, Set.inter_singleton_eq_empty.2 hv], heckeFn_supp lev hv, heckeFn_compact, heckeFn_inv⟩

theorem heckeP_eq (lev : IsLev p S) (hv : v ∉ S) (i) {s f} (m : f ∈ (C.lv S (cong p K N)).sub s) : heckeP v i f = conv S (cong p K N) (heckeFn p R S v i) f :=
  (funext (sum_heckeFn lev hv ((mem_absoluteOrRelativeSystem X).1 m).1.2.1)).symm

theorem hecke_eq (lev : IsLev p S) (hv : v ∉ S) (i) : hecke v i (C.lv S (cong p K N)) = Sys.map _ _ id (conv S (cong p K N) (heckeFn p R S v i)) :=
  desc_congr fun _ _ m => congrArg _ (C.heckeP_eq lev hv i m)

theorem isMap_hecke (lev : IsLev p S) (le : T ⊆ S) (hv : v ∉ S) (i) : (C.lv S (cong p K N)).IsMap (C.lv S (cong p K N)) id id (heckeP v i) := by
  obtain ⟨a, l, q, s, n⟩ := C.isMap_conv isLv_congruence_group isLv_congruence_group le (isConv_hecke lev hv i)
  have e {s f} := C.heckeP_eq lev hv i (s := s) (f := f)
  exact ⟨a, fun s z => ⟨fun a x b y => by rw [e x, e y, e (add_mem x y), (l s z).add a x b y], fun r a x => by rw [e x, e (Submodule.smul_mem _ r x), (l s z).smul r a x]⟩,
    fun γ s z a m => by rw [e m, e ((valid_absoluteOrRelativeSystem X).sub_act γ s a m)]; exact q γ s z a m, fun _ z a m => e m ▸ s _ z a m, fun _ z a m => e m ▸ n _ z a m⟩

end SupportedCoefficientModule

theorem exists_absoluteOrRelativeSystem (k : X.IsPair' S T U₁ U₂ Ψ Ψ') : ∃ π o A, (∀ A₀ ∈ o, X.IsSupp T A₀) ∧ X.IsSupp T A ∧ Ψ = absoluteOrRelativeSystem X (coef S U₂ π) o A := by
  obtain ⟨π, A, hA⟩ | ⟨π, A₀, A, h₀, hA⟩ := k
  exacts [⟨π, none, A, by simp, hA, rfl⟩, ⟨π, some A₀, A, by simpa, hA, rfl⟩]

theorem locOp_heckeP (hv : v ∈ S) (i) : locOp S (heckeP v i · 1) = (heckeP v i : (GA K N → W) → _) := by
  ext f a
  simp only [locOp, heckeP, Pi.smul_apply, heckeT, one_mul]
  refine congrArg _ (if_congr .rfl (finsum_mem_congr rfl ?_) rfl)
  have k : S ∩ {v} = {v} := by simpa
  obtain ⟨g, e, h⟩ : ∃ g : GA K N, (Cx.diag fun j => if j.1 < i then (unif v)⁻¹ else 1) = g ∧ part S g = g :=
    ⟨_, rfl, by simp only [part_diag, apply_ite (part S), map_inv, map_one, unif, part_part, k]⟩
  rw [e]
  rintro x ⟨⟨_, u, m, rfl⟩, q⟩
  obtain rfl : QuotientGroup.mk (part {v} u * g) = x := q
  obtain ⟨⟨_, w, mw, rfl⟩, q⟩ := QuotientGroup.mk_out_eq_mul ((cong 1 K N).map (part {v})) (part {v} u * g)
  simp only [q, map_mul, part_part, k, h]

variable [Algebra ℤ_[p] R]

theorem SupportedCoefficientModule.isTr (C : SupportedCoefficientModule N R X T) (h : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c la) :
    X.IsTr (X.zetaShape N S T χ) (coef S U₁ C.π) (C.lv S U₂) (.id _) id (X.zetaKernel S U₂ Φ la) (X.zetaLattice S U₁) (C.lv S U₁) := by
  obtain ⟨C, _ | A₀, k⟩ := C
  · exact (h.isTransfer (π := C.π) C.supp).isTr
  · exact (h.isTransfer (π := C.π) C.supp).isTr.diff (h.isTransfer (π := C.π) (k _ rfl)).isTr

theorem sum_zker_eq_zker_sum (hU : IsLevelSubgroup p U) (hf : f ∈ coef S U π) (I : Finset ℕ) (Φ : ℕ → Mat K N N → R) :
    ∑ i ∈ I, X.zetaKernel S U (Φ i) la f = X.zetaKernel S U (fun y => ∑ i ∈ I, Φ i y) la f := by
  ext ⟨a, y⟩
  obtain ⟨-, -, -, C, c, z⟩ := hf
  simp only [Finset.sum_apply, zetaKernel_eq_finsum]
  rw [sum_finsum_comm]
  · refine finsum_congr fun x => ?_
    unfold term; split_ifs <;> simp only [Finset.mul_sum, Finset.sum_smul, zero_smul, Finset.sum_const_zero]
  refine fun i _ => (fin_cosets (S := S) hU c (idem S • (y * a.val))).subset fun x n => ?_
  rw [mem_support] at n
  exact ⟨by_contra fun m => n (by rw [term, if_neg m, zero_smul]), by_contra fun m => n (by rw [z _ m, smul_zero])⟩

end Cv
namespace Side.IsGeneralZetaKernel
open Cx.Cv
variable [Algebra ℤ_[p] R] [NeZero N]

theorem translate (h : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c la) (t) : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c fun x => la (x * t) := { h with
  lambda_isLocallyConstant := h.lambda_isLocallyConstant.comp_continuous (continuous_mul_const t)
  lambda_mul_principal := fun x u => by rw [mul_right_comm, h.lambda_mul_principal]
  lambda_unramified := fun x u m => by rw [mul_right_comm, h.lambda_unramified _ u m] }

theorem enlarge (h : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c la) (le : S ⊆ S') (fin : S'.Finite) : X.IsGeneralZetaKernel S' T χ U₁ U₂ Φ c la := by
  have k {V} (t : Kron.IsTest (invOn N S') V) : Kron.IsTest (invOn N S) V := ⟨t.1, t.2, fun _ m v k => t.3 m v (le k)⟩
  refine ⟨{ h with lev := ⟨fin, h.lev.wild.trans le⟩, lambda_unramified := fun x u m => ?_ }, h.le.trans le,
    ⟨h.ker.nil, fun s a U V t t' => h.ker.dist s a U V (k t) (k t'), fun s U a t => h.ker.supp s U a (k t), fun g m s U a t => h.ker.sym g m s U a (k t)⟩,
    h.ker.deg, fun s U a t => h.ker.closed s U a (k t)⟩
  rw [← h.lambda_unramified x (part S'ᶜ u) fun v _ => by rw [valuation_part]; simpa using m v, part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 le)]

theorem left_inv (h : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c la) (u) (m : u ∈ U₂) (y) : Φ (u.val * y) = Φ y := by simpa using h.inv 1 (one_mem _) u m y

theorem comp_conv (h : X.IsGeneralZetaKernel S T χ U₁ U Φ c la) (hU : IsLevelSubgroup p U₂) (he : IsConv S U U₂ t e) (C : SupportedCoefficientModule N R X T) :
    X.zetaGen S U₁ U Φ c la (C.lv S U) (C.lv S U₁) ∘ₗ (C.lv S U₂).map _ id (conv S U₂ e) =
      X.zetaGen S U₁ U₂ (fun y => ∑ᶠ x : GA K N ⧸ U.map (part Sᶜ), e x.out⁻¹ * Φ (x.out⁻¹.val * y)) c (fun x => la (x * t)) _ _ := by
  have k := C.isMap_conv h.lv₂ hU h.le he
  refine (desc_eq fun s f m => ?_).symm
  obtain rfl | ne := eq_or_ne s []
  · simp [zetaCo, transfer]
  rw [LinearMap.comp_apply, k.map_of m, h.of C.pair (k.sub s ne f m), List.map_id, zker_conv_eq_zker_finsum_inv_mul X h.lev h.lambda_unramified h.lv₂ hU h.left_inv he ((mem_absoluteOrRelativeSystem X).1 m).1, zetaCo]

theorem conv_comp (h : X.IsGeneralZetaKernel S T χ U U₂ Φ c la) (hU : IsLevelSubgroup p U₁) (he : IsConv S U₁ U t e) :
    Uniform (fun C : SupportedCoefficientModule N R X T => (C.lv S U).map (C.lv S U₁) id (conv S U e) ∘ₗ X.zetaGen S U U₂ Φ c la (C.lv S U₂) (C.lv S U))
      fun _ => X.zetaGen S U₁ U₂ (fun y => ∑ᶠ x : GA K N ⧸ U.map (part Sᶜ), e x.out * Φ (y * x.out.val)) c (fun x => la (x * t)) _ _ := by
  obtain ⟨Q, _, w, g, k⟩ := exists_op (X := X) hU h.lv₁ h.le he
  refine (uniform h subset_rfl (fun C => (k C).2) fun C => C.isTr h).congr (fun C => by rw [(k C).1]) fun C => ?_
  refine desc_congr fun s f m => congrArg (X.transfer _ _ _ _ _ _) (funext fun ⟨a, y⟩ => ?_)
  rw [op_eq, ← (k C).1, conv_zker_eq_zker_finsum_mul_right X h.lev h.lambda_unramified h.lv₁ h.lv₂ he ((mem_absoluteOrRelativeSystem X).1 m).1]

theorem level (h : X.IsGeneralZetaKernel S T χ U U Φ' c la) (le : S ⊆ S') (fin : S'.Finite) (inv : ∀ u ∈ U, ∀ m, Φ (u.val * m) = Φ m)
    (k : ∀ m : Mat K N N, idem S • m = idem S • 1 → Φ (idem Sᶜ • m) = if ∃ u ∈ U, idem S' • m = idem S' • u.val then Φ' (idem S'ᶜ • m) else 0) :
    Uniform (fun C : SupportedCoefficientModule N R X T => X.zetaGen S' U U Φ' c la (C.lv S U) (C.lv S U)) fun _ => X.zetaGen S U U Φ c la _ _ := by
  have one {W : Type} [AddCommGroup W] [Module R W] (f : GA K N → W) : opG (1 : Unit → R) 1 f = f := by ext; simp [convolution_apply₂]
  have h' := h.enlarge le fin
  refine (uniform (w := (1 : Unit → R)) (g := 1) h' le (fun C => ⟨h.lv₁, h.le, by simp, by simp [one], C.supp₀, C.supp⟩) fun C => ?_).congr (fun C => ?_) fun C => ?_
  · obtain ⟨π, e⟩ := exists_coef (π := C.π) le fin h.lv₂
    unfold SupportedCoefficientModule.lv; rw [e]; exact SupportedCoefficientModule.isTr ⟨⟨C.W, π, C.A, C.supp⟩, C.o, C.supp₀⟩ h'
  · rw [Sys.map, desc_eq (F := .id) (by simp [one]), LinearMap.id_comp]
  refine desc_congr fun s f m => congrArg (X.transfer _ _ _ _ _ _) (funext fun ⟨a, y⟩ => ?_)
  rw [op_eq, one, zker_eq_zker_of_level_indicator X h.lev h.lambda_unramified le h.lv₁ inv ((mem_absoluteOrRelativeSystem X).1 m).1 k]

variable (h : X.IsGeneralZetaKernel S T χ (cong p K N) (cong p K N) stdTest c la)
include h

theorem hecke_uniform (hv : v ∉ S) (i) :
    Uniform (fun C : SupportedCoefficientModule N R X T => hecke v i (C.lv S (cong p K N)) * X.zeta S c la _) fun _ => X.zeta S c la _ * hecke v i _ := by
  have he := isConv_hecke (R := R) (N := N) h.lev hv i
  refine (h.conv_comp h.lv₁ he).congr (fun C => ?_) fun C => ?_ <;> rw [C.hecke_eq h.lev hv, Module.End.mul_eq_comp, zeta]
  simp only [h.comp_conv h.lv₁ he, heckeFn_std h.lev hv]

theorem hecke_zeta {L T₀} (lev : IsLev p L) (le : L ⊆ S) (l₁ : T₀ ⊆ L) (l₂ : T₀ ⊆ T) (k : X.IsPair' L T₀ (cong p K N) (cong p K N) Ψ Ψ) (hv : v ∉ L) (i) :
    Htpy R 0 ⇑(hecke v i Ψ * X.zeta S c la Ψ) ⇑(X.zeta S c la Ψ * hecke v i Ψ) ∧ (v ∈ S → Commute (X.zeta S c la Ψ) (hecke v i Ψ)) := by
  obtain ⟨π, o, A, h₀, hA, e⟩ := exists_absoluteOrRelativeSystem k
  have m : Ψ.IsMap Ψ id id (heckeP v i) := e ▸ SupportedCoefficientModule.isMap_hecke ⟨⟨W, π, A, hA⟩, o, h₀⟩ lev l₁ hv i
  obtain ⟨π', q⟩ := exists_coef (π := π) le h.lev.finite h.lv₂
  have up {A} (hA : X.IsSupp T₀ A) : X.IsSupp T A := fun I m I' s => hA I m I' fun v k => s v (l₂ k)
  let C : SupportedCoefficientModule N R X T := ⟨⟨W, π', A, up hA⟩, o, fun A m => up (h₀ A m)⟩
  rw [q] at e
  by_cases s : v ∈ S; swap
  · subst e; exact ⟨(h.hecke_uniform s i).htpy C, (absurd · s)⟩
  have k : X.IsPair' S T (cong p K N) (cong p K N) Ψ Ψ := e ▸ C.pair
  rw [← Cv.locOp_heckeP s] at m
  have n := h.natural k k subset_rfl m m
  rw [Cv.locOp_heckeP s] at n
  replace n : Commute (X.zeta S c la Ψ) (hecke v i Ψ) := n
  exact ⟨by rw [n.eq]; exact ⟨0, fun _ _ _ => zero_mem _, by simp⟩, fun _ => n⟩

theorem sum_hecke (hv : v ∉ S) (C : SupportedCoefficientModule N R X T) :
    X.zetaGen S (cong p K N) (cong p K N) (fun y => if ArtinSoluble.Z.K.Ad.val v y.det = 1 then stdTest y else 0) c la _ _ =
      ∑ i ∈ Finset.range (N + 1), X.zeta S c (fun x => la (x * unif v ^ i)) (C.lv S (cong p K N)) * hecke v i _ := by
  refine desc_eq fun s f m => ?_
  obtain rfl | ne := eq_or_ne s []
  · simp [zetaCo, transfer]
  have k := C.isMap_hecke h.lev h.le hv
  have m' i := (k i).sub s ne f m
  rw [List.map_id] at m'
  have t := C.isTr h
  have hf := ((mem_absoluteOrRelativeSystem X).1 m).1
  simp only [LinearMap.sum_apply, Module.End.mul_apply, hecke, (k _).map_of m, List.map_id, zeta, (h.translate _).of C.pair (m' _), zetaCo, transfer_eq_pull]
  rw [← Ch.Pl.lin_sum (Fib.pull_lin ((t.isCocycle h.ker).1.isCo t.valid t.target (Sys.isCo_of _)).lin s)
    fun i _ => (C.isTr (h.translate (unif v ^ i))).pull.pullable (X.isFund N N).1 (m' i)]
  have z i := zker_conv_eq_zker_finsum_inv_mul (la := fun x => la (x * unif v ^ i)) X h.lev (h.translate _).lambda_unramified h.lv₂ h.lv₂ h.left_inv (isConv_hecke h.lev hv i) hf
  simp only [C.heckeP_eq h.lev hv _ m, z, inv_mul_cancel_right, sum_zker_eq_zker_sum h.lv₂ hf, heckeFn_tamagawa h.lev hv]

theorem euler_uniform (hv : v ∉ S) : Uniform (fun C : SupportedCoefficientModule N R X T => X.zeta (insert v S) c la (C.lv S (cong p K N)))
    fun _ => ∑ i ∈ Finset.range (N + 1), X.zeta S c (fun x => la (x * unif v ^ i)) _ * hecke v i _ := by
  refine (h.level (Set.subset_insert v S) (h.lev.finite.insert v) (fun u m y => ?_) ?_).congr (fun _ => rfl) (h.sum_hecke hv)
  · rw [h.left_inv u m, det_mul, map_mul, show ArtinSoluble.Z.K.Ad.val v u.val.det = 1 from isSUnit_det S m v hv, one_mul]
  · exact std_level h.lev hv

theorem euler (k : X.IsPair' S T (cong p K N) (cong p K N) Ψ Ψ) (hv : v ∉ S) :
    Htpy R 0 (X.zeta (insert v S) c la Ψ) ⇑(∑ i ∈ Finset.range (N + 1), X.zeta S c (fun x => la (x * unif v ^ i)) Ψ * hecke v i Ψ) := by
  obtain ⟨π, o, A, h₀, hA, rfl⟩ := exists_absoluteOrRelativeSystem k
  exact (h.euler_uniform hv).htpy ⟨⟨W, π, A, hA⟩, o, h₀⟩

end ArtinAllFields.Cx.Side.IsGeneralZetaKernel
