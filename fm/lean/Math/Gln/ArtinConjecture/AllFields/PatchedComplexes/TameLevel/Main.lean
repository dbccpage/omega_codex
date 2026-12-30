import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.SphericalMap
import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.KoszulComplex
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaMap
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Tm
open Cx Ch Cx.Lc Cx.HeckeOperators Cx.Ind Function
open Cx.BorelIwasawa hiding dg
variable {p N : ℕ} [Fact p.Prime] {K R W σ : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup σ] [Module R σ] {X : Side p K} {S T : Set (Pl K)} {v : Pl K} {δ : Fin N → (Af K)ˣ →* Rˣ}
  [NeZero N] {A : Set (Pos K)} {c : Ker N N K R} {T' : Set (Pl K)}
open Pat (StName)

theorem Almost.congr {t : Fin N → Module.End R W} {a b : R} {Z} (h : Almost t a Z) (e : ∀ m : W, b • m = a • m) : Almost t b Z :=
  let ⟨w, z, k⟩ := h; ⟨w + algebraMap R _ (b - a), by simp [z], by simpa [e] using k⟩

theorem square {W₁ W₂ : Type} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ₁ : OrdinaryCoefficientSystem N K R W₁} {Ψ₂ : OrdinaryCoefficientSystem N K R W₂}
    {Ψ' : OrdinaryCoefficientSystem N K R σ} {f g f' g'} (a : Ψ.IsMap Ψ₁ id id f) (b : Ψ₁.IsMap Ψ' id id g) (a' : Ψ.IsMap Ψ₂ id id f') (b' : Ψ₂.IsMap Ψ' id id g')
    (h : ∀ s, ∀ x ∈ Ψ.sub s, g (f x) = g' (f' x)) (x) : Ψ₁.map Ψ' id g (Ψ.map _ id f x) = Ψ₂.map Ψ' id g' (Ψ.map _ id f' x) := by
  refine Sys.Ch.ind' (by simp) (fun s n x m => ?_) (by simp +contextual) x
  rw [a.map_of m, a'.map_of m, b.map_of (a.sub s n x m), b'.map_of (a'.sub s n x m), h s x m]

theorem map_scale {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ' : OrdinaryCoefficientSystem N K R σ} (f : Ψ.Ch →ₗ[R] Ψ'.Ch) {e} (h : Deg e f) (u x) :
    Ψ'.scale u (f x) = f (Ψ.scale (fun n => u (n + e)) x) := by
  refine Sys.Ch.ind (fun s a _ => ?_) (by simp +contextual) x
  have m := Sys.of_mem (Φ := Ψ) (s := s) (a := a) (sub_add_cancel ..).symm
  rw [Sys.scale_apply _ m, Sys.scale_apply _ (h m), map_smul]

theorem exists_tot {ι : Type} {Ψ : OrdinaryCoefficientSystem N K R W} (h : IsDifferentialGraded R Ψ.Ch) {o : ι → Module.End R Ψ.Ch} (ho : ∀ a, IsHom 0 (o a)) {op} (e : ∀ a, op a = h.toHom h (o a)) :
    ∃ T : Tot R ⟨h.cx, op⟩ Ψ.Ch, (∀ x, T.d x = d x) ∧ T.op = o ∧ ∀ i x, T.inc i (T.pr i x) = Ψ.scale (fun n => if n = -i then 1 else 0) x := by
  have ex (i) : ∃ pr : Ψ.Ch →ₗ[R] h.cx.X i, ∀ x, h.val i (pr x) = Ψ.scale (fun n => if n = -i then 1 else 0) x := by
    refine ⟨(Ψ.scale fun n => if n = -i then 1 else 0).codRestrict (h.term i) fun x => ?_, fun _ => rfl⟩
    refine Sys.Ch.ind (fun s a _ => ?_) (fun _ _ a b => by rw [map_add]; exact add_mem a b) x
    rw [Sys.scale_apply _ (Sys.of_mem (sub_add_cancel ..).symm)]
    split_ifs
    exacts [h.smul_mem _ (Sys.of_mem (by omega)), by simp]
  choose pr k using ex
  obtain rfl := funext e
  refine ⟨⟨h.dLin, o, h.val, pr, h.dd, fun i z => h.val_injective ?_, fun i z => (h.val_d rfl z).symm, fun i x => h.val_injective (.trans ?_ (h.val_d rfl _).symm),
    fun a i z => (h.val_toHom h (ho a) z).symm, fun a i x => h.val_injective (.trans ?_ (h.val_toHom h (ho a) _).symm)⟩, fun _ => rfl, rfl, k⟩
  · rw [k, Sys.scale_apply _ (h.val_mem z), if_pos rfl, one_smul]
  · simp only [k, map_scale _ h.deg_dLin, neg_add, add_left_inj]; rfl
  · simp only [k, map_scale _ (ho a).deg, add_zero]

variable (X c) in
def opOf (Ψ : OrdinaryCoefficientSystem N K R W) : StName p R S (insert v S) → Module.End R Ψ.Ch
  | .zeta T _ _ la _ => X.zeta T c la Ψ
  | .hecke w _ k => hecke w k Ψ

variable (X S T v δ A c) in
structure Hyp : Prop extends IsChar p T δ where
  le : T ⊆ insert v S
  supp : X.IsSupp T A
  ker : X.IsKernel c

variable (X c) in
structure CommutesOffPlace (hv : v ∉ S) {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ' : OrdinaryCoefficientSystem N K R σ} (f : Ψ.Ch →ₗ[R] Ψ'.Ch) : Prop where
  d : ∀ x, f (d x) = d (f x)
  scale : ∀ u x, f (Ψ.scale u x) = Ψ'.scale u (f x)
  op : ∀ a : StName p R S (insert v S), (∀ i, a ≠ .hecke v hv i) → ∀ x, f (opOf X c Ψ a x) = opOf X c Ψ' a (f x)

theorem isMap_val (w : W →ₗ[R] σ) : (X.ord T δ A W).IsMap (X.ord T δ A σ) id id (w ∘ ·) := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun a _ b _ => map_add (w.compLeft _) a b, fun r a _ => map_smul (w.compLeft _) r a⟩, fun _ _ _ _ _ => rfl,
    fun _ _ f m => ?_, fun s _ f _ z a al => (congrArg w (z a (s.map_id ▸ al))).trans w.map_zero⟩
  obtain ⟨e, lc, C, c, h⟩ := (mem_ps X).1 m
  exact (mem_ps X).2 ⟨fun a b => (congrArg w (e a b)).trans (w.map_smul_of_tower ..), lc.comp w, C, c, fun a n => h a (ne_zero_of_map (f := w) n)⟩

theorem val_heckeP (w : W →ₗ[R] σ) (i) (f : GA K N → W) : w ∘ heckeP v i f = heckeP v i (w ∘ f) := funext fun a => by
  simp only [comp_apply, heckeP, Pi.smul_apply, heckeT_out, map_zsmul, map_sum]

variable (X T δ A) in
abbrev red (𝔞 : Ideal R) : (X.ord T δ A R).Ch →ₗ[R] (X.ord T δ A (R ⧸ 𝔞)).Ch := Sys.map _ _ id (𝔞.mkQ ∘ ·)

namespace Hyp
variable (H : Hyp X S T v δ A c) (H' : Hyp X S T' v δ A c)
include H

theorem isOrd {V} (le : insert v S ⊆ V) (l : IsLev p V) : X.IsOrd V (X.ord T δ A W) := .mono (.sys _ _ H.supp) (H.le.trans le) l.finite isLv_congruence_group

include H' in
theorem zeta {P} (m : (X.ord T δ A W).IsMap (X.ord T' δ A σ) id id P) (φ) (e : ∀ f ∈ X.ps W T δ, locOp {v} φ f = P f) {V la} (le : insert v S ⊆ V)
    (l : IsLev p V) (h : IsClassFn V la) (x) :
    (X.ord T δ A W).map (X.ord T' δ A σ) id P (X.zeta V c la _ x) = X.zeta V c la _ (Sys.map _ _ id P x) := by
  have m' : (X.ord T δ A W).IsMap (X.ord T' δ A σ) id id (locOp {v} φ) := ⟨m.act,
    fun s n => ⟨fun f a g b => by rw [e f a, e g b, e _ (add_mem a b), (m.lin s n).add f a g b],
      fun r f a => by rw [e f a, e _ (Submodule.smul_mem _ r a), (m.lin s n).smul r f a]⟩,
    fun γ s n f a => by rw [e f a, e _ ((X.valid_sys (A := A)).sub_act γ s f a), m.eqv γ s n f a],
    fun s n f a => e f a ▸ m.sub s n f a, fun s n f a => e f a ▸ m.null s n f a⟩
  rw [show (X.ord T δ A W).map (X.ord T' δ A σ) id P = Sys.map _ _ id (locOp {v} φ) from Sys.hom_ext fun s _ f a => by rw [m.map_of a, m'.map_of a, e f a]]
  exact (LinearMap.congr_fun ((Side.isStdZ l H.nil H.ker h).natural (H.isOrd le l) (H'.isOrd le l) (Set.singleton_subset_iff.2 (le (.inl rfl))) m' m') x).symm

include H' in
theorem commutesOffPlace_map (hv : v ∉ S) {P} (m : (X.ord T δ A W).IsMap (X.ord T' δ A σ) id id P) (e : ∀ f a, locOp {v} (P · 1) f a = P f a)
    (hk : ∀ f ∈ X.ps W T δ, ∀ w, v ≠ w → Sph w f → ∀ i, P (heckeP w i f) = heckeP w i (P f)) : CommutesOffPlace X c hv ((X.ord T δ A W).map (X.ord T' δ A σ) id P) := by
  have h := m.isHom X.valid_sys X.valid_sys
  refine ⟨fun x => (h.comm x).symm, fun u x => by simp only [map_scale _ h.deg, add_zero], fun a g => ?_⟩
  cases a with
  | zeta V le l la h => exact H.zeta H' m _ (fun f _ => funext (e f)) le l h
  | hecke w hw i =>
    have ne : w ≠ v := by rintro rfl; exact g i rfl
    have n {T} (le : T ⊆ insert v S) : w ∉ T := fun h => (le h).elim ne hw
    exact square (X.isMap_hecke H.lev (n H.le) H.supp i) m m (X.isMap_hecke H'.lev (n H'.le) H'.supp i) fun _ f a => hk f a w ne.symm (sph_of H.lev (n H.le) a.2.1) i

theorem commutesOffPlace_reduction (hv : v ∉ S) (𝔞) : CommutesOffPlace X c hv (red X T δ A 𝔞) := H.commutesOffPlace_map H hv (isMap_val _) (by simp [locOp]) fun _ _ _ _ _ _ => val_heckeP ..

theorem red_exact (𝔞) : Surjective (red X T δ A 𝔞) ∧ ∀ x, x ∈ Sm 𝔞 _ ↔ red X T δ A 𝔞 x = 0 := by
  obtain ⟨E, e⟩ := X.exists_tensor (W := R ⧸ 𝔞) H.toIsChar H.supp
  rw [show red X T δ A 𝔞 = ((TensorProduct.quotTensorEquivQuotSMul _ 𝔞).symm ≪≫ₗ E).toLinearMap ∘ₗ Submodule.mkQ _ from Sys.hom_ext fun s _ f m => by
    rw [(isMap_val _).map_of m]; simp [e _ s f m, Algebra.smul_def, comp_def]]
  exact ⟨by simpa using Submodule.mkQ_surjective _, by simp [-TensorProduct.quotTensorEquivQuotSMul_symm_mk]⟩

theorem smul_eq {𝔞 : Ideal R} {a b : R} (e : Ideal.Quotient.mk 𝔞 a = Ideal.Quotient.mk 𝔞 b) (x : (X.ord T δ A (R ⧸ 𝔞)).Ch) : a • x = b • x := by
  obtain ⟨x, rfl⟩ := (H.red_exact 𝔞).1 x
  rw [← sub_eq_zero, ← sub_smul, ← map_smul, ← (H.red_exact 𝔞).2]
  exact Submodule.smul_mem_smul (Ideal.Quotient.eq.1 e) trivial

theorem projective : Module.Projective R (X.ord T δ A R).Ch := X.valid_sys.projective fun s _ =>
  have := (X.free_stalk H.toIsChar H.supp H.supp s).1; .of_free

theorem tot (hv : v ∉ S) : ∃ U : Tot R ⟨(Pat.ord X T δ A c).Y, (Pat.ord X T δ A c).op (p := p) (S := S) (S' := insert v S)⟩ (X.ord T δ A R).Ch,
    (∀ x, U.d x = d x) ∧ (∀ a, (v ∈ T → ∀ i, a ≠ .hecke v hv i) → U.op a = opOf X c _ a) ∧
      ∀ i x, U.inc i (U.pr i x) = Sys.scale _ (fun n => if n = -i then 1 else 0) x := by
  obtain ⟨U, a, b, e⟩ := exists_tot (Pat.isDG_ordinaryChains X T δ A) (op := (Pat.ord X T δ A c).op (p := p) (S := S) (S' := insert v S))
    (o := fun a => if IsHom 0 (opOf X c (X.ord T δ A R) a) then opOf X c _ a else 0)
    (fun a => by split_ifs with h; exacts [h, ⟨fun _ _ _ => zero_mem _, fun _ => map_zero _⟩]) fun a => by
      refine .trans (b := (Pat.isDG_ordinaryChains X T δ A).toHom _ (opOf X c _ a)) (by cases a <;> rfl) ?_
      split_ifs with h
      exacts [rfl, by rw [IsDifferentialGraded.toHom_zero, IsDifferentialGraded.toHom, dif_neg h]]
  refine ⟨U, a, fun a g => (congrFun b a).trans (if_pos ?_), e⟩
  cases a with
  | zeta V le l la h => exact (Side.isStdZ l H.nil H.ker h).isHom (H.isOrd le l)
  | hecke w hw i => exact (X.isMap_hecke H.lev (fun h => (H.le h).elim (by rintro rfl; exact g h i rfl) hw) H.supp i).isHom X.valid_sys X.valid_sys

end Hyp

variable (H : Hyp X S S v δ A c) (H' : Hyp X S (insert v S) v δ A c) (hv : v ∉ S)
include H hv

theorem op_hecke (a : StName p R S (insert v S)) (i x) : opOf X c (X.ord S δ A R) a (hecke v i _ x) = hecke v i _ (opOf X c _ a x) := by
  have m {w} (hw : w ∉ S) := X.isMap_hecke (π := X.principalSeriesAt R S δ) H.lev hw H.supp
  cases a with
  | zeta V le l la h => exact (H.zeta H (m hv i) (hp R v i · 1) (fun f a => funext fun g => by
      simp only [(sph_of H.lev hv a.2.1).heckeP R, locOp, hp_apply, one_mul, part_singleAt₂, Set.mem_singleton, if_true]) le l h x).symm
  | hecke w hw j => exact square (m hv i) (m hw j) (m hw j) (m hv i) (fun _ f a => (heckeP_comm H.lev hw hv j i a).1) x

variable {y : Fin N → R} (hy : ∀ i, y i - δ i (unif v) ∈ diamondIdeal v δ)

include hy in
theorem red_kos {𝔞} (le : diamondIdeal v δ ≤ 𝔞) (i : Fin N) (x) : red X S δ A 𝔞 (hecke v (i + 1) _ x - cf y (i + 1) • x) = kosOp X S v δ _ A i (red X S δ A 𝔞 x) := by
  rw [map_sub, map_smul, H.smul_eq (b := cf (fun j => (δ j (unif v) : R)) (i + 1)) (by simp only [map_signedEsymm, fun j => Ideal.Quotient.eq.2 (le (hy j))])]
  exact congrArg (· - _) (square (X.isMap_hecke H.lev hv H.supp _) (isMap_val _) (isMap_val _) (X.isMap_hecke H.lev hv H.supp _) (fun _ _ _ => val_heckeP ..) x)

include H'

theorem exists_lift : ∃ α : (X.ord S δ A R).Ch →ₗ[R] _, ∀ 𝔞, diamondIdeal v δ ≤ 𝔞 → ∀ x, red X (insert v S) δ A 𝔞 (α x) = raiseLevelChains X S v δ _ A (red X S δ A 𝔞 x) := by
  have := H.projective
  obtain ⟨α, e⟩ := lift_range (red X (insert v S) δ A (diamondIdeal v δ)) (raiseLevelChains X S v δ _ A ∘ₗ red X S δ A _) fun _ => (H'.red_exact _).1 _
  refine ⟨α, fun 𝔞 le x => ?_⟩
  have m {𝔞} (le : diamondIdeal v δ ≤ 𝔞) := isMap_raise (Λ := R ⧸ 𝔞) H.lev hv H.toIsChar H.supp (le.trans 𝔞.mk_ker.ge)
  have w := Ideal.Quotient.factorₐ R le
  have r (T) : red X T δ A 𝔞 = Sys.map _ _ id (w.toLinearMap ∘ ·) ∘ₗ red X T δ A (diamondIdeal v δ) := Sys.hom_ext fun s n f a => by
    rw [LinearMap.comp_apply, (isMap_val _).map_of a, (isMap_val _).map_of a, (isMap_val _).map_of ((isMap_val _).sub s n f a), List.map_id, List.map_id]
    exact congrArg _ (funext fun _ => (w.commutes _).symm)
  simp only [r, LinearMap.comp_apply, e]
  exact square (m le_rfl) (isMap_val _) (isMap_val _) (m le) (fun _ f a => raise_map H.lev hv a w) _

include hy in
theorem isRaise : Pat.IsRaise p hv y (diamondIdeal v δ) (2 * expo N + 3) (Pat.ord X S δ A c) (Pat.ord X (insert v S) δ A c) := by
  have := H.projective
  have := H'.projective
  obtain ⟨U, ud, uo, ue⟩ := H.tot hv
  obtain ⟨V, vd, vo, ve⟩ := H'.tot hv
  obtain ⟨α, e⟩ := exists_lift H H' hv
  replace uo (a) := uo a (absurd · hv)
  have co := H.commutesOffPlace_map H' hv (isMap_raise (Λ := R ⧸ diamondIdeal v δ) H.lev hv H.toIsChar H.supp Ideal.mk_ker.ge) (by simp [locOp, raise, part_singleAt₂])
    fun _ m _ => raise_hecke H.lev hv m
  have r := H.commutesOffPlace_reduction hv (diamondIdeal v δ)
  have r' := H'.commutesOffPlace_reduction hv (diamondIdeal v δ)
  have mor : IsMor (diamondIdeal v δ) U V (fun a => ∀ i, a ≠ .hecke v hv i) α := by
    refine ⟨fun x => ?_, fun a g x => ?_, fun i x => ?_⟩ <;> rw [(H'.red_exact _).2, map_sub, sub_eq_zero, e _ le_rfl]
    · rw [ud, vd, r.d, r'.d, co.d, e _ le_rfl]
    · rw [uo, vo a fun _ => g, r.op a g, r'.op a g, co.op a g, e _ le_rfl]
    · rw [ue, ve, r.scale, r'.scale, co.scale, e _ le_rfl]
  obtain ⟨𝔟, hb⟩ : ∃ 𝔟, Ideal.span {(p : R)} ⊔ diamondIdeal v δ = 𝔟 := ⟨_, rfl⟩
  have le : diamondIdeal v δ ≤ 𝔟 := le_sup_right.trans hb.le
  have := Fact.mk (diamondIdeal_fg H'.toIsChar)
  have : Fact 𝔟.FG := ⟨hb ▸ Submodule.FG.sup (Submodule.fg_span_singleton _) this.1⟩
  obtain ⟨alm, onto⟩ := almost_chains (Λ := R ⧸ 𝔟) H.toIsChar hv H.supp (le.trans 𝔟.mk_ker.ge) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.eq_zero_iff_mem.2 (hb.le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))))
  have dy {T} (H : Hyp X S T v δ A c) (x : (X.ord T δ A (R ⧸ 𝔟)).Ch) : disc y • x = (disc fun j => (δ j (unif v) : R)) • x :=
    H.smul_eq (by simp only [disc, map_prod, map_sub, fun j => Ideal.Quotient.eq.2 (le (hy j))]) x
  simp only [← dy H'] at onto
  replace alm := alm.congr (dy H)
  obtain ⟨L, kos, α, β, k⟩ := exists_close (fun i : Fin N => .hecke v hv (i + 1)) (fun i => cf y (i + 1)) le mor
    (fun i x => by rw [uo, ud, ud]; exact ((X.isMap_hecke H.lev hv H.supp _).isHom X.valid_sys X.valid_sys).comm x)
    (fun a i => by simp only [uo]; exact op_hecke H hv a _)
    (fun i x => by rw [(H'.red_exact _).2, e _ le_rfl, uo, opOf, red_kos H hv hy le_rfl]; exact raiseLevelChains_kosOp H.toIsChar hv H.supp Ideal.mk_ker.ge ..)
    (fun y => ((H.red_exact 𝔟).1.exists.1 (onto (red X _ δ A 𝔟 y))).imp fun x h => by rwa [(H'.red_exact _).2, map_sub, sub_eq_zero, e _ le, map_smul])
    _ (H.red_exact 𝔟).1 (H.red_exact 𝔟).2 alm (fun i => by rw [uo]; exact red_kos H hv hy le i) fun x h => by rwa [(H'.red_exact _).2, e _ le] at h
  subst hb
  refine ⟨L, α, β, ?_, k⟩
  simp only [coeff_prod_one_sub_C_mul_X, ← List.map_coe_finRange_eq_range, List.map_map]
  exact kos

omit H H'

theorem isRaise_unit (lev : IsLev p S) (ch : IsChar p (insert v S) δ) (hA : X.IsSupp S A) (ker : X.IsKernel c) {u : (Af K)ˣ} (hu : IsSUnit ∅ u) :
    Pat.IsRaise p hv (fun i => (δ i (unif v * part {v} u) : R)) (diamondIdeal v δ) (2 * expo N + 3) (Pat.ord X S δ A c) (Pat.ord X (insert v S) δ A c) :=
  isRaise ⟨⟨lev, ch.nil, smooth_part ch (S.subset_insert v)⟩, S.subset_insert v, hA, ker⟩ ⟨ch, le_rfl, fun I m J h => hA I m J fun w k => h w (.inr k), ker⟩ hv
    fun i => by rw [map_mul, Units.val_mul, ← mul_sub_one]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨u, i, hu, rfl⟩)

omit hv in
variable (p N) in
theorem stageLevel : Pat.StageLevel p N (2 * expo N + 3) := fun _ _ _ _ _ _ _ _ _ hv _ _ _ lev ch hA ker => by
  simpa only [map_one, mul_one, diamondIdeal] using isRaise_unit hv lev ch hA ker (u := 1) fun _ _ => map_one _

end ArtinAllFields.Tm
