import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Stage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Measure
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Pole
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ValueDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Th
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (frob)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev unif)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}
  {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫)

theorem nil_st (Λ : Type) [CommRing Λ] [IsLocalRing Λ] (h : (p : Λ) ∈ maximalIdeal Λ) (j) : IsNilpotent (p : Sh.TruncatedStageRing Λ j) :=
  ⟨j + 1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow h _)⟩

theorem low_limCl (h : S ≤ T) (a) : low h (𝔫.limCl T a) = 𝔫.limCl S a := by
  obtain ⟨g, e, -⟩ := 𝔫.exists_artin a; rw [e, e, low_toCl]

theorem continuous_units (f : ℤ_[p]ˣ →* Multiplicative ℤ_[p]) : Continuous f := continuous_of_continuousAt_one f fun s m => by
  obtain ⟨U, le⟩ := IsFiniteZpModule.exists_openSubgroup (f.map_one ▸ m)
  obtain ⟨j, o⟩ := IsFiniteZpModule.exists_pow_mem U
  have z := NeZero.ne (p ^ j)
  generalize p ^ j = q at o z
  refine ((Units.continuous_val.tendsto (1 : ℤ_[p]ˣ)).eventually (eventually_norm_sub_lt _ (pow_pos (norm_pos_iff.2 ((Nat.cast_ne_zero (R := ℤ_[p])).2 z)) 2))).mono fun u h => ?_
  obtain ⟨y, e, -⟩ := hensels_lemma (p := p) (F := Polynomial.X ^ q - Polynomial.C u.1) (a := 1) (by simpa [norm_sub_rev, Polynomial.derivative_X_pow] using h)
  replace e : y ^ q = u := by simpa [sub_eq_zero] using e
  obtain ⟨y, rfl⟩ := (isUnit_pow_iff z).1 (e ▸ u.isUnit)
  obtain rfl : y ^ q = u := Units.ext e
  exact le (by rw [map_pow]; exact o _)

variable (𝔫) in
theorem bin_lim {A : Type} [CommRing A] [Algebra ℤ_[p] A] (nil : IsNilpotent (p : A)) {v} (h : v ∉ S.primes) (i t : ℕ) :
    ∀ᶠ m in NatHyperfilter, algebraMap ℤ_[p] A (bin (ArtinAllFields.Cx.eps p .univ ℤ_[p] (unif (𝔫.pl v m)) ^ i) t) = algebraMap _ _ (bin (F.ε (frob v) ^ i) t) := by
  have l := continuous_toAdd.comp (continuous_units (unitLog₂ (p := p)))
  replace l : Continuous (bin (p := p) · t) := ((PadicInt.continuous_choose t).comp l).congr (by simp [bin])
  obtain ⟨j, z⟩ := nil
  filter_upwards [(tendsto_sub_nhds_zero_iff.2 ((l.tendsto _).comp ((tendsto_eps 𝔫 h).pow i))).eventually_mem ((IsFiniteZpModule.isClopen_dvd j).2.mem_nhds (dvd_zero _))] with m d
  simpa [z, sub_eq_zero] using map_dvd (algebraMap ℤ_[p] A) d

theorem X_fixed : ∀ w ∈ 𝔬.X, w.IsFixed := fun w m => ((𝔬.mem_X w).1 m).imp fun _ => And.right

theorem adm_fixed {c : ThetaCoefficientIndex F} (h : Mod 𝔬.X c.S) {L} (lev : IsLev p L) (le : L ⊆ 𝔫.lev c.S 0) : Adm 𝔬 L (𝔫.lev c.S 0) fun a => 𝔫.limCl c.S (fun _ => a) / c.g ∈ c.U :=
  ⟨lev, le, (𝔫.isLev _ 0).finite, 𝔫.lev_mono _ h.le 0, by
    have := cls_comp (cls_fixed 𝔫 h.fixed c.U) (· = ↑c.g); simp only [QuotientGroup.eq_iff_div_mem] at this; exact this⟩

theorem pow_fixed {U : OpenSubgroup S.LevelClassGroup} {e : ℕ} (h : ∀ a : S.LevelClassGroup, a ^ e ∈ U) (g) (a b : (Af 𝔫.K)ˣ) :
    𝔫.limCl S (fun _ => a * b ^ e) / g ∈ U ↔ 𝔫.limCl S (fun _ => a) / g ∈ U := by
  rw [show (fun _ : ℕ => a * b ^ e) = (fun _ => a) * (fun _ => b) ^ e from rfl, map_mul, map_pow, mul_div_right_comm, mul_mem_cancel_right (h _)]

theorem raw_op_mem_polar (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] {c : ThetaCoefficientIndex F} (h : Mod 𝔬.X c.S) {L} (lev : IsLev p L) (le : L ⊆ 𝔫.lev c.S 0) {e : ℕ}
    (ex : ∀ a : c.S.LevelClassGroup, a ^ p ^ e ∈ c.U) {k} (l : c.k < k) : 𝔬.raw.op A n L c ∈ polar 𝔬 A n L e k :=
  Ideal.subset_span (.inr ⟨_, _, 1, c.k, by rw [op_eq, coeffReading_one], adm_fixed 𝔬 h lev le, pow_fixed ex _, l⟩)

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] {c : ThetaCoefficientIndex F} {L : Set (Pl 𝔫.K)}

theorem zet_op_eq_push_raw_op : 𝔬.patchedTheta.op A n L c = (𝔬.raw.op (Im p A) n L c).push (Im.ι p A) L := rfl

theorem op_over {φ : A →+* A} (h : ∀ w : Witt p, φ (algebraMap _ _ w) = algebraMap _ _ w) : (𝔬.patchedTheta.op A n L c).Over φ (𝔬.patchedTheta.op A n L c) := by
  rw [zet_op_eq_push_raw_op]; exact over_push _ (Im.comp_ι h)

variable (nil : IsNilpotent (p : A)) (h : Mod 𝔬.X c.S) (lev : IsLev p L) (le : L ⊆ 𝔫.lev c.S 0)
include h lev le

theorem op_eq_zop_witt_image : 𝔬.patchedTheta.op A n L c = stageThetaOperator 𝔫.X L (𝔫.lev c.S 0) (ker (𝔬.nonempty_cyc (Im p A) (Im.nil nil)).some n)
    (fn (Im p A) fun a => 𝔫.limCl c.S (fun _ => a) / c.g ∈ c.U) ((Im.ι p A).toAddMonoidHom.comp (LaurentRing₃.coeff c.k)) := by
  rw [zet_op_eq_push_raw_op, op_eq, gop_eq_zop_ker (Im.nil nil), push_zop_eq_zop_comp ((adm_fixed 𝔬 h lev le).isZeta (Im.nil nil) _ n) le _ _ le_rfl]

include nil

theorem op_null : (𝔬.patchedTheta.op A n L c - 𝔬.raw.op A n L c).Null := by
  have := (adm_fixed 𝔬 h lev le).push (n := n) (Im.nil nil) (Im.ι p A) (Im.ι_comp p A) 1 c.k
  rw [coeffReading_one, coeffReading_one] at this
  rwa [zet_op_eq_push_raw_op, op_eq, op_eq]

theorem op_polar {e : ℕ} (ex : ∀ a : c.S.LevelClassGroup, a ^ p ^ e ∈ c.U) {k} (l : c.k < k) : 𝔬.patchedTheta.op A n L c ∈ polar 𝔬 A n L e k :=
  ((polar 𝔬 A n L e k).sub_mem_iff_left (raw_op_mem_polar 𝔬 A h lev le ex l)).1 (Ideal.subset_span (.inl (op_null 𝔬 nil h lev le)))

theorem op_hecke (v i) : (𝔬.patchedTheta.op A n L c * Sh.Oper.hecke _ _ v i - Sh.Oper.hecke _ _ v i * 𝔬.patchedTheta.op A n L c).Null := by
  have e {A : Type 1} [Ring A] (b a h : A) : 1 * (a - b) * h + -h * (a - b) * 1 + (b * h - h * b) = a * h - h * a := by noncomm_ring
  have z := op_null (n := n) 𝔬 nil h lev le
  rw [← e (𝔬.raw.op A n L c)]
  exact ((z.sandwich _ _).add (z.sandwich _ _)).add (by rw [op_eq]; exact (adm_fixed 𝔬 h lev le).hecke nil _ v i)
end

theorem adm_cls (l : 𝔬.X ⊔ S ≤ T) (U : OpenSubgroup T.LevelClassGroup) (q m) : Adm 𝔬 (𝔫.lev S m) (𝔫.lev T m) (cls 𝔫 U m · = q) :=
  ⟨𝔫.isLev S m, 𝔫.lev_mono _ (le_sup_right.trans l) m, (𝔫.isLev T m).finite, lev_fixed 𝔫 (X_fixed 𝔬) m ▸ 𝔫.lev_mono _ (le_sup_left.trans l) m, cls_comp (cls_fn 𝔫 U m) (· = q)⟩

theorem isSeq {c : ThetaCoefficientIndex F} {c'} (l : 𝔬.X ⊔ S ≤ c.S) (h : c.Terms c') : 𝔬.patchedTheta.IsSeq S c' :=
  ((stages_const (fixedField 𝔫) (X_fixed 𝔬)).mod (fixedField 𝔫) h.stages (le_sup_left.trans l)).and
    ((lev_stages 𝔫 h.stages).mono fun m e => (𝔫.lev_mono _ (le_sup_right.trans l) m).trans e.ge)

theorem ae {P : StageIndex₂ → Prop} (h : ∀ j, ∀ᶠ m in NatHyperfilter, P (j, m)) : ∀ᶠ i in StageUltrafilter₃, P i := Pat.eventually_stageUltrafilter_iff.2 (.of_forall h)

variable {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [CommRing R] [IsCNL R] [PComplete p R] {𝔣 : RankInduction₂.Frame W n S} {θ : 𝔣.Ops 𝔫 → R} {g : RankInduction₂.𝕋 (OO W) F n →+* R}
  {Z Z' : 𝔣.Ops 𝔫} {r r' : R}

variable (𝔣) in
theorem p_mem : ¬ IsUnit (p : 𝔣.Λ) := fun u => IsScal.p_mem (O := W) (map_natCast (MvPowerSeries.constantCoeff (σ := Fin 𝔣.r) (R := W)) p ▸ u.map _)

variable (θ Z r) in
def Val : Prop := Central 𝔫 Z ∧ θ Z = r

variable (θ) in
structure Laws (H : F.Prime → Polynomial R) : Prop where
  add : ∀ Z Z', Central 𝔫 Z → Central 𝔫 Z' → θ (Z + Z') = θ Z + θ Z'
  mul : ∀ Z Z', Central 𝔫 Z → Central 𝔫 Z' → θ (Z * Z') = θ Z * θ Z'
  scalar : ∀ c : ℤ_[p], θ (fun i => algebraMap (Sh.TruncatedStageRing 𝔣.Λ i.1) _ (algebraMap _ _ c)) = padicIntHom p R c
  hecke : ∀ w ∉ S.primes, ∀ i, θ (𝔫.hecke _ S _ w i) = (H w).coeff i
  small : ∀ e e' : ℕ, ∃ k, ∀ Z, Central 𝔫 Z → (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Z i ∈ polar 𝔬 (Sh.TruncatedStageRing 𝔣.Λ i.1) n (𝔫.lev S i.2) e' k) → θ Z ∈ maximalIdeal R ^ e

theorem laws (dp : S.IsDeep) (v : IsOpChar 𝔣 𝔫 g θ) : Laws 𝔬 θ (eig 𝔣 g).hecke where
  add := v.add
  mul := v.mul
  scalar c := (v.scalar (algebraMap _ _ c)).trans (RingHom.congr_fun (padicIntHom_unique (g.comp (𝔣.x.comp (algebraMap ℤ_[p] _)))) c)
  hecke w h i := by
    obtain ⟨m, e⟩ := (𝔫.mem_lev S w).exists
    have t : ¬ Gal.Wild w := fun k => h (e.1 ((𝔫.isLev S m).wild ((𝔫.stagePlace_wild w m).1.2 k)))
    simp only [eig, dif_neg t, Polynomial.coeff_map]; exact v.hecke ⟨w, t⟩ i h
  small e e' := let ⟨l, h⟩ := v.cont e; (exists_polar_htpy_sop_zero 𝔬 𝔣.small dp (p_mem 𝔣) l e').imp fun _ k Z a b => h Z a (k Z b)

variable {H : F.Prime → Polynomial R} (v : Laws 𝔬 θ H)

namespace Val
variable {𝔬}
include v

theorem add (a : Val θ Z r) (b : Val θ Z' r') : Val θ (fun i => Z i + Z' i) (r + r') :=
  ⟨fun w k => ((a.1 w k).and (b.1 w k)).mono fun _ h => by rw [add_mul, mul_add, add_sub_add_comm]; exact h.1.add h.2, a.2 ▸ b.2 ▸ v.add _ _ a.1 b.1⟩

theorem mul (a : Val θ Z r) (b : Val θ Z' r') : Val θ (fun i => Z i * Z' i) (r * r') :=
  have e {A : Type 1} [Ring A] (a b h : A) : a * (b * h - h * b) * 1 + 1 * (a * h - h * a) * b = a * b * h - h * (a * b) := by noncomm_ring
  ⟨fun w k => ((a.1 w k).and (b.1 w k)).mono fun _ h => by rw [← e]; exact (h.2.sandwich _ _).add (h.1.sandwich _ _), a.2 ▸ b.2 ▸ v.mul _ _ a.1 b.1⟩

theorem scalar (c : ℤ_[p]) : Val θ (fun i => algebraMap (Sh.TruncatedStageRing 𝔣.Λ i.1) _ (algebraMap _ _ c)) (padicIntHom p R c) :=
  ⟨fun _ _ => .of_forall fun _ => by rw [Algebra.commutes, sub_self]; exact Sh.Oper.null_zero, v.scalar c⟩

theorem smul (a : Val θ Z r) (c : ℤ_[p]) : Val θ (fun i => algebraMap _ (Sh.TruncatedStageRing 𝔣.Λ i.1) c • Z i) (padicIntHom p R c * r) := by
  simp only [Algebra.smul_def]; exact (scalar v c).mul v a

theorem sub (a : Val θ Z r) (b : Val θ Z' r') : Val θ (fun i => Z i - Z' i) (r - r') := by
  simpa only [Pi.neg_apply, Pi.one_apply, map_neg, map_one, neg_one_mul, sub_eq_add_neg] using a.add v ((scalar v (-1)).mul v b)

theorem sum {ι : Type} (s : Finset ι) {Z : ι → 𝔣.Ops 𝔫} {r : ι → R} (a : ∀ t, Val θ (Z t) (r t)) : Val θ (fun i => ∑ t ∈ s, Z t i) (∑ t ∈ s, r t) := by
  induction s using Finset.induction with
  | empty => simpa only [Pi.zero_apply, map_zero, Finset.sum_empty] using scalar v 0
  | insert t s m ih => simp only [Finset.sum_insert m]; exact (a t).add v ih

theorem hecke {w} (h : w ∉ S.primes) (i) : Val θ (𝔫.hecke _ S _ w i) ((H w).coeff i) :=
  ⟨fun _ _ => .of_forall fun _ => by rw [Sh.Num.hecke, Sh.ExactFreeChains.hecke_comm (𝔫.isLev S _), sub_self]; exact Sh.Oper.null_zero, v.hecke w h i⟩
end Val

theorem central {c} (h : 𝔬.patchedTheta.IsSeq S c) : Central 𝔫 (𝔬.patchedTheta.seq 𝔣 c) := fun w k => ae fun j => h.mono fun m h => by
  simp only [OperatorMeasure.seq]; exact op_hecke 𝔬 (nil_st _ (p_mem 𝔣) j) h.1 (𝔫.isLev S m) h.2 w k

variable (𝔣) in
def can (U : OpenSubgroup T.LevelClassGroup) (q : T.LevelClassGroup ⧸ U.toSubgroup) (k : ℤ) : 𝔣.Ops 𝔫 := fun i => idelicThetaOperator 𝔬 _ n _ (𝔫.lev T i.2) (cls 𝔫 U i.2 · = q) (LaurentRing₃.coeff k)

theorem seq_eq_can {c : ThetaCoefficientIndex F} {c'} (h : c.Terms c') (j) : ∀ᶠ m in NatHyperfilter, 𝔬.raw.seq 𝔣 c' (j, m) = can 𝔬 𝔣 c.U c.g c.k (j, m) := by
  filter_upwards [lev_stages 𝔫 h.stages, cls_terms 𝔫 h] with m a b
  simp only [OperatorMeasure.seq, op_eq, can, a, b, h.k]

variable (θ) in
theorem val_can (l : 𝔬.X ⊔ S ≤ T) (U : OpenSubgroup T.LevelClassGroup) (q k) : Val θ (can 𝔬 𝔣 U q k) (θ (can 𝔬 𝔣 U q k)) :=
  ⟨fun w k => .of_forall fun i => (adm_cls 𝔬 l U q i.2).hecke (nil_st _ (p_mem 𝔣) i.1) _ w k, rfl⟩

include v

theorem small (e e' : ℕ) : ∃ k, ∀ Z r, Val θ Z r → (∀ j, ∀ᶠ m in NatHyperfilter, Z (j, m) ∈ polar 𝔬 (Sh.TruncatedStageRing 𝔣.Λ j) n (𝔫.lev S m) e' k) → r ∈ maximalIdeal R ^ e :=
  (v.small e e').imp fun _ h Z _ a b => a.2 ▸ h Z a.1 (ae b)

theorem val_null (a : Val θ Z r) (b : Val θ Z' r') (h : ∀ j, ∀ᶠ m in NatHyperfilter, (Z (j, m) - Z' (j, m)).Null) : r = r' :=
  sub_eq_zero.1 (Iwasawa.Adic.eq_zero (maximalIdeal R) fun e => let ⟨_, k⟩ := small 𝔬 v e 0
    k _ _ (a.sub v b) fun j => (h j).mono fun _ e => Ideal.subset_span (.inl e))

theorem val_eq (a : Val θ Z r) (b : Val θ Z' r') (h : ∀ j, ∀ᶠ m in NatHyperfilter, Z (j, m) = Z' (j, m)) : r = r' :=
  val_null 𝔬 v a b fun j => (h j).mono fun _ e => by rw [e, sub_self]; exact Sh.Oper.null_zero

theorem isSys_iff {Θ} : 𝔬.patchedTheta.IsSys 𝔣 θ Θ ↔ ∀ T, 𝔬.X ⊔ S ≤ T → ∀ U (g : T.LevelClassGroup) k, co (Θ T) U g k = θ (can 𝔬 𝔣 U g k) := by
  have {c : ThetaCoefficientIndex F} {c'} (l : 𝔬.X ⊔ S ≤ c.S) (h : c.Terms c') := val_null 𝔬 v ⟨central 𝔬 (isSeq 𝔬 l h), rfl⟩ (val_can 𝔬 θ l c.U c.g c.k) fun j => by
    filter_upwards [seq_eq_can (𝔣 := 𝔣) 𝔬 h j, isSeq 𝔬 l h] with m e s
    rw [← e]; simp only [OperatorMeasure.seq]; exact op_null 𝔬 (nil_st _ (p_mem 𝔣) j) s.1 (𝔫.isLev S m) s.2
  refine ⟨fun h T l U g k => ?_, fun h c _ l t => (h c.S l c.U c.g c.k).trans (this (c := c) l t).symm⟩
  obtain ⟨c, t⟩ := ThetaCoefficientIndex.exists_terms (fixedField 𝔫) ⟨T, U, g, k⟩
  exact (h ⟨T, U, g, k⟩ c l t).trans (this (c := ⟨T, U, g, k⟩) l t)

theorem exists_co (T) (l : 𝔬.X ⊔ S ≤ T) : ∃ Θ : 𝔸 R T.LevelClassGroup, ∀ U (g : T.LevelClassGroup) k, co Θ U g k = θ (can 𝔬 𝔣 U g k) := by
  have (U : OpenSubgroup T.LevelClassGroup) := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  refine exists_meas (fun U q k => θ (can 𝔬 𝔣 U q k)) (fun U q e => ?_) fun U V s q k h => ?_
  · obtain ⟨e', o⟩ := IsFiniteZpModule.exists_pow_mem U
    replace o : ∀ x : T.LevelClassGroup ⧸ U.toSubgroup, x ^ p ^ e' = 1 := QuotientGroup.forall_mk.2 fun x => (QuotientGroup.eq_one_iff _).2 (o x)
    obtain ⟨k₀, h⟩ := small 𝔬 v e e'
    exact (eventually_lt_atBot k₀).mono fun k lt => h _ _ (val_can 𝔬 θ l U q k) fun j => .of_forall fun m =>
      Ideal.subset_span (.inr ⟨_, _, 1, k, by rw [coeffReading_one]; rfl, adm_cls 𝔬 l U q m, fun a b => by rw [map_mul, map_pow, o, mul_one], lt⟩)
  have : ∀ᶠ m in NatHyperfilter, ∀ a, cls 𝔫 V m a = q ↔ cls 𝔫 U m a ∈ s := Fld.eventually_forall fun a => by
    filter_upwards [cls_lim 𝔫 U a, cls_lim 𝔫 V a] with m x y; rw [x, y, h]
  refine val_eq 𝔬 v (val_can 𝔬 θ l V q k) (.sum v s fun x => val_can 𝔬 θ l U x k) fun j => this.mono fun m e => ?_
  simp only [can, e]; exact (adm_cls 𝔬 l V q m).sum (nil_st _ (p_mem 𝔣) j) _ (cls_fn 𝔫 U m) s

theorem step {Θ} (h : 𝔬.patchedTheta.IsSys 𝔣 θ Θ) {x : MatRep F.G (Fin (n + 1)) R} (hx : ∀ v ∉ S.primes, H v = (x (frob v)).charpolyRev)
    {T' w} (l : 𝔬.X ⊔ S ≤ T) (l' : T ≤ T') (nw : w ∉ T.primes) (ins : T'.primes = insert w T.primes) : Step x Θ l' w := fun U c k e => by
  obtain ⟨e', o⟩ := IsFiniteZpModule.exists_pow_mem U
  replace o : ∀ x : T.LevelClassGroup ⧸ U.toSubgroup, x ^ p ^ e' = 1 := QuotientGroup.forall_mk.2 fun x => (QuotientGroup.eq_one_iff _).2 (o x)
  obtain ⟨k₀, sm⟩ := small 𝔬 v e e'
  have ns : w ∉ S.primes := fun m => nw (le_iff.1 (le_sup_right.trans l) m)
  rw [isSys_iff 𝔬 v] at h
  filter_upwards [eventually_gt_atTop (k - k₀).toNat] with N lt
  simp only [h T l, h T' (l.trans l'), ← hx w ns]
  refine sm _ _ ((val_can 𝔬 θ (l.trans l') _ _ _).sub v (.sum v _ fun i => .sum v _ fun t => ((Val.hecke v ns i).mul v (val_can 𝔬 θ l _ _ _)).smul v _)) fun j => ?_
  have nil := nil_st _ (p_mem 𝔣) j
  have : ∀ᶠ m in NatHyperfilter, ∀ a, cls 𝔫 (U.comap (low l').toMonoidHom (low l').continuous) m a = c ↔ cls 𝔫 U m a = low l' c := Fld.eventually_forall fun a => by
    filter_upwards [cls_lim 𝔫 U a, cls_lim 𝔫 (U.comap (low l').toMonoidHom (low l').continuous) a] with m x y
    rw [x, y, QuotientGroup.eq_iff_div_mem, QuotientGroup.eq_iff_div_mem, ← low_limCl l', ← map_div]; rfl
  filter_upwards [this, cls_lim 𝔫 U fun m => unif (𝔫.pl w m), 𝔫.mem_lev T w,
    (Finset.range (n + 2)).eventually_all.2 fun i _ => (Finset.range N).eventually_all.2 fun t _ => bin_lim 𝔫 nil nw i t] with m a b d bn
  refine Set.mem_of_eq_of_mem (congrArg₂ _ ?_ (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun t ht => ?_))
    ((adm_cls 𝔬 l U (low l' c) m).euler (n := n) nil (mt d.1 nw) (e := e') (m := N) (fun a b => by rw [map_mul, map_pow, o, mul_one]) (k := k) (k₀ := k₀) (by omega))
  · simp only [can, a, show 𝔫.lev T' m = insert (𝔫.pl w m) (𝔫.lev T m) by simp only [Sh.Num.lev, ins, Finset.coe_insert, Set.image_insert_eq]]
  · rw [← bn i hi t ht]
    simp only [can, bin, Sh.Num.hecke, map_mul, map_pow, b, limCl_unif 𝔫 nw, QuotientGroup.mk_div, QuotientGroup.mk_pow, eq_div_iff_mul_eq']

end ArtinAllFields.EF.MC.Th
