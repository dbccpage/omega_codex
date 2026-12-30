import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Zeta
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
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

section
open Sh Sh.ExactFreeChains Sh.Oper ArtinAllFields.Cx
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr
variable {N : ℕ} [NeZero N] {K A R R' : Type} [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] [CommRing R] [CommRing R']
  [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] {X : Side p K} {L L' M : Set (Pl K)}
  {χ : Kˣ →* A} {c : Ker N N K A} {la la' : (Af K)ˣ → A}

variable (X L M c la) in
def stageThetaOperator (ℓ : A →+ R) : Oper N R X L := .of X L fun _ => EF.Op.coeff X M c la ℓ _

variable (h : EF.Op.IsZeta X M χ c la) (le : L ⊆ M) (ℓ ℓ' : A →+ R)
include h le

theorem ch_zop_eq_coeff : (stageThetaOperator X L M c la ℓ).ch = fun C => EF.Op.coeff X M c la ℓ (sy C) :=
  chainMap_of (fun C => h.isHom ℓ (ExactFreeChains.isOrd le h.lev C)) fun C C' _ m _ => h.natural ℓ (ExactFreeChains.isOrd le h.lev C) (ExactFreeChains.isOrd le h.lev C') le m

theorem isLinearMap_zop : IsLinearMap R (stageThetaOperator (R := R) X L M c la) := by
  have (r : R) (ℓ ℓ' : A →+ R) : stageThetaOperator X L M c la (r • ℓ + ℓ') = r • stageThetaOperator X L M c la ℓ + stageThetaOperator X L M c la ℓ' := injective_operator_ch (by
    simp only [map_add, map_smul, ch_zop_eq_coeff h le]; exact funext fun C => h.linear ℓ ℓ' (ExactFreeChains.isOrd le h.lev C) r)
  have z : stageThetaOperator (R := R) X L M c la 0 = 0 := by simpa using this 1 0 0
  exact ⟨by simpa using this 1, fun r ℓ => by simpa [z] using this r ℓ 0⟩

theorem zop_smul_add (h' : EF.Op.IsTwFn M χ la') (a : A) : stageThetaOperator X L M c (a • la + la') ℓ = stageThetaOperator X L M c la (ℓ.comp (.mulLeft a)) + stageThetaOperator X L M c la' ℓ := injective_operator_ch <| by
  rw [map_add, ch_zop_eq_coeff h le, ch_zop_eq_coeff ⟨h.1, h.2, h.3, h'⟩ le, ch_zop_eq_coeff (la := a • la + la') ⟨h.1, h.2, h.3, (h.cls.smooth.comp (a * ·)).add h'.smooth,
    fun _ _ => by simp [h.cls.princ, h'.princ]; ring, by simp +contextual [h.cls.unram, h'.unram]⟩ le]
  exact funext fun C => h.coeff_smul_add ℓ (ExactFreeChains.isOrd le h.lev C) h' a

theorem zop_smul_eq_comp_mulLeft (a : A) : stageThetaOperator X L M c (a • la) ℓ = stageThetaOperator X L M c la (ℓ.comp (.mulLeft a)) := by
  have := zop_smul_add (la' := 0) h le ℓ ⟨.const 0, by simp, by simp⟩
  have z : stageThetaOperator X L M c 0 ℓ = 0 := by simpa [show ℓ.comp (.mulLeft 1) = ℓ by ext; simp] using this 1
  simpa [z] using this a

theorem push_zop_eq_zop_comp (φ : R →+* R') (le' : L' ⊆ L) : (stageThetaOperator X L M c la ℓ).push φ L' = stageThetaOperator X L' M c la (φ.toAddMonoidHom.comp ℓ) := push_eq φ le' _ fun C C' w k x => by
  rw [ch_zop_eq_coeff h le, ch_zop_eq_coeff h (le'.trans le)]
  exact h.change ℓ (ExactFreeChains.isOrd le h.lev C) (ExactFreeChains.isOrd (le'.trans le) h.lev C') k x

theorem null_zop_commutator_hecke (lev : IsLev p L) (v i) : (stageThetaOperator X L M c la ℓ * Sh.Oper.hecke X L v i - Sh.Oper.hecke X L v i * stageThetaOperator X L M c la ℓ).Null := by
  by_cases hS : v ∈ L; · simp [Sh.Oper.hecke, hS, null_zero]
  by_cases hv : v ∈ M
  · convert null_zero (N := N) (R := R) (X := X) (S := L) using 1
    refine sub_eq_zero.2 (injective_operator_ch (funext fun C => ?_))
    have k := X.isMap_hecke (π := C.π) lev hS C.supp i
    have e : locOp M (heckeP v i · 1) = heckeP (N := N) (W := C.W) v i := by
      ext f a
      simp only [locOp, heckeP, Pi.smul_apply, HeckeOperators.heckeT_out, one_mul]
      refine congrArg _ (Finset.sum_congr rfl fun Z _ => ?_)
      obtain ⟨⟨_, u, _, rfl⟩, q⟩ := QuotientGroup.mk_out_eq_mul ((cong 1 K N).map (ArtinAllFields.Cx.part {v})) (HeckeOperators.put v (HeckeOperators.Dvr.rep Z))
      simp [q, HeckeOperators.part_singleAt₂, part_part, hv]
    rw [← e] at k
    have := h.natural ℓ (ExactFreeChains.isOrd le h.lev C) (ExactFreeChains.isOrd le h.lev C) le_rfl k
    rw [e] at this
    rw [map_mul, map_mul, ch_zop_eq_coeff h le, ch_hecke_eq_hecke_sy lev hS]; exact this
  have e (Z : Oper N R X M) : pushHom (.id R) le Z = Z.push (.id R) L := rfl
  have := (push_null (.id R) le (Sh.Oper.hecke X M v i * stageThetaOperator X M M c la ℓ - stageThetaOperator X M M c la ℓ * Sh.Oper.hecke X M v i) (by
    rw [null_sub, map_mul, map_mul, ch_zop_eq_coeff h le_rfl, ch_hecke_eq_hecke_sy h.lev hv]; exact h.hecke_nat ℓ hv i)).sandwich (-1) 1
  rwa [← e, map_sub, map_mul, map_mul, e, e, push_hecke _ le h.lev lev v hv, push_zop_eq_zop_comp h le_rfl _ _ le, mul_one, neg_one_mul, neg_sub] at this

theorem euler_null_zop_insert_sub_sum_hecke (lev : IsLev p L) {v} (hv : v ∉ M) :
    (stageThetaOperator X L (insert v M) c la ℓ - ∑ i ∈ Finset.range (N + 1), stageThetaOperator X L M c (fun x => la (x * unif v ^ i)) ℓ * Sh.Oper.hecke X L v i).Null := by
  have e (Z : Oper N R X M) : pushHom (.id R) le Z = Z.push (.id R) L := rfl
  have h' := h.mono (M.subset_insert v) (h.lev.finite.insert v)
  have := push_null (.id R) le (stageThetaOperator X M (insert v M) c la ℓ - ∑ i ∈ Finset.range (N + 1), stageThetaOperator X M M c (fun x => la (x * unif v ^ i)) ℓ * Sh.Oper.hecke X M v i) (by
    rw [null_sub, map_sum, ch_zop_eq_coeff h' (M.subset_insert v), Finset.sum_fn]
    simp only [map_mul, ch_zop_eq_coeff (h.translate _) le_rfl, ch_hecke_eq_hecke_sy h.lev hv]
    exact h.euler_nat ℓ hv)
  simp only [← e, map_sub, map_sum, map_mul] at this
  simp only [e, push_hecke _ le h.lev lev v hv, push_zop_eq_zop_comp (h.translate _) le_rfl _ _ le, push_zop_eq_zop_comp h' (M.subset_insert v) _ _ le] at this
  exact this
end

theorem laurent_coeff_ofPowerSeries_mul_eq_zero {A : Type} [CommRing A] (s : PowerSeries A) (f : LaurentSeries A) (k : ℤ) (z : ∀ i ≤ k, f.coeff i = 0) :
    (HahnSeries.ofPowerSeries ℤ A s * f).coeff k = 0 := by
  refine HahnSeries.coeff_mul.trans (Finset.sum_eq_zero fun x m => ?_)
  have := (Finset.mem_addAntidiagonal.1 m).2.2
  rw [PowerSeries.coeff_coe]; split_ifs; exacts [zero_mul _, by rw [z _ (by omega), mul_zero]]

theorem laurent_coeff_ofPowerSeries_mul_sub_sum {O A : Type} [CommRing O] [CommRing A] (φ : O →+* A) (s : PowerSeries O) (m : ℕ) (k : ℤ) : ∃ r : PowerSeries O, ∀ f : LaurentSeries A,
    (HahnSeries.ofPowerSeries ℤ A (s.map φ) * f).coeff k - ∑ t ∈ .range m, φ (s.coeff t) * f.coeff (k - t) = (HahnSeries.ofPowerSeries ℤ A (r.map φ) * f).coeff (k - m) := by
  obtain ⟨r, e⟩ : PowerSeries.X ^ m ∣ s - ∑ t ∈ .range m, .C (s.coeff t) * .X ^ t := PowerSeries.X_pow_dvd_iff.2 fun t l => by simp [PowerSeries.coeff_X_pow, l]
  refine ⟨r, fun f => ?_⟩
  simpa [sub_mul, Finset.sum_mul, mul_assoc, HahnSeries.coeff_single_mul] using congrArg (fun s => (HahnSeries.ofPowerSeries ℤ A (PowerSeries.map φ s) * f).coeff k) e

variable {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} {𝔬 : FieldChoices 𝔨 𝔫} {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A]
  {L M : Set (Pl 𝔫.K)} {U U' : (Af 𝔫.K)ˣ → Prop} (nil : IsNilpotent (p : A))

def ker (τ : 𝔬.Cyc A) (n : ℕ) : ArtinAllFields.Cx.Ker (n + 1) (n + 1) 𝔫.K (LaurentRing₃ A) := letI := 𝔬.alg; haveI := Fact.mk B.seven_le; τ.1.ker 𝔫.X (n + 1)
def chi (τ : 𝔬.Cyc A) : 𝔫.Kˣ →* LaurentRing₃ A := letI := 𝔬.alg; τ.1.χ

variable (A) in
def epsilonInfinity : ℤ_[p]ˣ →* LaurentRing₃ A := (algebraMap (PowerSeries (Witt p)) (LaurentRing₃ A)).toMonoidHom.comp ((Units.coeHom _).comp ((onePow (Witt p)).comp unitLog₂))

variable (A U) in
def fn (a : (Af 𝔫.K)ˣ) : LaurentRing₃ A := if U a then epsilonInfinity A (ArtinAllFields.Cx.eps p .univ ℤ_[p] (ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔫.K)ᶜ a)) else 0

theorem gop_eq_zop_ker (ℓ) : idelicThetaOperator 𝔬 A n L M U ℓ = stageThetaOperator 𝔫.X L M (ker (𝔬.nonempty_cyc A nil).some n) (fn A U) ℓ :=
  (dif_pos (𝔬.nonempty_cyc A nil)).trans (congrArg (stageThetaOperator 𝔫.X L M (ker (𝔬.nonempty_cyc A nil).some n) · ℓ)
    (funext fun _ => if_congr .rfl ((𝔬.nonempty_cyc A nil).some.2 _) rfl))

theorem cls_comp {Y Z : Type} {f : (Af 𝔫.K)ˣ → Y} (h : IsClassFn M f) (g : Y → Z) : IsClassFn M fun a => g (f a) :=
  ⟨h.1.comp g, fun x u => congrArg g (h.2 x u), fun x u m => congrArg g (h.3 x u m)⟩

namespace Adm
variable (h : Adm 𝔬 L M U) (ℓ : LaurentRing₃ A →+ A)
include h

theorem shift (t) : Adm 𝔬 L M fun a => U (a * t) := { h with
  cls := ⟨h.cls.smooth.comp_continuous (continuous_mul_const t), fun x u => by rw [mul_right_comm, h.cls.princ], fun x u m => by rw [mul_right_comm, h.cls.unram _ _ m]⟩ }

include nil

theorem isZeta (τ : 𝔬.Cyc A) (n : ℕ) : EF.Op.IsZeta 𝔫.X M (chi τ) (ker τ n) (fn A U) := by
  let := 𝔬.alg; have := Fact.mk B.seven_le
  refine (congrArg (EF.Op.IsZeta 𝔫.X M (chi τ) (ker τ n)) (funext fun a => ?_)).mp
    (τ.1.isZeta (n + 1) 𝔫.X (𝔬.isGlobal nil τ h.fin h.X) (cls_comp h.cls fun P => if P then (1 : LaurentRing₃ A) else 0))
  exact (boole_mul _ _).trans (if_congr .rfl (τ.2 _) rfl)

theorem hecke (v i) : (idelicThetaOperator 𝔬 A n L M U ℓ * Sh.Oper.hecke _ _ v i - Sh.Oper.hecke _ _ v i * idelicThetaOperator 𝔬 A n L M U ℓ).Null := by
  rw [gop_eq_zop_ker nil]; exact null_zop_commutator_hecke (h.isZeta nil _ n) h.le ℓ h.lev v i

theorem sum {Y : Type} {f : (Af 𝔫.K)ˣ → Y} (c : IsClassFn M f) (s : Finset Y) : idelicThetaOperator 𝔬 A n L M (f · ∈ s) ℓ = ∑ y ∈ s, idelicThetaOperator 𝔬 A n L M (f · = y) ℓ := by
  have z (P : Y → Prop) := isZeta nil { h with cls := cls_comp c P } (𝔬.nonempty_cyc A nil).some n
  have add (P Q : Y → Prop) := zop_smul_add (z P) h.le ℓ (z Q).cls 1
  simp only [show ℓ.comp (.mulLeft 1) = ℓ by ext; simp, one_smul] at add
  simp only [gop_eq_zop_ker nil]
  induction s using Finset.induction with
  | empty => simpa [show fn (𝔫 := 𝔫) A (fun _ => False) = 0 by ext; simp [fn]] using add (fun _ => False) fun _ => False
  | insert y s m ih =>
    rw [Finset.sum_insert m, ← ih, ← add (· = y) (· ∈ s)]; congr 1
    ext a; by_cases e : f a = y <;> simp [fn, e, m]

theorem euler {v} (hv : v ∉ M) {e m : ℕ} (ex : ∀ a b, U (a * b ^ p ^ e) ↔ U a) {k k₀ : ℤ} (l : k - m < k₀) :
    idelicThetaOperator 𝔬 A n L (insert v M) U (LaurentRing₃.coeff k) - ∑ i ∈ .range (n + 2), ∑ t ∈ .range m,
      algebraMap ℤ_[p] A ((PowerSeries.binomialSeries ℤ_[p] (unitLog₂ (ArtinAllFields.Cx.eps p .univ ℤ_[p] (unif v) ^ i)).toAdd).coeff t) •
        (Sh.Oper.hecke _ _ v i * idelicThetaOperator 𝔬 A n L M (fun a => U (a * unif v ^ i)) (LaurentRing₃.coeff (k - t))) ∈ polar 𝔬 A n L e k₀ := by
  have nul {Z Z' : Oper (n + 1) A 𝔫.X L} (h : (Z - Z').Null) : Z ≡ Z' [SMOD polar 𝔬 A n L e k₀] := SModEq.sub_mem.2 (Ideal.subset_span (.inl h))
  rw [← SModEq.sub_mem, gop_eq_zop_ker nil]
  refine (nul (euler_null_zop_insert_sub_sum_hecke (h.isZeta nil _ n) h.le _ h.lev hv)).trans (SModEq.sum fun i _ => ?_)
  have ad := h.shift (unif v ^ i)
  have z := ad.isZeta nil (𝔬.nonempty_cyc A nil).some n
  have pt : ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔫.K)ᶜ (unif v) = unif v := ArtinAllFields.Cx.Lc.idele_ext fun w => by
    have : v ∉ ArtinAllFields.Cx.wild p 𝔫.K := fun m => hv (z.lev.wild m)
    by_cases e : w = v <;> simp [e, this, unif]
  rw [show (fun x => fn A U (x * unif v ^ i)) = epsilonInfinity A (ArtinAllFields.Cx.eps p .univ ℤ_[p] (unif v) ^ i) • fn A fun a => U (a * unif v ^ i) from
    funext fun a => by simp only [fn, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, pt]; split_ifs <;> ring, zop_smul_eq_comp_mulLeft z h.le]
  generalize ArtinAllFields.Cx.eps p .univ ℤ_[p] (unif v) ^ i = u
  refine (nul (null_zop_commutator_hecke z h.le _ h.lev v i)).trans (SModEq.sub_mem.2 ?_)
  simp only [← mul_smul_comm, ← Finset.mul_sum, ← mul_sub, gop_eq_zop_ker nil]
  obtain ⟨Z, hZ⟩ : ∃ Z : (LaurentRing₃ A →+ A) →ₗ[A] Oper (n + 1) A 𝔫.X L, ∀ ℓ, stageThetaOperator 𝔫.X L M (ker (𝔬.nonempty_cyc A nil).some n) (fn A fun a => U (a * unif v ^ i)) ℓ = Z ℓ :=
    ⟨(isLinearMap_zop z h.le).mk', fun _ => rfl⟩
  simp only [hZ, ← map_smul Z, ← map_sum Z, ← map_sub Z]
  obtain ⟨r, hr⟩ := laurent_coeff_ofPowerSeries_mul_sub_sum (algebraMap _ A) (onePow (Witt p) (unitLog₂ u)).1 m k
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr ⟨M, _, r, _, ((gop_eq_zop_ker nil _).trans (hZ _)).trans (congrArg Z (AddMonoidHom.ext fun f => ?_)), ad,
    fun a b => by rw [mul_right_comm, ex], l⟩))
  have : PComplete p A := .of_isNilpotent nil
  rw [AddMonoidHom.sub_apply, AddMonoidHom.finset_sum_apply, padicIntHom_unique (algebraMap ℤ_[p] A), ← padicIntHom_unique ((algebraMap (Witt p) A).comp (padicIntHom p _))]
  exact (hr f).symm

theorem push {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] [Algebra (Witt p) A'] (φ : A →+* A') (w : φ.comp (algebraMap (Witt p) A) = algebraMap _ _) (s : PowerSeries (Witt p)) (k) :
    ((idelicThetaOperator 𝔬 A n L M U (rd A s k)).push φ L - idelicThetaOperator 𝔬 A' n L M U (rd A' s k)).Null := by
  have nil' : IsNilpotent (p : A') := by simpa using nil.map φ
  obtain ⟨Φ, co, al⟩ : ∃ Φ : LaurentRing₃ A →+* LaurentRing₃ A', φ.toAddMonoidHom.comp (LaurentRing₃.coeff k) = (LaurentRing₃.coeff k).comp Φ.toAddMonoidHom ∧
      ∀ x : PowerSeries (Witt p), Φ (algebraMap _ _ x) = algebraMap _ _ x := by
    let Φ : LaurentSeries A →+* LaurentSeries A' := .mk' ⟨⟨(·.map φ), by ext; simp⟩, fun _ _ => HahnSeries.map_mul φ.toNonUnitalRingHom⟩ fun _ _ => HahnSeries.map_add φ.toAddMonoidHom
    refine ⟨Φ, rfl, fun x => ?_⟩
    change (HahnSeries.ofPowerSeries ℤ A (x.map (algebraMap _ A))).map φ = HahnSeries.ofPowerSeries ℤ A' (x.map (algebraMap _ A'))
    ext i; simp [PowerSeries.coeff_coe, ← w, apply_ite φ]
  replace co : φ.toAddMonoidHom.comp (rd A s k) = (rd A' s k).comp Φ.toAddMonoidHom := AddMonoidHom.ext fun f =>
    (DFunLike.congr_fun co (algebraMap _ _ s * f)).trans (congrArg (LaurentRing₃.coeff k) ((Φ.map_mul _ _).trans (congrArg (· * Φ f) (al s))))
  rw [gop_eq_zop_ker nil, gop_eq_zop_ker nil']
  generalize (𝔬.nonempty_cyc A nil).some = τ, (𝔬.nonempty_cyc A' nil').some = τ'
  obtain ⟨a, b⟩ : Φ.toMonoidHom.comp (chi τ) = chi τ' ∧ (EF.Op.zetaSite (n + 1) 𝔫.X M (chi τ')).IsExact ((Φ ∘ ker τ n ·) - ker τ' n) := by
    let := 𝔬.alg; have := Fact.mk B.seven_le
    have : IsLocalHom (AlgHom.id (Witt p) (PowerSeries (Witt p))) := ⟨fun _ => id⟩
    exact τ.1.ker_map (n + 1) 𝔫.X (AlgHom.id _ _) Φ al τ'.1 rfl (fun _ _ => by rw [τ.2, τ'.2, al]) (𝔬.isGlobal nil τ h.fin h.X).1
  have f : Φ ∘ fn A U = fn A' U := funext fun _ => (apply_ite Φ _ _ _).trans (if_congr .rfl (al _) Φ.map_zero)
  have z := h.isZeta nil τ n
  have z' := h.isZeta nil' τ' n
  rw [← f] at z' ⊢
  have := Sh.Oper.push_null (.id A') h.le (stageThetaOperator 𝔫.X M M (ker τ n) (fn A U) (φ.toAddMonoidHom.comp (rd A s k)) - stageThetaOperator 𝔫.X M M (ker τ' n) (Φ ∘ fn A U) (rd A' s k)) (by
    rw [Sh.Oper.null_sub, ch_zop_eq_coeff z le_rfl, ch_zop_eq_coeff z' le_rfl, co, ← funext fun C => z.coeff_map (Sh.ExactFreeChains.isOrd le_rfl z.lev C) Φ (rd A' s k)]
    exact (a ▸ z.map Φ).congr_nat _ z' b)
  have e (Z : Oper (n + 1) A' 𝔫.X M) : Sh.Oper.pushHom (.id A') h.le Z = Z.push (.id A') L := rfl
  rw [← e, map_sub, e, e, push_zop_eq_zop_comp z le_rfl _ _ h.le, push_zop_eq_zop_comp z' le_rfl _ _ h.le] at this
  rw [push_zop_eq_zop_comp z h.le _ _ le_rfl]; exact this

end ArtinAllFields.EF.MC.Th.Adm
