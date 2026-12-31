import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.Model
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Patching
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (frob)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsLev)
open Sh (Oper TruncatedStageRing)
variable {p n r : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {Q : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫)

section
variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing A'] [Algebra ℤ_[p] A'] [Algebra (Witt p) A'] {L L' : Set (Pl 𝔫.K)}
  {c : ThetaCoefficientIndex F} {T T' : Oper (n + 1) A 𝔫.X L}

variable (c T) in
structure IsCoeffUpToHomotopy : Prop where
  mod : Mod 𝔬.X c.S
  lev : IsLev p L
  le : L ⊆ 𝔫.lev c.S 0
  nil : IsNilpotent (p : A)
  null : (T - 𝔬.raw.op A n L c).Null

theorem null_eq {A : Type} [CommRing A] {T T' : Oper (n + 1) A 𝔫.X L} (h : T = T') : (T - T').Null := by rw [h, sub_self]; exact Sh.Oper.null_zero
theorem null_push (φ : A →+* A') (le : L' ⊆ L) (h : (T - T').Null) : (T.push φ L' - T'.push φ L').Null :=
  (congrArg Sh.Oper.Null ((Sh.Oper.pushHom φ le).map_sub T T')).mp (Sh.Oper.push_null φ le _ h)

variable {𝔬}
theorem IsCoeffUpToHomotopy.sub (h : IsCoeffUpToHomotopy 𝔬 c T) (k : IsCoeffUpToHomotopy 𝔬 c T') : (T - T').Null := by
  simpa only [mul_one, neg_one_mul, neg_sub, sub_add_sub_cancel] using h.null.add (k.null.sandwich (-1) 1)

theorem IsCoeffUpToHomotopy.push (h : IsCoeffUpToHomotopy 𝔬 c T) (φ : A →+* A') (w : φ.comp (algebraMap (Witt p) A) = algebraMap _ _) : IsCoeffUpToHomotopy 𝔬 c (T.push φ L) := by
  refine ⟨h.mod, h.lev, h.le, by simpa using h.nil.map φ, ?_⟩
  have := (Th.adm_fixed 𝔬 h.mod h.lev h.le).push (n := n) h.nil φ w 1 c.k
  rw [Th.coeffReading_one, Th.coeffReading_one, ← Th.op_eq, ← Th.op_eq] at this
  simpa only [sub_add_sub_cancel] using (null_push φ subset_rfl h.null).add this

theorem IsCoeffUpToHomotopy.lower (h : IsCoeffUpToHomotopy 𝔬 c T) (lev : IsLev p L') (le : L' ⊆ L) : IsCoeffUpToHomotopy 𝔬 c (T.push (.id A) L') := by
  refine ⟨h.mod, lev, le.trans h.le, h.nil, ?_⟩
  have := null_push (.id A) le h.null
  rw [Th.op_eq, Th.gop_eq_zop_ker h.nil] at this ⊢
  rwa [Th.push_zop_eq_zop_comp ((Th.adm_fixed 𝔬 h.mod h.lev h.le).isZeta h.nil _ n) h.le _ _ le] at this

theorem isCf_zet_op_of_isNilpotent (m : Mod 𝔬.X c.S) (lev : IsLev p L) (le : L ⊆ 𝔫.lev c.S 0) (nil : IsNilpotent (p : A)) : IsCoeffUpToHomotopy 𝔬 c (𝔬.patchedTheta.op A n L c) :=
  IsCoeffUpToHomotopy.push ⟨m, lev, le, Th.Im.nil nil, null_eq rfl⟩ _ (Th.Im.ι_comp p A)
end

variable {O : Type} [CommRing O] [IsScal p O] [Algebra ℤ_[p] O] [Algebra (Witt p) O] {ϖ : O} {φ : ∀ j, TruncatedStageRing O (j + 1) →+* TruncatedStageRing O j}

variable (O) in
theorem exists_tow : ∃ ϖ φ, Tow ϖ (fun j => algebraMap O (TruncatedStageRing O j)) φ := (IsDiscreteValuationRing.exists_irreducible O).imp fun ϖ h =>
  ⟨fun j => Ideal.Quotient.factorPow (maximalIdeal O) (j + 1).le_succ, h, fun _ => Ideal.Quotient.mk_surjective,
    fun j a => Ideal.Quotient.eq_zero_iff_mem.trans (by rw [h.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]), fun _ _ => rfl⟩

theorem isCf_zet_op_st {c : ThetaCoefficientIndex F} (m : Mod (𝔬.X ⊔ Q) c.S) (j) : IsCoeffUpToHomotopy 𝔬 c (𝔬.patchedTheta.op (TruncatedStageRing O j) n (𝔫.lev Q 0) c) :=
  isCf_zet_op_of_isNilpotent ⟨le_sup_left.trans m.1, m.2⟩ (𝔫.isLev Q 0) (𝔫.lev_mono _ (le_sup_right.trans m.1) 0) (Th.nil_st O IsScal.p_mem j)

theorem exists_sys (l : ∀ j, Oper (n + 1) (TruncatedStageRing O j) 𝔫.X (𝔫.lev Q 0) →+ TruncatedStageRing O j) (pole : ∀ j e, ∃ k, ∀ Z ∈ Th.polar 𝔬 (TruncatedStageRing O j) n (𝔫.lev Q 0) e k, l j Z = 0) (z : ThetaCoefficientIndex F → O)
    (h : ∀ c : ThetaCoefficientIndex F, Mod (𝔬.X ⊔ Q) c.S → ∀ j, algebraMap O _ (z c) = l j (𝔬.raw.op _ n _ c)) : ∃ Θ, ∀ c : ThetaCoefficientIndex F, Mod (𝔬.X ⊔ Q) c.S → c.of Θ = z c := by
  suffices ∀ T, Mod (𝔬.X ⊔ Q) T → ∃ Θ : 𝔸 O T.LevelClassGroup, ∀ U g k, co Θ U g k = z ⟨T, U, g, k⟩ by
    choose! Θ h using this; exact ⟨Θ, fun c m => h _ m _ _ _⟩
  intro T m
  obtain ⟨_, _, t⟩ := exists_tow O
  have ext {a b : O} : (∀ j, algebraMap O (TruncatedStageRing O j) a = algebraMap O _ b) → a = b := t.isLim.ext
  have _ (U : OpenSubgroup T.LevelClassGroup) := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  have adm (U g) := Th.adm_fixed 𝔬 (c := ⟨T, U, g, 0⟩) ⟨le_sup_left.trans m.1, m.2⟩ (𝔫.isLev Q 0) (𝔫.lev_mono _ (le_sup_right.trans m.1) 0)
  have e (U g k j) : algebraMap O _ (z ⟨T, U, g, k⟩) = l j (Th.idelicThetaOperator 𝔬 _ n _ (𝔫.lev T 0) (fun a => (𝔫.limCl T (fun _ => a) : T.LevelClassGroup ⧸ U.toSubgroup) = g) (LaurentRing₃.coeff k)) := by
    rw [h _ m, Th.op_eq]; simp only [QuotientGroup.eq_iff_div_mem, OpenSubgroup.mem_toSubgroup]
  refine (Th.exists_meas (fun U q k => z ⟨T, U, q.out, k⟩) (fun U q j => ?_) fun U V s q k h => ext fun j => ?_).imp fun Θ h U g k =>
    ext fun j => by simp only [h, e, QuotientGroup.out_eq']
  · obtain ⟨e', o⟩ := IsFiniteZpModule.exists_pow_mem U
    obtain ⟨k₀, pole⟩ := pole j e'
    exact (eventually_lt_atBot k₀).mono fun k lt => Ideal.pow_le_pow_right j.le_succ <| Ideal.Quotient.eq_zero_iff_mem.1 <| (h ⟨T, U, q.out, k⟩ m j).trans <| pole _ <|
      Ideal.subset_span (.inr ⟨_, _, 1, k, by rw [Th.op_eq, Th.coeffReading_one], adm U q.out, Th.pow_fixed o _, lt⟩)
  simp only [map_sum, e, QuotientGroup.out_eq', ← h]
  rw [(adm U 1).sum (Th.nil_st O IsScal.p_mem j) _ (Th.cls_fixed 𝔫 m.2 U) s, map_sum]

variable (𝔫) in
abbrev chi (δ : Fin (n + 1) → Q.H →* Oˣ) (j : ℕ) : Fin (n + 1) → (Af 𝔫.K)ˣ →* (TruncatedStageRing O j)ˣ := fun i =>
  (Units.map (algebraMap O (TruncatedStageRing O j)).toMonoidHom).comp ((δ i).comp ((𝔫.lim Q).comp (Pi.constMonoidHom ℕ _)))

variable (Q) in
abbrev HeckeIndex₂ : Type := {v : F.Prime // v.place.IsFixed ∧ v ∉ Q.primes} × ℕ

theorem Model.exists_sys {δ : Fin (n + 1) → Q.H →* Oˣ} {d C M μ} (m : Model (r := r) (fun j => algebraMap O (TruncatedStageRing O j)) d
      (fun j (T : Oper (n + 1) (TruncatedStageRing O j) 𝔫.X (𝔫.lev Q 0)) => T.on (𝔫.X.principalSeriesAt (TruncatedStageRing O j) (𝔫.lev Q 0) (chi 𝔫 δ j)) ∅) C M μ) (hd : |d| ≤ F.d * (n + 1) ^ 2)
    (ch : ∀ j, ArtinAllFields.Cx.IsChar p (𝔫.lev Q 0) (chi 𝔫 δ j)) {H : HeckeIndex₂ Q → C} (hH : ∀ a j, (H a).1 j = Sh.Oper.hecke _ _ (𝔫.pl a.1 0) a.2) {Z : ThetaCoefficientIndex F → C}
    (hZ : ∀ c : ThetaCoefficientIndex F, Mod (𝔬.X ⊔ Q) c.S → ∀ j, (Z c).1 j = 𝔬.patchedTheta.op _ n _ c) {ℓ v} (one : ℓ ⬝ᵥ v = (1 : O)) {x : MatRep F.G (Fin (n + 1)) O}
    (eig : ∀ a, ℓ ᵥ* μ (H a) = (x (frob a.1.1)).charpolyRev.coeff a.2 • ℓ) :
    ∃ Θ, 𝔬.patchedTheta.IsEig δ x Θ ∧ ∀ c : ThetaCoefficientIndex F, Mod (𝔬.X ⊔ Q) c.S → c.of Θ = ℓ ᵥ* μ (Z c) ⬝ᵥ v := by
  choose l null e y hy using m.exists_val one
  obtain ⟨Θ, h⟩ := FinitenessOnLine.exists_sys 𝔬 l (fun j e => (Th.exists_polar_htpy_on_flagged_zero 𝔬 _ (ch j) e).imp fun _ h Z m => null j Z (h Z m)) (fun c => ℓ ᵥ* μ (Z c) ⬝ᵥ v) fun c m j => by
    rw [← e, hZ c m, ← sub_eq_zero, ← (l j).map_sub]; exact null j _ (on_null _ (isCf_zet_op_st 𝔬 m j).null)
  refine ⟨Θ, ⟨d, hd, fun j => ⟨y j, fun w c md => (hy j _).trans ?_⟩⟩, h⟩
  clear hy null y m
  refine (congrArg (l j) ?_).trans ((e j ((w.map H).prod * c.elim 1 Z)).trans (congrArg _ ?_))
  · simp only [Submonoid.coe_mul, Pi.mul_apply, Submonoid.coe_list_prod, Pi.list_prod_apply, List.map_map, Function.comp_def, hH]
    rcases c with - | c; exacts [rfl, congrArg _ (hZ c (md c rfl) j).symm]
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    rcases c with - | c; exacts [by rwa [Option.elim_none, μ.map_one, Matrix.vecMul_one], (h c (md c rfl)).symm]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [μ.map_mul, ← Matrix.vecMul_vecMul, eig, Matrix.smul_vecMul, smul_dotProduct, ih, smul_eq_mul]

variable (n Q) in
theorem Tow.exists_ops (t : Tow ϖ (fun j => algebraMap O (TruncatedStageRing O j)) φ) : ∃ (H : HeckeIndex₂ Q → compat (n + 1) φ 𝔫.X (𝔫.lev Q 0)) (Z : ThetaCoefficientIndex F → compat (n + 1) φ 𝔫.X (𝔫.lev Q 0)),
    (∀ a j, (H a).1 j = Sh.Oper.hecke _ _ (𝔫.pl a.1 0) a.2) ∧ ∀ c : ThetaCoefficientIndex F, Mod (𝔬.X ⊔ Q) c.S → ∀ j, (Z c).1 j = 𝔬.patchedTheta.op _ n _ c := by
  refine ⟨fun a => ⟨fun j => Sh.Oper.hecke _ _ (𝔫.pl a.1 0) a.2, fun j => null_eq ?_⟩,
    fun c => if m : Mod (𝔬.X ⊔ Q) c.S then ⟨fun j => 𝔬.patchedTheta.op _ n _ c, fun j => ?_⟩ else 1, fun _ _ => rfl, fun c m j => by simp only [dif_pos m]⟩
  · by_cases m : 𝔫.pl a.1 0 ∈ 𝔫.lev Q 0
    · simp only [Sh.Oper.hecke, if_pos m, RingHom.map_zero]
    · exact Sh.Oper.push_hecke _ subset_rfl (𝔫.isLev Q 0) (𝔫.isLev Q 0) _ m _
  · exact ((isCf_zet_op_st 𝔬 m (j + 1)).push (φ j) (RingHom.ext fun w => t.comp j (algebraMap _ O w))).sub (isCf_zet_op_st 𝔬 m j)

end ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
