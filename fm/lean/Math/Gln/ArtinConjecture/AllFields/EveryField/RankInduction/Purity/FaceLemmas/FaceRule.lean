import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.ThetaSeriesImage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Patching
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Coefficients
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.LetterRule
open IsLocalRing Filter MC
open Gal (wildLev)
open ArtinSoluble (NatHyperfilter)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af part wild)
open Sh (TruncatedStageRing Oper)
open ArtinAllFields.EF.Op.BoundaryOperators (IsAdicContinuousChar win rest)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Sh.Num F) (S : F.Lev)

variable (W) in
abbrev WittPowerSeries (r : ℕ) := MvPowerSeries (Fin r) W

scoped instance (r) : ArtinSoluble.CA.IsCNL (WittPowerSeries W r) := {}

variable (W) in
theorem nil (r j) : IsNilpotent (p : TruncatedStageRing (WittPowerSeries W r) j) := ⟨j + 1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (I := maximalIdeal _) (x := (p : WittPowerSeries W r))
  (fun u => IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff)) _)⟩

scoped instance (r) : ArtinSoluble.PComplete p (WittPowerSeries W r) := .of_mem (maximalIdeal _) fun u => IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff)

theorem padic_ext {r} (f : ℤ_[p] →+* WittPowerSeries W r) (c) : algebraMap _ _ c = f c := EF.Op.BoundaryOperators.eq_of_st (x := algebraMap _ _ c) (y := f c) (.id _) fun j _ _ φ _ => congrArg φ <| by
  obtain ⟨n, z⟩ := nil W r j
  obtain ⟨x, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n c)
  rw [sub_eq_iff_eq_add.1 e]; simp only [map_add, map_mul, map_pow, map_natCast, z, zero_mul]

theorem uniform {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {l : Filter ℕ} {P : ℕ → Y → Prop} (h : ∀ y, ∀ᶠ x in l ×ˢ nhds y, P x.1 x.2) : ∀ᶠ m in l, ∀ y, P m y := by
  have := isCompact_univ.mem_prod_nhdsSet_of_forall fun y _ => h y
  rwa [nhdsSet_univ, mem_prod_top] at this

variable {𝔫} in
theorem part_self {x : (Af 𝔫.K)ˣ} (h : part (wild p 𝔫.K)ᶜ x = 1) {L} (le : wild p 𝔫.K ⊆ L) : part L x = x := by
  have : part (wild p 𝔫.K) x * part (wild p 𝔫.K)ᶜ x = x := ArtinAllFields.Cx.part_mul_compl ..
  rw [h, mul_one] at this
  rw [← this, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 le]

variable {𝔫} in
theorem ser_congr {R J : Type} [CommRing R] [Algebra ℤ_[p] R] {n n' L b s all 𝒵₁ 𝒵₂} {T : Oper (n + n') R 𝔫.X L} {T₁ T₂} {r r' : J → J → R}
    (h : EF.Op.DualOperator.BdSer b T s r T₁ T₂ all 𝒵₁ 𝒵₂) (e : ∀ i j, r i j = r' i j) : EF.Op.DualOperator.BdSer b T s r' T₁ T₂ all 𝒵₁ 𝒵₂ := funext₂ e ▸ h

theorem cls_wild {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {e : Y → (Af 𝔫.K)ˣ} (c : Continuous e) (wi : ∀ y, part (wild p 𝔫.K)ᶜ (e y) = 1) (U : OpenSubgroup S.LevelClassGroup) :
    ∀ᶠ m in NatHyperfilter, ∀ y, Th.cls 𝔫 U m (e y) = S.art ((wildLev F).mapH S le_rfl (𝔫.toH _ (e y))) := by
  obtain ⟨n, o⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_mem U
  refine uniform fun y => ?_
  have one := Th.cls_lim (𝔫 := 𝔫) U fun _ => e y
  rw [(𝔫.isLimCl S).unram _ (.of_forall fun m v h => by
    rw [← part_self (wi y) (𝔫.isLev S m).wild]; exact (ArtinAllFields.Cx.Lc.valuation_part ..).trans (if_neg h)), show 𝔫.lim S _ = (wildLev F).mapH S le_rfl (𝔫.toH _ (e y)) from
    .symm ((𝔫.map_lim_eq_lim_part _ S _).trans (congrArg _ (funext fun m => (congrArg _ (part_self (wi y) le_rfl)).trans (part_self (wi y) (𝔫.isLev _ m).wild))))] at one
  refine (one.prod_mk (((c.div' (continuous_const (y := e y))).tendsto' y 1 (div_self' _)).eventually (Sh.FixedFieldPlaces.pows_nhds (ArtinAllFields.Cx.Lc.finite_wild p 𝔫.K) (p ^ n)))).mono ?_
  rintro ⟨m, z⟩ ⟨a, x, b⟩
  rw [Pi.div_apply, map_div, part_self (wi _) le_rfl, part_self (wi _) le_rfl, eq_div_iff_mul_eq'] at b
  have o : ∀ q : S.LevelClassGroup ⧸ U.toSubgroup, q ^ p ^ n = 1 := QuotientGroup.forall_mk.2 fun g => (QuotientGroup.eq_one_iff _).2 (o g)
  dsimp only at a b ⊢
  simp only [← b, map_mul, map_pow, QuotientGroup.mk_mul, QuotientGroup.mk_pow, o, a]

variable (W) in
abbrev Lets := ∀ (r N : ℕ) {T : F.Lev} (U : OpenSubgroup T.LevelClassGroup) (i : StageIndex₂), (T.LevelClassGroup ⧸ U.toSubgroup) × ℤ → Oper (N + 1) (TruncatedStageRing (WittPowerSeries W r) i.1) 𝔫.X (𝔫.lev S i.2)
variable {𝔫 S}

structure Rule (o : Lets W 𝔫 S) (X : F.Lev) (const : Prop) (all : Bool) (r a a' : ℕ) where
  Z : Subgroup (Af 𝔫.K)ˣ
  cpt : CompactSpace Z
  wi : ∀ z : Z, part (wild p 𝔫.K)ᶜ z.1 = 1
  c : StageIndex₂ → Wˣ
  u : Bool → StageIndex₂ → ℤ_[p]ˣ
  μ : (χ₁ χ₂ : Z →* (WittPowerSeries W r)ˣ) → (𝔸 (WittPowerSeries W r) (wildLev F).H)ˣ
  one : const → ∀ χ₁ χ₂, μ χ₁ χ₂ = 1
  near : ∀ {k : Type} [CommRing k] (g : WittPowerSeries W r →+* k) {χ₁ χ₂ ψ₁ ψ₂ : Z →* (WittPowerSeries W r)ˣ}, IsAdicContinuousChar χ₁ → IsAdicContinuousChar χ₂ → IsAdicContinuousChar ψ₁ → IsAdicContinuousChar ψ₂ → (∀ z, g (χ₁ z).1 = g (ψ₁ z).1) →
    (∀ z, g (χ₂ z).1 = g (ψ₂ z).1) → ∀ T U x k, g (co (glob _ T (μ χ₁ χ₂).1) U x k) = g (co (glob _ T (μ ψ₁ ψ₂).1) U x k)
  bd : ∀ s {χ₁ χ₂ : Z →* (WittPowerSeries W r)ˣ} {T : F.Lev} (U : OpenSubgroup T.LevelClassGroup), X ⊔ S ≤ T → IsAdicContinuousChar χ₁ → IsAdicContinuousChar χ₂ → ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] {r₁ r₂}
    (φ : TruncatedStageRing (WittPowerSeries W r) i.1 →+* R) (φ₁ : TruncatedStageRing (WittPowerSeries W r₁) i.1 →+* R) (φ₂ : TruncatedStageRing (WittPowerSeries W r₂) i.1 →+* R) (𝒵₁ 𝒵₂ : Set ((Af 𝔫.K)ˣ × R)),
    (∀ w : W, φ₁ (algebraMap _ _ w) = φ (algebraMap _ _ w)) → (∀ w : W, φ₂ (algebraMap _ _ w) = φ (algebraMap _ _ w)) →
    (∀ z : Z, (z.1, φ (algebraMap _ _ (χ₁ z).1)) ∈ 𝒵₁) → (∀ z : Z, (z.1, φ (algebraMap _ _ (χ₂ z).1)) ∈ 𝒵₂) → ∀ x,
    EF.Op.DualOperator.BdSer (n := a + 1) (n' := a' + 1) s ((o r (a + 1 + a') U i x).push φ (𝔫.lev S i.2)) (win _)
      (fun j k => φ (algebraMap (WittPowerSeries W r) _ (.C (algebraMap _ W (u s i).1 * (c i).1) * co (glob _ T (μ χ₁ χ₂).1) U (rest x j k).1.out (rest x j k).2)))
      (fun x => (o r₁ a U i x).push φ₁ _) (fun x => (o r₂ a' U i x).push φ₂ _) all 𝒵₁ 𝒵₂

variable {r a a' : ℕ} {X : F.Lev} {const : Prop}

def IsUnitAt {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) (a a' : ℕ) (μ : 𝔸 (WittPowerSeries W r) (wildLev F).H)
    (P : ∀ (C : Type) [CommRing C], (WittPowerSeries W r →+* C) → (ω₁ ω₂ : (Af 𝔫.K)ˣ → C) → Prop) : Prop :=
  ∀ (C : Type) [CommRing C] [ArtinSoluble.CA.IsCNL C] [IsArtinianRing C] [ArtinSoluble.PComplete p C] (g : WittPowerSeries W r →+* C) [IsLocalHom g] (f : Witt p →+* C) [IsLocalHom f]
    (ω₁ ω₂ : (wildLev F).H →* Cˣ), (∀ w, g (algebraMap _ _ w) = f w) → (∀ h, (ω₁ h).1 - 1 ∈ maximalIdeal C ∧ (ω₂ h).1 - 1 ∈ maximalIdeal C) →
    P C g (fun z => (ω₁ (𝔫.toH _ z)).1) (fun z => (ω₂ (𝔫.toH _ z)).1) → ∀ T U x k, g (co (glob _ T μ) U x k) = co (glob _ T (𝔬.unit f a a' ω₁ ω₂)) U x k

def Rule.IsRuleOfOperator {o : Lets W 𝔫 S} {all} (h : Rule o X const all r a a') {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) : Prop :=
  (∃ v : (Witt p)ˣ, ∀ i, (h.c i).1 = algebraMap _ W v.1) ∧ ∀ χ₁ χ₂, IsAdicContinuousChar χ₁ → IsAdicContinuousChar χ₂ → IsUnitAt 𝔬 a a' (h.μ χ₁ χ₂).1 fun _ _ g ω₁ ω₂ =>
    (∀ z, g ((χ₁ z).1 * algebraMap ℤ_[p] _ (cenWt 𝔫 a z.1).1) = ω₁ z.1) ∧ ∀ z, g ((χ₂ z).1 * algebraMap ℤ_[p] _ (cenWt 𝔫 a' z.1).1) = ω₂ z.1

theorem st_alg (A : Type) [CommRing A] [Algebra A W] (j) (x : A) : algebraMap A (TruncatedStageRing (WittPowerSeries W r) j) x = algebraMap (WittPowerSeries W r) _ (.C (algebraMap A W x)) :=
  congrArg (algebraMap (WittPowerSeries W r) (TruncatedStageRing (WittPowerSeries W r) j)) MvPowerSeries.algebraMap_apply

theorem comp_alg (A : Type) [CommRing A] [Algebra A W] {R : Type} [CommRing R] {j r'} {φ : TruncatedStageRing (WittPowerSeries W r) j →+* R} {ψ : TruncatedStageRing (WittPowerSeries W r') j →+* R}
    (e : ∀ w : W, φ (algebraMap _ _ w) = ψ (algebraMap _ _ w)) : φ.comp (algebraMap A _) = ψ.comp (algebraMap A _) :=
  RingHom.ext fun x => by simpa only [RingHom.comp_apply, st_alg (p := p) (W := W) A, st_alg (p := p) (W := W) W, Algebra.algebraMap_self_apply] using e (algebraMap _ _ x)

theorem ev_snd {P : ℕ → Prop} (h : ∀ᶠ m in NatHyperfilter, P m) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, P i.2 := show ∀ᶠ _ : ℕ in NatHyperfilter, ∀ᶠ m in NatHyperfilter, P m from .of_forall fun _ => h

section
open ArtinAllFields.EF.Op.BoundaryOperators

theorem rule_katz {W₀ : Type} [CommRing W₀] [Algebra ℤ_[p] W₀] [Algebra W₀ W] (κ : 𝔫.KroneckerClassFamily₂ W₀) :
    Nonempty (Rule (W := W) (S := S) (fun _ _ T U i => EF.Op.BoundaryOperators.katz _ _ (𝔫.lev T i.2) (Th.cls 𝔫 U i.2) (κ i.2) (algebraMap W₀ _)) X const true r a a') := by
  choose w u H using fun m => ser_katz (a + 1) (a' + 1) (κ m)
  have un (m) : IsUnit (algebraMap W₀ W (w m)) := .of_map (residue W) _
    (H m _ ((residue W).comp (algebraMap W₀ W)) ⟨1, (pow_one _).trans (Ideal.Quotient.eq_zero_iff_mem.2 IsScal.p_mem)⟩).1
  refine ⟨⊥, inferInstance, by simp, fun i => (un i.2).unit, fun s i => u i.2 s, fun _ _ => 1, fun _ _ _ => rfl, by intros; rfl, ?_⟩
  refine fun s _ _ T U le _ _ => .of_forall fun i R _ _ r₁ r₂ φ φ₁ φ₂ 𝒵₁ 𝒵₂ e₁ e₂ _ _ x => ?_
  have le := 𝔫.lev_mono S (le_sup_right.trans le) i.2
  have hc := Th.cls_fn (𝔫 := 𝔫) U i.2
  simp only [push_katz hc le _ _ _ (𝔫.isLev T i.2) (nil W _ _)]
  rw [comp_alg W₀ e₁, comp_alg W₀ e₂]
  refine ser_congr ((H i.2 R (φ.comp (algebraMap W₀ _)) (by simpa using (nil W r i.1).map φ)).2 _ hc le (𝔫.isLev T i.2) s 𝒵₁ 𝒵₂ x) fun j k => ?_
  rw [Units.val_one, map_one, EF.Op.BoundaryOperators.co_one, QuotientGroup.out_eq', ← EF.Op.Bd.BoundaryCoefficients.map_padic (nil W r i.1) φ]
  split_ifs <;> simp only [mul_one, mul_zero, map_zero, map_mul, RingHom.comp_apply, st_alg (p := p) (W := W) ℤ_[p], st_alg (p := p) (W := W) W₀, IsUnit.unit_spec]

theorem rule_theta {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) (no : ¬ const) :
    ∃ h : Rule (W := W) (S := S) (fun r N T U i x => (Th.idelicThetaOperator 𝔬 (Th.Im p (TruncatedStageRing (WittPowerSeries W r) i.1)) N (𝔫.lev S i.2) (𝔫.lev T i.2) (Th.cls 𝔫 U i.2 · = x.1)
      (LaurentRing₃.coeff x.2)).push (Th.Im.ι p _) _) 𝔬.X const true r a a', h.IsRuleOfOperator 𝔬 := by
  obtain ⟨w, H⟩ := ser_theta' 𝔬 a a'
  choose u H using fun j => H _ (Th.Im.nil (nil W r j))
  have lc {χ : (cen 𝔬).range →* (WittPowerSeries W r)ˣ} (h : IsAdicContinuousChar χ) (j) : IsLocallyConstant ((Units.map (algebraMap (WittPowerSeries W r) (TruncatedStageRing (WittPowerSeries W r) j)).toMonoidHom).comp χ) :=
    .desc _ Units.val (h j) Units.val_injective
  have ct {χ₁ χ₂ : (cen 𝔬).range →* (WittPowerSeries W r)ˣ} (h : IsAdicContinuousChar χ₁) (k : IsAdicContinuousChar χ₂) : IsAdicContinuousChar (both 𝔬 χ₁ χ₂) := fun j => (lc_both 𝔬 (lc h j) (lc k j)).comp Units.val
  have cs := (𝔫.continuous_wildPartLimit (wildLev F)).comp (continuous_spot 𝔬 a a')
  choose! μ hμ using fun (χ : CentreUnitPairs F B →* (WittPowerSeries W r)ˣ) (l : IsAdicContinuousChar χ) => EF.Op.BoundaryOperators.exists_unit p (fun j => cauchyKappaDistribution a a' (𝔬.nonempty_cyc _ (nil W r j)).some) (fun _ => isUnitDist_kappaDist ..)
    (fun i j φ e V o k => congrArg (LaurentRing₃.coeff k) (lmap_kappaDist a a' _ _ (φ := φ) (RingHom.ext fun w => e (algebraMap _ _ w)) o)) l cs
  have gl {χ} (l : IsAdicContinuousChar χ) (T : F.Lev) (U g k j) : algebraMap _ (TruncatedStageRing (WittPowerSeries W r) j) (co (glob _ T (μ χ).1) U g k) = _ := hμ χ l _ (T.art.comp ((wildLev F).mapH T le_rfl)) U g k j
  refine ⟨⟨(cen 𝔬).range, inferInstance, part_cen 𝔬, fun _ => w.map (algebraMap _ W).toMonoidHom, fun s i => u i.1 s, fun χ₁ χ₂ => μ (both 𝔬 χ₁ χ₂), no.elim, ?_, ?_⟩,
    ⟨w, fun _ => rfl⟩, fun χ₁ χ₂ c₁ c₂ C _ _ _ _ g _ f _ ω₁ ω₂ w sm e T U x k => ?named⟩
  case named =>
    obtain ⟨j, φ, eq⟩ := exists_st g
    simp only [eq] at w e
    exact (eq _).trans ((congrArg φ (gl (ct c₁ c₂) T U x k j)).trans (map_wv_eq_co_glob_unit (nil W r j) _ φ f w (lc c₁ j) (lc c₂ j) sm e.1 e.2 T U x k))
  · intro k _ g χ₁ χ₂ ψ₁ ψ₂ c₁ c₂ d₁ d₂ e₁ e₂ T U x k
    refine eq_of_st g fun j B _ φ e => ?_
    have l := lc_mk ((T.art.comp ((wildLev F).mapH T le_rfl)).continuous.comp cs) U
    rw [gl (ct c₁ c₂), gl (ct d₁ d₂)]
    refine (map_fibreCoeff_eq_integ (isUnitDist_kappaDist ..).dist l (ct c₁ c₂ j) φ _ _).trans (.trans (congrArg _ (funext fun y => ?_)) (map_fibreCoeff_eq_integ (isUnitDist_kappaDist ..).dist l (ct d₁ d₂ j) φ _ _).symm)
    have iv {u v : (WittPowerSeries W r)ˣ} (e : g u = g v) : g u⁻¹.1 = g v⁻¹.1 := congrArg Units.inv (Units.ext e : u.map g.toMonoidHom = v.map g.toMonoidHom)
    rw [e (both 𝔬 χ₁ χ₂ y).1 (both 𝔬 ψ₁ ψ₂ y).1 (by rw [both_apply, both_apply]; exact iv (by simp only [Units.val_mul, map_mul, e₁, e₂]))]
  refine fun s χ₁ χ₂ T U le c₁ c₂ => (ev_snd (cls_wild 𝔫 T (continuous_spot 𝔬 a a') (fun _ => part_cen 𝔬 _) U)).mono fun i eq R _ _ r₁ r₂ φ φ₁ φ₂ 𝒵₁ 𝒵₂ e₁ e₂ m₁ m₂ x => ?_
  simp only [fun r q (ψ : _ →+* R) => push_push 𝔬 (Th.adm_cls (𝔬 := 𝔬) le U q i.2) (Th.Im.nil (nil W r i.1)) (Th.Im.ι p _) ψ]
  refine ser_congr (H i.1 s (φ.comp (Th.Im.ι p _)) (φ₁.comp (Th.Im.ι p _)) (φ₂.comp (Th.Im.ι p _)) (Th.Im.nil (nil W _ _)) (Th.Im.nil (nil W _ _))
    (comp_alg (Witt p) e₁) (comp_alg (Witt p) e₂) (𝔬.nonempty_cyc _ (nil W r i.1)).some (Th.Im.ι p _) φ rfl (fun _ => rfl)
    (Th.adm_cls (𝔬 := 𝔬) le U 1 i.2) (Th.cls_fn (𝔫 := 𝔫) U i.2) (lc c₁ _) (lc c₂ _) m₁ m₂ x) fun j k => congrArg φ ?_
  rw [map_mul (Th.Im.ι p _), EF.Op.Bd.BoundaryCoefficients.map_padic (Th.Im.nil (nil W r i.1)), ← RingHom.comp_apply (Th.Im.ι p _), Th.Im.ι_comp]
  simp only [map_mul, gl (ct c₁ c₂), QuotientGroup.out_eq', eq, st_alg (p := p) (W := W) ℤ_[p], st_alg (p := p) (W := W) (Witt p)]; rfl
end

variable {o : Lets W 𝔫 S}

def Rule.std (h : Rule o X const true r a a') : Rule o X const false r a a' :=
  { h with bd := fun s _ _ _ U l c d => (h.bd s U l c d).mono fun _ H R _ _ _ _ φ φ₁ φ₂ _ _ a b c d x => (H R φ φ₁ φ₂ _ _ a b c d x).std }

section
variable {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫)

def IsUnitOf (a a' : ℕ) (μ : 𝔸 (WittPowerSeries W r) (wildLev F).H) (d : Bool) (P : ∀ (C : Type) [CommRing C], (WittPowerSeries W r →+* C) → (ω₁ ω₂ : (Af 𝔫.K)ˣ → C) → Prop) : Prop :=
  IsUnitAt 𝔬 (cond d a' a) (cond d a a') μ fun C _ g ω₁ ω₂ => P C g (cond d (ω₂ ·⁻¹) ω₁) (cond d (ω₁ ·⁻¹) ω₂)

def Rule.Of' {o : Lets W 𝔫 S} {all} (h : Rule o X const all r a a') (𝔬 : FieldChoices 𝔨 𝔫) (d : Bool) : Prop :=
  (∃ v : (Witt p)ˣ, ∀ i, (h.c i).1 = algebraMap _ W v.1) ∧ ∀ χ₁ χ₂, IsAdicContinuousChar χ₁ → IsAdicContinuousChar χ₂ → IsUnitOf 𝔬 a a' (h.μ χ₁ χ₂).1 d fun _ _ g ω₁ ω₂ =>
    (∀ z, g ((χ₁ z).1 * algebraMap ℤ_[p] _ (cenWt 𝔫 a z.1).1) = ω₁ z.1) ∧ ∀ z, g ((χ₂ z).1 * algebraMap ℤ_[p] _ (cenWt 𝔫 a' z.1).1) = ω₂ z.1
end

theorem cenWt_flip {z : (Af 𝔫.K)ˣ} (w : part (wild p 𝔫.K)ᶜ z = 1) (a : ℕ) :
    ArtinAllFields.Cx.eps p .univ ℤ_[p] ((z⁻¹ ^ (a + 1)) ^ (1 - (a + 1 : ℕ) : ℤ)) * cenWt 𝔫 a z = cenWt 𝔫 a z⁻¹ := by
  have e : ArtinAllFields.Cx.eps p 𝔫.X.P ℤ_[p] z * ArtinAllFields.Cx.eps p 𝔫.X.Pᶜ ℤ_[p] z = ArtinAllFields.Cx.eps p .univ ℤ_[p] z := by
    simp only [ArtinAllFields.Cx.eps, MonoidHom.comp_apply, ← map_mul, ArtinAllFields.Cx.part_mul_compl, part_self w (Set.subset_univ _)]
  have c : cenWt 𝔫 a z = (ArtinAllFields.Cx.eps p .univ ℤ_[p] z ^ ∑ i : Fin (a + 1), i.1)⁻¹ := by
    change 𝔫.X.wt (wild p 𝔫.K) 1 (fun _ : Fin (a + 1) => z) = _
    simp only [ArtinAllFields.Cx.Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, Pi.evalMonoidHom_apply,
      part_self w le_rfl, Pi.one_apply, MonoidHom.one_apply, one_mul, Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Fin.rev_bijective.sum_comp Fin.val, ← mul_pow, e]
  have s := Finset.sum_range_id_mul_two (a + 1)
  rw [Finset.sum_range, Nat.add_sub_cancel] at s
  rw [map_zpow, map_pow, map_inv, map_inv, c]
  generalize ArtinAllFields.Cx.eps p .univ ℤ_[p] z = x, ∑ i : Fin (a + 1), i.1 = m at s ⊢
  rw [inv_pow]
  simp only [← zpow_natCast, ← zpow_neg, ← zpow_mul, ← zpow_add]
  exact congrArg _ (by zify at s; push_cast; linarith)

theorem Rule.flip (h : Rule o X const true r a' a) : ∃ k : Rule (fun r N _ U i x => (o r N U i x).flip) X const false r a a',
    ∀ {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫), h.IsRuleOfOperator 𝔬 → k.Of' 𝔬 true := by
  obtain ⟨f, ef⟩ : ∃ f : ℕ → (h.Z →* (WittPowerSeries W r)ˣ) → h.Z →* (WittPowerSeries W r)ˣ, ∀ N χ z, (f N χ z).1 = (χ z⁻¹).1 * (ArtinAllFields.Cx.eps p .univ (WittPowerSeries W r) ((z⁻¹.1 ^ N) ^ (1 - N : ℤ))).1 :=
    ⟨fun N χ => (χ * (ArtinAllFields.Cx.eps p .univ _).comp ((zpowGroupHom (1 - N)).comp (h.Z.subtype ^ N))).comp invMonoidHom, fun _ _ _ => rfl⟩
  have ct (N) {χ} (c : IsAdicContinuousChar χ) : IsAdicContinuousChar (f N χ) := fun j => by
    simp only [ef, RingHom.map_mul]
    exact ((c j).comp_continuous continuous_inv).mul (((ArtinAllFields.Cx.eps_smooth (T := .univ) (nil W r j) 𝔫.X.totallyComplex).comp Units.val).comp_continuous
      (f := fun z : h.Z => (z⁻¹.1 ^ N) ^ (1 - N : ℤ)) (by fun_prop))
  have key (a χ) (z : h.Z) : (f (a + 1) χ z).1 * algebraMap ℤ_[p] _ (cenWt 𝔫 a z.1).1 = (χ z⁻¹).1 * algebraMap ℤ_[p] _ (cenWt 𝔫 a z.1⁻¹).1 := by
    rw [ef, mul_assoc, ← cenWt_flip (h.wi z), Units.val_mul, RingHom.map_mul]; rfl
  refine ⟨⟨h.Z, h.cpt, h.wi, h.c, h.u, fun χ₁ χ₂ => h.μ (f (a' + 1) χ₂) (f (a + 1) χ₁), fun c _ _ => h.one c _ _, fun g _ _ _ _ c₁ c₂ d₁ d₂ e₁ e₂ =>
    h.near g (ct _ c₂) (ct _ c₁) (ct _ d₂) (ct _ d₁) (fun _ => by simp only [ef, g.map_mul, e₂]) fun _ => by simp only [ef, g.map_mul, e₁], ?_⟩,
    fun 𝔬 o => ⟨o.1, fun χ₁ χ₂ c₁ c₂ C _ _ _ _ g _ f _ ω₁ ω₂ wi sm P => o.2 _ _ (ct _ c₂) (ct _ c₁) C g f ω₁ ω₂ wi sm
      ⟨fun z => (congrArg g (key ..)).trans ((P.2 z⁻¹).trans (congrArg (fun z => (ω₁ (𝔫.toH _ z)).1) (inv_inv z.1))),
        fun z => (congrArg g (key ..)).trans ((P.1 z⁻¹).trans (congrArg (fun z => (ω₂ (𝔫.toH _ z)).1) (inv_inv z.1)))⟩⟩⟩
  refine fun s χ₁ χ₂ T U le c₁ c₂ => (h.bd s U le (ct (a' + 1) c₂) (ct (a + 1) c₁)).mono fun i H R _ _ r₁ r₂ φ φ₁ φ₂ 𝒵₁ 𝒵₂ e₁ e₂ m₁ m₂ x => ?_
  have mem (N) {χ : h.Z →* (WittPowerSeries W r)ˣ} {𝒵 : Set _} (m : ∀ z : h.Z, (z.1, φ (algebraMap _ _ (χ z).1)) ∈ 𝒵) (z : h.Z) :
      (z.1, φ (algebraMap _ _ (f N χ z).1)) ∈ EF.Op.DualOperator.flipCen p N (𝔫.lev S i.2) '' 𝒵 := ⟨_, m z⁻¹, Prod.ext (inv_inv _) (by
    simp only [EF.Op.DualOperator.flipCen, ef, RingHom.map_mul, part_self (h.wi _) (𝔫.isLev S i.2).wild]
    exact congrArg _ (EF.Op.Bd.BoundaryCoefficients.map_padic (nil W r i.1) φ _).symm)⟩
  simp only [fun r N (Z : Oper N _ 𝔫.X _) (φ : _ →+* R) => Sh.Oper.push_flip Z (𝔫.isLev S i.2) (nil W r i.1) φ (𝔫.isLev S i.2) le_rfl]
  exact EF.Op.DualOperator.BdSer.flip (ser_congr (H R φ φ₂ φ₁ _ _ e₂ e₁ (mem _ m₂) (mem _ m₁) x) fun j k => by rw [show rest x j k = rest x k j by rw [rest, mul_comm, add_comm, rest]])
    (by simpa using (nil W r i.1).map φ) (congr_arg_heq (fun N => (o r N U i x).push φ (𝔫.lev S i.2)) (by omega : a + 1 + a' = a' + 1 + a))

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.LetterRule
