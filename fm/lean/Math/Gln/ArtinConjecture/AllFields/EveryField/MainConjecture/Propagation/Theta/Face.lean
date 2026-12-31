import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.BigRing
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.FaceUnit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Value
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev IsChar wild)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B}
  {A R C : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] [CommRing C] {V : Set (Pl 𝔫.K)} {U : OpenSubgroup T.LevelClassGroup}

open ArtinAllFields.EF.Op.Bd.BoundaryCoefficients

section
open ArtinAllFields.Cx
theorem cenChar_eq {K : Type} [Field K] [NumberField K] (X : Side p K) {L} [Algebra ℤ_[p] C] (f : R →+* C) {N j : ℕ} {δ : Fin N → (Af K)ˣ →* Rˣ} (ch : IsChar p L δ) {δ' : Fin N → (Af K)ˣ →* Cˣ}
    (e : ∀ i x, δ' i x = eps p .univ C x ^ j * (δ i x).map f.toMonoidHom) (la) {x} (w : Cx.part (wild p K)ᶜ x = 1) :
    (EF.Op.Bd.cenChar p N j la ((X.wt L δ').comp (Pi.constMonoidHom _ _)) x).1 = ((X.wt L δ fun _ => x).map f.toMonoidHom / la x ^ N).1 := by
  have ep (T) (x : (Af K)ˣ) : Units.map f.toMonoidHom (eps p T R x) = eps p T C x := Units.ext (map_padic ch.nil _ _)
  refine congrArg Units.val (?_ : X.wt L δ' (fun _ => x) * (eps p .univ C x ^ j / la x) ^ N = _)
  rw [div_pow, ← mul_div_assoc, div_left_inj, ← Fin.prod_const N]
  simp only [Side.wt, MonoidHom.finsetProd_apply, map_prod, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, map_inv,
    map_mul, map_pow, ep, e, ← Finset.prod_mul_distrib, Pi.evalMonoidHom_apply, part_lev ch.lev w]
  exact Finset.prod_congr rfl fun _ _ => by group
end

variable (U) in
def upChr (δ : Fin n → (Af 𝔫.K)ˣ →* Rˣ) (i : Fin n) : (Af 𝔫.K)ˣ →* (FiniteClassGroupRing R U)ˣ := (Units.map (algebraMap R (FiniteClassGroupRing R U)).toMonoidHom).comp (δ i)

theorem subChar {δ : Fin n → (Af 𝔫.K)ˣ →* Rˣ} (ch : IsChar p V δ) {k} (f : Fin k → _) : IsChar p V (δ ∘ f) := ⟨ch.lev, ch.nil, fun _ => ch.smooth _⟩

variable {𝔬 : FieldChoices 𝔨 𝔫} {a a' : ℕ}

variable (V U) in
def BigBd (φ : A →+* R) (τ : 𝔬.Cyc A) (b : Bool) (δ : Fin (a + 1 + (a' + 1)) → (Af 𝔫.K)ˣ →* Rˣ) (u : FiniteClassGroupRing R U) : Prop :=
  let Z (n) := Sh.Oper.zeta 𝔫.X V (𝔫.lev T 0) (up U φ ∘ Th.ker τ n ·) (big U φ τ)
  Sh.Oper.HasBdAt (n := a + 1) (n' := a' + 1) b (upChr U δ) (upChr U δ ∘ Fin.castAdd _) (upChr U δ ∘ Fin.natAdd _) (Z (a + 1 + a')) 1 (fun _ => u • Z a) fun _ => Z a'

theorem BigBd.bdIs {φ : A →+* R} (md : Mod 𝔬.X T) (le : V ⊆ 𝔫.lev T 0) (nil : IsNilpotent (p : A)) {δ : Fin (a + 1 + (a' + 1)) → (Af 𝔫.K)ˣ →* Rˣ} (ch : IsChar p V δ) {b u}
    (H : BigBd V U φ (𝔬.nonempty_cyc A nil).some b δ u) : BdIs V U 𝔬.raw φ b δ (δ ∘ Fin.castAdd _) (δ ∘ Fin.natAdd _) u := by
  have op (n) := op_big (n := n) U φ ch.lev md le nil
  generalize (𝔬.nonempty_cyc A nil).some = τ at H op
  have z := isZeta_big U φ ch.lev md le nil τ
  have this (n) : ∃ Z : (FiniteClassGroupRing R U →ₗ[R] R) →ₗ[R] Oper (n + 1) R 𝔫.X V × (FiniteClassGroupRing R U → R), ∀ ℓ, Z ℓ = (Th.stageThetaOperator 𝔫.X V (𝔫.lev T 0) (up U φ ∘ Th.ker τ n ·) (big U φ τ) ℓ.toAddMonoidHom, ⇑ℓ) :=
    have l := Th.isLinearMap_zop (R := R) (z n) le
    ⟨⟨⟨fun ℓ => (Th.stageThetaOperator 𝔫.X V (𝔫.lev T 0) (up U φ ∘ Th.ker τ n ·) (big U φ τ) ℓ.toAddMonoidHom, ⇑ℓ), fun x y => Prod.ext (l.1 x.toAddMonoidHom y.toAddMonoidHom) rfl⟩,
      fun r x => Prod.ext (l.2 r x.toAddMonoidHom) rfl⟩, fun _ => rfl⟩
  choose Z hZ using this
  have eq (n) : combs V U 𝔬.raw φ n = (Submodule.span R (.range fun x : T.LevelClassGroup × ℤ => cfL R (x.1 : T.LevelClassGroup ⧸ U.toSubgroup) x.2)).map (Z n) := by
    rw [Submodule.map_span, ← Set.range_comp, combs]
    simp only [Function.comp_def (Z n), hZ, op]; rfl
  have mem (n) : ∀ x : (T.LevelClassGroup ⧸ U.toSubgroup) × ℤ, Z n (cfL R x.1 x.2) ∈ combs V U 𝔬.raw φ n := by
    rintro ⟨⟨g⟩, k⟩; rw [eq]; exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨(g, k), rfl⟩)
  rintro ⟨t, m⟩ α β
  obtain ⟨ℓ, sp, rfl⟩ := Submodule.mem_map.1 ((eq _).le m)
  have : ∀ᶠ N in atTop, ∀ x, Low N x → ℓ x = 0 := by
    clear m
    induction sp using Submodule.span_induction with
    | mem _ m => obtain ⟨i, rfl⟩ := m; exact (eventually_gt_atTop i.2).mono fun _ l _ h => h _ _ l
    | zero => exact .of_forall fun _ _ _ => rfl
    | add _ _ _ _ a b => filter_upwards [a, b] with N a b x h; rw [LinearMap.add_apply, a x h, b x h, add_zero]
    | smul r _ _ a => exact a.mono fun _ a x h => mul_eq_zero_of_right r (a x h)
  have ch' : IsChar p V (upChr U δ) := isChar_map ch fun _ _ => rfl
  obtain ⟨k, ⟨lα, lβ⟩, p₁, p₂⟩ := (((ev_low α).and (ev_low β)).and ((pole_big U φ ch.lev md le nil τ (subChar ch' (Fin.castAdd (a' + 1)))).and
    (pole_big U φ ch.lev md le nil τ (subChar ch' (Fin.natAdd (a + 1)))))).exists
  obtain ⟨t, len, r, i₁, i₂, kill, sum⟩ := cauchy k u this.exists.choose_spec
  have := hasBdAt_coeff (n := a + 1) (n' := a' + 1) (z (a + 1 + a')) le (δ' := upChr U δ) ch (fun _ _ => rfl) (fun _ => z a) (fun _ => z a') (r := fun _ => u) H (fun _ _ => p₁ t kill) (fun _ _ => p₂ t kill)
    (ℓ₁ := fun _ j => r j • cfL R (i₁ j).1 (i₁ j).2) (ℓ₂ := fun _ j => cfL R (i₂ j).1 (i₂ j).2) fun _ _ => sum
  refine ⟨1 * len, fun j => r (j % len) • ⟨_, mem a (i₁ (j % len))⟩, fun j => ⟨_, mem a' (i₂ (j % len))⟩, ?_⟩
  simp only [Submodule.coe_smul, ← (Z a).map_smul]
  simp only [hZ]
  refine ⟨this, ?_⟩
  replace sum := sum α β
  rw [kill _ lα, kill _ lβ, sub_zero, sub_zero] at sum
  rw [mul_assoc, sum, one_mul]
  exact Finset.sum_congr rfl fun j m => by rw [Nat.mod_eq_of_lt (Finset.mem_range.1 m)]; rfl

theorem BdIs.theta_boundary_value {φ : A →+* R} (lev : IsLev p V) (md : Mod 𝔬.X T) (le : V ⊆ 𝔫.lev T 0) (nil : IsNilpotent (p : A)) {b δ δ₁ δ₂ u}
    (h : BdIs (a := a) (a' := a') V U 𝔬.raw (φ.comp (Th.Im.ι p A)) b δ δ₁ δ₂ u) : BdIs V U 𝔬.patchedTheta φ b δ δ₁ δ₂ u := by
  replace nil := Th.Im.nil nil
  have this (n g k) : (𝔬.patchedTheta.op A n V ⟨T, U, g, k⟩).push φ V = (𝔬.raw.op _ n V ⟨T, U, g, k⟩).push (φ.comp (Th.Im.ι p A)) V := by
    have z := (adm U lev md le (· = QuotientGroup.mk g)).isZeta nil (𝔬.nonempty_cyc _ nil).some n
    dsimp only [FieldChoices.patchedTheta]
    rw [Th.op_eq, Th.gop_eq_zop_ker nil]
    dsimp only
    rw [limCl_div_mem_eq_ideleClassQuotientHom_eq, Th.push_zop_eq_zop_comp z le _ _ le_rfl, Th.push_zop_eq_zop_comp z le _ _ le_rfl, Th.push_zop_eq_zop_comp z le _ _ le_rfl]; rfl
  have : combs V U 𝔬.patchedTheta φ = combs V U 𝔬.raw (φ.comp (Th.Im.ι p A)) := funext fun n => by simp only [combs, this]
  rw [BdIs, this]; exact h

theorem up_witt (φ : A →+* R) (w : Witt p) : up U φ (algebraMap (PowerSeries (Witt p)) _ (algebraMap _ _ w)) = algebraMap R _ (φ (algebraMap _ A w)) := by
  refine congrArg (algebraMap (LaurentRing₃ R) (FiniteClassGroupRing R U)) (?_ : (HahnSeries.ofPowerSeries ℤ A ((PowerSeries.C w).map (algebraMap _ A))).map φ = HahnSeries.C _)
  rw [PowerSeries.map_C, HahnSeries.ofPowerSeries_C, HahnSeries.map_C]

variable (𝔬 a a')

theorem exists_bdIs (b) : ∃ w : ℤˣ → Witt p, (∀ e, IsUnit (w e)) ∧ ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A], IsNilpotent (p : A) → ∃ e τ,
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (φ : A →+* R) V T, Mod 𝔬.X T → V ⊆ 𝔫.lev T 0 → ∀ (U : OpenSubgroup T.LevelClassGroup) (δ : Fin (a + 1 + (a' + 1)) → (Af 𝔫.K)ˣ →* Rˣ), IsChar p V δ →
    BdIs V U 𝔬.raw φ b δ (δ ∘ Fin.castAdd _) (δ ∘ Fin.natAdd _) (φ (algebraMap _ _ (w e)) • grUnit V U 𝔬 τ φ (δ ∘ Fin.castAdd _) (δ ∘ Fin.natAdd _)) := by
  let := 𝔬.alg; have := Fact.mk B.seven_le
  obtain ⟨w, u, H⟩ := EF.Op.Bd.hasBdry_theta (a + 1) (a' + 1) 𝔬.𝔰 𝔫.X
  refine ⟨fun e => padicIntHom p (Witt p) (u b) * (e.1 * w.1), fun e => ((u b).isUnit.map _).mul ((e.isUnit.map (Int.castRingHom _)).mul w.isUnit), fun A _ _ _ nil => ?_⟩
  obtain ⟨e, H⟩ := H _ _ (𝔬.nonempty_cyc A nil).some.1 b
  refine ⟨e, (𝔬.nonempty_cyc A nil).some, fun R _ _ φ V T md le U δ ch => BigBd.bdIs md le nil ch ?_⟩
  generalize (𝔬.nonempty_cyc A nil).some = τ at H
  have ch' : IsChar p V (upChr U δ) := isChar_map ch fun _ _ => rfl
  have ad := adm U ch.lev md le fun _ => True
  have ac {N} {δ : Fin N → (Af 𝔫.K)ˣ →* (FiniteClassGroupRing R U)ˣ} (c : IsChar p V δ) :=
    EF.Op.Bd.acts_flagged_wt_comp_const (W := FiniteClassGroupRing R U) 𝔫.X c (EF.Op.Bd.CentralCharacter₄.continuous_cen 𝔬.𝔰) (EF.Op.Bd.CentralCharacter₄.part_cen 𝔬.𝔰)
  have tc : NumberField.IsTotallyComplex 𝔫.K := by have X : ArtinAllFields.Cx.Side p 𝔫.K := 𝔫.X; totally_complex
  have cl : IsClassFn (𝔫.lev T 0) (taut 𝔫 R U) := Th.cls_comp (Th.cls_fixed 𝔫 md.fixed U) (MonoidAlgebra.of (LaurentRing₃ R) (T.LevelClassGroup ⧸ U.toSubgroup)).toHomUnits
  have a₁ := ac (Sh.Face.isChar_factors ch' tc).1
  have a₂ := ac (subChar ch' (Fin.natAdd (a + 1)))
  replace H := H (FiniteClassGroupRing R U) (FiniteClassGroupRing R U) (FiniteClassGroupRing R U) (up U φ) _ _ _ (taut 𝔫 R U) _ _ (𝔬.isGlobal nil τ ad.fin ad.X) cl a₁ a₂
  replace H : BigBd V U φ τ b δ _ := hasBdAt_zeta (X := 𝔫.X) (c := fun N _ => (up U φ ∘ τ.1.ker 𝔫.X N ·)) (χ := (up U φ).toMonoidHom.comp (Th.chi τ))
    (fun N _ => by obtain _ | n := N; exacts [(NeZero.ne 0 rfl).elim, isZeta_big U φ ch.lev md le nil τ n]) le ch' H
  have : PComplete p (FiniteClassGroupRing R U) := .of_isNilpotent ch'.nil
  have key {x y : FiniteClassGroupRing R U} (h : x = y) : (u b).1 • (up U φ (e.1 * algebraMap (PowerSeries (Witt p)) _ (algebraMap _ _ w.1)) * x) = φ (algebraMap _ A (padicIntHom p (Witt p) (u b) * (e.1 * w.1))) • y := by
    rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, h, padicIntHom_unique (algebraMap ℤ_[p] (FiniteClassGroupRing R U)),
      ← padicIntHom_unique ((algebraMap R (FiniteClassGroupRing R U)).comp (φ.comp ((algebraMap (Witt p) A).comp (padicIntHom p _))))]
    simp only [map_mul, map_intCast, up_witt, RingHom.comp_apply]
  refine (congrArg (BigBd V U φ τ b δ) (key ?_)).mp H
  refine congrArg (ArtinAllFields.Cx.integ fun s => up U φ (𝔬.kapDist a a' τ s)) (funext fun z => congrArg₂ (· * · : FiniteClassGroupRing R U → FiniteClassGroupRing R U → FiniteClassGroupRing R U) ?_ ?_)
  · exact cenChar_eq 𝔫.X (algebraMap R (FiniteClassGroupRing R U)) (subChar ch (Fin.castAdd _)) (fun _ _ => rfl) _ (EF.Op.Bd.CentralCharacter₄.part_cen 𝔬.𝔰 _)
  · exact cenChar_eq 𝔫.X (algebraMap R (FiniteClassGroupRing R U)) (subChar ch (Fin.natAdd _)) (fun _ _ => by rw [pow_zero, one_mul]; rfl) _ (EF.Op.Bd.CentralCharacter₄.part_cen 𝔬.𝔰 _)

theorem Reads.smul [IsCNL C] {z : R →+* C} {m : FiniteClassGroupRing R U} {θ} (h : Reads z m θ) (r : R) : Reads z (r • m) (algebraMap (𝕆 C) _ (algebraMap C _ (z r)) * θ) := fun g k => by
  refine (congrArg z ((cfL R _ k).map_smul r m)).trans ((z.map_mul r (cf m g k)).trans ?_)
  rw [h, ← Algebra.smul_def, co, co, map_smul, MonoidAlgebra.coeff_smul_apply, algebraMap_smul]
  exact ((BoundaryRing₂.lin k).map_smul _ _).symm


end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
