import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Measure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CentralCharacter
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.Op.BoundaryOperators
open MC IsLocalRing Filter
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Kron (IsDist)
open ArtinSoluble ArtinSoluble.CA Iwasawa
open Sh (TruncatedStageRing)
variable {Y A R Λ H : Type} [TopologicalSpace Y] [CompactSpace Y] [CommRing A] [CommRing R] {μ : Set Y → A} {ν : Set Y → R} {f : Y → A} {g : Y → R}

theorem isSchwartz_of_isLocallyConstant (l : IsLocallyConstant f) : ArtinAllFields.Cx.Lc.IsSch .univ f := ⟨l, .of_compactSpace _, Set.subset_univ _⟩

theorem integ_rel (L : A →+ R) (d : IsDist .univ μ) (d' : IsDist .univ ν) (l : IsLocallyConstant f) (l' : IsLocallyConstant g)
    (e : ∀ V, IsClopen V → ∀ y, L (μ V * f y) = ν V * g y) : L (integ μ f) = integ ν g := by
  have k := l.prodMk l'
  rw [show integ μ f = _ from ArtinAllFields.Cx.Lc.integ_comp d (isSchwartz_of_isLocallyConstant k) Prod.fst rfl, show integ ν g = _ from ArtinAllFields.Cx.Lc.integ_comp d' (isSchwartz_of_isLocallyConstant k) Prod.snd rfl, map_sum]
  refine Finset.sum_congr rfl fun v m => ?_
  obtain ⟨y, rfl⟩ := (Set.Finite.mem_toFinset _).1 m
  exact e _ (k.isClopen_fiber _) y

theorem integ_null (L : A →+ R) (d : IsDist .univ μ) (l : IsLocallyConstant f) (e : ∀ V y, L (μ V * f y) = 0) : L (integ μ f) = 0 :=
  (integ_rel L d (d.map L) l (.const 0) (by simp [e])).trans (integ_rel 0 d (d.map L) l (.const 0) (by simp)).symm

def lC : A →+* LaurentRing₃ A := HahnSeries.C (Γ := ℤ) (R := A)
theorem coeff_mul_laurentConst (x : LaurentRing₃ A) (a k) : LaurentRing₃.coeff k (x * lC a) = LaurentRing₃.coeff k x * a := HahnSeries.coeff_mul_single_zero

def wv (κ : Set Y → LaurentRing₃ A) (f : Y → A) (h : Y → H) (q : H) (k : ℤ) : A := integ (fun V => LaurentRing₃.coeff k (κ V)) fun y => if h y = q then f y else 0

theorem lc_cut {h : Y → H} (k : IsLocallyConstant h) (l : IsLocallyConstant f) (q) : IsLocallyConstant fun y => if h y = q then f y else 0 :=
  k.comp₂ l fun a b => if a = q then b else 0

theorem fibreCoeff_eq_coeff_integ {κ : Set Y → LaurentRing₃ A} (d : IsDist .univ κ) {h : Y → H} (c : IsLocallyConstant h) (l : IsLocallyConstant f) (q k) :
    wv κ f h q k = LaurentRing₃.coeff k (integ κ fun y => lC (if h y = q then f y else 0)) :=
  (integ_rel (LaurentRing₃.coeff k) d (d.map (LaurentRing₃.coeff k)) ((lc_cut c l q).comp lC) (lc_cut c l q) fun _ _ _ => coeff_mul_laurentConst ..).symm

theorem map_fibreCoeff_eq_integ {κ : Set Y → LaurentRing₃ A} (d : IsDist .univ κ) {h : Y → H} (c : IsLocallyConstant h) (l : IsLocallyConstant f) (φ : A →+* R) (q k) :
    φ (wv κ f h q k) = integ (fun V => φ (LaurentRing₃.coeff k (κ V))) fun y => if h y = q then φ (f y) else 0 :=
  integ_rel φ.toAddMonoidHom (d.map (LaurentRing₃.coeff k)) ((d.map (LaurentRing₃.coeff k)).map φ.toAddMonoidHom) (lc_cut c l q) (lc_cut c (l.comp φ) q) fun _ _ _ => by split_ifs <;> simp

variable [CommRing Λ] [IsCNL Λ] [CommGroup Y] [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem st_eq {x y : Λ} {j} : algebraMap Λ (TruncatedStageRing Λ j) x = algebraMap Λ _ y ↔ x - y ∈ maximalIdeal Λ ^ (j + 1) := Ideal.Quotient.eq

theorem eq_of_st (g : Λ →+* R) {x y : Λ} (h : ∀ j (B : Type) [CommRing B] (φ : TruncatedStageRing Λ j →+* B), (∀ a b, g a = g b → φ (algebraMap Λ _ a) = φ (algebraMap Λ _ b)) →
    φ (algebraMap Λ _ x) = φ (algebraMap Λ _ y)) : g x = g y := by
  rw [← RingHom.sub_mem_ker_iff, ← Submodule.Quotient.mk_eq_zero]
  refine IsHausdorff.haus' (I := maximalIdeal Λ) _ fun j => SModEq.zero.2 ?_
  obtain ⟨a, ma, b, mb, e⟩ := Submodule.mem_sup.1 (Ideal.Quotient.eq.1 (h j _ (Ideal.Quotient.factor (le_sup_right (a := RingHom.ker g)))
    fun a b e => Ideal.Quotient.eq.2 (Ideal.mem_sup_left ((RingHom.sub_mem_ker_iff g).2 e))))
  rw [← show a + b = x - y from e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).2 ma, zero_add, ← mul_one b]
  exact Submodule.smul_mem_smul (n := Submodule.Quotient.mk 1) (Ideal.pow_le_pow_right j.le_succ mb) trivial

theorem isUnit_of_coeff {x : 𝕆 Λ} {k} (h : x.coeff k ∉ maximalIdeal Λ) : IsUnit x := by
  obtain ⟨F, a, b⟩ := MC.BoundaryRing₂.exists_laurentSeries_quotient_hom (pow_one (maximalIdeal Λ)).le
  have : maximalIdeal (𝕆 Λ) ≤ RingHom.ker F := 𝕆.maximalIdeal_eq.le.trans (Ideal.map_le_iff_le_comap.2 fun r m =>
    (a (.C r)).trans (by simp [Ideal.Quotient.eq_zero_iff_mem.2 m]))
  exact by_contra fun n => h (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [b, RingHom.mem_ker.1 (this n)]; rfl))

def IsAdicContinuousChar (χ : Y →* Λˣ) : Prop := ∀ j, IsLocallyConstant fun y => algebraMap Λ (TruncatedStageRing Λ j) (χ y).1

theorem lc_mk {h : Y → H} (c : Continuous h) (U : OpenSubgroup H) : IsLocallyConstant fun y => (h y : H ⧸ U.toSubgroup) :=
  (ArtinAllFields.Cx.GlobalReciprocity.smooth_mk U.isOpen').comp_continuous c

theorem exists_unit (p : ℕ) [Fact p.Prime] [IsFiniteZpModule p H] [CompactSpace H] [PComplete p Λ] (κ : ∀ j, Set Y → LaurentRing₃ (TruncatedStageRing Λ j)) (u : ∀ j, IsUnitDist (κ j))
    (nat : ∀ i j (φ : TruncatedStageRing Λ j →+* TruncatedStageRing Λ i), (∀ x, φ (algebraMap Λ _ x) = algebraMap Λ _ x) → ∀ V, IsClopen V → ∀ k, φ (LaurentRing₃.coeff k (κ j V)) = LaurentRing₃.coeff k (κ i V))
    {χ : Y →* Λˣ} (l : IsAdicContinuousChar χ) {h : Y → H} (c : Continuous h) :
    ∃ μ : (𝔸 Λ H)ˣ, ∀ (G : Type) [CommGroup G] [TopologicalSpace G] (φ : H →ₜ* G) U (g : G) k j, algebraMap Λ (TruncatedStageRing Λ j) (co (push _ φ μ.1) U g k) =
      wv (κ j) (fun y => algebraMap Λ _ (χ y).1) (fun y => (φ (h y) : G ⧸ U.toSubgroup)) g k := by
  have d (j k) := (u j).dist.map (LaurentRing₃.coeff k)
  have cut (U j q) := lc_cut (lc_mk c U) (l j) q
  have lim (v : ∀ j, TruncatedStageRing Λ j) (e : ∀ i j (φ : TruncatedStageRing Λ j →+* TruncatedStageRing Λ i), (∀ x, φ (algebraMap Λ _ x) = algebraMap Λ _ x) → φ (v j) = v i) : ∃ a, ∀ j, algebraMap Λ _ a = v j := by
    choose x hx using fun j => (Ideal.Quotient.mk_surjective (v j) : ∃ x, algebraMap Λ (TruncatedStageRing Λ j) x = v j)
    have k {i j} (le : i ≤ j) : algebraMap Λ _ (x j) = v i := by
      rw [← e i j (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ le))) fun _ => rfl, ← hx]; rfl
    obtain ⟨a, ha⟩ := IsPrecomplete.prec' (I := maximalIdeal Λ) x fun {i j} le => by
      simpa [SModEq.sub_mem] using Ideal.pow_le_pow_right i.le_succ (st_eq.1 ((k le_rfl).trans (k le).symm))
    exact ⟨a, fun j => (st_eq.2 (by simpa [SModEq.sub_mem] using ha (j + 1))).symm.trans (k j.le_succ)⟩
  choose a ha using fun (U : OpenSubgroup H) q k => lim (fun j => wv (κ j) (fun y => algebraMap Λ _ (χ y).1) (fun y => (h y : H ⧸ U.toSubgroup)) q k)
    fun i j φ e => integ_rel φ.toAddMonoidHom (d j k) (d i k) (cut U j q) (cut U i q) fun V o y => by split_ifs <;> simp [nat i j φ e V o, e]
  have (U : OpenSubgroup H) : Fintype (H ⧸ U.toSubgroup) := .ofFinite _
  have ha' (U q k j) := (ha U q k j).trans (fibreCoeff_eq_coeff_integ (u j).dist (lc_mk c U) (l j) q k)
  obtain ⟨μ, hμ⟩ := Th.exists_meas a (fun U q j => (eventually_lt_atBot _).mono fun k lt => Ideal.pow_le_pow_right j.le_succ
      (Ideal.Quotient.eq_zero_iff_mem.1 ((ha' U q k j).trans (HahnSeries.coeff_eq_zero_of_lt_order lt)))) fun U V s q k e => eq_of_st (.id Λ) fun j B _ φ _ => congrArg φ <| by
    refine .trans ?_ (map_sum _ (a U · k) s).symm
    simp only [ha]; unfold wv
    refine .trans (congrArg _ (funext fun y => ?_)) (ArtinAllFields.Cx.Lc.integ_sum (d j k) fun q _ => isSchwartz_of_isLocallyConstant (cut U j q))
    simp [e]
  have top (x y : H) : (x : H ⧸ (⊤ : OpenSubgroup H).toSubgroup) = y := QuotientGroup.eq.2 trivial
  have un : IsUnit μ := by
    have : Nontrivial (TruncatedStageRing Λ 0) := Ideal.Quotient.nontrivial_iff.2 (by simpa using (maximalIdeal.isMaximal Λ).ne_top)
    have : Nontrivial (LaurentRing₃ (TruncatedStageRing Λ 0)) := inferInstanceAs (Nontrivial (LaurentSeries _))
    have ne := HahnSeries.coeff_order_eq_zero.not.2 (Bd.CentralCharacter₄.isUnit_integ (.id _) (u 0).dist (u 0).inv
      ((Units.map (lC.comp (algebraMap Λ (TruncatedStageRing Λ 0))).toMonoidHom).comp χ) ((l 0).comp lC)).ne_zero
    have key (k) := ha' ⊤ (1 : H) k 0
    simp only [top _ 1, if_true, ← hμ] at key
    have := isUnit_of_coeff (Λ := Λ) fun m => ne ((key _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 ((pow_one (maximalIdeal Λ)).ge m)))
    have loc := IsLocalHom.of_surjective (proj (A := 𝕆 Λ) (⊤ : OpenSubgroup H)).toRingHom (proj_surjective _)
    refine loc.1 _ ((congrArg IsUnit ?_).mp (this.map MonoidAlgebra.singleOneRingHom))
    ext q : 2
    obtain rfl : q = 1 := q.induction_on (top · 1)
    exact Finsupp.single_eq_same
  refine ⟨un.unit, fun G _ _ φ U g k j => ?_⟩
  by_cases! ex : ∃ x, (φ x : G ⧸ U.toSubgroup) = g
  · obtain ⟨x, e⟩ := ex
    rw [co, ← e, ← co, Th.co_push, un.unit_spec, hμ, ha]
    exact congrArg (integ _) (funext fun y => @if_congr _ _ _ (_) (_) _ _ _ _ (by rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]; rfl) rfl rfl)
  have z : (proj U (push _ φ μ)).coeff (g : G ⧸ U.toSubgroup) = 0 := by
    rw [proj_push φ _ U (mem_of_mem_comap φ U)]
    induction proj (U.comap φ.toMonoidHom φ.continuous) μ using Level.induction with
    | add _ _ a b => rw [map_add]; exact (congrArg₂ (· + ·) a b).trans (add_zero _)
    | single x a => rw [levelMap_single]; simp [ex]
  obtain ⟨F, -, b⟩ := MC.BoundaryRing₂.exists_laurentSeries_quotient_hom (le_refl (maximalIdeal Λ ^ (j + 1)))
  simp only [co, un.unit_spec, z, wv, ex, if_false]
  exact ((b 0 k).trans (by rw [map_zero]; rfl)).trans (integ_null (.id _) (d j k) (.const 0) (by simp)).symm

theorem co_const (r : Λ) (θ : 𝔸 Λ H) (U g k) : co (algebraMap Λ _ r * θ) U g k = r * co θ U g k := eq_of_st (.id Λ) fun j B _ φ _ => congrArg φ <| by
  obtain ⟨F, a, b⟩ := MC.BoundaryRing₂.exists_laurentSeries_quotient_hom (le_refl (maximalIdeal Λ ^ (j + 1)))
  rw [co, IsScalarTower.algebraMap_apply Λ (𝕆 Λ) (𝔸 Λ H), ← Algebra.smul_def, map_smul]
  refine (b (𝕆.of Λ (.C r) * _) k).trans (.trans ?_ (congrArg (Ideal.Quotient.mk _ r * ·) (b _ k).symm))
  rw [map_mul, a, PowerSeries.map_C, PowerSeries.coe_C]; exact HahnSeries.coeff_single_zero_mul

theorem co_one (U : OpenSubgroup H) (g : H) (k) : co (1 : 𝔸 Λ H) U g k = if (g : H ⧸ U.toSubgroup) = 1 ∧ k = 0 then 1 else 0 := eq_of_st (.id Λ) fun j B _ φ _ => congrArg φ <| by
  obtain ⟨F, a, b⟩ := MC.BoundaryRing₂.exists_laurentSeries_quotient_hom (le_refl (maximalIdeal Λ ^ (j + 1)))
  refine (b _ k).trans (.trans ?_ (apply_ite (Ideal.Quotient.mk _) ..).symm)
  generalize (g : H ⧸ U.toSubgroup) = q
  rw [map_one, MonoidAlgebra.one_def]
  by_cases e : q = 1 <;> simp [e]

end ArtinAllFields.EF.Op.BoundaryOperators
