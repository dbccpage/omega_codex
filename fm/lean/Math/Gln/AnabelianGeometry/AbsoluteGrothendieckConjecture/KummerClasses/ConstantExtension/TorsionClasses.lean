import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.ConstantExtension.IndependentRatios
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ConstantFieldExtension

namespace AbsoluteGrothendieck.KummerClassesFrobenius.KummerConstantExtension
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {k k' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k']
  {X : Cv k} {X' : Cv k'} {ι : X.F →+* X'.F}

theorem iota_X (hι : IsConstExt k k' ι) :
    ι (algebraMap (RatFunc k) X.F RatFunc.X) = algebraMap (RatFunc k') X'.F RatFunc.X := by
  rw [hι.base]
  congr 1
  unfold constExt
  rw [← RatFunc.algebraMap_X, ← div_one (algebraMap (Polynomial k) (RatFunc k) Polynomial.X),
    ← map_one (algebraMap (Polynomial k) (RatFunc k)), RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  simp

theorem adm (hι : IsConstExt k k' ι) : Adm ι := by
  refine ⟨⟨algebraMap k k', hι.const⟩, ?_⟩
  rw [iota_X hι]
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc k') X'.F).injective).mpr RatFunc.transcendental_X

theorem pull_up (hι : IsConstExt k k' ι) (E : Dv k X.F) : Pull ι E (ex_up hι E) := by
  intro W
  refine ⟨fun V t hV ht => ?_, fun h => ex_up_apply_not hι E h⟩
  have hV' : Over ι W V := hV
  rw [pt_ord hι hV', ord_unif V ht, one_mul, pt_up_eq hι hV', ex_up_apply_up]

theorem pull_inj (hP : CurvePicardCorrespondences.PullbackProperties) (hC : CurvePicardCorrespondences.ClassStatement) (hι : IsConstExt k k' ι) :
    Function.Injective (pull ι) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c1, c2, -, c4, c5⟩ := hC k X
  obtain ⟨-, -, -, d4, d5⟩ := hC k' X'
  obtain ⟨E, hE⟩ := c1 x
  have h1 : Rep (pull ι x) (ex_up hι E) := (hP k k' X X' ι (adm hι)).1 x E _ hE (pull_up hι E)
  have h2 := d5 _ _ 0 h1
  rw [zero_smul, zero_smul] at h2
  obtain ⟨g, hg0, hg⟩ := (d4 _ _ _ _ h1 h2).2.2.mp hx
  rw [sub_zero] at hg
  have h3 : 0 < dm k' (LL (ex_up hι E)) := (dim_riemannRoch_pos_iff _).mpr ⟨g⁻¹, inv_ne_zero hg0, fun V => by rw [ord_inv, hg V]⟩
  have h4 : dm k' (LL (ex_up hι E)) = dm k (LL E) := (ex_delta_zero hι E).2
  rw [h4] at h3
  obtain ⟨f, hf0, hf⟩ := (dim_riemannRoch_pos_iff _).mp h3
  have hd : deg E = 0 := (c2 E).mpr ⟨x, hE⟩
  have h5 : -E = dv k f := eq_of_le_of_deg (fun V => hf V) (by rw [deg_principal_divisor_eq_zero₂, deg_neg, hd, neg_zero])
  have h6 := c5 _ _ 0 hE
  rw [zero_smul, zero_smul] at h6
  refine (c4 _ _ _ _ hE h6).2.2.mpr ⟨f⁻¹, inv_ne_zero hf0, fun V => ?_⟩
  rw [sub_zero, ord_inv, ← principal_divisor_apply_eq_ord, ← h5, Finsupp.neg_apply, neg_neg]

theorem gen_eq (hι : IsConstExt k k' ι) : FunctionFieldAdelesRiemannRoch.gen k' X'.F = FunctionFieldAdelesRiemannRoch.gen k X.F :=
  (FunctionFieldAdelesRiemannRoch.ext (k := k) (F := X.F) k' X'.F ι hι).1

theorem tor_onto (hD : Dim) (hι : IsConstExt k k' ι) (hi : Function.Injective (pull ι)) (n : ℕ) (y : J X')
    (hn : 1 ≤ n) (hy : n • y = 0) : ∃ x : J X, pull ι x = y := by
  have e1 := hD k X _ n isRiemannGenus_genus (Nat.cast_ne_zero.mpr (by omega))
  have e2 := hD k' X' _ n isRiemannGenus_genus (Nat.cast_ne_zero.mpr (by omega))
  rw [gen_eq hι] at e2
  have hfin : (Tor X' n).Finite := Set.finite_of_ncard_pos (by rw [e2]; positivity)
  have hsub : pull ι '' Tor X n ⊆ Tor X' n := by
    rintro _ ⟨x, hx, rfl⟩
    show n • pull ι x = 0
    rw [← map_nsmul, show n • x = 0 from hx, map_zero]
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_image_of_injective _ hi, e1, e2]) hfin
  have hy' : y ∈ pull ι '' Tor X n := by rw [heq]; exact hy
  obtain ⟨x, -, hx⟩ := hy'
  exact ⟨x, hx⟩

end
end AbsoluteGrothendieck.KummerClassesFrobenius.KummerConstantExtension

namespace AbsoluteGrothendieck.KummerClassesFrobenius
open AbsoluteGrothendieck.CurvePicardCorrespondences
theorem torC {k k' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    [Algebra k k'] (X : Cv k) (X' : Cv k') (ι : X.F →+* X'.F) : TorsionUnderConstantExtension X X' ι := by
  intro hD hP hC hι
  have hi := KummerConstantExtension.pull_inj hP hC hι
  have ht := KummerConstantExtension.tor_onto hD hι hi
  refine ⟨KummerConstantExtension.adm hι, hi, fun g hg => ?_, ht, fun l _ => KummerConstantExtension.rationalTateModule_map_bijective_of_torsion _ hi ht l⟩
  have h1 : FunctionFieldAdelesRiemannRoch.gen k' X'.F = g := by
    rw [KummerConstantExtension.gen_eq hι]
    exact_mod_cast (FunctionFieldAdelesRiemannRoch.eq_genus_of_isRiemannGenus hg).symm
  exact ⟨h1 ▸ FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus, h1⟩
end AbsoluteGrothendieck.KummerClassesFrobenius
