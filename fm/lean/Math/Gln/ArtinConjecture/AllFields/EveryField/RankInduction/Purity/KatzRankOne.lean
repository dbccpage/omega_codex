import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.TranslatedMeasure
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.GaloisGlobalCharacters
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open Pat (OO ultraLimitHom)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : Setting p} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}

open ArtinSoluble.Iwasawa ArtinSoluble.CA in
theorem RankOneLetters.coeff_taylor {O A B G : Type} [CommRing O] [CommRing A] [CommRing B] [IsCNL O] [IsCNL B] [ArtinSoluble.PComplete p O] [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G]
    (δ : ArtinAllFields.Pt O G A) (lo : IsLocalHom δ) (f : A →+* B) (lo' : IsLocalHom f) (μ) (o : O →+* B) (χ : G → B) (ho : ∀ a, f (δ (algebraMap _ _ a)) = o a) (hχ : ∀ c, f (δ.chr c).1 = χ c)
    (U : OpenSubgroup G) (a : G) : f ((proj U (δ.taylor (p := p) μ)).coeff a) = CyclicPatchedModules.integ (mapCoeff _ o μ) fun x => (if x / a ∈ U then 1 else 0) * χ x := by
  have : IsLocalHom (δ.map f) := ⟨fun a u => lo.1 a (lo'.1 _ u)⟩
  rw [← coeff_proj_mapCoeff, show mapCoeff G f (δ.taylor (p := p) μ) = (δ.map f).taylor (p := p) μ by rw [ArtinAllFields.Pt.taylor_map]; rfl, ← integ_ind]
  simp only [CyclicPatchedModules.conv, one_mul]
  refine ((letter_quot U fun q => if q = a then 1 else 0).integ_taylor (δ.map f) μ).trans (congrArg₂ (fun o => CyclicPatchedModules.integ (mapCoeff G o μ)) (RingHom.ext ho) (funext fun x => ?_))
  exact (mul_comm _ _).trans (congrArg₂ _ (if_congr QuotientGroup.eq_iff_div_mem rfl rfl) (hχ x))

theorem ZetaOperatorFamily.katz_one (𝔷 : ZetaOperatorFamily 𝔱) (dp : S.IsDeep) (hS : S.Large) (l : S.DeepLE T) {B : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] {g : 𝒰 (OO W) D.K 0 →+* B} [IsLocalHom g]
    (ker : Cond.all (OO W) 0 {} S ≤ RingHom.ker g) {o : OO 𝔷.W₀ →+* B} (ho : ∀ w, o (ultraLimitHom _ w) = g (algebraMap (OO W) _ (ultraLimitHom W fun i => algebraMap _ W (w i))))
    {val} (has : (𝔱.fr 0 S).Has ((𝔱.fr 0 S).ord 𝔱.𝔫) (g.comp (data (OO W) D.K 0).toRingHom) val) {s : Bool} {χ : T.LevelClassGroup → B}
    (hχ : ∀ a, χ (T.toCl a) = g ((uS (OO W) D.K 0).mat (bif s then a⁻¹ else a) 0 0)) (lt : CyclicPatchedModules.IsLetter χ) (U : OpenSubgroup T.LevelClassGroup) (a : T.LevelClassGroup) (k : ℤ) :
    val (𝔷.op 0 S ((none, s), ⟨T, U, a, k⟩)) =
      if k = 0 then CyclicPatchedModules.integ (ArtinSoluble.Iwasawa.mapCoeff _ o ((Pat.real 𝔷.𝒪.κ).katz T)) fun x => (if x / a ∈ U then 1 else 0) * χ x else 0 := by
  obtain ⟨ρ⟩ := RankOneLetters.nonempty_root (𝔱.fr 0 S) dp
  obtain ⟨δ, lo, w, c, h⟩ := ρ.val_katz 𝔷 dp hS.toFull l s
  have : IsLocalHom (data (OO W) D.K 0).toRingHom := ⟨(Ser.isLocalHom_ser (data (OO W) D.K 0)).1⟩
  have : ArtinSoluble.CA.IsCNL (OO 𝔷.W₀) := {}
  obtain ne | rfl := ne_or_eq k 0; · rw [if_neg ne, ρ.val_zero 𝔷 dp hS.toFull l.le has s U a ne]
  rw [if_pos rfl, h B _ val has, ← RingHom.comp_apply]
  refine RankOneLetters.coeff_taylor δ lo _ inferInstance _ o χ (fun x => ?_) (fun x => ?_) U a
  · obtain ⟨x, rfl⟩ := Sh.Tot.ultralimit_surjective (A := 𝔷.W₀) x
    rw [w, ho, RingHom.comp_apply, RingHom.comp_apply, ← (data (OO W) D.K 0).commutes, ← (𝔱.fr 0 S).scalar]
    simp only [MvPowerSeries.algebraMap_apply, Function.comp_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · rw [RingHom.comp_apply, c, ← T.toCl_out x, hχ, MC.Th.low_toCl, ← ρ.val_sec dp hS.toFull (MC.LValueAlgebra.small (𝔱.fr 0 S) (g.comp (data (OO W) D.K 0).toRingHom)).1 g ker]
    cases s <;> simp only [cond_true, cond_false, zpow_neg, zpow_one, map_inv S.toCl, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

end ArtinAllFields.EF.RankInduction₂.Purity₃
