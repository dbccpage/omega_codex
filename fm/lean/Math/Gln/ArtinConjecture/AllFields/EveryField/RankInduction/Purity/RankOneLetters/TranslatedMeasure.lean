import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.OrdinaryComplex
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.KatzMeasure
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.StageLetters
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Values
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleMonotone
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
open IsLocalRing Filter MC MC.MainConjecturePropagation ArtinSoluble.Iwasawa
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (TruncatedStageRing StageRingProduct)
open ArtinAllFields.Cx (Af)
variable {p : ℕ} [Fact p.Prime] {W B : Type} [CommRing W] [Algebra ℤ_[p] W] [CommRing B]

theorem scal_exact {K : Type} [Field K] [NumberField K] {X : ArtinAllFields.Cx.Side p K} {S T} {δ : Fin 1 → (Af K)ˣ →* Wˣ} {ψ} (g : KatzOperator.IsGlob p S (δ 0) ψ) (κ : X.KroneckerData W) {k}
    (e : Zeta.kernel κ 1 1 = k) {la} (le : S ⊆ T) (lev : ArtinAllFields.Cx.IsLev p T) (cl : ArtinAllFields.Cx.IsClassFn T la) :
    Scal δ (Sh.Oper.zeta X S T k la) (Zeta.zetaOne κ T fun a => la a * (ψ (a ^ (1 : ℤ))).1) ∧
      Scal δ (Sh.Oper.zeta X S T k la).flip (Zeta.zetaOne κ T fun a => la a * (ψ (a ^ (-1 : ℤ))).1) := by
  have h {δ : Fin 1 → _} {ψ} (g : KatzOperator.IsGlob p S (δ 0) ψ) : Scal δ (Sh.Oper.zeta X S T k la) (Zeta.zetaOne κ T fun a => la a * (ψ a).1) :=
    .of_gen ((g.hasMass_zeta κ e le lev cl).onZero g fun v => null_symm (Sh.Oper.hecke_zeta_le (X.isStdZ lev g.ok.nil (e ▸ Zeta.isKernel κ 1 1) cl) g.ok.lev le v 1))
  simp only [zpow_neg, zpow_one, map_inv]
  exact ⟨h g, (h (δ := fun _ => (δ 0)⁻¹) (glob_inv g)).flip g.ok.lev g.ok.nil fun k => by rw [Subsingleton.elim k.rev 0]⟩

theorem exists_taylor {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S T : F.Lev} [ArtinSoluble.CA.IsCNL B] [IsCoef p W] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
    [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* B} (l : Pat.IsLim StageUltrafilter₃ x) (𝒪 : OrdTh E W) (nil : ∀ j, nilradical (R j) ^ (j + 1) = ⊥) (le : S.DeepLE T) (hU : T.HasSplitArtinAndInjectiveUnits)
    {y : Sh.Datum 1 (StageRingProduct R) S} (ok : y.Ok) {ψ} (sec : KatzOperator.IsSec D (y.δ 0) ψ) {k : ∀ i : StageIndex₂, D.X.KroneckerData (R i.1)} (hk : ∀ i, Zeta.kernel (k i) 1 1 = Sh.StageRingComparison.ker 1 (R i.1) (D.kr 𝒪 i.2)) (σ : ℤ) :
    ∃ δ : ArtinAllFields.Pt (OO W) T.LevelClassGroup B, IsLocalHom δ ∧ (∀ w, δ (algebraMap _ _ (ultraLimitHom W w)) = x fun i => algebraMap W _ (w i)) ∧ (∀ c, (δ.chr c).1 = x (y.δ 0 (S.sec (Th.low le.le c ^ σ))).1) ∧
      ∀ U q, (proj U (δ.taylor (p := p) ((Pat.real 𝒪.κ).katz T))).coeff q =
        x fun i => Zeta.zetaOne (k i) (D.lev T i.2) fun a => (if Th.cls D U i.2 a = q then 1 else 0) * (ψ i (a ^ σ)).1 := by
  have : ArtinSoluble.CA.IsCNL (T.𝔸 (OO W) 1) := {}
  obtain ⟨z, oz, ez⟩ : ∃ z : Sh.Datum 1 (StageRingProduct R) T, z.Ok ∧ ∀ a, z.δ 0 a = y.δ 0 (S.sec (Th.low le.le (T.art a) ^ σ)) :=
    ⟨⟨fun _ => .mk' (fun a => y.δ 0 (S.sec (Th.low le.le (T.art a) ^ σ))) fun _ _ => by simp only [map_mul, mul_zpow], 0, 0⟩,
      ⟨fun w m => if k : w ∈ S then ok.deep w k else .inr (le.deep w m k), ok.ring, fun i => have := (ok.ring i.1).isLocal
        ⟨fun _ a => (ok.small i).δ 0 (S.sec (Th.low le.le (T.art a) ^ σ)), fun _ _ => not_isUnit_zero⟩⟩, fun _ => rfl⟩
  obtain ⟨δ, un, -⟩ := oz.exists_under W l nil
  have ⟨φ, eφ, eδ⟩ := un
  have lo (a) (u : IsUnit (δ a)) : IsUnit a := by_contra fun n => by
    obtain ⟨a, h, rfl⟩ := (Sh.FixedFieldPlaces.mem_max (Pat.isLim W (T.Tor 1)) (Sh.Datum.ok_iw_of_isDeep W oz.deep (.id (T.Tor 1))).ring a).1 n
    exact (Sh.FixedFieldPlaces.mem_max l ok.ring _).2 ⟨_, fun i => (h i).map (φ i), (eδ a).symm⟩ u
  refine ⟨δ.pull (T.glob 0), ⟨fun a u => (isLocalHom_push (A := OO W) (T.glob (0 : Fin 1))).1 a (lo _ u)⟩,
    fun w => (congrArg δ ((push (OO W) (T.glob (0 : Fin 1))).commutes _)).trans ?_, fun c => ?_, fun U q => ?_⟩
  · rw [← Pat.lim_algebraMap, eδ]; simp only [AlgHom.commutes]
  · rw [ArtinAllFields.Pt.chr_pull]
    refine (congrArg δ (Pat.lim_of (g := fun _ => T.emb (0 : Fin 1) (T.sec c)) tendsto_const_nhds)).symm.trans ?_
    simp only [eδ, eφ, ez, hU.artin_section]
  have s : KatzOperator.IsSec D (z.δ 0) fun i => (zpowGroupHom σ).comp (ψ i) := ⟨fun i => Pat.cls_comp (Pat.RankOne₂.cls_mono (sec.cls i) (D.lev_mono _ le.le _)) (· ^ σ),
    fun a => (sec.lim fun i => a i ^ σ).mono fun i e => by rw [ez, hU.artin_section, Th.low_limCl, ← map_zpow]; rw [map_zpow] at e; exact e⟩
  have a := (s.approx_down (la := fun i a => if Th.cls D U i.2 a = q then 1 else 0) l un (D.exists_isEventuallySameKernel 𝒪.κ).choose_spec hk (letter_quot U (if · = q then 1 else 0))
    (by simpa only [Function.comp_def, apply_ite δ, RingHom.map_one, RingHom.map_zero] using approx_ind D l U q)).lim fun _ => 1
  simp only [one_mul, MonoidHom.comp_apply, zpowGroupHom_apply, ← MonoidHom.map_zpow] at a
  rw [a, show D.limCl T (fun _ => 1) = 1 from MonoidHom.map_one _, tendsto_const_nhds.limUnder_eq, Function.comp_apply, ← CyclicPatchedModules.Sd.map_shift, coeff_proj_mapCoeff]
  exact congrArg δ (integ_ind _ U q).symm

open scoped RankInduction₂.Fr
variable [IsScal p W] {D : Setting p} {S T : D.K.Lev} {𝔱 : ComplexChoices W D} [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱)
seal Scal Sh.Oper.zeta Sh.Oper.flip

theorem Root.val_katz (ρ : Root (𝔱.fr 0 S)) (dp : S.IsDeep) (full : S.Full) (l : S.DeepLE T) (s : Bool) : ∃ δ : ArtinAllFields.Pt (OO 𝔷.W₀) T.LevelClassGroup (OO (𝔱.fr 0 S).Λ), IsLocalHom δ ∧
    (∀ w, δ (algebraMap _ _ (ultraLimitHom 𝔷.W₀ w)) = ultraLimitHom _ fun i => algebraMap 𝔷.W₀ _ (w i)) ∧ (∀ c, (𝔱.fr 0 S).ι (δ.chr c).1 = ρ.val (S.sec (Th.low l.le c ^ (cond s (-1) 1 : ℤ)))) ∧
    ∀ (B : Type) [CommRing B] (g : 𝕋 (OO W) D.K 0 →+* B) val, (𝔱.fr 0 S).Has ((𝔱.fr 0 S).ord 𝔱.𝔫) g val → ∀ U (a : T.LevelClassGroup),
      val (𝔷.op 0 S ((none, s), ⟨T, U, a, 0⟩)) = g ((𝔱.fr 0 S).ι ((proj U (δ.taylor (p := p) ((Pat.real 𝔷.𝒪.κ).katz T))).coeff a)) := by
  obtain ⟨ψ, sec⟩ := KatzOperator.exists_sec 𝔱.𝔫 (ρ.ok dp) 0
  choose κ hκ using fun i : StageIndex₂ => KatzOperator.exists_zetaKernel_eq_of_isNilpotent (𝔱.𝔫.kr 𝔷.𝒪 i.2) ((ρ.ok dp).ring i.1).nil
  have : ArtinSoluble.CA.IsCNL (OO (𝔱.fr 0 S).Λ) := show ArtinSoluble.CA.IsCNL (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing (𝔱.fr 0 S).Λ)) from {}
  obtain ⟨δ, lo, w, c, m⟩ := exists_taylor (B := OO (𝔱.fr 0 S).Λ) (x := Sh.lim (𝔱.fr 0 S).Λ) (by exact Sh.isLim_lim _) 𝔷.𝒪 (nilradical_st (MC.LValueAlgebra.p_Λ _)) l (full.ample.mono l).hypU (ρ.ok dp) sec hκ (cond s (-1) 1)
  refine ⟨δ, lo, fun a => (w a).trans (Sh.lim_red (𝔱.fr 0 S).Λ fun i => algebraMap 𝔷.W₀ _ (a i)), fun a => (congrArg _ (c a)).trans (ρ.x_δ _), fun B _ g val h U a => ?_⟩
  rw [m]
  refine ρ.val_scal dp full h ?_
  filter_upwards [sec.isGlob (ρ.ok dp) full, op_katz 𝔷 0 S T U a 0] with i g e
  have k := scal_exact g (κ i) (hκ i) (𝔱.𝔫.lev_mono _ l.le _) (𝔱.𝔫.isLev T _) (Pat.cls_comp (Th.cls_fn 𝔱.𝔫 U i.2) fun q => if q = a then 1 else 0)
  cases s <;> simp only [ZetaOperatorFamily.op, cond_true, cond_false, e, true_and]
  exacts [k.1, k.2]

theorem Root.val_zero (ρ : Root (𝔱.fr 0 S)) (dp : S.IsDeep) (full : S.Full) (le : S ≤ T) {g : 𝕋 (OO W) D.K 0 →+* B} {val} (h : (𝔱.fr 0 S).Has ((𝔱.fr 0 S).ord 𝔱.𝔫) g val)
    (s U a) {k} (ne : k ≠ 0) : val (𝔷.op 0 S ((none, s), ⟨T, U, a, k⟩)) = 0 := by
  obtain ⟨ψ, sec⟩ := KatzOperator.exists_sec 𝔱.𝔫 (ρ.ok dp) 0
  rw [ρ.val_scal dp full h (c := 0), RingHom.map_zero, RingHom.map_zero]
  filter_upwards [sec.isGlob (ρ.ok dp) full, op_katz 𝔷 0 S T U a k] with i g e
  obtain ⟨κ, hκ⟩ := KatzOperator.exists_zetaKernel_eq_of_isNilpotent (𝔱.𝔫.kr 𝔷.𝒪 i.2) g.ok.nil
  have k := scal_exact g κ hκ (𝔱.𝔫.lev_mono _ le _) (𝔱.𝔫.isLev T _) (Pat.cls_const 0)
  simp only [zero_mul, Pat.ClsLin.zero (Z := Zeta.zetaOne κ (𝔱.𝔫.lev T i.2)) fun _ _ => Zeta.zetaOne_lin _ (𝔱.𝔫.isLev T _) g.ok.nil] at k
  cases s <;> simp only [ZetaOperatorFamily.op, cond_true, cond_false, e, ne, false_and, if_false]
  exacts [k.1, k.2]

end ArtinAllFields.EF.RankInduction₂.Purity₃.RankOneLetters
