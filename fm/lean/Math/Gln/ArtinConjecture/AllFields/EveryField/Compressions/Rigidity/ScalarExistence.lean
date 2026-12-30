import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.CharacterPoint
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.MassAverage
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.LimitDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.Rat.CompressionRigidity.ScalarExistence
open IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (TruncatedStageRing StageRingProduct Oper)
open ArtinAllFields.Cx (Af IsClassFn)
variable {p : ℕ} [hp : Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {W Λ : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing Λ] [IsCNL Λ] [Algebra W Λ]
  [Algebra ℤ_[p] Λ] [IsScalarTower ℤ_[p] W Λ] [IsLocalHom (algebraMap W Λ)] {𝔣 : Frame W 0 S}

open ArtinSoluble MC in
theorem cheb (𝔫 : Sh.Num F) (g : S.LevelClassGroup) : ∃ v ∉ S.primes, S.toCl (frob v) = g := by
  obtain ⟨g, rfl⟩ : ∃ a, S.toCl a = g := ⟨_, S.toCl_out g⟩
  obtain ⟨q, o, -, -, off, k, -⟩ := chebotarev (K := F.K) S.isLevel.1 g.2 Set.countable_empty
  have n : F.prime q.w ∉ S.primes := fun h => off (F.mover q.w) (by rw [F.mover_smul]; exact S.mem_primes.1 h)
  refine ⟨_, n, ?_⟩
  rw [← Th.limCl_unif 𝔫 n, (𝔫.isLimCl S).frob q.w (fun h => off 1 (by rwa [one_smul])) ⟨q.φ, o.isFrob.1⟩ o.isFrob]
  change toCl F.G S.set _ = toCl F.G S.set _
  rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul, ← cl_coe]; exact cl_eq_one_of_mem_ramKer k

theorem rev_eq {A : Type} [CommRing A] (P : Dat F 0 A) (v k) : P.rev v k = if k = 0 then 1 else if k = 1 then -(1 - P.a v 0) else 0 := by
  obtain _ | _ | k := k <;> simp [Dat.rev, Dat.Q, RankInduction₂.poly, Polynomial.coeff_one, Polynomial.coeff_X, neg_add_eq_sub]

variable (Λ) in
theorem exists_point (𝔫 : Sh.Num F) (odd : Odd p) (dp : S.IsDeep) (U : S.HasSplitArtinAndInjectiveUnits) (ρ : RankOneLetters.Root 𝔣) (χ : S.LevelClassGroup →ₜ* ℤ_[p]ˣ) : ∃ (g : 𝕋 (OO W) F 0 →+* OO Λ) (φ : ∀ j, TruncatedStageRing 𝔣.Λ j →ₐ[W] TruncatedStageRing Λ j), IsLocalHom g ∧
    hecke (Cond.all (OO W) 0 {} S) ≤ RingHom.ker g ∧ g.comp 𝔣.x = (Sh.lim Λ).comp (Sh.sqMap fun i => (φ i.1).toRingHom) ∧
    (∀ j a, φ j (algebraMap 𝔣.Λ _ (ρ.δ a)) = algebraMap ℤ_[p] _ (χ (S.art a))) ∧ ∀ v, g (1 - (uT _ F 0).a v 0) = Sh.lim Λ fun _ => algebraMap ℤ_[p] _ (χ (S.toCl (frob v.1))) := by
  have pm : (p : OO W) ∈ maximalIdeal _ := map_natCast (Fr.const W) p ▸ map_nonunit _ _ (IsScal.p_mem (O := W))
  obtain ⟨g, ψ, loc, x, hψ, rel, ker, of⟩ := exists_of odd pm ((Fr.const W).comp (algebraMap _ _)) χ
  obtain ⟨f, _, hf⟩ := exists_eval (𝔣 := 𝔣) (coordinate_mem_maximalIdeal (IsScal.p_mem (O := W)) (algebraMap _ _) χ) x
  obtain ⟨G, _, hG⟩ := exists_isLocalHom_limit (algebraMap W Λ)
  have gl := RankOneLetters.GlobalCharacters.glob_of (ρ := ρ) (g := g.toRingHom) pm dp U rel of
  have inj : Function.Injective (Fr.const W) := (FaithfulSMul.algebraMap_injective (ArtinSoluble.UltraRing W) (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing W))).comp (FaithfulSMul.algebraMap_injective W (ArtinSoluble.UltraRing W))
  have val (a) : Fr.const W (f (ρ.δ a)) = g.toRingHom (ρ.val a) := (hf _).symm
  have δ (a) : f (ρ.δ a) = algebraMap ℤ_[p] W (χ (S.art a)) := inj <| by
    obtain ⟨v, n, e⟩ := cheb 𝔫 (S.art a)
    conv_lhs => rw [← div_mul_cancel a (S.sec (S.art a))]
    rw [ρ.δ.map_mul, Units.val_mul, map_mul f, RingHom.map_mul, val, val, gl.unit _ (S.mem_U.2 (by rw [map_div, U.artin_section, div_self'])), one_mul, ← e]
    exact (gl.frob ⟨v, fun k => n (S.mem_primes.2 (S.isLevel.2 k))⟩ n).trans ((of.a _).trans (hψ _).symm)
  have ex (j) : ∃ φ : TruncatedStageRing 𝔣.Λ j →ₐ[W] TruncatedStageRing Λ j, ∀ a, φ (algebraMap 𝔣.Λ _ a) = algebraMap Λ _ (algebraMap W Λ (f a)) :=
    ⟨Ideal.quotientMapₐ _ ((Algebra.ofId W Λ).comp f) (.trans (Ideal.pow_right_mono (fun a m => map_nonunit (algebraMap W Λ) _ (map_nonunit f.toRingHom a m)) _) (Ideal.le_comap_pow _ _)), fun _ => rfl⟩
  choose φ hφ using ex
  have red {A : Type} [CommRing A] [IsCNL A] (a : StageIndex₂ → A) : Sh.lim A (fun i => algebraMap A _ (a i)) = ultraLimitHom A a := Sh.lim_red _ a
  refine ⟨G.comp g.toRingHom, φ, inferInstance, fun a m => (congrArg G (ker m)).trans G.map_zero, RingHom.ext ((Sh.red_surjective 𝔣.Λ).forall.2 fun a => ?_),
    fun j a => by rw [hφ, δ, ← IsScalarTower.algebraMap_apply ℤ_[p] W Λ]; rfl, fun v => ?_⟩
  · change G (g (𝔣.ι (Sh.lim _ _))) = Sh.lim Λ fun i => φ i.1 (algebraMap 𝔣.Λ _ (a i))
    simp only [Sh.lim_red, hf, hG, hφ, red]
  rw [G.comp_apply, RingHom.map_sub, RingHom.map_one]
  refine (congrArg G ((of.a v).trans (hψ _).symm)).trans ((hG fun _ => algebraMap ℤ_[p] W _).trans ?_)
  rw [← IsScalarTower.algebraMap_apply, ← red]; rfl

theorem exists_has (𝔫 : Sh.Num F) (odd : Odd p) (dp : S.IsDeep) (full : S.Full) (ρ : RankOneLetters.Root 𝔣) (χ : S.LevelClassGroup →ₜ* ℤ_[p]ˣ) {ξ : ∀ i : StageIndex₂, (Af 𝔫.K)ˣ →* (TruncatedStageRing Λ i.1)ˣ}
    (cl : ∀ i : StageIndex₂, IsClassFn (𝔫.lev S i.2) (ξ i)) (lim : ∀ j (a : ℕ → (Af 𝔫.K)ˣ), ∀ᶠ m in ArtinSoluble.NatHyperfilter, (ξ (j, m) (a m))⁻¹.val = algebraMap ℤ_[p] _ (χ (𝔫.limCl S a)).val) :
    ∃ (g : 𝕋 (OO W) F 0 →+* OO Λ) (m : ∀ i : StageIndex₂, Oper 1 (TruncatedStageRing 𝔣.Λ i.1) 𝔫.X (𝔫.lev S i.2) → TruncatedStageRing Λ i.1), IsLocalHom g ∧ hecke (Cond.all (OO W) 0 {} S) ≤ RingHom.ker g ∧
      𝔣.Has (𝔣.ord 𝔫) g (fun T => Sh.lim _ fun i => m i (T i)) ∧
      ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ φ : TruncatedStageRing 𝔣.Λ i.1 →ₐ[W] TruncatedStageRing Λ i.1, ∀ T r, IsSc (Oper.twistBy (ξ i) (Oper.push T φ.toRingHom (𝔫.lev S i.2))) r → m i T = r := by
  obtain ⟨g, φ, loc, ker, comm, δ, fr⟩ := exists_point Λ 𝔫 odd dp (BaseChange₃.UnitsAndCharacters.hypU full) ρ χ
  have st : ∀ j, Sh.IsSt p (TruncatedStageRing Λ j) := Sh.isSt_st (map_natCast (algebraMap W Λ) p ▸ map_nonunit _ _ (IsScal.p_mem (O := W)))
  have pic : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ x, ∃ y u, ArtinAllFields.Cx.IsSUnit (𝔫.lev S i.2) (x / y ^ p / ArtinAllFields.Cx.princ u) := Pat.StageUltrafilter₃.of_forall fun _ => MC.MainConjecturePropagation.KatzOperator.pic 𝔫 full
  obtain ⟨m, h⟩ := Filter.skolem.1 (pic.mono fun i h => exists_stage 𝔫.X ⟨𝔫.isLev S _, (st i.1).nil, fun _ => .const 1⟩ h (cl i))
  have ae := Sh.HomotopyMultiplicities.ae_lim Λ
  refine ⟨g, fun i T => m i (T.push (φ i.1).toRingHom _), loc, ker, ⟨fun v hv k T => ?_, ?_⟩, h.mono fun i h => ⟨φ i.1, fun _ => h.1 _⟩⟩
  · have cg {a b : StageRingProduct (TruncatedStageRing Λ)} (h : ∀ᶠ i in StageUltrafilter₃, a i = b i) : Sh.lim Λ a = Sh.lim Λ b := (RingHom.sub_mem_ker_iff _).1 (ae _ (h.mono fun _ => sub_eq_zero.2))
    have e : g ((uT _ F 0).rev v k) = Sh.lim Λ fun i => if k = 0 then 1 else if k = 1 then -(ξ i (ArtinAllFields.Cx.unif (𝔫.pl v.1 i.2)))⁻¹.val else 0 := by
      rw [rev_eq]; split_ifs
      · exact g.map_one.trans (Sh.lim Λ).map_one.symm
      · rw [g.map_neg, fr, ← RingHom.map_neg, ← MC.Th.limCl_unif 𝔫 hv]
        exact cg (Pat.StageUltrafilter₃.of_forall fun j => (lim j _).mono fun _ e => congrArg Neg.neg e.symm)
      · exact g.map_zero.trans (Sh.lim Λ).map_zero.symm
    have off : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, 𝔫.pl v.1 i.2 ∉ 𝔫.lev S i.2 := Pat.StageUltrafilter₃.of_forall fun _ => (𝔫.mem_lev S v.1).mono fun _ h => mt h.1 hv
    have mul (i : StageIndex₂) (a b : Oper 1 (TruncatedStageRing 𝔣.Λ i.1) 𝔫.X (𝔫.lev S i.2)) : (a * b).push (φ i.1).toRingHom (𝔫.lev S i.2) = a.push (φ i.1).toRingHom _ * b.push (φ i.1).toRingHom _ :=
      (Oper.pushHom _ le_rfl).map_mul a b
    have hk (i : StageIndex₂) (o : 𝔫.pl v.1 i.2 ∉ 𝔫.lev S i.2) : (𝔫.hecke 1 S (TruncatedStageRing 𝔣.Λ) v.1 k i).push (φ i.1).toRingHom (𝔫.lev S i.2) = Oper.hecke _ _ (𝔫.pl v.1 i.2) k := by
      apply Oper.push_hecke <;> first | exact le_rfl | exact o | exact 𝔫.isLev S _
    rw [e, ← RingHom.map_mul]
    constructor <;> refine cg ((h.and off).mono fun i h => h.1.2.1 _ h.2 k _ _ ?_) <;> rw [Pi.mul_apply, mul, hk i h.2]
    exacts [.head _, .tail _ (.head _)]
  rw [show Sh.top (0 + 1) 𝔫.K = 0 by simp [Sh.top]]
  refine vec_frame 𝔫 dp ρ _ ae comm (m := m) fun y ok e => ?_
  have : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ a, 𝔫.stageCharacter₂ y i 0 (ArtinAllFields.Cx.part (𝔫.lev S i.2) a) = (ξ i (ArtinAllFields.Cx.part (𝔫.lev S i.2) a))⁻¹ := Pat.los fun a =>
    (𝔫.chrs_eq_delta_lim ok fun i => ArtinAllFields.Cx.part (𝔫.lev S i.2) (a i)).mp <| Pat.StageUltrafilter₃.of_forall fun j => (lim j fun m => ArtinAllFields.Cx.part (𝔫.lev S m) (a (j, m))).mono fun n l c => Units.ext <| by
      rw [(𝔫.isLimCl S).unram _ (.of_forall fun m => ArtinAllFields.Cx.GlobalReciprocity.part_mem_sUnits _ _), ← δ] at l
      rw [c, e]; exact l.symm
  exact (h.and this).mono fun i h => h.1.2.2 _ h.2

theorem scal [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : Setting p} {n} {S : D.K.Lev} {𝔱 : ComplexChoices W D} (ρ : RankOneLetters.Root (𝔱.fr 0 S)) (dp : S.IsDeep) (hS : S.Large) (s) (χ : Chr n S 𝔱) :
    ∃ σ : Scal n S 𝔱, σ.IsCharacterScalars s χ := by
  have odd : Odd p := hp.1.odd_of_ne_two (by have := D.B.seven_le; omega)
  have : IsLocalHom (algebraMap W (𝔱.fr n S).Λ) := ⟨fun a u => by simpa [← MvPowerSeries.c_eq_algebraMap] using u.map MvPowerSeries.constantCoeff⟩
  cases s
  · obtain ⟨g, m, a, b, c, d⟩ := exists_has 𝔱.𝔫 odd dp hS.1 ρ χ.χ⁻¹ χ.cls fun j a => (χ.lim j a⁻¹).mono fun _ e => by
      rwa [Pi.inv_apply, MonoidHom.map_inv, MonoidHom.map_inv, map_inv χ.χ] at e
    exact ⟨⟨m, g, a, b, c⟩, d⟩
  obtain ⟨g, m, a, b, c, d⟩ := exists_has 𝔱.𝔫 odd dp hS.1 ρ χ.χ (ξ := fun i => (χ.st i)⁻¹) (fun i => Pat.cls_comp (χ.cls i) Inv.inv) χ.lim
  refine ⟨⟨m, g, a, b, c⟩, d.mono fun i => .imp fun φ h T r k => h T r ?_⟩
  have nil := (Sh.isSt_st (MC.LValueAlgebra.p_Λ (𝔱.fr n S)) i.1).nil
  rw [move, fl, AlgHom.comp_apply, flip_one, Oper.twistBy_dual _ (χ.cls i), ← flip_one] at k
  have := sc_flip ⟨𝔱.𝔫.isLev S _, nil, fun _ => .const 1⟩ k
  rwa [Oper.flip_flip _ (𝔱.𝔫.isLev S _) nil] at this

end ArtinAllFields.EF.Rat.CompressionRigidity.ScalarExistence
