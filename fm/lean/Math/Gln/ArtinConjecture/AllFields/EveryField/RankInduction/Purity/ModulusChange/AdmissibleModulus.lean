import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.PrimitiveModulus
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.EulerNormRelation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RankOneLetters.OrdinaryComplex
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ProductRules
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open IsLocalRing Filter MC ArtinSoluble.Iwasawa ArtinSoluble.CA
open Pat (OO StageIndex₂ StageUltrafilter₃)
open scoped Fr
open ArtinSoluble.L.Op (Witt)
variable {p : ℕ} [Fact p.Prime]
variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] {D : Setting p} {𝔱 : ComplexChoices W D} {𝔷 : ZetaOperatorFamily 𝔱} {n : ℕ} {S T T' : D.K.Lev} {κ : 𝔷.Kind}

theorem ModulusChange.exists_scal [IsScal p (Witt p)] [Algebra ℤ_[p] (Witt p)] {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} (𝔬 : FieldChoices 𝔨 𝔫) {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A]
    (st : Sh.IsSt p A) {c : ThetaCoefficientIndex D.K} {V} (md : MC.Mod 𝔬.X c.S) (le : V ⊆ 𝔫.lev c.S 0) (full : MainConjecturePropagation.ThetaPropagation.Full V) {δ : Fin 1 → (ArtinAllFields.Cx.Af 𝔫.K)ˣ →* Aˣ} (ch : ArtinAllFields.Cx.IsChar p V δ)
    (sm : ∀ a, IsNilpotent ((δ 0 a).1 - 1)) (s : Bool) :
    ∃ r, RankOneLetters.Scal δ (cond s (𝔬.patchedTheta.op A 0 V c).flip (𝔬.patchedTheta.op A 0 V c)) r ∧ ¬ IsUnit (r - algebraMap _ A (c.of (𝔬.one (Witt p)))) := by
  cases s; · exact (ModulusChange.exists_scalar 𝔬 st md le full ch sm).imp fun _ => And.imp_left RankOneLetters.Scal.of_gen
  obtain ⟨r, a, b⟩ := ModulusChange.exists_scalar 𝔬 st md le full (δ := fun k => (δ k.rev)⁻¹) ⟨ch.1, ch.2, fun k => (ch.3 k.rev).inv⟩
    fun a => RankOneLetters.inv_sub_mem (I := nilradical A) (a := δ 0 a) (b := 1) (sm a)
  exact ⟨r, (RankOneLetters.Scal.of_gen a).flip ch.lev ch.nil fun _ => rfl, b⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem ZetaOperatorFamily.reg_curve [MC.Ints p (Witt p)] [MC.Fits p (Witt p)] (dp : S.IsDeep) (hS : S.Large) {j} (l : (𝔷.𝔬 j).X ⊔ S ≤ T)
    (h : IsPrimitive (MC.Xi D.B (𝔷.𝔨 j).s MC.Ints.unr (1 : ArtinSoluble.MatRep D.K.G Unit (Witt p)) T)) (s) : 𝔷.Reg S (some j, s) T ⊥ := by
  intro B _ _ _ _ g val μ ν loc _ has e z U a k _
  have sc : IsScal p (Witt p) := (MC.exists_wittExtensionIntegers_witt (p := p)).elim fun _ h => h.2
  have : Algebra ℤ_[p] (Witt p) := (padicIntHom p _).toAlgebra
  have : ArtinSoluble.PComplete p B := .of_mem (maximalIdeal _) fun u => IsScal.p_mem (O := OO W) (by
    have := (loc.1 p (by rwa [map_natCast])).map (Ser.const (OO W)); rwa [map_natCast] at this)
  have zero (U a k) : co (0 : 𝔸 B T.LevelClassGroup) U a k = 0 := by rw [co, map_zero]; exact (𝕆.isLinear_coeff k).map_zero
  suffices pr : IsPrimitive μ by rw [pr.mem_nonZeroDivisors.1 ν (MC.CoreGluing.ext_co fun U a k => (z U a k bot_le).trans (zero U a k).symm), zero]
  refine ModulusChange.primitive_of (𝔷.𝔬 j) (le_sup_left.trans l) h (Λ := (𝔱.fr 0 S).Λ) (Th.p_mem _) (g.comp (𝔱.fr 0 S).ι) (RingHom.isLocalHom_comp _ _) fun U a k c t => ?_
  obtain ⟨ρ⟩ := RankOneLetters.nonempty_root (𝔱.fr 0 S) dp
  have ok := ρ.ok dp
  have t' := ModulusChange.terms_spec 𝔱.𝔫 ⟨T, U, a, k⟩
  have ex : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ r : Sh.TruncatedStageRing (𝔱.fr 0 S).Λ i.1, RankOneLetters.Scal (𝔱.𝔫.stageCharacter₂ ρ.y.st i) (𝔷.op 0 S ((some j, s), ⟨T, U, a, k⟩) i) r ∧
      ¬ IsUnit (r - algebraMap _ _ ((c i.2).of ((𝔷.𝔬 j).one (Witt p)))) := Th.ae fun i => by
    filter_upwards [Th.isSeq (𝔷.𝔬 j) (c := ⟨T, U, a, k⟩) l t, MainConjecturePropagation.KatzOperator.pic 𝔱.𝔫 hS.toFull, Th.cls_terms 𝔱.𝔫 t, Th.cls_terms 𝔱.𝔫 t', Th.lev_stages 𝔱.𝔫 t.1, Th.lev_stages 𝔱.𝔫 t'.1]
      with m sq full c₁ c₂ l₁ l₂
    have eq (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] (V) : (𝔷.𝔬 j).patchedTheta.op A 0 V (c m) = (𝔷.𝔬 j).patchedTheta.op A 0 V (ZetaOperatorFamily.terms ⟨T, U, a, k⟩ m) := by
      simp only [Th.zet_op_eq_push_raw_op, Th.op_eq, c₁, c₂, l₁, l₂, t.k, t'.k]
    have := ModulusChange.exists_scal (𝔷.𝔬 j) (ok.ring i) sq.1 sq.2 full (𝔱.𝔫.isChar ok (i, m)) (𝔱.𝔫.isNilpotent_chrs_sub_one ok (i, m) 0) s
    rw [eq] at this
    cases s <;> simpa only [ZetaOperatorFamily.op, ZetaOperatorFamily.op₀, OperatorMeasure.seq, dualOp, cond_true, cond_false] using this
  obtain ⟨r, hr⟩ := Filter.skolem.1 ex
  exact ⟨r, (e U a k).trans (ρ.val_scal dp hS.toFull has (hr.mono fun _ => And.left)), hr.mono fun _ => And.right⟩

theorem ZetaOperatorFamily.reg_prim [MC.Ints p W] [MC.Fits p W] (dp : S.IsDeep) (hS : S.Large) {j} (l : (𝔷.𝔬 j).X ⊔ S ≤ T)
    (h : IsPrimitive (MC.Xi D.B (𝔷.𝔨 j).s ((MC.const W (OO W)).comp MC.Ints.unr) (1 : ArtinSoluble.MatRep D.K.G (Fin 1) (OO W)) T)) (s) : 𝔷.Reg S (some j, s) T ⊥ := by
  obtain ⟨_, _, _⟩ := MC.exists_wittExtensionIntegers_witt (p := p)
  refine ZetaOperatorFamily.reg_curve dp hS l (ModulusChange.primitive_witt (𝔷.𝔬 j) (le_sup_left.trans l) ((MC.const W (OO W)).comp (algebraMap _ W))
    (RingHom.ext fun a => congrArg (MC.const W (OO W)) (MC.Ints.inj (p := p) ?_)) h) s
  exact (Fits.e_witt (O := W) (MC.Ints.unr a)).trans ((Fits.e_witt (O := Witt p) (MC.Ints.unr a)).symm.trans ((MC.Ints.e_unr (O := Witt p) a).trans (MC.Ints.e_unr (O := W) a).symm))

end ArtinAllFields.EF.RankInduction₂.Purity₃
