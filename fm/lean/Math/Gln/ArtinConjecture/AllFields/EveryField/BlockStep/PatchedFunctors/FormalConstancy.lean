import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.DiscFunctors
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace PatchedFunctors
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]

theorem const_pre {ι ι₀ K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] [Algebra R R'] [Module.Free R R'] [Module.Finite R R']
    {X : Side p K} {S : Set (Pl K)} {lev : IsLev p S} {B : Blk n M K} (nil : IsNilpotent (p : R)) (fin : B.V.Finite) (δ : Fin n → (Af K)ˣ →* Rˣ) {δ' : Fin (n + 1) → (Af K)ˣ →* R'ˣ}
    (e : ∀ i, Fin.init δ' i = (Units.map (algebraMap R R').toMonoidHom).comp (δ i)) (T₀ : ι₀ → Oper n R X S) (T : ι → _) (T') :
    Const (algebraMap R R') (𝟭 _) (pre R X B δ' lev T T').E.Φ fun ν => Functor.whiskerLeft (baseChangeRep R') (((T₀ ν).push (algebraMap R R') S).nat _ _) :=
  const_low X B nil fin δ e T₀

variable {C : Ctx F W} {𝔯 : Rings p W} (B : Blk n M C.D.K)

attribute [local irreducible] Ctx.katz Oper.push Oper.nat Num.chr Num.lev Rings.IwasawaLimitData.datum baseChangeRep chains torRel

theorem fam_const [NeZero n] {𝔒 : Type} [CommRing 𝔒] (𝕄 : Tail 𝔒) (𝔡 : Disc C 𝔯 𝔒) (fin : B.V.Finite) (y χ) {lift : Name C.S → DeepModulusLetter C.S 𝔡.w.rings.Λ} (h : ∀ ν : Name C.S, C.Lifts χ (lift ν) fun g => ν.l g) :
    Const MvPowerSeries.C 𝕄.G (fam C 𝔯 B (𝔡.w.datum y) χ 𝔡.g).E.Φ fun ν => (fam C 𝔯 B (𝔡.w.datum y) χ 𝔡.g).E.op (lift ν) := by
  obtain ⟨θ, bij⟩ := 𝔡.formal
  have e (i : StageIndex₂) (k) : Fin.init (C.D.stageCharacter₂ (𝔡.w.datum y) i) k = (Units.map (algebraMap (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1)).toMonoidHom).comp (C.D.stageCharacter₂ y i k.castSucc) := by
    refine .trans ?_ (chr_grp C.D ((y.at_ i).δ k.castSucc) i.2)
    have : (𝔡.w.datum y).δ k.castSucc = (y.map 𝔡.w.hom.sq).δ k.castSucc := by simp only [Rings.IwasawaLimitData.datum, Fin.snoc_castSucc]; rfl
    exact congrArg (fun δ => C.D.chr ((Units.map (Pi.evalRingHom (fun i : StageIndex₂ => 𝔡.w.rings.R i.1) i).toMonoidHom).comp δ) i.2) this
  have c (i : StageIndex₂) := const_pre (R := 𝔯.R i.1) (R' := 𝔡.w.rings.R i.1) (lev := C.D.isLev C.S i.2) (𝔯.st _).nil fin _ (e i) (fun ν : Name C.S => C.katz 𝔯 n (fun g => (ν.l g : 𝔯.Λ)) i)
    (fun ν : DeepModulusLetter C.S 𝔡.w.rings.Λ => C.katz 𝔡.w.rings _ ν.l i) fun ν => C.katz 𝔡.w.rings _ (C.bd _ χ ν.l) i
  have key := Const.pi (Y := fun i => (stageFunctor C 𝔯 B (𝔡.w.datum y) χ i).E.Φ) (op := fun ν => (fam C 𝔯 B (𝔡.w.datum y) χ 𝔡.g).E.op (lift ν))
    (𝔡.w.rings.mod 𝔡.g) 𝕄.G θ (fun V => 𝕄.formal _ _ _ (bij V)) c
  refine key fun ν V => ?_
  obtain ⟨m, k, l, e, b⟩ := h ν
  have s := C.katz_map (N := n) m.le (Dv.letter_int (O := 𝔯.Λ) ν.l).1 𝔡.w.hom
  rw [show 𝔡.w.hom.f ∘ _ = C.bd _ χ k from (funext fun _ => map_intCast ..).trans b.symm] at s
  rw [e]
  have := NatTrans.congr_app (s.lowOp 𝔡.g B (Fin.init (𝔡.w.datum y).δ)) fun i => (baseChangeRep (𝔡.w.rings.R i.1)).obj (V i)
  exact this


end PatchedFunctors

end ArtinAllFields.EF.BlockStep₂
