import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.BlockComplex
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsInLimit
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FiniteEnds
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  {C : Ctx F W} {𝔯 : Rings p W} {B : Blk n M C.D.K} {𝔒 : Type} [CommRing 𝔒] [IsLocalRing 𝔒]

structure Disc.Fits (𝔡 : Disc C 𝔯 𝔒) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) (𝔫 : NeatLevel p B) (χ : F.G →* 𝔡.w.rings.Λˣ) (a : C.S.H)
    (t : Table p (Name C.S) (DeepModulusLetter C.S 𝔡.w.rings.Λ) (ResidueField 𝔒) (DiscRing₂ (ResidueField 𝔒))) : Prop where
  char : (p : ResidueField 𝔒) = 0
  chr : χ = lastChr ((𝔡.w.datum y).map 𝔡.w.rings.x)
  glob : ∀ b ∈ C.S.U, residue 𝔒 (𝔡.f (𝔯.x (y.δ (.last n) b))) = 1
  mem : a ∈ C.S.U₀
  ind : ∀ c : ZMod p, C.S.kummerClass a ≠ c • F.σ
  own : t.own = {ν | ν.T = C.S}
  polar : ∀ ν ∈ t.ℓ.support, ν.Polar χ
  lift : ∀ ν : Name C.S, C.Lifts χ (t.lift ν) fun g => ν.l g
  Z : C.Lifts χ t.Z (derivativeLetter C.S χ 1)
  LiftsDerivativeLetter : C.Lifts χ t.Za (derivativeLetter C.S χ (C.S.kummerClass a))
  Zσ : C.Lifts χ t.Zσ (derivativeLetter C.S χ F.σ)
  faithful : ∃ v, C.Faithful 𝔡.g (Fin.init (𝔡.w.datum y).δ) 𝔫 (MvPowerSeries.map (residue 𝔒)) v ∧ ∀ (ν : DeepModulusLetter C.S 𝔡.w.rings.Λ) h, t.v ν = v ⟨ν.T, ν.mdl, C.bd _ χ ν.l, h⟩
  cases : IsUnit (t.θ t.Z) ∨ t.Zero (DiscRing₂.s _) 1 ∨ t.Zero (DiscRing₂.s _) (DiscRing₂.γ _) ∧ 𝔡.f (𝔯.x (y.δ (.last n) a)) = 1

open PatchedFunctors

theorem PatchedFunctors.datum_tors (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) (a) (h : IsOfFinOrder a) :
    (w.datum y).δ (.last n) a = 1 := Units.ext (by rw [(w.datum_condition_and_last_delta ok).2 a (.inl h), tors a h]; exact map_one _)

theorem PatchedFunctors.Nil.out {ι₀ ι k O : Type} [Field k] [CommRing O] [Algebra k O] {t : Table p ι₀ ι k O} {ϖ : A} {f : k → A} {Y X : CyclicPatchedModules.Cx A} (G : ModuleCat.{0} A ⥤ ModuleCat.{0} A) [G.Additive] [G.Linear A]
    (q : Y ⟶ X) (op : ι → End X) (h : Nil t ϖ f ((onComplexes G).map q) fun ν => (onComplexes G).map (op ν)) :
    NilOn (.span {ϖ}) ((onComplexes G).map q) ((onComplexes G).map (t.z f op : End X)) ∧ (IsUnit (t.θ t.Z) → NilOn (.span {ϖ}) (𝟙 _) ((onComplexes G).map (t.z f op : End X))) := by
  rw [(cl_map A (onComplexes G) X).z (a := op) (fun _ => rfl) f t]; exact h

theorem PatchedFunctors.NilIn.tail {ι₀ ι k O : Type} [Field k] [CommRing O] [Algebra k O] {t : Table p ι₀ ι k O} {ϖ : DiscRing₂ 𝔒} {f : k → DiscRing₂ 𝔒} {Y X : CyclicPatchedModules.Cx (DiscRing₂ 𝔒)} (𝕄 : Tail 𝔒)
    {q : Y ⟶ X} {op : ι → End X} (h : NilIn t ϖ f 𝕄.G q op) :
    NilOn (.span {ϖ}) (𝕄.cx.map q) (𝕄.cx.map (t.z f op : End X)) ∧ (IsUnit (t.θ t.Z) → NilOn (.span {ϖ}) (𝟙 _) (𝕄.cx.map (t.z f op : End X))) := Nil.out 𝕄.G q op h.1

theorem PatchedFunctors.isBasic_baseChange {𝔯' : Rings p W} [∀ j, Algebra (𝔯.R j) (𝔯'.R j)] [∀ j, Module.Free (𝔯.R j) (𝔯'.R j)] [∀ j, Module.Finite (𝔯.R j) (𝔯'.R j)] {𝔫 : NeatLevel p B} {V : C.StageRepresentationFamily n M 𝔯}
    (m : C.IsBasic 𝔫 V) : C.IsBasic (𝔯 := 𝔯') 𝔫 ((Functor.pi fun i : StageIndex₂ => baseChangeRep (𝔯'.R i.1)).obj V) := fun i => by
  have := (m i).bc (R' := 𝔯'.R i.1)
  exact this

attribute [local irreducible] Ctx.katz Oper.push Oper.nat Num.chr Num.lev Rings.IwasawaLimitData.datum baseChangeRep chains torRel parRel tot totMap

def PatchedFunctors.Has {r : ℕ} {ι₀ ι k O : Type} [Field k] [CommRing O] [Algebra k O] (t : Table p ι₀ ι k O) (π : A →+* O) (ϖ : A) (a : Fin r) (g : ℤ) (Y : BoundarySequence A)
    (φ : Finset (Fin r) → CyclicPatchedModules.Mat Y.B Y.E) (e : ι → End Y.E) (w : ι → End Y.W) : Prop := ∃ (Φ : Maps r Y) (dZ polar b : _) (op : ι → Y.SequenceOperator),
  (∀ ν, (op ν).E = e ν ∧ (op ν).W = w ν) ∧ Φ.Laws p (.span {ϖ}) g (e t.Z) dZ op t.own polar b φ ∧ ↑t.ℓ.support ⊆ polar ∧
    dZ a.succ = e t.Za ∧ dZ 0 = e t.Zσ ∧ ∀ P, evalWords π t.v P = 0 → CyclicPatchedModules.Null (.span {ϖ}) 0 (CyclicPatchedModules.mat (evalWords id e P : End _))

theorem PatchedFunctors.laws_of {r : ℕ} {ι₀ ι k O : Type} [Field k] [CommRing O] [Algebra k O] {t : Table p ι₀ ι k O} {π : A →+* O} {ϖ : A} {a : Fin r} {g : ℤ} {u} {𝒞 : Type 1} [Category.{0} 𝒞]
    [Preadditive 𝒞] (Y : Pre ι A 𝒞) {𝔅 : Set 𝒞} (φ : ∀ V, Finset (Fin r) → CyclicPatchedModules.Mat (Y.B.Φ.obj V) (Y.E.Φ.obj V)) (kos : ∀ V, IsKos g u (φ V))
    (nat : ∀ V V' (f : V ⟶ V') J i j y, φ V' J i j (((Y.B.Φ.map f).f i).hom y) = ((Y.E.Φ.map f).f j).hom (φ V J i j y))
    (h : ∀ V ∈ 𝔅, Has t π ϖ a g (Y.obj V) (φ V) (fun ν => (Y.E.op ν).app V) fun ν => (Y.W.op ν).app V) : Y.Laws 𝔅 t π ϖ u a := ⟨g, φ, kos, nat, fun V m => by
  obtain ⟨Φ, dZ, po, b, op, e, l⟩ := h V m
  obtain rfl : op = Y.op V := funext fun ν => op_ext l.1.split (e ν).1 (e ν).2
  exact ⟨Φ, dZ, po, b, l⟩⟩

theorem Disc.Fits.laws {𝔡 : Disc C 𝔯 𝔒} {y 𝔫 χ a t} (h : 𝔡.Fits (B := B) y 𝔫 χ a t) (pos : n ≠ 0) (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) {ϖ : DiscRing₂ 𝔒}
    (ker : RingHom.ker (MvPowerSeries.map (residue 𝔒)) = .span {ϖ}) : ∃ (r : ℕ) (u : Fin r → C.S.U) (a₀ : Fin r), u a₀ = a ∧
    (fam C 𝔯 B (𝔡.w.datum y) χ 𝔡.g).Laws {V | C.IsBasic 𝔫 V} t (MvPowerSeries.map (residue 𝔒)) ϖ (fun b => .C (𝔡.f (𝔯.x (y.δ (.last n) (u b))) - 1)) a₀ := by
  have ok' := 𝔡.w.datum_condition_and_last_delta ok
  have val (b) (m : b ∈ C.S.U) : 𝔡.g (𝔡.w.rings.x ((𝔡.w.datum y).δ (.last n) b)) = .C (𝔡.f (𝔯.x (y.δ (.last n) b))) := by rw [ok'.2 b (.inr m), ← 𝔡.const, 𝔡.w.const]; rfl
  obtain ⟨r, u, a₀, φ, ha, kos, nat, laws⟩ := C.exists_laws 𝔡.g 𝔫 pos ok'.1 (datum_tors _ ok tors) h.chr (𝔟 := .span {ϖ})
    (ker.le (by simpa using congrArg (MvPowerSeries.C (σ := Fin 2)) h.char)) (fun b m => ker.le (by rw [val b m]; simp [h.glob b m])) h.mem h.ind
  have has (V) (m : C.IsBasic 𝔫 V) : Has t (MvPowerSeries.map (residue 𝔒)) ϖ a₀ (deg C.D.K * n : ℕ) (C.patchedBoundarySequence 𝔡.g B (𝔡.w.datum y) V) (φ V)
      (fun ν => C.katzLetterEndomorphism 𝔡.g B (Fin.init (𝔡.w.datum y).δ) V (C.bd 𝔡.w.rings χ ν.l)) fun ν => (C.highOp 𝔡.g B (𝔡.w.datum y) .univ (C.katz 𝔡.w.rings _ ν.l)).app V := by
    obtain ⟨Φ, dZ, b, op, l, e₁, e₂, e⟩ := laws V m
    have lift {ν T} {l : ClassGroupModTorsion T → _} (k : C.Lifts χ ν l) : C.katzLetterEndomorphism 𝔡.g B (Fin.init (𝔡.w.datum y).δ) V l = C.katzLetterEndomorphism 𝔡.g B (Fin.init (𝔡.w.datum y).δ) V (C.bd 𝔡.w.rings χ ν.l) := by
      obtain ⟨m, k, h, rfl, rfl⟩ := k; rfl
    rw [← h.own, lift h.Z] at l
    refine ⟨Φ, dZ, _, b, op, e, l, h.polar, e₂.trans (lift h.LiftsDerivativeLetter), e₁.trans (lift h.Zσ), fun P z => ?_⟩
    obtain ⟨v, f, k⟩ := h.faithful
    let d (ν : DeepModulusLetter C.S 𝔡.w.rings.Λ) : DeepModulusLetter C.S 𝔡.w.rings.Λ := ⟨ν.T, ν.mdl, C.bd _ χ ν.l,
      have c := h.chr ▸ lastChr_sub_one_not_isUnit_and_eq_one ok'.1 (datum_tors _ ok tors) ν.mdl.le; C.isLetter_bd c.1 c.2 ν.letter⟩
    have := f V m (P.mapDomain (List.map d)) (by rwa [Dv.evp_mapDomain₂, show v ∘ d = t.v from funext fun ν => (k ν _).symm])
    rw [ker, ← RingHom.coe_id, Dv.evp_mapDomain₂] at this
    exact this
  let bc : C.StageRepresentationFamily n M 𝔯 ⥤ C.StageRepresentationFamily n M 𝔡.w.rings := Functor.pi fun _ => baseChangeRep _
  refine ⟨r, u, a₀, ha, ?_⟩
  simp only [map_sub, map_one, ← val _ (u _).2]
  refine laws_of _ (fun V => φ (bc.obj V)) (fun V => kos _) (fun V V' f => nat _ _ (bc.map f)) fun V m => ?_
  have := has (bc.obj V) (isBasic_baseChange (𝔯' := 𝔡.w.rings) m)
  exact (this :)

theorem main (pos : n ≠ 0) (w : B.V ⊆ wild p _) {π : Tower M C.D.K 𝔯.R} (test : IsTest p B.V π) : ∃ 𝔫 : NeatLevel p B,
    ∀ y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S, y.Ok → (∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) →
    ∀ (𝔒 : Type) [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [CharZero 𝔒] (𝕄 : Tail 𝔒) (ϖ : 𝔒) (s : ResidueField 𝔒 → 𝔒) (𝔡 : Disc C 𝔯 𝔒) χ a t,
      Irreducible ϖ → (∀ c, residue 𝔒 (s c) = c) → 𝔡.Fits y 𝔫 χ a t →
      let z := 𝕄.cx.map (t.z (fun c => (.C (s c) : DiscRing₂ 𝔒)) (𝔡.op B y π {true}) : End _)
      NilOn (.span {(.C ϖ : DiscRing₂ 𝔒)}) (𝕄.cx.map (𝔡.proj B y π)) z ∧ (IsUnit (t.θ t.Z) → NilOn (.span {(.C ϖ : DiscRing₂ 𝔒)}) (𝟙 _) z) := by
  obtain ⟨⟨b, within⟩, J, J₀, hJ, h₀, ind⟩ := test
  obtain ⟨𝔫, res⟩ := PatchedFunctors.exists_res C.D.X B pos w hJ h₀
  refine ⟨𝔫, fun y ok tors 𝔒 _ _ _ _ 𝕄 ϖ s 𝔡 χ a t irr sec h => ?_⟩
  obtain ⟨r, u, a₀, rfl, laws⟩ := h.laws pos ok tors (ker_map irr)
  have within (i) : Within b ((onComplexes (infl n)).obj (π i)) := fun k l => (infl n).map_isZero (within i k l)
  have := 𝔡.w.st
  have := NeZero.mk pos
  have res := Pre.Res.pi (𝔡.w.rings.mod 𝔡.g) (Y := stageFunctor C 𝔯 B (𝔡.w.datum y) χ) (fun i => res (C.D.isChar (𝔡.w.datum_condition_and_last_delta ok).1 i) _ _ _ (ind i)) (Module.Flat (DiscRing₂ 𝔒) ·)
    fun M N f h => ⟨Rings.flat _ _ _ fun i => (h i).1, quo_mod _ _ f fun i => (h i).2⟩
  have nil := NilAt.mk <| Pre.nil_tail 𝕄 irr (T := piCochainComplex₃.obj fun i => (onComplexes (infl n)).obj (π i)) (fun k l => isZero_pi fun i => within i k l) res laws
    ((Fact.out : p.Prime).two_le.lt_of_ne' F.odd) h.char sec (by simp [h.glob]) (fam_const B 𝕄 𝔡 ((C.D.isLev C.S 0).1.subset (w.trans (C.D.isLev C.S 0).2)) y χ h.lift)
    (by simpa only [sub_eq_zero] using h.cases)
  have := NilAt.bcx 𝕄.G 𝔡.w.rings 𝔡.g within nil C.D (𝔡.w.datum y) (up B) (C.D.faces n 1 C.S .univ) (C.D.faces n 1 C.S {true}) (fun _ => allow_le _ _ (Set.subset_univ _))
    (fun ν => C.katz 𝔡.w.rings _ ν.l) (𝔡.test π) fun i => isTot C.D.X _ B _ _ _ (π i) _ _ rfl rfl rfl
  have : NilIn t (.C ϖ : DiscRing₂ 𝔒) (fun c => .C (s c)) 𝕄.G (𝔡.proj B y π) (𝔡.op B y π {true}) := this
  exact this.tail 𝕄

end ArtinAllFields.EF.BlockStep₂
