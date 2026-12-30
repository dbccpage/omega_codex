import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.Division
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.TotalComplexPatching
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.StageFunctors
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.ScalarExtension
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.TwistRings
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.Measures
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.LetterPolynomials
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace PatchedFunctors
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
open ArtinAllFields.OperatorCalculus (tens)

theorem op_ext {Y : BoundarySequence A} (h : CyclicPatchedModules.IsSplit Y.incl Y.proj) {f g : Y.SequenceOperator} (a : f.E = g.E) (b : f.W = g.W) : f = g := by
  choose r s hr hs _ using h.2
  have := HomologicalComplex.mono_of_mono_f Y.incl fun i => mono_of_mono_fac (hr i)
  have := HomologicalComplex.epi_of_epi_f Y.proj fun i => epi_of_epi_fac (hs i)
  have c : f.B = g.B := (cancel_mono Y.incl).1 (by rw [f.incl, g.incl, b])
  have d : f.X = g.X := (cancel_epi Y.proj).1 (by rw [← f.proj, ← g.proj, b])
  cases f; cases g; congr

theorem chr_map (D : Num F) {S : F.Lev} {A' : Type} [CommRing A'] (φ : Aˣ →* A'ˣ) (ψ : A'ˣ →* Aˣ) (e : ∀ a, ψ (φ a) = a) (δ : S.H →* Aˣ) (m) : D.chr (φ.comp δ) m = φ.comp (D.chr δ m) := by
  have k {A A' : Type} [CommRing A] [CommRing A'] (φ : Aˣ →* A'ˣ) {δ : S.H →* Aˣ} {χ} (h : D.IsChr δ m χ) : D.IsChr (φ.comp δ) m (φ.comp χ) :=
    ⟨fun a => congrArg φ (h.1 a), h.2.imp fun _ e => MonoidHom.ext fun a => by simpa using congr(φ ($e a)), fun a => congrArg φ (h.3 a), fun a => congrArg φ (h.4 a), fun a => congrArg φ (h.5 a)⟩
  by_cases h : ∃ χ, D.IsChr δ m χ
  · obtain ⟨χ, h⟩ := h
    rw [FixedFieldPlaces.chr_eq h, FixedFieldPlaces.chr_eq (k φ h)]
  · rw [Num.chr, Num.chr, dif_neg h, dif_neg fun ⟨χ, c⟩ => h ⟨_, (show ψ.comp (φ.comp δ) = δ from MonoidHom.ext fun _ => e _) ▸ k ψ c⟩]; rfl

theorem chr_grp (D : Num F) {S : F.Lev} {G : Type} [CommGroup G] (δ : S.H →* Aˣ) (m) :
    D.chr ((Units.map (algebraMap A (MonoidAlgebra A G)).toMonoidHom).comp δ) m = (Units.map (algebraMap A (MonoidAlgebra A G)).toMonoidHom).comp (D.chr δ m) :=
  have r : MonoidAlgebra A G →ₐ[A] A := MonoidAlgebra.lift _ _ _ 1
  chr_map D (Units.map (algebraMap A (MonoidAlgebra A G)).toMonoidHom) (Units.map r.toMonoidHom) (fun a => Units.ext (r.commutes a.1)) δ m

section
variable {I ι ι₀ 𝔒 : Type} [CommRing 𝔒] {𝒞 : I → Type 1} [∀ i, Category.{0} (𝒞 i)] [∀ i, Preadditive (𝒞 i)] {R R' : I → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (R' i)]
  (𝓕 : (∀ i, ModuleCat.{0} (R' i)) ⥤ ModuleCat.{0} A) [𝓕.Additive] (G : ModuleCat.{0} A ⥤ ModuleCat.{0} A)

instance : (ArtinAllFields.OperatorCalculus.piMod (A := R)).Additive := ⟨rfl⟩

theorem Const.pi {φ : 𝔒 →+* A} {ψ : ∀ i, R i →+* R' i} {𝓕₀} (θ : 𝓕₀ ⋙ (tens φ).F ⟶ Functor.pi (fun i => (tens (ψ i)).F) ⋙ 𝓕) (iso : ∀ V, IsIso (G.map (θ.app V)))
    {Y : ∀ i, 𝒞 i ⥤ CyclicPatchedModules.Cx (R' i)} {o : ∀ i, ι → End (Y i)} (h : ∀ i, Const (ψ i) (𝟭 _) (Y i) (o i)) {op : ι → End (Functor.pi Y ⋙ pat 𝓕)}
    (e : ∀ ν V, (op ν).app V = (pat 𝓕).map fun i => (o i ν).app (V i)) : Const φ G _ op := by
  choose N η inv h₁ h₂ h₃ using h
  have key {N N' M M'} {a : (Functor.pi fun i => (tens (ψ i)).F).obj N ⟶ M} {b : (Functor.pi fun i => (tens (ψ i)).F).obj N' ⟶ M'} {f : M ⟶ M'}
      (h : ∀ i, ∃ g, (tens (ψ i)).F.map g ≫ b i = a i ≫ f i) : ∃ g, (tens φ).F.map g ≫ θ.app N' ≫ 𝓕.map b = (θ.app N ≫ 𝓕.map a) ≫ 𝓕.map f := by
    choose g h using h
    exact ⟨𝓕₀.map g, (θ.naturality_assoc g _).trans (congrArg (θ.app N ≫ ·) (sq_pi 𝓕 h))⟩
  refine ⟨fun V k => 𝓕₀.obj fun i => N i (V i) k, fun V k => θ.app _ ≫ 𝓕.map fun i => η i (V i) k, fun V k => ?_,
    fun V V' f k => key fun i => h₁ i _ _ (f i) k, fun V j k => key fun i => h₂ i _ j k, fun ν V k => e ν V ▸ key fun i => h₃ i ν _ k⟩
  exact (congrArg IsIso (G.map_comp _ _)).mpr (IsIso.comp_isIso' (iso _) (G.mapIso (𝓕.mapIso (Pi.isoMk fun i => @asIso _ _ _ _ (η i (V i) k) (inv i _ k)))).isIso_hom)

theorem Nil.pi [G.Additive] {k O : Type} [Field k] [CommRing O] [Algebra k O] {t : Table p ι₀ ι k O} {ϖ : A} {f : k → A} (Y : ∀ i, Pre ι (R' i) (𝒞 i))
    {π : ∀ i, CochainComplex (𝒞 i) ℤ} {b} (w : ∀ i, Within b (π i))
    (h : Nil t ϖ f ((totMap ((Pre.pi 𝓕 Y).map G).proj).app (piCochainComplex₃.obj π)) fun ν => (totMap (((Pre.pi 𝓕 Y).map G).X.op ν)).app _)
    {Z X : ∀ i, CyclicPatchedModules.Cx (R' i)} (q : ∀ i, Z i ⟶ X i) (op : ι → ∀ i, X i ⟶ X i)
    (e : ∀ i, ∃ (a : _ ≅ _) (b : _ ≅ _), (totMap (Y i).proj).app (π i) ≫ b.hom = a.hom ≫ q i ∧ ∀ ν, (totMap ((Y i).X.op ν)).app (π i) ≫ b.hom = b.hom ≫ op ν i) :
    Nil t ϖ f ((onComplexes G).map ((pat 𝓕).map (X := Z) (Y := X) q)) fun ν => (onComplexes G).map ((pat 𝓕).map (op ν)) := by
  choose a b e c using e
  exact (h.iso _ (isIso_totPatchComparison (𝓕 ⋙ G) (fun i => (Y i).W.Φ) π w) _ (isIso_totPatchComparison (𝓕 ⋙ G) (fun i => (Y i).X.Φ) π w) (totPatchComparison_nat (𝓕 ⋙ G) _ π fun i => (Y i).proj)
    fun ν => totPatchComparison_nat (𝓕 ⋙ G) _ π fun i => (Y i).X.op ν).iso _ ((pat (𝓕 ⋙ G)).mapIso (Pi.isoMk a)).isIso_hom _ ((pat (𝓕 ⋙ G)).mapIso (Pi.isoMk b)).isIso_hom
    (sq_pi (pat (𝓕 ⋙ G)) e) fun ν => sq_pi (pat (𝓕 ⋙ G)) (c · ν)
end

section
variable {ι K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Algebra ℤ_[p] R'] [Algebra R R'] (X : Side p K) {S : Set (Pl K)} (lev : IsLev p S) (B : Blk n M K)

theorem pre_tot (δ : Fin (n + 1) → (Af K)ˣ →* R'ˣ) (T : ι → _) (T') (π : RepCochainComplex R (GA K M)) : ∃ (a : _ ≅ _) (b : _ ≅ _),
    (totMap (pre R X B δ lev T T').proj).app ((onComplexes (infl n)).obj π) ≫ b.hom =
      a.hom ≫ (totMap (chainsRestrict X S (parRel X S δ (up B)) (allow_le (n := n) X S (Set.subset_univ {true})))).app ((onComplexes (baseChangeRep R')).obj π) ∧
    ∀ ν, (totMap ((pre R X B δ lev T T').X.op ν)).app _ ≫ b.hom = b.hom ≫ (totMap ((T ν).nat _ _)).app _ := by
  obtain ⟨e, a, b⟩ := exists_infl X S δ (up B) Fin.castSucc
  replace a (A T) := congr((totMap $(a A T)).app ((onComplexes (baseChangeRep R')).obj π))
  replace b (A A' h) := congr((totMap $(b A A' h)).app ((onComplexes (baseChangeRep R')).obj π))
  simp only [totMap_comp] at a b
  exact ⟨(totIso (e _)).app ((onComplexes (baseChangeRep R')).obj π), (totIso (e _)).app ((onComplexes (baseChangeRep R')).obj π), b _ _ _, fun ν => a _ (T ν)⟩

theorem const_low [Algebra ℤ_[p] R] [Module.Free R R'] [Module.Finite R R'] (nil : IsNilpotent (p : R)) (fin : B.V.Finite) (δ : Fin n → (Af K)ˣ →* Rˣ) {δ' : Fin n → _}
    (e : ∀ i, δ' i = (Units.map (algebraMap R R').toMonoidHom).comp (δ i)) (T : ι → Oper n R X S) :
    Const (algebraMap R R') (𝟭 _) (baseChangeRep (R := R) R' ⋙ lowChainFunctor X S B δ') fun ν => Functor.whiskerLeft _ (((T ν).push (algebraMap R R') S).nat _ _) := by
  obtain rfl := funext e
  obtain ⟨η, i, h⟩ := exists_chains_baseChange (A := ∅) X S (torRel_map X S (algebraMap R R') nil δ B fin id) fun _ h => h.elim
  exact ⟨fun V k => ((lowChainFunctor X S B δ).obj V).X k, fun V k => (η.app V).f k, i, fun V V' f k => ⟨_, HomologicalComplex.congr_hom (η.naturality f) k⟩,
    fun V i j => ⟨_, ((η.app V).comm i j).symm⟩, fun ν V k => ⟨_, HomologicalComplex.congr_hom (h (T ν) V) k⟩⟩
end

variable (C : Ctx F W) (𝔯 : Rings p W) {𝔯' : Rings p W} [∀ j, Algebra (𝔯.R j) (𝔯'.R j)] (B : Blk n M C.D.K) (y : Datum (n + 1) (StageRingProduct 𝔯'.R) C.S) (χ : F.G →* 𝔯'.Λˣ) (g : 𝔯'.Λ →+* A)

abbrev stageFunctor (i : StageIndex₂) := pre (ι := DeepModulusLetter C.S 𝔯'.Λ) (𝔯.R i.1) C.D.X B (C.D.stageCharacter₂ y i) (C.D.isLev C.S i.2) (fun ν => C.katz 𝔯' _ ν.l i) fun ν => C.katz 𝔯' _ (C.bd 𝔯' χ ν.l) i
abbrev fam := Pre.pi (𝔯'.mod g) (stageFunctor C 𝔯 B y χ)

theorem quo_mod (g : 𝔯.Λ →+* A) {M N : ∀ i : StageIndex₂, ModuleCat.{0} (𝔯.R i.1)} (f : M ⟶ N) (h : ∀ i, Quo p (f i).hom) : Quo p ((𝔯.mod g).map f).hom :=
  letI := (g.comp 𝔯.x).toAlgebra
  Quo.bc (f := (ArtinAllFields.OperatorCalculus.piMod.map f).hom) A ⟨Function.Surjective.piMap fun i => (h i).1, fun v => funext_iff.trans ((forall_congr' fun i => (h i).2 (v i)).trans
    (Classical.skolem.trans (exists_congr fun _ => funext_iff.symm)))⟩

end PatchedFunctors

end ArtinAllFields.EF.BlockStep₂
