import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
def CycTower (K K' : Fld) : Prop :=
  ∃ (m : ℕ) (Kc : Fin (m + 1) → Fld), Kc 0 = K ∧ Kc (Fin.last m) = K' ∧
    ∀ j : Fin m, ∃ h : Kc j.castSucc ≤ Kc j.succ,
      letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      FiniteDimensional (Kc j.castSucc) (Kc j.succ) ∧ IsGalois (Kc j.castSucc) (Kc j.succ) ∧
        IsCyclic (Kc j.succ ≃ₐ[Kc j.castSucc] Kc j.succ)
section
variable {B : Base} (D : Datum B) (K' : Fld) [NumberField K'] (hK : D.K ≤ K')
@[reducible] def fieldInclusionAlgebra (hK : D.K ≤ K') : Algebra D.K K' := (IntermediateField.inclusion hK).toRingHom.toAlgebra
def AboveK (σ : K' →+* Ql B.p) (τ : D.F →+* Ql B.p) : Prop :=
  rs (D.hFK.trans hK) σ = τ ∧ rs (D.hEK.trans hK) σ = B.jp.comp (algebraMap B.E Qb)
def HasWtK (lam : RegularWeightTuple D) (φ : RamanujanSelberg.G K' D.N → ℂ) : Prop :=
  ∀ (w : InfinitePlace K') (hw : w.IsComplex) (τ : D.F →+* Ql B.p),
    (AboveK D K' hK ((B.iC.symm : ℂ →+* Ql B.p).comp w.embedding) τ → ArtinGalois.Aut.HasComplexLocalParameter w hw φ (parOf lam τ)) ∧
    (AboveK D K' hK ((B.iC.symm : ℂ →+* Ql B.p).comp (ComplexEmbedding.conjugate w.embedding)) τ →
      ArtinGalois.Aut.HasComplexLocalParameter w hw φ ((parOf lam τ).map fun x => (-x.1, x.2)))
def LiesAboveFixedPrime (w : RamanujanSelberg.Pl K') : Prop := ∃ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w e ∧ Ind (B.jp.comp (algebraMap B.E Qb)) e
def IsOrdinaryOverExtension (lam : RegularWeightTuple D) (v : RamanujanSelberg.Pl D.F) (χv : (v.adicCompletionIntegers D.F)ˣ →* (Ql B.p)ˣ) (w : RamanujanSelberg.Pl K')
    (φ : RamanujanSelberg.G K' D.N → ℂ) : Prop :=
  letI : Algebra D.F K' := (IntermediateField.inclusion (D.hFK.trans hK)).toRingHom.toAlgebra
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → (LiesAboveFixedPrime (B := B) K' w → V' = V) → (¬ LiesAboveFixedPrime (B := B) K' w → LocalCorrespondence.WD.IsDual V V') →
    ∃ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V' ∧
    (∀ i : Fin D.N, i ≠ lastIndex₂ D → (U i).Unr) ∧
    (∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w), e.Over → ∀ (x : (v.adicCompletionIntegers D.F)ˣ) (u : (LocalCorrespondence.lf w).Kˣ),
      e.nm u = ((x : v.adicCompletionIntegers D.F) : v.adicCompletion D.F) →
        ∀ g : (LocalCorrespondence.lf w).W, a (LocalCorrespondence.lf w) g = u → (U (lastIndex₂ D)).ρ g 0 0 = B.iC (χv x)) ∧
    ∀ (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), (x : (LocalCorrespondence.lf w).K) = (B.p : (LocalCorrespondence.lf w).K) →
      (∀ g : (LocalCorrespondence.lf w).W, a (LocalCorrespondence.lf w) g = x → (U (lastIndex₂ D)).ρ g 0 0 = z) →
      ‖B.iC.symm z‖ = (B.p : ℝ) ^ (∑ᶠ ι : {ι : K' →+* Ql B.p // Ind ι w}, lam.a (rs (D.hFK.trans hK) ι.1) (lastIndex₂ D))
def CuspBC (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G K' D.N → ℂ) : Prop :=
  letI := fieldInclusionAlgebra D K' hK
  RamanujanSelberg.IsCuspForm φ' ∧ ∃ (h1 : RamanujanSelberg.IsCuspForm φ) (h2 : RamanujanSelberg.IsCuspForm φ'),
    ArtinGalois.Aut.IsExactBaseChange ⟨D.N, by have := B.h7; unfold Datum.N; omega, φ, h1⟩
      ⟨1, fun _ => ⟨D.N, by have := B.h7; unfold Datum.N; omega, φ', h2⟩, fun _ => 0⟩
def LiesAbovePlaceSet (Z : Set (RamanujanSelberg.Pl D.F)) (w : RamanujanSelberg.Pl K') : Prop := ∃ v ∈ Z, PlaceLiesAbove w v
end
def CuspidalBaseChangeAlongTower : Prop := ∀ (B : Base) (D : Datum B) (K' : Fld) [NumberField K'] (hK : D.K ≤ K'), CycTower D.K K' →
  (∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G K' D.N → ℂ), IsForm n χ φ → CuspBC D K' hK φ φ' →
    HasWtK D K' hK (lamOf χ) φ' ∧ ∀ (v : D.P) (w : RamanujanSelberg.Pl K'), PlaceLiesAbove w v.1 → IsOrdinaryOverExtension D K' hK (lamOf χ) v.1 (χ.χ v) w φ') ∧
  (∃ V : ∀ w : RamanujanSelberg.Pl K', Subgroup (GL (Fin D.N) (w.adicCompletion K')),
    (∀ w, IsOpen (V w : Set (GL (Fin D.N) (w.adicCompletion K'))) ∧ IsCompact (V w : Set (GL (Fin D.N) (w.adicCompletion K')))) ∧
    ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G K' D.N → ℂ), IsForm n χ φ → CuspBC D K' hK φ φ' →
      ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ', ψ ≠ 0 ∧ ∀ w : RamanujanSelberg.Pl K', LiesAbovePlaceSet D K' (↑D.S0 \ D.P) w → ∀ k ∈ V w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g) ∧
  ∀ n : ℕ, ∃ V : ∀ w : RamanujanSelberg.Pl K', Subgroup (GL (Fin D.N) (w.adicCompletion K')),
    (∀ w, IsOpen (V w : Set (GL (Fin D.N) (w.adicCompletion K'))) ∧ IsCompact (V w : Set (GL (Fin D.N) (w.adicCompletion K')))) ∧
    ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G K' D.N → ℂ), IsForm n χ φ → CuspBC D K' hK φ φ' →
      ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ', ψ ≠ 0 ∧ ∀ w : RamanujanSelberg.Pl K', LiesAbovePlaceSet D K' (D.AuxiliaryPlaceSet₂ n) w → ∀ k ∈ V w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g
section toral
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def IsToralAt (v : RamanujanSelberg.Pl F) (φ : RamanujanSelberg.G F n → ℂ) : Prop :=
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r v φ V → ∃ U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf v) 1, LocalCorrespondence.WD.IsSum U 0 V ∧
    ∀ i j, i ≠ j → ¬ ∀ g, (U i).ρ g 0 0 = LocalCorrespondence.LF.nrm 1 g * (U j).ρ g 0 0
def TorAll (φ : RamanujanSelberg.G F n → ℂ) : Prop := ∀ v, IsToralAt v φ
end toral
def mkF {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : 0 < n) (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.IsCuspForm φ) : RamanujanSelberg.Form F :=
  ⟨n, hn, φ, h⟩
def L3a : Prop := ∀ (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h : K1 ≤ K2) (n : ℕ) (hn : 0 < n)
  (φ1 : RamanujanSelberg.G K1 n → ℂ) (φ2 : RamanujanSelberg.G K2 n → ℂ) (h1 : RamanujanSelberg.IsCuspForm φ1) (h2 : RamanujanSelberg.IsCuspForm φ2),
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  FiniteDimensional K1 K2 → IsGalois K1 K2 → (Module.finrank K1 K2).Prime →
  ArtinGalois.Aut.WeakBC (mkF hn φ1 h1) ⟨1, fun _ => mkF hn φ2 h2, fun _ => 0⟩ →
  ∀ (w : RamanujanSelberg.Pl K2) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf (w.under (𝓞 K1))) (LocalCorrespondence.lf w)), e.Over →
    (IsToralAt (w.under (𝓞 K1)) φ1 ↔ (IsToralAt w φ2 ∧ ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ2 V →
        ∃ U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V ∧ ∀ j, ∃ χ : LocalCorrespondence.WD (LocalCorrespondence.lf (w.under (𝓞 K1))) 1, LocalCorrespondence.WD.IsRes e χ (U j))) ∧
    (IsToralAt (w.under (𝓞 K1)) φ1 → ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V1 V2, ArtinGalois.Aut.HasFiniteLocalParameter r (w.under (𝓞 K1)) φ1 V1 → ArtinGalois.Aut.HasFiniteLocalParameter r w φ2 V2 →
      ∀ (U1 : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf (w.under (𝓞 K1))) 1) (U2 : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1), LocalCorrespondence.WD.IsSum U1 0 V1 → LocalCorrespondence.WD.IsSum U2 0 V2 →
        ∃ σ : Equiv.Perm (Fin n), ∀ i, LocalCorrespondence.WD.IsRes e (U1 i) (U2 (σ i)))
def L3b : Prop := ∀ (K1 K' : Fld) [NumberField K1] [NumberField K'] (h : K1 ≤ K') (n : ℕ) (hn : 0 < n)
  (ψ : RamanujanSelberg.G K' 1 → ℂ) (hψ : RamanujanSelberg.IsCuspForm ψ) (φ : RamanujanSelberg.G K1 n → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ),
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  FiniteDimensional K1 K' → ArtinGalois.Aut.WeakInd (mkF one_pos ψ hψ) ⟨1, fun _ => mkF hn φ hφ, fun _ => 0⟩ →
  ∀ (v : RamanujanSelberg.Pl K1) (ι : Type) [Fintype ι] (wv : ι ≃ {w : RamanujanSelberg.Pl K' // w.under (𝓞 K1) = v})
    (e : ∀ i, LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf (wv i).1)), (∀ i, (e i).Over) →
    ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (P : ∀ i, LocalCorrespondence.WD (LocalCorrespondence.lf (wv i).1) 1), (∀ i, ArtinGalois.Aut.HasFiniteLocalParameter r (wv i).1 ψ (P i)) →
    ∀ (Vi : LocalCorrespondence.WD (LocalCorrespondence.lf v) n), LocalCorrespondence.WD.IsInd e P Vi → ∀ (U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf v) 1), LocalCorrespondence.WD.IsSum U 0 Vi →
      IsToralAt v φ ∧ ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r v φ V → LocalCorrespondence.WD.IsSum U 0 V
def IsCuspidalWeakBaseChange₂ {B : Base} (D : Datum B) (K' : Fld) [NumberField K'] (hK : D.K ≤ K') (φ : RamanujanSelberg.G D.K D.N → ℂ)
    (φ' : RamanujanSelberg.G K' D.N → ℂ) : Prop :=
  letI := fieldInclusionAlgebra D K' hK
  ∃ (h1 : RamanujanSelberg.IsCuspForm φ) (h2 : RamanujanSelberg.IsCuspForm φ'),
    ArtinGalois.Aut.WeakBC ⟨D.N, by have := B.h7; unfold Datum.N; omega, φ, h1⟩
      ⟨1, fun _ => ⟨D.N, by have := B.h7; unfold Datum.N; omega, φ', h2⟩, fun _ => 0⟩
def ToralCuspidalBaseChange : Prop := ∀ (B : Base) (D : Datum B) (K' : Fld) [NumberField K'] (hK : D.K ≤ K'), CycTower D.K K' →
  (∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G K' D.N → ℂ), IsForm n χ φ → TorAll φ → IsCuspidalWeakBaseChange₂ D K' hK φ φ' →
    TorAll φ' ∧ HasWtK D K' hK (lamOf χ) φ' ∧ ∀ (v : D.P) (w : RamanujanSelberg.Pl K'), PlaceLiesAbove w v.1 → IsOrdinaryOverExtension D K' hK (lamOf χ) v.1 (χ.χ v) w φ') ∧
  (∃ V : ∀ w : RamanujanSelberg.Pl K', Subgroup (GL (Fin D.N) (w.adicCompletion K')),
    (∀ w, IsOpen (V w : Set (GL (Fin D.N) (w.adicCompletion K'))) ∧ IsCompact (V w : Set (GL (Fin D.N) (w.adicCompletion K')))) ∧
    ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G K' D.N → ℂ), IsForm n χ φ → TorAll φ → IsCuspidalWeakBaseChange₂ D K' hK φ φ' →
      ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ', ψ ≠ 0 ∧ ∀ w : RamanujanSelberg.Pl K', LiesAbovePlaceSet D K' (↑D.S0 \ D.P) w → ∀ k ∈ V w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g) ∧
  ∀ n : ℕ, ∃ V : ∀ w : RamanujanSelberg.Pl K', Subgroup (GL (Fin D.N) (w.adicCompletion K')),
    (∀ w, IsOpen (V w : Set (GL (Fin D.N) (w.adicCompletion K'))) ∧ IsCompact (V w : Set (GL (Fin D.N) (w.adicCompletion K')))) ∧
    ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G K' D.N → ℂ), IsForm n χ φ → TorAll φ → IsCuspidalWeakBaseChange₂ D K' hK φ φ' →
      ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ', ψ ≠ 0 ∧ ∀ w : RamanujanSelberg.Pl K', LiesAbovePlaceSet D K' (D.AuxiliaryPlaceSet₂ n) w → ∀ k ∈ V w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g
end ArtinGalois.Fam
