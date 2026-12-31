import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.GammaOfClasses
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

section glob
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {F : Fld} [NumberField F]

theorem near_symm {φ ψ : Fam F} (h : ArtinGalois.Par.Near φ ψ) : ArtinGalois.Par.Near ψ φ := h.mono fun _ hv => hv.symm

theorem ofSum_single (O : Ops) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) :
    OfSum r (single f) φ := ((O.1 a ε r hL F F).2.2.2.2.2 f φ).2 h

theorem isSum_single {f : RamanujanSelberg.Form F} (hf : Sph f.φ) : IsSum (single f) := ⟨fun _ => rfl, fun _ => hf⟩

theorem detOK_of_ofForm (M : Main) (O : Ops) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) :
    HasAutomorphicDeterminant r φ :=
  ((M.comp a ε r hL F (single f) (fun _ => sph_of_ofForm h)).2 φ (ofSum_single O hL h)).2.2.1

theorem functional_tensor_of_ofForm (FS : FunSum) (O : Ops) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f1 f2 : RamanujanSelberg.Form F} {ψ1 ψ2 ψ : Fam F}
    (h1 : OfForm r f1 ψ1) (h2 : OfForm r f2 ψ2) (hψ : IsTensorFamily₃ ψ1 ψ2 ψ) : Functional ε r ψ :=
  ((FS a ε r hL F F (single f1) (single f2) ψ1 ψ2 ψ (isSum_single (sph_of_ofForm h1))
    (isSum_single (sph_of_ofForm h2)) (ofSum_single O hL h1) (ofSum_single O hL h2)).2.1 hψ).1

theorem func_form (FS : FunSum) (O : Ops) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F} {ψ : Fam F} (h : OfForm r f ψ) :
    Functional ε r ψ :=
  (FS a ε r hL F F (single f) (single f) ψ ψ ψ (isSum_single (sph_of_ofForm h))
    (isSum_single (sph_of_ofForm h)) (ofSum_single O hL h) (ofSum_single O hL h)).1

theorem near_tensor_of_near (O : Ops) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {φ1 φ2 φ ψ1 ψ2 ψ : Fam F}
    (N1 : ArtinGalois.Par.Near φ1 ψ1) (N2 : ArtinGalois.Par.Near φ2 ψ2) (n1 : φ1.n = ψ1.n) (n2 : φ2.n = ψ2.n) (hφ : IsTensorFamily₃ φ1 φ2 φ)
    (hψ : IsTensorFamily₃ ψ1 ψ2 ψ) : ArtinGalois.Par.Near φ ψ := by
  have E := O.1 a ε r hL F F
  have K := O.2.1 a ε r hL F F
  obtain ⟨a1, ha1⟩ := (E.1 φ1 φ1).2.2.2.1
  obtain ⟨a2, ha2⟩ := (E.1 φ2 φ2).2.2.2.1
  obtain ⟨b1, hb1⟩ := (E.1 ψ1 ψ1).2.2.2.1
  obtain ⟨b2, hb2⟩ := (E.1 ψ2 ψ2).2.2.2.1
  have A1 := ((K.2.2.2.2.2 φ1 ψ1 a1 b1 ha1 hb1).1 N1).2
  have A2 := ((K.2.2.2.2.2 φ2 ψ2 a2 b2 ha2 hb2).1 N2).2
  refine (K.2.2.2.2.2 φ ψ (a1 * a2) (b1 * b2) ((K.2.2.1 φ1 φ2 φ hφ).2.2 a1 a2 ha1 ha2)
    ((K.2.2.1 ψ1 ψ2 ψ hψ).2.2 b1 b2 hb1 hb2)).2 ⟨?_, ?_⟩
  · rw [(hR.2.1 F φ1 φ2 φ).1 hφ, (hR.2.1 F ψ1 ψ2 ψ).1 hψ, n1, n2]
  · filter_upwards [A1, A2] with v h1 h2 m hm
    simp [h1 m hm, h2 m hm]

theorem near_dual {φ φ' ψ ψ' : Fam F} (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (N : ArtinGalois.Par.Near φ ψ) (hφ : Dual φ φ') (hψ : Dual ψ ψ') :
    ArtinGalois.Par.Near φ' ψ' := by
  obtain ⟨e, hφv, -⟩ := hφ
  obtain ⟨e', hψv, -⟩ := hψ
  filter_upwards [N] with v hv
  funext w
  rw [hR.2.2.2.2.1 _ _ _ _ (hφv v) w, hR.2.2.2.2.1 _ _ _ _ (hψv v) w, tr_cast, tr_cast, hv]

variable (a ε) in
def LocalDetMultEq (φ ψ : Fam F) : Prop := ∀ v, (∀ w, ((φ.fin v).ρ w).det = ((ψ.fin v).ρ w).det) ∧
  (∀ μ, IsOpen {w | μ w = 1} → mult (φ.fin v) μ = mult (ψ.fin v) μ) ∧
  ∀ (D : LocalCorrespondence.Ms (lf v)) Φ (χ : (lf v).Kˣ →* ℂˣ) (U U' : WD (lf v) φ.n) (V V' : WD (lf v) ψ.n), Continuous χ →
    LocalCorrespondence.LF.deg Φ = -1 → TwBy a (φ.fin v) χ U → U.IsDual U' → TwBy a (ψ.fin v) χ V → V.IsDual V' →
    ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)

theorem localDetMultEq_of_functional (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (h22 : ParameterEqOfGammaFactorEq) (O : Ops) (MF : MonoFun) (FG : FunGam) {φ ψ : Fam F}
    (hMono : Mono r φ) (hSmallSpreadSmallDefect : ArtinGalois.Par.Near φ ψ) (hD : HasAutomorphicDeterminant r ψ) (hF : Functional ε r ψ) : LocalDetMultEq a ε φ ψ :=
  have hSm := MF.1 a ε r hL F φ hMono
  (h22 a ε r hL F φ ψ hSmallSpreadSmallDefect hSm.2.1 hD
    (FG a ε r hL F φ ψ hSmallSpreadSmallDefect hSm.2.2 hF (((O.2.1 a ε r hL F F).2.2.2.2.1 φ φ).2.2 hSm.1))).1

variable (r F) in
def IsCmp {n : ℕ} (ρ : AbsGaloisRat → GL (Fin n) ℂ) (A X : Fam F) : Prop :=
  ArtinRep F ρ ∧ ArtinIrr F ρ ∧ OfArtin F ρ A ∧ (∃ f, OfForm r f X) ∧ ArtinGalois.Par.Near X A ∧ InfEq X A

theorem cmp_mono (MF : MonoFun) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {A X : Fam F}
    (h : IsCmp r F ρ A X) : Mono r A := ((MF.2.2 a ε r hL F n ρ h.1).2 A h.2.2.1).1

theorem cmp_n {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {A X : Fam F} (h : IsCmp r F ρ A X) : X.n = A.n :=
  n_eq_of_infEq h.2.2.2.2.2

section hyps
variable (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (h22 : ParameterEqOfGammaFactorEq) (M : Main) (B : Base) (O : Ops) (MF : MonoFun) (FG : FunGam)
  (FS : FunSum) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks)
include hL h22 M O MF FG FS

theorem localDetMultEq_of_companion {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {A X : Fam F} (h : IsCmp r F ρ A X) : LocalDetMultEq a ε A X := by
  obtain ⟨f, hf⟩ := h.2.2.2.1
  exact localDetMultEq_of_functional hL h22 O MF FG (cmp_mono MF hL h) (near_symm h.2.2.2.2.1) (detOK_of_ofForm M O hL hf)
    (func_form FS O hL hf)

include hR in
theorem localDetMultEq_tensor {n n' : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {ρ' : AbsGaloisRat → GL (Fin n') ℂ} {A X A' X' φ ψ : Fam F}
    (h : IsCmp r F ρ A X) (h' : IsCmp r F ρ' A' X') (hφ : IsTensorFamily₃ A A' φ) (hψ : IsTensorFamily₃ X X' ψ) : LocalDetMultEq a ε φ ψ := by
  obtain ⟨f, hf⟩ := h.2.2.2.1
  obtain ⟨f', hf'⟩ := h'.2.2.2.1
  refine localDetMultEq_of_functional hL h22 O MF FG ((MF.2.1 a ε r hL F A A' φ (cmp_mono MF hL h)).1 (cmp_mono MF hL h') hφ)
    (near_tensor_of_near O hR hL (near_symm h.2.2.2.2.1) (near_symm h'.2.2.2.2.1) (cmp_n h).symm (cmp_n h').symm hφ hψ)
    (((O.2.1 a ε r hL F F).2.2.1 X X' ψ hψ).1 (detOK_of_ofForm M O hL hf) (detOK_of_ofForm M O hL hf'))
    (functional_tensor_of_ofForm FS O hL hf hf' hψ)

include hR B in
theorem localDetMultEq_tensor_dual {n n' : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {ρ' : AbsGaloisRat → GL (Fin n') ℂ} {A X A' X' Ad Xd φ ψ : Fam F}
    (h : IsCmp r F ρ A X) (h' : IsCmp r F ρ' A' X') (hd : Dual A' Ad) (hdx : Dual X' Xd) (hφ : IsTensorFamily₃ A Ad φ)
    (hψ : IsTensorFamily₃ X Xd ψ) : LocalDetMultEq a ε φ ψ := by
  obtain ⟨f, hf⟩ := h.2.2.2.1
  obtain ⟨f', hf'⟩ := h'.2.2.2.1
  obtain ⟨g, hg, -, hgd⟩ := (B.tw F).2.1 f' (sph_of_ofForm hf')
  have hgX : OfForm r g Xd := ((M.compTw a ε r hL F f' g X' Xd hf' hg).1 hdx hgd)
  have hMd : Mono r Ad := (MF.2.1 a ε r hL F A' A' Ad (cmp_mono MF hL h')).2 hd
  have hnd : Ad.n = Xd.n := by
    obtain ⟨e1, -⟩ := hd; obtain ⟨e2, -⟩ := hdx; rw [← e1, ← e2, cmp_n h']
  refine localDetMultEq_of_functional hL h22 O MF FG ((MF.2.1 a ε r hL F A Ad φ (cmp_mono MF hL h)).1 hMd hφ)
    (near_tensor_of_near O hR hL (near_symm h.2.2.2.2.1) (near_dual hR (near_symm h'.2.2.2.2.1) hd hdx) (cmp_n h).symm hnd hφ hψ)
    (((O.2.1 a ε r hL F F).2.2.1 X Xd ψ hψ).1 (detOK_of_ofForm M O hL hf) (detOK_of_ofForm M O hL hgX))
    (functional_tensor_of_ofForm FS O hL hf hgX hψ)

end hyps
end glob
end ArtinGaloisProofs.WeilDeligneLocalComparison
