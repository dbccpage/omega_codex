import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.InertiaInvariantsTwist
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open Matrix

theorem inv_of_tr1 {x : LocalCorrespondence.LF} {V : WD x 1} (h : ∀ w, LocalCorrespondence.LF.deg w = 0 → V.tr w = 1) : V.inv = ⊤ :=
  ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => by
    have := h w hw
    simp only [WD.tr, Matrix.trace, Fin.sum_univ_one, Matrix.diag] at this
    ext i j; fin_cases i; fin_cases j; simpa using this

section form
variable {F : Type} [Field F] [NumberField F]

def InertiaActsTriviallyAt (r : LocalCorrespondence.Rec) (f : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F) : Prop := ∀ φ, OfForm r f φ → (φ.fin v).inv = ⊤

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r)
include H

theorem fam_inv (f : RamanujanSelberg.Form F) (hf : Sph f.φ) {φ ψ : Fam F} (h : OfForm r f φ) (h' : OfForm r f ψ)
    (v : RamanujanSelberg.Pl F) : (φ.fin v).inv = ⊤ → (ψ.fin v).inv = ⊤ := by
  have e := (H.ops.1 a ε r H.isl F F).2.2.2.2.2 f
  obtain ⟨-, hn, hi⟩ := ((H.main.comp a ε r H.isl F (single f) fun _ => hf).2 φ ((e φ).2 h)).2.2.2 ψ ((e ψ).2 h')
  obtain ⟨n, fin, re, co, dR, dC, unr⟩ := φ
  obtain ⟨n', fin', re', co', dR', dC', unr'⟩ := ψ
  dsimp only at hn hi
  subst hn
  exact inv_of_iso (hi v)

theorem inertiaActsTriviallyAt_iff_inv_eq_top {f : RamanujanSelberg.Form F} (hf : Sph f.φ) {φ : Fam F} (h : OfForm r f φ) (v : RamanujanSelberg.Pl F) :
    InertiaActsTriviallyAt r f v ↔ (φ.fin v).inv = ⊤ :=
  ⟨fun hu => hu φ h, fun hv ψ hψ => fam_inv H f hf h hψ v hv⟩

theorem inertiaActsTriviallyAt_iff_of_near {f g : RamanujanSelberg.Form F} (hf : Sph f.φ) (hg : Sph g.φ) (hn : Near f g) (v : RamanujanSelberg.Pl F) :
    InertiaActsTriviallyAt r f v ↔ InertiaActsTriviallyAt r g v := by
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam H f hf
  have hφ' := (H.base.nearPar a ε r H.isl F f φ hφ).1 g hg hn
  rw [inertiaActsTriviallyAt_iff_inv_eq_top H hf hφ, inertiaActsTriviallyAt_iff_inv_eq_top H hg hφ']

theorem inertiaActsTriviallyAt_twist_iff {f χ g : RamanujanSelberg.Form F} (hf : Sph f.φ) (hχ : Sph χ.φ) (h1 : χ.n = 1) (hg : Sph g.φ)
    (h : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ)) {v : RamanujanSelberg.Pl F} (hv : InertiaActsTriviallyAt r f v) : InertiaActsTriviallyAt r g v ↔ InertiaActsTriviallyAt r χ v := by
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam H f hf
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam H χ hχ
  obtain ⟨η, hη⟩ := ((H.ops.1 a ε r H.isl F F).1 φ c).1
  have hgη := (H.main.compTw a ε r H.isl F f g φ η hφ hg).2 χ c h1 hc hη h
  rw [inertiaActsTriviallyAt_iff_inv_eq_top H hg hgη, inertiaActsTriviallyAt_iff_inv_eq_top H hχ hc]
  have hcn : c.n = 1 := (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.form_n H hc).trans h1
  have ht := hη.1 v
  have hvφ := (inertiaActsTriviallyAt_iff_inv_eq_top H hf hφ v).1 hv
  obtain ⟨n', fin', re', co', dR', dC', unr'⟩ := c
  dsimp only at hcn
  subst hcn
  exact tensor_inv_eq_top_iff_character (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.form_n H hφ ▸ f.pos) ht hvφ

theorem twist_uw' {f χ g : RamanujanSelberg.Form F} (hf : Sph f.φ) (hχ : Sph χ.φ) (h1 : χ.n = 1) (hg : Sph g.φ)
    (h : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ)) {v : RamanujanSelberg.Pl F} (hv : InertiaActsTriviallyAt r χ v) : InertiaActsTriviallyAt r g v ↔ InertiaActsTriviallyAt r f v := by
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam H f hf
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam H χ hχ
  obtain ⟨η, hη⟩ := ((H.ops.1 a ε r H.isl F F).1 φ c).1
  have hgη := (H.main.compTw a ε r H.isl F f g φ η hφ hg).2 χ c h1 hc hη h
  rw [inertiaActsTriviallyAt_iff_inv_eq_top H hg hgη, inertiaActsTriviallyAt_iff_inv_eq_top H hf hφ]
  have hcn : c.n = 1 := (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.form_n H hc).trans h1
  have ht := hη.1 v
  have hvc := (inertiaActsTriviallyAt_iff_inv_eq_top H hχ hc v).1 hv
  obtain ⟨n', fin', re', co', dR', dC', unr'⟩ := c
  dsimp only at hcn
  subst hcn
  exact tensor_inv_eq_top_iff_left ht hvc

theorem trAt_twist (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {f χ g : RamanujanSelberg.Form F} (hf : Sph f.φ) (hχ : Sph χ.φ) (h1 : χ.n = 1)
    (hg : Sph g.φ) (h : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ)) (v : RamanujanSelberg.Pl F) (w : (lf v).W) :
    ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.trAt r g v w = ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.trAt r f v w * ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.trAt r χ v w := by
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam H f hf
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam H χ hχ
  obtain ⟨η, hη⟩ := ((H.ops.1 a ε r H.isl F F).1 φ c).1
  have hgη := (H.main.compTw a ε r H.isl F f g φ η hφ hg).2 χ c h1 hc hη h
  rw [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.trAt_eq H hg hgη, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.trAt_eq H hf hφ, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.trAt_eq H hχ hc]
  exact congrFun (hR.2.2.2.1 _ _ _ _ _ _ _ (hη.1 v)) w

theorem sum_trAt (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) {X : Fam F} (hX : OfSum r S X)
    (v : RamanujanSelberg.Pl F) (w : (lf v).W) : (X.fin v).tr w = ∑ i, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.trAt r (S.f i) v w := by
  obtain ⟨θ, hθ, hsum, -⟩ := hX
  rw [(hR.2.2.1 _ _ _ _ _ _ _ (hsum v)).2]
  simp only [Finset.sum_apply, Pi.mul_apply, hS.1 _, Complex.ofReal_zero, LocalCorrespondence.LF.nrm, mul_zero,
    Complex.cpow_zero, mul_one]
  exact Finset.sum_congr rfl fun i _ => (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.trAt_eq H (hS.2 i) (hθ i) v w).symm

theorem inertiaActsTriviallyAt_summand_of_inv_eq_top {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) {X : Fam F} (hX : OfSum r S X) {v : RamanujanSelberg.Pl F}
    (hv : (X.fin v).inv = ⊤) (i : Fin S.r) : InertiaActsTriviallyAt r (S.f i) v := by
  obtain ⟨θ, hθ, hsum, -⟩ := hX
  have hs := hsum v
  simp only [hS.1 _, Complex.ofReal_zero] at hs
  exact (inertiaActsTriviallyAt_iff_inv_eq_top H (hS.2 i) (hθ i) v).2 (sum_inv_members hs hv i)

theorem inv_eq_top_of_forall_inertiaActsTriviallyAt {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) {X : Fam F} (hX : OfSum r S X) {v : RamanujanSelberg.Pl F}
    (hv : ∀ i, InertiaActsTriviallyAt r (S.f i) v) : (X.fin v).inv = ⊤ := by
  obtain ⟨θ, hθ, hsum, -⟩ := hX
  have hs := hsum v
  simp only [hS.1 _, Complex.ofReal_zero] at hs
  exact sum_inv_total hs fun i => (inertiaActsTriviallyAt_iff_inv_eq_top H (hS.2 i) (hθ i) v).1 (hv i)
end form

end ArtinGaloisProofs.WeakInductionTransitivity
