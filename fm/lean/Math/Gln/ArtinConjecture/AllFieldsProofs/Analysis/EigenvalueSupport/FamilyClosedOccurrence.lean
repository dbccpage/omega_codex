import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.EigenvectorTransfer
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport.FamilyClosed
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.An.Block ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.EF.Sh
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} {S : D.K.Lev}

def EigenvaluesOccurInFibre {E : PField p} {B : EveryFieldAutomorphy.Dom E} (y : Sh.Datum D.N (StageRingProduct (TruncatedStageRing B)) S) (W : Tower D.N 𝔫.K (TruncatedStageRing B)) {ι : Type}
    (T : ι → 𝔫.Ops D.N S (TruncatedStageRing B)) (x : StageRingProduct (TruncatedStageRing B) →+* PadicAlgCl p) (lam : ι → PadicAlgCl p) : Prop :=
  ∃ (n : ℤ) (hh : ((𝔫.cx S x ⊥).obj ((𝔫.sharp y).obj W)).homology n), hh ≠ 0 ∧ ∀ a,
    (HomologicalComplex.homologyMap ((𝔫.op x ⊥ (T a)).app ((𝔫.sharp y).obj W)) n).hom hh = lam a • hh

set_option maxHeartbeats 4000000 in
theorem main {E : PField p} (B : EveryFieldAutomorphy.Dom E) [Algebra ℤ_[p] B]
    {y : Sh.Datum D.N (StageRingProduct (TruncatedStageRing B)) S} {u : ℕ} {W : Tower D.N 𝔫.K (TruncatedStageRing B)} (h : 𝔫.IsFin y u W) (ok : y.Ok)
    {ι : Type} (T : ι → 𝔫.Ops D.N S (TruncatedStageRing B))
    (comm : ∀ a a', ArtinAllFields.OperatorCalculus.Htpy ((𝔫.op (Sh.lim B) ⊥ (T a)).app ((𝔫.sharp y).obj W) ≫ (𝔫.op (Sh.lim B) ⊥ (T a')).app ((𝔫.sharp y).obj W))
      ((𝔫.op (Sh.lim B) ⊥ (T a')).app ((𝔫.sharp y).obj W) ≫ (𝔫.op (Sh.lim B) ⊥ (T a)).app ((𝔫.sharp y).obj W)))
    (c : ι → B) (Z : B.Pt → Prop) (hZ : B.Dense Z)
    (hocc : ∀ b, Z b → ∃ f : ArtinAllFields.Pat.OO B →+* PadicAlgCl p, (∀ a, f (ArtinAllFields.Pat.ultraLimitHom B fun _ => a) = b.f a) ∧
      EigenvaluesOccurInFibre y W T (f.comp (Sh.lim B)) (fun a => b.f (c a)))
    (b : B.Pt) (f : ArtinAllFields.Pat.OO B →+* PadicAlgCl p) (hf : ∀ a, f (ArtinAllFields.Pat.ultraLimitHom B fun _ => a) = b.f a) :
    EigenvaluesOccurInFibre y W T (f.comp (Sh.lim B)) (fun a => b.f (c a)) := by
  classical
  have : IsLocalRing (ArtinAllFields.Pat.OO B) := inferInstanceAs (IsLocalRing (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing B)))
  have hbij := ultrapower_diagonal_bijective B
  have : IsNoetherianRing (ArtinAllFields.Pat.OO B) :=
    isNoetherianRing_of_ringEquiv B (RingEquiv.ofBijective ((ArtinAllFields.Pat.ultraLimitHom B).comp (Pi.constRingHom ArtinAllFields.Pat.StageIndex₂ B)) hbij)
  have ae : FactorsThroughGerm (Sh.lim B) := factorsThroughGerm_of_isLim (isLim_lim B)
  have hbd := bdd 𝔫 h ok ae (𝒜 := ⊥) (Or.inl rfl)
  obtain ⟨Q, hQ, g0, h0, ⟨hgh⟩, ⟨hhg⟩⟩ := perf_model (Num.IsFin.perf h ok ae (𝒜 := ⊥) (Or.inl rfl)) hbd.1 hbd.2
  let Tq : ι → (Q ⟶ Q) := fun a =>
    h0 ≫ (ArtinAllFields.OperatorCalculus.tens (algebraMap (ArtinAllFields.Pat.OO B) (Localization.Away (p : ArtinAllFields.Pat.OO B)))).cx.map
      ((𝔫.op (Sh.lim B) ⊥ (T a)).app ((𝔫.sharp y).obj W)) ≫ g0
  have commq : ∀ a a', ArtinAllFields.OperatorCalculus.Htpy (Tq a ≫ Tq a') (Tq a' ≫ Tq a) :=
    model_comm _ g0 h0 hgh (fun a => (𝔫.op (Sh.lim B) ⊥ (T a)).app ((𝔫.sharp y).obj W)) comm
  obtain ⟨I, hI⟩ := locus hQ Tq commq
    (fun a => algebraMap (ArtinAllFields.Pat.OO B) (Localization.Away (p : ArtinAllFields.Pat.OO B)) (ArtinAllFields.Pat.ultraLimitHom B fun _ => c a))
  have occ_iff : ∀ (lam : ι → PadicAlgCl p) (g : Localization.Away (p : ArtinAllFields.Pat.OO B) →+* PadicAlgCl p),
      (∀ a, g (algebraMap (ArtinAllFields.Pat.OO B) (Localization.Away (p : ArtinAllFields.Pat.OO B)) (ArtinAllFields.Pat.ultraLimitHom B fun _ => c a)) = lam a) →
      (EigenvaluesOccurInFibre y W T ((g.comp (algebraMap (ArtinAllFields.Pat.OO B) (Localization.Away (p : ArtinAllFields.Pat.OO B)))).comp (Sh.lim B)) lam ↔
        I ≤ RingHom.ker g) := by
    intro lam g ht
    rw [← hI (PadicAlgCl p) g]
    simp only [ht]
    rw [RingHom.comp_assoc]
    obtain ⟨e2, he2⟩ := exists_iso_cx_comp_baseChange 𝔫 S ((algebraMap (ArtinAllFields.Pat.OO B) (Localization.Away (p : ArtinAllFields.Pat.OO B))).comp (Sh.lim B)) g ⊥
      ((𝔫.sharp y).obj W)
    obtain ⟨e1, he1⟩ := exists_iso_cx_comp_baseChange 𝔫 S (Sh.lim B) (algebraMap (ArtinAllFields.Pat.OO B) (Localization.Away (p : ArtinAllFields.Pat.OO B))) ⊥
      ((𝔫.sharp y).obj W)
    exact exists_eigenvector_baseChange_iff (algebraMap (ArtinAllFields.Pat.OO B) (Localization.Away (p : ArtinAllFields.Pat.OO B))) g e1 e2 g0 h0 hgh hhg
      (fun a => (𝔫.op (Sh.lim B) ⊥ (T a)).app ((𝔫.sharp y).obj W))
      (fun a => (𝔫.op ((algebraMap (ArtinAllFields.Pat.OO B) (Localization.Away (p : ArtinAllFields.Pat.OO B))).comp (Sh.lim B)) ⊥ (T a)).app
        ((𝔫.sharp y).obj W))
      (fun a => (𝔫.op (g.comp ((algebraMap (ArtinAllFields.Pat.OO B) (Localization.Away (p : ArtinAllFields.Pat.OO B))).comp (Sh.lim B))) ⊥
        (T a)).app ((𝔫.sharp y).obj W))
      (fun a => he1 (T a)) (fun a => he2 (T a)) lam
  have hu : ∀ f' : ArtinAllFields.Pat.OO B →+* PadicAlgCl p, IsUnit (f' (p : ArtinAllFields.Pat.OO B)) := fun f' => by
    rw [map_natCast]
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero).isUnit
  have hlift : ∀ f' : ArtinAllFields.Pat.OO B →+* PadicAlgCl p,
      (IsLocalization.Away.lift (p : ArtinAllFields.Pat.OO B) (hu f')).comp
        (algebraMap (ArtinAllFields.Pat.OO B) (Localization.Away (p : ArtinAllFields.Pat.OO B))) = f' :=
    fun f' => IsLocalization.Away.lift_comp _ (hu f')
  have ht : ∀ (b' : B.Pt) (f' : ArtinAllFields.Pat.OO B →+* PadicAlgCl p), (∀ a, f' (ArtinAllFields.Pat.ultraLimitHom B fun _ => a) = b'.f a) →
      ∀ a, (IsLocalization.Away.lift (p : ArtinAllFields.Pat.OO B) (hu f'))
        (algebraMap (ArtinAllFields.Pat.OO B) (Localization.Away (p : ArtinAllFields.Pat.OO B)) (ArtinAllFields.Pat.ultraLimitHom B fun _ => c a)) = b'.f (c a) :=
    fun b' f' hf' a => by
      rw [← RingHom.comp_apply, hlift]
      exact hf' (c a)
  have hI0 : I = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (p : ArtinAllFields.Pat.OO B)) z
    obtain ⟨a0, rfl⟩ := hbij.2 a
    have h0 : a0 = 0 := hZ a0 fun b' hb' => by
      obtain ⟨f', hf', hocc'⟩ := hocc b' hb'
      have hle := (occ_iff (fun a => b'.f (c a)) _ (ht b' f' hf')).1 (by rw [hlift]; exact hocc')
      have hz' := hle hz
      rw [RingHom.mem_ker] at hz'
      have h2 := congrArg (IsLocalization.Away.lift (p : ArtinAllFields.Pat.OO B) (hu f'))
        (IsLocalization.mk'_spec (Localization.Away (p : ArtinAllFields.Pat.OO B)) (ArtinAllFields.Pat.ultraLimitHom B fun _ => a0) s)
      rw [map_mul, hz', zero_mul, ← RingHom.comp_apply, hlift, hf' a0] at h2
      exact h2.symm
    subst h0
    rw [Ideal.mem_bot]
    show IsLocalization.mk' (Localization.Away (p : ArtinAllFields.Pat.OO B)) (ArtinAllFields.Pat.ultraLimitHom B (0 : ArtinAllFields.Pat.StageIndex₂ → B)) s = 0
    rw [map_zero, IsLocalization.mk'_zero]
  have := (occ_iff (fun a => b.f (c a)) _ (ht b f hf)).2 (hI0 ▸ bot_le)
  rwa [hlift] at this

end ArtinAllFieldsProofs.InducedTowerSupport.FamilyClosed
