import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LimitFormsBaseChange
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.NormRelations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Primitivity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.KolyvaginKuriharaRelation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.HeckeAlgebra
noncomputable section
namespace ArtinSoluble.L.Fix
open Fam (Forms Values)
open Polynomial

section
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {V : Values B W} {K : LimitField p}
  {Λ Λ' : Type} [CommRing Λ] [CA.IsCNL Λ] [CommRing Λ'] [CA.IsCNL Λ'] (e : Λ ≃+* Λ')

instance isLocalHom_toRingHom : IsLocalHom e.toRingHom := ⟨fun _ => (isUnit_map_iff e _).1⟩

theorem pt_iff (x : Λ' →+* Ultra ℂ_[p]) (P : Fam.Coef p → Prop) :
    (∃ y : Fam.Pt p Λ, y.x = x.comp e.toRingHom ∧ P y.C) ↔ ∃ y : Fam.Pt p Λ', y.x = x ∧ P y.C :=
  ⟨fun ⟨y, h, k⟩ => ⟨⟨y.C, y.f.comp e.symm.toRingHom⟩, RingHom.ext fun a => (DFunLike.congr_fun h _).trans (by simp), k⟩,
    fun ⟨y, h, k⟩ => ⟨⟨y.C, y.f.comp e.toRingHom⟩, h ▸ rfl, k⟩⟩

def carry (Y : Forms B W K Λ) : Forms B W K Λ' where
  pts := {x | x.comp e.toRingHom ∈ Y.pts}
  dense a h := e.symm.map_eq_zero_iff.1 (Y.dense _ fun x hx => h (x.comp e.symm.toRingHom) (by simpa [RingHom.comp_assoc] using hx))
  π x := Y.π (x.comp e.toRingHom)
  S₀ := Y.S₀
  lim x hx := (pt_iff e x _).1 (Y.lim _ hx)

theorem KolyvaginClassOrigin.congr [PComplete p Λ] {D : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup] {Θ Θ' : ∀ S : Lev D.K, 𝔸 B Λ S} {H ρ γ} (h : KolyvaginClassOrigin D Θ H ρ γ)
    (e : ∀ S : Lev D.K, D.IsGoodModulus S.S → Θ S = Θ' S) : KolyvaginClassOrigin D Θ' H ρ γ := by
  simpa +contextual only [KolyvaginClassOrigin, IsFirst, e] using h
end

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p}

structure IsSeed {D : ArtinSoluble.R.Setting J.p} [B.Over D.K.toSubgroup] (V : Values B ⟨J.b, J.κ⟩) {k m} (X : ArtinGalois.ReciprocityTheoremAssembly.Fam D k m)
    (ρ : Det D.GK (ZMod J.p) X.T) (Y : Forms B ⟨J.b, J.κ⟩ D.K X.TW) : Prop where
  carries : Carries V Y (LimitHeckePolynomial X) D.pR
  prim : ∀ S : Lev D.K, D.pR ⊆ S.S → ∃ T : Lev D.K, S.S ⊆ T.S ∧ ∀ t, (V.Θ Y 1 T.S t).Primitive
  through : Through D (theta V Y)
  kolyvaginClassOriginTheta : ∀ γ, IsPivot B D ρ γ → KolyvaginClassOrigin D (theta V Y) (LimitHeckePolynomial X) (ρ.map (algebraMap _ _)) γ

variable (M : Model G B) {k : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ J.p} {m : ℕ} {s : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c} {X : ArtinGalois.ReciprocityTheoremAssembly.Fam M.S k m}
  (l : ArtinGalois.ReciprocityTheoremAssembly.IsFam G.fam s X) (lev : X.lev = ∅) {ρ : Det M.S.GK (ZMod J.p) X.T} (hρ : ArtinGalois.ReciprocityTheoremAssembly.IsRho X ρ)
include lev

theorem H_eq {w} (hw : w ∉ M.S.pR) : (X.H w).map (l.eT.trans M.e.symm).toRingHom = M.Y.H w := by
  obtain ⟨v, g, hg, e⟩ := Z.exists_ofSeq_mem_prime M.S.K w
  have hv : Place.ofSeq J.p v ∉ M.S.pR := by rwa [← e, M.S.isGoodModulus_basePlaces.stable.smul_mem_iff hg]
  have (n : ℕ) : ∃ u : RamanujanSelberg.Pl G.D.K, (v n).ideal.under _ = u.asIdeal := ⟨ArtinSoluble.C.Zeta.pl G.D.K (v n), rfl⟩
  choose u hu using this
  have lies (n) : ArtinGalois.Fam.Lies (v n).ideal (u n) := ⟨inferInstance, by first | exact hu n | exact fun x => (SetLike.ext_iff.1 (hu n) x).symm⟩
  rw [← X.H_smul w (by simpa only [lev, Set.union_empty]) g hg, ← M.H_smul w g hg, e]
  refine map_injective M.e.toRingHom M.e.injective ?_
  rw [M.H v u hv lies, ← l.H v u lies ((M.fake.level v u hu).1.1 (M.level ▸ hv)), map_map]
  exact congrArg (Polynomial.map · _) (RingHom.ext fun _ => M.e.apply_symm_apply _)

include hρ
theorem isRho : ArtinSoluble.R.IsRho M.Y (ρ.map (l.eT.trans M.e.symm).toRingHom) := by
  refine ⟨fun n => ?_, fun g x h => congrArg (Polynomial.map _) (hρ.lev g x h), fun g => congrArg (Polynomial.map _) (hρ.pol g _ rfl),
    fun w n good d φ hφ => (congrArg (Polynomial.map _) (show ρ.poly φ = X.H w by apply hρ.deep <;> assumption)).trans (H_eq M l lev fun h => h.elim good.1 n)⟩
  have := (l.eT.trans M.e.symm).symm.isLocalRing
  let _ := (l.eT.trans M.e.symm).toRingHom.toAlgebra
  convert ((hρ.cont n).algebraMap M.Y.𝕋).extend (B := M.Y.𝕋)
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.ringJacobson_eq_maximalIdeal]; exact map_nonunit (l.eT.trans M.e.symm).toRingHom) using 2
  exact coeff_map ..

end ArtinSoluble.L.Fix
