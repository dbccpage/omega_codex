import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.GaloisActionPlaces
import Gln.ArtinConjecture.GaloisFields.Families.GaloisInvariance.HeckePolynomialStatement
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.Model
set_option autoImplicit false
namespace ArtinGaloisProofs.HeckeAxisLocal
open ArtinSoluble ArtinSoluble.Main

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p}

theorem smul_notMem_pR (M : G.Model Bz) {w : Place B.p} (hw : w ∉ M.S.pR) {g : 𝔾 B.p} (hg : g ∈ M.S.F) :
    g • w ∉ M.S.pR := by
  rintro (h | h)
  · exact hw (.inl (by simpa using h))
  · exact hw (.inr (by simpa using M.S.R_primeSet.stable g⁻¹ (inv_mem hg) _ h))

theorem ultralimit_const₄ (t : GQ) : ulim (fun _ : ℕ => t) = t := by
  unfold ulim
  exact (tendsto_const_nhds (x := t) (f := (NatHyperfilter.map fun _ : ℕ => t : Filter GQ))).limUnder_eq

theorem heckePolynomial_smul_of_mem_kF (hI : ArtinGalois.Fam.HeckePolynomialGaloisInvariant) (hC : ArtinGalois.Fam.CanHyp) (M : G.Model Bz) :
    ∀ w ∉ M.S.pR, ∀ γ ∈ M.S.kF, M.Y.H (γ • w) = M.Y.H w := by
  intro w hw γ hγ
  obtain ⟨v, g, hg, hgw⟩ := Z.exists_ofSeq_mem_prime M.S.K w
  have hw' : w = g⁻¹ • Place.ofSeq B.p v := by rw [← hgw, inv_smul_smul]
  set x := γ * g⁻¹ with hx
  have xkF : x ∈ M.S.kF := mul_mem hγ (M.S.K_le_kF (inv_mem hg))
  have xF : x ∈ M.S.F := (OpenSubgroup.mem_inf.1 xkF).1
  have xE : x ∈ M.S.E.E := (OpenSubgroup.mem_inf.1 xkF).2
  set t : GQ := toAbsoluteGalois B.p x with ht
  have htkF : t ∈ DworkFamily.St.Gal G.D.kF := R.Construct.mem_sup.2 ⟨(M.fits.E _).1 xE, (M.fits.F _).1 xF⟩
  have hc : toAbsoluteGalois B.p (ofSeq B.p fun _ => t) = t := by rw [toAbsGaloisRat_ofSeq, ultralimit_const₄]
  have hk : x⁻¹ * ofSeq B.p (fun _ => t) ∈ M.S.K :=
    (M.fits.K _).2 (by rw [map_mul, map_inv, hc, ← ht, inv_mul_cancel]; exact one_mem _)
  have cF : ofSeq B.p (fun _ => t) ∈ M.S.F := by simpa using mul_mem xF (M.S.K_le_F hk)
  set k' := ofSeq B.p (fun _ => t) * (x⁻¹ * ofSeq B.p (fun _ => t))⁻¹ * (ofSeq B.p (fun _ => t))⁻¹ with hk'
  have hk'K : k' ∈ M.S.K := M.S.conj_mem_K cF (inv_mem hk)
  have ex : x = k' * ofSeq B.p (fun _ => t) := by simp [hk', mul_assoc]
  have eP : ofSeq B.p (fun _ => t) • Place.ofSeq B.p v = Place.ofSeq B.p (fun m => t • v m) := by
    have := (Place.Aux.eq_iff (p := B.p) (v := v) (v' := fun m => t • v m) (g := ofSeq B.p fun _ => t) (x := 1)).2
      ⟨fun _ => t, .of_forall fun _ => rfl, by simp⟩
    simpa using this
  have n1 : Place.ofSeq B.p v ∉ M.S.pR := by
    rw [← hgw]; exact smul_notMem_pR M hw (M.S.K_le_F hg)
  have n2 : Place.ofSeq B.p (fun m => t • v m) ∉ M.S.pR := by
    rw [← eP]; exact smul_notMem_pR M n1 cF
  have h1 := M.H v (fun n => LayerFamilies.pl _ (v n)) n1 fun _ => ⟨inferInstance, rfl⟩
  have h2 := M.H (fun m => t • v m) (fun n => LayerFamilies.pl _ (t • v n)) n2 fun _ => ⟨inferInstance, rfl⟩
  have gk : ArtinGalois.Fam.GalK G.D t := ⟨(R.Construct.mem_sup.1 htkF).2, G.fam.ok.2 _ (R.Construct.mem_sup.1 htkF).2⟩
  have h3 := hI hC B G.D c G.𝔊 G.φ0 G.fam G.fam.ok.2 t htkF (fun n => LayerFamilies.pl _ (v n))
  have e3 : (fun n => ArtinGalois.Fam.mvF t (LayerFamilies.pl G.D.K (v n))) = fun n => LayerFamilies.pl _ (t • v n) :=
    funext fun n => ArtinGaloisProofs.f2_22.mvF_eq_of_mv gk ⟨(v n).ideal, inferInstance, rfl, rfl⟩
  rw [e3] at h3
  have e4 : M.Y.H (Place.ofSeq B.p (fun m => t • v m)) = M.Y.H (Place.ofSeq B.p v) :=
    Polynomial.map_injective _ M.e.injective (h2.trans (h3.trans h1.symm))
  calc M.Y.H (γ • w) = M.Y.H (k' • ofSeq B.p (fun _ => t) • Place.ofSeq B.p v) := by
        rw [hw', smul_smul, smul_smul, ← ex, hx]
    _ = M.Y.H (Place.ofSeq B.p v) := by rw [M.H_smul _ _ hk'K, eP, e4]
    _ = M.Y.H w := by rw [hw', M.H_smul _ _ (inv_mem hg)]

end ArtinGaloisProofs.HeckeAxisLocal
