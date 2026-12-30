import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)

noncomputable section
namespace PolarisedDeformation.quotientKrullDim
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem satake_heckeChar_eq_singleton (χ : Hecke K) {v : AutomorphicTensorProduct.Pl K} (u : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc v)) :
    AutomorphicTensorProduct.sat (χ.cusp.loc v) = {((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)} := by
  have o := LocalCoefficients.BaseChangeRankOne.one_loc χ v
  have c := χ.loc_cont v
  obtain ⟨α, h, e⟩ : ∃ α, AutomorphicRepresentationsGL.HeckeM (χ.cusp.loc v) α ∧ AutomorphicTensorProduct.sat (χ.cusp.loc v) = AutomorphicRepresentationsGL.ms α :=
    Classical.epsilon_spec (p := fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM (χ.cusp.loc v) α ∧ t = AutomorphicRepresentationsGL.ms α)
      ⟨_, fun _ => _, (o.hecke c _).2 ⟨u, rfl⟩, rfl⟩
  rw [e, ← ((o.hecke c α).1 h).2]
  rfl


theorem local_unramified_iff_unramified {χ : Hecke K} {v : AutomorphicTensorProduct.Pl K} : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc v) ↔ χ.Unr v := Iff.rfl

theorem charpoly1 {A : Type} [CommRing A] (M : Matrix (Fin 1) (Fin 1) A) : M.charpoly = X - C (M 0 0) := by
  have : M = Matrix.diagonal fun _ => M 0 0 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  rw [this, Matrix.charpoly_diagonal]; simp

theorem reciprocityChar_eq_one_on_inertia {ι : Ql l ≃+* ℂ} {χ : Hecke K} {μ : G → Ql l} (hc : IsGaloisCharacterOfHecke ι χ μ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (u : χ.Unr (AutomorphicRepresentationsGL.ptk K P hP).v) {g : G} (hg : g ∈ Ine P ⊓ Gal K) : μ g = 1 := by
  have m : g ∈ (AutomorphicRepresentationsGL.ptk K P hP).W := (WeilDeligneTheory.weil.le _).1 hg
  have d := ((WeilDeligneTheory.weil.ker _ g m).1).2 hg
  have := hc.2 P hP hl ⟨g, m⟩
  have h1 : χ.loc (AutomorphicRepresentationsGL.ptk K P hP).v (WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk K P hP) ⟨g, m⟩) = 1 := u _ (by
    have v := SymplecticTransfer.norm_of_val _ (LocalCoefficients.wlf.rc.val (AutomorphicRepresentationsGL.ptk K P hP) ⟨g, m⟩)
    exact v.trans ((congrArg _ d).trans (zpow_zero _)))
  rw [h1] at this
  exact ι.injective (by simpa using this)


theorem rc_phi {ι : Ql l ≃+* ℂ} {χ : Hecke K} {μ : G → Ql l} (hc : IsGaloisCharacterOfHecke ι χ μ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (u : χ.Unr (AutomorphicRepresentationsGL.ptk K P hP).v) :
    ι (μ (WeilDeligneTheory.Phi K P)) = χ.loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) := by
  have := hc.2 P hP hl ⟨_, (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk K P hP)).1⟩
  exact this.trans (congrArg _ (LocalCoefficients.Lift.unr_eq u (LocalCoefficients.Lift.norm_phi _)))

theorem c1_one (θ : G → (Ol l)ˣ) {g : G} (h : θ g = 1) : c1 θ g = 1 :=
  Units.ext (by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [c1, TensorProductLifting.dg, h])

theorem c1_val (θ : G → (Ol l)ˣ) (g : G) : (gen (c1 θ) g).val 0 0 = ((θ g : Ol l) : Ql l) :=
  LocalCoefficients.Gal.gen_r1 θ g

theorem attached_of_heckeCharacter (ι : Ql l ≃+* ℂ) (e : ℤ) (θ : G → (Ol l)ˣ) {χ : Hecke K} {μ : G → Ql l}
    (hr : IsRep (Gal K) (c1 θ)) (hc : IsGaloisCharacterOfHecke ι χ μ)
    (hm : ∀ g ∈ Gal K, μ g = ((θ g : Ol l) : Ql l) * eps l g ^ e) : IsAttachedIntegerExponent χ.cusp ι e (c1 θ) := by
  obtain ⟨B, hB⟩ := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (LocalCoefficients.BaseChangeRankOne.unr_ae χ)).and (AutomorphicRepresentationsGL.ae_off l Fact.out)
  refine ⟨hr, B, fun P hP o => ?_⟩
  obtain ⟨u, hl⟩ := hB P hP o
  have u : χ.Unr (AutomorphicRepresentationsGL.ptk K P hP).v := u hP
  have ee : ∀ g ∈ (AutomorphicRepresentationsGL.ptk K P hP).W, eps l g = (GaloisComparison.qq K P : Ql l) ^ WeilDeligneTheory.deg K P g := fun g hg =>
    AutomorphicRepresentationsGL.La.eps_W (AutomorphicRepresentationsGL.ptk K P hP) hl hg
  have ine : ∀ g ∈ Ine P ⊓ Gal K, θ g = 1 := fun g hg => by
    have h1 := reciprocityChar_eq_one_on_inertia hc hP hl u hg
    have h2 := ((WeilDeligneTheory.weil.ker _ g ((WeilDeligneTheory.weil.le (AutomorphicRepresentationsGL.ptk K P hP)).1 hg)).1).2 hg
    rw [hm g hg.2, ee g ((WeilDeligneTheory.weil.le (AutomorphicRepresentationsGL.ptk K P hP)).1 hg)] at h1
    rw [show WeilDeligneTheory.deg K P g = 0 from h2] at h1
    exact Units.ext (Subtype.ext (by simpa using h1))
  refine ⟨⟨hP, (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc χ _)).2 u⟩, fun g hg => c1_one θ (ine g hg), fun φ hφ => ?_⟩
  obtain ⟨p1, p2⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
  have m1 : φ ∈ (AutomorphicRepresentationsGL.ptk K P hP).W := Subgroup.subset_closure hφ
  have d1 := ((WeilDeligneTheory.weil.ker _ φ m1).2).2 hφ
  have mi := hc.1.1
  have q1 : μ φ⁻¹ = μ (WeilDeligneTheory.Phi K P) := by
    have a := reciprocityChar_eq_one_on_inertia hc hP hl u p2
    rw [mi _ hφ.1 _ p1] at a
    have b := mi _ (inv_mem hφ.1) _ hφ.1
    rw [inv_mul_cancel, hc.1.2.1] at b
    calc μ φ⁻¹ = μ φ⁻¹ * (μ φ * μ (WeilDeligneTheory.Phi K P)) := by rw [a, mul_one]
      _ = _ := by rw [← mul_assoc, ← b, one_mul]
  have d2 : WeilDeligneTheory.deg K P φ⁻¹ = -1 := (WeilDeligneTheory.weil_deg_inv₂ WeilDeligneTheory.weil (AutomorphicRepresentationsGL.ptk K P hP) m1).trans (congrArg Neg.neg d1)
  have e1 : eps l φ⁻¹ = (GaloisComparison.qq K P : Ql l)⁻¹ := by
    rw [ee _ (inv_mem m1), d2]; simp
  have key : ι ((θ φ⁻¹ : Ol l) : Ql l) = (GaloisComparison.qq K P : ℂ) ^ e * χ.loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) := by
    rw [← rc_phi hc hP hl u, ← q1, hm _ (inv_mem hφ.1), e1, map_mul, map_zpow₀, map_inv₀, map_natCast]
    have h1 : 1 < GaloisComparison.qq K P := (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk K P hP)).2.2.1
    have : (GaloisComparison.qq K P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [inv_zpow, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ this), mul_one]
  rw [charpoly1, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, c1_val, hp, satake_heckeChar_eq_singleton χ u]
  simp [key]


theorem conj_mem_gal_of_isCx {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) [IsCMField K] {g : G} (hg : g ∈ Gal K) : c * g * c⁻¹ ∈ Gal K := by
  rw [inv_eq_of_mul_eq_one_right (AutomorphicRepresentationsGL.La.complexConjugation_sq hc)]
  refine mem_Gal.2 fun x hx => ?_
  have h1 : c x ∈ K := AutomorphicRepresentationsGL.La.cc_eq hc ⟨x, hx⟩ ▸ (IsCMField.complexConj K ⟨x, hx⟩).2
  show c (g (c x)) = x
  rw [mem_Gal.1 hg _ h1]
  exact congr($(AutomorphicRepresentationsGL.La.complexConjugation_sq hc) x)

theorem conjSelfDual₂ (hF : Fd K) {ι : Ql l ≃+* ℂ} {χ : Hecke K} {μ : G → Ql l} (hc : IsGaloisCharacterOfHecke ι χ μ)
    (hp : ∀ c, AutomorphicRepresentationsGL.IsCx c → ∀ g ∈ Gal K, μ g * μ (c * g * c⁻¹) = 1) : IsUnitaryConjSelfDual χ.cusp := by
  obtain ⟨cm, -⟩ := PolarisedDeformation.fd_cm K hF
  obtain ⟨c, hc'⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have e : AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj χ (IsCMField.complexConj K).toRingEquiv = χ.pow (-1) :=
    LocalCoefficients.Lift.rc_inj (LocalCoefficients.Lift.isRC_conj hc (AutomorphicRepresentationsGL.La.cc_eq hc') fun g hg => conj_mem_gal_of_isCx hc' hg) (LocalCoefficients.Lift.rc_inv hc)
      fun g hg => eq_inv_of_mul_eq_one_right (hp c hc' g hg)
  refine ⟨AutomorphicRepresentationsGL.Hecke.unitary_of _ ?_, cm, by rw [LocalCoefficients.Lift.cusp_conj_eq_hcj_cusp, LocalCoefficients.Lift.cusp_dual, e]⟩
  have := congr(($e).χ (AutomorphicRepresentationsGL.aI 1))
  simp only [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj, AutomorphicRepresentationsGL.Hecke.pow, MonoidHom.comp_apply, AutomorphicRepresentationsGL.ideleConjHom, MonoidHom.mk'_apply, AutomorphicRepresentationsGL.ideleTransport_archIdele] at this
  have h2 : ∀ x, (χ.χ ^ (-1 : ℤ)) x = (χ.χ x)⁻¹ := fun x => by first | simp | rfl | (show (χ.χ x ^ (-1 : ℤ)) = _; simp)
  rw [h2] at this
  have h3 : χ.χ (AutomorphicRepresentationsGL.aI 1) * χ.χ (AutomorphicRepresentationsGL.aI 1) = 1 := mul_eq_one_iff_eq_inv.2 this
  have h4 : ‖((χ.χ (AutomorphicRepresentationsGL.aI 1) : ℂˣ) : ℂ)‖ ^ 2 = 1 := by
    rw [sq, ← norm_mul, ← Units.val_mul, h3]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4

end PolarisedDeformation.quotientKrullDim
