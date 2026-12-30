import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ChoiceOfParameter
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.EquivalenceStatement
import Gln.AnabelianGeometry.Foundations.Combinatorics.IncidenceCohomology.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ValueFiniteness
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionExists
import Gln.AnabelianGeometry.Foundations.Valuations.GaloisTransitivity.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ResidueFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.ResidueFieldClosed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.BaseLayer
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree

noncomputable section

namespace PadicSections
namespace G

open B

theorem goodReduction_of_over_gaussValuation {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F] {p : ℕ} {O : ValuationSubring k₁}
    {z : F} (hS : GrdSet (k₁ := k₁) p z) (W : ValuationSubring F) (hW : GrdGauss O z W) :
    ∃ gW : ℤ, 0 ≤ gW ∧ grdOneGood (algebraMap k₁ F) O W gW := by
  have h : valuationLiesOverAlong (algebraMap k₁ F) O W := by
    intro c
    rw [← ValuationSubring.mem_comap, hW.1]
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField W) :=
    (grdOneResHom (algebraMap k₁ F) O W h).toAlgebra
  have hz : z ∈ W := by
    have h1 := hW.2 Polynomial.X (fun i => by
      rw [Polynomial.coeff_X]; split_ifs <;> simp) ⟨1, by simp⟩
    rw [Polynomial.aeval_X] at h1
    exact (W.valuation_le_one_iff z).1 h1.le
  have hc : ∀ (c : k₁) (hc : c ∈ O) (h' : algebraMap k₁ F c ∈ W),
      IsLocalRing.residue W ⟨_, h'⟩ =
        algebraMap _ (IsLocalRing.ResidueField W) (IsLocalRing.residue O ⟨c, hc⟩) := by
    intro c hcO h'
    show _ = grdOneResHom (algebraMap k₁ F) O W h (IsLocalRing.residue O ⟨c, hcO⟩)
    unfold grdOneResHom
    have := grdOneLoc_isLocalHom (algebraMap k₁ F) O W h
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  have hker : ∀ a : W, IsLocalRing.residue W a = 0 ↔ W.valuation (a : F) < 1 := by
    intro a
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hFun := grdDataExGlueD_fun GrdDataExFund_holds hS hW IsLocalRing.residue_surjective hker hc hz
  obtain ⟨g', hg'⟩ := exists_nat_isGenus hFun
  have : IsAlgClosed k₁ := hS.1
  have hAC : IsAlgClosed (IsLocalRing.ResidueField O) := GrdNineBAlgCl_holds k₁ O hS.1
  exact ⟨g', UltralimitFunctionField.genus_nonneg_of_isAlgClosed₂ hAC hFun hg', h, hFun, hg'⟩

theorem separatingElementBound_of_pointEquivalence (hNB : GenusBoundOnPoints) (hNC : GaussRingsConnected) (hEq : PointClassEquivalenceOnPoints)
    (hRes : GaussRingAndPointRestriction) (hExt : GaussRingAndPointExtension) (hInv : GaussRingAndPointGaloisInvariance) :
    SeparatingElementBound := by
  intro p l hp hl k₁ F F' _ _ _ _ _ _ _ _ _ hF hfin hgal O hO hfree z hzS hzS' hcl m hm g hg k w gs
    hw hgs hzW
  classical
  have hFact : Fact l.Prime := ⟨hl⟩
  set z' := algebraMap F F' z with hz'def
  have hσk : ∀ (σ : F' ≃ₐ[F] F') (c : k₁), σ (algebraMap k₁ F' c) = algebraMap k₁ F' c := by
    intro σ c
    rw [IsScalarTower.algebraMap_apply k₁ F F', AlgEquiv.commutes]
  obtain ⟨hResG, hResLt, hResSame⟩ := hRes k₁ F F' p O z hfin hzS hzS'
  obtain ⟨hExtG, hExtE⟩ := hExt k₁ F F' p O z hfin hzS hzS'
  obtain ⟨hrefl', hsymm', htrans', huniq', hfinc'⟩ := hEq k₁ F' p O z' hzS'
  obtain ⟨hrefl, hsymm, htrans, huniq, hfinc⟩ := hEq k₁ F p O z hzS
  let act : (F' ≃ₐ[F] F') → ValuationSubring F' → ValuationSubring F' :=
    fun σ W => W.comap (σ⁻¹).toAlgHom.toRingHom
  have act_mem : ∀ σ W x, x ∈ act σ W ↔ σ⁻¹ x ∈ W := fun _ _ _ => Iff.rfl
  have act_one : ∀ W, act 1 W = W := by
    intro W; ext x; rw [act_mem]; rfl
  have act_mul : ∀ σ τ W, act (σ * τ) W = act σ (act τ W) := by
    intro σ τ W; ext x; rw [act_mem, act_mem, act_mem, mul_inv_rev]; rfl
  have actG : ∀ σ W, GrdGauss O z' W → GrdGauss O z' (act σ W) := fun σ W hW =>
    (hInv k₁ F F' p O z hzS' σ⁻¹).1 W hW
  have actS : ∀ σ u u', samePointClass O z' u u' → samePointClass O z' (act σ u) (act σ u') :=
    fun σ u u' h => (hInv k₁ F F' p O z hzS' σ⁻¹).2 u u' h
  have actO : ∀ σ u, u.comap (algebraMap k₁ F') = O → (act σ u).comap (algebraMap k₁ F') = O := by
    intro σ u hu
    ext c
    rw [ValuationSubring.mem_comap, act_mem, hσk, ← ValuationSubring.mem_comap, hu]
  have actLt : ∀ σ u W, u < W → act σ u < act σ W := by
    intro σ u W hlt
    refine lt_of_le_of_ne (fun x hx => hlt.le hx) (fun heq => hlt.ne ?_)
    rw [← act_one u, ← act_one W, ← inv_mul_cancel σ, act_mul, act_mul, heq]
  have actE : ∀ σ u, u ∈ pointsBelowGaussRings O z' → act σ u ∈ pointsBelowGaussRings O z' := by
    rintro σ u ⟨hu1, W, hW, hlt⟩
    exact ⟨actO σ u hu1, act σ W, actG σ W hW, actLt σ u W hlt⟩
  let V' := {W : ValuationSubring F' // GrdGauss O z' W}
  let E' := {u : ValuationSubring F' // u ∈ pointsBelowGaussRings O z'}
  let s' : Setoid E' := ⟨fun a b => samePointClass O z' a.1 b.1,
    ⟨fun a => hrefl' a.1 a.2, fun h => hsymm' _ _ h, fun {a b c} h1 h2 => htrans' a.1 a.2 b.1 b.2 c.1 c.2 h1 h2⟩⟩
  let Cl' := Quotient s'
  let iV' : MulAction (F' ≃ₐ[F] F') V' :=
    { smul := fun σ W => ⟨act σ W.1, actG σ W.1 W.2⟩
      one_smul := fun W => Subtype.ext (act_one W.1)
      mul_smul := fun σ τ W => Subtype.ext (act_mul σ τ W.1) }
  let iE' : MulAction (F' ≃ₐ[F] F') E' :=
    { smul := fun σ u => ⟨act σ u.1, actE σ u.1 u.2⟩
      one_smul := fun u => Subtype.ext (act_one u.1)
      mul_smul := fun σ τ u => Subtype.ext (act_mul σ τ u.1) }
  have smulE : ∀ (σ : F' ≃ₐ[F] F') (e : E'), (σ • e).1 = act σ e.1 := fun _ _ => rfl
  have smulV : ∀ (σ : F' ≃ₐ[F] F') (x : V'), (σ • x).1 = act σ x.1 := fun _ _ => rfl
  let iC' : MulAction (F' ≃ₐ[F] F') Cl' :=
    { smul := fun σ => Quotient.map (fun e => σ • e) (fun a b h => actS σ a.1 b.1 h)
      one_smul := fun c => by
        induction c using Quotient.inductionOn with
        | h e => exact congrArg (Quotient.mk s') (one_smul _ e)
      mul_smul := fun σ τ c => by
        induction c using Quotient.inductionOn with
        | h e => exact congrArg (Quotient.mk s') (mul_smul σ τ e) }
  have smulC : ∀ (σ : F' ≃ₐ[F] F') (e : E'), σ • (Quotient.mk s' e) = Quotient.mk s' (σ • e) :=
    fun _ _ => rfl
  let up' : E' → V' := fun e => ⟨Classical.choose e.2.2, (Classical.choose_spec e.2.2).1⟩
  have hup' : ∀ e : E', e.1 < (up' e).1 := fun e => (Classical.choose_spec e.2.2).2
  have up'_eq : ∀ (e : E') (W : ValuationSubring F'), GrdGauss O z' W → e.1 < W → (up' e).1 = W :=
    fun e W hW hlt => huniq' e.1 _ W (up' e).2 hW (hup' e) hlt
  have up'_act : ∀ (σ : F' ≃ₐ[F] F') (e : E'), up' (σ • e) = σ • up' e := by
    intro σ e
    apply Subtype.ext
    rw [smulV]
    exact up'_eq (σ • e) _ (actG σ _ (up' e).2) (actLt σ _ _ (hup' e))
  let pi' : E' → V' × Cl' := fun e => (up' e, Quotient.mk s' e)
  have hequiv : ∀ (σ : F' ≃ₐ[F] F') e, pi' (σ • e) = (σ • (pi' e).1, σ • (pi' e).2) := by
    intro σ e
    exact Prod.ext (up'_act σ e) (smulC σ e).symm
  have hovG : ∀ (W : ValuationSubring F'), GrdGauss O z' W → valuationLiesOverAlong (algebraMap k₁ F') O W := by
    intro W hW c
    rw [← ValuationSubring.mem_comap, hW.1]
  have freeV : ∀ (σ : F' ≃ₐ[F] F') (x : V'), σ • x = x → σ = 1 := by
    intro σ x hx
    by_contra hσ
    exact hfree σ⁻¹ (inv_ne_one.2 hσ) x.1 (hovG x.1 x.2) (congrArg Subtype.val hx)
  have freeC : ∀ (σ : F' ≃ₐ[F] F') (c : Cl'), σ • c = c → σ = 1 := by
    intro σ c hc
    induction c using Quotient.inductionOn with
    | h e =>
      by_contra hσ
      rw [smulC] at hc
      have hs : samePointClass O z' (σ • e).1 e.1 := Quotient.exact hc
      exact hcl σ⁻¹ (inv_ne_one.2 hσ) e.1 e.2 (hsymm' _ _ hs)
  let V := {W : ValuationSubring F // GrdGauss O z W}
  let E := {u : ValuationSubring F // u ∈ pointsBelowGaussRings O z}
  let Cl := Quotient (MulAction.orbitRel (F' ≃ₐ[F] F') Cl')
  have hcomapk : ∀ u : ValuationSubring F',
      (u.comap (algebraMap F F')).comap (algebraMap k₁ F) = u.comap (algebraMap k₁ F') := by
    intro u; ext c
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      IsScalarTower.algebraMap_apply k₁ F F']
  let qV : V' → V := fun W => ⟨W.1.comap (algebraMap F F'), hResG W.1 W.2⟩
  have qEmem : ∀ e : E', e.1.comap (algebraMap F F') ∈ pointsBelowGaussRings O z := fun e =>
    ⟨(hcomapk e.1).trans e.2.1, (up' e).1.comap (algebraMap F F'), hResG _ (up' e).2,
      hResLt e.1 (up' e).1 (up' e).2 (hup' e)⟩
  let qE : E' → E := fun e => ⟨_, qEmem e⟩
  let qC : Cl' → Cl := Quotient.mk _
  have comap_act : ∀ (σ : F' ≃ₐ[F] F') (u : ValuationSubring F'),
      (act σ u).comap (algebraMap F F') = u.comap (algebraMap F F') := by
    intro σ u; ext x
    show σ⁻¹ (algebraMap F F' x) ∈ u ↔ algebraMap F F' x ∈ u
    rw [AlgEquiv.commutes]
  have qV_act : ∀ (σ : F' ≃ₐ[F] F') (x : V'), qV (σ • x) = qV x := fun σ x =>
    Subtype.ext (comap_act σ x.1)
  have qE_act : ∀ (σ : F' ≃ₐ[F] F') (x : E'), qE (σ • x) = qE x := fun σ x =>
    Subtype.ext (comap_act σ x.1)
  have survV : Function.Surjective qV := by
    intro W
    obtain ⟨W', hW', hc⟩ := hExtG W.1 W.2
    exact ⟨⟨W', hW'⟩, Subtype.ext hc⟩
  have survE : Function.Surjective qE := by
    intro u
    obtain ⟨hu1, W, hW, hlt⟩ := u.2
    obtain ⟨u', W', hW', hlt', hc, hO'⟩ := hExtE u.1 W hW hlt hu1
    exact ⟨⟨u', hO', W', hW', hlt'⟩, Subtype.ext hc⟩
  have survC : Function.Surjective qC := Quotient.mk_surjective
  have hTr := galois_transitive_on_valuations_holds (K := F) (L := F')
  have fibV : ∀ x y : V', qV x = qV y ↔ ∃ g : F' ≃ₐ[F] F', g • x = y := by
    intro x y
    constructor
    · intro h
      obtain ⟨σ, hσ⟩ := hTr x.1 y.1 (congrArg Subtype.val h)
      exact ⟨σ, Subtype.ext (by rw [smulV, hσ]; rfl)⟩
    · rintro ⟨g, rfl⟩; exact (qV_act g x).symm
  have fibE : ∀ x y : E', qE x = qE y ↔ ∃ g : F' ≃ₐ[F] F', g • x = y := by
    intro x y
    constructor
    · intro h
      obtain ⟨σ, hσ⟩ := hTr x.1 y.1 (congrArg Subtype.val h)
      exact ⟨σ, Subtype.ext (by rw [smulE, hσ]; rfl)⟩
    · rintro ⟨g, rfl⟩; exact (qE_act g x).symm
  have fibC : ∀ x y : Cl', qC x = qC y ↔ ∃ g : F' ≃ₐ[F] F', g • x = y := by
    intro x y
    constructor
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact h
      exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
    · rintro ⟨g, rfl⟩
      exact Quotient.sound ⟨g⁻¹, inv_smul_smul g x⟩
  let lift : E → E' := fun e => Classical.choose (survE e)
  have hlift : ∀ e, qE (lift e) = e := fun e => Classical.choose_spec (survE e)
  let pi : E → V × Cl := fun e => (qV (up' (lift e)), qC (Quotient.mk s' (lift e)))
  have hcompat : ∀ e, pi (qE e) = (qV (pi' e).1, qC (pi' e).2) := by
    intro e
    obtain ⟨g, hg⟩ := (fibE (lift (qE e)) e).1 (hlift (qE e))
    set e₀ := lift (qE e) with he₀
    show (qV (up' e₀), qC (Quotient.mk s' e₀)) = (qV (up' e), qC (Quotient.mk s' e))
    refine Prod.ext ?_ ?_
    · show qV (up' e₀) = qV (up' e)
      rw [← hg, up'_act, qV_act]
    · show qC (Quotient.mk s' e₀) = qC (Quotient.mk s' e)
      refine Quotient.sound ⟨g⁻¹, ?_⟩
      show g⁻¹ • Quotient.mk s' e = Quotient.mk s' e₀
      rw [← hg, smulC, inv_smul_smul]
  have hfibC : ∀ e e' : E, (pi e).2 = (pi e').2 →
      ∃ g : F' ≃ₐ[F] F', samePointClass O z' (g • lift e).1 (lift e').1 := by
    intro e e' h
    obtain ⟨g, hg⟩ := (fibC _ _).1 h
    rw [smulC] at hg
    exact ⟨g, Quotient.exact hg⟩
  have hSameD : ∀ e e' : E, (pi e).2 = (pi e').2 → samePointClass O z e.1 e'.1 := by
    intro e e' h
    obtain ⟨g, hs⟩ := hfibC e e' h
    have h2 := hResSame _ _ hs
    rw [smulE, comap_act] at h2
    have h3 : ∀ x : E, (lift x).1.comap (algebraMap F F') = x.1 := fun x =>
      congrArg Subtype.val (hlift x)
    rwa [h3, h3] at h2
  have hfibfin : ∀ c : Cl, {e : E | (pi e).2 = c}.Finite := by
    intro c
    obtain ⟨c', rfl⟩ := survC c
    induction c' using Quotient.inductionOn with
    | h e₀ =>
      let S : (F' ≃ₐ[F] F') → Set E' := fun g =>
        Subtype.val ⁻¹' {u' | u' ∈ pointsBelowGaussRings O z' ∧ samePointClass O z' (g • e₀).1 u'}
      have hS : ∀ g, (S g).Finite := fun g =>
        (hfinc' _ (g • e₀).2).preimage Subtype.val_injective.injOn
      refine (Set.finite_iUnion (fun g => (hS g).image qE)).subset ?_
      intro e he
      simp only [Set.mem_ofPred_eq] at he
      have h1 : (pi e).2 = (pi (qE e₀)).2 := by rw [he, hcompat]
      have hg2 : qC (Quotient.mk s' e₀) = qC (Quotient.mk s' (lift e)) := by
        have h2 := h1
        rw [hcompat] at h2
        exact h2.symm
      obtain ⟨g', hg'⟩ := (fibC _ _).1 hg2
      rw [smulC] at hg'
      refine Set.mem_iUnion.2 ⟨g', lift e, ⟨(lift e).2, Quotient.exact hg'⟩, hlift e⟩
  have hfibne : ∀ c : Cl, {e : E | (pi e).2 = c}.Nonempty := by
    intro c
    obtain ⟨c', rfl⟩ := survC c
    induction c' using Quotient.inductionOn with
    | h e₀ => exact ⟨qE e₀, by simp only [Set.mem_ofPred_eq]; rw [hcompat]⟩
  have conn' : incidenceConnected pi' := by
    intro V1 hV1
    by_contra hne
    simp only [not_or, Set.eq_empty_iff_forall_notMem, not_forall, not_not,
      Set.eq_univ_iff_forall] at hne
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hne
    let I : Set (ValuationSubring F') := {W | ∃ h : GrdGauss O z' W, (⟨W, h⟩ : V') ∈ V1}
    obtain ⟨u, u', W, W', hu, hu', hW, hW', hlt, hlt', hWI, hW'I, hsame⟩ :=
      hNC k₁ F' p O z' hzS' hO I ⟨x.1, ⟨x.2, hx⟩, x.2⟩ ⟨y.1, fun ⟨h, hh⟩ => hy hh, y.2⟩
    have hc : (pi' ⟨u, hu⟩).2 = (pi' ⟨u', hu'⟩).2 := Quotient.sound hsame
    have h1 := hV1 ⟨u, hu⟩ ⟨u', hu'⟩ hc
    have e1 : (pi' ⟨u, hu⟩).1 = ⟨W, hW⟩ := Subtype.ext (up'_eq _ W hW hlt)
    have e2 : (pi' ⟨u', hu'⟩).1 = ⟨W', hW'⟩ := Subtype.ext (up'_eq _ W' hW' hlt')
    rw [e1, e2] at h1
    obtain ⟨h, hh⟩ := hWI
    exact hW'I ⟨hW', h1.1 hh⟩
  have connD : incidenceConnected pi := by
    intro V1 hV1
    have h := conn' (qV ⁻¹' V1) (fun e e' he => by
      have h2 := hV1 (qE e) (qE e') (by rw [hcompat, hcompat]; exact congrArg qC he)
      rw [hcompat, hcompat] at h2
      exact h2)
    rcases h with h | h
    · left
      ext x
      obtain ⟨x', rfl⟩ := survV x
      have : x' ∉ qV ⁻¹' V1 := by rw [h]; exact Set.notMem_empty _
      simpa using this
    · right
      ext x
      obtain ⟨x', rfl⟩ := survV x
      have : x' ∈ qV ⁻¹' V1 := by rw [h]; exact Set.mem_univ _
      simpa using this
  have hVfin : Finite V := (GrdVFin_holds k₁ F p O z hzS).to_subtype
  let _ : Fintype V := Fintype.ofFinite V
  choose gv hgv0 hgvG using fun W : V => goodReduction_of_over_gaussValuation hzS W.1 W.2
  let K : Cl → Finset (ValuationSubring F) := fun c => (hfibfin c).toFinset.image Subtype.val
  have hKcard : ∀ c, ((K c).card : ℤ) = Nat.card {e : E // (pi e).2 = c} := by
    intro c
    rw [Finset.card_image_of_injective _ Subtype.val_injective, ← Nat.card_eq_card_finite_toFinset (hfibfin c)]
    rfl
  have hKmem : ∀ c u, u ∈ K c ↔ ∃ h : u ∈ pointsBelowGaussRings O z, (pi ⟨u, h⟩).2 = c := by
    intro c u
    simp only [K, Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e.2, he⟩
    · rintro ⟨h, hh⟩; exact ⟨⟨u, h⟩, hh, rfl⟩
  have hKinj : ∀ c c', (K c ∩ K c').Nonempty → c = c' := by
    rintro c c' ⟨u, hu⟩
    rw [Finset.mem_inter, hKmem, hKmem] at hu
    obtain ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩ := hu
    rw [← e1, ← e2]
  have hKne : ∀ c, (K c).Nonempty := by
    intro c
    obtain ⟨e, he⟩ := hfibne c
    exact ⟨e.1, (hKmem c e.1).2 ⟨e.2, he⟩⟩
  have hbound : ∀ T : Finset Cl, ∑ c ∈ T, ((Nat.card {e : E // (pi e).2 = c} : ℤ) - 1) ≤
      g - ∑ W : V, gv W + Fintype.card V - 1 := by
    intro T
    have hinjT : Set.InjOn K T := fun c _ c' _ h => hKinj c c' (by rw [h, Finset.inter_self]; exact hKne c')
    have hB := hNB k₁ F p O z hzS V (fun W => W.1) Subtype.val_injective (fun W => W.2)
      (fun W hW => ⟨⟨W, hW⟩, rfl⟩) g hg gv hgvG (T.image K)
      (by
        intro A hA B hB hAB
        obtain ⟨c, -, rfl⟩ := Finset.mem_coe.1 hA |> Finset.mem_image.1
        obtain ⟨c', -, rfl⟩ := Finset.mem_coe.1 hB |> Finset.mem_image.1
        rw [Function.onFun, Finset.disjoint_iff_ne]
        rintro u hu u' hu' rfl
        exact hAB (congrArg K (hKinj c c' ⟨u, Finset.mem_inter.2 ⟨hu, hu'⟩⟩)))
      (by
        intro A hA u hu
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hA
        exact ((hKmem c u).1 hu).1)
      (by
        intro A hA u hu u' hu'
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hA
        obtain ⟨h1, e1⟩ := (hKmem c u).1 hu
        obtain ⟨h2, e2⟩ := (hKmem c u').1 hu'
        exact hSameD ⟨u, h1⟩ ⟨u', h2⟩ (e1.trans e2.symm))
    rw [Finset.sum_image hinjT] at hB
    have : ∑ c ∈ T, ((Nat.card {e : E // (pi e).2 = c} : ℤ) - 1) = ∑ c ∈ T, (((K c).card : ℤ) - 1) :=
      Finset.sum_congr rfl (fun c _ => by rw [hKcard])
    rw [this]
    linarith
  have norms_le_uniformBound : {c : Cl | 1 < Nat.card {e : E // (pi e).2 = c}}.Finite := by
    by_contra hinf
    set N : ℕ := (g - ∑ W : V, gv W + Fintype.card V).toNat
    obtain ⟨T, hTs, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have h1 := hbound T
    have h2 : (T.card : ℤ) ≤ ∑ c ∈ T, ((Nat.card {e : E // (pi e).2 = c} : ℤ) - 1) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum (fun c hc => ?_)
      have := hTs hc
      simp only [Set.mem_ofPred_eq] at this
      push_cast
      omega
    rw [hTc] at h2
    have h3 : g - ∑ W : V, gv W + Fintype.card V ≤ (N : ℤ) := Int.self_le_toNat _
    linarith
  have hinc : IsConnectedFiniteIncidence pi :=
    ⟨hVfin, (by obtain ⟨W, hW⟩ := GrdGaussEx_holds k₁ F p O z hzS; exact ⟨⟨W, hW⟩⟩),
      fun c => ⟨hfibfin c, hfibne c⟩, norms_le_uniformBound, connD⟩
  obtain ⟨m', hm', hle⟩ := freeQuotientCharacterBound_holds l (F' ≃ₐ[F] F') V' Cl' E' V Cl E pi' pi qV qC qE hequiv freeV freeC
    survV survC survE fibV fibC fibE hcompat conn' hinc
  have hmm : m = m' := Nat.pow_right_injective hl.two_le (hm.symm.trans hm')
  subst hmm
  have hBe : incidenceExcess pi = ∑ c ∈ norms_le_uniformBound.toFinset, ((Nat.card {e : E // (pi e).2 = c} : ℤ) - 1) -
      Nat.card V + 1 := by
    unfold incidenceExcess
    congr 2
    apply finsum_eq_sum_of_support_subset
    intro c hc
    rw [Function.mem_support] at hc
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    have hne := hfibne c
    have h1 : 0 < Nat.card {e : E // (pi e).2 = c} := by
      have : Finite {e : E // (pi e).2 = c} := (hfibfin c).to_subtype
      obtain ⟨e, he⟩ := hne
      exact Nat.card_pos_iff.2 ⟨⟨⟨e, he⟩⟩, inferInstance⟩
    omega
  have hb := hbound norms_le_uniformBound.toFinset
  rw [Nat.card_eq_fintype_card] at hBe
  let j : Fin k → V := fun i => ⟨w i, hzW i⟩
  have hj : Function.Injective j := fun a b h => hw (congrArg Subtype.val h)
  have hgvj : ∀ i, gv (j i) = gs i := by
    intro i
    obtain ⟨h1, -, hg1⟩ := hgvG (j i)
    obtain ⟨h2, -, hg2⟩ := (hgs i).2
    let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (w i)) :=
      (grdOneResHom (algebraMap k₁ F) O (w i) h1).toAlgebra
    exact grdOne2R5_genus_unique hg1 hg2
  have hsum : ∑ i, gs i ≤ ∑ W : V, gv W := by
    calc ∑ i, gs i = ∑ i, gv (j i) := Finset.sum_congr rfl fun i _ => (hgvj i).symm
      _ = ∑ t ∈ Finset.univ.image j, gv t := (Finset.sum_image (fun a _ b _ h => hj h)).symm
      _ ≤ ∑ t, gv t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun t _ _ => hgv0 t)
  linarith

end G
end PadicSections
