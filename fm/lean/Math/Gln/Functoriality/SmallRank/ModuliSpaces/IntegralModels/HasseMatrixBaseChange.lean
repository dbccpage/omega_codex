import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HasseInvariantIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.HodgeBundle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverLocalRing
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Markings
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HasseMatrixBaseChange
open FrobeniusIsogenyKernel HasseMatrixExistence
section bc
variable {T T₁ : Type} [CommRing T] [CommRing T₁] {g : ℕ}

theorem hasseMatrix_baseChange₂ {p : ℕ} (hp : p.Prime) (hp1 : (p : T₁) = 0) {ψ : T →+* T₁} {X : AbS T g} {X₁ : AbS T₁ g}
    {a : X₁.A ⟶ X.A} (hb : IsBC ψ X X₁ a) {e : X.Lie} {e₁ : X₁.Lie} {b : Module.Basis (Fin g) T e.V}
    {b₁ : Module.Basis (Fin g) T₁ e₁.V} (ht : IsTangentBaseChange ψ e e₁ a b b₁) {H : Matrix (Fin g) (Fin g) T}
    {H₁ : Matrix (Fin g) (Fin g) T₁} (h : IsHasseMatrix₃ p X e b H) (h₁ : IsHasseMatrix₃ p X₁ e₁ b₁ H₁) : H₁ = ψ.mapMatrix H := by
  obtain ⟨σ, X', gA, F, V, e', b', Dm, hσ, hB, hF, hV, hT, hD, hH⟩ := h
  obtain ⟨σ₁, X₁', gA₁, F₁, V₁, e₁', b₁', Dm₁, hσ₁, hB₁, hF₁, hV₁, hT₁, hD₁, hH₁⟩ := h₁
  have hFi₁ : IsIsog F₁ := frob_isog hp hp1 hσ₁ hB₁ hF₁
  have hcomm : ψ.comp σ = σ₁.comp ψ := RingHom.ext fun y => by simp [hσ, hσ₁, map_pow]
  have hc₂ : IsBC (ψ.comp σ) X X₁' (gA₁ ≫ a) := hcomm ▸ AbelianSchemeRigidity.IsBC.comp' hb hB₁
  have w : (gA₁ ≫ a) ≫ X.f = (X₁'.f ≫ spm ψ) ≫ spm σ := by
    have h0 := hc₂.pb.w
    rw [Cl.specMap_comp_eq₁₃] at h0
    rw [Category.assoc X₁'.f]; exact h0
  let g' := hB.pb.lift (gA₁ ≫ a) (X₁'.f ≫ spm ψ) w
  have hg1 : g' ≫ gA = gA₁ ≫ a := hB.pb.lift_fst _ _ _
  have hg2 : g' ≫ X'.f = X₁'.f ≫ spm ψ := hB.pb.lift_snd _ _ _
  have hg : IsBC ψ X' X₁' g' := AbelianSchemeRigidity.IsBC.cancel g' hB hc₂ hg1 hg2
  have hFs : Hom.m F₁ ≫ g' = a ≫ Hom.m F := by
    apply hB.pb.hom_ext
    · rw [Category.assoc, hg1, Category.assoc]
      apply Om.hom_ext_aff
      intro W _ x
      obtain ⟨ρ, hρ⟩ : ∃ ρ : T₁ →+* W, x ≫ X₁.f = spm ρ :=
        ⟨(Spec.preimage (x ≫ X₁.f)).hom, (Spec.map_preimage _).symm⟩
      have hpW : (p : W) = 0 := by rw [← map_natCast ρ, hp1, map_zero]
      let σW : W →+* W := powCharRingHom W p 1 hp hpW
      have hσW : ∀ y, σW y = y ^ p := fun y => by simp [σW, powCharRingHom_apply]
      have e1 := Om.frob_pt hF₁ ρ σW hσW x hρ
      have e2 := Om.frob_pt hF (ρ.comp ψ) σW hσW (x ≫ a) (by
        rw [Category.assoc, hb.pb.w, ← Category.assoc, hρ, Cl.specMap_comp_eq₁₃])
      calc x ≫ Hom.m F₁ ≫ gA₁ ≫ a = (x ≫ Hom.m F₁ ≫ gA₁) ≫ a := by simp only [Category.assoc]
        _ = spm σW ≫ x ≫ a := by rw [e1, Category.assoc]
        _ = x ≫ a ≫ Hom.m F ≫ gA := by rw [← e2]; simp only [Category.assoc]
    · rw [Category.assoc, hg2, ← Category.assoc, Hom.over, Category.assoc, Hom.over]
      exact hb.pb.w.symm
  obtain ⟨bH, hbH⟩ := bcHom_holds T T₁ ψ g g X' X₁' g' X X₁ a hg hb
  have hker : ∀ (A : Type) [CommRing A] [Algebra T₁ A] (x : X₁.P A), Hom.app F₁ _ x = 0 →
      Hom.app (p • Hom.id X₁) _ x = 0 := fun A _ _ x hx => by
    rw [← hV₁, Hom.comp_app, hx, map_zero]
  obtain ⟨χ, -, hχ⟩ := factor_holds T₁ g g g X₁ X₁' X₁ F₁ (p • Hom.id X₁) hFi₁ hker
  have e3 : Hom.comp (bH V) F₁ = p • Hom.id X₁ := by
    obtain ⟨bX, hbX⟩ := bcHom_holds T T₁ ψ g g X X₁ a X X₁ a hb hb
    have u1 : Hom.m (Hom.comp (bH V) F₁) ≫ a = a ≫ Hom.m (p • Hom.id X) := by
      rw [← hV, Hom.comp_m, Hom.comp_m, Category.assoc, (hbH V).1, ← Category.assoc, hFs, Category.assoc]
    rw [(hbX _).2 _ u1, ← (hbX _).2 _ (Om.nsmul_id_comp_baseChange hb p)]
  have hVs : Hom.m V₁ ≫ a = g' ≫ Hom.m V := by
    rw [hχ V₁ hV₁, ← hχ (bH V) e3]; exact (hbH V).1
  have tt : IsTangentBaseChange ψ e' e₁' g' b' b₁' := Om.tan_cancel hB hg hT (by rw [hg1, hcomm]; exact Om.tan_comp ht hT₁)
  have tD : IsTangentBaseChange ψ e e₁ a (fun j => Dm (b' j)) (fun j => Dm₁ (b₁' j)) :=
    Om.tangentBaseChange_iff_forall.2 fun j => Om.tan_D hVs hD hD₁ (Om.tangentBaseChange_iff_forall.1 tt j)
  have := Om.tan_lin hb tD ht (fun j l => H l j) hH
  refine mat_col b₁.linearIndependent fun j => (hH₁ j).symm.trans ((this j).trans ?_)
  rfl

theorem lie_id {X : AbS T g} (d : X.Lie) : Lie.IsDifferentialOf d d (Hom.id X) (LinearMap.id : d.V →ₗ[T] d.V) := by
  have := lie_nsmul d 1
  rwa [one_smul, one_smul] at this

theorem det_hasseMatrix_change_of_frame {ℓ : ℕ} (hp : ℓ.Prime) (hT : (ℓ : T) = 0) (hHI : HasseIsog) {X : AbS T g} {e : X.Lie}
    {b b' : Module.Basis (Fin g) T e.V} {m : Matrix (Fin g) (Fin g) T} (hm : ∀ j, b j = ∑ l, m j l • b' l)
    {M M' : Matrix (Fin g) (Fin g) T} (h : IsHasseMatrix₃ ℓ X e b M) (h' : IsHasseMatrix₃ ℓ X e b' M') :
    M.det = m.det ^ (ℓ - 1) * M'.det := by
  have := (hHI T g ℓ hp hT).2 X X e e b b' M M' m.transpose (Hom.id X) (Hom.id X) 1 LinearMap.id h h'
    (by rw [one_smul]; exact Hom.ext' (Category.id_comp _)) (fun h₁ => hp.one_lt.ne' (Nat.dvd_one.1 h₁))
    (lie_id e) hm
  rwa [Matrix.det_transpose] at this
end bc
section chart
open _root_.MiddleDegreeVanishing.SG.Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
  {B T T₁ : Type} [CommRing B] [CommRing T] [CommRing T₁] {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀}
  {ω : Coc S.X} {Z : SmallScheme₄} {b : Z ⟶ S.X}

theorem baseChange_of_nb [IsLocalRing T₁] {φ : T →+* T₁} {u : NaiveModuliObject₃ i T} {v : NaiveModuliObject₃ i T₁} {g : v.X.A ⟶ u.X.A}
    (h : Md.IsNaiveBaseChangeMorphism φ u v g) : u.IsNaiveObjectBaseChange₃ φ v g :=
  ⟨h.b.bc, h.ι, (Polarisation.locIsoOnBase_iff_nonempty_iso_of_isLocalRing _ _ _).1
    ((Cl.locIso_iff _ (Cl.invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).2 h.b.li), h.b.P, h.Q⟩

def chartOfHodgeFrames (o : HodgeBundleLieFrames₂ S ω) (a : ω.I) : Ch S (ω.aff a) :=
  Ch.mk (o.str a) (by
    have := S.pt_over (o.str a) (o.u a)
    rw [← o.hu a, Category.assoc] at this
    exact this) ⟨o.u a, o.d a, o.f a⟩ (o.hu a) ⟨(o.f a).linearIndependent, by rw [(o.f a).span_eq]; simp⟩

def frameBasis {V : Type} [AddCommGroup V] [Module T V] {n : ℕ} {f : Fin n → V} (h : Fr f (0 : Module.End T V) 0) :
    Module.Basis (Fin n) T V :=
  Module.Basis.mk h.1 (by rw [h.2]; simp)

theorem frameBasis_coe {V : Type} [AddCommGroup V] [Module T V] {n : ℕ} {f : Fin n → V}
    (h : Fr f (0 : Module.End T V) 0) : ⇑(frameBasis h) = f := Module.Basis.coe_mk _ _

def chartMap {a : ω.I} (hZ : IsAffineOpen (b ⁻¹ᵁ ω.U a)) : Γ(S.X, ω.U a) →+* Γ(Z, b ⁻¹ᵁ ω.U a) :=
  ev (hZ.fromSpec ≫ b) (ω.U a) (fun _ _ => (top_le_fromSpec hZ le_rfl) trivial)

theorem over_chart {a : ω.I} (hZ : IsAffineOpen (b ⁻¹ᵁ ω.U a)) (ψ : Γ(Z, b ⁻¹ᵁ ω.U a) →+* T) :
    spm (ψ.comp (chartMap hZ)) ≫ (ω.aff a).fromSpec = (spm ψ ≫ hZ.fromSpec) ≫ b := by
  rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, chartMap, ev_spec _ (ω.aff a), Category.assoc]

structure HasseData (ℓ : ℕ) (o : HodgeBundleLieFrames₂ S ω) (a : ω.I) (φ : Γ(S.X, ω.U a) →+* Γ(Z, b ⁻¹ᵁ ω.U a)) : Type 1 where
  v : NaiveModuliObject₃ i Γ(Z, b ⁻¹ᵁ ω.U a)
  e : v.X.Lie
  g : v.X.A ⟶ (chartOfHodgeFrames o a).C.u.X.A
  f : Module.Basis (Fin D.g) Γ(Z, b ⁻¹ᵁ ω.U a) e.V
  H : Matrix (Fin D.g) (Fin D.g) Γ(Z, b ⁻¹ᵁ ω.U a)
  fr : IsFr (chartOfHodgeFrames o a).C φ v e g f
  hm : IsHasseMatrix₃ ℓ v.X e f H

theorem hasseMatrix_eq_mapMatrix_of_frames {p : ℕ} (hp : p.Prime) (hp1 : (p : T₁) = 0) {C : LieVectorFamily₃ i B} {φ : B →+* T} {v : NaiveModuliObject₃ i T} {e : v.X.Lie}
    {g : v.X.A ⟶ C.u.X.A} {f : Module.Basis (Fin D.g) T e.V} (h : IsFr C φ v e g f)
    {H : Matrix (Fin D.g) (Fin D.g) T} (hH : IsHasseMatrix₃ p v.X e f H) {ψ : T →+* T₁} {v₂ : NaiveModuliObject₃ i T₁} {e₂ : v₂.X.Lie}
    {g₂ : v₂.X.A ⟶ C.u.X.A} {f₂ : Module.Basis (Fin D.g) T₁ e₂.V} (h₂ : IsFr C (ψ.comp φ) v₂ e₂ g₂ f₂)
    {H₂ : Matrix (Fin D.g) (Fin D.g) T₁} (hH₂ : IsHasseMatrix₃ p v₂.X e₂ f₂ H₂) : H₂ = ψ.mapMatrix H := by
  obtain ⟨G, hG, nG⟩ := exists_factor_nb_of_comp h.1 h₂.1 rfl
  exact hasseMatrix_baseChange₂ hp hp1 nG.b.bc (tan_cancel h.1.b.bc nG.b.bc h.2 (by rw [hG]; exact h₂.2)) hH hH₂

theorem det_hasseMatrix_chart_transition (ob : ObjectBaseChangeCompatibility) (hHI : HasseIsog) {ℓ : ℕ} (hp : ℓ.Prime) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames₂ S ω)
    (a a' : ω.I) {hZ : IsAffineOpen (b ⁻¹ᵁ ω.U a)} {hZ' : IsAffineOpen (b ⁻¹ᵁ ω.U a')} (d : HasseData ℓ o a (chartMap hZ))
    (d' : HasseData ℓ o a' (chartMap hZ')) [IsLocalRing T] (hT : (ℓ : T) = 0) (ψ : Γ(Z, b ⁻¹ᵁ ω.U a) →+* T)
    (ψ' : Γ(Z, b ⁻¹ᵁ ω.U a') →+* T) (hy : spm ψ ≫ hZ.fromSpec = spm ψ' ≫ hZ'.fromSpec)
    (h₀ : ⊤ ≤ (spm (ψ.comp (chartMap hZ)) ≫ (ω.aff a).fromSpec) ⁻¹ᵁ (ω.U a ⊓ ω.U a')) :
    ψ d.H.det = evalAt _ _ h₀ (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a')) ^ (ℓ - 1) * ψ' d'.H.det := by
  have x1 := over_chart hZ ψ
  have x2 := over_chart hZ' ψ'
  rw [← hy] at x2
  have hx := x1.trans x2.symm
  obtain ⟨v₂, e₂, g₂, b₂, hI, hBC⟩ := fr_ex ob (chartOfHodgeFrames o a).C (ψ.comp (chartMap hZ))
  obtain ⟨g₂', b₂', hI'⟩ := two_charts ob (chartOfHodgeFrames o a) (chartOfHodgeFrames o a') hx hI
  obtain ⟨m, hm, hdet⟩ := o.chg a a' T _ _ v₂ e₂ g₂ g₂' b₂ b₂' h₀ hBC (baseChange_of_nb hI'.1) hx hI.2 hI'.2
  have f1 := fr_of hs (chartOfHodgeFrames o a) hI
  have f2 := fr_of hs (chartOfHodgeFrames o a') hI'
  obtain ⟨H₂, hH₂⟩ := (hHI T D.g ℓ hp hT).1 v₂.X e₂ (frameBasis f1)
  obtain ⟨H₂', hH₂'⟩ := (hHI T D.g ℓ hp hT).1 v₂.X e₂ (frameBasis f2)
  have e1 := det_hasseMatrix_change_of_frame hp hT hHI (b := frameBasis f1) (b' := frameBasis f2) (m := m)
    (by rw [frameBasis_coe, frameBasis_coe]; exact hm) hH₂ hH₂'
  have e2 := hasseMatrix_eq_mapMatrix_of_frames hp hT d.fr d.hm (f₂ := frameBasis f1) (by rw [frameBasis_coe]; exact hI) hH₂
  have e3 := hasseMatrix_eq_mapMatrix_of_frames hp hT d'.fr d'.hm (f₂ := frameBasis f2) (by rw [frameBasis_coe]; exact hI') hH₂'
  rw [RingHom.map_det, RingHom.map_det, ← e2, ← e3, e1, hdet]
end chart
end HasseMatrixBaseChange
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HasseInvariantCharts
open HasseMatrixBaseChange _root_.MiddleDegreeVanishing.SG.Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {ω : Coc S.X}

theorem chart_data (ob : ObjectBaseChangeCompatibility) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames₂ S ω) (a : ω.I) {T : Type} [CommRing T]
    (φ : Γ(S.X, ω.U a) →+* T) : ∃ (v : NaiveModuliObject₃ i T) (e : v.X.Lie) (g : v.X.A ⟶ (o.u a).X.A)
      (b : Module.Basis (Fin D.g) T e.V), (o.u a).IsNaiveObjectBaseChange₃ φ v g ∧ IsTangentBaseChange φ (o.d a) e g (o.f a) b := by
  obtain ⟨v, e, g, b, hI, hBC⟩ := fr_ex ob (chartOfHodgeFrames o a).C φ
  have f1 := fr_of hs (chartOfHodgeFrames o a) hI
  exact ⟨v, e, g, frameBasis f1, hBC, by rw [frameBasis_coe]; exact hI.2⟩

theorem compat (ob : ObjectBaseChangeCompatibility) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames₂ S ω) {Y : SmallScheme₄} {p₁ p₂ : Y ⟶ S.X}
    {θ : ∀ a a', Γ(Y, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ} (hθ : ThetaDetU o p₁ p₂ θ) {ℓ : ℕ} {κ : Type} [Field κ]
    (hp : ℓ.Prime) (hκ : (ℓ : κ) = 0) {Z : SmallScheme₄} (h : Z ⟶ Sp κ) (b : Z ⟶ S.X) (s : ∀ a, Γ(Z, b ⁻¹ᵁ ω.U a))
    (hsv : ∀ (T : Type) [CommRing T] (z : Sp T ⟶ Z) (a : ω.I) (ha : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a))
        (φ : Γ(S.X, ω.U a) →+* T) (v : NaiveModuliObject₃ i T) (e : v.X.Lie) (gv : v.X.A ⟶ (o.u a).X.A)
        (bs : Module.Basis (Fin D.g) T e.V) (M : Matrix (Fin D.g) (Fin D.g) T), z ≫ b = spm φ ≫ (ω.aff a).fromSpec →
        (o.u a).IsNaiveObjectBaseChange₃ φ v gv → IsTangentBaseChange φ (o.d a) e gv (o.f a) bs → IsHasseMatrix₃ ℓ v.X e bs M → evalAt _ _ ha (s a) = M.det)
    (T : Type) [CommRing T] (y : Sp T ⟶ Y) (z₁ z₂ : Sp T ⟶ Z) (q₁ : z₁ ≫ b = y ≫ p₁) (q₂ : z₂ ≫ b = y ≫ p₂)
    (a a' : ω.I) (h₁ : ⊤ ≤ z₁ ⁻¹ᵁ (b ⁻¹ᵁ ω.U a)) (h₂ : ⊤ ≤ z₂ ⁻¹ᵁ (b ⁻¹ᵁ ω.U a'))
    (h₃ : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) :
    evalAt _ _ h₁ (s a) = evalAt _ _ h₃ (θ a a' : Γ(Y, _)) ^ (ℓ - 1) * evalAt _ _ h₂ (s a') := by
  have hT : (ℓ : T) = 0 := by
    obtain ⟨t, -⟩ : ∃ t : κ →+* T, z₁ ≫ h = spm t :=
      ⟨(Spec.preimage (z₁ ≫ h)).hom, (Spec.map_preimage _).symm⟩
    rw [← map_natCast t, hκ, map_zero]
  have k₁ : ⊤ ≤ (z₁ ≫ b) ⁻¹ᵁ ω.U a := h₁
  have k₂ : ⊤ ≤ (z₂ ≫ b) ⁻¹ᵁ ω.U a' := h₂
  have x₁ := ev_spec (z₁ ≫ b) (ω.aff a) k₁
  have x₂ := ev_spec (z₂ ≫ b) (ω.aff a') k₂
  obtain ⟨v₁, d₁, g₁, b₁, bc₁, tb₁⟩ := chart_data ob hs o a (ev (z₁ ≫ b) (ω.U a) k₁)
  obtain ⟨v₂, d₂, g₂, b₂, bc₂, tb₂⟩ := chart_data ob hs o a' (ev (z₂ ≫ b) (ω.U a') k₂)
  obtain ⟨φ, ψ, m, Dφ, N, -, hψ, hm, hD, hN, hθe⟩ := hθ T y a a' h₃ _ _ v₁ v₂ d₁ d₂ g₁ g₂ b₁ b₂
    (by rw [x₁, q₁]) (by rw [x₂, q₂]) bc₁ bc₂ tb₁ tb₂
  obtain ⟨M₁, hM₁⟩ := (hasse_invariant_isogeny T D.g ℓ hp hT).1 v₁.X d₁ b₁
  obtain ⟨M₂, hM₂⟩ := (hasse_invariant_isogeny T D.g ℓ hp hT).1 v₂.X d₂ b₂
  rw [hsv T z₁ a h₁ _ v₁ d₁ g₁ b₁ M₁ x₁.symm bc₁ tb₁ hM₁, hsv T z₂ a' h₂ _ v₂ d₂ g₂ b₂ M₂ x₂.symm bc₂ tb₂ hM₂, hθe]
  by_cases hl : ℓ ∣ m
  · obtain ⟨c, rfl⟩ := hl
    have h0 : IsUnit (0 : T) := by simpa [Nat.cast_mul, hT] using hm
    have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 h0)
    exact Subsingleton.elim _ _
  · exact (hasse_invariant_isogeny T D.g ℓ hp hT).2 v₁.X v₂.X d₁ d₂ b₁ b₂ M₁ M₂ N φ ψ m Dφ hM₁ hM₂ hψ hl hD hN
end HasseInvariantCharts
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace LevelQuotientFiniteness

theorem fin_of {G Δ : Type} [Group G] [Group Δ] (H : Subgroup G) [H.FiniteIndex] (π : G →* Δ)
    (hs : Function.Surjective π) (hk : ∀ a, π a = 1 ↔ a ∈ H) : Finite Δ := by
  have e : π.ker = H := Subgroup.ext fun a => by rw [MonoidHom.mem_ker, hk]
  have : π.ker.FiniteIndex := e ▸ inferInstance
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective π hs).toEquiv

theorem fin_lev (hLF : LevFin) {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} (h : i'.K ≤ i.K)
    {Δ : Type} [Group Δ] (π : i.K →* Δ) (hs : Function.Surjective π) (hk : ∀ a, π a = 1 ↔ a.1 ∈ i'.K) :
    Finite Δ :=
  haveI := hLF k D i i' h
  fin_of (i'.K.subgroupOf i.K) π hs fun a => by rw [hk, Subgroup.mem_subgroupOf]

end LevelQuotientFiniteness
open LevelQuotientFiniteness

theorem correspondence_exists_of_hecke_maps (hHR : HeckeR) (hGA : GalAct) (ob : ObjectBaseChangeCompatibility) (hTG : ThetaGlob) (hSu : HeckeMapSurjective) (hCR : HeckeCompR)
    (hLF : LevFin) : CorEx := by
  intro k _ _ D i i' i'' δ R _ _ _ s₀ S S' S'' ω o l hinj hok hok' hfullLevelValid hm hm' hm'' h1 h2 hn1 hn2 hd1 hd2 hMδ hsm hsm' hsm'' hord
  have c1 : ∀ a ∈ i'.K, (1 : D.G)⁻¹ * a * 1 ∈ i.K := fun a ha => by simpa using h1 ha
  have c3 : ∀ a ∈ i''.K, δ⁻¹⁻¹ * a * δ⁻¹ ∈ i'.K := fun a ha => by simpa using hd2 a ha
  have c4 : ∀ a ∈ i''.K, (1 : D.G)⁻¹ * a * 1 ∈ i.K := fun a ha => by simpa using h1 (h2 ha)
  have a1 : ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • (1 : D.G) • y ∈ D.Λ ∧ M • (1 : D.G)⁻¹ • y ∈ D.Λ :=
    ⟨1, Nat.one_pos, by simp, fun y hy => by simp [hy]⟩
  have ainv : ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ⁻¹ • y ∈ D.Λ ∧ M • δ⁻¹⁻¹ • y ∈ D.Λ := by
    obtain ⟨M, hM0, hMu, hMl⟩ := hMδ
    exact ⟨M, hM0, hMu, fun y hy => ⟨(hMl y hy).2, by simpa using (hMl y hy).1⟩⟩
  obtain ⟨p₁, f₁, fin₁, et₁, pt₁, -⟩ := hHR k D i i' 1 R s₀ S S' hinj hok hok' c1 (Or.inl inferInstance) hm hm' hsm hsm' a1
  obtain ⟨p₂, f₂, fin₂, et₂, pt₂, -⟩ := hHR k D i i' δ R s₀ S S' hinj hok hok' hd1 (Or.inl inferInstance) hm hm' hsm hsm' hMδ
  obtain ⟨q, fq, isFinite_q, etale_q₂, ptq, -⟩ := hHR k D i' i'' δ⁻¹ R s₀ S' S'' hinj hok' hfullLevelValid c3 (Or.inl inferInstance) hm' hm'' hsm' hsm'' ainv
  obtain ⟨c, fc, -, -, ptc, -⟩ := hHR k D i i'' 1 R s₀ S S'' hinj hok hfullLevelValid c4 (Or.inl inferInstance) hm hm'' hsm hsm'' a1
  have hp₁ : HeckePointDescription S S' 1 p₁ := ⟨f₁, pt₁⟩
  have hp₂ : HeckePointDescription S S' δ p₂ := ⟨f₂, pt₂⟩
  have hq : HeckePointDescription S' S'' δ⁻¹ q := ⟨fq, ptq⟩
  have hqc : q ≫ p₂ = c := hCR k D R s₀ i'' i' i S'' S' S δ⁻¹ δ 1 q p₂ c hinj hfullLevelValid hok' hok hq hp₂ ⟨fc, ptc⟩
    (by simp [one_mem])
  have surjective_fst₂ := hSu k D i i' 1 R s₀ S S' p₁ hinj hok hok' hm hm' c1 fin₁ et₁ hp₁
  have surjective_snd := hSu k D i i' δ R s₀ S S' p₂ hinj hok hok' hm hm' hd1 fin₂ et₂ hp₂
  have surjective_q₂ := hSu k D i' i'' δ⁻¹ R s₀ S' S'' q hinj hok' hfullLevelValid hm' hm'' c3 isFinite_q etale_q₂ hq
  obtain ⟨Δ, _, π, σ, πs, πk, gal, hσ⟩ := hGA k D i i' R s₀ S S' p₁ hinj hok hok' hm hm' hsm hsm' h1 hn1 hp₁
  obtain ⟨Γ', _, π', σ', πs', πk', gal', -⟩ := hGA k D i i'' R s₀ S S'' (q ≫ p₂) hinj hok hfullLevelValid hm hm'' hsm hsm''
    (h2.trans h1) hn2 (hqc ▸ ⟨fc, ptc⟩)
  have finΔ := fin_lev hLF h1 π πs πk
  have finΓ := fin_lev hLF (h2.trans h1) π' πs' πk'
  obtain ⟨θ, cL, cR, dU, rel⟩ := hTG k D i i' δ R s₀ S S' ω o p₁ p₂ hinj hok hok' hm hm' hsm hsm' h1 hd1 hp₁ hp₂ hMδ
  let Δ' : Subgroup Δ := (i.K.comap ((MulAut.conj δ⁻¹).toMonoidHom.comp i.K.subtype)).map π
  have inv₂ : ∀ d ∈ Δ', σ d ≫ p₂ = p₂ := by
    rintro _ ⟨a, ha, rfl⟩
    have ha' : δ⁻¹ * a.1 * δ ∈ i.K := by simpa using ha
    refine hCR k D R s₀ i' i' i S' S' S a.1⁻¹ δ δ (σ (π a)) p₂ p₂ hinj hok' hok' hok (hσ a) hp₂ hp₂ ?_
    simpa [mul_assoc] using i.K.inv_mem ha'
  let C : UniformisedCompactification.Cor l S.f ω :=
    { Y := S'.X, p₁ := p₁, p₂ := p₂, ov := by rw [f₂, f₁], fin₁ := fin₁, et₁ := et₁, fin₂ := fin₂, et₂ := et₂,
      surjective_fst₂ := surjective_fst₂, surjective_snd := surjective_snd, Δ := Δ, finΔ := finΔ, σ := σ, gal := gal, Δ' := Δ', inv₂ := inv₂,
      Y' := S''.X, q := q, isFinite_q := isFinite_q, etale_q₂ := etale_q₂, surjective_q₂ := surjective_q₂, Γ := Γ', finΓ := finΓ, σ' := σ', gal' := gal',
      ord := hord Γ' π' πs' πk', θ := θ, θ₁ := cL, θ₂ := cR }
  refine ⟨C, Iso.refl _, π, ?_, ?_, πs, πk, fun a => ?_, fun a ha => ⟨a, by simpa using ha, rfl⟩, ?_, rel, ?_⟩
  · show HeckePointDescription S S' 1 (𝟙 S'.X ≫ p₁); rw [Category.id_comp]; exact hp₁
  · show HeckePointDescription S S' δ (𝟙 S'.X ≫ p₂); rw [Category.id_comp]; exact hp₂
  · show HeckePointDescription S' S' (a.1⁻¹) (𝟙 S'.X ≫ σ (π a) ≫ 𝟙 S'.X); rw [Category.id_comp, Category.comp_id]; exact hσ a
  · intro T _ y a a' h φ₁ φ₂ v₁ v₂ e₁ e₂ g₁ g₂ b₁ b₂ x₁ x₂ u₁ u₂ t₁ t₂
    obtain ⟨φ, -, -, Dφ, N, k₁, -, -, k₄, k₅, k₆⟩ := dU T y a a' h φ₁ φ₂ v₁ v₂ e₁ e₂ g₁ g₂ b₁ b₂ x₁ x₂ u₁ u₂ t₁ t₂
    exact ⟨φ, Dφ, N, k₁, k₄, k₅, k₆⟩
  · intro ℓ κ _ _ ρ Z h b s hp hκ _ _ _ hsv T _ y z₁ z₂ q₁ q₂ _ a a' h₁ h₂ h₃
    exact HasseInvariantCharts.compat ob hok.2.2 o dU hp hκ h b s hsv T y z₁ z₂ q₁ q₂ a a' h₁ h₂ h₃
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
open _root_.MiddleDegreeVanishing.SG.Om HasseMatrixBaseChange

theorem hasseVal_of_hasseIsog₂ (hHI : HasseIsog) (ob : ObjectBaseChangeCompatibility) : HasseVal := by
  intro k _ _ D i R _ _ s₀ S ω o ℓ κ _ _ ρ Z h b hi hok hp hκ hpb
  haveI : IsAffineHom b := MorphismProperty.of_isPullback (P := @IsAffineHom) hpb.flip inferInstance
  haveI := sh_sep S
  haveI : S.X.IsSeparated := sep_of S.f
  have hZ : ∀ a, IsAffineOpen (b ⁻¹ᵁ ω.U a) := fun a => (ω.aff a).preimage b
  have hl : ∀ a, (ℓ : Γ(Z, b ⁻¹ᵁ ω.U a)) = 0 := fun a => by
    obtain ⟨t, -⟩ : ∃ t : κ →+* Γ(Z, b ⁻¹ᵁ ω.U a), (hZ a).fromSpec ≫ h = spm t :=
      ⟨(Spec.preimage ((hZ a).fromSpec ≫ h)).hom, (Spec.map_preimage _).symm⟩
    rw [← map_natCast t, hκ, map_zero]
  have hd : ∀ a, Nonempty (HasseData ℓ o a (chartMap (hZ a))) := fun a => by
    obtain ⟨v, e, g, f, hI, -⟩ := fr_ex ob (chartOfHodgeFrames o a).C (chartMap (hZ a))
    have f1 := fr_of hok.2.2 (chartOfHodgeFrames o a) hI
    obtain ⟨H, hH⟩ := (hHI _ D.g ℓ hp (hl a)).1 v.X e (frameBasis f1)
    exact ⟨⟨v, e, g, frameBasis f1, H, by rw [frameBasis_coe]; exact hI, hH⟩⟩
  let d : ∀ a, HasseData ℓ o a (chartMap (hZ a)) := fun a => (hd a).some
  refine ⟨fun a => (d a).H.det, ?_, ?_⟩
  · intro a a'
    have hUU := (ω.aff a).inf (ω.aff a')
    have hW := hUU.preimage b
    have q1 : b ⁻¹ᵁ (ω.U a ⊓ ω.U a') ≤ b ⁻¹ᵁ ω.U a := b.preimage_mono inf_le_left
    have q2 : b ⁻¹ᵁ (ω.U a ⊓ ω.U a') ≤ b ⁻¹ᵁ ω.U a' := b.preimage_mono inf_le_right
    refine PrimeSpectrum.toPiLocalization_injective _ (funext fun 𝔭 => ?_)
    let lam : Γ(Z, b ⁻¹ᵁ (ω.U a ⊓ ω.U a')) →+* Localization.AtPrime 𝔭.asIdeal := algebraMap _ _
    let ψ := lam.comp (res q1)
    let ψ' := lam.comp (res q2)
    have s1 : spm ψ ≫ (hZ a).fromSpec = spm lam ≫ hW.fromSpec := by
      rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, res_spec (hZ a) hW q1]
    have s2 : spm ψ' ≫ (hZ a').fromSpec = spm lam ≫ hW.fromSpec := by
      rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, res_spec (hZ a') hW q2]
    have x1 := over_chart (hZ a) ψ
    rw [s1, Category.assoc] at x1
    have h₀ : ⊤ ≤ (spm (ψ.comp (chartMap (hZ a))) ≫ (ω.aff a).fromSpec) ⁻¹ᵁ (ω.U a ⊓ ω.U a') := by
      rw [x1]
      exact fun y _ => top_le_fromSpec hW le_rfl (show (spm lam) y ∈ (⊤ : (Sp _).Opens) from trivial)
    have hT : (ℓ : Localization.AtPrime 𝔭.asIdeal) = 0 := by rw [← map_natCast ψ, hl a, map_zero]
    have key := det_hasseMatrix_chart_transition ob hHI hp hok.2.2 o a a' (d a) (d a') hT ψ ψ' (s1.trans s2.symm) h₀
    have ee : ev _ _ h₀ = lam.comp (b.app (ω.U a ⊓ ω.U a')).hom := ev_of hUU _ h₀ (by
      rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, x1]
      congr 1
      have := hUU.SpecMap_appLE_fromSpec b hW le_rfl
      rw [← Scheme.Hom.app_eq_appLE] at this
      exact this)
    have key' : lam (Z.presheaf.map (homOfLE q1).op (d a).H.det) =
        lam (b.app (ω.U a ⊓ ω.U a') (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a'))) ^ (ℓ - 1) *
          lam (Z.presheaf.map (homOfLE q2).op (d a').H.det) := by
      rw [← _root_.UnitaryShimuraModels.Om.ev_apply, ee] at key
      exact key
    have fin : lam (b.app (ω.U a ⊓ ω.U a') (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a')) ^ (ℓ - 1) *
        Z.presheaf.map (homOfLE q2).op (d a').H.det) =
        lam (b.app (ω.U a ⊓ ω.U a') (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a'))) ^ (ℓ - 1) *
          lam (Z.presheaf.map (homOfLE q2).op (d a').H.det) := by rw [map_mul, map_pow]
    exact key'.trans fin.symm
  · intro T _ z a ha φ v e gv bs M hz hBC hTan hM
    let ψ := ev z _ ha
    have x1 := over_chart (hZ a) ψ
    rw [show spm ψ ≫ (hZ a).fromSpec = z from ev_spec z (hZ a) ha, hz] at x1
    obtain rfl : ψ.comp (chartMap (hZ a)) = φ := ring_ext (ω.aff a) x1
    have hT : (ℓ : T) = 0 := by rw [← map_natCast ψ, hl a, map_zero]
    have e2 := hasseMatrix_eq_mapMatrix_of_frames hp hT (d a).fr (d a).hm (f₂ := bs) ⟨nb_of_baseChange₃ hBC, hTan⟩ hM
    rw [e2, ← RingHom.map_det]
    rfl
end MiddleDegreeVanishing.SG
end
end
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace TorsionCardOrdinaryPoint
open HasseMatrixBaseChange HasseInvariantCharts _root_.MiddleDegreeVanishing.SG.Om
theorem card_tors {κ : Type} [CommRing κ] {g : ℕ} {X Y : AbS κ g} (θ : Hom X Y) (hθ : IsIso (Hom.m θ)) (ℓ : ℕ)
    (T : Type) [CommRing T] [Algebra κ T] :
    Nat.card {x : X.P T // ℓ • x = 0} = Nat.card {y : Y.P T // ℓ • y = 0} := by
  have hb : Function.Bijective (Hom.app θ (spm (algebraMap κ T))) := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have h1 := congrArg Subtype.val h
      simp only [Hom.app_val] at h1
      exact Subtype.ext ((cancel_mono _).1 h1)
    · have hf : inv (Hom.m θ) ≫ X.f = Y.f := by
        rw [IsIso.inv_comp_eq, Hom.over]
      refine ⟨⟨y.1 ≫ inv (Hom.m θ), by rw [Category.assoc, hf]; exact y.2⟩, Subtype.ext ?_⟩
      simp only [Hom.app_val, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let e := AddEquiv.ofBijective (Hom.app θ (spm (algebraMap κ T))) hb
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    show ℓ • x = 0 ↔ ℓ • e x = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff])
theorem in_basicOpen {κ : Type} [Field κ] {X : SmallScheme₄} (x : Sp κ ⟶ X) {U : X.Opens} (φ : Γ(X, U))
    (h : ⊤ ≤ x ⁻¹ᵁ U) : ⊤ ≤ x ⁻¹ᵁ X.basicOpen φ ↔ evalAt x U h φ ≠ 0 := by
  have e1 := Scheme.basicOpen_appLE x ⊤ U h φ
  rw [top_inf_eq] at e1
  rw [← e1]
  have hs : evalAt x U h φ = (Scheme.ΓSpecIso (CommRingCat.of κ)).hom (x.appLE U ⊤ h φ) := rfl
  rw [hs]
  generalize x.appLE U ⊤ h φ = s
  constructor
  · intro h1 h0
    have : s = 0 := by
      have h2 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of κ)) s
      rw [h0, map_zero] at h2
      exact h2.symm
    rw [this, Scheme.basicOpen_zero] at h1
    exact h1 (Set.mem_univ (IsLocalRing.closedPoint κ))
  · intro h0
    have hu : IsUnit s := by
      have h2 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of κ)) s
      rw [← h2]
      exact (isUnit_iff_ne_zero.2 h0).map (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom
    rw [Scheme.basicOpen_of_isUnit _ hu]

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {ω : Coc S.X}
theorem ord_pt (ob : ObjectBaseChangeCompatibility) (hHO : HasseOrd) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames₂ S ω) {ℓ : ℕ} (hp : ℓ.Prime)
    {κ : Type} [Field κ] [IsAlgClosed κ] (hκ : (ℓ : κ) = 0) (ρ : R →+* κ) {Z : SmallScheme₄} (b : Z ⟶ S.X)
    (s : ∀ a, Γ(Z, b ⁻¹ᵁ ω.U a)) (hsec : ω.Sec b (ℓ - 1) s)
    (hsv : ∀ (T : Type) [CommRing T] (z : Sp T ⟶ Z) (a : ω.I) (ha : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a))
      (φ : Γ(S.X, ω.U a) →+* T) (v : NaiveModuliObject₃ i T) (e : v.X.Lie) (gv : v.X.A ⟶ (o.u a).X.A)
      (bs : Module.Basis (Fin D.g) T e.V) (M : Matrix (Fin D.g) (Fin D.g) T), z ≫ b = spm φ ≫ (ω.aff a).fromSpec →
      (o.u a).IsNaiveObjectBaseChange₃ φ v gv → IsTangentBaseChange φ (o.d a) e gv (o.f a) bs → IsHasseMatrix₃ ℓ v.X e bs M → evalAt _ _ ha (s a) = M.det)
    (z : Sp κ ⟶ Z) (v : NaiveModuliObject₃ i κ) (hv : z ≫ b ≫ S.c = S.pt ρ v) :
    (⊤ ≤ z ⁻¹ᵁ ω.nz b s ↔ Nat.card {x : v.X.P κ // ℓ • x = 0} = ℓ ^ D.g) := by
  have hmem : z.base (IsLocalRing.closedPoint κ) ∈ (⨆ a, b ⁻¹ᵁ ω.U a) := by
    rw [AmpleSpreading.cov_pre]; trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1 hmem
  have k₁ : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a) := fun y _ => by
    rw [Subsingleton.elim y (IsLocalRing.closedPoint κ)]; exact ha
  have k₁' : ⊤ ≤ (z ≫ b) ⁻¹ᵁ ω.U a := k₁
  have x₁ := ev_spec (z ≫ b) (ω.aff a) k₁'
  obtain ⟨v', e, g, bs, bc, tb⟩ := chart_data ob hs o a (ev (z ≫ b) (ω.U a) k₁')
  obtain ⟨M, hM⟩ := (hasse_invariant_isogeny κ D.g ℓ hp hκ).1 v'.X e bs
  have hev := hsv κ z a k₁ _ v' e g bs M x₁.symm bc tb hM
  have hord := hHO κ D.g ℓ v'.X e bs M hp hκ hM
  have hpt : S.pt ρ v = S.pt ((ev (z ≫ b) (ω.U a) k₁').comp (o.str a)) v' := by
    rw [← hv, S.pt_bc _ _ _ _ _ bc, ← o.hu a]
    have e2 := congrArg (· ≫ S.c) x₁
    simp only [Category.assoc] at e2
    exact e2.symm
  have hρ : ρ = (ev (z ≫ b) (ω.U a) k₁').comp (o.str a) := by
    have h1 := S.pt_over ρ v
    rw [hpt, S.pt_over] at h1
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1).symm
  rw [← hρ] at hpt
  obtain ⟨θ, hθ, -⟩ := (S.pt_iff ρ v' v).1 hpt.symm
  rw [← card_tors θ hθ ℓ κ, ← hord, ← hev, ← in_basicOpen z (s a) k₁]
  constructor
  · intro h y hy
    exact AmpleSpreading.le_basicOpen ω b hsec a ⟨k₁ hy, h hy⟩
  · intro h y hy
    exact le_iSup (fun a => Z.basicOpen (s a)) a (h hy)
end TorsionCardOrdinaryPoint
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HomBaseChangeLift
variable {T T' : Type} [CommRing T] [CommRing T'] {g g' g'' : ℕ}

theorem lift_ex {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) (φ : Hom X Y) :
    ∃ φ' : Hom X' Y', Hom.m φ' ≫ gY = gX ≫ Hom.m φ := by
  obtain ⟨b, hb⟩ := bcHom_holds T T' σ g g' X X' gX Y Y' gY hX hY
  exact ⟨b φ, (hb φ).1⟩

theorem lift_uniq {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g'} {Y' : AbS T' g'} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) {φ : Hom X Y} {a b : Hom X' Y'}
    (ha : Hom.m a ≫ gY = gX ≫ Hom.m φ) (hb : Hom.m b ≫ gY = gX ≫ Hom.m φ) : a = b := by
  obtain ⟨c, hc⟩ := bcHom_holds T T' σ g g' X X' gX Y Y' gY hX hY
  rw [(hc φ).2 a ha, (hc φ).2 b hb]

theorem lift_nsmul {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {gX : X'.A ⟶ X.A} (hX : IsBC σ X X' gX) (n : ℕ)
    {w : Hom X' X'} (h : Hom.m w ≫ gX = gX ≫ Hom.m (n • Hom.id X)) : w = n • Hom.id X' := by
  obtain ⟨c, hc⟩ := bcHom_holds T T' σ g g X X' gX X X' gX hX hX
  have e : c (Hom.id X) = Hom.id X' := ((hc _).2 (Hom.id X') (by
    show 𝟙 _ ≫ gX = gX ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])).symm
  rw [(hc _).2 w h, map_nsmul, e]

theorem lift_comp {X X' Y Y' Z Z' : SmallScheme₄} {a : X ⟶ Y} {a' : X' ⟶ Y'} {b : Y ⟶ Z} {b' : Y' ⟶ Z'} {gX : X' ⟶ X}
    {gY : Y' ⟶ Y} {gZ : Z' ⟶ Z} (h : a' ≫ gY = gX ≫ a) (h' : b' ≫ gZ = gY ≫ b) :
    (a' ≫ b') ≫ gZ = gX ≫ a ≫ b := by
  rw [Category.assoc, h', reassoc_of% h]

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D}

theorem lift_pack {σ : T →+* T'} {u : NaiveModuliObject₃ i' T} {u' : NaiveModuliObject₃ i' T'} {v : NaiveModuliObject₃ i T} {v' : NaiveModuliObject₃ i T'}
    {G : u'.X.A ⟶ u.X.A} {G' : v'.X.A ⟶ v.X.A} (hu : u.IsNaiveObjectBaseChange₃ σ u' G) (hv : v.IsNaiveObjectBaseChange₃ σ v' G') {φ : Hom u.X v.X}
    {ψ : Hom v.X u.X} {n : ℕ} (o₁ : IsOrderLinearHom u.ι v.ι φ) (o₂ : IsOrderLinearHom v.ι u.ι ψ) (e₁ : Hom.comp ψ φ = n • Hom.id _)
    (e₂ : Hom.comp φ ψ = n • Hom.id _) :
    ∃ (φ' : Hom u'.X v'.X) (ψ' : Hom v'.X u'.X), Hom.m φ' ≫ G' = G ≫ Hom.m φ ∧ Hom.m ψ' ≫ G = G' ≫ Hom.m ψ ∧
      IsOrderLinearHom u'.ι v'.ι φ' ∧ IsOrderLinearHom v'.ι u'.ι ψ' ∧ Hom.comp ψ' φ' = n • Hom.id _ ∧ Hom.comp φ' ψ' = n • Hom.id _ := by
  obtain ⟨φ', h₁⟩ := lift_ex hu.1 hv.1 φ
  obtain ⟨ψ', h₂⟩ := lift_ex hv.1 hu.1 ψ
  refine ⟨φ', ψ', h₁, h₂, fun b => ?_, fun b => ?_, lift_nsmul hu.1 n ?_, lift_nsmul hv.1 n ?_⟩
  · refine lift_uniq hu.1 hv.1 (φ := Hom.comp φ (End.h (u.ι b))) (lift_comp (hu.2.1 b) h₁) ?_
    rw [o₁ b]
    exact lift_comp h₁ (hv.2.1 b)
  · refine lift_uniq hv.1 hu.1 (φ := Hom.comp ψ (End.h (v.ι b))) (lift_comp (hv.2.1 b) h₂) ?_
    rw [o₂ b]
    exact lift_comp h₂ (hu.2.1 b)
  · rw [← e₁]
    exact lift_comp h₁ h₂
  · rw [← e₂]
    exact lift_comp h₂ h₁

theorem differential_matrix_baseChange₂ {σ : T →+* T'} {X : AbS T g} {X' : AbS T' g} {Y : AbS T g} {Y' : AbS T' g} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hY : IsBC σ Y Y' gY) {Φ : Hom X Y} {Φ' : Hom X' Y'} (h : Hom.m Φ' ≫ gY = gX ≫ Hom.m Φ)
    {e₁ : X.Lie} {e₂ : Y.Lie} {e₁' : X'.Lie} {e₂' : Y'.Lie} {b₁ b₂ : Fin g → _} {b₁' : Fin g → e₁'.V}
    {b₂' : Fin g → e₂'.V} {Dφ : e₁.V →ₗ[T] e₂.V} {N : Matrix (Fin g) (Fin g) T} (t₁ : IsTangentBaseChange σ e₁ e₁' gX b₁ b₁')
    (t₂ : IsTangentBaseChange σ e₂ e₂' gY b₂ b₂') (hD : Lie.IsDifferentialOf e₁ e₂ Φ Dφ) (hN : ∀ j, Dφ (b₁ j) = ∑ l, N l j • b₂ l) :
    ∃ Dφ' : e₁'.V →ₗ[T'] e₂'.V, Lie.IsDifferentialOf e₁' e₂' Φ' Dφ' ∧ ∀ j, Dφ' (b₁' j) = ∑ l, (N.map σ) l j • b₂' l := by
  obtain ⟨Dφ', hD', -⟩ := lieD_holds T' g g X' Y' e₁' e₂' Φ'
  refine ⟨Dφ', hD', ?_⟩
  have t₃ : IsTangentBaseChange σ e₂ e₂' gY (fun j => Dφ (b₁ j)) (fun j => Dφ' (b₁' j)) :=
    Om.tangentBaseChange_iff_forall.2 fun j => Om.tan_D h hD hD' (Om.tangentBaseChange_iff_forall.1 t₁ j)
  exact Om.tan_lin hY t₃ t₂ (fun j l => N l j) hN
end HomBaseChangeLift
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HomBaseChangeLift
open _root_.MiddleDegreeVanishing.SG.HasseInvariantCharts
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}

def IsogPtU (S : Sh i s₀) (S' : Sh i' s₀) (δ : D.G) (a : S'.X ⟶ S.X) (m n : ℕ) : Prop :=
  ∀ (T : Type) [CommRing T] (x : Sp T ⟶ S'.X) (s : R →+* T) (u : NaiveModuliObject₃ i' T) (u' : NaiveModuliObject₃ i T)
    (U : S'.X.Opens), IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u' →
    ∃ (φ : Hom u.X u'.X) (ψ : Hom u'.X u.X), IsOrderLinearHom u.ι u'.ι φ ∧ IsOrderLinearHom u'.ι u.ι ψ ∧ Hom.comp ψ φ = n • Hom.id _ ∧
      Hom.comp φ ψ = n • Hom.id _ ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : T →+* Ω) (v : NaiveModuliObject₃ i' Ω) (v' : NaiveModuliObject₃ i Ω)
        (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φΩ : Hom v.X v'.X) (p p' : InfiniteLevelPoint₃ D ((σ.comp s).comp s₀))
        (θ : Hom p.X v.X) (θ' : Hom p'.X v'.X), Function.Injective (σ.comp s) → u.IsNaiveObjectBaseChange₃ σ v g → u'.IsNaiveObjectBaseChange₃ σ v' g' →
        Hom.m φΩ ≫ g' = g ≫ Hom.m φ →
        Rel δ p p' → IsLevelImageBy i' p v θ → IsLevelImageBy i p' v' θ' →
        ∀ y, Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y))

def IntAway (D : Dat k) (R : Type) [CommRing R] (δ : D.G) : Prop :=
  ∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ

def HeckeMapAffineIsogeny : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (a : S'.X ⟶ S.X),
  Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → IsUnit (i.m : R) → IsUnit (i'.m : R) →
  Smooth S.f → Smooth S'.f → (∀ b ∈ i'.K, δ⁻¹ * b * δ ∈ i.K) → IntAway D R δ → HeckePointDescription S S' δ a →
  IsAffineHom a ∧ IsogCl S S' δ a

def ThetaLocU : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (ω : Coc S.X)
  (o : HodgeBundleLieFrames₂ S ω) (p₁ p₂ : S'.X ⟶ S.X), Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → IsUnit (i.m : R) →
  IsUnit (i'.m : R) → Smooth S.f → Smooth S'.f → i'.K ≤ i.K → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) → IntAway D R δ →
  HeckePointDescription S S' 1 p₁ → HeckePointDescription S S' δ p₂ →
  ∃ θ : ∀ a a', Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ,
    ThetaDetU o p₁ p₂ θ ∧ ThetaRel S' o (Iso.refl _) p₁ p₂ θ δ

def DetAt {S : Sh i s₀} {ω : Coc S.X} (o : HodgeBundleLieFrames₂ S ω) {Y : SmallScheme₄} (p₁ p₂ : Y ⟶ S.X) (a a' : ω.I)
    (θ : Γ(Y, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) : Prop :=
  ∀ (T : Type) [CommRing T] (y : Sp T ⟶ Y) (h : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a'))
    (φ₁ : Γ(S.X, ω.U a) →+* T) (φ₂ : Γ(S.X, ω.U a') →+* T) (v₁ v₂ : NaiveModuliObject₃ i T) (e₁ : v₁.X.Lie) (e₂ : v₂.X.Lie)
    (g₁ : v₁.X.A ⟶ (o.u a).X.A) (g₂ : v₂.X.A ⟶ (o.u a').X.A) (b₁ : Module.Basis (Fin D.g) T e₁.V)
    (b₂ : Module.Basis (Fin D.g) T e₂.V),
    y ≫ p₁ = spm φ₁ ≫ (ω.aff a).fromSpec → y ≫ p₂ = spm φ₂ ≫ (ω.aff a').fromSpec →
    (o.u a).IsNaiveObjectBaseChange₃ φ₁ v₁ g₁ → (o.u a').IsNaiveObjectBaseChange₃ φ₂ v₂ g₂ → IsTangentBaseChange φ₁ (o.d a) e₁ g₁ (o.f a) b₁ → IsTangentBaseChange φ₂ (o.d a') e₂ g₂ (o.f a') b₂ →
    ∃ (φ : Hom v₁.X v₂.X) (ψ : Hom v₂.X v₁.X) (m : ℕ) (Dφ : e₁.V →ₗ[T] e₂.V) (N : Matrix (Fin D.g) (Fin D.g) T),
      IsOrderLinearHom v₁.ι v₂.ι φ ∧ Hom.comp ψ φ = m • Hom.id _ ∧ IsUnit (m : T) ∧
      Lie.IsDifferentialOf e₁ e₂ φ Dφ ∧ (∀ j, Dφ (b₁ j) = ∑ l, N l j • b₂ l) ∧ evalAt _ _ h θ = N.det

def RelAt {S : Sh i s₀} (S' : Sh i' s₀) {ω : Coc S.X} (o : HodgeBundleLieFrames₂ S ω) (p₁ p₂ : S'.X ⟶ S.X) (δ : D.G) (m : ℕ) (a a' : ω.I)
    (θ : Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (y : Sp Ω ⟶ S'.X)
    (h : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) (φ₁ : Γ(S.X, ω.U a) →+* Ω) (φ₂ : Γ(S.X, ω.U a') →+* Ω)
    (v₁ v₂ : NaiveModuliObject₃ i Ω) (e₁ : v₁.X.Lie) (e₂ : v₂.X.Lie) (g₁ : v₁.X.A ⟶ (o.u a).X.A) (g₂ : v₂.X.A ⟶ (o.u a').X.A)
    (b₁ : Module.Basis (Fin D.g) Ω e₁.V) (b₂ : Module.Basis (Fin D.g) Ω e₂.V) (s : R →+* Ω) (p p' : InfiniteLevelPoint₃ D (s.comp s₀))
    (u' : NaiveModuliObject₃ i' Ω) (t₁ : Hom p.X v₁.X) (t₂ : Hom p'.X v₂.X),
    y ≫ p₁ = spm φ₁ ≫ (ω.aff a).fromSpec → y ≫ p₂ = spm φ₂ ≫ (ω.aff a').fromSpec →
    (o.u a).IsNaiveObjectBaseChange₃ φ₁ v₁ g₁ → (o.u a').IsNaiveObjectBaseChange₃ φ₂ v₂ g₂ → IsTangentBaseChange φ₁ (o.d a) e₁ g₁ (o.f a) b₁ → IsTangentBaseChange φ₂ (o.d a') e₂ g₂ (o.f a') b₂ →
    y ≫ p₁ ≫ S.f = spm s → Function.Injective s → IsImageAtLevel₃ i' p u' → y ≫ (Iso.refl S'.X).hom ≫ S'.c = S'.pt s u' → Rel δ p p' →
    IsLevelImageBy i p v₁ t₁ → IsLevelImageBy i p' v₂ t₂ →
    ∃ (φ : Hom v₁.X v₂.X) (Dφ : e₁.V →ₗ[Ω] e₂.V) (N : Matrix (Fin D.g) (Fin D.g) Ω),
      (∀ x, Hom.app φ _ (Hom.app t₁ _ (p.μ.η (δ • x))) = Hom.app t₂ _ (p'.μ.η (m • x))) ∧
      Lie.IsDifferentialOf e₁ e₂ φ Dφ ∧ (∀ j, Dφ (b₁ j) = ∑ l, N l j • b₂ l) ∧ evalAt _ _ h θ = N.det

section Down
variable {T T' : Type} [CommRing T] [CommRing T'] {B : Type} [CommRing B]

theorem exists_baseChange_tangent_cancel {r : B →+* T} {σ : T →+* T'} {u : NaiveModuliObject₃ i B} {v : NaiveModuliObject₃ i T} {w : NaiveModuliObject₃ i T'} {gv : v.X.A ⟶ u.X.A}
    {g : w.X.A ⟶ u.X.A} (h1 : u.IsNaiveObjectBaseChange₃ r v gv) (h2 : u.IsNaiveObjectBaseChange₃ (σ.comp r) w g) {d : u.X.Lie} {e : v.X.Lie} {e' : w.X.Lie}
    {I : Type} {f : I → d.V} {b : I → e.V} {b' : I → e'.V} (t1 : IsTangentBaseChange r d e gv f b)
    (t2 : IsTangentBaseChange (σ.comp r) d e' g f b') : ∃ G : w.X.A ⟶ v.X.A, v.IsNaiveObjectBaseChange₃ σ w G ∧ IsTangentBaseChange σ e e' G b b' := by
  have sp : spm (σ.comp r) = spm σ ≫ spm r := Cl.specMap_comp_eq₁₃ r σ
  have w0 : g ≫ u.X.f = (w.X.f ≫ spm σ) ≫ spm r := by rw [h2.1.pb.w, sp, Category.assoc]
  let G := h1.1.pb.lift g (w.X.f ≫ spm σ) w0
  have hg : G ≫ gv = g := h1.1.pb.lift_fst _ _ _
  have hf : G ≫ v.X.f = w.X.f ≫ spm σ := h1.1.pb.lift_snd _ _ _
  obtain ⟨e1⟩ := h1.2.2.1
  obtain ⟨e2⟩ := h2.2.2.1
  have hb : v.IsNaiveObjectBaseChange₃ σ w G := ⟨IsBC.cancel h1.1 (by rw [hg]; exact h2.1) hf, fun b => by
      apply h1.1.pb.hom_ext
      · rw [Category.assoc, hg, Category.assoc, h1.2.1 b, ← Category.assoc, hg]; exact h2.2.1 b
      · rw [Category.assoc, hf, ← Category.assoc, Hom.over, Category.assoc, Hom.over, hf],
    ⟨(Scheme.Modules.pullback G).mapIso e1.symm ≪≫ (Scheme.Modules.pullbackComp G gv).app _ ≪≫
      (Scheme.Modules.pullbackCongr hg).app _ ≪≫ e2⟩,
    fun j => Adm.pt_lift h1 hg hf (w.u.P j) (v.u.P j) (u.u.P j) (h2.2.2.2.1 j) (h1.2.2.2.1 j),
    fun r => Adm.pt_lift h1 hg hf (w.Q r) (v.Q r) (u.Q r) (h2.2.2.2.2 r) (h1.2.2.2.2 r)⟩
  exact ⟨G, hb, Om.tan_cancel h1.1 hb.1 t1 (by rw [hg]; exact t2)⟩
end Down

theorem exists_isLevelImageBy_of_iso₃ {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint₃ D s} {u u' : NaiveModuliObject₃ i Ω} {θ : Hom p.X u.X} (h : IsLevelImageBy i p u θ)
    (e : u.Iso u') : ∃ θ', IsLevelImageBy i p u' θ' := by
  obtain ⟨ι, hι, l, q, a1, a2⟩ := e
  obtain ⟨hθ, hl, hp, h1, h2⟩ := h
  have hL : Inv u.u.pol := u.u.pol_isInvertible
  have hL' : Inv u'.u.pol := u'.u.pol_isInvertible
  refine ⟨Hom.comp ι θ, by simp only [Hom.comp_m]; infer_instance, HeckeRelationCalculus.oLinear_comp hl l,
    (_root_.UnitaryShimuraModels.Lvc.lIso_pb_iff_pbc_cl_eq hL' (Cl.invertible_tensorPower p.inv _)).2 ?_, fun j => ?_, fun j => ?_⟩
  · rw [Hom.comp_m, ← (_root_.UnitaryShimuraModels.Lvc.lIso_pb_iff_pbc_cl_eq hL (Cl.invertible_tensorPower p.inv _)).1 hp, ← (_root_.UnitaryShimuraModels.Lvc.lIso_pb_iff_pbc_cl_eq hL' hL).1 q, Cl.picPullback_comp]
  · rw [Hom.comp_m, ← Category.assoc, h1]; exact (Category.assoc _ _ _).trans (congrArg _ (a1 j))
  · rw [Hom.comp_m, ← Category.assoc, h2]; exact (Category.assoc _ _ _).trans (congrArg _ (a2 j))

theorem sandwich {T : Type} [CommRing T] {g : ℕ} {X Y Z : AbS T g} {φA : Hom Z X} {ψA : Hom X Z} {φB : Hom Z Y}
    {ψB : Hom Y Z} {n₁ n₂ : ℕ} (hA : Hom.comp φA ψA = n₁ • Hom.id _) (hB : Hom.comp ψB φB = n₂ • Hom.id _) :
    Hom.comp (Hom.comp φA ψB) (Hom.comp φB ψA) = (n₂ * n₁) • Hom.id _ := by
  have e : Hom.comp (Hom.comp φA ψB) (Hom.comp φB ψA) = Hom.comp φA (Hom.comp (Hom.comp ψB φB) ψA) := Hom.ext' (by
    simp only [Hom.comp_m, Category.assoc])
  rw [e, hB, LevelGroupActionPolarization.comp_nsmul_left, LevelGroupActionPolarization.id_comp, LevelGroupActionPolarization.comp_nsmul_right, hA, mul_smul]
end HomBaseChangeLift
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HomBaseChangeLift
open _root_.MiddleDegreeVanishing.SG.HasseInvariantCharts
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {S' : Sh i' s₀} {ω : Coc S.X} {T : Type} [CommRing T]

theorem over_of (o : HodgeBundleLieFrames₂ S ω) (a : ω.I) {r : Γ(S.X, ω.U a) →+* T} {x : Sp T ⟶ S.X}
    (h : spm r ≫ (ω.aff a).fromSpec = x) : x ≫ S.f = spm (r.comp (o.str a)) := by
  have e : (ω.aff a).fromSpec ≫ S.f = spm (o.str a) := by
    show _ ≫ S.c ≫ S.π = _
    rw [← Category.assoc, o.hu, S.pt_over]
  rw [← h, Category.assoc, e]
  exact (Cl.specMap_comp_eq₁₃ _ _).symm

theorem pt_of (o : HodgeBundleLieFrames₂ S ω) (a : ω.I) {r : Γ(S.X, ω.U a) →+* T} {x : Sp T ⟶ S.X} {v : NaiveModuliObject₃ i T}
    {g : v.X.A ⟶ (o.u a).X.A} (h : spm r ≫ (ω.aff a).fromSpec = x) (B : (o.u a).IsNaiveObjectBaseChange₃ r v g) :
    x ≫ S.c = S.pt (r.comp (o.str a)) v := by
  rw [S.pt_bc (o.str a) r (o.u a) v g B, ← o.hu, ← h, Category.assoc]

theorem fac {X Y : SmallScheme₄} {U : X.Opens} (hU : IsAffineOpen U) {B : Type} [CommRing B] {ι : Sp B ⟶ Y} {p : Y ⟶ X}
    {y : Sp T ⟶ Y} {σ : B →+* T} {r : Γ(X, U) →+* B} {φ : Γ(X, U) →+* T} (hσ : spm σ ≫ ι = y)
    (e : spm r ≫ hU.fromSpec = ι ≫ p) (hy : y ≫ p = spm φ ≫ hU.fromSpec) : σ.comp r = φ :=
  Om.ring_ext hU (by rw [Cl.specMap_comp_eq₁₃ r σ, Category.assoc, e, ← Category.assoc, hσ, hy])

theorem loc (ob : ObjectBaseChangeCompatibility) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames₂ S ω) {p₁ p₂ : S'.X ⟶ S.X} (f₁ : p₁ ≫ S.f = S'.f)
    (f₂ : p₂ ≫ S.f = S'.f) {δ : D.G} {m₁ n₁ m₂ n₂ : ℕ} (hm : 0 < m₁) (hd : m₁ ∣ n₁) (u₁ : IsUnit (n₁ : R))
    (u₂ : IsUnit (n₂ : R)) (c₁ : IsogPtU S S' 1 p₁ m₁ n₁) (c₂ : IsogPtU S S' δ p₂ m₂ n₂) (a a' : ω.I)
    (hV : IsAffineOpen (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) :
    ∃ θ : Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ, DetAt o p₁ p₂ a a' (θ : Γ(S'.X, _)) ∧
      RelAt S' o p₁ p₂ δ (n₁ / m₁ * m₂) a a' (θ : Γ(S'.X, _)) := by
  have tV : ⊤ ≤ hV.fromSpec ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a') := by
    rw [hV.fromSpec_preimage_self]
  have l₁ : ⊤ ≤ (hV.fromSpec ≫ p₁) ⁻¹ᵁ ω.U a := Om.top_le_fromSpec hV inf_le_left
  have l₂ : ⊤ ≤ (hV.fromSpec ≫ p₂) ⁻¹ᵁ ω.U a' := Om.top_le_fromSpec hV inf_le_right
  obtain ⟨r₁, e₁⟩ : ∃ r : Γ(S.X, ω.U a) →+* Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a'),
    spm r ≫ (ω.aff a).fromSpec = hV.fromSpec ≫ p₁ := ⟨_, Om.ev_spec _ (ω.aff a) l₁⟩
  obtain ⟨r₂, e₂⟩ : ∃ r : Γ(S.X, ω.U a') →+* Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a'),
    spm r ≫ (ω.aff a').fromSpec = hV.fromSpec ≫ p₂ := ⟨_, Om.ev_spec _ (ω.aff a') l₂⟩
  obtain ⟨z, hz⟩ : ∃ z, z = r₁.comp (o.str a) := ⟨_, rfl⟩
  have hz₂ : r₂.comp (o.str a') = z := SpecialisationMapLemmas.eq_of_specMap_eq₃ (by
    rw [hz, ← over_of o a' e₂, ← over_of o a e₁, Category.assoc, Category.assoc, f₁, f₂])
  obtain ⟨v₁, d₁, g₁, b₁, B₁, t₁⟩ := chart_data ob hs o a r₁
  obtain ⟨v₂, d₂, g₂, b₂, B₂, t₂⟩ := chart_data ob hs o a' r₂
  have q₁ := pt_of o a e₁ B₁
  have q₂ := pt_of o a' e₂ B₂
  rw [← hz] at q₁
  rw [hz₂] at q₂
  rw [Category.assoc] at q₁ q₂
  obtain ⟨u, hu⟩ := S'.pt_surj z (hV.fromSpec ≫ S'.c) (by
    have := over_of o a e₁
    rw [← hz, Category.assoc, f₁] at this
    rw [Category.assoc]; exact this)
  obtain ⟨φA, ψA, oA, oA', eA, eA', FA⟩ := c₁ _ hV.fromSpec z u v₁ _ hV tV hu.symm q₁
  obtain ⟨φB, ψB, oB, oB', eB, eB', FB⟩ := c₂ _ hV.fromSpec z u v₂ _ hV tV hu.symm q₂
  have O₁ : IsOrderLinearHom v₁.ι v₂.ι (Hom.comp φB ψA) := HeckeRelationCalculus.oLinear_comp oA' oB
  have O₂ : IsOrderLinearHom v₂.ι v₁.ι (Hom.comp φA ψB) := HeckeRelationCalculus.oLinear_comp oB' oA
  have E₁ : Hom.comp (Hom.comp φA ψB) (Hom.comp φB ψA) = (n₂ * n₁) • Hom.id _ := sandwich eA' eB
  have E₂ : Hom.comp (Hom.comp φB ψA) (Hom.comp φA ψB) = (n₂ * n₁) • Hom.id _ := by
    rw [mul_comm]; exact sandwich eB' eA
  obtain ⟨Dφ, hD, -⟩ := lieD_holds _ _ _ v₁.X v₂.X d₁ d₂ (Hom.comp φB ψA)
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin D.g) (Fin D.g) _, ∀ j, Dφ (b₁ j) = ∑ l, N l j • b₂ l :=
    ⟨Matrix.of fun l j => b₂.repr (Dφ (b₁ j)) l, fun j => (b₂.sum_repr _).symm⟩
  have un : IsUnit ((n₂ * n₁ : ℕ) : Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) := by
    have := (u₂.mul u₁).map z
    simpa using this
  have hU : IsUnit N.det := HasseMatrixExistence.det_unit un E₁ hD hN
  refine ⟨hU.unit, ?_, ?_⟩
  · intro T _ y h φ₁ φ₂ w₁ w₂ x₁ x₂ G₁ G₂ c₁' c₂' y₁ y₂ B₁' B₂' T₁ T₂
    have hσ := Om.ev_spec y hV h
    obtain rfl := fac (ω.aff a) hσ e₁ y₁
    obtain rfl := fac (ω.aff a') hσ e₂ y₂
    obtain ⟨H₁, C₁, τ₁⟩ := exists_baseChange_tangent_cancel B₁ B₁' t₁ T₁
    obtain ⟨H₂, C₂, τ₂⟩ := exists_baseChange_tangent_cancel B₂ B₂' t₂ T₂
    obtain ⟨Φ, Ψ, lΦ, -, oΦ, -, eΦ, -⟩ := lift_pack C₁ C₂ O₁ O₂ E₁ E₂
    obtain ⟨D', hD', hN'⟩ := differential_matrix_baseChange₂ C₂.1 lΦ τ₁ τ₂ hD hN
    refine ⟨Φ, Ψ, n₂ * n₁, D', N.map (Om.ev y _ h), oΦ, eΦ, ?_, hD', hN', ?_⟩
    · have := un.map (Om.ev y _ h)
      simpa using this
    · show Om.ev y _ h (hU.unit : Γ(S'.X, _)) = _
      rw [IsUnit.unit_spec]
      exact RingHom.map_det _ N
  · intro Ω _ _ _ y h φ₁ φ₂ w₁ w₂ x₁ x₂ G₁ G₂ c₁' c₂' s p p' u' t₁' t₂' y₁ y₂ B₁' B₂' T₁ T₂ ys hj hLv hcu hRel L₁ L₂
    have hσ := Om.ev_spec y hV h
    obtain rfl := fac (ω.aff a) hσ e₁ y₁
    obtain rfl := fac (ω.aff a') hσ e₂ y₂
    obtain ⟨H₁, C₁, τ₁⟩ := exists_baseChange_tangent_cancel B₁ B₁' t₁ T₁
    obtain ⟨H₂, C₂, τ₂⟩ := exists_baseChange_tangent_cancel B₂ B₂' t₂ T₂
    have sv : (Om.ev y _ h).comp z = s := SpecialisationMapLemmas.eq_of_specMap_eq₃ (by
      rw [← ys, hz, ← RingHom.comp_assoc]
      exact (over_of o a (by rw [← y₁])).symm)
    subst sv
    obtain ⟨w, Gw, Cw⟩ := (ob k D _ Ω (Om.ev y _ h)).1 i' u
    have hw : S'.pt ((Om.ev y _ h).comp z) u' = S'.pt ((Om.ev y _ h).comp z) w := by
      rw [S'.pt_bc z _ u w Gw Cw, hu, ← hcu]
      simp only [Iso.refl_hom, Category.id_comp]
      rw [← Category.assoc, hσ]
    obtain ⟨θ₀, hθ₀⟩ := hLv
    obtain ⟨θw, Lw⟩ := exists_isLevelImageBy_of_iso₃ (θ := θ₀) hθ₀ ((S'.pt_iff _ u' w).1 hw)
    obtain ⟨αφ, αψ, lA, lA', -, -, eα, -⟩ := lift_pack Cw C₁ oA oA' eA eA'
    obtain ⟨βφ, -, lB, -, -, -, -, -⟩ := lift_pack Cw C₂ oB oB' eB eB'
    have FA' := FA Ω (Om.ev y _ h) w w₁ Gw H₁ αφ p p θw t₁' hj Cw C₁ lA (HeckeRelationCalculus.rel_refl p) Lw L₁
    have FB' := FB Ω (Om.ev y _ h) w w₂ Gw H₂ βφ p p' θw t₂' hj Cw C₂ lB hRel Lw L₂
    have lΦ : Hom.m (Hom.comp βφ αψ) ≫ H₂ = H₁ ≫ Hom.m (Hom.comp φB ψA) := lift_comp lA' lB
    obtain ⟨D', hD', hN'⟩ := differential_matrix_baseChange₂ C₂.1 lΦ τ₁ τ₂ hD hN
    refine ⟨Hom.comp βφ αψ, D', N.map (Om.ev y _ h), fun x => ?_, hD', hN', ?_⟩
    · obtain ⟨c, hc⟩ := hd
      have cd : n₁ / m₁ = c := by rw [hc]; exact Nat.mul_div_cancel_left _ hm
      obtain ⟨v, hv⟩ : ∃ v : D.V, m₁ • v = δ • x := ⟨(m₁ : ℚ)⁻¹ • δ • x, by
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]⟩
      have A := FA' v
      rw [one_smul, hv] at A
      have C : n₁ • v = c • δ • x := by rw [hc, mul_comm, mul_smul, hv]
      have E : n₁ • Hom.app θw _ (p.μ.η v) = c • Hom.app θw _ (p.μ.η (δ • x)) := by
        rw [← map_nsmul, ← map_nsmul, C, map_nsmul, map_nsmul]
      rw [Hom.comp_app, ← A, ← Hom.comp_app αψ, eα, Hom.app_nsmul_id, E, map_nsmul, FB' x, cd, mul_smul]
      simp only [map_nsmul]
    · show Om.ev y _ h (hU.unit : Γ(S'.X, _)) = _
      rw [IsUnit.unit_spec]
      exact RingHom.map_det _ N
end HomBaseChangeLift
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HomBaseChangeLift
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}

theorem aff_inf (S : Sh i s₀) {U V : S.X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsAffineOpen (U ⊓ V) := by
  have q : IsFiniteOverQuasiProjective S.f := by
    obtain ⟨m, M, h, j, hh, hj, hq, e⟩ := S.qp
    have := S.cl
    exact ⟨m, M, S.c ≫ h, j, inferInstance, hj, hq, by rw [Category.assoc, e]⟩
  have := (HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj q).2
  have e : terminal.from S.X = S.f ≫ terminal.from _ := terminal.hom_ext _ _
  have : IsSeparated (terminal.from S.X) := by rw [e]; infer_instance
  exact hU.inf hV
end HomBaseChangeLift
open HomBaseChangeLift in
theorem thetaLocU_of_heckeMapAffineIsogeny (ob : ObjectBaseChangeCompatibility) (hI : HeckeMapAffineIsogeny) : ThetaLocU := by
  intro k _ _ D i i' δ R _ _ _ s₀ S S' ω o p₁ p₂ hs hi hi' hm hm' sm sm' hK hK' hA h₁ h₂
  obtain ⟨a₁, m₁, n₁, hm₁, hn₁, hd, u₁, c₁⟩ := hI k D i i' 1 R s₀ S S' p₁ hs hi hi' hm hm' sm sm' (fun b hb => by simpa using hK hb)
    ⟨1, one_pos, by simp, fun y hy => by simpa using hy⟩ h₁
  obtain ⟨a₂, m₂, n₂, hm₂, -, -, u₂, c₂⟩ := hI k D i i' δ R s₀ S S' p₂ hs hi hi' hm hm' sm sm' hK' hA h₂
  choose θ e₁ e₂ using fun a a' => loc ob hi.2.2 o h₁.1 h₂.1 hm₁ hd u₁ u₂ c₁ c₂ a a'
    (aff_inf S' ((ω.aff a).preimage p₁) ((ω.aff a').preimage p₂))
  refine ⟨θ, fun T _ y a a' => e₁ a a' T y, n₁ / m₁ * m₂, ?_, fun Ω _ _ _ y a a' => e₂ a a' Ω y⟩
  exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hn₁ hd) hm₁) hm₂
end MiddleDegreeVanishing.SG
end
end
