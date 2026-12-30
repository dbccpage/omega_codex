import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.IntegralityLocalisation
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
def HartogsDepthOfQuasiAffineRing : Prop := ∀ (Z : SmallScheme₂) [IsQuasiCompactSeparated Z] (U : Z.Opens) (G : Finset Γ(Z, U)), (∀ g ∈ G, IsAffineOpen (Z.basicOpen g)) →
    (⨆ g ∈ G, Z.basicOpen g) = U → (∀ y, (∀ x ∈ Ideal.span (G : Set Γ(Z, U)), x * y = 0) → y = 0) ∧
    ∀ a ∈ Ideal.span (G : Set Γ(Z, U)), IsSMulRegular Γ(Z, U) a →
      ∀ y, (∀ x ∈ Ideal.span (G : Set Γ(Z, U)), a ∣ x * y) → a ∣ y
def HartogsExtension : Prop := ∀ (Z : SmallScheme₂) [IsQuasiCompactSeparated Z] (U : Z.Opens) (B : Type) [CommRing B] (m : B →+* Γ(Z, U)) (G : Finset B)
    (a₁ a₂ : B), IsCompact (U : Set Z) → (⨆ g ∈ G, Z.basicOpen (m g)) = U →
    (∀ g ∈ G, letI := ((Z.presheaf.map (homOfLE (Z.basicOpen_le (m g))).op).hom.comp m).toAlgebra
      IsLocalization.Away g Γ(Z, Z.basicOpen (m g))) →
    a₁ ∈ Ideal.span (G : Set B) → a₂ ∈ Ideal.span (G : Set B) → IsSMulRegular B a₁ →
    IsSMulRegular (B ⧸ Ideal.span {a₁}) a₂ → Function.Bijective m
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.IntegralSectionsRestriction
variable {Y Z : SmallScheme₂}

abbrev restrictionRingHom₃ {U V : Y.Opens} (h : V ≤ U) : Γ(Y, U) →+* Γ(Y, V) := (Y.presheaf.map (homOfLE h).op).hom

theorem loc_res {W V : Y.Opens} (hc : IsCompact (W : Set Y)) (hq : IsQuasiSeparated (W : Set Y)) (b : Γ(Y, W))
    (e : Y.basicOpen b = V) (m : V ≤ W) :
    letI := (restrictionRingHom₃ m).toAlgebra
    IsLocalization.Away b Γ(Y, V) := by
  subst e
  exact isLocalization_basicOpen_of_qcqs hc hq b

theorem unit_res {W V : Y.Opens} (b : Γ(Y, W)) (e : Y.basicOpen b = V) (m : V ≤ W) : IsUnit (restrictionRingHom₃ m b) := by
  subst e
  exact RingedSpace.isUnit_res_basicOpen Y.toRingedSpace b

theorem res_appLE (f : Y ⟶ Z) {U : Z.Opens} {V W : Y.Opens} (e : V ≤ f ⁻¹ᵁ U) (l : W ≤ V) :
    (restrictionRingHom₃ l).comp (f.appLE U V e).hom = (f.appLE U W (l.trans e)).hom :=
  congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_map f e (homOfLE l).op)

theorem appLE_eq {f f' : Y ⟶ Z} (h : f = f') {U : Z.Opens} {V : Y.Opens} (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ f' ⁻¹ᵁ U) :
    f.appLE U V e = f'.appLE U V e' := by
  subst h; rfl

theorem appLE_one {f : Y ⟶ Y} (h : f = 𝟙 Y) {V : Y.Opens} (e : V ≤ f ⁻¹ᵁ V) :
    (f.appLE V V e).hom = RingHom.id _ := by
  subst h
  change (Scheme.Hom.appLE (𝟙 Y) V (𝟙 Y ⁻¹ᵁ V) le_rfl).hom = _
  rw [Scheme.Hom.appLE_eq_app]
  simp
  rfl

theorem appLE_mul {f g k : Y ⟶ Y} (h : k = g ≫ f) {V : Y.Opens} (e : V ≤ k ⁻¹ᵁ V) (ef : V ≤ f ⁻¹ᵁ V)
    (eg : V ≤ g ⁻¹ᵁ V) : (k.appLE V V e).hom = (g.appLE V V eg).hom.comp (f.appLE V V ef).hom := by
  subst h
  rw [← Scheme.Hom.appLE_comp_appLE g f V V V ef eg]
  rfl

section act
variable {Δ : Type}

def actV (σ : Δ → (Y ⟶ Y)) (V : Y.Opens) (δ : Δ) : Γ(Y, V) →+* Γ(Y, V) :=
  open Classical in if e : V ≤ σ δ ⁻¹ᵁ V then ((σ δ).appLE _ _ e).hom else RingHom.id _

theorem actionOnPreimageSections_eq (q : Y ⟶ Z) (U : Z.Opens) (σ : Δ → (Y ⟶ Y)) : actionOnPreimageSections q U σ = actV σ (q ⁻¹ᵁ U) := rfl

theorem actionOnOpen_eq_of_le {σ : Δ → (Y ⟶ Y)} {V : Y.Opens} {δ : Δ} (e : V ≤ σ δ ⁻¹ᵁ V) :
    actV σ V δ = ((σ δ).appLE _ _ e).hom := dif_pos e

theorem isAct_actionOnOpen₂ [Group Δ] (σ : Δ → (Y ⟶ Y)) (V : Y.Opens) (H : Subgroup Δ) (one : σ 1 = 𝟙 Y)
    (mul : ∀ δ δ', σ (δ * δ') = σ δ' ≫ σ δ) (st : ∀ δ ∈ H, V ≤ σ δ ⁻¹ᵁ V) : IsAct H (actV σ V) where
  one := by
    rw [actionOnOpen_eq_of_le (st 1 H.one_mem)]
    exact appLE_one one _
  mul := fun δ hδ δ' hδ' => by
    rw [actionOnOpen_eq_of_le (st _ (H.mul_mem hδ hδ')), actionOnOpen_eq_of_le (st _ hδ), actionOnOpen_eq_of_le (st _ hδ')]
    exact appLE_mul (mul δ δ') _ _ _

theorem act_res (σ : Δ → (Y ⟶ Y)) {V W : Y.Opens} (l : W ≤ V) (δ : Δ) (eV : V ≤ σ δ ⁻¹ᵁ V) (eW : W ≤ σ δ ⁻¹ᵁ W) :
    (actV σ W δ).comp (restrictionRingHom₃ l) = (restrictionRingHom₃ l).comp (actV σ V δ) := by
  rw [actionOnOpen_eq_of_le eV, actionOnOpen_eq_of_le eW, res_appLE]
  exact congrArg CommRingCat.Hom.hom (Scheme.Hom.map_appLE (σ δ) eW (homOfLE l).op)

theorem stable_basic {σ : Δ → (Y ⟶ Y)} {δ : Δ} {W : Y.Opens} (b : Γ(Y, W)) (e : W ≤ σ δ ⁻¹ᵁ W)
    (hb : actV σ W δ b = b) : Y.basicOpen b ≤ σ δ ⁻¹ᵁ Y.basicOpen b := by
  rw [actionOnOpen_eq_of_le e] at hb
  have h := Scheme.basicOpen_appLE (σ δ) W W e b
  have h2 : (σ δ).appLE W W e b = b := hb
  rw [h2] at h
  exact h.le.trans inf_le_right

theorem stable_pre {σ : Δ → (Y ⟶ Y)} {δ : Δ} (q : Y ⟶ Z) (U : Z.Opens) (h : σ δ ≫ q = q) :
    q ⁻¹ᵁ U ≤ σ δ ⁻¹ᵁ (q ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, h]

theorem act_app {σ : Δ → (Y ⟶ Y)} {δ : Δ} (q : Y ⟶ Z) (U : Z.Opens) (h : σ δ ≫ q = q) (x : Γ(Z, U)) :
    actV σ (q ⁻¹ᵁ U) δ (q.app U x) = q.app U x := by
  rw [actionOnOpen_eq_of_le (stable_pre q U h)]
  have h1 := Scheme.Hom.comp_appLE (σ δ) q U (q ⁻¹ᵁ U) (by rw [h])
  rw [appLE_eq h (by rw [h]) le_rfl, Scheme.Hom.appLE_eq_app] at h1
  exact (congrArg (fun φ => φ.hom x) h1).symm

theorem mem_inv [Group Δ] {E : Type} [CommRing E] {H : Subgroup Δ} {a : Δ → E →+* E} {x : E} :
    x ∈ invariantSubring₂ H a ↔ ∀ δ ∈ H, a δ x = x := by
  simp [invariantSubring₂, Subring.mem_iInf, RingHom.mem_eqLocus]
end act

section clauses
variable {q₁ q₂ : Y ⟶ Z} {U : Z.Opens} {G : Finset Γ(Z, U)} {V V' : Y.Opens}

theorem rad_clause [IsAffineHom q₁] [IsQuasiCompactSeparated Y] (hG : IsAffineBasicOpenCover U G) (m₁ : V' ≤ q₁ ⁻¹ᵁ U) (m₂ : V' ≤ q₂ ⁻¹ᵁ U)
    (b₁ : Γ(Y, q₁ ⁻¹ᵁ U)) (e₁ : Y.basicOpen b₁ = V') (hc : IsCompact (V' : Set Y)) :
    (Ideal.span (G : Set Γ(Z, U))).map ((restrictionRingHom₃ m₁).comp (q₁.app U).hom) ≤
      ((Ideal.span (G : Set Γ(Z, U))).map ((restrictionRingHom₃ m₂).comp (q₂.app U).hom)).radical := by
  rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
  intro g hg
  let e : Γ(Y, V') := restrictionRingHom₃ m₁ (q₁.app U g)
  have hD : Y.basicOpen e = V' ⊓ q₁ ⁻¹ᵁ Z.basicOpen g := Scheme.basicOpen_appLE q₁ V' U m₁ g
  have hDle : Y.basicOpen e ≤ V' := Y.basicOpen_le e
  have isAffineOpen_coverInter : IsAffineOpen (Y.basicOpen e) := by
    have hP : IsAffineOpen (q₁ ⁻¹ᵁ Z.basicOpen g) := (hG.1 g hg).preimage q₁
    have hle : q₁ ⁻¹ᵁ Z.basicOpen g ≤ q₁ ⁻¹ᵁ U := q₁.preimage_mono (Z.basicOpen_le g)
    have h3 := hP.basicOpen (restrictionRingHom₃ hle b₁)
    have h4 : Y.basicOpen (restrictionRingHom₃ hle b₁) = q₁ ⁻¹ᵁ Z.basicOpen g ⊓ V' := by
      rw [← e₁]; exact Scheme.basicOpen_res _ _ _
    rw [h4] at h3
    rwa [hD, inf_comm]
  let T : Set Γ(Y, Y.basicOpen e) := (fun g' => restrictionRingHom₃ hDle (restrictionRingHom₃ m₂ (q₂.app U g'))) '' (G : Set Γ(Z, U))
  have hT : Ideal.span T = ⊤ := by
    rw [← isAffineOpen_coverInter.self_le_iSup_basicOpen_iff]
    intro x hx
    have hx2 : x ∈ q₂ ⁻¹ᵁ U := m₂ (hDle hx)
    have hx3 : q₂ x ∈ (⨆ g ∈ G, Z.basicOpen g : Z.Opens) := by
      rw [hG.2]; exact hx2
    simp only [TopologicalSpace.Opens.mem_iSup] at hx3 ⊢
    obtain ⟨g', hg', hx4⟩ := hx3
    refine ⟨⟨_, g', hg', rfl⟩, ?_⟩
    have h5 : Y.basicOpen (q₂.appLE U (Y.basicOpen e) (hDle.trans m₂) g') =
        Y.basicOpen e ⊓ q₂ ⁻¹ᵁ Z.basicOpen g' := Scheme.basicOpen_appLE q₂ _ U _ g'
    have h6 : restrictionRingHom₃ hDle (restrictionRingHom₃ m₂ (q₂.app U g')) = q₂.appLE U (Y.basicOpen e) (hDle.trans m₂) g' :=
      congrArg (fun φ => φ g') (res_appLE q₂ m₂ hDle)
    change x ∈ Y.basicOpen (restrictionRingHom₃ hDle (restrictionRingHom₃ m₂ (q₂.app U g')))
    rw [h6, h5]
    exact ⟨hx, hx4⟩
  have hL := loc_res hc (IsQuasiSeparated.of_quasiSeparatedSpace _) e rfl hDle
  let _ := (restrictionRingHom₃ hDle).toAlgebra
  refine rad_loc (S := Γ(Y, Y.basicOpen e)) e _ ?_
  rw [eq_top_iff, ← hT, Ideal.span_le]
  rintro _ ⟨g', hg', rfl⟩
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span hg'))

theorem int_clause [IsQuasiCompactSeparated Y] (le₁ : V ≤ q₁ ⁻¹ᵁ U) (le₂ : V ≤ q₂ ⁻¹ᵁ U) (m₁ : V' ≤ q₁ ⁻¹ᵁ U) (m₂ : V' ≤ q₂ ⁻¹ᵁ U)
    (β₁ : Γ(Y, q₁ ⁻¹ᵁ U)) (e : Y.basicOpen β₁ = V) (hc : IsCompact (V' : Set Y))
    (hint : ∀ g ∈ G, EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (G : Set Γ(Z, U))).map (q₁.appLE U V le₁).hom) 2 (q₂.appLE U V le₂ g)) :
    ∃ N : ℕ, ∀ x ∈ Ideal.span (G : Set Γ(Z, U)),
      EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (G : Set Γ(Z, U))).map ((restrictionRingHom₃ m₁).comp (q₁.app U).hom)) 2
        (restrictionRingHom₃ m₁ β₁ ^ N * restrictionRingHom₃ m₂ (q₂.app U x)) := by
  let β : Γ(Y, V') := restrictionRingHom₃ m₁ β₁
  have hW : Y.basicOpen β = V' ⊓ V := by
    rw [← e]; exact Scheme.basicOpen_res _ _ _
  have hWV' : Y.basicOpen β ≤ V' := Y.basicOpen_le β
  have hWV : Y.basicOpen β ≤ V := hW.le.trans inf_le_right
  have hL := loc_res hc (IsQuasiSeparated.of_quasiSeparatedSpace _) β rfl hWV'
  let _ := (restrictionRingHom₃ hWV').toAlgebra
  have h1 : ∀ g ∈ G, ∃ N : ℕ, EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (G : Set Γ(Z, U))).map ((restrictionRingHom₃ m₁).comp (q₁.app U).hom)) 2
      (β ^ N * restrictionRingHom₃ m₂ (q₂.app U g)) := by
    intro g hg
    refine int_desc (S := Γ(Y, Y.basicOpen β)) β _ 2 _ ?_
    have h2 := int_map (restrictionRingHom₃ hWV) (hint g hg)
    have h3 : ((Ideal.span (G : Set Γ(Z, U))).map ((restrictionRingHom₃ m₁).comp (q₁.app U).hom)).map
        (algebraMap Γ(Y, V') Γ(Y, Y.basicOpen β)) =
        ((Ideal.span (G : Set Γ(Z, U))).map (q₁.appLE U V le₁).hom).map (restrictionRingHom₃ hWV) := by
      rw [Ideal.map_map, Ideal.map_map, res_appLE]
      congr 1
      exact res_appLE q₁ m₁ hWV'
    have h4 : algebraMap Γ(Y, V') Γ(Y, Y.basicOpen β) (restrictionRingHom₃ m₂ (q₂.app U g)) =
        restrictionRingHom₃ hWV (q₂.appLE U V le₂ g) := by
      have a1 := congrArg (fun φ => φ g) (res_appLE q₂ m₂ hWV')
      have a2 := congrArg (fun φ => φ g) (res_appLE q₂ le₂ hWV)
      exact a1.trans a2.symm
    rw [h3, h4]
    exact h2
  obtain ⟨N, hN⟩ := int_fin G (fun g => restrictionRingHom₃ m₂ (q₂.app U g)) h1
  exact ⟨N, int_span _ ((restrictionRingHom₃ m₂).comp (q₂.app U).hom) _ (fun g hg => hN g hg)⟩

end clauses
end UniformisedCompactification.IntegralSectionsRestriction
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace IntegralSectionsRestriction

theorem isCompact_of_affineBasicOpenCover {Z : SmallScheme₂} {U : Z.Opens} {G : Finset Γ(Z, U)} (hq : IsAffineBasicOpenCover U G) : IsCompact (U : Set Z) := by
  have h : (U : Set Z) = ⋃ g ∈ G, (Z.basicOpen g : Set Z) := by
    have h2 := congrArg (fun W : Z.Opens => (W : Set Z)) hq.2
    simpa using h2.symm
  rw [h]
  exact G.isCompact_biUnion fun g hg => (hq.1 g hg).isCompact

theorem pre_compact {Y Z : SmallScheme₂} (q : Y ⟶ Z) [QuasiCompact q] {U : Z.Opens} (h : IsCompact (U : Set Z)) :
    IsCompact (q ⁻¹ᵁ U : Set Y) :=
  QuasiCompact.isCompact_preimage (f := q) _ U.isOpen h

theorem core_gen (hG : GaloisCoverSectionInvariants) (hR : InvariantLocalisationRingProperties) (hY : InvariantSectionsSchemeProperties) (hH : HartogsDepthOfQuasiAffineRing) (hD : RDepth) (hS : InvariantNeighbourhoodExists)
    {Z Y Y' : SmallScheme₂} [IsQuasiCompactSeparated Z] (q₁ q₂ : Y ⟶ Z) [IsFinite q₁] [Etale q₁] [Surjective q₁] [IsFinite q₂] [Etale q₂]
    [Surjective q₂] (q : Y' ⟶ Y) [IsFinite q] [Etale q] [Surjective q] {Δ Γ' : Type} [Group Δ] [Finite Δ]
    [Group Γ'] [Finite Γ'] (σ : Δ → (Y ⟶ Y)) (σ' : Γ' → (Y' ⟶ Y')) (H : Subgroup Δ) (U : Z.Opens)
    (G : Finset Γ(Z, U)) (l : ℕ) (κ : Type) [Field κ] (hord : ¬ l ∣ Nat.card Γ') (gal : IsGal q₁ σ)
    (gal' : IsGal (q ≫ q₂) σ') (inv₂ : ∀ δ ∈ H, σ δ ≫ q₂ = q₂) (hq : IsAffineBasicOpenCover U G) (hN : IsNoetherianRing Γ(Z, U))
    (V : Y.Opens) (le₁ : V ≤ q₁ ⁻¹ᵁ U) (le₂ : V ≤ q₂ ⁻¹ᵁ U) (β₁ : Γ(Y, q₁ ⁻¹ᵁ U)) (β₂ : Γ(Y, q₂ ⁻¹ᵁ U))
    (e₁ : Y.basicOpen β₁ = V) (e₂ : Y.basicOpen β₂ = V)
    (hint : ∀ g ∈ G, EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (G : Set Γ(Z, U))).map (q₁.appLE U V le₁).hom) 2 (q₂.appLE U V le₂ g))
    (hfree : ∀ δ, δ ∉ H → ∃ t : Γ(Y, q₁ ⁻¹ᵁ U), IsUnit (restrictSection₂ le₁
      ((σ δ).appLE (q₁ ⁻¹ᵁ U) (q₁ ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, gal.ovr]) t - t)))
    (k : κ →+* Γ(Z, U)) (χ : Γ(Z, U) →+* κ) (hk : χ.comp k = RingHom.id κ) (χ' : Γ(Y, V) →+* κ)
    (h₁ : χ'.comp (q₁.appLE U V le₁).hom = χ) (h₂ : χ'.comp (q₂.appLE U V le₂).hom = χ) (η : Γ(Z, U))
    (hassoc : ∀ (V' : Y.Opens) (m₁ : V' ≤ q₁ ⁻¹ᵁ U) (m₂ : V' ≤ q₂ ⁻¹ᵁ U), ∃ u : Γ(Y, V'), IsUnit u ∧
      q₁.appLE U V' m₁ η = u * q₂.appLE U V' m₂ η) :
    ∃ e : ℕ, 0 < e ∧ HypCore l (Ideal.span (G : Set Γ(Z, U))) (η ^ e) χ := by
  have hQY : IsQuasiCompactSeparated Y := EtaleCohomologyTheory.isQuasiCompactSeparated_of_isAffineHom q₁
  have hUc := isCompact_of_affineBasicOpenCover hq
  have c₁ : IsCompact (q₁ ⁻¹ᵁ U : Set Y) := pre_compact q₁ hUc
  have c₂ : IsCompact (q₂ ⁻¹ᵁ U : Set Y) := pre_compact q₂ hUc
  obtain ⟨V', m₁, m₂, b₁, b₂, d, hb₁, hb₂, f₁, f₂, hd₁, hd₂⟩ :=
    hS Z Y q₁ q₂ Δ σ H U κ V β₁ β₂ le₁ le₂ χ' c₁ c₂ gal.one gal.mul gal.ovr inv₂ e₁ e₂
  have cV' : IsCompact (V' : Set Y) := f₁ ▸ isCompact_basicOpen Y c₁ b₁
  have st₁ : ∀ δ, q₁ ⁻¹ᵁ U ≤ σ δ ⁻¹ᵁ (q₁ ⁻¹ᵁ U) := fun δ => stable_pre q₁ U (gal.ovr δ)
  have st₂ : ∀ δ ∈ H, q₂ ⁻¹ᵁ U ≤ σ δ ⁻¹ᵁ (q₂ ⁻¹ᵁ U) := fun δ hδ => stable_pre q₂ U (inv₂ δ hδ)
  have stV : ∀ δ ∈ H, V' ≤ σ δ ⁻¹ᵁ V' := fun δ hδ => by
    have h3 := stable_basic b₁ (st₁ δ) (mem_inv.1 hb₁ δ hδ)
    rwa [f₁] at h3
  have A₁ : IsAct ⊤ (actV σ (q₁ ⁻¹ᵁ U)) := isAct_actionOnOpen₂ σ _ ⊤ gal.one gal.mul fun δ _ => st₁ δ
  have A₂ : IsAct H (actV σ (q₂ ⁻¹ᵁ U)) := isAct_actionOnOpen₂ σ _ H gal.one gal.mul st₂
  have AC : IsAct H (actV σ V') := isAct_actionOnOpen₂ σ _ H gal.one gal.mul stV
  let alg₁ : Algebra Γ(Y, q₁ ⁻¹ᵁ U) Γ(Y, V') := (restrictionRingHom₃ m₁).toAlgebra
  let alg₂ : Algebra Γ(Y, q₂ ⁻¹ᵁ U) Γ(Y, V') := (restrictionRingHom₃ m₂).toAlgebra
  have l₁ : IsLocalization.Away b₁ Γ(Y, V') := loc_res c₁ (IsQuasiSeparated.of_quasiSeparatedSpace _) b₁ f₁ m₁
  have l₂ : IsLocalization.Away b₂ Γ(Y, V') := loc_res c₂ (IsQuasiSeparated.of_quasiSeparatedSpace _) b₂ f₂ m₂
  let p₂' : Γ(Z, U) →+* invariantSubring₂ H (actionOnPreimageSections q₂ U σ) := (q₂.app U).hom.codRestrict (invariantSubring₂ H (actionOnPreimageSections q₂ U σ))
    fun x => mem_inv.2 fun δ hδ => act_app q₂ U (inv₂ δ hδ) x
  have hp₂' : (invariantSubring₂ H (actionOnPreimageSections q₂ U σ)).subtype.comp p₂' = (q₂.app U).hom := rfl
  obtain ⟨g1, g2, -⟩ := hG Z Y q₁ Δ σ gal U
  have hrange : (q₁.app U).hom.range = invariantSubring₂ ⊤ (actionOnPreimageSections q₁ U σ) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_inv.2 fun δ _ => act_app q₁ U (gal.ovr δ) x
    · intro hy
      obtain ⟨x, hx⟩ := g2 y fun δ => by
        have h3 := mem_inv.1 hy δ trivial
        rw [actionOnPreimageSections_eq, actionOnOpen_eq_of_le (st₁ δ)] at h3
        exact h3
      exact ⟨x, hx⟩
  have hfree' : ∀ δ, δ ∉ H → (d.comp (restrictionRingHom₃ m₁)).comp (actionOnPreimageSections q₁ U σ δ) ≠ d.comp (restrictionRingHom₃ m₁) := by
    intro δ hδ heq
    obtain ⟨t, ht⟩ := hfree δ hδ
    have h3 := congrArg (fun φ => φ t) heq
    simp only [RingHom.comp_apply] at h3
    rw [actionOnPreimageSections_eq, actionOnOpen_eq_of_le (st₁ δ)] at h3
    have h4 := hd₁ (((σ δ).appLE _ _ (st₁ δ)).hom t)
    have h5 := hd₁ t
    have h7 : χ' (restrictionRingHom₃ le₁ (((σ δ).appLE _ _ (st₁ δ)).hom t - t)) = 0 := by
      rw [map_sub (restrictionRingHom₃ le₁), map_sub χ']
      exact sub_eq_zero.2 (h4.symm.trans (h3.trans h5))
    have h6 : IsUnit (χ' (restrictionRingHom₃ le₁ (((σ δ).appLE _ _ (st₁ δ)).hom t - t))) := ht.map χ'
    rw [h7] at h6
    exact not_isUnit_zero h6
  have hχ₁ : (d.comp (restrictionRingHom₃ m₁)).comp (q₁.app U).hom = χ := by
    ext x
    rw [← h₁]
    exact hd₁ _ |>.trans (congrArg χ' (congrFun (congrArg DFunLike.coe (rfl : (restrictionRingHom₃ le₁).comp (q₁.app U).hom = _)) x))
  have hχ₂ : (d.comp (restrictionRingHom₃ m₂)).comp (q₂.app U).hom = χ := by
    ext x
    rw [← h₂]
    exact hd₂ _ |>.trans (congrArg χ' (congrFun (congrArg DFunLike.coe (rfl : (restrictionRingHom₃ le₂).comp (q₂.app U).hom = _)) x))
  obtain ⟨N, hN'⟩ := int_clause le₁ le₂ m₁ m₂ β₁ e₁ cV' hint
  have hdβ : d (restrictionRingHom₃ m₁ β₁ ^ N) ≠ 0 := by
    rw [map_pow]
    refine pow_ne_zero _ ?_
    rw [hd₁ β₁]
    exact ((unit_res β₁ e₁ le₁).map χ').ne_zero
  obtain ⟨u, hu, hue⟩ := hassoc V' m₁ m₂
  have hrad := rad_clause hq m₁ m₂ b₁ f₁ cV'
  obtain ⟨b, p, z, pe, c1, c2, c3, c4, c5⟩ := hR Δ Γ(Z, U) Γ(Y, q₁ ⁻¹ᵁ U) Γ(Y, q₂ ⁻¹ᵁ U) Γ(Y, V') κ H
    (actionOnPreimageSections q₁ U σ) (actionOnPreimageSections q₂ U σ) (actV σ V') (q₁.app U).hom (q₂.app U).hom p₂' b₁ b₂ d
    (Ideal.span (G : Set Γ(Z, U))) η (restrictionRingHom₃ m₁ β₁ ^ N) u k (by
      change ((d.comp (restrictionRingHom₃ m₁)).comp (q₁.app U).hom).comp k = _
      rw [hχ₁, hk]) A₁ A₂ AC hb₁ hb₂
    (fun δ hδ => act_res σ m₁ δ (st₁ δ) (stV δ hδ)) (fun δ hδ => act_res σ m₂ δ (st₂ δ hδ) (stV δ hδ))
    g1 hrange hp₂' hfree' (hχ₁.trans hχ₂.symm) hdβ hN' hrad hu hue
  obtain ⟨pf, C', Q, τ, r1, r2, r3, r4, r5, r6⟩ := hY Z Y Y' q₁ q₂ q Δ Γ' σ σ' H U G p₂' gal gal' inv₂ hq hN hp₂'
  obtain ⟨a1, ha1, a2, ha2, s1, s2⟩ := hD Γ(Z, U) (Ideal.span (G : Set Γ(Z, U)))
    (hH Z U G hq.1 hq.2).1 (hH Z U G hq.1 hq.2).2
  exact ⟨Nat.card H, Nat.card_pos, a1, a2, invariantSubring₂ H (actionOnPreimageSections q₂ U σ), inferInstance, p₂', b, p, z, Γ', inferInstance,
    inferInstance, C', Q, τ, ha1, ha2, s1, s2, pf, pe, c1, c2.trans hχ₁, c3, c4, c5, hord, r1, r2, r3, r4, r5, r6⟩
end IntegralSectionsRestriction

theorem assemblyCore_of_spreadingOut (hB : GaloisDataBaseChange) (hG : GaloisCoverSectionInvariants) (hH : HartogsDepthOfQuasiAffineRing) (hD : RDepth) (hS : InvariantNeighbourhoodExists) (hA : SAssoc) (hR : InvariantLocalisationRingProperties)
    (hY : InvariantSectionsSchemeProperties) : ACore := by
  intro l n R _ X _ f _ ω 𝒞 c κ _ ρ Z h a k m s t η G hpb hks hmt hcomp hrat hq hN hC χ hχ1 hχ0
  obtain ⟨N, _, x, y, d, hcov⟩ := hC
  obtain ⟨ν, χ', h1, h2⟩ := hcov χ hχ1 hχ0
  obtain ⟨pb₁, pb₂, gal, inv₂, Y', q, σ', fq, eq, sq, gal'⟩ := hB l n R X f ω 𝒞 c (x ν) κ ρ Z h a (y ν) hpb
  have : IsAffineHom a := MorphismProperty.of_isPullback (P := @IsAffineHom) hpb.flip inferInstance
  have : IsQuasiCompactSeparated Z := EtaleCohomologyTheory.isQuasiCompactSeparated_of_isAffineHom a
  have : IsFinite (y ν).q₁ := MorphismProperty.of_isPullback (P := @IsFinite) pb₁ (c (x ν)).fin₁
  have : Etale (y ν).q₁ := MorphismProperty.of_isPullback (P := @Etale) pb₁ (c (x ν)).et₁
  have : Surjective (y ν).q₁ := MorphismProperty.of_isPullback (P := @Surjective) pb₁ (c (x ν)).surjective_fst₂
  have : IsFinite (y ν).q₂ := MorphismProperty.of_isPullback (P := @IsFinite) pb₂ (c (x ν)).fin₂
  have : Etale (y ν).q₂ := MorphismProperty.of_isPullback (P := @Etale) pb₂ (c (x ν)).et₂
  have : Surjective (y ν).q₂ := MorphismProperty.of_isPullback (P := @Surjective) pb₂ (c (x ν)).surjective_snd
  exact IntegralSectionsRestriction.core_gen hG hR hY hH hD hS (y ν).q₁ (y ν).q₂ q (y ν).σ σ' (c (x ν)).Δ' _ G l κ (c (x ν)).ord gal gal'
    inv₂ hq hN (d ν).V (d ν).le₁ (d ν).le₂ (d ν).β₁ (d ν).β₂ (d ν).e₁ (d ν).e₂ (d ν).int (d ν).free (sectionsStructureHom h _) χ hχ1
    χ' h1 h2 η fun V' m₁ m₂ => hA l n R X f ω 𝒞 c (x ν) κ ρ Z h a (y ν) k m s t η V' m₁ m₂ hpb hks hmt (hcomp _) hrat
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.QuasiAffineCovers

theorem etale_g (hRF : FreeActionEtaleOverInvariants) (hRE : EtaleDescentForRings) {Z Y : SmallScheme₂} [IsQuasiCompactSeparated Z] {q₁ q₂ : Y ⟶ Z} [IsFinite q₂] [Etale q₂]
    {Δ : Type} [Group Δ] [Finite Δ] {σ : Δ → (Y ⟶ Y)} {H : Subgroup Δ} {U : Z.Opens} {G : Finset Γ(Z, U)}
    (p : Γ(Z, U) →+* invariantSubring₂ H (actionOnPreimageSections q₂ U σ)) (hg₁ : IsGal q₁ σ) (hH : ∀ δ ∈ H, σ δ ≫ q₂ = q₂)
    (hQ : IsAffineBasicOpenCover U G) [IsNoetherianRing Γ(Z, U)]
    (hp : (invariantSubring₂ H (actionOnPreimageSections q₂ U σ)).subtype.comp p = (q₂.app U).hom) (hpf : p.Finite)
    (hBi : (invariantSubring₂ H (actionOnPreimageSections q₂ U σ)).subtype.IsIntegral) (g : Γ(Z, U)) (hg : g ∈ G) :
    Etale (Scheme.Opens.ι (X := Sp (invariantSubring₂ H (actionOnPreimageSections q₂ U σ))) (PrimeSpectrum.basicOpen (p g)) ≫ specMapOfRingHom₂ p) := by
  set e := q₂.app U g
  have hpe : (p g).1 = e := congrArg (fun f => f g) hp
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated q₂
  have hQV := isAffineBasicOpenCover_preimage q₂ hQ
  have hlocE : IsLocalization.Away e Γ(Y, Y.basicOpen e) :=
    isLocalization_basicOpen_of_qcqs (quasiAffine_cpt hQV) (IsQuasiSeparated.of_quasiSeparatedSpace _) e
  have : IsLocalization.Away (p g).1 Γ(Y, Y.basicOpen e) := by rw [hpe]; exact hlocE
  have hVg : Y.basicOpen e = q₂ ⁻¹ᵁ Z.basicOpen g := (Scheme.preimage_basicOpen q₂ g).symm
  have hstab : ∀ δ ∈ H, Y.basicOpen e ≤ σ δ ⁻¹ᵁ Y.basicOpen e := fun δ hδ => by
    rw [hVg, pre_stab (hH δ hδ)]
  have hstabV : ∀ δ ∈ H, q₂ ⁻¹ᵁ U ≤ σ δ ⁻¹ᵁ (q₂ ⁻¹ᵁ U) := fun δ hδ => by rw [pre_stab (hH δ hδ)]
  have isAffineOpen_coverInter : IsAffineOpen (Y.basicOpen e) := by rw [hVg]; exact (hQ.1 g hg).preimage q₂
  have hc : ∀ δ ∈ H, (actV σ (Y.basicOpen e) δ).comp (algebraMap Γ(Y, q₂ ⁻¹ᵁ U) Γ(Y, Y.basicOpen e)) =
      (algebraMap Γ(Y, q₂ ⁻¹ᵁ U) Γ(Y, Y.basicOpen e)).comp (actionOnPreimageSections q₂ U σ δ) := fun δ hδ =>
    actionOnOpen_comp_restrict (Y.basicOpen_le e) (hstabV δ hδ) (hstab δ hδ)
  have hact : IsAct H (actV σ (Y.basicOpen e)) := isAct_actionOnOpen hg₁.one hg₁.mul hstab
  have hspan : ∀ δ ∈ H, δ ≠ 1 → Ideal.span (Set.range fun y => actV σ (Y.basicOpen e) δ y - y) = ⊤ :=
    fun δ hδ h1 => span_top hg₁ isAffineOpen_coverInter h1 (hstab δ hδ)
  have het : ((algebraMap Γ(Y, q₂ ⁻¹ᵁ U) Γ(Y, Y.basicOpen e)).comp
      ((invariantSubring₂ H (actionOnPreimageSections q₂ U σ)).subtype.comp p)).Etale := by
    rw [hp]
    have hloc : IsLocalization.Away g Γ(Z, Z.basicOpen g) :=
      isLocalization_basicOpen_of_qcqs (quasiAffine_cpt hQ) (IsQuasiSeparated.of_quasiSeparatedSpace _) g
    have h1 : (algebraMap Γ(Z, U) Γ(Z, Z.basicOpen g)).Etale :=
      RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway g)
    have h2 : (q₂.appLE (Z.basicOpen g) (Y.basicOpen e) hVg.le).hom.Etale :=
      HasRingHomProperty.appLE @Etale q₂ inferInstance ⟨_, hQ.1 g hg⟩ ⟨_, isAffineOpen_coverInter⟩ hVg.le
    have h3 : (algebraMap Γ(Y, q₂ ⁻¹ᵁ U) Γ(Y, Y.basicOpen e)).comp (q₂.app U).hom =
        (q₂.appLE (Z.basicOpen g) (Y.basicOpen e) hVg.le).hom.comp
          (algebraMap Γ(Z, U) Γ(Z, Z.basicOpen g)) := by
      change (q₂.app U ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le e)).op).hom =
        (Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op ≫ q₂.appLE (Z.basicOpen g) (Y.basicOpen e) hVg.le).hom
      rw [Scheme.Hom.map_appLE]; rfl
    rw [h3]
    exact RingHom.Etale.stableUnderComposition _ _ h1 h2
  have hE := etale_loc hRF hRE hc p hpf hBi g hact hspan het
  let _ := (jInv hc).toAlgebra
  have := loc_inv hc (p g).1 (p g).2
  apply etale_basicOpen (S := invariantSubring₂ H (actV σ (Y.basicOpen e))) (p g) (specMapOfRingHom₂ p)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.algebraMap_toAlgebra]
  exact HasRingHomProperty.Spec_iff.mpr hE

end UniformisedCompactification.QuasiAffineCovers
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification

open QuasiAffineCovers in
theorem schemeHypothesis_of_galois_free_etale (hGS : GaloisCoverSectionInvariants) (hRF : FreeActionEtaleOverInvariants) (hRE : EtaleDescentForRings) : InvariantSectionsSchemeProperties := by
  intro Z Y Y' _ q₁ q₂ _ _ _ _ _ _ q _ _ _ Δ Γ _ _ _ _ σ σ' H U G p hg₁ hg' hH hQ hN hp
  obtain ⟨-, -, hfin⟩ := hGS Z Y' (q ≫ q₂) Γ σ' hg' U
  have hcf : ((q ≫ q₂).app U).hom.Finite := hfin G hQ hN
  have hcomp : ((q ≫ q₂).app U).hom = (q.app (q₂ ⁻¹ᵁ U)).hom.comp (q₂.app U).hom := by
    rw [Scheme.Hom.comp_app]; rfl
  obtain ⟨hpf, -, hBf⟩ := fins (invariantSubring₂ H (actionOnPreimageSections q₂ U σ)) p (q.app (q₂ ⁻¹ᵁ U)).hom (inj_app q _)
    (by rw [hp, ← hcomp]; exact hcf)
  have hBi := hBf.to_isIntegral
  have hov : ∀ γ, σ' γ ≫ q ≫ q₂ = q ≫ q₂ := hg'.ovr
  have := isOpenImmersion_toSpec_of_qAff hQ
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated q₂
  have := surj_restr q (q₂ ⁻¹ᵁ U)
  refine ⟨hpf, _, q ∣_ (q₂ ⁻¹ᵁ U) ≫ (q₂ ⁻¹ᵁ U).toSpecΓ ≫ specMapOfRingHom₂ (invariantSubring₂ H (actionOnPreimageSections q₂ U σ)).subtype,
    restrictedActionOnPreimage q₂ q U σ' hov, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine rangeQ (q ∣_ (q₂ ⁻¹ᵁ U)) (q₂ ⁻¹ᵁ U).toSpecΓ _ p G ?_
      (hBi.comap_surjective Subtype.val_injective)
    rw [range_toSpec_of_affineCover (isAffineBasicOpenCover_preimage q₂ hQ) (IsQuasiSeparated.of_quasiSeparatedSpace _), hp]
    simp [Finset.coe_image]
    rfl
  · intro γ
    rw [restrict_toSpec_comp_specMap_eq hp]
    exact tau_inv (q ⁻¹ᵁ (q₂ ⁻¹ᵁ U)).ι U.toSpecΓ restr_ι (restrictedActionOnPreimage_comp_incl hov) hg'.ovr γ
  · exact tau_one (q ⁻¹ᵁ (q₂ ⁻¹ᵁ U)).ι (restrictedActionOnPreimage_comp_incl hov) hg'.one
  · exact tau_mul (q ⁻¹ᵁ (q₂ ⁻¹ᵁ U)).ι (restrictedActionOnPreimage_comp_incl hov) hg'.mul
  · intro y y' h
    rw [restrict_toSpec_comp_specMap_eq hp] at h
    exact tors_of (q ⁻¹ᵁ (q₂ ⁻¹ᵁ U)).ι U.toSpecΓ restr_ι (restrictedActionOnPreimage_comp_incl hov) hg' y y' h
  · intro W hW
    rw [PrimeSpectrum.zeroLocus_span] at hW
    have hW' : (W : Set (Sp Γ(Z, U))) = Set.range U.toSpecΓ :=
      hW.trans (range_toSpec_of_affineCover hQ (IsQuasiSeparated.of_quasiSeparatedSpace _)).symm
    refine ⟨etale_specMap_restrict p G W hW fun g hg => etale_g hRF hRE p hg₁ hH hQ hp hpf hBi g hg, ?_⟩
    rw [restrict_toSpec_comp_specMap_eq hp]
    exact fin_restr _ U.toSpecΓ W hW'

end UniformisedCompactification
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt)
noncomputable section
namespace MiddleDegreeVanishing.SG.GaloisActionHeckeMaps
variable {W X Y : SmallScheme₂}

theorem geo_pt (w : W) : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (x : Sp Ω ⟶ W),
    x (IsLocalRing.closedPoint Ω) = w :=
  ⟨AlgebraicClosure (W.residueField w), inferInstance, inferInstance,
    specMapOfRingHom₂ (algebraMap (W.residueField w) (AlgebraicClosure (W.residueField w))) ≫ W.fromSpecResidueField w, by
      rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]⟩

def associatedPoint (R : Type) [CommRing R] [IsDomain R] : Sp R := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)

theorem gen_pt {R : Type} [CommRing R] [IsDomain R] (f : W ⟶ Sp R) [Flat f] (w : W) :
    ∃ w₀ : W, w₀ ⤳ w ∧ f w₀ = associatedPoint R :=
  Flat.generalizingMap f (a := w) (b := associatedPoint R) (by
    exact (PrimeSpectrum.le_iff_specializes (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) _).1 bot_le)

theorem inj_of_gen {R Ω : Type} [CommRing R] [IsDomain R] [Field Ω] (s : R →+* Ω)
    (h : specMapOfRingHom₂ s (IsLocalRing.closedPoint Ω) = associatedPoint R) :
    Function.Injective s := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h2 : (PrimeSpectrum.comap s (IsLocalRing.closedPoint Ω)).asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal h
  have : a ∈ (PrimeSpectrum.comap s (IsLocalRing.closedPoint Ω)).asIdeal := by
    simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, ha]
  rwa [h2] at this

theorem exists_ringHom_specMap_eq₂ {R Ω : Type} [CommRing R] [CommRing Ω] (x : Sp Ω ⟶ Sp R) : ∃ s : R →+* Ω, specMapOfRingHom₂ s = x := by
  obtain ⟨s, rfl⟩ := Spec.map_surjective x
  exact ⟨s.hom, rfl⟩

variable (p : Y ⟶ X) {Δ : Type} (σ : Δ → (Y ⟶ Y)) (hσ : ∀ δ, σ δ ≫ p = p)
include hσ

def gr (δ : Δ) : Y ⟶ pullback p p := pullback.lift (𝟙 Y) (σ δ) (by simp [hσ])

theorem gr_fst (δ : Δ) : gr p σ hσ δ ≫ pullback.fst p p = 𝟙 _ := pullback.lift_fst _ _ _

theorem gr_snd (δ : Δ) : gr p σ hσ δ ≫ pullback.snd p p = σ δ := pullback.lift_snd _ _ _

theorem gr_open [Etale p] (δ : Δ) : IsOpenImmersion (gr p σ hσ δ) := by
  have h := gr_fst p σ hσ δ
  have : MorphismProperty.HasOfPostcompProperty (@IsOpenImmersion : MorphismProperty Scheme) @Etale := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro _ _ f _
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
  exact MorphismProperty.of_postcomp (W := (@IsOpenImmersion : MorphismProperty Scheme)) (W' := @Etale) _
    (pullback.fst p p) inferInstance (by rw [h]; infer_instance)

theorem gr_closed [IsSeparated p] (δ : Δ) : IsClosed (Set.range (gr p σ hσ δ)) := by
  have h := gr_fst p σ hσ δ
  have : MorphismProperty.HasOfPostcompProperty (@IsClosedImmersion : MorphismProperty Scheme) @IsSeparated := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro _ _ f _
    exact inferInstanceAs (IsClosedImmersion (pullback.diagonal f))
  have : IsClosedImmersion (gr p σ hσ δ) :=
    MorphismProperty.of_postcomp (W := (@IsClosedImmersion : MorphismProperty Scheme)) (W' := @IsSeparated) _
      (pullback.fst p p) inferInstance
      (by rw [h]; infer_instance)
  exact (gr p σ hσ δ).isClosedEmbedding.isClosed_range

theorem on_gr [Etale p] {Ω : Type} [Field Ω] (x : Sp Ω ⟶ pullback p p) (δ : Δ)
    (h : x (IsLocalRing.closedPoint Ω) ∈ Set.range (gr p σ hσ δ)) :
    (x ≫ pullback.fst p p) ≫ σ δ = x ≫ pullback.snd p p := by
  have := gr_open p σ hσ δ
  have hr : Set.range x ⊆ Set.range (gr p σ hσ δ) := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a (IsLocalRing.closedPoint Ω)]
  obtain ⟨l, rfl⟩ : ∃ l, l ≫ gr p σ hσ δ = x := ⟨_, IsOpenImmersion.lift_fac _ x hr⟩
  calc ((l ≫ gr p σ hσ δ) ≫ pullback.fst p p) ≫ σ δ = (l ≫ gr p σ hσ δ ≫ pullback.fst p p) ≫ σ δ := by
        rw [Category.assoc l]
    _ = l ≫ σ δ := by rw [gr_fst, Category.comp_id]
    _ = _ := by rw [Category.assoc, gr_snd]

theorem pair_mem {Ω : Type} [Field Ω] (y : Sp Ω ⟶ Y) (δ : Δ) (a : Sp Ω) :
    (y ≫ gr p σ hσ δ) a ∈ Set.range (gr p σ hσ δ) := ⟨y a, by rw [Scheme.Hom.comp_apply]⟩

theorem gen_geo {R : Type} [CommRing R] [IsDomain R] (f : Y ⟶ Sp R)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : R →+* Ω) (y y' : Sp Ω ⟶ Y), Function.Injective s →
      y ≫ f = specMapOfRingHom₂ s → y' ≫ p = y ≫ p → ∃! δ, y ≫ σ δ = y') (w₀ : ↥(pullback p p))
    (hw : (pullback.fst p p ≫ f) w₀ = associatedPoint R) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (x : Sp Ω ⟶ pullback p p),
      x (IsLocalRing.closedPoint Ω) = w₀ ∧ ∃! δ, (x ≫ pullback.fst p p) ≫ σ δ = x ≫ pullback.snd p p := by
  obtain ⟨Ω, i₁, i₂, x, rfl⟩ := geo_pt w₀
  refine ⟨Ω, i₁, i₂, x, rfl, ?_⟩
  obtain ⟨s, hs⟩ := exists_ringHom_specMap_eq₂ ((x ≫ pullback.fst p p) ≫ f)
  have hi : Function.Injective s := inj_of_gen s (by
    rw [hs, Category.assoc, Scheme.Hom.comp_apply]; exact hw)
  refine h Ω s _ _ hi hs.symm ?_
  rw [Category.assoc, Category.assoc, pullback.condition]

theorem tors_of_gen {R : Type} [CommRing R] [IsDomain R] (f : Y ⟶ Sp R) [Flat f] [Etale p] [IsSeparated p]
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : R →+* Ω) (y y' : Sp Ω ⟶ Y), Function.Injective s →
      y ≫ f = specMapOfRingHom₂ s → y' ≫ p = y ≫ p → ∃! δ, y ≫ σ δ = y') (y : GPt Y) (y' : Sp y.Ω ⟶ Y)
    (hy : y' ≫ p = y.x ≫ p) : ∃! δ, y.x ≫ σ δ = y' := by
  let w := pullback.lift y.x y' hy.symm
  have w1 : w ≫ pullback.fst p p = y.x := pullback.lift_fst _ _ _
  have w2 : w ≫ pullback.snd p p = y' := pullback.lift_snd _ _ _
  obtain ⟨w₀, hsp, hw⟩ := gen_pt (pullback.fst p p ≫ f) (w (IsLocalRing.closedPoint y.Ω))
  obtain ⟨Ω, _, _, x, rfl, δ, hδ, hu⟩ := gen_geo p σ hσ f h w₀ hw
  have hx : (x ≫ pullback.fst p p) ≫ gr p σ hσ δ = x := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, gr_fst, Category.comp_id]
    · rw [Category.assoc, gr_snd, hδ]
  have hm : x (IsLocalRing.closedPoint Ω) ∈ Set.range (gr p σ hσ δ) := by
    have := pair_mem p σ hσ (x ≫ pullback.fst p p) δ (IsLocalRing.closedPoint Ω)
    rwa [hx] at this
  refine ⟨δ, ?_, fun δ' hδ' => hu δ' ?_⟩
  · have := on_gr p σ hσ w δ (hsp.mem_closed (gr_closed p σ hσ δ) hm)
    rwa [w1, w2] at this
  · refine on_gr p σ hσ x δ' (hsp.mem_open ?_ ?_)
    · have := gr_open p σ hσ δ'
      exact (gr p σ hσ δ').isOpenEmbedding.isOpen_range
    · have hw' : y.x ≫ gr p σ hσ δ' = w := by
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, gr_fst, Category.comp_id, w1]
        · rw [Category.assoc, gr_snd, hδ', w2]
      have := pair_mem p σ hσ y.x δ' (IsLocalRing.closedPoint y.Ω)
      rwa [hw'] at this

end MiddleDegreeVanishing.SG.GaloisActionHeckeMaps
end
end
section
open Topology PrimeSpectrum
namespace DerivedPatching.RingPointLifting

theorem gen {R : Type} [CommRing R] {E : Set (PrimeSpectrum R)} (hE : IsConstructible E)
    (p : PrimeSpectrum R) (hp : p ∈ E) :
    ∃ f, f ∉ p.asIdeal ∧ ∀ q : PrimeSpectrum R, p.asIdeal ≤ q.asIdeal → f ∉ q.asIdeal → q ∈ E := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.2 hE
  simp only [ConstructibleSetData.toSet, Set.mem_iUnion] at hp ⊢
  obtain ⟨C, hC, hpC⟩ := hp
  simp only [BasicConstructibleSetData.toSet, Set.mem_sdiff, mem_zeroLocus,
    Set.singleton_subset_iff, SetLike.mem_coe] at hpC
  refine ⟨C.f, hpC.2, fun q hq hf => ⟨C, hC, ?_⟩⟩
  simp only [BasicConstructibleSetData.toSet, Set.mem_sdiff, mem_zeroLocus,
    Set.singleton_subset_iff, SetLike.mem_coe]
  exact ⟨hpC.1.trans hq, hf⟩

theorem lift (H : UniformisedCompactification.ChevalleyPointsOverGenericPoints) {A D κ : Type} [CommRing A] [CommRing D] [Field κ] [IsAlgClosed κ]
    (d : A →+* D) (hd : d.FiniteType) (P : Ideal D) [P.IsPrime] (χ : A →+* κ)
    (h : P.comap d = RingHom.ker χ) : ∃ ψ : D →+* κ, ψ.comp d = χ := by
  have hq : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  let m : A ⧸ RingHom.ker χ →+* D ⧸ P := Ideal.quotientMap P d h.ge
  let ρ : A ⧸ RingHom.ker χ →+* κ := Ideal.Quotient.lift _ χ fun a ha => ha
  have hρ : Function.Injective ρ := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hm : Function.Injective m := Ideal.quotientMap_injective' h.le
  let _ := m.toAlgebra
  have : FaithfulSMul (A ⧸ RingHom.ker χ) (D ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hm
  have : Algebra.FiniteType (A ⧸ RingHom.ker χ) (D ⧸ P) := by
    have h1 : (m.comp (Ideal.Quotient.mk _)).FiniteType := by
      rw [Ideal.quotientMap_comp_mk]
      exact (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp hd
    exact RingHom.FiniteType.of_comp_finiteType h1
  obtain ⟨r, hr, K⟩ := H (A ⧸ RingHom.ker χ) (D ⧸ P) 1 one_ne_zero
  obtain ⟨φ, -, hφ⟩ := K κ ρ ((map_ne_zero_iff _ hρ).2 hr)
  refine ⟨φ.comp (Ideal.Quotient.mk P), RingHom.ext fun a => ?_⟩
  exact congr($hφ (Ideal.Quotient.mk _ a))

theorem point (H : UniformisedCompactification.ChevalleyPointsOverGenericPoints) {S A : Type} [CommRing S] [IsDomain S] [Algebra S ℂ] [FaithfulSMul S ℂ]
    [CommRing A] (j : S →+* A) (hj : j.FiniteType) (p : Ideal A) [p.IsPrime] (hp : p.comap j = ⊥)
    (t : A) (ht : t ∉ p) : ∃ χ : A →+* ℂ, χ.comp j = algebraMap S ℂ ∧ p ≤ RingHom.ker χ ∧
      t ∉ RingHom.ker χ := by
  let m := (Ideal.Quotient.mk p).comp j
  have hm : Function.Injective m := (injective_iff_map_eq_zero m).2 fun a ha => by
    have h : a ∈ p.comap j := Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 ha)
    rwa [hp] at h
  let _ := m.toAlgebra
  have : FaithfulSMul S (A ⧸ p) := (faithfulSMul_iff_algebraMap_injective _ _).2 hm
  have : Algebra.FiniteType S (A ⧸ p) :=
    (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp hj
  obtain ⟨r, hr, K⟩ := H S (A ⧸ p) (Ideal.Quotient.mk p t)
    (fun h => ht (Ideal.Quotient.eq_zero_iff_mem.1 h))
  obtain ⟨φ, hφ, hc⟩ := K ℂ (algebraMap S ℂ)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective S ℂ)).2 hr)
  refine ⟨φ.comp (Ideal.Quotient.mk p), hc, fun a ha => ?_, fun h => hφ (RingHom.mem_ker.1 h)⟩
  exact RingHom.mem_ker.2 (by simp [Ideal.Quotient.eq_zero_iff_mem.2 ha])

section
variable {A C : Type} [CommRing A] [CommRing C] (q₁ q₂ : A →+* C) (G : Finset A)
def rel : Ideal C := Ideal.span (Set.range (fun a => q₁ a - q₂ a) ∪ q₁ '' (G : Set A))
def dm : A →+* C ⧸ rel q₁ q₂ G := (Ideal.Quotient.mk _).comp q₁

variable {q₁ q₂ G}
theorem dm_finiteType {S : Type} [CommRing S] {j : S →+* A} (h : (q₁.comp j).FiniteType) :
    (dm q₁ q₂ G).FiniteType :=
  (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp
    (RingHom.FiniteType.of_comp_finiteType h)

theorem exists_lift_quotient_character {K : Type} [CommRing K] {χ : A →+* K} (χ' : C →+* K) (h₁ : χ'.comp q₁ = χ)
    (h₂ : χ'.comp q₂ = χ) (hG : ∀ g ∈ G, χ g = 0) : ∃ ψ : C ⧸ rel q₁ q₂ G →+* K, ψ.comp (dm q₁ q₂ G) = χ := by
  have h : rel q₁ q₂ G ≤ RingHom.ker χ' := by
    refine Ideal.span_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, rfl⟩
      have e₁ := congr($h₁ a)
      have e₂ := congr($h₂ a)
      simp only [RingHom.comp_apply] at e₁ e₂
      simp [RingHom.mem_ker, e₁, e₂]
    · rintro _ ⟨g, hg, rfl⟩
      have e₁ := congr($h₁ g)
      simp only [RingHom.comp_apply] at e₁
      simpa [RingHom.mem_ker, e₁] using hG g hg
  exact ⟨Ideal.Quotient.lift _ χ' fun a ha => h ha, by
    rw [← h₁]; ext a; exact Ideal.Quotient.lift_mk (rel q₁ q₂ G) χ' fun a ha => h ha⟩

theorem comp_quotient_mk_comp_eq_of_comp_dm {K : Type} [CommRing K] {χ : A →+* K} (ψ : C ⧸ rel q₁ q₂ G →+* K)
    (h : ψ.comp (dm q₁ q₂ G) = χ) : (ψ.comp (Ideal.Quotient.mk _)).comp q₁ = χ ∧
      (ψ.comp (Ideal.Quotient.mk _)).comp q₂ = χ := by
  refine ⟨h, ?_⟩
  rw [← h]
  ext a
  have e : Ideal.Quotient.mk (rel q₁ q₂ G) (q₁ a - q₂ a) = 0 := Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.subset_span (Or.inl ⟨a, rfl⟩))
  rw [map_sub, sub_eq_zero] at e
  simp [dm, e]
end

end DerivedPatching.RingPointLifting

open DerivedPatching.RingPointLifting in
theorem DerivedPatching.ring_points_of_chevalley : UniformisedCompactification.ChevalleyPointsOverGenericPoints → UniformisedCompactification.ChevalleyFixedPointsOverBoundary := by
  intro H S _ _ _ _ _ A _ j G N _ C _ q₁ q₂ hj hq _ hC
  have : IsNoetherianRing A := by
    let _ := j.toAlgebra
    have : Algebra.FiniteType S A := hj
    exact Algebra.FiniteType.isNoetherianRing S A
  have ft : ∀ ν, (dm (q₁ ν) (q₂ ν) G).FiniteType := fun ν => dm_finiteType (hq ν)
  let T : Set (PrimeSpectrum A) := ⋃ ν, Set.range (comap (dm (q₁ ν) (q₂ ν) G))
  have hT : IsConstructible T := IsConstructible.iUnion fun ν =>
    isConstructible_range_comap (RingHom.FinitePresentation.of_finiteType.1 (ft ν))
  have hV : IsConstructible (zeroLocus (G : Set A)) := IsConstructible.of_compl
    ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible (isClosed_zeroLocus _).isOpen_compl)
  have hW := hV.sdiff hT
  have hW' := (isConstructible_comap_image (RingHom.FinitePresentation.of_finiteType.1 hj) hW).compl
  let η : PrimeSpectrum S := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∈ (comap j '' (zeroLocus (G : Set A) \ T))ᶜ := by
    rintro ⟨p, hp, hpη⟩
    obtain ⟨t, ht, K⟩ := gen hW p hp
    obtain ⟨χ, hχ, hle, ht'⟩ := point H j hj p.asIdeal (congrArg PrimeSpectrum.asIdeal hpη) t ht
    have hk := K ⟨RingHom.ker χ, RingHom.ker_isPrime χ⟩ hle ht'
    obtain ⟨ν, χ', h₁, h₂⟩ := hC χ hχ fun g hg => RingHom.mem_ker.1 (hk.1 hg)
    obtain ⟨ψ, hψ⟩ := exists_lift_quotient_character χ' h₁ h₂ fun g hg => RingHom.mem_ker.1 (hk.1 hg)
    refine hk.2 (Set.mem_iUnion.2 ⟨ν, ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩, ?_⟩)
    exact PrimeSpectrum.ext (by rw [← hψ]; exact RingHom.comap_ker _ _)
  obtain ⟨s, hs, K⟩ := gen hW' η hη
  refine ⟨s, hs, fun κ _ _ φ hφ χ hχ hG => ?_⟩
  let q : PrimeSpectrum A := ⟨RingHom.ker χ, RingHom.ker_isPrime χ⟩
  have hcq := K (comap j q) bot_le fun h => hφ (by rw [← hχ]; exact RingHom.mem_ker.1 h)
  have hqT : q ∈ T := by
    by_contra h
    exact hcq ⟨q, ⟨fun g hg => RingHom.mem_ker.2 (hG g hg), h⟩, rfl⟩
  obtain ⟨ν, P, hP⟩ := Set.mem_iUnion.1 hqT
  obtain ⟨ψ, hψ⟩ := lift H _ (ft ν) P.asIdeal χ (congrArg PrimeSpectrum.asIdeal hP)
  exact ⟨ν, _, (comp_quotient_mk_comp_eq_of_comp_dm ψ hψ).1, (comp_quotient_mk_comp_eq_of_comp_dm ψ hψ).2⟩

end
section
noncomputable section
namespace DerivedPatching.RegularSequenceDepth
theorem exReg {B : Type} [CommRing B] [IsNoetherianRing B] (I : Ideal B)
    (h : ∀ y, (∀ x ∈ I, x * y = 0) → y = 0) : ∃ a ∈ I, IsSMulRegular B a := by
  by_contra hc
  push Not at hc
  have hsub : (I : Set B) ⊆ ⋃ p ∈ associatedPrimes B B, (p : Set B) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    intro a ha
    have := hc a ha
    rw [isSMulRegular_iff_right_eq_zero_of_smul] at this
    push Not at this
    obtain ⟨x, h1, h2⟩ := this
    exact ⟨x, h2, h1⟩
  obtain ⟨P, hP, hle⟩ := (I.subset_union_prime_finite (associatedPrimes.finite B B) (f := id) 0 0
    fun _ h _ _ => h.1).1 hsub
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP
  obtain ⟨prime, x, rfl⟩ := hP
  have hx : x = 0 := h x fun y hy => by
    have := hle hy
    simpa [Submodule.mem_colon_singleton, mul_comm] using this
  exact prime.ne_top (by simp [hx])
theorem regQuot {B : Type} [CommRing B] (a : B) (c : B ⧸ Ideal.span {a}) (b : B)
    (hb : Ideal.Quotient.mk _ b = c) (h : IsSMulRegular (B ⧸ Ideal.span {a}) c) :
    IsSMulRegular (B ⧸ Ideal.span {a}) b := by
  intro x y hxy
  apply h
  subst hb
  simpa [Algebra.smul_def] using hxy
def cond {B C : Type} [CommRing B] [CommRing C] (m : B →+* C) (σ : C) : Ideal B where
  carrier := {b | m b * σ ∈ m.range}
  add_mem' := fun {a b} ha hb => by
    simpa [add_mul] using m.range.add_mem ha hb
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := fun c b hb => by
    simpa [mul_assoc] using m.range.mul_mem ⟨c, rfl⟩ hb
theorem dvdOne {B : Type} [CommRing B] {a b : B} (h1 : IsSMulRegular B a)
    (h2 : IsSMulRegular (B ⧸ Ideal.span {a}) b) (n : ℕ) : ∀ x, a ^ n ∣ b * x → a ^ n ∣ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rintro x ⟨w, hw⟩
    have hx : a ∣ x := by
      have e : b • (Ideal.Quotient.mk (Ideal.span {a}) x) = b • 0 := by
        rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hw, pow_succ']
        exact ⟨a ^ n * w, by ring⟩
      exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (h2 e))
    obtain ⟨x', rfl⟩ := hx
    have e : b * x' = a ^ n * w := h1 (by
      simp only [smul_eq_mul]; linear_combination hw)
    obtain ⟨v, rfl⟩ := ih x' ⟨w, e⟩
    exact ⟨v, by ring⟩
theorem dvdPow {B : Type} [CommRing B] {a b : B} (h1 : IsSMulRegular B a)
    (h2 : IsSMulRegular (B ⧸ Ideal.span {a}) b) (n k : ℕ) : ∀ x, a ^ n ∣ b ^ k * x → a ^ n ∣ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x h
    exact ih x (dvdOne h1 h2 n _ (by rwa [← mul_assoc, ← pow_succ']))
theorem algSurj {B C : Type} [CommRing B] [CommRing C] (m : B →+* C) (hm : Function.Injective m)
    {a₁ a₂ : B} (h1 : IsSMulRegular B a₁) (h2 : IsSMulRegular (B ⧸ Ideal.span {a₁}) a₂)
    (hC : ∀ t, m a₁ * t = 0 → t = 0) (σ : C) (hσ₁ : a₁ ∈ (cond m σ).radical)
    (hσ₂ : a₂ ∈ (cond m σ).radical) : σ ∈ m.range := by
  obtain ⟨n, x, hx⟩ := hσ₁
  obtain ⟨k, y, hy⟩ := hσ₂
  have e : a₂ ^ k * x = a₁ ^ n * y := hm (by
    simp only [map_mul, map_pow] at hx hy ⊢
    rw [hx, hy]; ring)
  obtain ⟨z, rfl⟩ := dvdPow h1 h2 n k x ⟨y, e⟩
  have hCn : ∀ (j : ℕ) t, m a₁ ^ j * t = 0 → t = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact fun t ht => ih t (hC _ (by rw [← ht]; ring))
  refine ⟨z, (sub_eq_zero.1 (hCn n _ ?_))⟩
  simp only [map_mul, map_pow] at hx
  linear_combination hx
theorem ring_depth_aux : UniformisedCompactification.RDepth := by
  intro B _ _ I h1 h2
  obtain ⟨a, ha, hr⟩ := RegularSequenceDepth.exReg I h1
  let J : Ideal (B ⧸ Ideal.span {a}) := I.map (Ideal.Quotient.mk _)
  have hJ : ∀ y, (∀ x ∈ J, x * y = 0) → y = 0 := by
    intro y hy
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (h2 a ha hr y fun x hx => ?_))
    have := hy _ (Ideal.mem_map_of_mem _ hx)
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
    exact Ideal.mem_span_singleton.1 this
  obtain ⟨c, hc, hcr⟩ := RegularSequenceDepth.exReg J hJ
  obtain ⟨b, hb, hbc⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc
  exact ⟨a, ha, b, hb, hr, RegularSequenceDepth.regQuot a c b hbc hcr⟩
end DerivedPatching.RegularSequenceDepth
end
end
section
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
namespace DerivedPatching.RegularSequenceDepth
variable {Z : Scheme.{0}} {U V W : Z.Opens}
abbrev rs (h : V ≤ U) : Γ(Z, U) →+* Γ(Z, V) := (Z.presheaf.map (homOfLE h).op).hom
theorem restrict_restrict_section₃ (h₁ : V ≤ U) (h₂ : W ≤ V) (s : Γ(Z, U)) : rs h₂ (rs h₁ s) = rs (h₂.trans h₁) s := by
  change (Z.presheaf.map (homOfLE h₁).op ≫ Z.presheaf.map (homOfLE h₂).op).hom s = _
  rw [← Functor.map_comp]; rfl
theorem sep {ι : Type} (V : ι → Z.Opens) (hV : ∀ i, V i ≤ U) (hc : U ≤ ⨆ i, V i) (s : Γ(Z, U))
    (h : ∀ i, rs (hV i) s = 0) : s = 0 :=
  Z.sheaf.eq_of_locally_eq' V U (fun i => homOfLE (hV i)) hc s 0 fun i => by
    have e := h i
    simp only [rs] at e
    erw [e, map_zero]
    rfl
theorem glue {ι : Type} (V : ι → Z.Opens) (hV : ∀ i, V i ≤ U) (hc : U ≤ ⨆ i, V i)
    (w : ∀ i, Γ(Z, V i))
    (h : ∀ i j, rs (inf_le_left : V i ⊓ V j ≤ V i) (w i) = rs inf_le_right (w j)) :
    ∃ t : Γ(Z, U), ∀ i, rs (hV i) t = w i :=
  (Z.sheaf.existsUnique_gluing' V U (fun i => homOfLE (hV i)) hc w h).exists
theorem isUnit_restrict_basicOpen (f : Γ(Z, U)) : IsUnit (rs (Z.basicOpen_le f) f) :=
  RingedSpace.isUnit_res_basicOpen _ f
theorem annZero (G : Finset Γ(Z, U)) (hc : (⨆ g ∈ G, Z.basicOpen g) = U) (y : Γ(Z, U))
    (h : ∀ x ∈ Ideal.span (G : Set Γ(Z, U)), x * y = 0) : y = 0 := by
  refine sep (fun g : G => Z.basicOpen g.1) (fun g => Z.basicOpen_le _)
    (hc.ge.trans (iSup₂_le fun g hg => le_iSup (fun i : G => Z.basicOpen i.1) ⟨g, hg⟩)) y fun g => ?_
  have h2 := congrArg (rs (Z.basicOpen_le g.1)) (h g.1 (Ideal.subset_span g.2))
  rw [map_mul, map_zero] at h2
  exact (isUnit_restrict_basicOpen g.1).mul_right_eq_zero.1 h2
theorem divGlue (G : Finset Γ(Z, U)) (hc : (⨆ g ∈ G, Z.basicOpen g) = U) (a : Γ(Z, U))
    (ha : IsSMulRegular Γ(Z, U) a) (y : Γ(Z, U))
    (hy : ∀ x ∈ Ideal.span (G : Set Γ(Z, U)), a ∣ x * y) : a ∣ y := by
  have cov : U ≤ ⨆ g : G, Z.basicOpen g.1 :=
    hc.ge.trans (iSup₂_le fun g hg => le_iSup (fun i : G => Z.basicOpen i.1) ⟨g, hg⟩)
  choose z hz using fun g : G => hy g.1 (Ideal.subset_span g.2)
  have hzz : ∀ g h : G, h.1 * z g = g.1 * z h := fun g h => ha (by
    simp only [smul_eq_mul]; linear_combination (-h.1) * hz g + g.1 * hz h)
  have ex : ∀ g : G, ∃ w : Γ(Z, Z.basicOpen g.1),
      rs (Z.basicOpen_le g.1) g.1 * w = rs (Z.basicOpen_le g.1) (z g) := fun g => by
    obtain ⟨c, hc'⟩ := (isUnit_restrict_basicOpen g.1).exists_right_inv
    exact ⟨c * rs _ (z g), by rw [← mul_assoc, hc', one_mul]⟩
  choose w hw using ex
  obtain ⟨t, ht⟩ := glue (fun g : G => Z.basicOpen g.1) (fun g => Z.basicOpen_le _) cov w
    fun g h => by
      have l₁ : Z.basicOpen g.1 ⊓ Z.basicOpen h.1 ≤ Z.basicOpen g.1 := inf_le_left
      have l₂ : Z.basicOpen g.1 ⊓ Z.basicOpen h.1 ≤ Z.basicOpen h.1 := inf_le_right
      have lU := l₁.trans (Z.basicOpen_le g.1)
      have e₁ := congrArg (rs l₁) (hw g)
      have e₂ := congrArg (rs l₂) (hw h)
      have e₃ := congrArg (rs lU) (hzz g h)
      have uA := (isUnit_restrict_basicOpen g.1).map (rs l₁)
      have uB := (isUnit_restrict_basicOpen h.1).map (rs l₂)
      rw [map_mul, restrict_restrict_section₃, restrict_restrict_section₃] at e₁ e₂
      rw [map_mul, map_mul] at e₃
      rw [restrict_restrict_section₃] at uA uB
      refine (uA.mul uB).mul_left_cancel ?_
      linear_combination rs lU h.1 * e₁ - rs lU g.1 * e₂ + e₃
  refine ⟨t, (sub_eq_zero.1 (sep (fun g : G => Z.basicOpen g.1) (fun g => Z.basicOpen_le _) cov
    (y - a * t) fun g => ?_))⟩
  have e := congrArg (rs (Z.basicOpen_le g.1)) (hz g)
  rw [map_mul, map_mul] at e
  rw [map_sub, map_mul, ht]
  refine (isUnit_restrict_basicOpen g.1).mul_left_cancel ?_
  linear_combination e - rs _ a * hw g
theorem locReg {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : R)
    (hl : letI := φ.toAlgebra; IsLocalization.Away g S) (a : R) (ha : IsSMulRegular R a) (t : S)
    (h : φ a * t = 0) : t = 0 := by
  let _ := φ.toAlgebra
  have := hl
  have u := IsLocalization.Away.algebraMap_isUnit (S := S) g
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (S := S) g t
  have h1 : algebraMap R S (a * b) = algebraMap R S 0 := by
    rw [map_mul, ← hb, map_zero, ← mul_assoc]
    erw [h]
    rw [zero_mul]
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (S := S) g h1
  have h2 : g ^ k * b = 0 := ha (by simp only [smul_eq_mul, mul_zero] at hk ⊢; linear_combination hk)
  have h3 : algebraMap R S b = 0 := by
    have := congrArg (algebraMap R S) h2
    rw [map_mul, map_pow, map_zero] at this
    exact (u.pow k).mul_right_eq_zero.1 this
  rw [h3] at hb
  exact (u.pow n).mul_left_eq_zero.1 hb
theorem locZero {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : R)
    (hl : letI := φ.toAlgebra; IsLocalization.Away g S) (b : R) (h : φ b = 0) :
    ∃ n : ℕ, g ^ n * b = 0 := by
  let _ := φ.toAlgebra
  have := hl
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := S) (a := b) (b := 0) g
    (by rw [map_zero]; exact h)
  exact ⟨n, by simpa using hn⟩
theorem locSurj {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : R)
    (hl : letI := φ.toAlgebra; IsLocalization.Away g S) (t : S) :
    ∃ (n : ℕ) (b : R), t * φ g ^ n = φ b := by
  let _ := φ.toAlgebra
  have := hl
  exact IsLocalization.Away.surj (S := S) g t
section
variable {B : Type} [CommRing B] (m : B →+* Γ(Z, U)) (G : Finset B)
  (hc : (⨆ g ∈ G, Z.basicOpen (m g)) = U)
  (hl : ∀ g ∈ G, letI := ((Z.presheaf.map (homOfLE (Z.basicOpen_le (m g))).op).hom.comp m).toAlgebra
      IsLocalization.Away g Γ(Z, Z.basicOpen (m g)))
include hl
theorem mInj {a : B} (ha : a ∈ Ideal.span (G : Set B)) (hr : IsSMulRegular B a) :
    Function.Injective m := by
  refine (injective_iff_map_eq_zero m).2 fun b hb => ?_
  have hs : Ideal.span (G : Set B) ≤ Ideal.radical (LinearMap.ker (LinearMap.toSpanSingleton B B b)) :=
    Ideal.span_le.2 fun g hg => by
      obtain ⟨n, hn⟩ := locZero _ g (hl g hg) b (by simp [hb])
      exact ⟨n, by simpa using hn⟩
  obtain ⟨n, hn⟩ := hs ha
  exact (hr.pow n) (by simpa using hn)
include hc
theorem mReg {a : B} (hr : IsSMulRegular B a) (t : Γ(Z, U)) (h : m a * t = 0) : t = 0 := by
  refine sep (fun g : G => Z.basicOpen (m g.1)) (fun g => Z.basicOpen_le _)
    (hc.ge.trans (iSup₂_le fun g hg => le_iSup (fun i : G => Z.basicOpen (m i.1)) ⟨g, hg⟩)) t
    fun g => locReg _ g.1 (hl g.1 g.2) a hr _ ?_
  have := congrArg (rs (Z.basicOpen_le (m g.1))) h
  rwa [map_mul, map_zero] at this
omit hc
theorem powCond (hU : IsCompact (U : Set Z)) (σ : Γ(Z, U)) :
    Ideal.span (G : Set B) ≤ (cond m σ).radical :=
  Ideal.span_le.2 fun g hg => by
    obtain ⟨n, b, hb⟩ := locSurj _ g (hl g hg) (rs (Z.basicOpen_le (m g)) σ)
    have H : rs (Z.basicOpen_le (m g)) (σ * m g ^ n - m b) = 0 := by
      rw [map_sub, map_mul, map_pow]
      exact sub_eq_zero.2 hb
    obtain ⟨k, hk⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Z hU
      (σ * m g ^ n - m b) (m g) H
    refine ⟨k + n, g ^ k * b, ?_⟩
    simp only [map_mul, map_pow, pow_add]
    linear_combination -hk
end
end DerivedPatching.RegularSequenceDepth
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace SpreadingOut₂
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

structure Gd (Γ : Subgroup (GL RankFourIndex F)) (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (k : ℕ) (f : Frame₃ F → ℂ) : Prop where
  mf : IsHermitianModularForm Γ k f
  mod : HasModerateGrowth₂ Λ k f
  bv : HasBoundaryValues₂ f

theorem peterssonFactor_nonneg₂ {Z : Frame₃ F} (h : IsNeg Z) : 0 ≤ petF Z :=
  Finset.prod_nonneg fun w _ => (Complex.pos_iff.1 (h w).det_pos).1.le

theorem dif_mul {f g : Frame₃ F → ℂ} {s : Set (Frame₃ F)} {x : Frame₃ F} (hf : DifferentiableWithinAt ℂ f s x)
    (hg : DifferentiableWithinAt ℂ g s x) : DifferentiableWithinAt ℂ (fun Z => f Z * g Z) s x := by
  letI : NormedAddCommGroup (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedAddCommGroup
  letI : NormedSpace ℂ (Matrix RankFourIndex (Fin 2) ℂ) := Matrix.normedSpace
  exact DifferentiableWithinAt.mul hf hg

variable {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)}

theorem goodForm_const₂ (c : ℂ) (k : ℕ) (hc : k = 0 ∨ c = 0) : Gd Γ Λ k fun _ => c := by
  refine ⟨⟨differentiableOn_const _, fun Z h _ _ => ?_, fun _ _ _ _ => rfl⟩,
    ⟨‖c‖ ^ 2, 0, fun Z _ H _ _ => ?_⟩, fun _ _ => ⟨fun _ => c, differentiableOn_const _, fun _ _ _ => tendsto_const_nhds⟩⟩
  · rcases hc with rfl | rfl <;> simp
  · rcases hc with rfl | rfl <;> simp

theorem goodForm_mul₂ {k k' : ℕ} {f g : Frame₃ F → ℂ} (hf : Gd Γ Λ k f) (hg : Gd Γ Λ k' g) :
    Gd Γ Λ (k + k') fun Z => f Z * g Z := by
  obtain ⟨C, c, h⟩ := hf.mod
  obtain ⟨C', c', h'⟩ := hg.mod
  refine ⟨⟨fun Z hZ => dif_mul (hf.mf.hol Z hZ) (hg.mf.hol Z hZ), fun Z e hZ he => ?_, fun γ hγ Z hZ => ?_⟩,
    ⟨C * C', c + c', fun Z hZ H hH hv => ?_⟩, fun γ hγ => ?_⟩
  · rw [← hf.mf.hom Z e hZ he, ← hg.mf.hom Z e hZ he]
    ring
  · rw [hf.mf.inv γ hγ Z hZ, hg.mf.inv γ hγ Z hZ]
  · have hp := peterssonFactor_nonneg₂ hZ
    have h1 := h Z hZ H hH hv
    have h2 := h' Z hZ H hH hv
    have e : ‖f Z * g Z‖ ^ 2 * petF Z ^ (k + k') = (‖f Z‖ ^ 2 * petF Z ^ k) * (‖g Z‖ ^ 2 * petF Z ^ k') := by
      rw [norm_mul]; ring
    have hH0 : 0 < H := by linarith
    rw [e, Real.rpow_add hH0]
    have := mul_le_mul h1 h2 (by positivity) ((by positivity : 0 ≤ ‖f Z‖ ^ 2 * petF Z ^ k).trans h1)
    linarith
  · obtain ⟨v, hv, hl⟩ := hf.bv γ hγ
    obtain ⟨v', hv', hl'⟩ := hg.bv γ hγ
    exact ⟨fun δ => v δ * v' δ, hv.mul hv', fun ζ δ hs => (hl ζ δ hs).mul (hl' ζ δ hs)⟩

theorem goodForm_pow₂ {k : ℕ} {f : Frame₃ F → ℂ} (hf : Gd Γ Λ k f) (e : ℕ) : Gd Γ Λ (e * k) fun Z => f Z ^ e := by
  induction e with
  | zero => simpa using goodForm_const₂ (Γ := Γ) (Λ := Λ) 1 0 (Or.inl rfl)
  | succ e ih =>
    have := goodForm_mul₂ ih hf
    simpa [pow_succ, Nat.succ_mul] using this

structure IsNonvanishingFamily₂ (k : ℕ) {ι : Type} (f : ι → Frame₃ F → ℂ) : Prop where
  int : ∀ Z, IsNeg Z → ∃ i, f i Z ≠ 0
  boundary₂ : ∀ g : GL RankFourIndex F, IsUni g → ∀ ζ δ, IsStandardSeq ζ δ →
    ∃ i, ¬ Tendsto (fun m => f i (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0)
  low : ∃ c : ℝ, 0 < c ∧ ∀ Z, IsNeg Z → ∃ i, c ≤ ‖f i Z‖ ^ 2 * petF Z ^ k

theorem tendsto_of_pow {x : ℕ → ℂ} {p : ℕ} (h : Tendsto (fun m => x m ^ p) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε ^ p) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have := hN m hm
  simp only [dist_zero_right, norm_pow] at this ⊢
  exact lt_of_pow_lt_pow_left₀ p hε.le this

theorem isNonvanishingFamily_pow₂ {k p : ℕ} {ι : Type} {f : ι → Frame₃ F → ℂ} (h : IsNonvanishingFamily₂ k f) (hp : p ≠ 0) :
    IsNonvanishingFamily₂ (p * k) fun i Z => f i Z ^ p := by
  obtain ⟨c, hc, hl⟩ := h.low
  refine ⟨fun Z hZ => ?_, fun g hg ζ δ hs => ?_, c ^ p, by positivity, fun Z hZ => ?_⟩
  · obtain ⟨i, hi⟩ := h.int Z hZ
    exact ⟨i, pow_ne_zero _ hi⟩
  · obtain ⟨i, hi⟩ := h.boundary₂ g hg ζ δ hs
    exact ⟨i, fun h' => hi (tendsto_of_pow h')⟩
  · obtain ⟨i, hi⟩ := hl Z hZ
    refine ⟨i, ?_⟩
    have := pow_le_pow_left₀ hc.le hi p
    calc c ^ p ≤ _ := this
      _ = _ := by rw [norm_pow]; ring

theorem isNonvanishingFamily_of_subfamily {k : ℕ} {ι κ : Type} {f : ι → Frame₃ F → ℂ} {g : κ → Frame₃ F → ℂ} (h : IsNonvanishingFamily₂ k f)
    (e : ∀ i, ∃ i', g i' = f i) : IsNonvanishingFamily₂ k g := by
  choose r hr using e
  obtain ⟨c, hc, hl⟩ := h.low
  refine ⟨fun Z hZ => ?_, fun γ hγ ζ δ hs => ?_, c, hc, fun Z hZ => ?_⟩
  · obtain ⟨i, hi⟩ := h.int Z hZ
    exact ⟨r i, by rwa [hr]⟩
  · obtain ⟨i, hi⟩ := h.boundary₂ γ hγ ζ δ hs
    exact ⟨r i, by rwa [hr]⟩
  · obtain ⟨i, hi⟩ := hl Z hZ
    exact ⟨r i, by rwa [hr]⟩

theorem isFormFamilyWithoutCommonZero_of_goodForm {k M n : ℕ} {f : Fin M → Frame₃ F → ℂ} (hA : Arith Γ Λ n) (hg : ∀ i, Gd Γ Λ k (f i)) (h : IsNonvanishingFamily₂ k f) :
    IsFormFamilyWithoutCommonZero Γ k f :=
  ⟨fun i => (hg i).mf, ⟨Λ, hA.fg, hA.span, fun i => (hg i).mod⟩, fun i => (hg i).bv, h.int, h.boundary₂, h.low⟩
end SpreadingOut₂
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In PullbackCoverOpen ev evB wt)
noncomputable section
namespace UniformisedCompactification
namespace SpreadingOut₂
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a)

structure IsSectionWithGoodForms₂ (m : ℕ) (s : LocalSectionFamily₂ ω a) (φ : u.J → Frame₃ F → ℂ) : Prop where
  sec : ω.Sec a m s
  rep : u.Rep m s φ
  gd : ∀ j, Gd (u.Γ j) (u.Λ j) (2 * m) (φ j)

variable {u}
theorem isSectionWithGoodForms_mul₂ {m m' : ℕ} {s s' : LocalSectionFamily₂ ω a} {φ φ' : u.J → Frame₃ F → ℂ} (h : IsSectionWithGoodForms₂ u m s φ) (h' : IsSectionWithGoodForms₂ u m' s' φ') :
    IsSectionWithGoodForms₂ u (m + m') (s * s') fun j Z => φ j Z * φ' j Z := by
  refine ⟨UnitarySimilitudeShimura.AutomorphicAmpleness.sc_mul m m' s s' h.sec h'.sec, fun i j Z hh hZ => ?_, fun j => ?_⟩
  · rw [Pi.mul_apply, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul, h.rep i j Z hh hZ, h'.rep i j Z hh hZ, pow_add]
    ring
  · rw [mul_add]
    exact goodForm_mul₂ (h.gd j) (h'.gd j)

theorem isSectionWithGoodForms_pow₂ {m : ℕ} {s : LocalSectionFamily₂ ω a} {φ : u.J → Frame₃ F → ℂ} (h : IsSectionWithGoodForms₂ u m s φ) (e : ℕ) :
    IsSectionWithGoodForms₂ u ((e + 1) * m) (s ^ (e + 1)) fun j Z => φ j Z ^ (e + 1) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have := isSectionWithGoodForms_mul₂ ih h
    rw [← Nat.succ_mul, ← pow_succ] at this
    simpa only [← pow_succ] using this

variable (u) in
def Cl (m₀ m : ℕ) : Set (LocalSectionFamily₂ ω a) := {s | ∃ φ, IsSectionWithGoodForms₂ u (m * m₀) s φ}

theorem stab [IsAffineHom a] {n : ℕ} (hs : SmoothOfRelativeDimension n f) (m₀ : ℕ) :
    ∃ (e : ℕ) (T : Set (LocalSectionFamily₂ ω a)) (p : T → u.J → Frame₃ F → ℂ), T.Finite ∧ (∀ t : T, IsSectionWithGoodForms₂ u (wt e * m₀) t.1 (p t)) ∧
      ∀ j j' Z Z', IsNeg Z → IsNeg Z' → (∀ t t' : T, p t j Z * p t' j' Z' = p t' j Z * p t j' Z') →
        ∀ e' ≥ e, ∀ s s' φ φ', IsSectionWithGoodForms₂ u (wt e' * m₀) s φ → IsSectionWithGoodForms₂ u (wt e' * m₀) s' φ' →
          φ j Z * φ' j' Z' = φ' j Z * φ j' Z' := by
  have hsm := hs.smooth
  let _ : ∀ i, Algebra ℂ Γ(Y, PullbackCoverOpen ω a i) := fun i => UnitarySimilitudeShimura.AutomorphicAmpleness.algOn f _
  have hA : ∀ i, algebraMap ℂ Γ(Y, PullbackCoverOpen ω a i) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f (PullbackCoverOpen ω a i) := fun i => rfl
  have _ : ∀ i, Algebra.FiniteType ℂ Γ(Y, PullbackCoverOpen ω a i) := fun i => by
    have sm : Algebra.Smooth ℂ Γ(Y, PullbackCoverOpen ω a i) := UnitarySimilitudeShimura.AutomorphicAmpleness.rho_smooth hsm ((ω.aff i).preimage a)
    infer_instance
  obtain ⟨e, T, hfin, hT, -, hB⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.stab_fin (A := fun i => Γ(Y, PullbackCoverOpen ω a i)) (Cl u m₀)
    (fun m m' s s' ⟨φ, h⟩ ⟨φ', h'⟩ => ⟨_, by rw [add_mul]; exact isSectionWithGoodForms_mul₂ h h'⟩)
  choose p hp using fun t : T => hT t.2
  refine ⟨e, T, p, hfin, hp, fun j j' Z Z' hZ hZ' hrel e' he' s s' φ φ' hs₁ hs₂ => ?_⟩
  let y : ComplexPointsOver f := ⟨u.π j Z, u.ovr j Z hZ⟩
  let y' : ComplexPointsOver f := ⟨u.π j' Z', u.ovr j' Z' hZ'⟩
  obtain ⟨i, hy⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_mem_pullbackCoverOpen ω a y
  obtain ⟨i', hy'⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_mem_pullbackCoverOpen ω a y'
  have v₁ : ∀ m (t : LocalSectionFamily₂ ω a) ψ, u.Rep m t ψ → evB (hA i) y hy (t i) = ψ j Z * u.φ i j Z ^ m := fun m t ψ h => by
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of _ hy]
    exact h i j Z hy hZ
  have v₂ : ∀ m (t : LocalSectionFamily₂ ω a) ψ, u.Rep m t ψ → evB (hA i') y' hy' (t i') = ψ j' Z' * u.φ i' j' Z' ^ m := fun m t ψ h => by
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of _ hy']
    exact h i' j' Z' hy' hZ'
  have n₁ : u.φ i j Z ≠ 0 := u.φ_ne i j Z hZ (by rw [Scheme.Hom.comp_preimage]; exact hy)
  have n₂ : u.φ i' j' Z' ≠ 0 := u.φ_ne i' j' Z' hZ' (by rw [Scheme.Hom.comp_preimage]; exact hy')
  have h1 := hB i i' (evB (hA i) y hy) (evB (hA i') y' hy') (fun t ht t' ht' => by
    have := hrel ⟨t, ht⟩ ⟨t', ht'⟩
    rw [v₁ _ _ _ (hp ⟨t, ht⟩).rep, v₂ _ _ _ (hp ⟨t', ht'⟩).rep, v₁ _ _ _ (hp ⟨t', ht'⟩).rep,
      v₂ _ _ _ (hp ⟨t, ht⟩).rep]
    linear_combination (u.φ i j Z ^ (wt e * m₀) * u.φ i' j' Z' ^ (wt e * m₀)) * this)
    e' he' s ⟨φ, hs₁⟩ s' ⟨φ', hs₂⟩
  rw [v₁ _ _ _ hs₁.rep, v₂ _ _ _ hs₂.rep, v₁ _ _ _ hs₂.rep, v₂ _ _ _ hs₁.rep] at h1
  have hc : u.φ i j Z ^ (wt e' * m₀) * u.φ i' j' Z' ^ (wt e' * m₀) ≠ 0 := mul_ne_zero (pow_ne_zero _ n₁) (pow_ne_zero _ n₂)
  exact mul_left_cancel₀ hc (by linear_combination h1)

section
variable [IsQuasiCompactSeparated Y] [SmoothOfRelativeDimension (domainDim F) f] [IsAffineHom a]

theorem exists_isSectionWithGoodForms_eisenstein₂ (he : EisensteinSeriesAreSections) (hae : EisensteinSeriesBoundaryValues) (hS : SiegAll F) (j : u.J) (L : Matrix RankFourIndex (Fin 2) F) (m : ℕ)
    (hL : IsSemi L) (hk : IsWt (2 * m)) : ∃ s φ, IsSectionWithGoodForms₂ u m s φ ∧ φ j = poincareEisenstein (u.Γ j) L (2 * m) ∧ ∀ j', j' ≠ j → φ j' = 0 := by
  obtain ⟨s, h1, h2⟩ := he F X Y f ω a u hS j L m hL hk
  refine ⟨s, _, ⟨h1, h2, fun j' => ?_⟩, ?_, fun j' e => ?_⟩
  · by_cases e : j' = j
    · subst e
      have := hae F hS (u.Γ j') (u.Λ j') u.n L (2 * m) (u.ari j') hL hk
      simpa using (⟨this.1, this.2.1, this.2.2.1⟩ : Gd (u.Γ j') (u.Λ j') (2 * m) (poincareEisenstein (u.Γ j') L (2 * m)))
    · simpa [e] using goodForm_const₂ (Γ := u.Γ j') (Λ := u.Λ j') 0 (2 * m) (Or.inr rfl)
  · funext Z
    simp
  · funext Z
    simp [e]

theorem comp (he : EisensteinSeriesAreSections) (hae : EisensteinSeriesBoundaryValues) (hf : SeriesFamilyNoCommonZero) (hS : SiegAll F) (j : u.J) :
    ∃ (m M : ℕ) (s : Fin M → LocalSectionFamily₂ ω a) (φ : Fin M → u.J → Frame₃ F → ℂ), 0 < m ∧ (∀ i, IsSectionWithGoodForms₂ u m (s i) (φ i)) ∧
      IsNonvanishingFamily₂ (2 * m) fun i => φ i j := by
  obtain ⟨M, K, L, k, hK, ⟨m, rfl⟩, hk, hfam⟩ := hf F hS (u.Γ j) (u.Λ j) u.n (u.ari j) 2 two_pos
  have key : ∀ i, ∃ s φ, IsSectionWithGoodForms₂ u m s φ ∧ φ j = fun Z => poincareEisenstein (u.Γ j) (L i) (k i) Z ^ (2 * m / k i) := fun i => by
    obtain ⟨hL, ⟨⟨r, hr⟩, hlt⟩, ⟨p, hp⟩⟩ := hk i
    have e2 : k i = 2 * r := by omega
    obtain ⟨s₀, φ₀, h, h₁, -⟩ := exists_isSectionWithGoodForms_eisenstein₂ (u := u) he hae hS j (L i) r hL (e2 ▸ ⟨⟨r, hr⟩, hlt⟩)
    rw [e2] at hp
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by
      have : p ≠ 0 := by rintro rfl; omega
      omega⟩
    have hm : (p' + 1) * r = m := by
      have : 2 * ((p' + 1) * r) = 2 * m := by rw [hp]; ring
      omega
    refine ⟨_, _, hm ▸ isSectionWithGoodForms_pow₂ h p', ?_⟩
    funext Z
    have hd : 2 * m / k i = p' + 1 := by
      rw [e2, hp]
      exact Nat.mul_div_cancel_left _ (by omega)
    rw [hd, h₁, e2]
  choose s φ hs hφ using key
  refine ⟨m, M, s, φ, by omega, hs, ?_⟩
  have : (fun i => φ i j) = fun i Z => poincareEisenstein (u.Γ j) (L i) (k i) Z ^ (2 * m / k i) := funext hφ
  rw [this]
  exact ⟨hfam.int, hfam.boundary₂, hfam.low⟩

theorem sep (he : EisensteinSeriesAreSections) (hae : EisensteinSeriesBoundaryValues) (hs : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], InteriorNonvanishingSeparation₂ F)
    (hS : SiegAll F) {m₀ : ℕ} (e : ℕ) (hm : 0 < m₀) (j j' : u.J) (Z Z' : Frame₃ F) (hZ : IsNeg Z) (hZ' : IsNeg Z')
    (h : ∀ e' ≥ e, ∀ s s' φ φ', IsSectionWithGoodForms₂ u (wt e' * m₀) s φ → IsSectionWithGoodForms₂ u (wt e' * m₀) s' φ' →
      φ j Z * φ' j' Z' = φ' j Z * φ j' Z') : u.π j Z = u.π j' Z' := by
  by_contra hne
  have key : ∀ k₀ : ℕ, ∃ e' ≥ e, k₀ ≤ 2 * (wt e' * m₀) ∧ IsWt (2 * (wt e' * m₀)) := fun k₀ => by
    have h1 : e + k₀ + 12 + 1 ≤ wt (e + k₀ + 12) := Nat.self_le_factorial _
    have h2 : wt (e + k₀ + 12) ≤ wt (e + k₀ + 12) * m₀ := Nat.le_mul_of_pos_right _ hm
    exact ⟨e + k₀ + 12, by omega, by omega, ⟨_, two_mul _⟩, by omega⟩
  by_cases hj : j = j'
  · subst hj
    have hno : ¬ ∃ γ ∈ u.Γ j, ∃ h, detProd h ≠ 0 ∧ Z' = changeFrame₃ (actF γ.val Z) h := fun hx =>
      hne ((u.eq_iff j j Z Z' hZ hZ').2 ⟨rfl, hx⟩)
    obtain ⟨L, L', hL, hL', k₀, hk⟩ := (hs F (u.Γ j) (u.Λ j) u.n (u.ari j) Z hZ).2 Z' hZ' hno
    obtain ⟨e', he', h1, h2⟩ := key k₀
    obtain ⟨s, φ, hs₁, a₁, -⟩ := exists_isSectionWithGoodForms_eisenstein₂ (u := u) he hae hS j L _ hL h2
    obtain ⟨s', φ', hs₂, a₂, -⟩ := exists_isSectionWithGoodForms_eisenstein₂ (u := u) he hae hS j L' _ hL' h2
    have := h e' he' s s' φ φ' hs₁ hs₂
    rw [a₁, a₂] at this
    exact hk _ h1 h2 (by linear_combination this)
  · obtain ⟨L, hL, k₁, hk₁⟩ := (hs F (u.Γ j) (u.Λ j) u.n (u.ari j) Z hZ).1
    obtain ⟨L', hL', k₂, hk₂⟩ := (hs F (u.Γ j') (u.Λ j') u.n (u.ari j') Z' hZ').1
    obtain ⟨e', he', h1, h2⟩ := key (k₁ + k₂)
    obtain ⟨s, φ, hs₁, a₁, -⟩ := exists_isSectionWithGoodForms_eisenstein₂ (u := u) he hae hS j L _ hL h2
    obtain ⟨s', φ', hs₂, a₂, b₂⟩ := exists_isSectionWithGoodForms_eisenstein₂ (u := u) he hae hS j' L' _ hL' h2
    have := h e' he' s s' φ φ' hs₁ hs₂
    rw [a₁, a₂, b₂ j hj] at this
    simp only [Pi.zero_apply, zero_mul] at this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hk₁ _ (by omega) h2 h0
    · exact hk₂ _ (by omega) h2 h0
end
end SpreadingOut₂
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (wt)
noncomputable section
namespace UniformisedCompactification
namespace SpreadingOut₂
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} {u : Unif F f ω a}

theorem assemble {I : Type} [Fintype I] {k : ℕ} (hk : 0 < k) (S : I → LocalSectionFamily₂ ω a) (Φ : I → u.J → Frame₃ F → ℂ)
    (hSF : ∀ i, IsSectionWithGoodForms₂ u k (S i) (Φ i)) (hFC : ∀ j, IsNonvanishingFamily₂ (2 * k) fun i => Φ i j)
    (hsp : ∀ j j' Z Z', IsNeg Z → IsNeg Z' → (∀ i i', Φ i j Z * Φ i' j' Z' = Φ i' j Z * Φ i j' Z') →
      u.π j Z = u.π j' Z') : ∃ k M s φ, u.Fam k M s φ := by
  let E := Fintype.equivFin I
  refine ⟨k, Fintype.card I, fun i => S (E.symm i), fun i => Φ (E.symm i), hk, fun i => (hSF _).sec,
    fun i => (hSF _).rep, fun j => isFormFamilyWithoutCommonZero_of_goodForm (u.ari j) (fun i => (hSF _).gd j) (isNonvanishingFamily_of_subfamily (hFC j) fun i => ⟨E i, by simp⟩),
    fun t => Set.Subsingleton.finite ?_⟩
  rintro y ⟨j, Z, c, hZ, rfl, h⟩ y' ⟨j', Z', c', hZ', rfl, h'⟩
  refine hsp j j' Z Z' hZ hZ' fun i i' => ?_
  have a₁ := h (E i)
  have a₂ := h (E i')
  have b₁ := h' (E i)
  have b₂ := h' (E i')
  simp only [Equiv.symm_apply_apply] at a₁ a₂ b₁ b₂
  rw [a₁, a₂, b₁, b₂]
  ring
end SpreadingOut₂
open SpreadingOut₂ in
theorem existsSectionFamily_of_series (he : EisensteinSeriesAreSections) (hae : EisensteinSeriesBoundaryValues) (hf : SeriesFamilyNoCommonZero)
    (hs : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], InteriorNonvanishingSeparation₂ F) : ExistsSectionFamily := by
  intro F _ _ _ X Y _ f _ ω a _ u hS
  have hsm : SmoothOfRelativeDimension (domainDim F) f := inferInstance
  choose m M s φ hm hsf hfc using comp (u := u) he hae hf hS
  have hm₀ : 0 < ∏ j, m j := Finset.prod_pos fun j _ => hm j
  generalize hd : ∏ j, m j = m₀ at hm₀
  have hq : ∀ j, m₀ / m j * m j = m₀ := fun j =>
    Nat.div_mul_cancel (hd ▸ Finset.dvd_prod_of_mem m (Finset.mem_univ j))
  obtain ⟨e, T, p, hfin, hp, hsep⟩ := stab (u := u) hsm m₀
  have hW : 0 < wt e := Nat.factorial_pos _
  have hr : ∀ j, ∃ r, r + 1 = wt e * (m₀ / m j) := fun j => by
    have h1 : 0 < m₀ / m j := Nat.pos_of_ne_zero fun h0 => by
      have := hq j
      rw [h0, zero_mul] at this
      omega
    exact ⟨wt e * (m₀ / m j) - 1, Nat.sub_add_cancel (Nat.mul_pos hW h1)⟩
  choose r hr using hr
  have hw : ∀ j, (r j + 1) * m j = wt e * m₀ := fun j => by rw [hr, mul_assoc, hq]
  have _ : Fintype T := hfin.fintype
  refine assemble (u := u) (I := (Σ j, Fin (M j)) ⊕ T) (k := wt e * m₀) (Nat.mul_pos hW hm₀)
    (Sum.elim (fun x => s x.1 x.2 ^ (r x.1 + 1)) fun t => t.1)
    (Sum.elim (fun x j Z => φ x.1 x.2 j Z ^ (r x.1 + 1)) p) ?_ (fun j => ?_) fun j j' Z Z' hZ hZ' h => ?_
  · rintro (⟨j, i⟩ | t)
    · have := isSectionWithGoodForms_pow₂ (hsf j i) (r j)
      rw [hw j] at this
      exact this
    · exact hp t
  · have := isNonvanishingFamily_pow₂ (hfc j) (Nat.succ_ne_zero (r j))
    rw [show (r j).succ * (2 * m j) = 2 * (wt e * m₀) by rw [← hw j, Nat.succ_eq_add_one]; ring] at this
    exact isNonvanishingFamily_of_subfamily this fun i => ⟨Sum.inl ⟨j, i⟩, rfl⟩
  · exact sep (u := u) he hae hs hS e hm₀ j j' Z Z' hZ hZ'
      (hsep j j' Z Z' hZ hZ' fun t t' => h (Sum.inr t) (Sum.inr t'))
end UniformisedCompactification
end
end
section
open AlgebraicGeometry
noncomputable section
namespace DerivedPatching
theorem ring_depth_holds : UniformisedCompactification.RDepth := RegularSequenceDepth.ring_depth_aux
theorem hartogsDepthOfQuasiAffineRing_holds : UniformisedCompactification.HartogsDepthOfQuasiAffineRing := fun _ _ _ G _ hc =>
  ⟨RegularSequenceDepth.annZero G hc, fun a _ hr y hy => RegularSequenceDepth.divGlue G hc a hr y hy⟩
theorem hartogsExtension_holds : UniformisedCompactification.HartogsExtension := fun _ _ _ _ _ m G _ _ hU hc hl h₁ h₂ r₁ r₂ =>
  have hm := RegularSequenceDepth.mInj m G hl h₁ r₁
  ⟨hm, fun σ => RegularSequenceDepth.algSurj m hm r₁ r₂ (RegularSequenceDepth.mReg m G hc hl r₁) σ
    (RegularSequenceDepth.powCond m G hl hU σ h₁) (RegularSequenceDepth.powCond m G hl hU σ h₂)⟩
end DerivedPatching
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace DerivedPatching.NoetherianFibreSpreading
theorem noeth_of_fin {κ B : Type} [Field κ] [CommRing B] {M : ℕ} (u : κ →+* B) (r : Fin M → B)
    (hf : (MvPolynomial.eval₂Hom u r).Finite) : IsNoetherianRing B := by
  let _ := (MvPolynomial.eval₂Hom u r).toAlgebra
  have : Module.Finite (MvPolynomial (Fin M) κ) B := hf
  exact Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin M) κ) B
theorem fib_inst {R κ : Type} [CommRing R] [Field κ] {X Z : SmallScheme₂} [IsQuasiCompactSeparated X] {f : X ⟶ Sp R} {ρ : R →+* κ}
    {h : Z ⟶ Sp κ} {a : Z ⟶ X} (hp : IsPullback a h f (specMapOfRingHom₂ ρ)) : IsAffineHom a ∧ IsQuasiCompactSeparated Z := by
  have ha : IsAffineHom a := MorphismProperty.of_isPullback hp.flip inferInstance
  refine ⟨ha, ⟨?_, ?_⟩⟩
  · exact QuasiCompact.compactSpace_of_compactSpace a
  · have : IsSeparated a := IsSeparated.of_isAffineHom a
    exact ⟨by rw [← terminal.comp_from a]; infer_instance⟩
end DerivedPatching.NoetherianFibreSpreading
namespace DerivedPatching
open UniformisedCompactification
theorem spread_of_descends_of_chevalley (hD : DescendsToFgSubring) (hF : SpreadFibreProperty) (hG : FibreConditionIsGeneric) (hC : ChevalleyPointsOverGenericPoints) : Spread := by
  intro l n R _ X _ f _ ω 𝒞 c _ _ _ _ XC fC b hb hO
  obtain ⟨S, Z, h, a, m, e, F, hS, hp, hK⟩ := hD l n R X f ω 𝒞 c XC fC b hb hO
  have : Algebra.FiniteType R S := S.fg_iff_finiteType.1 hS
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have : FaithfulSMul S ℂ := (faithfulSMul_iff_algebraMap_injective S ℂ).2 Subtype.val_injective
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2
    (.of_comp (f := algebraMap S ℂ) (FaithfulSMul.algebraMap_injective R ℂ))
  obtain ⟨s, hs, H⟩ := hG l n R X f ω 𝒞 c S (algebraMap R S) Z XC h a fC e m F hp hK
  obtain ⟨r, hr, P⟩ := hC R S s hs
  refine ⟨r, hr, fun κ _ _ ρ hρ Z₁ h₁ a₁ hp₁ => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := P κ ρ hρ
  have hp₂ : IsPullback a₁ h₁ f (specMapOfRingHom₂ φ ≫ specMapOfRingHom₂ (algebraMap R S)) := by
    rw [← Spec.map_comp]; exact hp₁
  let e₁ : Z₁ ⟶ Z := hp.lift a₁ (h₁ ≫ specMapOfRingHom₂ φ) (by simpa using hp₂.w)
  have h₁a : e₁ ≫ a = a₁ := hp.lift_fst _ _ _
  have h₁h : e₁ ≫ h = h₁ ≫ specMapOfRingHom₂ φ := hp.lift_snd _ _ _
  have sq : IsPullback e₁ h₁ h (specMapOfRingHom₂ φ) := .of_right (by rw [h₁a]; exact hp₂) h₁h hp
  obtain ⟨⟨F₁⟩, Q⟩ := hF l n R X f ω 𝒞 c S κ (algebraMap R S) φ Z Z₁ h a h₁ e₁ m hp sq
  have := Q F₁ (H κ φ hφ Z₁ h₁ e₁ F₁)
  rwa [h₁a] at this
theorem assemble_of_projectiveNormalisation (hP : ProjectiveNormalisationExists) (hA : NonvanishingLocusIsAffine) (hT : ATr) (hH : AChart) (hR : ACore) : Assemble := by
  intro l n R _ X _ f _ ω 𝒞 c κ _ _ ρ Z h a hp hO m s hm hs hc
  obtain ⟨k, M, t, r, G, hg, hK⟩ := hO
  obtain ⟨_, _⟩ := NoetherianFibreSpreading.fib_inst hp
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
  have : SmoothOfRelativeDimension n h := MorphismProperty.of_isPullback hp inferInstance
  have : LocallyOfFiniteType h := MorphismProperty.of_isPullback hp (inferInstance : LocallyOfFiniteType f)
  obtain ⟨C⟩ := hP κ X Z ω a h k M t r G hg
  obtain ⟨V, η, hV, hj, hη, hu⟩ := hA κ X Z ω a h k M t r G hg C m s hm hs
  exact ⟨C.Zb, C.hb, C.j, C.op, V, C.proj, C.ov, hj, hV, hT κ Z h n M _ r C V, fun x hx hz _ =>
    hH κ X Z ω a h k M t r G hg l C V η hu (fun i χ h₁ h₂ =>
      hR l n R X f ω 𝒞 c κ ρ Z h a k m (t i) s (η i) (G i) hp (hg.sec i) hs hc (hη i)
        ⟨hg.aff i, hg.sup i⟩ (NoetherianFibreSpreading.noeth_of_fin _ _ (hg.fin i)) (hK i) χ h₁ h₂) x hx hz⟩
end DerivedPatching
end
end
