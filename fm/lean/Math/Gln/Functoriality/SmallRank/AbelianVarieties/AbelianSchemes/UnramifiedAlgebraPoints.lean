import Mathlib
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.Frobenius
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechTrivialisation.TransitionPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechTrivialisation.TransitionTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechTrivialisation.IsomorphismOfEqualTransitions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechTrivialisation.Existence
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.SubgroupBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Proper.FiniteFlatSectionValuationRing
section
noncomputable section
namespace UnitaryShimuraModels
namespace FiniteSubgroupOrder

theorem card_algHom_pi (ι : Type) [Fintype ι] [DecidableEq ι] (K : Type) [Field K] :
    Nat.card ((ι → K) →ₐ[K] K) = Fintype.card ι := by
  rw [← Nat.card_eq_fintype_card]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun i => Pi.evalAlgHom K (fun _ => K) i) ⟨fun i j h => ?_, fun f => ?_⟩
  · have := congrArg (fun f : (ι → K) →ₐ[K] K => f (Pi.single i 1)) h
    simp only [Pi.evalAlgHom_apply] at this
    by_contra hij
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] at this
    exact one_ne_zero this
  · have hne : ∃ i, f (Pi.single i 1) ≠ 0 := by
      by_contra hc
      push Not at hc
      have h1 : f (∑ i, (Pi.single i (1 : K) : ι → K)) = 0 := by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hc i
      have h2 : (∑ i, (Pi.single i (1 : K) : ι → K)) = 1 := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [h2, map_one] at h1
      exact one_ne_zero h1
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, ?_⟩
    ext x
    simp only [Pi.evalAlgHom_apply]
    have e1 : x * Pi.single i 1 = (algebraMap K (ι → K) (x i)) * Pi.single i 1 := by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    have e2 := congrArg f e1
    rw [map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at e2
    exact (mul_right_cancel₀ hi e2).symm

theorem card_algHom_eq_finrank (K A : Type) [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [Algebra.FormallyUnramified K A] :
    Nat.card (A →ₐ[K] K) = Module.finrank K A := by
  classical
  haveI : Algebra.FormallyEtale K A := Algebra.FormallyEtale.of_formallyUnramified_of_field K A
  haveI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed K A
  haveI : Finite (PrimeSpectrum A) := inferInstance
  letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  have h1 : Nat.card (A →ₐ[K] K) = Nat.card ((PrimeSpectrum A → K) →ₐ[K] K) :=
    Nat.card_congr ⟨fun f => f.comp e.symm.toAlgHom, fun g => g.comp e.toAlgHom,
      fun f => by ext x; simp, fun g => by ext x; simp⟩
  rw [h1, card_algHom_pi, e.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]

end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace FiniteSubgroupOrder

theorem natCast_sections_eq_zero {T : Type} [CommRing T] {S : SmallScheme₄} (t : S ⟶ Sp T) {p : ℕ} (h : (p : T) = 0) :
    (p : Γ(S, ⊤)) = 0 := by
  have := congrArg (fun s => t.appTop.hom s) (Scheme.natCast_eq_zero_ΓSpec h)
  simpa using this

theorem frobenius_eq_spm {T : Type} [CommRing T] (p f : ℕ) (hp : p.Prime) (h : (p : T) = 0) (σ : T →+* T)
    (hσ : ∀ y, σ y = y ^ p ^ f) : (Sp T).frobenius p f hp (natCast_sections_eq_zero (𝟙 _) h) = spm σ := by
  have : σ = powCharRingHom T p f hp h := RingHom.ext fun y => by rw [hσ, powCharRingHom_apply]
  rw [this]; exact Scheme.frobenius_Spec p f hp h

theorem frob_ex (T : Type) [CommRing T] (p f g : ℕ) (σ : T →+* T) (X X' : AbS T g) (gA : X'.A ⟶ X.A)
    (hp : p.Prime) (hpT : (p : T) = 0) (hσ : ∀ y, σ y = y ^ p ^ f) (hBC : IsBC σ X X' gA) :
    ∃ F : Hom X X', Hom.m F ≫ gA = X.A.frobenius p f hp (natCast_sections_eq_zero X.f hpT) ∧ IsFrob gA (p ^ f) F ∧
      ∀ (β : Hom X X) (β' : Hom X' X'), Hom.m β' ≫ gA = gA ≫ Hom.m β → Hom.comp F β = Hom.comp β' F := by
  have hT := natCast_sections_eq_zero (𝟙 (Sp T)) hpT
  have w : X.A.frobenius p f hp (natCast_sections_eq_zero X.f hpT) ≫ X.f = X.f ≫ spm σ := by
    rw [Scheme.frobenius_comp X.f p f hp _ hT, frobenius_eq_spm p f hp hpT σ hσ]
  have h1 : hBC.pb.lift _ _ w ≫ gA = X.A.frobenius p f hp (natCast_sections_eq_zero X.f hpT) := hBC.pb.lift_fst _ _ _
  have h2 : hBC.pb.lift _ _ w ≫ X'.f = X.f := hBC.pb.lift_snd _ _ _
  have hadd : ∀ {S : SmallScheme₄} (t : S ⟶ Sp T) (x y : X.Pt t),
      (x + y).1 ≫ X.A.frobenius p f hp (natCast_sections_eq_zero X.f hpT) =
        (X.L.mul (t ≫ spm σ) ⟨x.1 ≫ X.A.frobenius p f hp (natCast_sections_eq_zero X.f hpT),
          by rw [Category.assoc, w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ X.A.frobenius p f hp (natCast_sections_eq_zero X.f hpT),
          by rw [Category.assoc, w, ← Category.assoc, y.2]⟩).1 := by
    intro S t x y
    have hS := natCast_sections_eq_zero t hpT
    have hψ : S.frobenius p f hp hS ≫ t = t ≫ spm σ := by
      rw [Scheme.frobenius_comp t p f hp hS hT, frobenius_eq_spm p f hp hpT σ hσ]
    have e := congrArg Subtype.val (map_add (Pt.res X (S.frobenius p f hp hS) hψ) x y)
    have ex : Pt.res X (S.frobenius p f hp hS) hψ x = ⟨x.1 ≫ X.A.frobenius p f hp (natCast_sections_eq_zero X.f hpT),
        by rw [Category.assoc, w, ← Category.assoc, x.2]⟩ := Subtype.ext (Scheme.frobenius_comp _ _ _ _ _ _)
    have ey : Pt.res X (S.frobenius p f hp hS) hψ y = ⟨y.1 ≫ X.A.frobenius p f hp (natCast_sections_eq_zero X.f hpT),
        by rw [Category.assoc, w, ← Category.assoc, y.2]⟩ := Subtype.ext (Scheme.frobenius_comp _ _ _ _ _ _)
    rw [ex, ey, Pt.res_val, Scheme.frobenius_comp] at e
    exact e
  let Fp : X'.Pt X.f := ⟨hBC.pb.lift _ _ w, h2⟩
  have hom : IsHom X X' Fp := by
    intro S t x y
    apply Subtype.ext
    apply hBC.pb.hom_ext
    · rw [Pt.res_val, Category.assoc, h1, hadd, hBC.add]
      congr 2 <;> apply Subtype.ext <;> dsimp only <;> rw [Pt.res_val, Category.assoc, h1]
    · rw [(Pt.res X' (x + y).1 (x + y).2 Fp).2, (Pt.res X' x.1 x.2 Fp + Pt.res X' y.1 y.2 Fp).2]
  refine ⟨⟨Fp, hom⟩, h1, ?_, ?_⟩
  · intro T' _ _ σ' x hσ'
    have hT' : (p : T') = 0 := by rw [← map_natCast (algebraMap T T'), hpT, map_zero]
    show (x.1 ≫ hBC.pb.lift _ _ w) ≫ gA = spm σ' ≫ x.1
    rw [Category.assoc, h1, ← Scheme.frobenius_comp x.1 p f hp (natCast_sections_eq_zero (𝟙 _) hT'),
      frobenius_eq_spm p f hp hT' σ' hσ']
  · intro β β' hβ
    apply Hom.ext'
    show Hom.m β ≫ hBC.pb.lift _ _ w = hBC.pb.lift _ _ w ≫ Hom.m β'
    apply hBC.pb.hom_ext
    · rw [Category.assoc, h1, Category.assoc, hβ, ← Category.assoc, h1, Scheme.frobenius_comp]
    · rw [Category.assoc, h2, Category.assoc, Hom.over β', h2, Hom.over β]

def FrobeniusVerschiebungExists : Prop := ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (p f g : ℕ) (σ : T →+* T) (X X' : AbS T g)
  (gA : X'.A ⟶ X.A) (F : Hom X X'), p.Prime → (p : T) = 0 → (∀ y, σ y = y ^ p ^ f) → IsBC σ X X' gA →
  IsFrob gA (p ^ f) F → ∃ V : Hom X' X, Hom.comp V F = p ^ f • Hom.id X
def FrobeniusPullbackPower : Prop := ∀ (T : Type) [CommRing T] (g : ℕ) (X X' : AbS T g) (gA : X'.A ⟶ X.A) (Fm : X.A ⟶ X'.A)
  (p f : ℕ) (hp : p.Prime) (hX : (p : Γ(X.A, ⊤)) = 0), Fm ≫ gA = X.A.frobenius p f hp hX →
  ∀ L, Inv L → LocallyIsomorphicOnBase X (pb Fm (pb gA L)) (tp L (p ^ f))

theorem Frob_of (hI : IsogOf) (hV : FrobeniusVerschiebungExists) (hP : FrobeniusPullbackPower) : Frob := by
  intro T _ _ p f g σ X X' gA hp hpT hσ hBC
  obtain ⟨F, h1, hF, hnat⟩ := frob_ex T p f g σ X X' gA hp hpT hσ hBC
  obtain ⟨V, hV'⟩ := hV T p f g σ X X' gA F hp hpT hσ hBC hF
  exact ⟨F, hF, (hI T g X X' F V (p ^ f) (pow_pos hp.pos _) hV').1, ⟨V, hV'⟩,
    fun L hL => hP T g X X' gA (Hom.m F) p f hp _ h1 L hL, hnat⟩
end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
noncomputable section
namespace UnitaryShimuraModels
open AbS FiniteSubgroupOrder
namespace FrobeniusSymmetricTensors

theorem exists_pow {Y : SmallScheme₄} (𝒱 : Y.OrderedAffineCover) (L : Y.Modules) (τ : Scheme.Modules.CechTrivialisation 𝒱 L)
    (n : ℕ) : ∃ (N : Y.Modules) (σ : Scheme.Modules.CechTrivialisation 𝒱 N), Nonempty (N ≅ tp L (n + 1)) ∧
      ∀ s, Scheme.Modules.CechTrivialisation.transition σ s =
        Scheme.Modules.CechTrivialisation.transition τ s ^ (n + 1) := by
  induction n with
  | zero =>
    refine ⟨L, τ, ⟨(λ_ L).symm⟩, fun s => by simp⟩
  | succ n ih =>
    obtain ⟨N, σ, ⟨e⟩, h⟩ := ih
    obtain ⟨ρ, hρ⟩ := Scheme.Modules.CechTrivialisation.exists_tensor_forall_transition_eq_mul 𝒱 N L σ τ
    refine ⟨N ⊗ L, ρ, ⟨MonoidalCategory.whiskerRightIso e L⟩, fun s => ?_⟩
    rw [hρ, h, pow_succ _ (n + 1)]

theorem isAffineHom_frob (Y : SmallScheme₄) (p f : ℕ) (hp : p.Prime) (hY : (p : Γ(Y, ⊤)) = 0) :
    IsAffineHom (Y.frobenius p f hp hY) :=
  ⟨fun U hU => hU⟩

theorem frobenius_pullback_iso_tensorPower (Y : SmallScheme₄) [CompactSpace Y] (p f : ℕ) (hp : p.Prime) (hY : (p : Γ(Y, ⊤)) = 0) (L : Y.Modules)
    (hL : Inv L) : Nonempty (pb (Y.frobenius p f hp hY) L ≅ tp L (p ^ f)) := by
  obtain ⟨𝒰, ⟨τ⟩⟩ := Scheme.Modules.exists_orderedAffineCover_nonempty_cechTrivialisation_comap_of_isInvertible
    (𝟙 Y) L hL
  haveI := isAffineHom_frob Y p f hp hY
  set 𝒱 := 𝒰.comap (𝟙 Y) with h𝒱
  obtain ⟨n, hn⟩ : ∃ n, p ^ f = n + 1 := ⟨p ^ f - 1, by have := pow_pos hp.pos f; omega⟩
  obtain ⟨N, σ, ⟨e⟩, h⟩ := exists_pow 𝒱 L τ n
  let τ' : Scheme.Modules.CechTrivialisation 𝒱 (pb (Y.frobenius p f hp hY) L) :=
    Scheme.Modules.CechTrivialisation.comap τ (Y.frobenius p f hp hY)
  obtain ⟨e'⟩ := Scheme.Modules.CechTrivialisation.nonempty_iso_of_transition_eq 𝒱 _ _ τ' σ (fun s => by
    rw [h, ← hn]
    refine (Scheme.Modules.CechTrivialisation.comap_transition (Y.frobenius p f hp hY) 𝒱 L τ s).trans ?_
    have h0 : (homOfLE (𝒱.comap_inter_le (Y.frobenius p f hp hY) s)).op = 𝟙 (Opposite.op (𝒱.inter s)) :=
      Subsingleton.elim _ _
    have h1 : ∀ x, (Y.presheaf.map (𝟙 (Opposite.op (𝒱.inter s)))).hom x = x := fun x => by
      rw [CategoryTheory.Functor.map_id]; rfl
    rw [h0]
    exact (h1 _).trans (Scheme.frobenius_app_apply Y p f hp hY _ _))
  rw [hn]
  exact ⟨e' ≪≫ e⟩

theorem frobeniusPullbackPower_holds : FrobeniusPullbackPower := by
  intro T _ g X X' gA Fm p f hp hX h L hL
  have := X.bundle.proper
  have : CompactSpace X.A := QuasiCompact.compactSpace_of_compactSpace X.f
  obtain ⟨e⟩ := frobenius_pullback_iso_tensorPower X.A p f hp hX L hL
  exact Cl.locIso_of_iso X.f ⟨((Scheme.Modules.pullbackComp Fm gA).app L) ≪≫
    ((Scheme.Modules.pullbackCongr h).app L) ≪≫ e⟩
end FrobeniusSymmetricTensors
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace FiniteSubgroupOrder

theorem pmap_comp {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {T T' T'' : Type} [CommRing T] [Algebra R T]
    [CommRing T'] [Algebra R T'] [CommRing T''] [Algebra R T''] (h : T →ₐ[R] T') (h' : T' →ₐ[R] T'')
    (x : X.P T) : P.map X h' (P.map X h x) = P.map X (h'.comp h) x := by
  apply Subtype.ext
  show spm h'.toRingHom ≫ spm h.toRingHom ≫ x.1 = spm (h'.comp h).toRingHom ≫ x.1
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

theorem card_of_ord {Ω : Type} [Field Ω] [IsAlgClosed Ω] {g : ℕ} (X : AbS Ω g)
    (S : ∀ (T : Type) [CommRing T] [Algebra Ω T], X.P T → Prop) (d m : ℕ) (hm : (m : Ω) ≠ 0)
    (hsub : ∀ (T : Type) [CommRing T] [Algebra Ω T] (x y : X.P T), S T x → S T y → S T (x - y))
    (hk : ∀ (T : Type) [CommRing T] [Algebra Ω T] (x : X.P T), S T x → m • x = 0)
    (h : Ord X S d) : Nat.card {x : X.P Ω // S Ω x} = d := by
  obtain ⟨𝒯, _, _, x₀, hfin, _, hrank, hrep⟩ := h
  obtain ⟨lie⟩ := (lieEx_holds Ω g X).1
  have unr : Algebra.FormallyUnramified Ω 𝒯 := by
    rw [Algebra.FormallyUnramified.iff_comp_injective]
    intro B _ _ I hI h₁ h₂ e
    have hI' : I * I = ⊥ := by rw [← sq]; exact hI
    have s₁ : S B (P.map X h₁ x₀) := ((hrep B _).1).2 ⟨h₁, rfl⟩
    have s₂ : S B (P.map X h₂ x₀) := ((hrep B _).1).2 ⟨h₂, rfl⟩
    have hy : P.map X (Ideal.Quotient.mkₐ Ω I) (P.map X h₁ x₀ - P.map X h₂ x₀) = 0 := by
      rw [map_sub, pmap_comp, pmap_comp, e, sub_self]
    obtain ⟨v, hv⟩ := (lie.range B I hI' _).2 hy
    have hm0 : m • (P.map X h₁ x₀ - P.map X h₂ x₀) = 0 := hk _ _ (hsub _ _ _ s₁ s₂)
    rw [← hv, ← map_nsmul] at hm0
    have hv0 : m • v = 0 := lie.inj B I hI' (by rw [hm0, map_zero])
    have hv1 : v = 0 := by
      rw [← Nat.cast_smul_eq_nsmul Ω] at hv0
      exact (smul_eq_zero.1 hv0).resolve_left hm
    rw [hv1, map_zero] at hv
    let x₀' : X.P B := 0
    exact (hrep B x₀').2 h₁ h₂ (sub_eq_zero.1 hv.symm)
  have hc := FiniteSubgroupOrder.card_algHom_eq_finrank Ω 𝒯
  rw [hrank] at hc
  rw [← hc]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun f => ⟨P.map X f x₀, ((hrep Ω _).1).2 ⟨f, rfl⟩⟩) ⟨fun f f' hff => ?_, fun x => ?_⟩
  · exact (hrep Ω (0 : X.P Ω)).2 f f' (congrArg Subtype.val hff)
  · obtain ⟨f, hf⟩ := ((hrep Ω x.1).1).1 x.2
    exact ⟨f, Subtype.ext hf⟩

variable {k : Type} [Field k] [NumberField k]

theorem ord_pts (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] (X Y : AbS Ω D.g) (ι : D.O →+* End X) (φ : Hom X Y) (j d : ℕ)
    (hp : (l.p : Ω) ≠ 0) (h : Ord X (KernelPrimaryTorsion l ι φ j) d) : Nat.card {x : X.P Ω // KernelPrimaryTorsion l ι φ j Ω x} = d := by
  refine card_of_ord X _ d (l.p ^ j) (by rw [Nat.cast_pow]; exact pow_ne_zero _ hp) ?_ ?_ h
  · intro T _ _ x y hx hy
    refine ⟨by rw [map_sub, hx.1, hy.1, sub_zero], ?_, ?_⟩
    · show orderActionOnPoints ι _ (x - y) = 0
      rw [orderActionOnPoints, map_sub]; exact sub_eq_zero.2 (hx.2.1.trans hy.2.1.symm)
    · rw [smul_sub, hx.2.2, hy.2.2, sub_zero]
  · intro T _ _ x hx; exact hx.2.2

end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace FiniteSubgroupOrder
section
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {g g' : ℕ} {X : AbS R g} {X' : AbS R' g}
  {gX : X'.A ⟶ X.A} {Y : AbS R g'} {Y' : AbS R' g'} {gY : Y'.A ⟶ Y.A}
  (hb : PointBaseChange) (hX : IsBC (algebraMap R R') X X' gX) (hY : IsBC (algebraMap R R') Y Y' gY)

theorem app_algebraPointBaseChange (T : Type) [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T]
    (φ : Hom X Y) (φ' : Hom X' Y') (hφ : Hom.m φ' ≫ gY = gX ≫ Hom.m φ) (x : X'.P T) :
    Hom.app φ _ (bx hb hX T x) = bx hb hY T (Hom.app φ' _ x) := by
  apply Subtype.ext
  rw [Hom.app_val, algebraPointBaseChange_val, algebraPointBaseChange_val, Hom.app_val, Category.assoc, Category.assoc, hφ]

theorem algebraPointBaseChange_map (T T' : Type) [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T]
    [CommRing T'] [Algebra R T'] [Algebra R' T'] [IsScalarTower R R' T'] (u : T →ₐ[R'] T') (x : X'.P T) :
    bx hb hX T' (P.map X' u x) = P.map X (u.restrictScalars R) (bx hb hX T x) := by
  apply Subtype.ext
  rw [algebraPointBaseChange_val]
  show (spm u.toRingHom ≫ x.1) ≫ gX = spm (u.restrictScalars R).toRingHom ≫ (bx hb hX T x).1
  rw [algebraPointBaseChange_val, Category.assoc]; rfl
end

variable {k : Type} [Field k] [NumberField k]

theorem order_kernelPrimaryTorsion_baseChange (hb : PointBaseChange) (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) :
  ∀ (R R' : Type) [CommRing R] [CommRing R'] [Nontrivial R'] (σ : R →+* R') (X Y : AbS R D.g) (X' Y' : AbS R' D.g)
    (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A) (ι : D.O →+* End X) (ι' : D.O →+* End X') (φ : Hom X Y) (φ' : Hom X' Y')
    (j d : ℕ), IsBC σ X X' gX → IsBC σ Y Y' gY →
    (∀ b, Hom.m (End.h (ι' b)) ≫ gX = gX ≫ Hom.m (End.h (ι b))) → Hom.m φ' ≫ gY = gX ≫ Hom.m φ →
    Ord X (KernelPrimaryTorsion l ι φ j) d → Ord X' (KernelPrimaryTorsion l ι' φ' j) d := by
  intro R R' _ _ _ σ X Y X' Y' gX gY ι ι' φ φ' j d hX hY hι hφ hO
  letI : Algebra R R' := σ.toAlgebra
  obtain ⟨𝒯, _, _, x₀, hfin, hfree, hrank, hrep⟩ := hO
  have hX' : IsBC (algebraMap R R') X X' gX := hX
  have hY' : IsBC (algebraMap R R') Y Y' gY := hY
  have hK : ∀ (T : Type) [CommRing T] [Algebra R T] [Algebra R' T] [IsScalarTower R R' T] (x : X'.P T),
      KernelPrimaryTorsion l ι' φ' j T x ↔ KernelPrimaryTorsion l ι φ j T (bx hb hX' T x) := by
    intro T _ _ _ _ x
    have e1 := app_algebraPointBaseChange hb hX' hY' T φ φ' hφ x
    have e2 : ∀ c, orderActionOnPoints ι c (bx hb hX' T x) = bx hb hX' T (orderActionOnPoints ι' c x) :=
      fun c => app_algebraPointBaseChange hb hX' hX' T _ _ (hι c) x
    have inj := algebraPointBaseChange_injective hb hX' T
    have injY := algebraPointBaseChange_injective hb hY' T
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by rw [e1, h1, map_zero], by rw [e2, h2, map_zero], by rw [← map_nsmul, h3, map_zero]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨injY (by rw [← e1, h1, map_zero]), inj (by rw [← e2, h2, map_zero]),
        inj (by rw [map_nsmul, h3, map_zero])⟩
  let inR : 𝒯 →ₐ[R] R' ⊗[R] 𝒯 := Algebra.TensorProduct.includeRight
  obtain ⟨x₀', hx₀'⟩ := bx_surjective hb hX' (R' ⊗[R] 𝒯) (P.map X inR x₀)
  refine ⟨R' ⊗[R] 𝒯, inferInstance, inferInstance, x₀', inferInstance, inferInstance, ?_, ?_⟩
  · haveI : Nontrivial R := σ.domain_nontrivial
    rw [Module.finrank_baseChange]; exact hrank
  · intro T _ _
    letI : Algebra R T := ((algebraMap R' T).comp σ).toAlgebra
    haveI : IsScalarTower R R' T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have key : ∀ h' : R' ⊗[R] 𝒯 →ₐ[R'] T,
        bx hb hX' T (P.map X' h' x₀') = P.map X ((h'.restrictScalars R).comp inR) x₀ := by
      intro h'; rw [algebraPointBaseChange_map, hx₀', pmap_comp]
    intro x
    constructor
    · rw [hK]
      constructor
      · intro hk
        obtain ⟨h, hh⟩ := ((hrep T _).1).1 hk
        refine ⟨Algebra.TensorProduct.lift (Algebra.ofId R' T) h (fun _ _ => Commute.all _ _),
          algebraPointBaseChange_injective hb hX' T ?_⟩
        rw [key, ← hh]; congr 1; ext t; simp [inR]
      · rintro ⟨h', rfl⟩
        rw [key]; exact ((hrep T _).1).2 ⟨_, rfl⟩
    · intro h₁ h₂ e
      have e' := congrArg (bx hb hX' T) e
      rw [key, key] at e'
      have e'' := (hrep T (0 : X.P T)).2 _ _ e'
      exact Algebra.TensorProduct.ext (Subsingleton.elim _ _) e''
end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace FiniteSubgroupOrder

theorem ord_of_idem {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {g : ℕ} (X : AbS R g)
    (S : ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop) (𝒦 : Type) [CommRing 𝒦] [Algebra R 𝒦]
    [Module.Finite R 𝒦] [Module.Free R 𝒦] (k₀ : X.P 𝒦) (ε : 𝒦 →ₐ[R] 𝒦) (hε : ε.comp ε = ε)
    (hS : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
      S T x ↔ ∃ h : 𝒦 →ₐ[R] T, h.comp ε = h ∧ P.map X h k₀ = x)
    (huniq : ∀ (T : Type) [CommRing T] [Algebra R T] (h h' : 𝒦 →ₐ[R] T), P.map X h k₀ = P.map X h' k₀ → h = h') :
    ∃ d, Ord X S d := by
  have hfix : ∀ y, ε (ε y) = ε y := fun y => AlgHom.congr_fun hε y
  have hsurj : Function.Surjective ε.rangeRestrict := ε.rangeRestrict_surjective
  have hsplit : ε.rangeRestrict.toLinearMap.comp ε.range.val.toLinearMap = LinearMap.id := by
    ext ⟨a, y, rfl⟩
    exact hfix y
  haveI : Module.Projective R ε.range :=
    Module.Projective.of_split ε.range.val.toLinearMap ε.rangeRestrict.toLinearMap hsplit
  haveI : Module.Finite R ε.range := Module.Finite.of_surjective ε.rangeRestrict.toLinearMap hsurj
  haveI : Module.FinitePresentation R ε.range := Module.finitePresentation_of_finite R _
  haveI : Module.Free R ε.range := Module.free_of_flat_of_isLocalRing
  refine ⟨Module.finrank R ε.range, ε.range, inferInstance, inferInstance, P.map X ε.rangeRestrict k₀,
    inferInstance, inferInstance, rfl, fun T _ _ x => ⟨?_, ?_⟩⟩
  · rw [hS]
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨h.comp ε.range.val, ?_⟩
      have e : (h.comp ε.range.val).comp ε.rangeRestrict = h := by
        ext y; exact AlgHom.congr_fun hh y
      rw [pmap_comp, e]
    · rintro ⟨h', rfl⟩
      refine ⟨h'.comp ε.rangeRestrict, ?_, (pmap_comp _ _ _ _).symm⟩
      ext y
      show h' (ε.rangeRestrict (ε y)) = h' (ε.rangeRestrict y)
      congr 1
      exact Subtype.ext (hfix y)
  · intro h₁ h₂ e
    rw [pmap_comp, pmap_comp] at e
    have e' := huniq _ _ _ e
    ext a
    obtain ⟨y, rfl⟩ := hsurj a
    exact AlgHom.congr_fun e' y

variable {k : Type} [Field k] [NumberField k]

def OrdIdem : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w)
  (n : ℕ), 0 < n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (X Y : AbS R D.g) (ι : D.O →+* End X) (ι' : D.O →+* End Y) (φ : Hom X Y) (ψ : Hom Y X), IsOrderLinearHom ι ι' φ →
    Hom.comp ψ φ = n • Hom.id X → ∃ (𝒦 : Type) (_ : CommRing 𝒦) (_ : Algebra R 𝒦) (k₀ : X.P 𝒦)
      (ε : 𝒦 →ₐ[R] 𝒦), Module.Finite R 𝒦 ∧ Module.Free R 𝒦 ∧ ε.comp ε = ε ∧
      (∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
        KernelPrimaryTorsion l ι φ j T x ↔ ∃ h : 𝒦 →ₐ[R] T, h.comp ε = h ∧ P.map X h k₀ = x) ∧
      ∀ (T : Type) [CommRing T] [Algebra R T] (h h' : 𝒦 →ₐ[R] T), P.map X h k₀ = P.map X h' k₀ → h = h'
def OrdTor : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w)
  (j : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (X : AbS R D.g) (ι : D.O →+* End X),
    Ord X (fun _ _ _ x => Loc.Tor l ι j x) (qw w ^ (j * D.N ^ 2))

theorem OrdCalc_of (hi : OrdIdem) (ht : OrdTor) (hb : PointBaseChange) : OrdCalc := by
  intro k _ _ D w l
  refine ⟨fun n hn => ?_, fun j R _ _ _ X ι => ht k D w l j R X ι, order_kernelPrimaryTorsion_baseChange hb k D w l,
    fun Ω _ _ X Y ι φ j d hp h => ord_pts k D w l Ω X Y ι φ j d hp h⟩
  obtain ⟨j₀, hj⟩ := hi k D w l n hn
  refine ⟨j₀, fun j hj' R _ _ _ X Y ι ι' φ ψ hl hψ => ?_⟩
  obtain ⟨𝒦, _, _, k₀, ε, hf, hfr, hε, hS, hu⟩ := hj j hj' R X Y ι ι' φ ψ hl hψ
  exact ord_of_idem X _ 𝒦 k₀ ε hε hS hu
end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace FiniteSubgroupOrder

def KerRep : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (g : ℕ) (X Y : AbS R g)
  (φ : Hom X Y) (ψ : Hom Y X) (n : ℕ), 0 < n → Hom.comp ψ φ = n • Hom.id X →
  ∃ (𝒦 : Type) (_ : CommRing 𝒦) (_ : Algebra R 𝒦) (k₀ : X.P 𝒦), Module.Finite R 𝒦 ∧ Module.Free R 𝒦 ∧
    (∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), Hom.app φ _ x = 0 ↔ ∃ h : 𝒦 →ₐ[R] T, P.map X h k₀ = x) ∧
    ∀ (T : Type) [CommRing T] [Algebra R T] (h h' : 𝒦 →ₐ[R] T), P.map X h k₀ = P.map X h' k₀ → h = h'
def PrimaryTorsionIdempotentExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (w : FinitePlace₂ k) (l : Loc D w) (n : ℕ),
  0 < n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ c : D.O, (∃ e : D.O, c * c - c = e * n) ∧
    (∃ u v : D.O, 1 - c = u * (l.b₀ : D.O) ^ j + v * (l.p : D.O) ^ j) ∧
    (∃ u : D.O, (l.b₀ : D.O) ^ j * c = u * n) ∧ ∃ u : D.O, (l.p : D.O) ^ j * c = u * n

section
variable {R : Type} [CommRing R] {g : ℕ} {O : Type} [Ring O] {X : AbS R g} (ι : O →+* End X)
  {S : SmallScheme₄} {t : S ⟶ Sp R}
theorem orderActionOnPoints_mul_apply (a b : O) (x : X.Pt t) : orderActionOnPoints ι (a * b) x = orderActionOnPoints ι a (orderActionOnPoints ι b x) := by
  rw [orderActionOnPoints, map_mul]; exact Hom.comp_app _ _ _ x
theorem orderActionOnPoints_add_apply (a b : O) (x : X.Pt t) : orderActionOnPoints ι (a + b) x = orderActionOnPoints ι a x + orderActionOnPoints ι b x := by
  rw [orderActionOnPoints, map_add]; exact Hom.add_app _ _ _ x
theorem orderActionOnPoints_sub (a b : O) (x : X.Pt t) : orderActionOnPoints ι (a - b) x = orderActionOnPoints ι a x - orderActionOnPoints ι b x := by
  rw [orderActionOnPoints, map_sub]; exact Hom.app_sub _ _ _ x
theorem orderActionOnPoints_natCast_apply (m : ℕ) (x : X.Pt t) : orderActionOnPoints ι (m : O) x = m • x := by
  rw [orderActionOnPoints, map_natCast, ← nsmul_one]; exact Hom.app_nsmul_id m t x
theorem orderActionOnPoints_one (x : X.Pt t) : orderActionOnPoints ι 1 x = x := by
  have := orderActionOnPoints_natCast_apply ι 1 x; rwa [Nat.cast_one, one_smul] at this
theorem orderActionOnPoints_apply_zero (a : O) : orderActionOnPoints ι a (0 : X.Pt t) = 0 := map_zero _
end

theorem pmap_id {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {T : Type} [CommRing T] [Algebra R T]
    (x : X.P T) : P.map X (AlgHom.id R T) x = x := by
  apply Subtype.ext
  show spm (RingHom.id T) ≫ x.1 = x.1
  rw [spm, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

theorem OrdIdem_of (kr : KerRep) (iz : PrimaryTorsionIdempotentExists) : OrdIdem := by
  intro k _ _ D w l n hn
  obtain ⟨j₀, hj⟩ := iz k D w l n hn
  refine ⟨j₀, fun j hj' R _ _ _ X Y ι ι' φ ψ hl hψ => ?_⟩
  obtain ⟨c, ⟨e, he⟩, ⟨u, v, huv⟩, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := hj j hj'
  obtain ⟨𝒦, _, _, k₀, hf, hfr, hrep, hu⟩ := kr R D.g X Y φ ψ n hn hψ
  have hlin : ∀ (T : Type) [CommRing T] [Algebra R T] (b : D.O) (x : X.P T),
      Hom.app φ _ (orderActionOnPoints ι b x) = orderActionOnPoints ι' b (Hom.app φ _ x) := by
    intro T _ _ b x
    rw [orderActionOnPoints, orderActionOnPoints, ← Hom.comp_app, hl b, Hom.comp_app]
  have hn0 : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), Hom.app φ _ x = 0 → n • x = 0 := by
    intro T _ _ x hx
    rw [← Hom.app_nsmul_id, ← hψ, Hom.comp_app, hx, map_zero]
  have hk₀ : Hom.app φ _ k₀ = 0 := (hrep 𝒦 k₀).2 ⟨AlgHom.id R 𝒦, pmap_id X k₀⟩
  obtain ⟨ε, hε⟩ := (hrep 𝒦 (orderActionOnPoints ι c k₀)).1 (by rw [hlin, hk₀, orderActionOnPoints_apply_zero])
  have hnat : ∀ (T : Type) [CommRing T] [Algebra R T] (h : 𝒦 →ₐ[R] T),
      P.map X (h.comp ε) k₀ = orderActionOnPoints ι c (P.map X h k₀) := by
    intro T _ _ h
    rw [← pmap_comp, hε]
    exact (Hom.app_res _ _ _ _).symm
  have hcc : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), Hom.app φ _ x = 0 →
      orderActionOnPoints ι c (orderActionOnPoints ι c x) = orderActionOnPoints ι c x := by
    intro T _ _ x hx
    rw [← orderActionOnPoints_mul_apply, ← sub_eq_zero, ← orderActionOnPoints_sub, he, orderActionOnPoints_mul_apply, orderActionOnPoints_natCast_apply, hn0 T x hx, orderActionOnPoints_apply_zero]
  refine ⟨𝒦, inferInstance, inferInstance, k₀, ε, hf, hfr, ?_, fun T _ _ x => ?_, hu⟩
  · apply hu 𝒦
    rw [hnat, hε, hcc 𝒦 k₀ hk₀]
  · constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨h, rfl⟩ := (hrep T x).1 h1
      refine ⟨h, hu T _ _ ?_, rfl⟩
      rw [hnat]
      have e1 : orderActionOnPoints ι (1 - c) (P.map X h k₀) = 0 := by
        rw [huv, orderActionOnPoints_add_apply, orderActionOnPoints_mul_apply, orderActionOnPoints_mul_apply, h2, ← Nat.cast_pow, orderActionOnPoints_natCast_apply, h3, orderActionOnPoints_apply_zero, orderActionOnPoints_apply_zero,
          add_zero]
      rw [orderActionOnPoints_sub, orderActionOnPoints_one, sub_eq_zero] at e1
      exact e1.symm
    · rintro ⟨h, hh, rfl⟩
      have h1 : Hom.app φ _ (P.map X h k₀) = 0 := (hrep T _).2 ⟨h, rfl⟩
      have hfx : orderActionOnPoints ι c (P.map X h k₀) = P.map X h k₀ := by rw [← hnat, hh]
      refine ⟨h1, ?_, ?_⟩
      · rw [← hfx, ← orderActionOnPoints_mul_apply, hu₁, orderActionOnPoints_mul_apply, orderActionOnPoints_natCast_apply, hn0 T _ h1, orderActionOnPoints_apply_zero]
      · rw [← hfx, ← orderActionOnPoints_natCast_apply ι, Nat.cast_pow, ← orderActionOnPoints_mul_apply, hu₂, orderActionOnPoints_mul_apply, orderActionOnPoints_natCast_apply, hn0 T _ h1, orderActionOnPoints_apply_zero]
end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace FiniteSubgroupOrder

theorem specMap_algHom_comp_algebraMap₂ {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (u : A →ₐ[R] B) : spm u.toRingHom ≫ spm (algebraMap R A) = spm (algebraMap R B) := by
  rw [spm, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun a => u.commutes a

theorem ker_rep {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {g g' : ℕ} (X : AbS R g)
    (Y : AbS R g') (φ : Hom X Y) [IsFinite (Hom.m φ)] [Flat (Hom.m φ)] (z : Sp R ⟶ Y.A) (hzY : z ≫ Y.f = 𝟙 _)
    (hzero : ∀ (T : Type) [CommRing T] [Algebra R T], (0 : Y.P T).1 = spm (algebraMap R T) ≫ z) :
    ∃ (𝒦 : Type) (_ : CommRing 𝒦) (_ : Algebra R 𝒦) (k₀ : X.P 𝒦), Module.Finite R 𝒦 ∧ Module.Free R 𝒦 ∧
      (∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
        Hom.app φ _ x = 0 ↔ ∃ h : 𝒦 →ₐ[R] T, P.map X h k₀ = x) ∧
      ∀ (T : Type) [CommRing T] [Algebra R T] (h h' : 𝒦 →ₐ[R] T), P.map X h k₀ = P.map X h' k₀ → h = h' := by
  haveI : IsFinite (pullback.snd (Hom.m φ) z) := inferInstance
  haveI : Flat (pullback.snd (Hom.m φ) z) := inferInstance
  haveI : IsAffine (pullback (Hom.m φ) z) := isAffine_of_isAffineHom (pullback.snd (Hom.m φ) z)
  let φ₀ : CommRingCat.of R ⟶ Γ(pullback (Hom.m φ) z, ⊤) := Spec.preimage ((pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z)
  have hφ₀ : Spec.map φ₀ = (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z := Spec.map_preimage _
  letI : Algebra R Γ(pullback (Hom.m φ) z, ⊤) := φ₀.hom.toAlgebra
  have hspm : spm (algebraMap R Γ(pullback (Hom.m φ) z, ⊤)) = (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z := hφ₀
  have hfin : Module.Finite R Γ(pullback (Hom.m φ) z, ⊤) := by
    have : IsFinite (Spec.map φ₀) := by rw [hφ₀]; infer_instance
    exact (IsFinite.SpecMap_iff φ₀).1 this
  have hflat : Module.Flat R Γ(pullback (Hom.m φ) z, ⊤) := by
    have : Flat (Spec.map φ₀) := by rw [hφ₀]; infer_instance
    exact Flat.SpecMap_iff.1 this
  haveI := hfin
  haveI := hflat
  haveI : Module.FinitePresentation R Γ(pullback (Hom.m φ) z, ⊤) := Module.finitePresentation_of_finite R _
  have hfree : Module.Free R Γ(pullback (Hom.m φ) z, ⊤) := Module.free_of_flat_of_isLocalRing
  have hfstX : pullback.fst (Hom.m φ) z ≫ X.f = pullback.snd (Hom.m φ) z := by
    rw [← Hom.over φ, ← Category.assoc, pullback.condition, Category.assoc, hzY, Category.comp_id]
  let k₀ : X.P Γ(pullback (Hom.m φ) z, ⊤) := ⟨(pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _, by rw [Category.assoc, hfstX, hspm]⟩
  have hker : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
      Hom.app φ _ x = 0 ↔ x.1 ≫ Hom.m φ = spm (algebraMap R T) ≫ z := by
    intro T _ _ x
    rw [← hzero]
    exact ⟨fun h => by rw [← h]; rfl, fun h => Subtype.ext h⟩
  refine ⟨Γ(pullback (Hom.m φ) z, ⊤), inferInstance, inferInstance, k₀, hfin, hfree, fun T _ _ x => ⟨fun hx => ?_, ?_⟩, ?_⟩
  · have w := (hker T x).1 hx
    have hr : Spec.map (Spec.preimage (pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom)) =
        pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom := Spec.map_preimage _
    set r := Spec.preimage (pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom)
    have hcomm : r.hom.comp (algebraMap R Γ(pullback (Hom.m φ) z, ⊤)) = algebraMap R T := by
      have e1 : Spec.map r ≫ Spec.map φ₀ = spm (algebraMap R T) := by
        rw [hr, hφ₀, Category.assoc, Iso.hom_inv_id_assoc]; exact pullback.lift_snd _ _ _
      rw [← Spec.map_comp] at e1
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective e1)
    refine ⟨{ r.hom with commutes' := fun a => RingHom.congr_fun hcomm a }, ?_⟩
    apply Subtype.ext
    show Spec.map (CommRingCat.ofHom r.hom) ≫ (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _ = x.1
    rw [CommRingCat.ofHom_hom, hr, Category.assoc, Iso.hom_inv_id_assoc]
    exact pullback.lift_fst _ _ _
  · rintro ⟨h, rfl⟩
    rw [hker]
    show (spm h.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _) ≫ Hom.m φ = _
    simp only [Category.assoc]
    rw [pullback.condition, ← Category.assoc (pullback (Hom.m φ) z).isoSpec.inv, ← hspm, ← Category.assoc, specMap_algHom_comp_algebraMap₂]
  · intro T _ _ h h' e
    have e1 : (spm h.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.fst _ _ =
        (spm h'.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.fst _ _ := by
      have e0 := congrArg Subtype.val e
      simp only [Category.assoc]
      exact e0
    have hsn : ∀ u : Γ(pullback (Hom.m φ) z, ⊤) →ₐ[R] T, (spm u.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.snd (Hom.m φ) z = spm (algebraMap R T) := by
      intro u; rw [Category.assoc, ← hspm, specMap_algHom_comp_algebraMap₂]
    have e2 : spm h.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv = spm h'.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv :=
      pullback.hom_ext e1 (by rw [hsn, hsn])
    have e3 := Spec.map_injective ((cancel_mono _).1 e2)
    exact AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom e3)

theorem KerRep_of (hI : IsogOf) : KerRep := by
  intro R _ _ _ g X Y φ ψ n hn hψ
  obtain ⟨⟨hf, hfl, _⟩, _⟩ := hI R g X Y φ ψ n hn hψ
  refine ker_rep X Y φ (Y.L.one (𝟙 (Sp R))).1 (Y.L.one (𝟙 (Sp R))).2 fun T _ _ => ?_
  exact (congrArg Subtype.val (Y.L.one_natural (𝟙 _) (spm (algebraMap R T)) (spm (algebraMap R T))
    (Category.comp_id _))).symm
end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
noncomputable section
namespace UnitaryShimuraModels
namespace FiniteSubgroupOrder

theorem pigeon {O : Type} [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] (x : O) (N : ℕ) (hN : 0 < N) :
    ∃ i t : ℕ, 0 < t ∧ ∃ y : O, x ^ (i + t) - x ^ i = y * (N : O) := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  let b := Module.Free.chooseBasis ℤ O
  let red : ℕ → (Module.Free.ChooseBasisIndex ℤ O → ZMod N) := fun s j => (b.repr (x ^ s) j : ZMod N)
  have key : ∀ s₁ s₂, s₁ < s₂ → red s₁ = red s₂ → ∃ i t : ℕ, 0 < t ∧ ∃ y : O, x ^ (i + t) - x ^ i = y * (N : O) := by
    intro s₁ s₂ hlt heq
    refine ⟨s₁, s₂ - s₁, by omega, ?_⟩
    rw [Nat.add_sub_cancel' hlt.le]
    have hd : ∀ j, (N : ℤ) ∣ b.repr (x ^ s₂ - x ^ s₁) j := by
      intro j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, map_sub, Finsupp.sub_apply, Int.cast_sub, sub_eq_zero]
      exact (congrFun heq j).symm
    refine ⟨∑ j, (b.repr (x ^ s₂ - x ^ s₁) j / N) • b j, ?_⟩
    rw [← Nat.cast_comm, ← Int.cast_natCast, ← zsmul_eq_mul, Finset.smul_sum]
    conv_lhs => rw [← b.sum_repr (x ^ s₂ - x ^ s₁)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, Int.mul_ediv_cancel' (hd j)]
  obtain ⟨s₁, s₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite red
  rcases lt_or_gt_of_ne hne with h | h
  · exact key s₁ s₂ h heq
  · exact key s₂ s₁ h heq.symm

theorem idem_gen {O : Type} [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] (x : Subring.center O) (p : ℕ)
    (hp : p.Prime) (n : ℕ) (hn : 0 < n) : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ c : O, (∃ e : O, c * c - c = e * n) ∧
      (∃ u v : O, 1 - c = u * (x : O) ^ j + v * (p : O) ^ j) ∧ (∃ u : O, (x : O) ^ j * c = u * n) ∧
      ∃ u : O, (p : O) ^ j * c = u * n := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  obtain ⟨i, t, ht, y, hy⟩ := pigeon (x : O) (p ^ a) (pow_pos hp.pos a)
  have descentField1 : ∀ (z : Subring.center O) (w : O), (z : O) * w = w * z :=
    fun z w => (Subring.mem_center_iff.1 z.2 w).symm
  have per : ∀ s r, i ≤ r → ∃ w : O, (x : O) ^ (r + s * t) - (x : O) ^ r = w * ((p ^ a : ℕ) : O) := by
    intro s
    induction s with
    | zero => intro r _; exact ⟨0, by simp⟩
    | succ s ih =>
      intro r hr
      obtain ⟨w, hw⟩ := ih r hr
      refine ⟨(x : O) ^ (r + s * t - i) * y + w, ?_⟩
      have e1 : (x : O) ^ (r + (s + 1) * t) = (x : O) ^ (r + s * t - i) * (x : O) ^ (i + t) := by
        rw [← pow_add]; congr 1; rw [Nat.succ_mul]; generalize s * t = q; omega
      have e2 : (x : O) ^ (r + s * t) = (x : O) ^ (r + s * t - i) * (x : O) ^ i := by
        rw [← pow_add]; congr 1; generalize s * t = q; omega
      rw [add_mul _ w, mul_assoc, ← hy, mul_sub, ← e1, ← e2, ← hw]; abel
  refine ⟨a + i, fun j hj => ?_⟩
  have hk : j + 1 ≤ (j + 1) * t := Nat.le_mul_of_pos_right _ ht
  obtain ⟨w₁, hw₁⟩ := per (j + 1) ((j + 1) * t) (by omega)
  obtain ⟨w₂, hw₂⟩ := per (j + 1) j (by omega)
  have hcop : IsCoprime (m : ℤ) ((p : ℤ) ^ j) := by
    have : Nat.Coprime m (p ^ j) :=
      Nat.Coprime.pow_right j (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm))
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  obtain ⟨α, β, hαβ⟩ := hcop
  set K := (j + 1) * t with hK
  set c₁ : Subring.center O := 1 - x ^ K with hc₁
  set A : Subring.center O := ((α * m : ℤ) : Subring.center O) with hA
  set B : Subring.center O := ((β : ℤ) : Subring.center O) with hB
  have hAB : A = 1 - B * (p : Subring.center O) ^ j := by
    rw [hA, hB, eq_sub_iff_add_eq]
    exact_mod_cast congrArg (fun z : ℤ => (z : Subring.center O)) hαβ
  have hpj : (p : Subring.center O) ^ j = (p : Subring.center O) ^ (j - a) * (p : Subring.center O) ^ a := by
    rw [← pow_add]; congr 1; omega
  have hN : ((p ^ a : ℕ) : O) = (((p : Subring.center O) ^ a : Subring.center O) : O) := by push_cast; rfl
  have hn' : ((p ^ a * m : ℕ) : O) = ((p : Subring.center O) ^ a * (m : Subring.center O) : Subring.center O) := by
    push_cast; rfl
  have hcc : ((c₁ : Subring.center O) : O) = 1 - (x : O) ^ K := by rw [hc₁]; push_cast; rfl
  have hAO : ((A : Subring.center O) : O) = (α : O) * (m : O) := by rw [hA]; push_cast; rfl
  have hnO : ((p ^ a * m : ℕ) : O) = ((p ^ a : ℕ) : O) * (m : O) := Nat.cast_mul _ _
  have hmv : ∀ (W : O), (A : O) * (W * ((p ^ a : ℕ) : O)) = ((α : O) * W) * ((p ^ a * m : ℕ) : O) := by
    intro W
    rw [hAO, hnO, mul_assoc, mul_assoc, ← mul_assoc (m : O), Nat.cast_comm m W, mul_assoc W,
      Nat.cast_comm m (((p ^ a : ℕ) : O)), ← mul_assoc W]
  refine ⟨((A * c₁ : Subring.center O) : O), ?_, ?_, ?_, ?_⟩
  · set Z₁ : Subring.center O := B * (p : Subring.center O) ^ (j - a) * c₁ * c₁ with hZ₁
    have e1 : A * c₁ * (A * c₁) - A * c₁ = A * ((c₁ * c₁ - c₁) - Z₁ * (p : Subring.center O) ^ a) := by
      rw [hZ₁]; linear_combination (A * c₁ * c₁) * hAB - (A * c₁ * c₁ * B) * hpj
    have e2 : (c₁ : O) * (c₁ : O) - (c₁ : O) = w₁ * (p : O) ^ a := by
      have := hw₁; push_cast at this; rw [← this, hcc, pow_add]; noncomm_ring
    refine ⟨(α : O) * (w₁ - (Z₁ : O)), ?_⟩
    have e3 := congrArg Subtype.val e1
    rw [← hmv]
    push_cast at e3 ⊢
    rw [e3, e2, sub_mul]
  · refine ⟨((x ^ (K - j) : Subring.center O) : O), ((B * c₁ : Subring.center O) : O), ?_⟩
    have hxx : x ^ (K - j) * x ^ j = x ^ K := by rw [← pow_add]; congr 1; omega
    have e1 : 1 - A * c₁ = x ^ (K - j) * x ^ j + B * c₁ * (p : Subring.center O) ^ j := by
      rw [hc₁]; linear_combination (-1 : Subring.center O) * hxx + (-(1 - x ^ K)) * hAB
    have h2 := congrArg Subtype.val e1
    push_cast at h2 ⊢
    exact h2
  · refine ⟨-((α : O) * w₂), ?_⟩
    have e1 : (x : O) ^ j * (c₁ : O) = -(w₂ * ((p ^ a : ℕ) : O)) := by
      rw [← hw₂, hcc, mul_sub, mul_one, ← pow_add]; abel
    rw [neg_mul, ← hmv, Subring.coe_mul, ← mul_assoc, ← descentField1 A ((x : O) ^ j), mul_assoc, e1, mul_neg]
  · refine ⟨(((α : Subring.center O) * (p : Subring.center O) ^ (j - a) * c₁ : Subring.center O) : O), ?_⟩
    rw [hn']
    have : (p : Subring.center O) ^ j * (A * c₁) =
        (α : Subring.center O) * (p : Subring.center O) ^ (j - a) * c₁ * ((p : Subring.center O) ^ a * m) := by
      rw [hpj, hA]; push_cast; ring
    have h2 := congrArg Subtype.val this
    push_cast at h2 ⊢
    exact h2

theorem idemZ_holds : PrimaryTorsionIdempotentExists := by
  intro k _ _ D w l n hn
  exact idem_gen l.b₀ l.p l.prime n hn

end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace FiniteSubgroupOrder
section
variable {R : Type} [CommRing R] {g : ℕ} (X : AbS R g)

theorem ord_congr {S S' : ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop}
    (h : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), S T x ↔ S' T x) {d : ℕ}
    (hd : Ord X S d) : Ord X S' d := by
  obtain ⟨𝒯, i1, i2, x₀, a, b, c, e⟩ := hd
  exact ⟨𝒯, i1, i2, x₀, a, b, c, fun T _ _ x => ⟨by rw [← h]; exact (e T x).1, (e T x).2⟩⟩

theorem ord_unique {S : ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop} {d d' : ℕ}
    (h : Ord X S d) (h' : Ord X S d') : d = d' := by
  obtain ⟨𝒯, _, _, x₀, _, _, rk, r⟩ := h
  obtain ⟨𝒯', _, _, x₀', _, _, rk', r'⟩ := h'
  have s : S 𝒯 x₀ := ((r 𝒯 x₀).1).2 ⟨AlgHom.id R 𝒯, pmap_id X x₀⟩
  have s' : S 𝒯' x₀' := ((r' 𝒯' x₀').1).2 ⟨AlgHom.id R 𝒯', pmap_id X x₀'⟩
  obtain ⟨f, hf⟩ := ((r' 𝒯 x₀).1).1 s
  obtain ⟨f', hf'⟩ := ((r 𝒯' x₀').1).1 s'
  have e1 : f.comp f' = AlgHom.id R 𝒯 := (r 𝒯 x₀).2 _ _ (by rw [← pmap_comp, hf', hf, pmap_id])
  have e2 : f'.comp f = AlgHom.id R 𝒯' := (r' 𝒯' x₀').2 _ _ (by rw [← pmap_comp, hf, hf', pmap_id])
  rw [← rk, ← rk']
  exact (AlgEquiv.ofAlgHom f' f e2 e1).toLinearEquiv.finrank_eq

theorem ord_mul [Nontrivial R] {S S₁ S₂ : ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop} {d d₁ d₂ : ℕ}
    (h : Ord X S d) (h₁ : Ord X S₁ d₁) (h₂ : Ord X S₂ d₂)
    (hadd : ∀ (T : Type) [CommRing T] [Algebra R T] (x y : X.P T), S₁ T x → S₂ T y → S T (x + y))
    (hdec : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), S T x →
      ∃ y z, S₁ T y ∧ S₂ T z ∧ x = y + z)
    (huniq : ∀ (T : Type) [CommRing T] [Algebra R T] (y z y' z' : X.P T), S₁ T y → S₂ T z → S₁ T y' →
      S₂ T z' → y + z = y' + z' → y = y' ∧ z = z') : d = d₁ * d₂ := by
  obtain ⟨𝒯, _, _, x₀, _, _, rk, r⟩ := h
  obtain ⟨𝒯₁, _, _, x₁, _, _, rk₁, r₁⟩ := h₁
  obtain ⟨𝒯₂, _, _, x₂, _, _, rk₂, r₂⟩ := h₂
  let i₁ : 𝒯₁ →ₐ[R] 𝒯₁ ⊗[R] 𝒯₂ := Algebra.TensorProduct.includeLeft
  let i₂ : 𝒯₂ →ₐ[R] 𝒯₁ ⊗[R] 𝒯₂ := Algebra.TensorProduct.includeRight
  have s₁ : S₁ _ (P.map X i₁ x₁) := ((r₁ _ _).1).2 ⟨i₁, rfl⟩
  have s₂ : S₂ _ (P.map X i₂ x₂) := ((r₂ _ _).1).2 ⟨i₂, rfl⟩
  obtain ⟨f, hf⟩ := ((r _ _).1).1 (hadd _ _ _ s₁ s₂)
  have s : S 𝒯 x₀ := ((r 𝒯 x₀).1).2 ⟨AlgHom.id R 𝒯, pmap_id X x₀⟩
  obtain ⟨y₁, y₂, t₁, t₂, hy⟩ := hdec 𝒯 x₀ s
  obtain ⟨h₁, hh₁⟩ := ((r₁ _ _).1).1 t₁
  obtain ⟨h₂, hh₂⟩ := ((r₂ _ _).1).1 t₂
  let hh : 𝒯₁ ⊗[R] 𝒯₂ →ₐ[R] 𝒯 := Algebra.TensorProduct.lift h₁ h₂ (fun _ _ => Commute.all _ _)
  have c₁ : hh.comp i₁ = h₁ := by ext a; simp [hh, i₁]
  have c₂ : hh.comp i₂ = h₂ := by ext a; simp [hh, i₂]
  have e1 : hh.comp f = AlgHom.id R 𝒯 := (r 𝒯 x₀).2 _ _ (by
    rw [← pmap_comp, hf, map_add, pmap_comp, pmap_comp, c₁, c₂, hh₁, hh₂, pmap_id, ← hy])
  have gy : P.map X f y₁ + P.map X f y₂ = P.map X i₁ x₁ + P.map X i₂ x₂ := by
    rw [← map_add, ← hy, hf]
  have u₁ : S₁ _ (P.map X f y₁) := ((r₁ _ _).1).2 ⟨f.comp h₁, by rw [← hh₁, pmap_comp]⟩
  have u₂ : S₂ _ (P.map X f y₂) := ((r₂ _ _).1).2 ⟨f.comp h₂, by rw [← hh₂, pmap_comp]⟩
  obtain ⟨v₁, v₂⟩ := huniq _ _ _ _ _ u₁ u₂ s₁ s₂ gy
  have e2 : f.comp h₁ = i₁ := (r₁ _ (0 : X.P (𝒯₁ ⊗[R] 𝒯₂))).2 _ _ (by rw [← pmap_comp, hh₁, v₁])
  have e3 : f.comp h₂ = i₂ := (r₂ _ (0 : X.P (𝒯₁ ⊗[R] 𝒯₂))).2 _ _ (by rw [← pmap_comp, hh₂, v₂])
  have e4 : f.comp hh = AlgHom.id R _ := by
    apply Algebra.TensorProduct.ext
    · refine AlgHom.ext fun a => ?_
      have h3 : hh (i₁ a) = h₁ a := AlgHom.congr_fun c₁ a
      show f (hh (i₁ a)) = i₁ a
      rw [h3]; exact AlgHom.congr_fun e2 a
    · refine AlgHom.ext fun a => ?_
      have h3 : hh (i₂ a) = h₂ a := AlgHom.congr_fun c₂ a
      show f (hh (i₂ a)) = i₂ a
      rw [h3]; exact AlgHom.congr_fun e3 a
  rw [← rk, ← rk₁, ← rk₂, (AlgEquiv.ofAlgHom f hh e4 e1).toLinearEquiv.finrank_eq,
    Module.finrank_tensorProduct]
end

section
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {g g' : ℕ} (X : AbS R g) (Y : AbS R g')

theorem ord_part (φ : Hom X Y) (n : ℕ)
    (hn0 : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), Hom.app φ _ x = 0 → n • x = 0)
    (𝒦 : Type) [CommRing 𝒦] [Algebra R 𝒦] [Module.Finite R 𝒦] [Module.Free R 𝒦] (k₀ : X.P 𝒦)
    (hrep : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
      Hom.app φ _ x = 0 ↔ ∃ h : 𝒦 →ₐ[R] T, P.map X h k₀ = x)
    (hu : ∀ (T : Type) [CommRing T] [Algebra R T] (h h' : 𝒦 →ₐ[R] T), P.map X h k₀ = P.map X h' k₀ → h = h')
    (c : ℤ) (hc : (n : ℤ) ∣ c * c - c) :
    ∃ d, Ord X (fun _ _ _ x => Hom.app φ _ x = 0 ∧ c • x = x) d := by
  have hk₀ : Hom.app φ _ k₀ = 0 := (hrep 𝒦 k₀).2 ⟨AlgHom.id R 𝒦, pmap_id X k₀⟩
  obtain ⟨ε, hε⟩ := (hrep 𝒦 (c • k₀)).1 (by rw [map_zsmul, hk₀, smul_zero])
  have hnat : ∀ (T : Type) [CommRing T] [Algebra R T] (h : 𝒦 →ₐ[R] T),
      P.map X (h.comp ε) k₀ = c • P.map X h k₀ := by
    intro T _ _ h
    rw [← pmap_comp, hε, map_zsmul]
  have hcc : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), Hom.app φ _ x = 0 →
      c • c • x = c • x := by
    intro T _ _ x hx
    obtain ⟨m, hm⟩ := hc
    have h1 : (c * c - c) • x = 0 := by
      rw [hm, mul_comm, mul_smul, natCast_zsmul, hn0 T x hx, smul_zero]
    rw [sub_smul, sub_eq_zero, mul_smul] at h1
    exact h1
  refine ord_of_idem X _ 𝒦 k₀ ε ?_ (fun T _ _ x => ?_) hu
  · apply hu 𝒦
    rw [hnat, hε, hcc 𝒦 k₀ hk₀]
  · constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h, rfl⟩ := (hrep T x).1 h1
      exact ⟨h, hu T _ _ (by rw [hnat, h2]), rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨(hrep T _).2 ⟨h, rfl⟩, by rw [← hnat, hh]⟩

theorem ord_split (kr : KerRep) {X Y : AbS R g} (φ : Hom X Y) (ψ : Hom Y X) (u v : ℕ) (hu0 : 0 < u) (hv0 : 0 < v)
    (huv : Nat.Coprime u v) (hψ : Hom.comp ψ φ = (u * v) • Hom.id X) :
    ∃ D d₁ d₂, Ord X (fun _ _ _ x => Hom.app φ _ x = 0) D ∧
      Ord X (fun _ _ _ x => Hom.app φ _ x = 0 ∧ u • x = 0) d₁ ∧
      Ord X (fun _ _ _ x => Hom.app φ _ x = 0 ∧ v • x = 0) d₂ ∧ D = d₁ * d₂ := by
  obtain ⟨𝒦, _, _, k₀, hf, hfr, hrep, hU⟩ := kr R g X Y φ ψ (u * v) (Nat.mul_pos hu0 hv0) hψ
  have hn0 : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), Hom.app φ _ x = 0 → (u * v) • x = 0 := by
    intro T _ _ x hx
    rw [← Hom.app_nsmul_id, ← hψ, Hom.comp_app, hx, map_zero]
  obtain ⟨a, b, hab⟩ : IsCoprime (u : ℤ) (v : ℤ) := Nat.isCoprime_iff_coprime.2 huv
  have zu : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), Hom.app φ _ x = 0 →
      (a * u) • x + (b * v) • x = x := by
    intro T _ _ x _
    rw [← add_smul, hab, one_smul]
  have zk : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), Hom.app φ _ x = 0 →
      (u : ℤ) • (v : ℤ) • x = 0 := by
    intro T _ _ x hx
    rw [natCast_zsmul, natCast_zsmul, smul_smul]; exact hn0 T x hx
  have hc₁ : ((u * v : ℕ) : ℤ) ∣ (b * v) * (b * v) - b * v :=
    ⟨-a * b, by push_cast; linear_combination (b * v) * hab⟩
  have hc₂ : ((u * v : ℕ) : ℤ) ∣ (a * u) * (a * u) - a * u :=
    ⟨-a * b, by push_cast; linear_combination (a * u) * hab⟩
  obtain ⟨d₁, h₁⟩ := ord_part X Y φ (u * v) hn0 𝒦 k₀ hrep hU (b * v) hc₁
  obtain ⟨d₂, h₂⟩ := ord_part X Y φ (u * v) hn0 𝒦 k₀ hrep hU (a * u) hc₂
  have e₁ : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
      (Hom.app φ _ x = 0 ∧ (b * v) • x = x) ↔ (Hom.app φ _ x = 0 ∧ u • x = 0) := by
    intro T _ _ x
    refine and_congr_right fun hx => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, ← natCast_zsmul, smul_smul, mul_comm, mul_assoc, mul_smul, mul_comm, mul_smul, zk T x hx,
        smul_zero]
    · have := zu T x hx
      rwa [mul_smul, natCast_zsmul x u, h, smul_zero, zero_add] at this
  have e₂ : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
      (Hom.app φ _ x = 0 ∧ (a * u) • x = x) ↔ (Hom.app φ _ x = 0 ∧ v • x = 0) := by
    intro T _ _ x
    refine and_congr_right fun hx => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, ← natCast_zsmul, smul_smul, mul_comm, mul_assoc, mul_smul, mul_smul, zk T x hx, smul_zero]
    · have := zu T x hx
      rwa [mul_smul b, natCast_zsmul x v, h, smul_zero, add_zero] at this
  have h₁' := ord_congr X e₁ h₁
  have h₂' := ord_congr X e₂ h₂
  have h : Ord X (fun _ _ _ x => Hom.app φ _ x = 0) (Module.finrank R 𝒦) :=
    ⟨𝒦, inferInstance, inferInstance, k₀, hf, hfr, rfl, fun T _ _ x => ⟨hrep T x, hU T⟩⟩
  refine ⟨_, d₁, d₂, h, h₁', h₂', ord_mul X h h₁' h₂' ?_ ?_ ?_⟩
  · intro T _ _ x y hx hy
    rw [map_add, hx.1, hy.1, add_zero]
  · intro T _ _ x hx
    have hk := zk T x hx
    have hs : (b * v) • x + (a * u) • x = x := by rw [add_comm]; exact zu T x hx
    refine ⟨(b * v) • x, (a * u) • x, ⟨by rw [map_zsmul, hx, smul_zero], ?_⟩,
      ⟨by rw [map_zsmul, hx, smul_zero], ?_⟩, hs.symm⟩
    · rw [← natCast_zsmul, smul_smul, mul_comm, mul_assoc, mul_smul, mul_comm, mul_smul, hk, smul_zero]
    · rw [← natCast_zsmul, smul_smul, mul_comm, mul_assoc, mul_smul, mul_smul, hk, smul_zero]
  · intro T _ _ y z y' z' hy hz hy' hz' e
    have hy0 : (y - y') = z' - z := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm z' y']; exact e
    have ku : u • (y - y') = 0 := by rw [smul_sub, hy.2, hy'.2, sub_zero]
    have kv : v • (y - y') = 0 := by rw [hy0, smul_sub, hz.2, hz'.2, sub_zero]
    have h0 : y - y' = 0 := by
      have := zu T (y - y') (by rw [map_sub, hy.1, hy'.1, sub_zero])
      rw [mul_smul, natCast_zsmul _ u, ku, mul_smul, natCast_zsmul _ v, kv, smul_zero, smul_zero, add_zero] at this
      exact this.symm
    have h1 : z' - z = 0 := by rw [← hy0, h0]
    exact ⟨sub_eq_zero.1 h0, (sub_eq_zero.1 h1).symm⟩
end
end FiniteSubgroupOrder
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS FiniteSubgroupOrder
namespace FrobeniusSymmetricTensors

theorem kernel_representable_mono {R : Type} [CommRing R] [IsNoetherianRing R] {g g' : ℕ} (X : AbS R g)
    (Y : AbS R g') (φ : Hom X Y) [IsFinite (Hom.m φ)] [Flat (Hom.m φ)] (z : Sp R ⟶ Y.A) (hzY : z ≫ Y.f = 𝟙 _)
    (hzero : ∀ (T : Type) [CommRing T] [Algebra R T], (0 : Y.P T).1 = spm (algebraMap R T) ≫ z) :
    ∃ (𝒦 : Type) (_ : CommRing 𝒦) (_ : Algebra R 𝒦) (k₀ : X.P 𝒦), Module.Finite R 𝒦 ∧ Module.Projective R 𝒦 ∧
      (∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
        Hom.app φ _ x = 0 ↔ ∃ h : 𝒦 →ₐ[R] T, P.map X h k₀ = x) ∧
      ∀ (T : Type) [CommRing T] (h h' : 𝒦 →+* T), spm h ≫ k₀.1 = spm h' ≫ k₀.1 →
        h.comp (algebraMap R 𝒦) = h'.comp (algebraMap R 𝒦) → h = h' := by
  haveI : IsFinite (pullback.snd (Hom.m φ) z) := inferInstance
  haveI : Flat (pullback.snd (Hom.m φ) z) := inferInstance
  haveI : IsAffine (pullback (Hom.m φ) z) := isAffine_of_isAffineHom (pullback.snd (Hom.m φ) z)
  let φ₀ : CommRingCat.of R ⟶ Γ(pullback (Hom.m φ) z, ⊤) := Spec.preimage ((pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z)
  have hφ₀ : Spec.map φ₀ = (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z := Spec.map_preimage _
  letI : Algebra R Γ(pullback (Hom.m φ) z, ⊤) := φ₀.hom.toAlgebra
  have hspm : spm (algebraMap R Γ(pullback (Hom.m φ) z, ⊤)) = (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.snd (Hom.m φ) z := hφ₀
  have hfin : Module.Finite R Γ(pullback (Hom.m φ) z, ⊤) := by
    have : IsFinite (Spec.map φ₀) := by rw [hφ₀]; infer_instance
    exact (IsFinite.SpecMap_iff φ₀).1 this
  have hflat : Module.Flat R Γ(pullback (Hom.m φ) z, ⊤) := by
    have : Flat (Spec.map φ₀) := by rw [hφ₀]; infer_instance
    exact Flat.SpecMap_iff.1 this
  haveI := hfin
  haveI := hflat
  haveI : Module.FinitePresentation R Γ(pullback (Hom.m φ) z, ⊤) := Module.finitePresentation_of_finite R _
  have hfree : Module.Projective R Γ(pullback (Hom.m φ) z, ⊤) := Module.Flat.projective_of_finitePresentation
  have hfstX : pullback.fst (Hom.m φ) z ≫ X.f = pullback.snd (Hom.m φ) z := by
    rw [← Hom.over φ, ← Category.assoc, pullback.condition, Category.assoc, hzY, Category.comp_id]
  let k₀ : X.P Γ(pullback (Hom.m φ) z, ⊤) := ⟨(pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _, by rw [Category.assoc, hfstX, hspm]⟩
  have hker : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T),
      Hom.app φ _ x = 0 ↔ x.1 ≫ Hom.m φ = spm (algebraMap R T) ≫ z := by
    intro T _ _ x
    rw [← hzero]
    exact ⟨fun h => by rw [← h]; rfl, fun h => Subtype.ext h⟩
  refine ⟨Γ(pullback (Hom.m φ) z, ⊤), inferInstance, inferInstance, k₀, hfin, hfree, fun T _ _ x => ⟨fun hx => ?_, ?_⟩, ?_⟩
  · have w := (hker T x).1 hx
    have hr : Spec.map (Spec.preimage (pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom)) =
        pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom := Spec.map_preimage _
    set r := Spec.preimage (pullback.lift x.1 (spm (algebraMap R T)) w ≫ (pullback (Hom.m φ) z).isoSpec.hom)
    have hcomm : r.hom.comp (algebraMap R Γ(pullback (Hom.m φ) z, ⊤)) = algebraMap R T := by
      have e1 : Spec.map r ≫ Spec.map φ₀ = spm (algebraMap R T) := by
        rw [hr, hφ₀, Category.assoc, Iso.hom_inv_id_assoc]; exact pullback.lift_snd _ _ _
      rw [← Spec.map_comp] at e1
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective e1)
    refine ⟨{ r.hom with commutes' := fun a => RingHom.congr_fun hcomm a }, ?_⟩
    apply Subtype.ext
    show Spec.map (CommRingCat.ofHom r.hom) ≫ (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _ = x.1
    rw [CommRingCat.ofHom_hom, hr, Category.assoc, Iso.hom_inv_id_assoc]
    exact pullback.lift_fst _ _ _
  · rintro ⟨h, rfl⟩
    rw [hker]
    show (spm h.toRingHom ≫ (pullback (Hom.m φ) z).isoSpec.inv ≫ pullback.fst _ _) ≫ Hom.m φ = _
    simp only [Category.assoc]
    rw [pullback.condition, ← Category.assoc (pullback (Hom.m φ) z).isoSpec.inv, ← hspm, ← Category.assoc, specMap_algHom_comp_algebraMap₂]
  · intro T _ h h' e hc
    have hsn : ∀ u : Γ(pullback (Hom.m φ) z, ⊤) →+* T, u.comp (algebraMap R _) = h'.comp (algebraMap R _) →
        (spm u ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.snd (Hom.m φ) z = spm (h'.comp (algebraMap R _)) := by
      intro u hu
      rw [Category.assoc, ← hspm, ← hu, spm, spm, spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have e1 : (spm h ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.fst _ _ =
        (spm h' ≫ (pullback (Hom.m φ) z).isoSpec.inv) ≫ pullback.fst _ _ := by
      simp only [Category.assoc]
      exact e
    have e2 : spm h ≫ (pullback (Hom.m φ) z).isoSpec.inv = spm h' ≫ (pullback (Hom.m φ) z).isoSpec.inv :=
      pullback.hom_ext e1 (by rw [hsn h hc, hsn h' rfl])
    have e3 := Spec.map_injective ((cancel_mono _).1 e2)
    exact congrArg CommRingCat.Hom.hom e3
end FrobeniusSymmetricTensors
end UnitaryShimuraModels
end
end
section
noncomputable section
namespace UnitaryShimuraModels
open FiniteSubgroupOrder

theorem ordCalc_of_ordTor (hI : IsogOf) (hb : PointBaseChange) (ht : OrdTor) : OrdCalc :=
  OrdCalc_of (OrdIdem_of (KerRep_of hI) idemZ_holds) ht hb

theorem frob_of_frobV (hI : IsogOf) (hV : FrobeniusVerschiebungExists) (hP : FrobeniusPullbackPower) : Frob := Frob_of hI hV hP
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace SpecialisationMapLemmas
variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}

theorem specMap_comp₂₄ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by
  simp only [spm, CommRingCat.ofHom_comp, Spec.map_comp]

theorem eq_of_specMap_eq₃ {A B : Type} [CommRing A] [CommRing B] {φ ψ : A →+* B} (h : spm φ = spm ψ) : φ = ψ :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem zero_val (Y : AbS R g') (T : Type) [CommRing T] [Algebra R T] :
    (0 : Y.P T).1 = spm (algebraMap R T) ≫ (0 : Y.Pt (𝟙 (Sp R))).1 :=
  (congrArg Subtype.val (map_zero (Pt.res Y (spm (algebraMap R T)) (Category.comp_id _)))).symm

theorem app_pmap (φ : Hom X Y) {T T' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (h : T →ₐ[R] T') (x : X.P T) : Hom.app φ _ (P.map X h x) = P.map Y h (Hom.app φ _ x) :=
  Hom.app_res φ _ _ x

theorem ord_ker [IsNoetherianRing R] [IsLocalRing R] (φ : Hom X Y) (hφ : IsIsog φ) :
    ∃ d, Ord X (fun T _ _ x => Hom.app φ _ x = 0) d := by
  obtain ⟨h1, h2, -⟩ := hφ
  let e₀ : Sp R ⟶ Y.A := (0 : Y.Pt (𝟙 (Sp R))).1
  let p1 : pullback e₀ (Hom.m φ) ⟶ Sp R := pullback.fst _ _
  let p2 : pullback e₀ (Hom.m φ) ⟶ X.A := pullback.snd _ _
  haveI : IsFinite p1 := MorphismProperty.pullback_fst _ _ h1
  haveI : Flat p1 := MorphismProperty.pullback_fst _ _ h2
  haveI : IsAffine (pullback e₀ (Hom.m φ)) := isAffine_of_isAffineHom p1
  let Q := pullback e₀ (Hom.m φ)
  let B : Type := Γ(Q, ⊤)
  let e : Sp B ⟶ Sp R := Q.isoSpec.inv ≫ p1
  let h : R →+* B := (Spec.preimage e).hom
  have he : spm h = e := Spec.map_preimage e
  letI : Algebra R B := h.toAlgebra
  have cond : p1 ≫ e₀ = p2 ≫ Hom.m φ := pullback.condition
  have he' : spm (algebraMap R B) = e := he
  haveI : IsFinite e := inferInstance
  haveI : Flat e := inferInstance
  have hfin : Module.Finite R B := by
    have : IsFinite (spm (algebraMap R B)) := he' ▸ inferInstance
    have := (IsFinite.SpecMap_iff _).1 this
    exact RingHom.finite_algebraMap.1 (by simpa using this)
  have hflat : Module.Flat R B := by
    have : Flat (spm (algebraMap R B)) := he' ▸ inferInstance
    have := Flat.SpecMap_iff.1 this
    exact RingHom.flat_algebraMap_iff.1 (by simpa using this)
  have hfree : Module.Free R B := Module.free_of_flat_of_isLocalRing
  have hover : (Q.isoSpec.inv ≫ p2) ≫ X.f = spm (algebraMap R B) := by
    rw [he', Category.assoc, ← Hom.over φ, ← Category.assoc p2, ← cond]
    simp only [e, Category.assoc]
    rw [show e₀ ≫ Y.f = 𝟙 _ from (0 : Y.Pt (𝟙 (Sp R))).2, Category.comp_id]
  let x₀ : X.P B := ⟨Q.isoSpec.inv ≫ p2, hover⟩
  have hx₀ : Hom.app φ _ x₀ = 0 := by
    apply Subtype.ext
    refine Eq.trans ?_ (zero_val Y B).symm
    show (Q.isoSpec.inv ≫ p2) ≫ Hom.m φ = spm (algebraMap R B) ≫ e₀
    rw [he']
    simp only [Category.assoc, ← cond, e]
  refine ⟨Module.finrank R B, B, inferInstance, inferInstance, x₀, hfin, hfree, rfl, fun T _ _ x => ⟨⟨fun hx => ?_, ?_⟩, fun a b hab => ?_⟩⟩
  · have hc : spm (algebraMap R T) ≫ e₀ = x.1 ≫ Hom.m φ := by
      have := congrArg Subtype.val hx
      rw [zero_val] at this
      exact this.symm
    let l : Sp T ⟶ Q := pullback.lift _ _ hc
    let f : B →+* T := (Spec.preimage (l ≫ Q.isoSpec.hom)).hom
    have hf : spm f = l ≫ Q.isoSpec.hom := Spec.map_preimage _
    have hf2 : spm f ≫ Q.isoSpec.inv = l := by rw [hf]; simp
    have hcomm : f.comp (algebraMap R B) = algebraMap R T := by
      apply (show Function.Injective (fun s : R →+* T => spm s) from fun a b hab => ?_)
      · show spm (f.comp (algebraMap R B)) = spm (algebraMap R T)
        rw [specMap_comp₂₄, he']
        show spm f ≫ Q.isoSpec.inv ≫ p1 = _
        rw [← Category.assoc, hf2]
        exact pullback.lift_fst _ _ _
      · exact eq_of_specMap_eq₃ hab
    let fa : B →ₐ[R] T := { f with commutes' := fun r => congrArg (fun s : R →+* T => s r) hcomm }
    refine ⟨fa, Subtype.ext ?_⟩
    show spm f ≫ Q.isoSpec.inv ≫ p2 = x.1
    rw [← Category.assoc, hf2]
    exact pullback.lift_snd _ _ _
  · rintro ⟨f, rfl⟩
    rw [app_pmap, hx₀, map_zero]
  · have hx := congrArg Subtype.val hab
    simp only [P.map, Pt.res_val, x₀] at hx
    have h1 : spm a.toRingHom ≫ Q.isoSpec.inv = spm b.toRingHom ≫ Q.isoSpec.inv := by
      apply pullback.hom_ext
      · have e1 : ∀ c : B →ₐ[R] T, (spm c.toRingHom ≫ Q.isoSpec.inv) ≫ pullback.fst _ _ = spm (algebraMap R T) := by
          intro c
          rw [Category.assoc]
          show spm c.toRingHom ≫ e = _
          rw [← he', ← specMap_comp₂₄]
          congr 1
          exact c.comp_algebraMap
        rw [e1, e1]
      · simpa [p2, Category.assoc] using hx
    have h2 : spm a.toRingHom = spm b.toRingHom := by
      rwa [cancel_mono] at h1
    have := eq_of_specMap_eq₃ h2
    exact AlgHom.coe_ringHom_injective this

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace SpecialisationMapLemmas
variable {R : Type} [CommRing R] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}

theorem ker_inj [IsNoetherianRing R] [IsLocalRing R] (d : X.Lie) (d' : Y.Lie) (φ : Hom X Y) (hφ : IsIsog φ)
    (D : d.V →ₗ[R] d'.V) (hD : Lie.IsDifferentialOf d d' φ D) (hb : Function.Bijective D)
    {S κ : Type} [CommRing S] [IsLocalRing S] [Algebra R S] [CommRing κ] [Nontrivial κ] [Algebra R κ]
    (ρ : S →ₐ[R] κ) (x : X.P S) (hx : Hom.app φ _ x = 0) (h0 : P.map X ρ x = 0) : x = 0 := by
  obtain ⟨n, 𝒯, _, _, x₀, hfin, hfree, -, hrep⟩ := ord_ker φ hφ
  haveI : IsNoetherianRing 𝒯 := IsNoetherianRing.of_finite R 𝒯
  obtain ⟨ε, hε⟩ := ((hrep R 0).1).1 (map_zero _)
  have key : ∀ (T : Type) [CommRing T] [Algebra R T] (f : 𝒯 →ₐ[R] T), P.map X f x₀ = 0 →
      f = (Algebra.ofId R T).comp ε := by
    intro T _ _ f hf
    refine (hrep T 0).2 _ _ (hf.trans ?_)
    rw [← FiniteSubgroupOrder.pmap_comp, hε, map_zero]
  let I : Ideal 𝒯 := RingHom.ker ε
  have sub : ∀ t, t - algebraMap R 𝒯 (ε t) ∈ I := fun t => by
    simp [I, RingHom.mem_ker]
  let T := 𝒯 ⧸ (I * I)
  let mk : 𝒯 →ₐ[R] T := Ideal.Quotient.mkₐ R (I * I)
  let J : Ideal T := I.map (Ideal.Quotient.mk (I * I))
  have hJ : J * J = ⊥ := by
    simp only [J]
    rw [← Ideal.map_mul, Ideal.map_quotient_self]
  let xb : X.P T := P.map X mk x₀
  have hxb : Hom.app φ _ xb = 0 := ((hrep T xb).1).2 ⟨mk, rfl⟩
  have h2 : P.map X (Ideal.Quotient.mkₐ R J) xb = 0 := by
    have hq : (Ideal.Quotient.mkₐ R J).comp mk = (Algebra.ofId R _).comp ε := by
      ext t
      have : Ideal.Quotient.mkₐ R J (mk (t - algebraMap R 𝒯 (ε t))) = 0 := by
        show Ideal.Quotient.mk J (Ideal.Quotient.mk (I * I) _) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (sub t))
      rw [map_sub, map_sub, sub_eq_zero] at this
      simpa [Algebra.ofId_apply] using this
    simp only [xb]
    rw [FiniteSubgroupOrder.pmap_comp, hq, ← FiniteSubgroupOrder.pmap_comp, hε, map_zero]
  obtain ⟨v, hv⟩ := (d.range T J hJ xb).2 h2
  have happ : ∀ v : J ⊗[R] d.V, Hom.app φ _ (d.τ T J hJ v) = d'.τ T J hJ (D.lTensor J v) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact hD T J hJ a b
    | add a b ha hb => simp only [map_add, ha, hb]
  have hz : d'.τ T J hJ (D.lTensor J v) = 0 := by rw [← happ, hv, hxb]
  have hv0 : D.lTensor J v = 0 := d'.inj T J hJ (by rw [hz, map_zero])
  have hinj : Function.Injective (D.lTensor J) :=
    (LinearEquiv.lTensor J (LinearEquiv.ofBijective D hb)).injective
  have hv1 : v = 0 := hinj (by rw [hv0, map_zero])
  have hbar : xb = 0 := by rw [← hv, hv1, map_zero]
  have hmk := key T mk hbar
  have hI : I ≤ I * I := fun t ht => by
    have h3 := DFunLike.congr_fun hmk t
    have h4 : ε t = 0 := ht
    simp only [AlgHom.comp_apply, h4, map_zero] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.1 h3
  have idem : IsIdempotentElem I := le_antisymm Ideal.mul_le_left hI
  have fg : I.FG := IsNoetherian.noetherian I
  obtain ⟨e, he, hIe⟩ := (Ideal.isIdempotentElem_iff_of_fg I fg).1 idem
  obtain ⟨h, rfl⟩ := ((hrep S x).1).1 hx
  have hρ := key κ (ρ.comp h) (by rw [← FiniteSubgroupOrder.pmap_comp]; exact h0)
  have e_mem : e ∈ I := hIe ▸ Ideal.mem_span_singleton_self e
  have hρe : ρ (h e) = 0 := by
    have h3 := DFunLike.congr_fun hρ e
    have h4 : ε e = 0 := e_mem
    simpa [h4] using h3
  have hhe : h e = 0 := by
    have hid : h e * h e = h e := by rw [← map_mul, he.eq]
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (h e) with hu | hu
    · have h1 : h e = 1 := by
        have := hu.mul_left_cancel (hid.trans (mul_one _).symm)
        exact this
      rw [h1, map_one] at hρe
      exact absurd hρe one_ne_zero
    · apply hu.mul_left_cancel
      rw [mul_zero, sub_mul, one_mul, hid, sub_self]
  have hkill : ∀ t ∈ I, h t = 0 := fun t ht => by
    rw [hIe] at ht
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    rw [map_mul, hhe, mul_zero]
  have hh : h = (Algebra.ofId R S).comp ε := by
    ext t
    have := hkill _ (sub t)
    rw [map_sub, sub_eq_zero] at this
    simpa [Algebra.ofId_apply] using this
  rw [hh, ← FiniteSubgroupOrder.pmap_comp, hε, map_zero]

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing NumberField
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace SpecialisationMapLemmas
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}

theorem a_mul_a' (D : Dat k) : D.a * D.a' = (D.m₀ : D.Z) := by
  apply Subtype.ext
  have h1 : (D.a : D.O) + star (D.a : D.O) = D.t₀ := D.a_tr
  have h2 : star (D.a : D.O) = D.t₀ - (D.a : D.O) := by rw [← h1]; abel
  have h3 := D.a_mul_star
  rw [h2] at h3
  simpa [Dat.a'] using h3

theorem mem_of_s_mem {T : Type} [CommRing T] [IsLocalRing T] (l : Loc D w) (s : 𝓞 k →+* T) (hs : l.LiesOverPlace₃ s)
    {x : 𝓞 k} (hx : s x ∈ maximalIdeal T) : x ∈ w.asIdeal := by
  by_contra hn
  have hm : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨y, i, hi, e⟩ := hm.exists_inv hn
  have h1 : s y * s x + s i = 1 := by rw [← map_mul, ← map_add, e, map_one]
  have h2 : (1 : T) ∈ maximalIdeal T := h1 ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (hs _ hi)
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal T).ne_top h2

theorem Dv_bijective_of_etC {T V : Type} [CommRing T] [IsLocalRing T] [AddCommGroup V] [Module T V] [Module.Finite T V]
    (l : Loc D w) (s : 𝓞 k →+* T) (hs : l.LiesOverPlace₃ s) (Dv : D.O →+* Module.End T V)
    (hz : ∀ (z : D.Z) (v : V), Dv D.a v = s (D.τ D.a) • v → Dv z v = s (D.τ z) • v)
    (c : D.Z) (hc : l.EtC c) : Function.Bijective (Dv c) := by
  obtain ⟨hcw, c', b₁, b₂, hcc⟩ := hc
  let f : D.Z →+* T := s.comp D.τ
  let F : D.Z →+* Module.End T V := Dv.comp (Subring.center D.O).subtype
  let α := f D.a
  let α' := f D.a'
  have hsum : α + α' = (D.t₀ : T) := by
    simp only [α, α', ← map_add]
    rw [show D.a + D.a' = (D.t₀ : D.Z) by simp [Dat.a'], map_intCast]
  have hprod : α * α' = (D.m₀ : T) := by
    simp only [α, α', ← map_mul]
    rw [a_mul_a', map_intCast]
  have hd : IsUnit (α - α') := by
    by_contra hn
    have hmem : s D.dis ∈ maximalIdeal T := by
      have : s D.dis = α - α' := by simp [Dat.dis, α, α', f]
      rw [this]; exact hn
    exact l.dis_notMem (mem_of_s_mem l s hs hmem)
  obtain ⟨e, he⟩ := hd.exists_left_inv
  let A : Module.End T V := F D.a
  have hA2 : ∀ v, A (A v) = (D.t₀ : T) • A v - (D.m₀ : T) • v := by
    intro v
    have h1 : (D.a : D.O) + star (D.a : D.O) = D.t₀ := D.a_tr
    have h2 : star (D.a : D.O) = D.t₀ - (D.a : D.O) := by rw [← h1]; abel
    have h3 := D.a_mul_star
    rw [h2] at h3
    have h4 : A * (((D.t₀ : ℤ) : Module.End T V) - A) = ((D.m₀ : ℤ) : Module.End T V) := by
      have := congrArg Dv h3
      simpa [A, F] using this
    have h5 := congrArg (fun E : Module.End T V => E v) h4
    simp only [Module.End.mul_apply, LinearMap.sub_apply, map_sub, Module.End.intCast_apply, map_zsmul] at h5
    rw [← Int.cast_smul_eq_zsmul T, ← Int.cast_smul_eq_zsmul T] at h5
    rw [← h5]; abel
  let vp : V → V := fun v => e • (A v - α' • v)
  have hp : ∀ v, A (vp v) = α • vp v := by
    intro v
    simp only [vp, map_smul, map_sub, hA2, ← hsum, ← hprod]
    module
  have hvp : ∀ v, (α - α') • vp v = A v - α' • v := by
    intro v
    simp only [vp, smul_smul]
    rw [mul_comm, he, one_smul]
  have hm : ∀ v, A (v - vp v) = α' • (v - vp v) := by
    intro v
    rw [map_sub, hp]
    linear_combination (norm := module) - hvp v
  have hp' : ∀ (z : D.Z) v, F z (vp v) = f z • vp v := fun z v => hz z _ (hp v)
  have hπ : ∀ x, A x = α' • x → F l.π' x = (α - (l.r : T)) • x := by
    intro x hx
    have h1 : F l.π' = ((D.t₀ : ℤ) : Module.End T V) - A - ((l.r : ℤ) : Module.End T V) := by
      simp [Loc.π', Dat.a', F, A]
    rw [h1]
    simp only [LinearMap.sub_apply, Module.End.intCast_apply, hx]
    rw [← Int.cast_smul_eq_zsmul T, ← Int.cast_smul_eq_zsmul T, ← hsum]
    module
  have hαr : α - (l.r : T) ∈ maximalIdeal T := by
    have := hs _ l.r_mem
    simpa [α, f] using this
  have hpm : (l.p : T) ∈ maximalIdeal T := by
    have := hs _ l.p_mem
    simpa using this
  have hu : IsUnit (f c) := by
    by_contra hn
    exact hcw (mem_of_s_mem l s hs hn)
  obtain ⟨g, hg⟩ := hu.exists_left_inv
  have hcc' : c * c' = 1 + b₁ * l.π' + b₂ * (l.p : D.Z) := by rw [hcc]; ring
  have hE : ∀ x, F c (F c' x) = x + F b₁ (F l.π' x) + (l.p : T) • F b₂ x := by
    intro x
    have h1 := congrArg (fun E : Module.End T V => E x) (congrArg F hcc')
    simp only [map_mul, map_add, map_one, map_natCast, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
      Module.End.natCast_apply] at h1
    rw [h1, map_nsmul, Nat.cast_smul_eq_nsmul]
  have hsurj : Function.Surjective (F c) := by
    have htop : (⊤ : Submodule T V) ≤ LinearMap.range (F c) := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
        (IsLocalRing.maximalIdeal_le_jacobson _) ?_
      intro v _
      have h1 : vp v ∈ LinearMap.range (F c) := ⟨g • vp v, by
        rw [map_smul, hp', smul_smul, hg, one_smul]⟩
      set x := v - vp v with hx
      have h2 : x = F c (F c' x) - (α - (l.r : T)) • F b₁ x - (l.p : T) • F b₂ x := by
        rw [hE, hπ x (hm v), map_smul]; abel
      have hv : v = vp v + x := by rw [hx]; abel
      rw [hv, h2]
      have h3 : ∀ (a : T) (u : V), a ∈ maximalIdeal T → a • u ∈ maximalIdeal T • (⊤ : Submodule T V) :=
        fun a u ha => Submodule.smul_mem_smul ha trivial
      refine Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right (h3 _ _ hαr)))
        (Submodule.mem_sup_right (h3 _ _ hpm)))
    intro v
    exact htop (Submodule.mem_top (x := v))
  exact ⟨OrzechProperty.injective_of_surjective_endomorphism _ hsurj, hsurj⟩

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing NumberField
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace SpecialisationMapLemmas
section
variable {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {g g' : ℕ} {X : AbS R g} {X' : AbS R' g}
  {Y : AbS R g'} {Y' : AbS R' g'} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A} {T T' : SmallScheme₄} {t : T ⟶ Sp R} {t' : T' ⟶ Sp R'}

def IsRestrictionOfPoint (gX : X'.A ⟶ X.A) (q : T' ⟶ T) (a : X.Pt t) (x : X'.Pt t') : Prop := q ≫ a.1 = x.1 ≫ gX

theorem IsRestrictionOfPoint.iff (h : IsBC φ X X' gX) {q : T' ⟶ T} (hq : q ≫ t = t' ≫ spm φ) (a : X.Pt t) (x : X'.Pt t') :
    IsRestrictionOfPoint gX q a x ↔ Pt.res X q rfl a = Pt.res X (𝟙 T') (by rw [Category.id_comp, hq]) (UnitaryAlgebraSetting.toB h t' x) :=
  ⟨fun e => Subtype.ext (by simpa [IsRestrictionOfPoint] using e), fun e => by simpa [IsRestrictionOfPoint] using congrArg Subtype.val e⟩

theorem IsRestrictionOfPoint.add (h : IsBC φ X X' gX) {q : T' ⟶ T} (hq : q ≫ t = t' ≫ spm φ) {a b : X.Pt t} {x y : X'.Pt t'}
    (h1 : IsRestrictionOfPoint gX q a x) (h2 : IsRestrictionOfPoint gX q b y) : IsRestrictionOfPoint gX q (a + b) (x + y) := by
  rw [IsRestrictionOfPoint.iff h hq] at h1 h2 ⊢
  rw [map_add, map_add, map_add, h1, h2]

theorem IsRestrictionOfPoint.zero (h : IsBC φ X X' gX) {q : T' ⟶ T} (hq : q ≫ t = t' ≫ spm φ) :
    IsRestrictionOfPoint gX q (0 : X.Pt t) (0 : X'.Pt t') := by
  rw [IsRestrictionOfPoint.iff h hq, map_zero, map_zero, map_zero]

theorem IsRestrictionOfPoint.nsmul (h : IsBC φ X X' gX) {q : T' ⟶ T} (hq : q ≫ t = t' ≫ spm φ) {a : X.Pt t} {x : X'.Pt t'}
    (h1 : IsRestrictionOfPoint gX q a x) (n : ℕ) : IsRestrictionOfPoint gX q (n • a) (n • x) := by
  rw [IsRestrictionOfPoint.iff h hq] at h1 ⊢
  rw [map_nsmul, map_nsmul, map_nsmul, h1]

theorem IsRestrictionOfPoint.hom {u : Hom X Y} {u' : Hom X' Y'} (hu : Hom.m u' ≫ gY = gX ≫ Hom.m u) {q : T' ⟶ T}
    {a : X.Pt t} {x : X'.Pt t'} (h1 : IsRestrictionOfPoint gX q a x) : IsRestrictionOfPoint gY q (Hom.app u t a) (Hom.app u' t' x) := by
  simp only [IsRestrictionOfPoint, Hom.app_val, Category.assoc] at h1 ⊢
  rw [hu, ← Category.assoc, h1, Category.assoc]

theorem IsRestrictionOfPoint.ex (h : IsBC φ X X' gX) {q : T' ⟶ T} (hq : q ≫ t = t' ≫ spm φ) (a : X.Pt t) :
    ∃ x : X'.Pt t', IsRestrictionOfPoint gX q a x :=
  ⟨⟨h.pb.lift (q ≫ a.1) t' (by rw [Category.assoc, a.2, hq]), h.pb.lift_snd _ _ _⟩, (h.pb.lift_fst _ _ _).symm⟩

theorem IsRestrictionOfPoint.uniq (h : IsBC φ X X' gX) {q : T' ⟶ T} {a : X.Pt t} {x y : X'.Pt t'}
    (h1 : IsRestrictionOfPoint gX q a x) (h2 : IsRestrictionOfPoint gX q a y) : x = y := UnitaryAlgebraSetting.pt_ext h (h1.symm.trans h2)
end

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing NumberField
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace SpecialisationMapLemmas

theorem lift_ord {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {L : Type} [Field L] [IsAlgClosed L]
    (𝒪 : ValuationSubring L) [Algebra R 𝒪] (S : ∀ (T : Type) [CommRing T] [Algebra R T], X.P T → Prop) (n : ℕ)
    (ho : Ord X S n) (x : X.P (ResidueField 𝒪)) (hx : S _ x) :
    ∃ a : X.P 𝒪, S 𝒪 a ∧ P.map X (IsScalarTower.toAlgHom R 𝒪 (ResidueField 𝒪)) a = x := by
  obtain ⟨𝒯, _, _, x₀, hfin, hfr, -, hrep⟩ := ho
  obtain ⟨f, hf⟩ := ((hrep (ResidueField 𝒪) x).1).1 hx
  let A := 𝒪 ⊗[R] 𝒯
  let fA : A →ₐ[𝒪] ResidueField 𝒪 := Algebra.TensorProduct.lift (Algebra.ofId 𝒪 _) f (fun _ _ => Commute.all _ _)
  let zb : Sp (ResidueField 𝒪) ⟶ Sp A := spm fA.toRingHom
  let fz : Sp A ⟶ Sp 𝒪 := spm (algebraMap 𝒪 A)
  haveI : IsFinite fz := (IsFinite.SpecMap_iff _).2 (by
    show (algebraMap 𝒪 A).Finite
    exact RingHom.finite_algebraMap.2 inferInstance)
  haveI : Flat fz := Flat.SpecMap_iff.2 (by
    show (algebraMap 𝒪 A).Flat
    exact RingHom.flat_algebraMap_iff.2 inferInstance)
  have hzb : zb ≫ fz = spm (residue 𝒪) := by
    rw [← specMap_comp₂₄]
    congr 1
    exact fA.comp_algebraMap
  obtain ⟨z, hz1, hz2⟩ := exists_section_comp_eq_of_finite_flat_valuationSubring 𝒪 fz zb hzb
  let r : A →+* 𝒪 := (Spec.preimage z).hom
  have hr : spm r = z := Spec.map_preimage z
  have hr1 : r.comp (algebraMap 𝒪 A) = RingHom.id 𝒪 := by
    apply eq_of_specMap_eq₃
    rw [specMap_comp₂₄, hr]
    simpa [spm] using hz1
  have hr2 : (residue 𝒪).comp r = fA.toRingHom := by
    apply eq_of_specMap_eq₃
    rw [specMap_comp₂₄, hr]
    exact hz2
  let h : 𝒯 →ₐ[R] 𝒪 :=
    { r.comp (Algebra.TensorProduct.includeRight : 𝒯 →ₐ[R] A).toRingHom with
      commutes' := fun c => by
        have h1 : (Algebra.TensorProduct.includeRight : 𝒯 →ₐ[R] A) (algebraMap R 𝒯 c) =
            algebraMap 𝒪 A (algebraMap R 𝒪 c) := by
          rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R 𝒪 A]
        show r ((Algebra.TensorProduct.includeRight : 𝒯 →ₐ[R] A) (algebraMap R 𝒯 c)) = _
        rw [h1]
        exact DFunLike.congr_fun hr1 _ }
  have hh : (IsScalarTower.toAlgHom R 𝒪 (ResidueField 𝒪)).comp h = f := by
    ext t
    have h1 := DFunLike.congr_fun hr2 ((1 : 𝒪) ⊗ₜ[R] t)
    have h2 : fA ((1 : 𝒪) ⊗ₜ[R] t) = f t := by
      simp only [fA]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact h1.trans h2
  refine ⟨P.map X h x₀, ((hrep 𝒪 _).1).2 ⟨h, rfl⟩, ?_⟩
  rw [FiniteSubgroupOrder.pmap_comp, hh, hf]

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
