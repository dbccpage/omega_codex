import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.CMPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.TestPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.OrdinaryCMPointLift
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
section
variable {T : Type} [CommRing T] {g : ℕ} {X Y : AbS T g}

def endConjugation₂ (φ : Hom X Y) (ψ : Hom Y X) : End X →+ End Y :=
  AddMonoidHom.mk' (fun b => (Hom.comp φ (Hom.comp (End.h b) ψ) : Hom Y Y)) fun a b => by
    have e1 : Hom.comp (End.h (a + b)) ψ = Hom.comp (End.h a) ψ + Hom.comp (End.h b) ψ :=
      Subtype.ext (Hom.add_app a b _ ψ.1)
    rw [e1]
    exact Subtype.ext (map_add (Hom.app φ _) _ _)

theorem endConjugation_one₂ {φ : Hom X Y} {ψ : Hom Y X} {n : ℕ} (h : Hom.comp φ ψ = n • Hom.id Y) :
    endConjugation₂ φ ψ 1 = n • (1 : End Y) := by
  refine Eq.trans ?_ h
  exact Hom.ext' (by simp [endConjugation₂]; rfl)

theorem endConjugation_mul₂ {φ : Hom X Y} {ψ : Hom Y X} {n : ℕ} (h : Hom.comp ψ φ = n • Hom.id X) (a b : End X) :
    endConjugation₂ φ ψ a * endConjugation₂ φ ψ b = n • endConjugation₂ φ ψ (a * b) := by
  have e0 : endConjugation₂ φ ψ a * endConjugation₂ φ ψ b = endConjugation₂ φ ψ (a * (show End X from Hom.comp ψ φ) * b) := by
    refine Hom.ext' ?_
    change Hom.m (Hom.comp (Hom.comp φ (Hom.comp (End.h a) ψ)) (Hom.comp φ (Hom.comp (End.h b) ψ))) =
      Hom.m (Hom.comp φ (Hom.comp (Hom.comp (Hom.comp (End.h a) (Hom.comp ψ φ)) (End.h b)) ψ))
    simp only [Hom.comp_m, Category.assoc]
  have e1 : (show End X from Hom.comp ψ φ) = n • (1 : End X) := h
  rw [e0, e1, ← map_nsmul, mul_smul_comm, mul_one, smul_mul_assoc]

theorem complexMultiplication_of_isogeny {k : Type} [Field k] [NumberField k] (D : Dat k) (j : D.I) (m n : ℕ) (s : 𝓞 k →+* T)
    (X Y : AbS T D.g) (φ : Hom X Y) (ψ : Hom Y X) (h₁ : Hom.comp ψ φ = n • Hom.id X)
    (h₂ : Hom.comp φ ψ = n • Hom.id Y) (h : CMe D j m s X) : CMe D j (n * m) s Y := by
  obtain ⟨β, d, hβ, hd⟩ := h
  obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds T D.g Y
  obtain ⟨A, hA, -⟩ := _root_.UnitaryShimuraModels.lieD_holds T D.g D.g X Y d d' φ
  obtain ⟨B, hB, -⟩ := _root_.UnitaryShimuraModels.lieD_holds T D.g D.g Y X d' d ψ
  refine ⟨endConjugation₂ φ ψ β, d', ?_, ?_⟩
  · have e := congrArg (fun x => n • endConjugation₂ φ ψ x) hβ
    simp only [map_add, map_sub, map_zsmul, endConjugation_one₂ h₂, map_zero, smul_zero] at e
    rw [endConjugation_mul₂ h₁, ← e]
    push_cast
    module
  · have e2 := _root_.UnitaryShimuraModels.LevelGroupActionPolarization.dcomp_eq _root_.UnitaryShimuraModels.lieD_holds d' d ψ φ n B A hB hA h₂
    have e3 := _root_.UnitaryShimuraModels.LevelGroupActionPolarization.isDifferential_comp_hom d' d d' (Hom.comp (End.h β) ψ) φ _ A
      (_root_.UnitaryShimuraModels.LevelGroupActionPolarization.isDifferential_comp_hom d' d d ψ (End.h β) B _ hB hd) hA
    have e5 : (((n * m : ℕ) : T) * s (D.τ j (D.a : D.O))) • (LinearMap.id : d'.V →ₗ[T] d'.V) =
        A ∘ₗ (((m : T) * s (D.τ j (D.a : D.O))) • (LinearMap.id : d.V →ₗ[T] d.V)) ∘ₗ B := by
      refine LinearMap.ext fun v => ?_
      have e4 := LinearMap.congr_fun e2 v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at e4 ⊢
      rw [e4]
      push_cast
      module
    rw [e5]
    exact e3

theorem sh_over₀ {k : Type} [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R K : Type) [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (σ : K →+* ℂ)
    (hs₀ : Function.Injective s₀) (hok : i.Ok s₀) :
    ∃ (S' : Sh i ((σ.comp (algebraMap R K)).comp s₀)) (jM : S'.M ⟶ S.M) (j : S'.X ⟶ S.X),
      IsPullback j S'.f S.f (spm (σ.comp (algebraMap R K))) ∧
      j ≫ S.c = S'.c ≫ jM ∧ ∀ (T : Type) [CommRing T] (r : ℂ →+* T) (u : NaiveModuliObject₃ i T),
        S'.pt r u ≫ jM = S.pt (r.comp (σ.comp (algebraMap R K))) u := by
  have : CharZero K := σ.charZero
  obtain ⟨S₁, jM₁, j₁, p₁, c₁, t₁⟩ := ((Done.shEx k D i R s₀ hs₀ hok).2 S).1 K (nonZeroDivisors R)
  obtain ⟨S₂, jM₂, j₂, p₂, c₂, t₂, -⟩ := shField_holds k D i K ℂ σ _ S₁
    ((IsFractionRing.injective R K).comp hs₀)
  have e : spm (σ.comp (algebraMap R K)) = spm σ ≫ spm (algebraMap R K) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine ⟨S₂, jM₂ ≫ jM₁, j₂ ≫ j₁, ?_, ?_, fun T _ r u => ?_⟩
  · rw [e]; exact p₂.paste_horiz p₁
  · rw [Category.assoc, c₁, reassoc_of% c₂]
  · rw [← Category.assoc, t₂, t₁]; rfl

theorem lift_ex (R K L : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
    (s : R →+* L) (hs : Function.Injective s) : ∃ σ : K →+* L, σ.comp (algebraMap R K) = s :=
  ⟨IsFractionRing.lift hs, RingHom.ext fun x => IsFractionRing.lift_algebraMap hs x⟩

theorem sh_over₁ {k : Type} [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R K : Type) [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (s : R →+* ℂ)
    (hs : Function.Injective s) (hs₀ : Function.Injective s₀) (hok : i.Ok s₀) :
    ∃ (S' : Sh i (s.comp s₀)) (jM : S'.M ⟶ S.M) (j : S'.X ⟶ S.X), IsPullback j S'.f S.f (spm s) ∧
      j ≫ S.c = S'.c ≫ jM ∧ ∀ (T : Type) [CommRing T] (r : ℂ →+* T) (u : NaiveModuliObject₃ i T),
        S'.pt r u ≫ jM = S.pt (r.comp s) u := by
  obtain ⟨σ, rfl⟩ := lift_ex R K ℂ s hs
  exact sh_over₀ D i R K s₀ S σ hs₀ hok

end
end MiddleDegreeVanishing.HeckeCorrespondence.OrdinaryCMPointLift
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG

theorem cmOrb : CMPointsFromHeckeOrbitDensity := by
  intro k _ _ D i R _ _ s₀ S s p j m hs hs₀ hok hm hcm H Z h a hpb U hU hne
  obtain ⟨S', jM, j', hp, hc, ht⟩ := OrdinaryCMPointLift.sh_over₁ D i R (FractionRing R) s₀ S s hs hs₀ hok
  let e := hpb.isoIsPullback _ _ hp
  have e1 : e.hom ≫ j' = a := hpb.isoIsPullback_hom_fst _ _ hp
  have e2 : e.hom ≫ S'.f = h := hpb.isoIsPullback_hom_snd _ _ hp
  obtain ⟨x, hx⟩ := hne
  obtain ⟨δ, p', o, y, hrel, hlv, hy, hyc, hyU⟩ := H S' (e.inv ⁻¹' U) (hU.preimage e.inv.continuous)
    ⟨e.hom x, by simpa using hx⟩
  obtain ⟨m₁, hm₁, hΛ⟩ := D.G_commensurable δ⁻¹
  obtain ⟨φ, -, ⟨ψ, n, hn, hψ⟩, -, -⟩ :=
    (Done.relCalc k D ℂ (s.comp s₀)).2.2.2.2.1 δ p p' m₁ hrel hm₁ hΛ
  have hφ := (_root_.UnitaryShimuraModels.isogOf_holds ℂ D.g p.X p'.X φ ψ n hn hψ).2
  obtain ⟨θ, hθ, -, -, -, -⟩ := hlv
  obtain ⟨θ', hθ'⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  refine ⟨y ≫ e.inv, o, j, 1 * (n * m), ?_, hyU, ?_, by positivity, ?_⟩
  · rw [Category.assoc, ← e2, e.inv_hom_id_assoc, hy]
  · rw [← e1]
    simp only [Category.assoc, e.inv_hom_id_assoc]
    rw [hc, reassoc_of% hyc, ht]
    rfl
  · refine OrdinaryCMPointLift.complexMultiplication_of_isogeny D j _ 1 _ p'.X o.X θ θ' ?_ ?_ (OrdinaryCMPointLift.complexMultiplication_of_isogeny D j m n _ p.X p'.X φ ψ hψ hφ hcm)
    · exact Hom.ext' (by simp [hθ'])
    · exact Hom.ext' (by simp [hθ'])

theorem cmOrd (oc : OrdinaryCMPoints₃) (po : MiddleDegreeVanishing.SG.PolOf) : CMPointOrdinaryAtSplitPrimes₂ := by
  intro F _ _ _ c L κ _ _ s X j m hL hdis hK hm hlm hdisc h
  have hRk := ((po c.k c.D 1 ℤ).2.2.2 L κ s X hL hdis hK).1
  have hc : Fintype.card c.D.I * 2 = c.D.g := by
    rw [c.D.cardI, ← c.D.rk]; ring
  have l0 : (L.l : κ) = 0 := by
    have := hL.1
    rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at this
  exact (oc c.D.O c.D.I L c.D.g κ l0 X hRk hc).1.1
    (OrdinaryCMPointLift.ord_core c.D L s X j m oc hL (OrdinaryCMPointLift.disc_neg c) hRk hc hm hlm hdisc h)
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
