import Gln.Functoriality.SmallRank.Curves.MoretBailly.LocalConstancy
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
section
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule
open scoped Pointwise
noncomputable section
namespace MoretBaillyTheory
structure ReferencePoint {F : Fld} {Γ X : Type} [Group Γ] [MulAction Γ X] (φ : ArithmeticGaloisGroup F Qb →* Γ) (d : F[X]) (H : Set G) (τ : F)
    (p : PlaceOverPoint₂ (algebraMap F Qb τ)) (x : X) : Prop where
  unr : ∀ h : ArithmeticGaloisGroup F Qb, DecOn p h.1 Set.univ id → φ h = 1
  fix : ∀ σ ∈ H, ∀ g : ArithmeticGaloisGroup F Qb, DecOn p g.1 Set.univ σ → φ g • x = x
  ne : d.eval τ ≠ 0
def MoretBaillyTotallyReal : Prop := ∀ (F : Fld), TR F → ∀ (S : Finset (Ideal Zb)), (∀ P ∈ S, P.IsMaximal) →
  (∀ P ∈ S, ∀ P' ∈ S, Same F P P' → P = P') →
  ∀ (Γ : Type) [Group Γ] [Finite Γ] (X : Type) [Finite X] [MulAction Γ X] (φ : ArithmeticGaloisGroup F Qb →* Γ) (d : F[X]),
  (∃ T : Finset (AlgClosureRatFunc Qb), ∀ g : ArithmeticGaloisGroup F Qb, (∀ z ∈ T, g.1 z = z) → φ g = 1) →
  (∀ x y : X, ∃ h : ArithmeticGaloisGroup F Qb, Geo h.1 ∧ φ h • x = y) →
  ∀ (τ m : Ideal Zb → F) (p₀ : ∀ P, PlaceOverPoint₂ (algebraMap F Qb (τ P))) (x₀ : Ideal Zb → X),
  (∀ P ∈ S, m P ≠ 0 ∧ ReferencePoint φ d (AutomorphyLiftingStatement.loc F P) (τ P) (p₀ P) (x₀ P)) →
  (∀ c : G, IsComplexConjugation₄ c → ∃ (τ' : F) (p : PlaceOverPoint₂ (algebraMap F Qb τ')) (x : X), ReferencePoint φ d {c} τ' p x) →
  ∃ (N : Fld) (a : Qb) (p : PlaceOverPoint₂ a) (x : X), GalOver F N ∧ TR N ∧ a ∈ N ∧ aeval a d ≠ 0 ∧
    (∀ g : ArithmeticGaloisGroup F Qb, DecOn p g.1 N id → φ g • x = x) ∧
    ∀ P ∈ S, (∀ g ∈ Gal F, AutomorphyLiftingStatement.loc F (g • P) ≤ Gal N ∧
        ∀ O, IsValuationRingOf O P → O.valuation (g a - (τ P : Qb)) < O.valuation (m P : Qb)) ∧
      ∀ (g₀ : ArithmeticGaloisGroup F Qb) (a' : Qb) (p' : PlaceOverPoint₂ a'), (∀ z, g₀.1 z ∈ p'.O ↔ z ∈ p.O) →
        ∃ δ : ArithmeticGaloisGroup F Qb, Geo δ.1 ∧ φ δ • x₀ P = φ g₀ • x ∧ ∀ σ ∈ AutomorphyLiftingStatement.loc F P, ∀ g₁ g₂ : ArithmeticGaloisGroup F Qb,
          DecOn p' g₁.1 Set.univ σ → DecOn (p₀ P) g₂.1 Set.univ σ → φ g₁ = φ δ * φ g₂ * (φ δ)⁻¹
end MoretBaillyTheory
end
end
section
open Polynomial EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.MoretBaillyTotallyRealProof
open MoretBaillyTheory.AbsoluteGaloisTransfer

theorem iGal : IsGalois ℚ Qb :=
  have : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
  IsAlgClosure.isGalois ℚ Qb

theorem open_eq (z w : Qb) : IsOpen {g : G | g z = w} := by
  have := iGal
  rw [isOpen_iff_mem_nhds]
  intro g₀ h₀
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z}) :=
    IntermediateField.adjoin.finiteDimensional hz
  have ho := (IntermediateField.adjoin ℚ {z}).fixingSubgroup_isOpen
  have hs : IsOpen (g₀ • ((IntermediateField.adjoin ℚ {z}).fixingSubgroup : Set G)) :=
    ho.smul g₀
  refine Filter.mem_of_superset (hs.mem_nhds ⟨1, one_mem _, mul_one g₀⟩) ?_
  rintro _ ⟨h, hh, rfl⟩
  have e : h z = z := hh ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  show g₀ (h z) = w
  rw [e]
  exact h₀

theorem open_mem (z : Qb) (A : Set Qb) : IsOpen {g : G | g z ∈ A} := by
  have e : {g : G | g z ∈ A} = ⋃ w ∈ A, {g : G | g z = w} := by
    ext g
    simp
  rw [e]
  exact isOpen_biUnion fun w _ => open_eq z w

theorem closed_mem (z : Qb) (A : Set Qb) : IsClosed {g : G | g z ∈ A} := by
  rw [← isOpen_compl_iff]
  exact open_mem z Aᶜ

theorem mem_Dec_iff (P : Ideal Zb) (g : G) :
    g ∈ Dec P ↔ ∀ x ∈ P, g • x ∈ P ∧ g⁻¹ • x ∈ P := by
  constructor
  · intro h x hx
    have e : g • P = P := h
    have e' : g⁻¹ • P = P := by
      conv_lhs => rw [← e]
      exact inv_smul_smul g P
    refine ⟨?_, ?_⟩
    · have : x ∈ g⁻¹ • P := by rw [e']; exact hx
      have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 this
      rwa [inv_inv] at this
    · have : x ∈ g • P := by rw [e]; exact hx
      exact Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 this
  · intro h
    show g • P = P
    refine le_antisymm (fun y hy => ?_) (fun y hy => ?_)
    · have h1 := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 hy
      have h2 := (h _ h1).1
      rwa [smul_inv_smul] at h2
    · exact Ideal.mem_pointwise_smul_iff_inv_smul_mem.2 (h y hy).2

theorem closed_Dec (P : Ideal Zb) : IsClosed (Dec P : Set G) := by
  let A : Set Qb := (fun x : Zb => (x : Qb)) '' (P : Set Zb)
  have hA : ∀ (x : Zb) (g : G), g • x ∈ P ↔ g (x : Qb) ∈ A := by
    intro x g
    constructor
    · intro h
      exact ⟨g • x, h, rfl⟩
    · rintro ⟨y, hy, e⟩
      have : y = g • x := Subtype.ext e
      rw [← this]
      exact hy
  have e : (Dec P : Set G) = ⋂ x ∈ P, ({g : G | g (x : Qb) ∈ A} ∩ (fun g : G => g⁻¹) ⁻¹' {g : G | g (x : Qb) ∈ A}) := by
    ext g
    simp only [SetLike.mem_coe, mem_Dec_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_ofPred_eq, hA]
  rw [e]
  exact isClosed_biInter fun x _ =>
    (closed_mem _ A).inter ((closed_mem _ A).preimage continuous_inv)

theorem closed_loc (F : Fld) (P : Ideal Zb) : IsClosed (AutomorphyLiftingStatement.loc F P : Set G) :=
  have := iGal
  (closed_Dec P).inter (InfiniteGalois.fixingSubgroup_isClosed F)

theorem mem_of_fix (H : Subgroup G) (hc : IsClosed (H : Set G)) (g : G)
    (h : ∀ z, (∀ s ∈ H, s z = z) → g z = z) : g ∈ H := by
  have := iGal
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨H, hc⟩ : ClosedSubgroup G)
  have : g ∈ (IntermediateField.fixedField H).fixingSubgroup := fun x =>
    h x.1 fun s hs => (IntermediateField.mem_fixedField_iff H x.1).1 x.2 s hs
  rw [e] at this
  exact this

def two (c : G) (h : c * c = 1) : Subgroup G where
  carrier := {1, c}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl h
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left h)

theorem closed_two (c : G) (h : c * c = 1) : IsClosed (two c h : Set G) := by
  have := iGal
  have : T2Space G := krullTopology_t2
  exact (Set.toFinite ({1, c} : Set G)).isClosed

theorem cc_sq {c : G} (hc : IsComplexConjugation₄ c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext z
  apply φ.injective
  show φ (c (c z)) = φ z
  rw [hφ, hφ, star_star]

theorem eq_of_fix {c : G} (hc : IsComplexConjugation₄ c) (g : G) (h : ∀ z, c z = z → g z = z) : g = 1 ∨ g = c :=
  mem_of_fix (two c (cc_sq hc)) (closed_two c _) g fun z hz => h z (hz c (Or.inr rfl))

end MoretBaillyTheory.MoretBaillyTotallyRealProof

namespace MoretBaillyTheory

theorem mem_dj_iff_restrictScalars_mem_loc {F : Fld} (x : LF F) (P : Ideal Zb) (_hP : P.IsMaximal)
    (hz : ∀ z, x.Rat z ↔ ∀ g ∈ AutomorphyLiftingStatement.loc F P, g z = z) (σ : Qb ≃ₐ[F] Qb) :
    σ ∈ EmbeddingDecompositionGroup₂ F x.k x.j ↔ σ.restrictScalars ℚ ∈ AutomorphyLiftingStatement.loc F P := by
  constructor
  · intro h
    exact MoretBaillyTotallyRealProof.mem_of_fix _ (MoretBaillyTotallyRealProof.closed_loc F P) _ fun z hf => h z ((hz z).2 hf)
  · intro h z hr
    exact (hz z).1 hr _ h

end MoretBaillyTheory
end
end
section
open Polynomial EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.MoretBaillyTotallyRealProof
open MoretBaillyTheory.AbsoluteGaloisTransfer

section U
variable {F : Fld} (x : LF F) (d : F[X])

def NonvanishingLocus₂ : Set x.k := {u | aeval u d ≠ 0}

def Up (t m : F) : Set x.k :=
  {u | ‖(u - algebraMap F x.k t) / algebraMap F x.k m‖ < 1 ∧ aeval u d ≠ 0}

theorem isOpen_nonvanishingLocus : IsOpen (NonvanishingLocus₂ x d) :=
  isOpen_ne_fun (Polynomial.continuous_aeval d) continuous_const

theorem open_Up (t m : F) : IsOpen (Up x d t m) :=
  (isOpen_lt ((continuous_id.sub continuous_const).div_const _).norm continuous_const).inter
    (isOpen_nonvanishingLocus x d)

theorem aeval_ne {t : F} (h : d.eval t ≠ 0) : aeval (algebraMap F x.k t) d ≠ 0 := by
  rw [aeval_algebraMap_apply_eq_algebraMap_eval]
  exact fun e => h ((map_eq_zero_iff _ (algebraMap F x.k).injective).1 e)

theorem algebraMap_mem_nonvanishingLocus {t : F} (h : d.eval t ≠ 0) : algebraMap F x.k t ∈ NonvanishingLocus₂ x d := aeval_ne x d h

theorem mem_Up {t : F} (m : F) (h : d.eval t ≠ 0) : algebraMap F x.k t ∈ Up x d t m := by
  refine ⟨?_, aeval_ne x d h⟩
  simp

variable {x d}

theorem d_ne {a : Qb} {u : x.k} (hj : x.j a = algebraMap _ _ u) (hu : u ∈ NonvanishingLocus₂ x d) : aeval a d ≠ 0 := by
  intro h
  refine hu ((map_eq_zero_iff _ (algebraMap x.k x.Ω).injective).1 ?_)
  have hc : x.j.comp (algebraMap F Qb) = (algebraMap x.k x.Ω).comp (algebraMap F x.k) :=
    RingHom.ext x.cm
  have e1 := Polynomial.hom_eval₂ d (algebraMap F Qb) x.j a
  have e2 := Polynomial.hom_eval₂ d (algebraMap F x.k) (algebraMap x.k x.Ω) u
  rw [aeval_def] at h ⊢
  rw [e2, ← hj, ← hc, ← e1, h, map_zero]

theorem val_lt' {O : ValuationSubring Qb}
    (hloc : ∀ z (p : x.k), x.j z = algebraMap _ _ p → (O.valuation z < 1 ↔ ‖p‖ < 1))
    {t m : F} (hm : m ≠ 0) {w : Qb} {u : x.k} (hj : x.j w = algebraMap _ _ u) (hu : u ∈ Up x d t m) :
    O.valuation (w - (t : Qb)) < O.valuation (m : Qb) := by
  obtain ⟨h, -⟩ := hu
  have hm' : (m : Qb) ≠ 0 := fun e => hm (Subtype.ext e)
  have := (hloc ((w - (t : Qb)) / (m : Qb)) ((u - algebraMap F x.k t) / algebraMap F x.k m)
    (by rw [map_div₀, map_sub, hj, map_div₀, map_sub, x.cm, x.cm])).2 h
  rw [map_div₀] at this
  exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hm'))).1 this

end U

end MoretBaillyTheory.MoretBaillyTotallyRealProof

namespace MoretBaillyTheory
open MoretBaillyTheory.AbsoluteGaloisTransfer MoretBaillyTheory.MoretBaillyTotallyRealProof

theorem moretBaillyTotallyReal_of (moretBaillyPopKrasner_holds : MoretBaillyTheory.MoretBaillyPopKrasner) (locf : MoretBaillyTheory.T.LocalCompletionsExist) : MoretBaillyTheory.MoretBaillyTotallyReal := by
  intro F hTR S hmax hS Γ iΓ fΓ X fX aX φ d hT hgeo τ m p₀ x₀ hP hc
  have := isAlgClosure_algebraicNumbers F
  obtain ⟨R, iR, nR, x, c, hdense, hPl, hR, hTRN⟩ := locf F hTR S hmax hS
  have hc' : ∀ r, ∃ (t : F) (p : PlaceOverPoint₂ (algebraMap F Qb t)) (y : X), ReferencePoint φ d {c r} t p y :=
    fun r => hc (c r) (hR r).1
  choose τc pc xc hrc using hc'
  let τ' : S ⊕ R → F := Sum.elim (fun P => τ P.1) τc
  let pr : ∀ v, PlaceOverPoint₂ (algebraMap F Qb (τ' v)) :=
    fun v => Sum.rec (motive := fun v => PlaceOverPoint₂ (algebraMap F Qb (τ' v))) (fun P => p₀ P.1) pc v
  let x' : S ⊕ R → X := Sum.elim (fun P => x₀ P.1) xc
  let U : ∀ v, Set (x v).k := fun v => Sum.rec (motive := fun v => Set (x v).k)
    (fun P => Up (x (.inl P)) d (τ P.1) (m P.1)) (fun r => NonvanishingLocus₂ (x (.inr r)) d) v
  have hUo : ∀ v, IsOpen (U v) := by
    rintro (P | r)
    · exact open_Up _ _ _ _
    · exact isOpen_nonvanishingLocus _ _
  have hUm : ∀ v, algebraMap F (x v).k (τ' v) ∈ U v := by
    rintro (P | r)
    · exact mem_Up _ _ _ (hP P.1 P.2).2.ne
    · exact algebraMap_mem_nonvanishingLocus _ _ (hrc r).ne
  have hunr : ∀ v (h : ArithmeticGaloisGroup F Qb), DecOn (pr v) h.1 Set.univ id → φ h = 1 := by
    rintro (P | r) h hd
    · exact (hP P.1 P.2).2.unr h hd
    · exact (hrc r).unr h hd
  have hfix : ∀ v, ∀ σ ∈ EmbeddingDecompositionGroup₂ F (x v).k (x v).j, ∀ g : ArithmeticGaloisGroup F Qb,
      DecOn (pr v) g.1 Set.univ σ → φ g • x' v = x' v := by
    rintro (P | r) σ hσ g hg
    · exact (hP P.1 P.2).2.fix (RestrictScalarsRat₃ σ) ((mem_dj_iff_restrictScalars_mem_loc _ P.1 (hmax _ P.2) (hPl P).1 σ).1 hσ) g hg
    · have hfx : ∀ z, c r z = z → RestrictScalarsRat₃ σ z = z := fun z hz => hσ z ((hR r).2.2 z hz)
      rcases eq_of_fix (hR r).1 (RestrictScalarsRat₃ σ) hfx with e | e
      · have e' : (⇑σ : Qb → Qb) = id := by
          funext z
          exact DFunLike.congr_fun e z
        rw [e'] at hg
        show φ g • xc r = xc r
        rw [(hrc r).unr g hg, one_smul]
      · refine (hrc r).fix (c r) rfl g ?_
        rw [← e]
        exact hg
  obtain ⟨N, a, p, y, hfd, hnorm, haN, hrat, hU, hφy, hconj⟩ :=
    moretBaillyPopKrasner_holds F Qb (S ⊕ R) (fun v => (x v).k) (fun v => (x v).Ω) (fun v => (x v).j) hdense
      (fun v a => (x v).cm a) Γ X φ hT hgeo τ' U hUo hUm pr x' hunr hfix
  have hF'fd : FiniteDimensional ℚ (N.restrictScalars ℚ) := fd_of hTR.1 N hfd
  have hGO : GalOver F (N.restrictScalars ℚ) := galOver_of_normal N hnorm
  have hTR' : TR (N.restrictScalars ℚ) := hTRN _ hF'fd hGO fun r z hz => hrat (.inr r) z hz
  have hl : ∀ P : S, AutomorphyLiftingStatement.loc F P ≤ Gal (N.restrictScalars ℚ) := fun P g hg =>
    mem_Gal.2 fun z hz => ((hPl P).1 z).1 (hrat (.inl P) z hz) g hg
  refine ⟨N.restrictScalars ℚ, a, p, y, hGO, hTR', haN, ?_, hφy, ?_⟩
  · obtain ⟨u, hu, e⟩ := hU (.inr nR.some) 1
    exact d_ne (a := a) e hu
  · intro P hPS
    refine ⟨fun g hg => ⟨loc_conj hGO (hl ⟨P, hPS⟩) hg, fun O hO => ?_⟩, fun g₀ a' p' hg₀ => ?_⟩
    · obtain ⟨u, hu, e⟩ := hU (.inl ⟨P, hPS⟩) (lft g hg)
      exact val_lt' ((hPl ⟨P, hPS⟩).2 O hO) (hP P hPS).1 e hu
    · obtain ⟨δ, hδ, hδx, hδc⟩ := hconj (.inl ⟨P, hPS⟩) g₀ a' p' hg₀
      refine ⟨δ, hδ, hδx, fun σ hσ g₁ g₂ h₁ h₂ => ?_⟩
      refine hδc (lft σ hσ.2) ((mem_dj_iff_restrictScalars_mem_loc _ P (hmax P hPS) (hPl ⟨P, hPS⟩).1 _).2 ?_) g₁ g₂ h₁ h₂
      show RestrictScalarsRat₃ (lft σ hσ.2) ∈ _
      rw [restrictScalarsAut_lft]
      exact hσ

end MoretBaillyTheory

end
end
