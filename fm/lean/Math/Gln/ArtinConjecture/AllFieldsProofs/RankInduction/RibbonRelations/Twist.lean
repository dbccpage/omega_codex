import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Pseudocharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonRelations.Algebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RibbonRelationsTwist
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ Gal IsLocalRing Ideal.Quotient Polynomial
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev}
  {B C : Type} [CommRing B] [CommRing C] [Algebra O B] [Algebra O C]

def twistDerivativeCoord (P : Dat D.K n B) (ψ : D.K.G → B) : TCo D.K n → B
  | .par .w => 0
  | .par (.δ v g i) => ψ g * P.δ v g i
  | .η v i => twChart ψ P.η v i
  | .a v i => (P.tw ψ).a v i

theorem twistValue_zero (P : Dat D.K n B) (a) : twistDerivativeCoord P 0 a = 0 := by
  rcases a with (_ | _) | _ | _ <;> simp [twistDerivativeCoord, twChart, Dat.tw]

theorem twistValue_add (P : Dat D.K n B) (ψ ψ' : D.K.G → B) (a) : twistDerivativeCoord P (ψ + ψ') a = twistDerivativeCoord P ψ a + twistDerivativeCoord P ψ' a := by
  rcases a with (_ | _) | _ | _ <;> simp [twistDerivativeCoord, twChart, Dat.tw, add_smul, Polynomial.coeff_sub] <;> ring

theorem twistValue_smul (P : Dat D.K n B) (c : B) (ψ : D.K.G → B) (a) : twistDerivativeCoord P (c • ψ) a = c * twistDerivativeCoord P ψ a := by
  rcases a with (_ | _) | _ | _ <;> simp [twistDerivativeCoord, twChart, Dat.tw, Polynomial.coeff_sub] <;> ring

theorem map_twistValue (f : B →+* C) (P : Dat D.K n B) (ψ : D.K.G → B) (a) : f (twistDerivativeCoord P ψ a) = twistDerivativeCoord (P.map f) (f ∘ ψ) a := by
  rcases a with (_ | _) | ⟨v, i⟩ | ⟨v, i⟩
  · simp [twistDerivativeCoord]
  · simp [twistDerivativeCoord, Dat.map, Par.map]
  · simp only [twistDerivativeCoord, twChart, Summands₂.η_map, Function.comp_apply]
    rw [← Polynomial.coeff_map]
    simp [Polynomial.derivative_map]
  · simp only [twistDerivativeCoord, Dat.tw, Summands₂.Q_map, Function.comp_apply, map_mul]
    congr 1
    rw [← Polynomial.coeff_map]
    simp [Polynomial.derivative_map]

variable {π : 𝕋 O D.K n →ₐ[O] B} {s : Set (𝕋 O D.K n)} {e e' : 𝕋 O D.K n →ₗ[O] B} {ψ : D.K.G → B}

def IsTw (π : 𝕋 O D.K n →ₐ[O] B) (e : 𝕋 O D.K n →ₗ[O] B) (ψ : D.K.G → B) : Prop :=
  ∀ a, e (Ser.X O a) = twistDerivativeCoord ((uT O D.K n).map π) ψ a

theorem isTw_iff (he : e ∈ Tan π s) : IsTw π e ψ ↔ (uT O D.K n).map e = ((uT O D.K n).map π).tw ψ := by
  have e1 : e 1 = 0 := by simpa using he.1 1 1
  refine ⟨fun h => ?_, ?_⟩
  · refine Dat.ext ?_ ?_ ?_ ?_
    · exact h (.par .w)
    · funext v g i
      show e (1 + Ser.X O _) = _
      rw [map_add, e1, zero_add, h]
      rfl
    · funext v i; exact h (.η v i)
    · funext v i; exact h (.a v i)
  · rintro h ((_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩)
    · exact congrArg (·.w) h
    · have := congrArg (·.δ v g i) h
      simp only [uT, Dat.of, Par.of, Dat.map, Par.map, map_add, e1, zero_add, Dat.tw, Par.tw, twistDerivativeCoord] at this ⊢
      exact this
    · exact congrArg (·.η v i) h
    · exact congrArg (·.a v i) h

theorem IsTw.ext [IsLocalRing B] [AnalyticLocalRing O B] [IsLocalHom π] (he : e ∈ Tan π ∅) (he' : e' ∈ Tan π ∅) (h : IsTw π e ψ) (h' : IsTw π e' ψ) :
    e = e' :=
  Ser.tan_ext π he he' fun a => (h a).trans (h' a).symm

theorem apply_mark_element_eq (m : ∀ g h, ψ (g * h) = ψ g + ψ h) (z : ∀ q : D.K.G, ↑q ∈ EisensteinLadder.pKer S → ψ q = 0) {μ : Mark D.K} {g : D.K.G}
    (h : μ.IsConjugateAtLevel S g) : ψ μ.el = ψ g := by
  obtain ⟨x, hx⟩ := h
  have := z _ hx
  have o : ψ 1 = 0 := by simpa using m 1 1
  have i (a) : ψ a⁻¹ = -ψ a := eq_neg_of_add_eq_zero_left (by rw [← m, inv_mul_cancel, o])
  simp only [m, i] at this
  linear_combination this

theorem homs_pKer {A : Type} [CommRing A] {η : D.K.G → A} (h : η ∈ S.homs A) (q : D.K.G) (hq : ↑q ∈ EisensteinLadder.pKer S) : η q = 0 :=
  h.2 q ((QuotientGroup.eq_one_iff q).1 (EisensteinLadder.toCl_pKer hq))

theorem T_wt (he : e ∈ Tan π s) (h : IsTw π e ψ) (m : ∀ g h, ψ (g * h) = ψ g + ψ h) (z : ∀ q : D.K.G, ↑q ∈ EisensteinLadder.pKer S → ψ q = 0) (g) :
    e ((uT O D.K n).T S g) = ψ g * π ((uT O D.K n).T S g) := by
  unfold Dat.T
  split_ifs with k
  · rw [Mark.tr_tw he ((isTw_iff he).1 h) _ m, apply_mark_element_eq m z k.choose_spec]
  · simp

theorem eps_prod (a : B) (b : B) : (1 + a • DualNumber.eps : DualNumber B) * (1 + b • DualNumber.eps) = 1 + (a + b) • DualNumber.eps := by
  ext <;> simp <;> ring

theorem eps_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → B) :
    ∏ i ∈ s, (1 + a i • DualNumber.eps : DualNumber B) = 1 + (∑ i ∈ s, a i) • DualNumber.eps := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, eps_prod]

theorem frobSum_wt (he : e ∈ Tan π s) (h : IsTw π e ψ) (m : ∀ g h, ψ (g * h) = ψ g + ψ h) (z : ∀ q : D.K.G, ↑q ∈ EisensteinLadder.pKer S → ψ q = 0)
    {l : ℕ} (g : Fin l → D.K.G) :
    e (frobSum ((uT O D.K n).T S) l g) = (∑ i, ψ (g i)) * π (frobSum ((uT O D.K n).T S) l g) := by
  classical
  let χ : D.K.G →* DualNumber B :=
    { toFun := fun x => 1 + ψ x • DualNumber.eps
      map_one' := by simp [show ψ 1 = 0 by simpa using m 1 1]
      map_mul' := fun x y => by rw [eps_prod, m] }
  let ι := (TrivSqZeroExt.inlHom B B).comp π.toRingHom
  have e2 : (Summands₂.dv he).lift ∘ (uT O D.K n).T S = fun x => χ x * (ι ∘ (uT O D.K n).T S) x := funext fun x => by
    ext <;> simp [χ, ι, Summands₂.DerivationAlong.lift, Summands₂.dv, T_wt he h m z x]
  have k := frobSum_map (T := (uT O D.K n).T S) (m := l) (Summands₂.dv he).lift g
  rw [e2, frobSum_twist, ← frobSum_map ι g] at k
  have k2 := congrArg TrivSqZeroExt.snd k
  simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, eps_sum] at k2
  simpa [ι, Summands₂.DerivationAlong.lift, Summands₂.dv] using k2

def Rel {l : ℕ} (π : 𝕋 O D.K n →ₐ[O] B) (α β : 𝕋 O D.K n) (g : Fin l → D.K.G) (ψ : D.K.G → B) (e : 𝕋 O D.K n →ₗ[O] B) : Prop :=
  e β * π α + (∑ i, ψ (g i)) * π β * π α - π β * e α = 0

theorem span_rel [IsLocalRing B] [AnalyticLocalRing O B] [IsLocalHom π] {l : ℕ} {α β : 𝕋 O D.K n} {g : Fin l → D.K.G} {gen : Set (D.K.G → B)}
    (hg : ∀ η ∈ gen, ∃ d ∈ Tan π ∅, IsTw π d η ∧ Rel π α β g η d) (hψ : ψ ∈ Submodule.span B gen) (he : e ∈ Tan π ∅)
    (h : IsTw π e ψ) : Rel π α β g ψ e := by
  suffices ∀ η ∈ Submodule.span B gen, ∃ d ∈ Tan π ∅, IsTw π d η ∧ Rel π α β g η d by
    obtain ⟨d, hd, t, r⟩ := this ψ hψ
    rwa [IsTw.ext he hd h t]
  intro η hη
  induction hη using Submodule.span_induction with
  | mem x hx => exact hg x hx
  | zero => exact ⟨0, zero_mem _, fun a => by simp [twistValue_zero], by simp [Rel]⟩
  | add x y _ _ a b =>
    obtain ⟨d, hd, t, r⟩ := a
    obtain ⟨d', hd', t', r'⟩ := b
    refine ⟨d + d', add_mem hd hd', fun a => by simp [twistValue_add, t a, t' a], ?_⟩
    simp only [Rel, LinearMap.add_apply, Pi.add_apply, Finset.sum_add_distrib] at r r' ⊢
    linear_combination r + r'
  | smul c x _ a =>
    obtain ⟨d, hd, t, r⟩ := a
    refine ⟨c • d, Submodule.smul_mem _ _ hd, fun a => by simp [twistValue_smul, t a], ?_⟩
    simp only [Rel, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at r ⊢
    linear_combination c * r

theorem exists_tw {ξ : D.K.G → O} : ∃ d ∈ Tan (.id O (𝕋 O D.K n)) ∅, IsTw (.id O (𝕋 O D.K n)) d (algebraMap O _ ∘ ξ) :=
  Ser.exists_tan (.id O (𝕋 O D.K n)) _

theorem IsTw.push {d : 𝕋 O D.K n →ₗ[O] 𝕋 O D.K n} {ξ : D.K.G → O} (hd : d ∈ Tan (.id O (𝕋 O D.K n)) ∅)
    (h : IsTw (.id O (𝕋 O D.K n)) d (algebraMap O _ ∘ ξ)) (π : 𝕋 O D.K n →ₐ[O] B) :
    π.toLinearMap ∘ₗ d ∈ Tan π ∅ ∧ IsTw π (π.toLinearMap ∘ₗ d) (algebraMap O B ∘ ξ) := by
  refine ⟨⟨fun a b => by simp [hd.1], by simp⟩, fun a => ?_⟩
  rw [LinearMap.comp_apply, h a, AlgHom.toLinearMap_apply]
  refine (map_twistValue π.toRingHom _ _ a).trans ?_
  congr 1
  funext x
  simp

theorem family_rel {𝔶 : Ideal (𝒰 O D.K n)} {I : ℕ → Ideal (𝕋 O D.K n)} {b m : ℕ} (F : IsFamily I 𝔶 b S)
    [IsLocalRing B] [AnalyticLocalRing O B] [IsLocalHom π] (ker : ∀ r ∈ I 1, π r = 0) {l : ℕ} {g : Fin l → D.K.G} {α β : 𝕋 O D.K n}
    (hx : β * frobSum ((uT O D.K n).T S) l g - α * (uT O D.K n).w ^ m ∈ I (m + 1))
    (hψ : ψ ∈ Submodule.span B ((algebraMap O B ∘ ·) '' {ξ ∈ S.homs O | ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ξ g = 0}))
    (he : e ∈ Tan π ∅) (h : IsTw π e ψ) : Rel π α β g ψ e := by
  refine span_rel ?_ hψ he h
  rintro _ ⟨ξ, ⟨hξ, v0⟩, rfl⟩
  obtain ⟨d, hd, t⟩ := exists_tw (D := D) (n := n) (ξ := ξ)
  obtain ⟨hd', t'⟩ := IsTw.push hd t π
  refine ⟨_, hd', t', ?_⟩
  have tm := (isTw_iff hd).1 t
  have hΦ := frobSum_wt hd t (S := S) (fun a b => by simp [hξ.1]) (fun q hq => by simp [homs_pKer hξ q hq]) g
  have := jet_rel (J := I 1) d.toAddMonoidHom hd.1 rfl (fun r => (F.pow_mul m 1 r).1)
    (F.twist ξ hξ v0 d hd tm (m + 1)) ((congrArg (·.w) tm).trans rfl) hΦ hx
  have := ker _ this
  simpa [Rel, map_sum] using this

end ArtinAllFieldsProofs.RibbonRelationsTwist
