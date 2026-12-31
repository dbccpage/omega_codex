import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

theorem far_over {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → _} {β} (ex : IsExact t (baseCoefficientHom j) M δ k c β) {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k])
    {b : ℤ} {l : 𝒯.E.𝔸 (𝕆 R)} {c₀ : Vec.Pt u.K → C} (sc : An.IsScal C M 𝒯.S t b ι l c₀ (An.ref (𝕆 R) ![k]))
    (T' : F.Lev) (hT : S.DeepLE T') (r : TameUnramifiedRetraction 𝒯 X S T') : (l * (β * r.1.xi t j (.ofChar χ) (algebraMap _ _) c)).IsOver := by
  have := ex.1
  obtain ⟨_, hδ', Fr, D, κ, V, b, H, e, φ, _, pair, hφ, hc, hmu⟩ := ex
  have h1 : IsUnit ((φ : GL (Fin 1) u.K → 𝕆 R) 1) := by
    rw [hφ, Set.indicator_of_mem]
    · exact isUnit_one
    · refine ⟨fun r c => ?_, by simp⟩
      rw [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
      split_ifs <;> simp
  obtain ⟨α, hα⟩ := (V.isVectors 𝒯.S (𝕆 R)).unit t φ 1 h1
  have hv : (V.a 𝒯.S (𝕆 R) t φ α).IsOver := by
    obtain ⟨_, hn⟩ := (V.isVectors 𝒯.S (𝕆 R)).null t φ
    obtain ⟨_, hm⟩ := hn.bdd
    exact (hm α).isOver
  have hspec : ∀ z : Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E, z.IsOver → (𝒯.E.spec (baseCoefficientHom j) z).IsOver := by
    obtain ⟨n, hn⟩ := (Edge.extends_spec (E := 𝒯.E) (baseCoefficientHom j)).exists_over
    rintro z ⟨c', m', hz⟩
    exact (hn c' m' z hz).isOver
  have hbu : IsUnit (b t) := by
    obtain ⟨e₀, he₀, heq⟩ := pair.unit
    have hu : IsUnit (b true * b false) := heq ▸ he₀.map _
    cases t
    · exact isUnit_of_mul_isUnit_right hu
    · exact isUnit_of_mul_isUnit_left hu
  set y := 𝒯.E.twist δ hδ' (𝒯.E.spec (baseCoefficientHom j) (b t) * V.a 𝒯.S (𝕆 R) t φ α) with hy_def
  have hy : y.IsOver := Edge.isOver_twist _ _ _ ((hspec _ (pair.isOver t)).mul hv)
  have hyu : IsUnit y := ((hbu.map _).mul hα).map _
  obtain ⟨y', hyy'⟩ := hyu.exists_right_inv
  have hy' : y'.IsOver := Bdry.IsOver.of_mul_eq_one hy hyy'
  have hlβ : (l * β).IsOver := by
    obtain ⟨r₀, hr₀⟩ := sc.isOver
    have e₁ : l * β = l * Op.mu M t 𝒯.S (𝕆 R) (⇑(algebraMap (𝕆 R) (Edge.𝔸 (𝕆 R) 𝒯.E)) ∘ An.ref (𝕆 R) ![k]) α * y' := by
      rw [← hmu α, ← hy_def, ← mul_assoc l β y, mul_assoc (l * β), hyy', mul_one]
    rw [e₁]
    exact (hr₀ α).isOver.mul hy'
  let Dg := Bdry.dagger (Edge.I (𝕆 R) 𝒯.E) (Edge.T (𝕆 R) 𝒯.E)
  have hcv : ∀ i g, ((c i) (g, ())).IsOver := fun i g => by
    rw [hc]; exact Edge.isOver_twist _ _ _ (hspec _ (H.over_c _ g))
  let down : Edge.𝔸 (𝕆 R) 𝒯.E → Dg := fun a => if h : a.IsOver then ⟨a, h⟩ else 0
  have down0 : down 0 = 0 := by
    simp only [down]; split_ifs <;> rfl
  let c' : Half u × Unit → Form (IntermediateField.fixingSubgroup u.K) Unit Dg :=
    fun i => Finsupp.mapRange down down0 (c i)
  have hc' : (fun i => (c' i).map Dg.val.toRingHom) = c := by
    funext i
    ext ⟨g, _⟩
    show Dg.val (down (c i (g, ()))) = c i (g, ())
    simp only [down, dif_pos (hcv i g)]
    rfl
  have hf : (Dg.val.toRingHom).comp (algebraMap (Iwasawa (𝕆 R) 𝒯.G) Dg) = algebraMap (Iwasawa (𝕆 R) 𝒯.G) (Edge.𝔸 (𝕆 R) 𝒯.E) :=
    RingHom.ext fun _ => rfl
  have hxi : (r.1.xi t j (.ofChar χ) (algebraMap _ _) c).IsOver := by
    rw [← hf, ← hc', ← Retr.map_xi]
    exact (r.1.xi t j (.ofChar χ) (algebraMap _ Dg) c').2
  rw [← mul_assoc]
  exact hlβ.mul hxi
end ArtinAllFieldsProofs.RankOneLaplace
