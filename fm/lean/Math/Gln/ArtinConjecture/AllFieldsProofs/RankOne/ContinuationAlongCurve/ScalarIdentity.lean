import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.PairValue
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.RigidBlock
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.TwistedValue
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.TwistCharacter
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.LocalConditions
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


theorem has_mu' : ∃ ζ : u.K, IsPrimitiveRoot ζ p := ArtinSoluble.L.Fam.RankOneConditions.exists_root B F.mu u.emb

theorem character_comp_weight_on_units {χ : F.G →* Rˣ} {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) {χ₀ : Chars 𝒯.G C} (hχ₀ : ∀ g, ι (δ g : 𝕆 R) = (χ₀ g : C)) :
    ∀ z : u.Kˣ, ‖(z : u.K)‖ = 1 → (χ₀ (𝒯.S.π z) : C) = algebraMap ℂ_[p] C ((Loc.algHom (fun _ => k) z : ℂ_[p]ˣ) : ℂ_[p]) :=
  fun z hz => (hχ₀ _).symm.trans (TwistCharacter.twist_units hδ wt pt.point z hz)

set_option maxHeartbeats 800000 in
theorem far_val {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → Form u.K.fixingSubgroup Unit (𝒯.E.𝔸 (𝕆 R))} {β : 𝒯.E.𝔸 (𝕆 R)} {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k]) (np : ∃ σ τ, m σ ≠ m τ) (γ : Path 𝒯 t C m) {V : MatRep u.K.fixingSubgroup Unit C} (o : IsOrd V (fun _ => k))
    (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g)))
    (lh : IsLocalHom (baseCoefficientHom j)) (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Fr : Blk.Frame u.K} {D : Blk.Bd Fr}
    (H : CharacterCase.Halves D 𝒯.E 𝒯.π (CharacterCase.CharacterBoundary.unr u.K)) (es : Half u × Unit ≃ cmType u.K !t)
    (hc : ∀ i g, c i (g, ()) = 𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (H.c (es i) g)))
    {T' : F.Lev} (dl : S.DeepLE T') (r : TameUnramifiedRetraction 𝒯 X S T')
    {κ : Emb p u.K → ℂ_[p]ˣ} {Vv : Vec.Vectors M .one} {bb : Bool → 𝒯.E.𝔸 (CompletedUnramifiedIntegers p u.K)} {φ : Vec.lat u.K (𝕆 R) .one}
    (sc : CharacterCase.Scales Fr 𝔈.toRoots κ) (pair : CharacterCase.IsPair D κ Vv 𝒯.S bb) (hφ : φ.1 = (Vec.cpt u.K 1).indicator 1)
    (hβ : ∀ α, β * 𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (bb t) * Vv.a 𝒯.S (𝕆 R) t φ α) =
      EF.Op.mu M t 𝒯.S (𝕆 R) (algebraMap (𝕆 R) _ ∘ An.ref (𝕆 R) ![k]) α)
    {b : ℤ} {l : 𝒯.E.𝔸 (𝕆 R)} {c₀ : Vec.Pt u.K → C} (hb : ∀ σ ∈ cmType u.K t, b ≤ m σ) (hs : An.IsScal C M 𝒯.S t b ι l c₀ (An.ref (𝕆 R) ![k]))
    (ov : (l * (β * r.1.xi t j (.ofChar χ) (algebraMap _ _) c)).IsOver) :
      ∃ w : Chars 𝒯.G C → C, HolOn (𝒯.hyp t C m) w ∧ w γ.χ ≠ 0 ∧
      ∀ᶠ y in 𝒯.far 𝔈 t C m, ∃ δ' : u.Kˣ →ₜ* Cˣ, (∀ s, (δ' (recip s) : C) = y.2 (𝒯.π (weilToGalois s)) * V (weilToGalois s) () ()) ∧ ∃ x, CharacterCase.Ratio D t δ' x ∧
        (((y.2 (𝒯.S.π primeUnit₂) : C) ^ 1 • ι (determinantAtP u (.ofChar χ))) ^ (y.1.n / 2) * c₀ y.1 *
          𝒯.E.val ι (l * (β * r.1.xi t j (.ofChar χ) (algebraMap _ _) c)) y.2) =
          w y.2 * (x * 𝒯.E.val ι (r.1.xi t j (.ofChar χ) (algebraMap _ _) c) y.2)
  := by
  letI : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨χ₀, hχ₀⟩ := exists_character_comp_eq pt.point hh
  have h1 : IsUnit ((φ : GL (Fin 1) u.K → 𝕆 R) 1) := by
    rw [hφ, Set.indicator_of_mem]
    · exact isUnit_one
    · refine ⟨fun r c => ?_, by simp⟩
      rw [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
      split_ifs <;> simp
  obtain ⟨α, hα⟩ := (Vv.isVectors 𝒯.S (𝕆 R)).unit t φ 1 h1
  have hv : (Vv.a 𝒯.S (𝕆 R) t φ α).IsOver := by
    obtain ⟨_, hn⟩ := (Vv.isVectors 𝒯.S (𝕆 R)).null t φ
    obtain ⟨_, hm⟩ := hn.bdd
    exact (hm α).isOver
  have hspec : ∀ z : Edge.𝔸 (CompletedUnramifiedIntegers p u.K) 𝒯.E, z.IsOver → (𝒯.E.spec (baseCoefficientHom j) z).IsOver := by
    obtain ⟨n, hn⟩ := (Edge.extends_spec (E := 𝒯.E) (baseCoefficientHom j)).exists_over
    rintro z ⟨c', m', hz⟩
    exact (hn c' m' z hz).isOver
  have hbu : IsUnit (bb t) := by
    obtain ⟨e₀, he₀, heq⟩ := pair.unit
    have hu : IsUnit (bb true * bb false) := heq ▸ he₀.map _
    cases t
    · exact isUnit_of_mul_isUnit_right hu
    · exact isUnit_of_mul_isUnit_left hu
  set Y := 𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (bb t) * Vv.a 𝒯.S (𝕆 R) t φ α) with hY
  have hYo : Y.IsOver := Edge.isOver_twist _ _ _ ((hspec _ (pair.isOver t)).mul hv)
  have hYu : IsUnit Y := ((hbu.map _).mul hα).map _
  obtain ⟨Y', hYY'⟩ := hYu.exists_right_inv
  have hY'o : Y'.IsOver := Bdry.IsOver.of_mul_eq_one hYo hYY'
  have hbo : (𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (bb t))).IsOver := Edge.isOver_twist _ _ _ (hspec _ (pair.isOver t))
  have hao : (𝒯.E.twist δ hh (Vv.a 𝒯.S (𝕆 R) t φ α)).IsOver := Edge.isOver_twist _ _ _ hv
  have hYm : Y = 𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (bb t)) * 𝒯.E.twist δ hh (Vv.a 𝒯.S (𝕆 R) t φ α) := by rw [hY, map_mul]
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
  obtain ⟨r₀, hr₀⟩ := hs.isOver
  have hlmu : (l * EF.Op.mu M t 𝒯.S (𝕆 R) (algebraMap (𝕆 R) _ ∘ An.ref (𝕆 R) ![k]) α).IsOver := (hr₀ α).isOver
  have alg : l * (β * r.1.xi t j (.ofChar χ) (algebraMap _ _) c) * Y =
      l * EF.Op.mu M t 𝒯.S (𝕆 R) (algebraMap (𝕆 R) _ ∘ An.ref (𝕆 R) ![k]) α * r.1.xi t j (.ofChar χ) (algebraMap _ _) c := by
    rw [← hβ α, ← hY]; ring
  have hjw : ι.comp (baseCoefficientHom j) = (algebraMap ℂ_[p] C).comp (CompletedUnramifiedIntegers p u.K).subtype := RingHom.ext fun a => pt.wi a
  set fac : ℂ_[p] := ∏ σ : cmType u.K t, ((m σ + k - 1).toNat.factorial : ℂ_[p]) * (κ σ.1 : ℂ_[p]) ^ (m σ + k) with hfac
  refine ⟨fun _ => algebraMap ℂ_[p] C fac, Torus.holOn_const _, ?_, ?_⟩
  · exact (map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun σ _ =>
      mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (zpow_ne_zero _ (Units.ne_zero _)))
  have farb : 𝒯.far 𝔈 t C m ≤ An.farOn C 𝔈 𝒯.S t b := (Torus.far_le hb).trans inf_le_left
  have nr : Tendsto Prod.snd (𝒯.far 𝔈 t C m) (𝒯.E.near C) := Torus.far_near
  have nr₁ : Tendsto (fun y => χ₀ * y.2) (𝒯.far 𝔈 t C m) (𝒯.E.near C) := (near_mul 𝒯.E χ₀).comp nr
  have pos : ∀ σ ∈ cmType u.K t, 1 ≤ m σ + k := fun σ hσ => by have := hi σ hσ 0; simp at this; omega
  filter_upwards [farb hs.value, scal_twist_value (M := M) (Vv := Vv) hδ wt pt hi hh hφ,
    pair_value (t := t) (m := m) has_mu' sc pair χ₀ (character_comp_weight_on_units hδ wt pt hχ₀) pos,
    nr (Edge.val_mul (C := C) 𝒯.E pt.point ov hYo), nr (Edge.val_mul (C := C) 𝒯.E pt.point hlmu hxi),
    nr (Edge.val_mul (C := C) 𝒯.E pt.point hbo hao), nr (Edge.val_mul (C := C) 𝒯.E pt.point hYo hY'o),
    nr (Edge.val_algebraMap (C := C) 𝒯.E pt.point),
    nr (Edge.val_twist (C := C) 𝒯.E pt.point δ hh χ₀ (fun g => by simp [hχ₀]) (hspec _ (pair.isOver t))),
    nr₁ (Edge.val_spec (C := C) 𝒯.E pt.point (baseCoefficientHom j) (pair.isOver t))]
    with y hsv0 htw hpv0 m1 m2 m3 m4 hal tw1 sp1
  obtain ⟨-, hsv⟩ := hsv0
  obtain ⟨x, hRx, hpv⟩ := hpv0
  have hVχ : ∀ g, V g () () = (χ₀ (𝒯.π g) : C) := fun g => by rw [hV, restrictToBase, RingHom.comp_apply, ← hδ, hχ₀]
  refine ⟨(χ₀ * y.2).comp 𝒯.S.π, fun s => ?_, x, hRx, ?_⟩
  · show ((χ₀ * y.2) (𝒯.S.π (recip s)) : C) = _
    rw [Torus.π_recip, hVχ]; simp [mul_comm]
  set vΞ := 𝒯.E.val ι (r.1.xi t j (.ofChar χ) (algebraMap _ _) c) y.2
  set vA := 𝒯.E.val ι (l * (β * r.1.xi t j (.ofChar χ) (algebraMap _ _) c)) y.2
  set vb := 𝒯.E.val ι (𝒯.E.twist δ hh (𝒯.E.spec (baseCoefficientHom j) (bb t))) y.2 with hvb
  set va := 𝒯.E.val ι (𝒯.E.twist δ hh (Vv.a 𝒯.S (𝕆 R) t φ α)) y.2
  have hvY : 𝒯.E.val ι Y y.2 = vb * va := by rw [hYm]; exact m3
  have hne : vb * va ≠ 0 := by
    have h1' : 𝒯.E.val ι (Y * Y') y.2 = 1 := by
      rw [hYY']; have := hal 1; rw [map_one] at this; rw [this]; exact (pt.point.evHom_apply y.2 1).symm.trans (map_one _)
    rw [m4, hvY] at h1'
    exact left_ne_zero_of_mul_eq_one h1'
  have E1 : vA * (vb * va) = 𝒯.E.val ι (l * EF.Op.mu M t 𝒯.S (𝕆 R) (algebraMap (𝕆 R) _ ∘ An.ref (𝕆 R) ![k]) α) y.2 * vΞ := by
    rw [← hvY, ← m1, alg, m2]
  have E2 := (hsv α).symm.trans (htw α)
  have hvb' : vb = 𝒯.E.val ((algebraMap ℂ_[p] C).comp (CompletedUnramifiedIntegers p u.K).subtype) (bb t) (χ₀ * y.2) := by rw [hvb, tw1, sp1, hjw]
  have hP : ((y.2 (𝒯.S.π primeUnit₂) : C) ^ 1 • ι (determinantAtP u (.ofChar χ))) = ((χ₀ * y.2) (𝒯.S.π primeUnit₂) : C) := by
    rw [pow_one, smul_eq_mul]
    have : ι (determinantAtP u (.ofChar χ)) = (χ₀ (𝒯.S.π primeUnit₂) : C) := by
      rw [← hχ₀, 𝒯.π_eq]
      show ι (determinantAtP u (.ofChar χ)) = ι (δ (𝒯.π (art u.K primeUnit₂)) : 𝕆 R)
      rw [hδ]; simp [determinantAtP, cpt, MatRep.ofChar, MatRep.pull]
    rw [this]; simp [mul_comm]
  rw [hP]
  apply mul_right_cancel₀ hne
  rw [hvb'] at E1 ⊢
  linear_combination (((χ₀ * y.2) (𝒯.S.π primeUnit₂) : C) ^ (y.1.n / 2) * c₀ y.1) * E1 +
    (((χ₀ * y.2) (𝒯.S.π primeUnit₂) : C) ^ (y.1.n / 2) * vΞ) * E2 + (va * vΞ) * hpv

end ArtinAllFieldsProofs.RankOneLaplace
