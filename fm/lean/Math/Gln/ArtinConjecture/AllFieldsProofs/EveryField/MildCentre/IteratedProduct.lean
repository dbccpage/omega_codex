import Gln.ArtinConjecture.AllFieldsProofs.EveryField.MildCentre.RankOne
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.MildCentre
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {D : Setting p} {S : D.K.Lev} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {u : D.B.PrimesAboveP D.K.K} {C : CompleteFieldOverPadicComplex p}
open scoped An
open Pat (OO)
variable [Big D W] {R : Type} [CommRing R] [IsCNL R] [IsDomain R] [CharZero R] [PComplete p R] [Algebra (OO W) R] [Algebra (Z2 p) R]
  [Algebra (L.Op.Witt p) R] [ArtinAllFields.EF.Op.Agree p R]

variable (𝔬 : FieldChoices 𝔨 𝔫) (𝒯 : Torus u.K) (S) in
inductive IsSumS : (N : ℕ) → (Fin N → ℤ) → 𝕆 R → Sys D.K R → Prop
  | one {χ : D.K.G →* Rˣ} (h : Good 𝔬.X (𝔬.X ⊔ S) (.ofChar χ)) {Θ : Sys D.K R} {δ : 𝒯.G →* (𝕆 R)ˣ}
      (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (D.B.loc D.K.K u.emb g))) {k : ℤ}
      (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (D.B.loc D.K.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
      {c : Half u × Unit → _} {β} (ex : IsExact 𝔨.s (baseCoefficientHom ((MC.const W R).comp (Big.j u))) (𝔬.M u) δ k c β)
      (hx : ∀ T, (𝔬.X ⊔ S).DeepLE T → ∀ r : Retr 𝒯 𝔬.X T,
        Nonempty (𝒯.an.Ext (𝔬.M u) 𝔨.s (An.ref R ![k]) (Iwasawa.push _ r.φ (Θ T))) ∧
        ∃ e : (Iwasawa (𝕆 R) 𝒯.G)ˣ, r.edge 𝔨.s (𝔬.M u) ![k] (Θ T) = e • (β * r.xi 𝔨.s ((MC.const W R).comp (Big.j u)) (.ofChar χ) (algebraMap _ _) c)) :
      IsSumS 1 ![k] (determinantAtP u (.ofChar χ)) Θ
  | add {N N' : ℕ} [NeZero N] [NeZero N'] {w : Fin N → ℤ} {w' : Fin N' → ℤ} {ω ω' : 𝕆 R} {Θ Θ' κ : Sys D.K R}
      (anti : StrictAnti (Fin.append w w'))
      (hκ : ∀ T, (𝔬.X ⊔ S).DeepLE T → ∀ r : Retr 𝒯 𝔬.X T, ∃ e : (𝕆 R)ˣ, ∀ μ, Iwasawa.push _ r.φ (κ T) = e.1 • 𝒯.an.atInf μ
        (ArtinAllFields.EF.Op.kappa (𝔬.M u) 𝔨.s N N' 𝒯.S₀ R) (fun z => An.ref R w (Vec.cen N (𝔬.M u) z.1) * An.ref R w' (Vec.cen N' (𝔬.M u) z.2))
        fun z => (Vec.cen N (𝔬.M u) z.1).det * (Vec.cen N' (𝔬.M u) z.2).det)
      (h : IsSumS N w ω Θ) (h' : IsSumS N' w' ω' Θ') : IsSumS (N + N') (Fin.append w w') (ω * ω') fun T => κ T * Θ T * Θ' T
  | smul {N : ℕ} {w : Fin N → ℤ} {ω : 𝕆 R} {Θ : Sys D.K R} (c : 𝕆 R) (hc : IsUnit c) (h : IsSumS N w ω Θ) : IsSumS N w ω fun T => c • Θ T

theorem IsSumS.pos {𝔬 : FieldChoices 𝔨 𝔫} {𝒯 : Torus u.K} {N : ℕ} {w : Fin N → ℤ} {ω : 𝕆 R} {Θ : Sys D.K R} (h : IsSumS (W := W) S 𝔬 𝒯 N w ω Θ) : 0 < N := by
  induction h with
  | one => exact Nat.one_pos
  | add _ _ _ _ ih _ => omega
  | smul _ _ _ ih => exact ih

theorem IsSumS.anti {𝔬 : FieldChoices 𝔨 𝔫} {𝒯 : Torus u.K} {N : ℕ} {w : Fin N → ℤ} {ω : 𝕆 R} {Θ : Sys D.K R} (h : IsSumS (W := W) S 𝔬 𝒯 N w ω Θ) : StrictAnti w := by
  induction h with
  | one => exact fun i j l => absurd l (by omega)
  | add anti _ _ _ _ _ => exact anti
  | smul _ _ _ ih => exact ih


theorem IsSumS.congr {𝔬 : FieldChoices 𝔨 𝔫} {𝒯 : Torus u.K} {N : ℕ} {w : Fin N → ℤ} {ω : 𝕆 R} {Θ : Sys D.K R} (h : IsSumS (W := W) S 𝔬 𝒯 N w ω Θ)
    {Θ' : Sys D.K R} (e : ∀ T, (𝔬.X ⊔ S).DeepLE T → Θ' T = Θ T) : IsSumS (W := W) S 𝔬 𝒯 N w ω Θ' := by
  classical
  induction h generalizing Θ' with
  | one h hδ wt ex hx => exact .one h hδ wt ex fun T d r => by rw [e T d]; exact hx T d r
  | @add N N' _ _ w w' ω ω' Θ Θ₂ κ anti hκ h h' ih ih' =>
    let Θa : Sys D.K R := fun T => if (𝔬.X ⊔ S).DeepLE T then Θ T else 1
    let Θb : Sys D.K R := fun T => if (𝔬.X ⊔ S).DeepLE T then Θ₂ T else 1
    let κ₁ : Sys D.K R := fun T => if (𝔬.X ⊔ S).DeepLE T then κ T else Θ' T
    have eq : Θ' = fun T => κ₁ T * Θa T * Θb T := by
      funext T
      by_cases d : (𝔬.X ⊔ S).DeepLE T
      · simp only [κ₁, Θa, Θb, if_pos d]; exact e T d
      · simp only [κ₁, Θa, Θb, if_neg d, mul_one]
    rw [eq]
    exact .add anti (fun T d r => by simp only [κ₁, if_pos d]; exact hκ T d r) (ih fun T d => if_pos d) (ih' fun T d => if_pos d)
  | @smul N w ω Θ c hc h ih =>
    obtain ⟨c, rfl⟩ := hc
    have h₀ := ih (Θ' := fun T => (c⁻¹).1 • Θ' T) fun T d => by simp only [e T d, smul_smul, Units.inv_mul, one_smul]
    have eq : Θ' = fun T => c.1 • (fun T => (c⁻¹).1 • Θ' T) T := by
      funext T; simp only [smul_smul, Units.mul_inv, one_smul]
    rw [eq]
    exact .smul c.1 c.isUnit h₀

theorem IsSumS.cast {𝔬 : FieldChoices 𝔨 𝔫} {𝒯 : Torus u.K} {N : ℕ} {w : Fin N → ℤ} {ω : 𝕆 R} {Θ : Sys D.K R} (h : IsSumS (W := W) S 𝔬 𝒯 N w ω Θ)
    {N' : ℕ} (e : N = N') {w' : Fin N' → ℤ} (hw : ∀ i, w' (Fin.cast e i) = w i) : IsSumS (W := W) S 𝔬 𝒯 N' w' ω Θ := by
  subst e
  obtain rfl : w' = w := funext fun i => by simpa using hw i
  exact h

theorem IsSumS.mild {𝔬 : FieldChoices 𝔨 𝔫} {𝒯 : Torus u.K} {k₀ : Type} [Field k₀] [NumberField k₀] (Q : L.Op.Quad p k₀ 𝔨.𝔈) (root : ∃ ζ : u.K, IsPrimitiveRoot ζ p)
    {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom ((MC.const W R).comp (Big.j u))) ι)
    (hW : ∀ y : L.Op.Witt p, restrictToBase ι (algebraMap _ R y) = algebraMap ℂ_[p] C (y : ℂ_[p]))
    {N : ℕ} {w : Fin N → ℤ} {ω : 𝕆 R} {Θ : Sys D.K R} (h : IsSumS (W := W) S 𝔬 𝒯 N w ω Θ) :
    letI : NeZero N := ⟨h.pos.ne'⟩
    (∀ T, (𝔬.X ⊔ S).DeepLE T → ∀ r : Retr 𝒯 𝔬.X T, Nonempty (𝒯.an.Ext (𝔬.M u) 𝔨.s (An.ref R w) (Iwasawa.push _ r.φ (Θ T)))) ∧
      Mild 𝔨.s (𝔬.X ⊔ S) (𝔬.M u) w ω (fun T (r : Retr 𝒯 𝔬.X T) => r.edge 𝔨.s (𝔬.M u) w (Θ T)) ι := by
  induction h with
  | one h hδ wt ex hx => exact mild_rank_one 𝔬 h hδ wt ex hx pt
  | @add N N' _ _ w w' ω ω' Θ Θ' κ anti hκ h h' ih ih' =>
    obtain ⟨x, m⟩ := ih
    obtain ⟨x', m'⟩ := ih'
    beta_reduce
    refine ⟨fun T dp r => ?_, ?_⟩
    · obtain ⟨e, he⟩ := hκ T dp r
      exact Retr.ext_mul (M := 𝔬.M u) (t := 𝔨.s) (Θ := Θ T) (Θ' := Θ' T) (κ := κ T) Q root r anti he (x T dp r) (x' T dp r)
    · exact mild_mul (M := 𝔬.M u) (t := 𝔨.s) (Θ := Θ) (Θ' := Θ') (κ := κ) (w := w) (w' := w') Q root anti pt.toIsPt hW hκ x x' m m'
  | @smul N w ω Θ c hc h ih =>
    have : NeZero N := ⟨h.pos.ne'⟩
    obtain ⟨x, m⟩ := ih
    have a := (h.anti)
    refine ⟨fun T dp r => (Retr.edge_smul r a c (x T dp r)).1, ?_⟩
    refine mild_of_unit pt.toIsPt m fun T dp r => ⟨algebraMap _ _ c, hc.map _, (Retr.edge_smul r a c (x T dp r)).2⟩

end ArtinAllFieldsProofs.MildCentre
