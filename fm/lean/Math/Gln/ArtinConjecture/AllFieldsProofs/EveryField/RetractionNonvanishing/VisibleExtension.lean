import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.FamilySpecialization
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.LevelChangeAndTwist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionZeroLocus.FamilySpecialization
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC ArtinAllFields.EF.MC.Annihilation
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T T₁ : F.Lev}
  {j : ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p u.K →+* R}
variable {x : MatRep F.G ν R} {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c : Half u × ν → Form u.K.fixingSubgroup ν A}

local instance isCNL_iwasawaAlgebraVisible : IsCNL (𝕀 R 𝒯.G) := {}

theorem isCycles_of_map {ι Λ Λ' A : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [CommRing Λ'] [CommRing A]
    {ρ : MatRep F.G ι Λ} (φ : Λ →+* Λ') (g : Λ' →+* A) {c' : Conds B F ι A} (h : IsCycles g (ρ.map φ) c') :
    IsCycles (g.comp φ) ρ c' := fun v i y => by
  have := h v i y
  simp only [show ∀ s, (cpt (ρ.map φ) v) s = ((cpt ρ v) s).map φ from fun _ => rfl, Matrix.map_map] at this
  exact this

variable (t j x f c) in
structure Inputs (r : Retr 𝒯 X T) : Prop where
  rep : (r.rep x).IsRep (𝕀 R 𝒯.G) T.set
  ne : (tames T).Nonempty
  irr : Submodule.span A (Set.range ((r.rep x).map (f.comp (inc R 𝒯.G)))) = ⊤
  reg : IsReg B (f.comp (inc R 𝒯.G)) (r.rep x)
  aux : ∀ w ∈ tames X, localInv ((r.rep x).map (f.comp (inc R 𝒯.G))).lin w = ⊥
  cond : ∀ v, IsCond (f.comp (inc R 𝒯.G)) (cpt (r.rep x) v)
    (Function.update ((Companions₂.away t j x).map (f.comp (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G)))) u c v)


variable (t j) in
theorem step (h : Good X S x) (k : IsHalf x f c) (fld : IsField A) (d₁ : S.DeepLE T₁) (r₀ : CyclotomicRetraction 𝒯 X S T₁)
    (inp : Inputs t j x f c r₀.1) :
    ∃ T₀, IsVisibleExtension X.set X.set T₁ T₀ ∧ ∀ T, IsVisibleExtension X.set X.set T₀ T → ∃ r : CyclotomicRetraction 𝒯 X S T, r.1.xi t j x f c ≠ 0 := by
  let _ : Field A := fld.toField
  obtain ⟨γ₀, dγ₀, mv⟩ := k.moves
  have l : X ⊔ X ≤ T₁ := sup_le (h.le.trans d₁.le) (h.le.trans d₁.le)
  obtain ⟨T₀, v₀, -, H⟩ := exists_xi_ne_zero (B := B) (X := X) (Q := X) inp.rep l inp.irr inp.reg inp.aux inp.cond
  refine ⟨T₀, v₀, fun T vT => ?_⟩
  have le₁ : T₁ ≤ T := (deepLE_of_isVisibleExtension (v₀.trans vT)).le
  obtain ⟨γ, hγ, ne⟩ := H T vT
  set ρ := r₀.1.rep x with hρ
  set f₀ := f.comp (inc R 𝒯.G) with hf₀
  set c' := Function.update ((Companions₂.away t j x).map (f.comp (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G)))) u c with hc'
  set γ' : F.G → ℤ_[p] := fun g => (γ (T.toCl g)).toAdd with hγ'
  have m : γ' ∈ Tm X X T := ⟨ArtinSoluble.C.Lev.isHom_dir γ, hγ.1, hγ.2⟩
  have hχ : (onePow (𝕀 R 𝒯.G)).comp (γ.comp T.toCl).toMonoidHom = pw .X γ' :=
    MonoidHom.ext fun g => by rw [powerCharacter_apply m, power_X]; rfl
  have ok : Ok f₀ ρ T₁ c' := ⟨inp.rep, inp.ne, fun v => (inp.cond v).cycle⟩
  have okT := ok.mono le₁
  have okS := okT.series.twist (power_mem_aux m (dvd_refl (PowerSeries.X : (𝕀 R 𝒯.G)⟦X⟧)))
  let y : ℕ → 𝕀 R 𝒯.G := fun n => Iwasawa.of (PowerSeries R) (γ₀ ^ n) - 1
  have hy : ∀ n, y n ∈ maximalIdeal (𝕀 R 𝒯.G) := fun n => Det.of_sub (R := PowerSeries R) _
  have fy : ∀ n, f₀ (y n) = f (Iwasawa.of (𝕆 R) γ₀) ^ n - 1 := fun n => by
    simp [f₀, y, inc, Iwasawa.mapCoeff_of, map_pow]
  have inj : Function.Injective fun n => f₀ (y n) := by
    have hz : f (Iwasawa.of (𝕆 R) γ₀) ≠ 0 := ((Group.isUnit γ₀).map (Iwasawa.of (𝕆 R))).map f |>.ne_zero
    have key : ∀ a b : ℕ, a < b → f (Iwasawa.of (𝕆 R) γ₀) ^ a = f (Iwasawa.of (𝕆 R) γ₀) ^ b → False := fun a b hab e => by
      have h1 : f (Iwasawa.of (𝕆 R) γ₀) ^ (b - a) = 1 := mul_left_cancel₀ (pow_ne_zero a hz)
        (by rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one]; exact e.symm)
      have := mv (b - a) (Nat.sub_pos_of_lt hab)
      rw [h1, sub_self] at this; exact not_isUnit_zero this
    intro a b e
    simp only [fy, sub_left_inj] at e
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (key a b hab e).elim
    · exact hab
    · exact (key b a hab e.symm).elim
  choose e eloc eC eX ker using fun n => exists_eval (hy n)
  have ne' : xi (PowerSeries.map f₀) ((ρ.map PowerSeries.C).twist (pw .X γ')) T (Conds.map PowerSeries.C c') ≠ 0 := by
    rw [← hχ]; exact ne
  obtain ⟨n, hn⟩ := (spec_field f₀ c' hy inj eC ker ne').exists
  have := eloc n
  obtain ⟨w, hw⟩ := xi_map (B := B) okS.rep okS.ne (e n)
  have mX : (PowerSeries.X : (𝕀 R 𝒯.G)⟦X⟧) ∈ maximalIdeal _ := mem_max PowerSeries.constantCoeff_X
  have hmap : ((ρ.map PowerSeries.C).twist (pw .X γ')).map (e n) = ρ.twist (pw (y n) γ') := by
    rw [map_twist, cmap_pw_eq_pw_map m (e n) mX, eX]
    congr 1; ext g i i'; simp [eC]
  have cyc : IsCycles (f₀.comp (e n)) ((ρ.map PowerSeries.C).twist (pw .X γ')) c' :=
    isCycles_of_map (e n) f₀ (by rw [hmap]; exact (okT.twist (power_mem_aux m (dvd_refl (y n)))).cyc)
  have key := hw A f₀ c' cyc
  choose ψ hψ using fun n => IsFiniteZpModule.exists_zpow (p := p) (γ₀ ^ n)
  have hd : 𝒯.d (ψ n (.ofAdd 1)) = 1 := by rw [hψ, map_pow, dγ₀, one_pow]
  have hu : B.place u.emb ∈ X.set := X.isLevel.pPlaces_subset (B.place_mem _)
  refine ⟨twistedCyclotomicRetraction (dlift r₀ le₁) γ hγ hu (ψ n) hd, ?_⟩
  have rep_eq : (tw (dlift r₀ le₁).1 γ hγ hu (ψ n)).rep x = ((ρ.map PowerSeries.C).twist (pw .X γ')).map (e n) := by
    rw [hmap, rep_tw x _ γ hγ hu (ψ n) hd, dlift, rep_lift]
    congr 1; ext g; rw [powerCharacter_apply m]
    exact univ_power (ψ n) (hψ n) _
  show MC.xi f₀ ((tw (dlift r₀ le₁).1 γ hγ hu (ψ n)).rep x) T c' ≠ 0
  rw [rep_eq, key]
  exact mul_ne_zero (w.isUnit.map f₀).ne_zero hn

variable (t j) in
theorem exists_nonzero_d_of (h : Good X S x) (k : IsHalf x f c) (fld : IsField A)
    (ne : ∀ᶠ T in mods X S, Nonempty (CyclotomicRetraction 𝒯 X S T))
    (inp : ∀ T (r : CyclotomicRetraction 𝒯 X S T), S.DeepLE T → Inputs t j x f c r.1) :
    ∀ᶠ T in mods X S, S.DeepLE T ∧ ∃ r : CyclotomicRetraction 𝒯 X S T, r.1.xi t j x f c ≠ 0 := by
  intro S' dS'
  obtain ⟨T₁, d₁, v₁, a₁⟩ := ne S' dS'
  obtain ⟨r₀⟩ := a₁ T₁ .refl
  obtain ⟨T₀, v₀, H⟩ := step t j h k fld d₁ r₀ (inp T₁ r₀ d₁)
  exact ⟨T₀, deep_trans d₁ (deepLE_of_isVisibleExtension v₀), v₁.trans v₀, fun T vT => ⟨deep_trans d₁ (deepLE_of_isVisibleExtension (v₀.trans vT)), H T vT⟩⟩

theorem nonempty_d (hU : ∀ᶠ T in mods X S, Nonempty (TameUnramifiedRetraction 𝒯 X S T)) : ∀ᶠ T in mods X S, Nonempty (CyclotomicRetraction 𝒯 X S T) :=
  hU.mono fun _ ⟨r⟩ => ⟨⟨r.1, r.2.2⟩⟩
end ArtinAllFieldsProofs.RetractionZeroLocus.FamilySpecialization
