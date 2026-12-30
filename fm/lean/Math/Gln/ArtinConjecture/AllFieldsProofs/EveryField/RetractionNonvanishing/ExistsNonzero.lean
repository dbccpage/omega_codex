import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.RepresentationHypotheses
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.VisibleExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionZeroLocus
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped ArtinAllFields.EF.An
variable {x : MatRep F.G ν R} {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c : Half u × ν → Form u.K.fixingSubgroup ν A}


section
open ArtinAllFields.EF.MC.Annihilation ArtinAllFieldsProofs.RetractionZeroLocus.FamilySpecialization
variable {T₁ : F.Lev}

variable (t j) in
theorem exists_visible_extension_xi_ne_zero (h : Good X S x) (k : IsHalf x f c) (fld : IsField A) (d₁ : S.DeepLE T₁) (r₀ : TameUnramifiedRetraction 𝒯 X S T₁)
    (inp : Inputs t j x f c r₀.1) :
    ∃ T₀, IsVisibleExtension X.set S.set T₁ T₀ ∧ ∀ T, IsVisibleExtension X.set S.set T₀ T → ∃ r : TameUnramifiedRetraction 𝒯 X S T, r.1.xi t j x f c ≠ 0 := by
  let _ : Field A := fld.toField
  obtain ⟨γ₀, dγ₀, mv⟩ := k.moves
  have l : X ⊔ S ≤ T₁ := sup_le (h.le.trans d₁.le) d₁.le
  obtain ⟨T₀, v₀, -, H⟩ := exists_xi_ne_zero (B := B) (X := X) (Q := S) inp.rep l inp.irr inp.reg inp.aux inp.cond
  refine ⟨T₀, v₀, fun T vT => ?_⟩
  have le₁ : T₁ ≤ T := (deepLE_of_isVisibleExtension (v₀.trans vT)).le
  obtain ⟨γ, hγ, ne⟩ := H T vT
  set ρ := r₀.1.rep x with hρ
  set f₀ := f.comp (inc R 𝒯.G) with hf₀
  set c' := Function.update ((Companions₂.away t j x).map (f.comp (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G)))) u c with hc'
  set γ' : F.G → ℤ_[p] := fun g => (γ (T.toCl g)).toAdd with hγ'
  have m : γ' ∈ Tm X S T := ⟨ArtinSoluble.C.Lev.isHom_dir γ, hγ.1, hγ.2⟩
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
  have hγX : Tame X.set X.set γ := ⟨hγ.1, fun w hw g hg => hγ.2 w (h.le hw) g hg⟩
  refine ⟨⟨FamilySpecialization.tw (FamilySpecialization.lift r₀.1 le₁) γ hγX hu (ψ n), ⟨fun w hw => hw.elim, fun w hw g hg => ?_⟩, fun g => ?_⟩, ?_⟩
  · simp [FamilySpecialization.tw, FamilySpecialization.lift, FamilySpecialization.low_toCl, r₀.2.1.unr w hw g hg, hγ.2 w hw.1 g hg]
  · simp [FamilySpecialization.tw, FamilySpecialization.d_psi (ψ n) hd, FamilySpecialization.lift, FamilySpecialization.low_toCl, r₀.2.2 g]
  have rep_eq : (FamilySpecialization.tw (FamilySpecialization.lift r₀.1 le₁) γ hγX hu (ψ n)).rep x = ((ρ.map PowerSeries.C).twist (pw .X γ')).map (e n) := by
    rw [hmap, FamilySpecialization.rep_tw x _ γ hγX hu (ψ n) hd, FamilySpecialization.rep_lift]
    congr 1; ext g; rw [powerCharacter_apply m]
    exact univ_power (ψ n) (hψ n) _
  show MC.xi f₀ ((FamilySpecialization.tw (FamilySpecialization.lift r₀.1 le₁) γ hγX hu (ψ n)).rep x) T c' ≠ 0
  rw [rep_eq, key]
  exact mul_ne_zero (w.isUnit.map f₀).ne_zero hn


variable (t j) in
theorem exists_nonzero_of (h : Good X S x) (k : IsHalf x f c) (fld : IsField A)
    (irr : Submodule.span A (Set.range (x.map (f.comp (algebraMap R _)))) = ⊤)
    (hU : ∀ {Q : F.Lev}, IsFixedField F.G → (∀ w ∈ X, w.IsFixed) → X ≤ S → Q ≤ S →
      ∀ᶠ T in mods X S Q, Nonempty (TameUnramifiedRetraction 𝒯 X S T))
    (hRep : ∀ {T : F.Lev} (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hHere : ∀ {T : F.Lev} (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ PowerSeries.C))
    (hAway : ∀ {T : F.Lev} (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hPos : ∀ {S : F.Lev}, Small S x → ∀ v : B.PrimesAboveP F.K,
      AtEdge (𝕆.of R) (atInf x v) ∧ IsPos t (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v)) :
    ∀ᶠ T in mods X S S, S.DeepLE T ∧ ∃ r : TameUnramifiedRetraction 𝒯 X S T, r.1.xi t j x f c ≠ 0 := by
  intro S' dS'
  obtain ⟨T₁, d₁, v₁, a₁⟩ := hU h.fld h.fixed h.le le_rfl S' dS'
  obtain ⟨r₀⟩ := a₁ T₁ .refl
  have inp : Inputs t j x f c r₀.1 :=
    ⟨RepIn.rep_isRep hRep h d₁.le r₀.1, RepIn.rep_tames h d₁.le, RepIn.rep_irr fld irr r₀.1,
      RepIn.rep_isReg fld h k hHere hAway r₀.1, RepIn.rep_aux fld h r₀.1, RepIn.rep_cond t j fld h k hHere hAway hPos r₀.1⟩
  obtain ⟨T₀, v₀, H⟩ := exists_visible_extension_xi_ne_zero t j h k fld d₁ r₀ inp
  exact ⟨T₀, deep_trans d₁ (deepLE_of_isVisibleExtension v₀), v₁.trans v₀, fun T vT => ⟨deep_trans d₁ (deepLE_of_isVisibleExtension (v₀.trans vT)), H T vT⟩⟩

end

end ArtinAllFieldsProofs.RetractionZeroLocus
