import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Descent.FineTwists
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

instance isCNL_iwasawaAlgebraRetraction : IsCNL (𝕀 R 𝒯.G) := {}

namespace RepIn

theorem isLocalHom_powerSeries_C : IsLocalHom (PowerSeries.C (R := R)) :=
  ⟨fun a h => by simpa using (h.map PowerSeries.constantCoeff)⟩

theorem inc_alg' : (inc R 𝒯.G).comp (algebraMap R⟦X⟧ (𝕀 R 𝒯.G)) =
    (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G)).comp (𝕆.of R) := by
  ext a
  simp only [RingHom.comp_apply, inc]
  rw [Iwasawa.mapCoeff_algebraMap]

theorem inc_alg : ((inc R 𝒯.G).comp (algebraMap R⟦X⟧ (𝕀 R 𝒯.G))).comp (algebraMap R R⟦X⟧) =
    algebraMap R (Iwasawa (𝕆 R) 𝒯.G) := by
  rw [inc_alg', IsScalarTower.algebraMap_eq R (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G)]
  rfl

theorem atU_eq_comp_inc_comp_mapCoeff (f : Iwasawa (𝕆 R) 𝒯.G →+* A) :
    atU f = (f.comp (inc R 𝒯.G)).comp (Iwasawa.mapCoeff 𝒯.G (PowerSeries.C (R := R))) := by
  ext y
  simp only [atU, RingHom.comp_apply, inc, Iwasawa.mapCoeff_mapCoeff]
  rfl

theorem map_padicIntHom {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] [PComplete p Λ] [PComplete p Λ'] (φ : Λ →+* Λ') (z : ℤ_[p]) :
    φ (padicIntHom p Λ z) = padicIntHom p Λ' z := by
  rw [← ArtinAllFields.padicIntHom_unique (φ.comp (padicIntHom p Λ))]
  rfl

theorem form_map_id {G ι : Type} (d : Form G ι A) : d.map (RingHom.id A) = d :=
  Finsupp.mapRange_id d

theorem regular_map {G ι Λ Λ' : Type} [Group G] [Fintype ι] [DecidableEq ι] [CommRing Λ] [CommRing Λ'] {f' : Λ' →+* A}
    (φ : Λ →+* Λ') {r : MatRep G ι Λ} {ε : G → Λ} {ε' : G → Λ'} (h : Regular (f'.comp φ) r ε)
    (e : ∀ g, f' (ε' g) = f' (φ (ε g))) : Regular f' (r.map φ) ε' := by
  have m : ∀ g, (r g).map ⇑(f'.comp φ) = ((r.map φ) g).map ⇑f' := fun g => by ext a b; rfl
  refine ⟨fun v hv => h.zero v fun g i => ?_, fun v hv => h.two v fun g i => ?_⟩
  · rw [m g]; exact hv g i
  · rw [m g, RingHom.comp_apply, ← e g]; exact hv g i

theorem span_twist {k G ι : Type} [Field k] [Fintype ι] [DecidableEq ι] (ρ₁ ρ₂ : G → Matrix ι ι k) (s : G → k)
    (hs : ∀ g, s g ≠ 0) (e : ∀ g, ρ₁ g = s g • ρ₂ g) :
    Submodule.span k (Set.range ρ₁) = Submodule.span k (Set.range ρ₂) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    rw [e g]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    have : ρ₂ g = (s g)⁻¹ • ρ₁ g := by rw [e g, smul_smul, inv_mul_cancel₀ (hs g), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

theorem small_mono (h : Small S x) (l : S ≤ T) : Small T x :=
  ⟨h.isRep.mono l, h.one, h.tame.mono (Set.sdiff_subset_sdiff_left l)⟩

end RepIn

namespace RepIn

theorem unit_det (s : Multiplicative ℤ_[p]) (hs : s ≠ 1) (c : ℤ_[p]) (M : Matrix ν ν R)
    (hM : ∀ i k, (M - 1) i k ∈ maximalIdeal R) :
    IsUnit (𝕆.of R ((((onePow R s).1 • M.map PowerSeries.C) - PowerSeries.C (padicIntHom p R c) • (1 : Matrix ν ν R⟦X⟧)).det)) := by
  rw [𝕆.isUnit_of, RingHom.map_det]
  set ψ := (onePow R s).1.map (residue R)
  have hres : ∀ i k, residue R (M i k) = (1 : Matrix ν ν (ResidueField R)) i k := by
    intro i k
    have := (residue_eq_zero_iff _).2 (hM i k)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have e : (PowerSeries.map (residue R)).mapMatrix
      (((onePow R s).1 • M.map PowerSeries.C) - PowerSeries.C (padicIntHom p R c) • (1 : Matrix ν ν R⟦X⟧)) =
      (ψ - PowerSeries.C (residue R (padicIntHom p R c))) • (1 : Matrix ν ν (ResidueField R)⟦X⟧) := by
    ext i k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_sub, map_mul, PowerSeries.map_C, ψ]
    rw [hres i k]
    by_cases h : i = k
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  rw [e, Matrix.det_smul, Matrix.det_one, mul_one]
  refine pow_ne_zero _ (sub_ne_zero.2 fun h => ?_)
  have c1 : PowerSeries.constantCoeff ψ = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ArtinAllFields.EF.MC.Annihilation.const_onePow, map_one]
  have h1 : ψ = 1 := by
    have := congrArg PowerSeries.constantCoeff h
    rw [c1, PowerSeries.constantCoeff_C] at this
    rw [h, ← this, map_one]
  have ne : s.toAdd ≠ 0 := fun e => hs (by simpa using congrArg Multiplicative.ofAdd e)
  exact ArtinAllFields.EF.MC.Annihilation.onePow_ne_one (residue R) ne (by simpa [ψ] using h1)

end RepIn

namespace RepIn

theorem rep_tames (h : Good X S x) (l : S ≤ T) : (tames T).Nonempty :=
  (small_mono h.toSmall l).tame

theorem rep_isRep (hRep : ∀ {T : F.Lev} (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (h : Good X S x) (l : S ≤ T) (r : Retr 𝒯 X T) : (r.rep x).IsRep (𝕀 R 𝒯.G) T.set :=
  hRep r (small_mono h.toSmall l)

theorem rep_apply (r : Retr 𝒯 X T) (g : F.G) :
    (r.rep x) g = ((Iwasawa.univChar R⟦X⟧ 𝒯.G (r.φ (T.toCl g)) : (𝕀 R 𝒯.G)ˣ) : 𝕀 R 𝒯.G) •
      (algebraMap R⟦X⟧ (𝕀 R 𝒯.G)).mapMatrix
        ((onePow R (unitLog₂ (F.ε g) / 𝒯.d (r.φ (T.toCl g)))).1 • (x g).map PowerSeries.C) := by
  ext i k
  simp [Retr.rep, MatRep.twist, MatRep.base, Matrix.smul_apply]

theorem inc_alg_apply (a : R) :
    f.comp (inc R 𝒯.G) (algebraMap R⟦X⟧ (𝕀 R 𝒯.G) (PowerSeries.C a)) = f (algebraMap R (Iwasawa (𝕆 R) 𝒯.G) a) := by
  rw [← inc_alg]; rfl

theorem rep_irr (fld : IsField A) (irr : Submodule.span A (Set.range (x.map (f.comp (algebraMap R _)))) = ⊤)
    (r : Retr 𝒯 X T) : Submodule.span A (Set.range ((r.rep x).map (f.comp (inc R 𝒯.G)))) = ⊤ := by
  let _ := fld.toField
  let f₀ := f.comp (inc R 𝒯.G)
  let s : F.G → A := fun g => f₀ ((Iwasawa.univChar R⟦X⟧ 𝒯.G (r.φ (T.toCl g)) : (𝕀 R 𝒯.G)ˣ) : 𝕀 R 𝒯.G) *
    f₀ (algebraMap R⟦X⟧ (𝕀 R 𝒯.G) (onePow R (unitLog₂ (F.ε g) / 𝒯.d (r.φ (T.toCl g)))).1)
  have hs : ∀ g, s g ≠ 0 := fun g => by
    refine mul_ne_zero ((Units.isUnit _).map f₀).ne_zero ?_
    exact (((Units.isUnit _).map (algebraMap R⟦X⟧ (𝕀 R 𝒯.G))).map f₀).ne_zero
  have e : ∀ g, ((r.rep x).map f₀) g = s g • (x.map (f.comp (algebraMap R _))) g := fun g => by
    ext i k
    change f₀ ((r.rep x) g i k) = s g * (f.comp (algebraMap R _)) (x g i k)
    rw [rep_apply]
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    rw [show f₀ (algebraMap R⟦X⟧ (𝕀 R 𝒯.G) (PowerSeries.C (x g i k))) = f (algebraMap R _ (x g i k)) from inc_alg_apply _]
    simp only [s, RingHom.comp_apply, mul_assoc]
  rw [span_twist (fun g => ((r.rep x).map f₀) g) (fun g => (x.map (f.comp (algebraMap R _))) g) s hs e]
  exact irr

end RepIn

namespace RepIn

theorem nonunits_field (fld : IsField A) {a : A} : a ∈ nonunits A ↔ a = 0 := by
  let _ := fld.toField
  rw [mem_nonunits_iff, isUnit_iff_ne_zero, not_not]

theorem det_ne (fld : IsField A) (s : Multiplicative ℤ_[p]) (hs : s ≠ 1) (c₀ : ℤ_[p]) (M : Matrix ν ν R)
    (hM : ∀ i k, (M - 1) i k ∈ maximalIdeal R) :
    ((f.comp (inc R 𝒯.G)).mapMatrix ((algebraMap R⟦X⟧ (𝕀 R 𝒯.G)).mapMatrix
      ((onePow R s).1 • M.map PowerSeries.C - PowerSeries.C (padicIntHom p R c₀) • (1 : Matrix ν ν R⟦X⟧)))).det ≠ 0 := by
  let _ := fld.toField
  rw [← RingHom.map_det, ← RingHom.map_det]
  have e : ∀ y : R⟦X⟧, (f.comp (inc R 𝒯.G)) (algebraMap R⟦X⟧ (𝕀 R 𝒯.G) y) =
      f (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) (𝕆.of R y)) := fun y => by
    have := RingHom.congr_fun (inc_alg' (R := R) (𝒯 := 𝒯)) y
    simp only [RingHom.comp_apply] at this ⊢
    rw [this]
  rw [e]
  exact (((unit_det s hs c₀ M hM).map _).map f).ne_zero

theorem away_sub (v : B.PrimesAboveP F.K) (g : v.K.fixingSubgroup) (c₀ : ℤ_[p]) :
    (((atInf x v).base (𝕀 R 𝒯.G)) g).map (f.comp (inc R 𝒯.G)) - (f.comp (inc R 𝒯.G)) (padicIntHom p (𝕀 R 𝒯.G) c₀) • 1 =
    (f.comp (inc R 𝒯.G)).mapMatrix ((algebraMap R⟦X⟧ (𝕀 R 𝒯.G)).mapMatrix
      ((onePow R (unitLog₂ (fixingCyclotomicCharacter g))).1 • (cpt x v g).map PowerSeries.C - PowerSeries.C (padicIntHom p R c₀) • (1 : Matrix ν ν R⟦X⟧))) := by
  rw [← map_padicIntHom (algebraMap R⟦X⟧ (𝕀 R 𝒯.G)) c₀, ← map_padicIntHom (PowerSeries.C (R := R)) c₀]
  ext i k
  by_cases hik : i = k
  · subst hik; simp [atInf, MatRep.twist, MatRep.base, Matrix.smul_apply, PowerSeries.algebraMap_eq]
  · simp [atInf, MatRep.twist, MatRep.base, Matrix.smul_apply, Matrix.one_apply_ne hik, PowerSeries.algebraMap_eq]

end RepIn

namespace RepIn

theorem reg_away (fld : IsField A) (h : Small S x) (v : B.PrimesAboveP F.K) :
    Regular (f.comp (inc R 𝒯.G)) ((atInf x v).base (𝕀 R 𝒯.G)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g) := by
  let _ := fld.toField
  obtain ⟨w, -, hw⟩ := Det.exists_weil (B := B) (F := F) v
  have hM : ∀ i k, ((cpt x v (weilToGalois w)) - 1) i k ∈ maximalIdeal R := fun i k => h.one _ i k
  refine ⟨fun y hy i => ?_, fun y hy i => ?_⟩
  · have e0 : ((((atInf x v).base (𝕀 R 𝒯.G)) (weilToGalois w)).map (f.comp (inc R 𝒯.G)) -
        (f.comp (inc R 𝒯.G)) (padicIntHom p (𝕀 R 𝒯.G) 1) • 1) *ᵥ y = 0 := by
      rw [map_one, map_one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec]
      exact funext fun i' => (nonunits_field fld).1 (hy _ i')
    rw [away_sub] at e0
    rw [Matrix.eq_zero_of_mulVec_eq_zero (det_ne fld _ hw 1 _ hM) e0]
    exact (nonunits_field fld).2 rfl
  · have e0 : y ᵥ* ((((atInf x v).base (𝕀 R 𝒯.G)) (weilToGalois w)).map (f.comp (inc R 𝒯.G)) -
        (f.comp (inc R 𝒯.G)) (padicIntHom p (𝕀 R 𝒯.G) (fixingCyclotomicCharacter (weilToGalois w) : ℤ_[p])) • 1) = 0 := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one]
      exact funext fun i' => (nonunits_field fld).1 (hy _ i')
    rw [away_sub] at e0
    rw [Matrix.eq_zero_of_vecMul_eq_zero (det_ne fld _ hw _ _ hM) e0]
    exact (nonunits_field fld).2 rfl

end RepIn

namespace RepIn

variable (t j) in
theorem rep_cond (fld : IsField A) (h : Good X S x) (k : IsHalf x f c)
    (hHere : ∀ {T : F.Lev} (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ PowerSeries.C))
    (hAway : ∀ {T : F.Lev} (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hPos : ∀ {S : F.Lev}, Small S x → ∀ v : B.PrimesAboveP F.K,
      AtEdge (𝕆.of R) (atInf x v) ∧ IsPos t (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (r : Retr 𝒯 X T) (v : B.PrimesAboveP F.K) :
    IsCond (f.comp (inc R 𝒯.G)) (cpt (r.rep x) v)
      (Function.update ((Companions₂.away t j x).map (f.comp (algebraMap _ _))) u c v) := by
  let _ := fld.toField
  have : IsCNL A := {}
  have : IsCNL R⟦X⟧ := {}
  have := isLocalHom_powerSeries_C (R := R)
  by_cases hv : v = u
  · subst hv
    rw [Function.update_self, hHere r]
    have := CohomologyPosition.Fn.cond_map (Iwasawa.mapCoeff 𝒯.G (PowerSeries.C (R := R))) (RingHom.id A) (f := atU f)
      (f' := f.comp (inc R 𝒯.G)) (by rw [RingHom.id_comp, atU_eq_comp_inc_comp_mapCoeff]) k.cond
    simpa only [form_map_id] using this
  · rw [Function.update_of_ne hv, hAway r hv]
    exact CohomologyPosition.Fn.cond_map (algebraMap R⟦X⟧ (𝕀 R 𝒯.G)) (f.comp (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G))) (f := 𝕆.of R)
      (f' := f.comp (inc R 𝒯.G)) (by rw [RingHom.comp_assoc, RingHom.comp_assoc, inc_alg']) (hPos h.toSmall v).2.toIsCond

theorem rep_isReg (fld : IsField A) (h : Good X S x) (k : IsHalf x f c)
    (hHere : ∀ {T : F.Lev} (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ PowerSeries.C))
    (hAway : ∀ {T : F.Lev} (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (r : Retr 𝒯 X T) : IsReg B (f.comp (inc R 𝒯.G)) (r.rep x) := by
  intro v
  by_cases hv : v = u
  · subst hv
    rw [hHere r]
    refine regular_map (Iwasawa.mapCoeff 𝒯.G (PowerSeries.C (R := R))) (ε := fun g => padicIntHom p (Iwasawa R 𝒯.G) (fixingCyclotomicCharacter g)) ?_
      fun g => congrArg _ (map_padicIntHom _ _).symm
    rw [← atU_eq_comp_inc_comp_mapCoeff]
    exact k.reg
  · rw [hAway r hv]
    exact reg_away fld h.toSmall v

end RepIn

namespace RepIn

theorem not_mem_prime {w : Place p} (hw : w ∉ pPlaces p) : w ∉ Place.prime F.G (B.place u.emb) := by
  rintro ⟨g, -, rfl⟩
  exact hw (Place.smul_mem_pPlaces.2 (B.place_mem _))

theorem rep_aux (fld : IsField A) (h : Good X S x) (r : Retr 𝒯 X T) :
    ∀ w ∈ tames X, localInv ((r.rep x).map (f.comp (inc R 𝒯.G))).lin w = ⊥ := by
  let _ := fld.toField
  intro w hw
  obtain ⟨g, hgD, hgK, q, hq, hgq⟩ := Crys.Desc.exists_eps F.K (h.fixed w hw.1) hw.2
  let g' : F.G := ⟨g, hgK⟩
  have triv : r.φ (T.toCl g') = 1 := r.away.triv w ⟨hw.1, not_mem_prime hw.2⟩ g' hgD
  have hs : unitLog₂ (F.ε g') ≠ 1 := fun e => by
    have e1 := congrArg (fun a : ℤ_[p]ˣ => (a : ℤ_[p])) (Det.eps_eq_one_of_ulog_eq_one e)
    simp only [Fld.ε, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, Units.val_one] at e1
    have e2 : ((eps p g : ℤ_[p]ˣ) : ℤ_[p]) = 1 := e1
    rw [e2, one_mul] at hgq
    have : (q : ℤ_[p]) = 1 := hgq
    exact absurd (by exact_mod_cast this : q = 1) (by omega)
  have hM : ∀ i k, ((x g') - 1) i k ∈ maximalIdeal R := fun i k => h.one _ i k
  have e0 : ((r.rep x) g').map (f.comp (inc R 𝒯.G)) - (f.comp (inc R 𝒯.G)) (padicIntHom p (𝕀 R 𝒯.G) 1) • 1 =
      (f.comp (inc R 𝒯.G)).mapMatrix ((algebraMap R⟦X⟧ (𝕀 R 𝒯.G)).mapMatrix
        ((onePow R (unitLog₂ (F.ε g'))).1 • (x g').map PowerSeries.C - PowerSeries.C (padicIntHom p R 1) • (1 : Matrix ν ν R⟦X⟧))) := by
    rw [rep_apply, triv, map_one, Units.val_one, one_smul, map_one, div_one]
    rw [← map_padicIntHom (algebraMap R⟦X⟧ (𝕀 R 𝒯.G)) 1, ← map_padicIntHom (PowerSeries.C (R := R)) 1]
    ext i k
    by_cases hik : i = k
    · subst hik; simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, Matrix.one_apply_ne hik]
  refine eq_bot_iff.2 fun y hy => ?_
  have fix : ((r.rep x) g').map (f.comp (inc R 𝒯.G)) *ᵥ y = y := by
    have := hy g' hgD
    simpa using this
  have e1 : (((r.rep x) g').map (f.comp (inc R 𝒯.G)) - (f.comp (inc R 𝒯.G)) (padicIntHom p (𝕀 R 𝒯.G) 1) • 1) *ᵥ y = 0 := by
    rw [map_one, map_one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, fix, sub_self]
  rw [e0] at e1
  exact (Submodule.mem_bot A).2 (Matrix.eq_zero_of_mulVec_eq_zero (det_ne fld _ hs 1 _ hM) e1)

end RepIn

end ArtinAllFieldsProofs.RetractionZeroLocus
