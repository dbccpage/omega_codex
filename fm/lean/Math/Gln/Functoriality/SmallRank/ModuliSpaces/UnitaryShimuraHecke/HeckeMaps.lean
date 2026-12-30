import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfEtale
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.FactorOfGeometricPoints
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels.HeckeMaps
open AbS
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

theorem locallyQuasiFinite_of_etale₄ {X Y : SmallScheme₄} (f : X ⟶ Y) [h : Etale f] : LocallyQuasiFinite f := by
  rw [HasRingHomProperty.eq_affineLocally @Etale] at h
  rw [HasRingHomProperty.eq_affineLocally @LocallyQuasiFinite]
  refine affineLocally_le ?_ f h
  intro R S _ _ φ hφ
  algebraize [φ]
  exact (inferInstance : Algebra.QuasiFinite R S)

theorem discriminant_ne_zero₄ (D : Dat k) : D.dis ≠ 0 := by
  unfold Dat.dis Dat.a'; exact sub_ne_zero.mpr D.a_ne

theorem isUnit_comp_discriminant (hs₀ : Function.Injective s₀) {Ω : Type} [Field Ω] (s : K →+* Ω) :
    IsUnit ((s.comp s₀) D.dis) := by
  refine isUnit_iff_ne_zero.mpr fun h => discriminant_ne_zero₄ D ?_
  exact (s.injective.comp hs₀) (by simpa using h)

theorem mono_c {i : Lev D} (S : Sh i s₀) : Mono S.c := by
  have := S.cl; infer_instance

theorem ovr {i : Lev D} (S : Sh i s₀) {Ω : Type} [Field Ω] (s : K →+* Ω) (u : NaiveModuliObject₂ i Ω) (x : Sp Ω ⟶ S.X)
    (h : x ≫ S.c = S.pt s u) : x ≫ S.f = spm s := by
  show x ≫ S.c ≫ S.π = _
  rw [← Category.assoc, h, S.pt_over]

theorem pts {i : Lev D} (S : Sh i s₀) (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (x : Sp Ω ⟶ S.X) (hx : x ≫ S.f = spm s) :
    ∃ (u : NaiveModuliObject₂ i Ω) (p : InfiniteLevelPoint₂ D (s.comp s₀)), S.pt s u = x ≫ S.c ∧ IsImageAtLevel₂ i p u := by
  obtain ⟨u, hu⟩ := S.pt_surj s (x ≫ S.c) (by rw [Category.assoc]; exact hx)
  have had : u.Adm (s.comp s₀) := (S.adm s u s.injective).1 ⟨x, hu.symm⟩
  obtain ⟨p, hp⟩ := ((lc k D Ω (s.comp s₀) i (isUnit_comp_discriminant hs₀ s)).1 u).1 had
  exact ⟨u, p, hu, hp⟩

theorem lift {i : Lev D} (S : Sh i s₀) (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry) {Ω : Type}
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (p : InfiniteLevelPoint₂ D (s.comp s₀)) :
    ∃ (u : NaiveModuliObject₂ i Ω) (x : Sp Ω ⟶ S.X), IsImageAtLevel₂ i p u ∧ x ≫ S.c = S.pt s u := by
  obtain ⟨u, hu⟩ := en k D Ω (s.comp s₀) i p
  have had := ((lc k D Ω (s.comp s₀) i (isUnit_comp_discriminant hs₀ s)).1 u).2 ⟨p, hu⟩
  obtain ⟨x, hx⟩ := (S.adm s u s.injective).2 had
  exact ⟨u, x, hu, hx⟩

theorem comp {i j l : Lev D} {S₁ : Sh i s₀} {S₂ : Sh j s₀} {S₃ : Sh l s₀} (hs₀ : Function.Injective s₀)
    (en : Entry) (ac : Act) (rc : RelCalc) {δ δ' : D.G} {a : S₁.X ⟶ S₂.X} {b : S₂.X ⟶ S₃.X}
    (ha : IsHeckeMap₂ S₁ S₂ δ a) (hb : IsHeckeMap₂ S₂ S₃ δ' b) : IsHeckeMap₂ S₁ S₃ (δ * δ') (a ≫ b) := by
  refine ⟨by rw [Category.assoc, hb.1, ha.1], ?_⟩
  intro Ω _ _ _ s p q u w x hr hu hw hx
  obtain ⟨p', hp'⟩ := ac k D Ω (s.comp s₀) p δ (isUnit_comp_discriminant hs₀ s)
  obtain ⟨u', hu'⟩ := en k D Ω (s.comp s₀) j p'
  have h1 := ha.2 Ω s p p' u u' x hp' hu hu' hx
  have r := rc k D Ω (s.comp s₀)
  have h2 : Rel δ' p' q := by
    have := r.2.1 _ _ _ _ _ (r.2.2.1 _ _ _ hp') hr
    rwa [inv_mul_cancel_left] at this
  have := hb.2 Ω s p' q u' w (x ≫ a) h2 hu' hw (by rw [Category.assoc]; exact h1)
  simpa only [Category.assoc] using this

theorem uniq {i j : Lev D} {S : Sh i s₀} {S' : Sh j s₀} (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus)
    (en : Entry) (ac : Act) (gl : Glue) (hP : IsProper S.f) (hP' : IsProper S'.f) {δ : D.G}
    {a a' : S.X ⟶ S'.X} (ha : IsHeckeMap₂ S S' δ a) (ha' : IsHeckeMap₂ S S' δ a') : a = a' := by
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := S.red
  refine (gl K Ω (algebraMap K Ω) S.X S'.X S.f S'.f).1 inferInstance a a' ha.1 ha'.1 fun x hx => ?_
  obtain ⟨u, p, hu, hp⟩ := pts S hs₀ lc (algebraMap K Ω) x hx
  obtain ⟨p', hp'⟩ := ac k D Ω _ p δ (isUnit_comp_discriminant hs₀ _)
  obtain ⟨u', hu'⟩ := en k D Ω _ j p'
  have := mono_c S'
  have e1 := ha.2 Ω _ p p' u u' x hp' hp hu' hu.symm
  have e2 := ha'.2 Ω _ p p' u u' x hp' hp hu' hu.symm
  rw [← cancel_mono S'.c]
  simp only [Category.assoc]
  rw [e1, e2]
end HeckeMaps
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
def HeckeMaps.Desc : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω] (σ : K →+* Ω)
  (X' X Y : SmallScheme₄) (f' : X' ⟶ Sp K) (f : X ⟶ Sp K) (fY : Y ⟶ Sp K) (π : X' ⟶ X) (b : X' ⟶ Y)
  [LocallyOfFiniteType f] [LocallyOfFiniteType fY] [IsReduced X'] [IsFinite π] [Etale π] [Surjective π],
  π ≫ f = f' → b ≫ fY = f' → IsSeparated fY →
  (∀ x₁ x₂ : Sp Ω ⟶ X', x₁ ≫ f' = spm σ → x₁ ≫ π = x₂ ≫ π → x₁ ≫ b = x₂ ≫ b) → ∃ a : X ⟶ Y, π ≫ a = b
namespace HeckeMaps
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

theorem locallyOfFiniteType_of_comp_eq {X Y : SmallScheme₄} {fX : X ⟶ Sp K} {fY : Y ⟶ Sp K} (a : X ⟶ Y) (h : a ≫ fY = fX)
    [LocallyOfFiniteType fX] : LocallyOfFiniteType a := by
  have : LocallyOfFiniteType (a ≫ fY) := by rw [h]; infer_instance
  exact locallyOfFiniteType_of_comp a fY

theorem isProper_of_comp_eq₂ {X Y : SmallScheme₄} {fX : X ⟶ Sp K} {fY : Y ⟶ Sp K} (a : X ⟶ Y) (h : a ≫ fY = fX)
    [IsProper fX] [IsSeparated fY] : IsProper a := by
  have : IsProper (a ≫ fY) := by rw [h]; infer_instance
  exact IsProper.of_comp a fY

theorem noeth {Y : SmallScheme₄} (fY : Y ⟶ Sp K) [LocallyOfFiniteType fY] : IsLocallyNoetherian Y :=
  LocallyOfFiniteType.isLocallyNoetherian fY

theorem ok (hs₀ : Function.Injective s₀) (l : Lev D) : l.Ok s₀ :=
  ⟨isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by have := l.hn; omega)),
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by have := l.ht; omega)),
    isUnit_iff_ne_zero.mpr fun h => discriminant_ne_zero₄ D (hs₀ (by simpa using h))⟩

theorem nonempty_shimuraModel (se : ShEx) (hs₀ : Function.Injective s₀) (l : Lev D) : Nonempty (Sh l s₀) :=
  (se k D l K s₀ hs₀ (ok hs₀ l)).1

theorem exist (hs₀ : Function.Injective s₀) (hP : ∀ (i : Lev D) (S : Sh i s₀), IsProper S.f)
    (ef : EtFor) (hf : HeckeFull) (rc : RelCalc) (ac : Act) (en : Entry) (lc : LevelStructureCalculus)
    (se : ShEx) (ds : Desc) {i j : Lev D} {δ : D.G} (S : Sh i s₀) (S' : Sh j s₀)
    (hK : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) : ∃ a, IsHeckeMap₂ S S' δ a := by
  obtain ⟨M₀, hM₀, hM⟩ := hf k D i j δ
  obtain ⟨S₁⟩ := nonempty_shimuraModel se hs₀ (i.full M₀ hM₀)
  obtain ⟨b, hb⟩ := hM M₀ hM₀ dvd_rfl K s₀ S₁ S' hs₀ (hP j S')
  obtain ⟨π, hπ, hfin, het, hsur⟩ := ef k D i M₀ hM₀ K s₀ S₁ S hs₀
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := hP i S; have := hP j S'; have := hP _ S₁; have := S₁.red
  have hc' := mono_c S'; have hc := mono_c S
  have r := rc k D Ω ((algebraMap K Ω).comp s₀)
  obtain ⟨a, ha⟩ := ds K Ω (algebraMap K Ω) S₁.X S.X S'.X S₁.f S.f S'.f π b hπ.1 hb.1 inferInstance
    (fun x₁ x₂ hx₁ h12 => by
      have hx₂ : x₂ ≫ S₁.f = spm (algebraMap K Ω) := by
        rw [← hπ.1, ← Category.assoc, ← h12, Category.assoc, hπ.1, hx₁]
      obtain ⟨u₁, p₁, hu₁, hp₁⟩ := pts S₁ hs₀ lc _ x₁ hx₁
      obtain ⟨u₂, p₂, hu₂, hp₂⟩ := pts S₁ hs₀ lc _ x₂ hx₂
      obtain ⟨v₁, hv₁⟩ := en k D Ω _ i p₁
      obtain ⟨v₂, hv₂⟩ := en k D Ω _ i p₂
      have e₁ := hπ.2 Ω _ p₁ p₁ u₁ v₁ x₁ (r.1 p₁) hp₁ hv₁ hu₁.symm
      have e₂ := hπ.2 Ω _ p₂ p₂ u₂ v₂ x₂ (r.1 p₂) hp₂ hv₂ hu₂.symm
      have e : S.pt (algebraMap K Ω) v₁ = S.pt (algebraMap K Ω) v₂ := by
        rw [← e₁, ← e₂, ← Category.assoc, h12, Category.assoc]
      obtain ⟨c, hc, hr⟩ :=
        ((lc k D Ω _ i (isUnit_comp_discriminant hs₀ _)).2.2 p₁ p₂ v₁ v₂ hv₁ hv₂).1 ((S.pt_iff (algebraMap K Ω) v₁ v₂).1 e)
      obtain ⟨q₁, hq₁⟩ := ac k D Ω _ p₁ δ (isUnit_comp_discriminant hs₀ _)
      obtain ⟨q₂, hq₂⟩ := ac k D Ω _ p₂ δ (isUnit_comp_discriminant hs₀ _)
      obtain ⟨w₁, hw₁⟩ := en k D Ω _ j q₁
      obtain ⟨w₂, hw₂⟩ := en k D Ω _ j q₂
      have hr' : Rel (δ⁻¹ * c * δ) q₁ q₂ :=
        r.2.1 _ _ _ _ _ (r.2.1 _ _ _ _ _ (r.2.2.1 _ _ _ hq₁) hr) hq₂
      have hw := (S'.pt_iff (algebraMap K Ω) w₁ w₂).2
        (((lc k D Ω _ j (isUnit_comp_discriminant hs₀ _)).2.2 q₁ q₂ w₁ w₂ hw₁ hw₂).2 ⟨_, hK c hc, hr'⟩)
      have f₁ := hb.2 Ω _ p₁ q₁ u₁ w₁ x₁ hq₁ hp₁ hw₁ hu₁.symm
      have f₂ := hb.2 Ω _ p₂ q₂ u₂ w₂ x₂ hq₂ hp₂ hw₂ hu₂.symm
      rw [← cancel_mono S'.c, Category.assoc, Category.assoc, f₁, f₂, hw])
  have : Epi π := Flat.epi_of_flat_of_surjective π
  refine ⟨a, ?_, ?_⟩
  · rw [← cancel_epi π, ← Category.assoc, ha, hb.1, hπ.1]
  · intro Ω' _ _ _ s p p' u u' x hr hu hu' hx
    obtain ⟨u₁, x₁, hu₁, hx₁⟩ := lift S₁ hs₀ lc en s p
    have r' := rc k D Ω' (s.comp s₀)
    have e := hπ.2 Ω' s p p u₁ u x₁ (r'.1 p) hu₁ hu hx₁
    have ex : x₁ ≫ π = x := by rw [← cancel_mono S.c, Category.assoc, e, hx]
    rw [← ex, Category.assoc, ← Category.assoc π, ha]
    have := hb.2 Ω' s p p' u₁ u' x₁ hr hu₁ hu' hx₁
    simpa only [Category.assoc] using this
end HeckeMaps
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels

theorem HeckeMaps.HeckeMap_of (ef : EtFor) (hf : HeckeFull) (et : EtTrick) (gl : Glue) (rc : RelCalc) (ac : Act)
    (en : Entry) (lc : LevelStructureCalculus) (se : ShEx) (ds : HeckeMaps.Desc) : HeckeMap := by
  intro k _ _ D K _ _ s₀ hs₀ hP i j δ S S' hK
  obtain ⟨a, ha⟩ := HeckeMaps.exist hs₀ hP ef hf rc ac en lc se ds S S' hK
  have hu : ∀ {l l' : Lev D} {T : Sh l s₀} {T' : Sh l' s₀} {ε : D.G} {x y : T.X ⟶ T'.X},
      IsHeckeMap₂ T T' ε x → IsHeckeMap₂ T T' ε y → x = y :=
    fun hx hy => HeckeMaps.uniq hs₀ lc en ac gl (hP _ _) (hP _ _) hx hy
  obtain ⟨M₂, hM₂, h₂⟩ := hf k D j i δ⁻¹
  obtain ⟨S₂⟩ := HeckeMaps.nonempty_shimuraModel se hs₀ (j.full M₂ hM₂)
  obtain ⟨β, hβ⟩ := h₂ M₂ hM₂ dvd_rfl K s₀ S₂ S hs₀ (hP i S)
  obtain ⟨f₂, hf₂, -, hf₂e, hf₂s⟩ := ef k D j M₂ hM₂ K s₀ S₂ S' hs₀
  have e₂ : β ≫ a = f₂ :=
    hu (by have := HeckeMaps.comp hs₀ en ac rc hβ ha; rwa [inv_mul_cancel] at this) hf₂
  obtain ⟨M₃, hM₃, h₃⟩ := hf k D i (j.full M₂ hM₂) δ
  obtain ⟨S₃⟩ := HeckeMaps.nonempty_shimuraModel se hs₀ (i.full M₃ hM₃)
  obtain ⟨α, hα⟩ := h₃ M₃ hM₃ dvd_rfl K s₀ S₃ S₂ hs₀ (hP _ S₂)
  obtain ⟨f₃, hf₃, -, hf₃e, hf₃s⟩ := ef k D i M₃ hM₃ K s₀ S₃ S hs₀
  have e₃ : α ≫ β = f₃ :=
    hu (by have := HeckeMaps.comp hs₀ en ac rc hα hβ; rwa [mul_inv_cancel] at this) hf₃
  obtain ⟨M₄, hM₄, h₄⟩ := hf k D (j.full M₂ hM₂) (i.full M₃ hM₃) δ⁻¹
  obtain ⟨S₄⟩ := HeckeMaps.nonempty_shimuraModel se hs₀ ((j.full M₂ hM₂).full M₄ hM₄)
  obtain ⟨α', hα'⟩ := h₄ M₄ hM₄ dvd_rfl K s₀ S₄ S₃ hs₀ (hP _ S₃)
  obtain ⟨f₄, hf₄, -, -, hf₄s⟩ := ef k D (j.full M₂ hM₂) M₄ hM₄ K s₀ S₄ S₂ hs₀
  have e₄ : α' ≫ α = f₄ :=
    hu (by have := HeckeMaps.comp hs₀ en ac rc hα' hα; rwa [inv_mul_cancel] at this) hf₄
  have sa : Surjective a := by
    have : Surjective (β ≫ a) := by rw [e₂]; exact hf₂s
    exact Surjective.of_comp β a
  have sb : Surjective β := by
    have : Surjective (α ≫ β) := by rw [e₃]; exact hf₃s
    exact Surjective.of_comp α β
  have sα : Surjective α := by
    have : Surjective (α' ≫ α) := by rw [e₄]; exact hf₄s
    exact Surjective.of_comp α' α
  have := hP i S; have := hP j S'; have := hP _ S₂; have := hP _ S₃
  have : LocallyOfFiniteType α := HeckeMaps.locallyOfFiniteType_of_comp_eq α hα.1
  have : LocallyOfFiniteType β := HeckeMaps.locallyOfFiniteType_of_comp_eq β hβ.1
  have : LocallyOfFiniteType a := HeckeMaps.locallyOfFiniteType_of_comp_eq a ha.1
  have : IsLocallyNoetherian S'.X := HeckeMaps.noeth S'.f
  have hea : Etale a := et S₃.X S₂.X S.X S'.X α β a sα sb (by rw [e₃]; exact hf₃e) (by rw [e₂]; exact hf₂e)
  have : IsProper a := HeckeMaps.isProper_of_comp_eq₂ a ha.1
  have : LocallyQuasiFinite a := HeckeMaps.locallyQuasiFinite_of_etale₄ a
  exact ⟨a, ha, IsFinite.of_isProper_of_locallyQuasiFinite a, hea, sa, fun a' ha' => hu ha' ha⟩
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels

theorem HeckeMaps.desc_of_glue (gl : Glue) : HeckeMaps.Desc := by
  intro K Ω _ _ _ _ σ X' X Y f' f fY π b _ _ _ _ _ _ hπ hb hsep hpt
  have : EffectiveEpi π := inferInstance
  have : IsLocallyNoetherian X' := HeckeMaps.noeth (π ≫ f)
  have : IsReduced (pullback π π) := isReduced_of_etale (pullback.fst π π)
  have : LocallyOfFiniteType (pullback.fst π π ≫ π ≫ f) := inferInstance
  have key : pullback.fst π π ≫ b = pullback.snd π π ≫ b := by
    refine (gl K Ω σ _ Y (pullback.fst π π ≫ π ≫ f) fY).1 hsep _ _ ?_ ?_ fun x hx => ?_
    · rw [Category.assoc, hb, hπ]
    · rw [Category.assoc, hb, ← hπ, ← Category.assoc, ← pullback.condition, Category.assoc]
    · have := hpt (x ≫ pullback.fst π π) (x ≫ pullback.snd π π)
        (by rw [← hπ, Category.assoc]; simpa only [Category.assoc] using hx)
        (by simp only [Category.assoc, pullback.condition])
      simpa only [Category.assoc] using this
  refine ⟨EffectiveEpi.desc π b fun g₁ g₂ h => ?_, EffectiveEpi.fac π b _⟩
  have := congrArg (pullback.lift g₁ g₂ h ≫ ·) key
  simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using this

theorem heckeMap_of_shimuraModelExists (ef : EtFor) (hf : HeckeFull) (et : EtTrick) (gl : Glue) (rc : RelCalc) (ac : Act)
    (en : Entry) (lc : LevelStructureCalculus) (se : ShEx) : HeckeMap :=
  HeckeMaps.HeckeMap_of ef hf et gl rc ac en lc se (HeckeMaps.desc_of_glue gl)
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels.HeckeMaps
variable {K : Type} [Field K]

theorem pt_of_closed {Y : SmallScheme₄} (fY : Y ⟶ Sp K) [LocallyOfFiniteType fY] (y : Y) (hy : IsClosed {y}) :
    ∃ z : Sp (AlgebraicClosure K) ⟶ Y, z ≫ fY = spm (algebraMap K (AlgebraicClosure K)) ∧
      y ∈ Set.range z.base := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace fY
  have h1 : LocallyOfFiniteType (Y.fromSpecResidueField y) := isClosed_singleton_iff_locallyOfFiniteType.mp hy
  let g := Y.fromSpecResidueField y ≫ fY
  let φ := Spec.preimage g
  have hg : Spec.map φ = g := Spec.map_preimage g
  have hft : LocallyOfFiniteType (Spec.map φ) := by rw [hg]; infer_instance
  have hft' : φ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft
  let _ : Algebra K (Y.residueField y) := φ.hom.toAlgebra
  have : Algebra.FiniteType K (Y.residueField y) := hft'
  have : Module.Finite K (Y.residueField y) := finite_of_finite_type_of_isJacobsonRing K _
  have : Algebra.IsAlgebraic K (Y.residueField y) := inferInstance
  let ψ : Y.residueField y →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom (ψ : Y.residueField y →+* AlgebraicClosure K)) ≫
    Y.fromSpecResidueField y, ?_, ?_⟩
  · rw [Category.assoc]
    change _ ≫ g = _
    rw [← hg, ← Spec.map_comp]
    congr 1
    ext a
    exact ψ.commutes a
  · let q : Sp (AlgebraicClosure K) := IsLocalRing.closedPoint _
    have hq : (Y.fromSpecResidueField y).base
        ((Spec.map (CommRingCat.ofHom (ψ : Y.residueField y →+* AlgebraicClosure K))).base q) ∈
        Set.range (Y.fromSpecResidueField y).base := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at hq
    exact ⟨q, hq⟩

theorem surj_of_pts {X Y : SmallScheme₄} (a : X ⟶ Y) (fY : Y ⟶ Sp K) [LocallyOfFiniteType fY]
    (hc : IsClosedMap a.base)
    (h : ∀ z : Sp (AlgebraicClosure K) ⟶ Y, z ≫ fY = spm (algebraMap K (AlgebraicClosure K)) →
      ∃ x, x ≫ a = z) : Surjective a := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace fY
  refine ⟨fun y => ?_⟩
  by_contra hy
  have hne : (Set.range a.base)ᶜ.Nonempty := ⟨y, hy⟩
  obtain ⟨y', hy'1, hy'2⟩ := nonempty_inter_closedPoints hne hc.isClosed_range.isOpen_compl.isLocallyClosed
  obtain ⟨z, hz, q, hq⟩ := pt_of_closed fY y' hy'2
  obtain ⟨x, hx⟩ := h z hz
  apply hy'1
  refine ⟨x.base q, ?_⟩
  rw [← hq, ← hx]
  simp

theorem locallyOfFiniteType_and_isSeparated_of_qProj {R : Type} [CommRing R] {X : SmallScheme₄} {f : X ⟶ Sp R} (h : IsFiniteOverQuasiProjective f) :
    LocallyOfFiniteType f ∧ IsSeparated f := by
  obtain ⟨m, M, h, j, hh, hj, -, e⟩ := h
  rw [← e]
  exact ⟨inferInstance, inferInstance⟩

theorem shimuraModel_locallyOfFiniteType_isSeparated₂ {k : Type} [Field k] [NumberField k] {D : Dat k} {s₀ : 𝓞 k →+* K} {i : Lev D}
    (S : Sh i s₀) : LocallyOfFiniteType S.f ∧ IsSeparated S.f := by
  obtain ⟨h1, h2⟩ := locallyOfFiniteType_and_isSeparated_of_qProj S.qp
  have := S.cl
  exact ⟨inferInstance, inferInstance⟩
end UnitaryShimuraModels.HeckeMaps
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
def HeckeMaps.ForgetEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∃ a, IsHeckeMap₂ S S' 1 a
def HeckeMaps.ForgetFE : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∀ a, IsHeckeMap₂ S S' 1 a → IsFinite a ∧ Etale a
namespace HeckeMaps
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

theorem isHeckeMap_unique {i j : Lev D} {S : Sh i s₀} {S' : Sh j s₀} (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus)
    (en : Entry) (ac : Act) (gl : Glue) {δ : D.G} {a a' : S.X ⟶ S'.X} (ha : IsHeckeMap₂ S S' δ a)
    (ha' : IsHeckeMap₂ S S' δ a') : a = a' := by
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := S.red
  obtain ⟨h1, -⟩ := shimuraModel_locallyOfFiniteType_isSeparated₂ S
  obtain ⟨h2, h3⟩ := shimuraModel_locallyOfFiniteType_isSeparated₂ S'
  refine (gl K Ω (algebraMap K Ω) S.X S'.X S.f S'.f).1 h3 a a' ha.1 ha'.1 fun x hx => ?_
  obtain ⟨u, p, hu, hp⟩ := pts S hs₀ lc (algebraMap K Ω) x hx
  obtain ⟨p', hp'⟩ := ac k D Ω _ p δ (isUnit_comp_discriminant hs₀ _)
  obtain ⟨u', hu'⟩ := en k D Ω _ j p'
  have := mono_c S'
  have e1 := ha.2 Ω _ p p' u u' x hp' hp hu' hu.symm
  have e2 := ha'.2 Ω _ p p' u u' x hp' hp hu' hu.symm
  rw [← cancel_mono S'.c]
  simp only [Category.assoc]
  rw [e1, e2]
end HeckeMaps

theorem etaleForget_of_exists_of_finiteEtale₂ (fx : HeckeMaps.ForgetEx) (fe : HeckeMaps.ForgetFE) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) :
    EtFor := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀
  obtain ⟨a, ha⟩ := fx k D i M hM K s₀ S S' hs₀
  obtain ⟨hfin, het⟩ := fe k D i M hM K s₀ S S' hs₀ a ha
  refine ⟨a, ha, hfin, het, ?_⟩
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨h2, -⟩ := HeckeMaps.shimuraModel_locallyOfFiniteType_isSeparated₂ S'
  have := HeckeMaps.mono_c S'
  refine HeckeMaps.surj_of_pts a S'.f a.isClosedMap fun z hz => ?_
  obtain ⟨u', p, hu', hp⟩ := HeckeMaps.pts S' hs₀ lc (algebraMap K Ω) z hz
  obtain ⟨u, x, hu, hx⟩ := HeckeMaps.lift S hs₀ lc en (algebraMap K Ω) p
  have e := ha.2 Ω _ p p u u' x ((rc k D Ω _).1 p) hu hp hx
  refine ⟨x, ?_⟩
  rw [← cancel_mono S'.c, Category.assoc, e, hu']
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels.HeckeMaps
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

def forget {i : Lev D} {M : ℕ} {hM : 0 < M} {T : Type} [CommRing T] (u : NaiveModuliObject₂ (i.full M hM) T)
    (h : ∀ s, i.m • u.Q (Fin.castAdd (2 * D.g) s) = 0) : NaiveModuliObject₂ i T where
  u := u.u
  theta := u.theta
  ι := u.ι
  nrm := u.nrm
  ros := u.ros
  Q s := u.Q (Fin.castAdd (2 * D.g) s)
  Q_tors := h

theorem iso_forget {i : Lev D} {M : ℕ} {hM : 0 < M} {T : Type} [CommRing T] {u u' : NaiveModuliObject₂ (i.full M hM) T}
    (h h') (e : u.Iso u') : (forget u h).Iso (forget u' h') := by
  obtain ⟨θ, a, b, c, d, f⟩ := e
  exact ⟨θ, a, b, c, d, fun s => f _⟩

theorem level_forget {i : Lev D} {M : ℕ} {hM : 0 < M} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint₂ D s}
    {u : NaiveModuliObject₂ (i.full M hM) Ω} (h) (e : IsImageAtLevel₂ (i.full M hM) p u) : IsImageAtLevel₂ i p (forget u h) := by
  obtain ⟨θ, a, b, c, d, f⟩ := e
  refine ⟨θ, a, b, c, d, fun r => ?_⟩
  have := f (Fin.castAdd _ r)
  simp only [Lev.full, Fin.append_left] at this
  exact this

theorem torsion_nsmul_eq_zero_of_level {i : Lev D} {M : ℕ} {hM : 0 < M} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {p : InfiniteLevelPoint₂ D s}
    {u : NaiveModuliObject₂ (i.full M hM) Ω} (e : IsImageAtLevel₂ (i.full M hM) p u) (r : Fin i.r) :
    i.m • u.Q (Fin.castAdd (2 * D.g) r) = 0 := by
  obtain ⟨θ, -, -, -, -, f⟩ := e
  have hf := f (Fin.castAdd _ r)
  simp only [Lev.full, Fin.append_left] at hf
  have hs : spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := by rw [Algebra.algebraMap_self]; simp
  have h0 : 𝟙 (Sp Ω) ≫ spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := by rw [hs, Category.id_comp]
  have hq : u.Q (Fin.castAdd _ r) = Pt.res u.X (𝟙 _) h0 (Hom.app θ _ (p.μ.η (i.x r))) := by
    apply Subtype.ext
    simp only [Pt.res_val, Hom.app_val, Category.id_comp]
    erw [hf, hs, Category.id_comp]
  rw [hq, ← map_nsmul, ← map_nsmul, ← map_nsmul, (p.μ.ker _).2 (i.hx r), map_zero, map_zero]
end UnitaryShimuraModels.HeckeMaps
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels.AffineOrdinaryLocusAux

theorem ext_emb {L κ κ' : Type} [Field L] [Field κ] [Field κ'] [IsAlgClosed κ'] (e₁ : L →+* κ) (e₂ : L →+* κ')
    (h : e₁.IsIntegral) : ∃ σ : κ →+* κ', σ.comp e₁ = e₂ := by
  letI := e₁.toAlgebra
  letI := e₂.toAlgebra
  haveI : Algebra.IsIntegral L κ := ⟨h⟩
  exact ⟨(IsAlgClosed.lift : κ →ₐ[L] κ').toRingHom, RingHom.ext fun x => (IsAlgClosed.lift : κ →ₐ[L] κ').commutes x⟩

theorem conj_emb {L κ : Type} [Field L] [Field κ] [IsAlgClosed κ] (e₁ e₂ : L →+* κ)
    (h₁ : e₁.IsIntegral) (h₂ : e₂.IsIntegral) : ∃ σ : κ ≃+* κ, σ.toRingHom.comp e₁ = e₂ := by
  obtain ⟨σ, hσ⟩ := ext_emb e₁ e₂ h₁
  obtain ⟨τ, hτ⟩ := ext_emb e₂ e₁ h₂
  have key : ∀ (e : L →+* κ) (_ : e.IsIntegral) (φ : κ →+* κ), φ.comp e = e → Function.Bijective φ := by
    intro e he φ hφ
    letI := e.toAlgebra
    haveI : Algebra.IsIntegral L κ := ⟨he⟩
    let φ' : κ →ₐ[L] κ := { φ with commutes' := fun x => RingHom.congr_fun hφ x }
    exact Algebra.IsAlgebraic.algHom_bijective φ'
  have b1 := key e₁ h₁ (τ.comp σ) (by rw [RingHom.comp_assoc, hσ, hτ])
  have b2 := key e₂ h₂ (σ.comp τ) (by rw [RingHom.comp_assoc, hτ, hσ])
  have bij : Function.Bijective σ := ⟨σ.injective, fun x => by
    obtain ⟨y, hy⟩ := b2.2 x; exact ⟨τ y, hy⟩⟩
  exact ⟨RingEquiv.ofBijective σ bij, hσ⟩

theorem exists_res {κ : Type} [Field κ] {X : SmallScheme₄} (a : Sp κ ⟶ X) :
    ∃ e : X.residueField (a (IsLocalRing.closedPoint κ)) ⟶ CommRingCat.of κ,
      Spec.map e ≫ X.fromSpecResidueField (a (IsLocalRing.closedPoint κ)) = a :=
  ⟨_, X.descResidueField_stalkClosedPointTo_fromSpecResidueField κ a⟩

theorem conj_pts {A κ : Type} [CommRing A] [Field κ] [IsAlgClosed κ] (t : A →+* κ) (ht : t.IsIntegral) {X : SmallScheme₄}
    (f : X ⟶ Sp A) (a b : Sp κ ⟶ X) (hab : a (IsLocalRing.closedPoint κ) = b (IsLocalRing.closedPoint κ))
    (ha : a ≫ f = spm t) (hb : b ≫ f = spm t) :
    ∃ σ : κ ≃+* κ, σ.toRingHom.comp t = t ∧ b = spm σ.toRingHom ≫ a := by
  obtain ⟨e₁, h₁⟩ := exists_res a
  obtain ⟨e₂, h₂⟩ := exists_res b
  generalize a (IsLocalRing.closedPoint κ) = y at hab e₁ h₁
  subst hab
  generalize b (IsLocalRing.closedPoint κ) = y at e₁ e₂ h₁ h₂
  let F := X.fromSpecResidueField y ≫ f
  let τ := Spec.preimage F
  have hτ : Spec.map τ = F := Spec.map_preimage F
  have c₁ : τ ≫ e₁ = CommRingCat.ofHom t := by
    apply Spec.map_injective
    rw [Spec.map_comp, hτ]
    change Spec.map e₁ ≫ X.fromSpecResidueField y ≫ f = _
    rw [← Category.assoc, h₁, ha]
  have c₂ : τ ≫ e₂ = CommRingCat.ofHom t := by
    apply Spec.map_injective
    rw [Spec.map_comp, hτ]
    change Spec.map e₂ ≫ X.fromSpecResidueField y ≫ f = _
    rw [← Category.assoc, h₂, hb]
  have d₁ : e₁.hom.comp τ.hom = t := by
    have := congrArg CommRingCat.Hom.hom c₁; simpa using this
  have d₂ : e₂.hom.comp τ.hom = t := by
    have := congrArg CommRingCat.Hom.hom c₂; simpa using this
  have i₁ : e₁.hom.IsIntegral := RingHom.IsIntegral.tower_top τ.hom e₁.hom (d₁ ▸ ht)
  have i₂ : e₂.hom.IsIntegral := RingHom.IsIntegral.tower_top τ.hom e₂.hom (d₂ ▸ ht)
  obtain ⟨σ, hσ⟩ := conj_emb e₁.hom e₂.hom i₁ i₂
  refine ⟨σ, ?_, ?_⟩
  · rw [← d₁, ← RingHom.comp_assoc, hσ, d₂, d₁]
  · rw [← h₂, ← h₁, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    exact (RingHom.congr_fun hσ x).symm

theorem rat_of_closed {κ : Type} [Field κ] [IsAlgClosed κ] {Z : SmallScheme₄} (h : Z ⟶ Sp κ) [LocallyOfFiniteType h] (y : Z)
    (hy : IsClosed {y}) : ∃ z : Sp κ ⟶ Z, z ≫ h = 𝟙 _ ∧ z (IsLocalRing.closedPoint κ) = y := by
  obtain ⟨z, hz, p, hp⟩ := HeckeMaps.pt_of_closed h y hy
  let e : κ ≃+* AlgebraicClosure κ := RingEquiv.ofBijective (algebraMap κ (AlgebraicClosure κ))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  refine ⟨spm e.symm.toRingHom ≫ z, ?_, ?_⟩
  · rw [Category.assoc, hz, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact e.symm_apply_apply x
  · rw [← hp]
    simp only [Scheme.Hom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _

theorem sat {A κ : Type} [CommRing A] [Field κ] [IsAlgClosed κ] (t : A →+* κ) (ht : t.IsIntegral) {X Z : SmallScheme₄}
    (f : X ⟶ Sp A) [LocallyOfFiniteType f] (q : Z ⟶ X) (h : Z ⟶ Sp κ) (hp : IsPullback q h f (spm t)) (W : Z.Opens)
    (inv : ∀ (z₁ z₂ : Sp κ ⟶ Z) (σ : κ ≃+* κ), z₁ ≫ h = 𝟙 _ → z₂ ≫ h = 𝟙 _ → σ.toRingHom.comp t = t →
      z₂ ≫ q = spm σ.toRingHom ≫ z₁ ≫ q → (⊤ ≤ z₁ ⁻¹ᵁ W ↔ ⊤ ≤ z₂ ⁻¹ᵁ W)) :
    ∃ U : X.Opens, q ⁻¹ᵁ U = W := by
  have hI : IsIntegralHom (spm t) := IsIntegralHom.SpecMap_iff.mpr ht
  have hq : IsIntegralHom q := MorphismProperty.of_isPullback hp.flip hI
  have hcl : IsClosedMap q := q.isClosedMap
  have hloft : LocallyOfFiniteType h := MorphismProperty.of_isPullback hp ‹_›
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace h
  have hC : IsClosed ((W : Set Z)ᶜ) := W.isOpen.isClosed_compl
  have hE := hcl _ hC
  refine ⟨⟨(q '' (W : Set Z)ᶜ)ᶜ, hE.isOpen_compl⟩, ?_⟩
  ext x
  constructor
  · intro hx
    by_contra hxW
    exact hx ⟨x, hxW, rfl⟩
  · intro hxW hxE
    have hT : IsLocallyClosed ((q ⁻¹' (q '' (W : Set Z)ᶜ)) ∩ (W : Set Z)) :=
      (hE.preimage q.continuous).isLocallyClosed.inter W.isOpen.isLocallyClosed
    obtain ⟨y₂, ⟨⟨hy₂E, hy₂W⟩, hy₂c⟩⟩ := nonempty_inter_closedPoints (show ((q ⁻¹' (q '' (W : Set Z)ᶜ)) ∩ (W : Set Z)).Nonempty from ⟨x, hxE, hxW⟩) hT
    have hy₂c' : IsClosed {y₂} := hy₂c
    have hyc : IsClosed {q y₂} := by simpa using hcl _ hy₂c'
    have hF : IsClosed ((q ⁻¹' {q y₂}) ∩ (W : Set Z)ᶜ) := (hyc.preimage q.continuous).inter hC
    obtain ⟨x₁, hx₁C, hx₁⟩ := hy₂E
    obtain ⟨y₁, ⟨⟨hy₁q, hy₁W⟩, hy₁c⟩⟩ := nonempty_inter_closedPoints (show ((q ⁻¹' {q y₂}) ∩ (W : Set Z)ᶜ).Nonempty from ⟨x₁, hx₁, hx₁C⟩) hF.isLocallyClosed
    obtain ⟨z₁, e₁, p₁⟩ := rat_of_closed h y₁ hy₁c
    obtain ⟨z₂, e₂, p₂⟩ := rat_of_closed h y₂ hy₂c'
    have ovr : ∀ z : Sp κ ⟶ Z, z ≫ h = 𝟙 _ → (z ≫ q) ≫ f = spm t := fun z hz => by
      rw [Category.assoc, hp.w, ← Category.assoc, hz, Category.id_comp]
    obtain ⟨σ, hσ, hz⟩ := conj_pts t ht f (z₁ ≫ q) (z₂ ≫ q) (by
      simp only [Scheme.Hom.comp_apply, p₁, p₂]; exact hy₁q) (ovr _ e₁) (ovr _ e₂)
    have hiff := inv z₁ z₂ σ e₁ e₂ hσ hz
    have mem : ∀ (z : Sp κ ⟶ Z), (⊤ ≤ z ⁻¹ᵁ W ↔ z (IsLocalRing.closedPoint κ) ∈ W) := fun z => by
      constructor
      · intro hh; exact hh (Set.mem_univ (IsLocalRing.closedPoint κ))
      · intro hh p _
        have : p = IsLocalRing.closedPoint κ := Subsingleton.elim _ _
        subst this; exact hh
    rw [mem, mem, p₁, p₂] at hiff
    exact hy₁W (hiff.2 hy₂W)
end UnitaryShimuraModels.AffineOrdinaryLocusAux
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
def HeckeMaps.ForgetLoc : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀) (S' : Sh i s₀),
  Function.Injective s₀ → ∀ (T : Type) [CommRing T] (w : Sp T ⟶ S.X), IsOpenImmersion w →
  ∃ g : Sp T ⟶ S'.X, g ≫ S'.f = w ≫ S.f ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (s : K →+* Ω) (φ : Sp Ω ⟶ Sp T) (p p' : InfiniteLevelPoint₂ D (s.comp s₀)) (u : NaiveModuliObject₂ (i.full M hM) Ω) (u' : NaiveModuliObject₂ i Ω),
    Rel 1 p p' → IsImageAtLevel₂ (i.full M hM) p u → IsImageAtLevel₂ i p' u' → φ ≫ w ≫ S.c = S.pt s u → φ ≫ g ≫ S'.c = S'.pt s u'
namespace HeckeMaps
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K]
  {s₀ : 𝓞 k →+* K}

def R {i : Lev D} {M : ℕ} {hM : 0 < M} (S : Sh (i.full M hM) s₀) (S' : Sh i s₀) {Ω : Type} [Field Ω]
    (s : K →+* Ω) (x : Sp Ω ⟶ S.X) (y : Sp Ω ⟶ S'.X) : Prop :=
  ∀ (p p' : InfiniteLevelPoint₂ D (s.comp s₀)) (u : NaiveModuliObject₂ (i.full M hM) Ω) (u' : NaiveModuliObject₂ i Ω),
    Rel 1 p p' → IsImageAtLevel₂ (i.full M hM) p u → IsImageAtLevel₂ i p' u' → x ≫ S.c = S.pt s u → y ≫ S'.c = S'.pt s u'

theorem R_uniq {i : Lev D} {M : ℕ} {hM : 0 < M} {S : Sh (i.full M hM) s₀} {S' : Sh i s₀}
    (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) {x : Sp Ω ⟶ S.X} {y y' : Sp Ω ⟶ S'.X}
    (hx : x ≫ S.f = spm s) (h : R S S' s x y) (h' : R S S' s x y') : y = y' := by
  obtain ⟨u, p, hu, hp⟩ := pts S hs₀ lc s x hx
  obtain ⟨u', hu'⟩ := en k D Ω (s.comp s₀) i p
  have := mono_c S'
  have r1 := (rc k D Ω (s.comp s₀)).1 p
  rw [← cancel_mono S'.c, h p p u u' r1 hp hu' hu.symm, h' p p u u' r1 hp hu' hu.symm]

theorem aff {X : SmallScheme₄} {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) : ∃ (T : Type) (_ : CommRing T) (w : Sp T ⟶ X)
    (_ : IsOpenImmersion w) (x' : Sp Ω ⟶ Sp T), x' ≫ w = x := by
  obtain ⟨T, _, w, h1, h2, -⟩ := Hf.ex_aff (x.base (IsLocalRing.closedPoint Ω)) ⊤ trivial
  refine ⟨T, inferInstance, w, h1, IsOpenImmersion.lift w x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨t, rfl⟩
  rwa [Subsingleton.elim (α := PrimeSpectrum Ω) t (IsLocalRing.closedPoint Ω)]
end HeckeMaps
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels

theorem HeckeMaps.forgetExists_of_forgetLocal (fl : HeckeMaps.ForgetLoc) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) :
    HeckeMaps.ForgetEx := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let σ := algebraMap K Ω
  have key : ∀ (x : Sp Ω ⟶ S.X), ∃ y : Sp Ω ⟶ S'.X, ∀ s : K →+* Ω, HeckeMaps.R S S' s x y := by
    intro x
    obtain ⟨T, _, w, hw, x', hx'⟩ := HeckeMaps.aff x
    obtain ⟨g, -, hgp⟩ := fl k D i M hM K s₀ S S' hs₀ T w hw
    refine ⟨x' ≫ g, fun s p p' u u' h1 h2 h3 h4 => ?_⟩
    have := hgp Ω s x' p p' u u' h1 h2 h3 (by rw [← Category.assoc, hx']; exact h4)
    simpa only [Category.assoc] using this
  let F := fun x => (key x).choose
  obtain ⟨h1, -⟩ := HeckeMaps.shimuraModel_locallyOfFiniteType_isSeparated₂ S
  obtain ⟨h2, h3⟩ := HeckeMaps.shimuraModel_locallyOfFiniteType_isSeparated₂ S'
  have := S.red
  obtain ⟨a, ha1, ha2⟩ := (gl K Ω σ S.X S'.X S.f S'.f).2.1 h3 F (fun z => by
    obtain ⟨T, _, w, hw, hz, -⟩ := Hf.ex_aff z ⊤ trivial
    obtain ⟨g, hg, hgp⟩ := fl k D i M hM K s₀ S S' hs₀ T w hw
    refine ⟨w.opensRange, w.isoOpensRange.inv ≫ g, hz, ?_, fun q hq => ?_⟩
    · rw [Category.assoc, hg, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    · have hR : HeckeMaps.R S S' σ (q ≫ w.opensRange.ι) (q ≫ w.isoOpensRange.inv ≫ g) := by
        intro p p' u u' h1 h2 h3 h4
        have := hgp Ω σ (q ≫ w.isoOpensRange.inv) p p' u u' h1 h2 h3
          (by simpa only [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp_assoc] using h4)
        simpa only [Category.assoc] using this
      exact HeckeMaps.R_uniq hs₀ lc en rc σ (by simpa only [Category.assoc] using hq) hR
        ((key (q ≫ w.opensRange.ι)).choose_spec σ))
  refine ⟨a, ha1, fun Ω' _ _ _ s p p' u u' x e1 e2 e3 e4 => ?_⟩
  obtain ⟨T, _, w, hw, x', hx'⟩ := HeckeMaps.aff x
  obtain ⟨g, hg, hgp⟩ := fl k D i M hM K s₀ S S' hs₀ T w hw
  have hwa : w ≫ a = g := by
    have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
    refine (gl K Ω σ (Sp T) S'.X (w ≫ S.f) S'.f).1 h3 _ _ (by rw [Category.assoc, ha1]) hg
      fun q hq => ?_
    have f1 : q ≫ w ≫ a = F (q ≫ w) := by
      rw [← Category.assoc]; exact ha2 _ (by simpa only [Category.assoc] using hq)
    rw [f1]
    symm
    refine HeckeMaps.R_uniq hs₀ lc en rc σ (x := q ≫ w) (by simpa only [Category.assoc] using hq) ?_
      ((key (q ≫ w)).choose_spec σ)
    intro p p' u u' h1 h2 h3 h4
    have := hgp Ω σ q p p' u u' h1 h2 h3 (by simpa only [Category.assoc] using h4)
    simpa only [Category.assoc] using this
  rw [← hx', Category.assoc, ← Category.assoc w a, hwa]
  exact hgp Ω' s x' p p' u u' e1 e2 e3 (by rw [← Category.assoc, hx']; exact e4)

theorem etaleForget_of_forgetLocal (fl : HeckeMaps.ForgetLoc) (fe : HeckeMaps.ForgetFE) (gl : Glue) (lc : LevelStructureCalculus) (en : Entry)
    (rc : RelCalc) : EtFor :=
  etaleForget_of_exists_of_finiteEtale₂ (HeckeMaps.forgetExists_of_forgetLocal fl gl lc en rc) fe lc en rc
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
def HeckeMaps.TorsLoc : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ)
  (hM : 0 < M) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh (i.full M hM) s₀),
  Function.Injective s₀ → ∀ (T : Type) [CommRing T] (w : Sp T ⟶ S.X), IsOpenImmersion w →
  ∀ (s : K →+* T) (u : NaiveModuliObject₂ (i.full M hM) T), S.pt s u = w ≫ S.c → ∀ r, i.m • u.Q (Fin.castAdd _ r) = 0
namespace HeckeMaps
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem tors_iso {i : Lev D} {T : Type} [CommRing T] {u u' : NaiveModuliObject₂ i T} (e : u.Iso u') {m : ℕ} (q : Fin i.r)
    (h : m • u'.Q q = 0) : m • u.Q q = 0 := by
  obtain ⟨θ, hi, -, -, -, hq⟩ := e
  have e1 : Hom.app θ (𝟙 _) (u.Q q) = u'.Q q := Subtype.ext (by rw [Hom.app_val]; exact hq q)
  have inj : Function.Injective (Hom.app θ (𝟙 (Sp T))) := fun a b hab => by
    apply Subtype.ext
    have := congrArg Subtype.val hab
    simp only [Hom.app_val] at this
    exact (cancel_mono _).1 this
  apply inj
  rw [map_nsmul, e1, h, map_zero]

theorem baseChange_forget₃ {i : Lev D} {M : ℕ} {hM : 0 < M} {T T' : Type} [CommRing T] [CommRing T'] {φ : T →+* T'}
    {u : NaiveModuliObject₂ (i.full M hM) T} {u' : NaiveModuliObject₂ (i.full M hM) T'} {gA : u'.X.A ⟶ u.X.A} (h h')
    (b : u.IsNaiveObjectBaseChange₂ φ u' gA) : (forget u h).IsNaiveObjectBaseChange₂ φ (forget u' h') gA :=
  ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, fun s => b.2.2.2.2 _⟩
end HeckeMaps

theorem HeckeMaps.ForgetLoc_of (ob : ModuliObjectBaseChange) (tl : HeckeMaps.TorsLoc) (lc : LevelStructureCalculus) (en : Entry) (rc : RelCalc) :
    HeckeMaps.ForgetLoc := by
  intro k _ _ D i M hM K _ _ s₀ S S' hs₀ T _ w hw
  obtain ⟨s, hs⟩ := Hf.exists_ringHom_spm_eq (w ≫ S.f)
  obtain ⟨u, hu⟩ := S.pt_surj s (w ≫ S.c) (by rw [Category.assoc]; exact hs.symm)
  have ht := tl k D i M hM K s₀ S hs₀ T w hw s u hu
  let v := HeckeMaps.forget u ht
  have hsc : ∀ {Ω' : Type} [Field Ω'] (ψ : T →+* Ω'), spm ψ ≫ w ≫ S.f = spm (ψ.comp s) := fun ψ => by
    rw [← hs, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have bcl : ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [CharZero Ω'] (ψ : T →+* Ω'),
      ∃ (u₁ : NaiveModuliObject₂ (i.full M hM) Ω') (p : InfiniteLevelPoint₂ D ((ψ.comp s).comp s₀))
        (h₁ : ∀ r, i.m • u₁.Q (Fin.castAdd _ r) = 0), IsImageAtLevel₂ (i.full M hM) p u₁ ∧
        S.pt (ψ.comp s) u₁ = spm ψ ≫ w ≫ S.c ∧ S'.pt (ψ.comp s) (HeckeMaps.forget u₁ h₁) = spm ψ ≫ S'.pt s v := by
    intro Ω' _ _ _ ψ
    obtain ⟨uψ, gA, hb⟩ := (ob k D T Ω' ψ).1 (i.full M hM) u
    have e1 : S.pt (ψ.comp s) uψ = spm ψ ≫ w ≫ S.c := by rw [S.pt_bc s ψ u uψ gA hb, hu]
    obtain ⟨u₁, p, hu₁, hp⟩ := HeckeMaps.pts S hs₀ lc (ψ.comp s) (spm ψ ≫ w) (by rw [Category.assoc]; exact hsc ψ)
    have iso : uψ.Iso u₁ := (S.pt_iff _ uψ u₁).1 (by rw [e1, hu₁, Category.assoc])
    have iso' : u₁.Iso uψ := (S.pt_iff _ u₁ uψ).1 (by rw [e1, hu₁, Category.assoc])
    have hψ : ∀ r, i.m • uψ.Q (Fin.castAdd _ r) = 0 := fun r => HeckeMaps.tors_iso iso _ (HeckeMaps.torsion_nsmul_eq_zero_of_level hp r)
    refine ⟨u₁, p, HeckeMaps.torsion_nsmul_eq_zero_of_level hp, hp, by rw [hu₁, Category.assoc], ?_⟩
    rw [(S'.pt_iff _ _ _).2 (HeckeMaps.iso_forget _ hψ iso')]
    exact S'.pt_bc s ψ v _ gA (HeckeMaps.baseChange_forget₃ ht hψ hb)
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := S.red
  have := S'.cl
  have : IsReduced (Sp T) := isReduced_of_isOpenImmersion w
  have := S.flat
  obtain ⟨h1, -⟩ := HeckeMaps.shimuraModel_locallyOfFiniteType_isSeparated₂ S
  have : Flat (w ≫ S.f) := inferInstance
  obtain ⟨g, hg, -⟩ := IsClosedImmersion.existsUnique_comp_eq_of_forall_geometricPoint_exists_comp_eq_of_flat
    (algebraMap K Ω) (algebraMap K Ω).injective (w ≫ S.f) (i := S'.c) (S'.pt s v) (by
      intro x _
      obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq x
      obtain ⟨u₁, p, h₁, hp, -, he⟩ := bcl Ω ψ
      have had := ((lc k D Ω _ i (HeckeMaps.isUnit_comp_discriminant hs₀ (ψ.comp s))).1 _).2 ⟨p, HeckeMaps.level_forget h₁ hp⟩
      obtain ⟨z, hz⟩ := (S'.adm (ψ.comp s) _ (ψ.comp s).injective).2 had
      exact ⟨z, by rw [hz, he]⟩)
  refine ⟨g, ?_, fun Ω' _ _ _ s' φ p p' u₁' u' hr hl hl' hx => ?_⟩
  · show g ≫ S'.c ≫ S'.π = _
    rw [← Category.assoc, hg, S'.pt_over, hs]
  · obtain ⟨ψ, rfl⟩ := Hf.exists_ringHom_spm_eq φ
    have hs' : ψ.comp s = s' := by
      have e := HeckeMaps.ovr S s' u₁' _ (by rw [Category.assoc]; exact hx)
      rw [Category.assoc, hsc ψ] at e
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
    subst hs'
    obtain ⟨u₁, p₁, h₁, hp₁, hu₁, he⟩ := bcl Ω' ψ
    rw [hg, ← he]
    have iso : u₁.Iso u₁' := (S.pt_iff _ u₁ u₁').1 (by rw [hu₁, hx])
    rw [(S'.pt_iff _ _ _).2 (HeckeMaps.iso_forget h₁ (HeckeMaps.torsion_nsmul_eq_zero_of_level hl) iso)]
    refine (S'.pt_iff _ _ _).2 (((lc k D Ω' _ i (HeckeMaps.isUnit_comp_discriminant hs₀ _)).2.2 p p' _ u'
      (HeckeMaps.level_forget _ hl) hl').2 ⟨1, one_mem _, hr⟩)
end UnitaryShimuraModels
end
end
