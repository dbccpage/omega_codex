import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CauchySeriesTheta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.FaceUnit
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.BoundaryOperators
open ArtinSoluble ArtinSoluble.CA IsLocalRing MC
open MC.MainConjecturePropagation.ThetaPropagation (lmap pos nu)
open Gal (wildLev)
variable {p a b : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} {𝔬 : FieldChoices 𝔨 𝔫}
  {A C : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing C] [IsCNL C] [IsArtinianRing C] [ArtinSoluble.PComplete p C]

variable (𝔬) in
theorem exists_pair (r) : ∃ x y : (cen 𝔬).range, 𝔬.blockCentres r = (x.1, y.1) ∧ ∀ (H : Type) [CommGroup H] (χ ψ : (cen 𝔬).range →* H), both 𝔬 χ ψ r = (χ x * ψ y)⁻¹ :=
  ⟨(cen 𝔬).rangeRestrict (Prod.fst ∘ r), (cen 𝔬).rangeRestrict (Prod.snd ∘ r), by simp only [MonoidHom.coe_rangeRestrict]; simp only [cen, MonoidHom.mk'_apply, FieldChoices.blockCentres]; rfl, fun _ _ χ ψ => both_apply 𝔬 χ ψ r⟩

theorem map_wv_eq_co_push_tw {G H Y : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {T : F.Lev}
    (pw : G →ₜ* H) (ar : H →ₜ* T.LevelClassGroup) (ω : G →* Cˣ) (sm : ∀ g, (ω g).1 - 1 ∈ maximalIdeal C) (φ : A →+* C) (θ : 𝔸 C G) {κ : Set Y → LaurentRing₃ A} (d : Kron.IsDist .univ κ)
    (q : Y → G) (ν f : Y → A) (lq : ∀ O : OpenSubgroup G, IsLocallyConstant fun y => (q y : G ⧸ O.toSubgroup)) (lν : IsLocallyConstant fun y => lC (ν y)) (lf : IsLocallyConstant f)
    (eθ : ∀ (O : OpenSubgroup G) (g : G) k, co θ O g k = φ (LaurentRing₃.coeff k (ArtinAllFields.Cx.integ κ fun y => @ite _ ((q y : G ⧸ O.toSubgroup) = g) (Classical.propDecidable _) (lC (ν y)) 0)))
    (ef : ∀ y, φ (f y) = (ω (q y)).1 * φ (ν y)) (U : OpenSubgroup T.LevelClassGroup) (g : T.LevelClassGroup) (k) :
    φ (wv κ f (fun y => (ar (pw (q y)) : T.LevelClassGroup ⧸ U.toSubgroup)) g k) = co (Iwasawa.push _ ar (Iwasawa.push _ pw (MC.tw ω θ))) U g k := by
  obtain ⟨O, le⟩ : ∃ O : OpenSubgroup G, ∀ h ∈ O, ω h = 1 ∧ ar (pw h) ∈ U := ⟨⟨_, MainConjecturePropagation.ThetaPropagation.isOpen_ker p sm⟩ ⊓ U.comap (ar.comp pw).toMonoidHom (ar.comp pw).continuous, fun _ => id⟩
  obtain ⟨_, _, c, r, -, e⟩ := MainConjecturePropagation.ThetaPropagation.exists_sum ((lq O).prodMk (lν.prodMk lf))
  simp only [Prod.mk.injEq] at e
  have up {x y : G} (e : (x : G ⧸ O.toSubgroup) = y) : (ar (pw x) : T.LevelClassGroup ⧸ U.toSubgroup) = ar (pw y) := QuotientGroup.eq.2 (by simpa using (le _ (QuotientGroup.eq.1 e)).2)
  refine .trans ?_ (MainConjecturePropagation.ThetaPropagation.co_tw sm ((Iwasawa.push _ ar).comp (Iwasawa.push _ pw)) (by simp) le (fun i => q (r i))
    (fun i => lmap φ (κ (c i) * lC (ν (r i)))) (θ := θ) (fun g k => ?_) g k).symm
  · rw [wv, e (d.map (LaurentRing₃.coeff k)) (fun _ _ h => by rw [up h.1, h.2.2]), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ∀ x, LaurentRing₃.coeff k (lmap φ x) = φ (LaurentRing₃.coeff k x) from fun _ => rfl, coeff_mul_laurentConst]
    split_ifs <;> simp [ef, mul_left_comm]
  · rw [eθ, e d (by simp +contextual)]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs; exacts [rfl, by simp]

theorem toH_spot (r) : 𝔫.toH _ (spot 𝔬 a b r).1 =
    (ContinuousMonoidHom.fst _ _ ^ (a + 1) * ContinuousMonoidHom.snd _ _ ^ (b + 1) : (wildLev F).H × (wildLev F).H →ₜ* (wildLev F).H) (pos 𝔬 r) := by
  obtain ⟨x, y, ec, eb⟩ := exists_pair 𝔬 r
  rw [pos, ec, spot, eb]
  simp only [powMonoidHom_apply, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_pow, MonoidHom.map_inv, MonoidHom.map_mul, MonoidHom.map_pow]
  exact (by simp [mul_comm] : ∀ u v, (u ^ (a + 1) * v ^ (b + 1))⁻¹ =
    (ContinuousMonoidHom.fst _ _ ^ (a + 1) * ContinuousMonoidHom.snd _ _ ^ (b + 1) : (wildLev F).H × (wildLev F).H →ₜ* (wildLev F).H) (u, v)⁻¹) _ _

theorem nu_eq (r) : nu 𝔬 a b r = cenWt 𝔫 a (𝔬.blockCentres r).1 * cenWt 𝔫 b (𝔬.blockCentres r).2 := rfl
theorem kapDist_eq_kappaDist (τ : 𝔬.Cyc A) : 𝔬.kapDist a b τ = cauchyKappaDistribution a b τ := by unfold cauchyKappaDistribution FieldChoices.kapDist; congr!

theorem map_wv_eq_co_glob_unit (nil : IsNilpotent (p : A)) (τ : 𝔬.Cyc A) (φ : A →+* C) (f : Witt p →+* C) [IsLocalHom f] (w : ∀ w, φ (algebraMap _ _ w) = f w)
    {χ₁ χ₂ : (cen 𝔬).range →* Aˣ} (l₁ : IsLocallyConstant χ₁) (l₂ : IsLocallyConstant χ₂) {ω₁ ω₂ : (wildLev F).H →* Cˣ}
    (sm : ∀ h, (ω₁ h).1 - 1 ∈ maximalIdeal C ∧ (ω₂ h).1 - 1 ∈ maximalIdeal C) (e₁ : ∀ z, φ ((χ₁ z).1 * algebraMap ℤ_[p] _ (cenWt 𝔫 a z.1).1) = (ω₁ (𝔫.toH _ z.1)).1)
    (e₂ : ∀ z, φ ((χ₂ z).1 * algebraMap ℤ_[p] _ (cenWt 𝔫 b z.1).1) = (ω₂ (𝔫.toH _ z.1)).1) (T : F.Lev) (U : OpenSubgroup T.LevelClassGroup) (g : T.LevelClassGroup) (k) :
    φ (wv (cauchyKappaDistribution a b τ) (fun y => (both 𝔬 χ₁ χ₂ y).1) (fun y => (T.art.comp ((wildLev F).mapH T le_rfl) (𝔫.toH _ (spot 𝔬 a b y).1) : T.LevelClassGroup ⧸ U.toSubgroup)) g k) =
      co (glob _ T (𝔬.unit f a b ω₁ ω₂)) U g k := by
  replace sm (h) : (ω₁.coprod ω₂ h).1 - 1 ∈ maximalIdeal C := by simpa using Ideal.mul_sub_mul_mem _ (sm h.1).1 (sm h.2).2
  simp only [toH_spot]
  refine map_wv_eq_co_push_tw (p := p) _ (T.art.comp ((wildLev F).mapH T le_rfl)) _ sm φ (measureRingMap f (𝔬.kap a b)) (isUnitDist_kappaDist a b τ).dist (pos 𝔬) (fun y => algebraMap _ _ (nu 𝔬 a b y).1) _
    (MainConjecturePropagation.ThetaPropagation.pos_smooth 𝔬) (MainConjecturePropagation.ThetaPropagation.nu_smooth 𝔬 a b nil) (by exact (lc_both 𝔬 l₁ l₂).comp Units.val) (fun O g k => ?_) (fun r => ?_) U g k
  · rw [Th.coeff_measureRingMap_eq_map, ← w, MainConjecturePropagation.ThetaPropagation.kap_spec 𝔬 a b nil τ, MainConjecturePropagation.ThetaPropagation.kapOn_eq, kapDist_eq_kappaDist]; rfl
  obtain ⟨x, y, ec, eb⟩ := exists_pair 𝔬 r
  have key {u v : Aˣ} {s t : ℤ_[p]ˣ} {g h} (e₁ : φ (u.1 * algebraMap _ _ s.1) = (ω₁ g).1) (e₂ : φ (v.1 * algebraMap _ _ t.1) = (ω₂ h).1) :
      φ (u * v)⁻¹.1 = (ω₁.coprod ω₂ (g, h)⁻¹).1 * φ (algebraMap _ _ (s * t).1) := by
    rw [MonoidHom.map_inv, Units.eq_inv_mul_iff_mul_eq, MonoidHom.coprod_apply, Units.val_mul, ← e₁, ← e₂, ← φ.map_mul, ← φ.map_mul]
    exact congrArg φ ((Units.mul_inv_eq_iff_eq_mul _).2 (by simp only [Units.val_mul, map_mul]; ring))
  simp only [pos, nu_eq, ec, eb]
  exact key (e₁ x) (e₂ y)

theorem exists_st {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (g : Λ →+* C) [IsLocalHom g] : ∃ (j : ℕ) (φ : Sh.TruncatedStageRing Λ j →+* C), ∀ x, g x = φ (algebraMap _ _ x) := by
  obtain ⟨j, e⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal C).1 ‹_›
  exact ⟨j, Ideal.Quotient.lift _ g fun x m => e.le (Ideal.le_comap_pow g j (Ideal.pow_right_mono (map_nonunit g) j (Ideal.pow_le_pow_right j.le_succ m))), fun _ => rfl⟩

end ArtinAllFields.EF.Op.BoundaryOperators
