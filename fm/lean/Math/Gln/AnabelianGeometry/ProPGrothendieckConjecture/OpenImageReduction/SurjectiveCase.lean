import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {K K1 k Ω Q E : Type} [Field K] [Field K1] [Field k] [Field Ω] [Algebra K k] [Algebra K1 Ω] {L : IntermediateField K1 Ω}
  {e : algebraicClosure K1 Ω ≃+* k} {σ : k ≃ₐ[K] k} {s : Ω ≃ₐ[L] Ω} (g : ∀ x y : algebraicClosure K1 Ω, (y : Ω) = s x → e y = σ (e x))
theorem on_lc [Algebra K K1] [FiniteDimensional K K1] (a : ∀ c, e (algebraMap K1 _ (algebraMap K K1 c)) = algebraMap K k c) {ι : k →+* PadicAlgCl p} (l : MapsIntoFinitePadicExtension₂ p K ι) :
    Lc p (ι.comp e.toRingHom) := by
  have : FiniteDimensional ℚ_[p] _ := l
  obtain ⟨B, b⟩ := Module.Finite.fg_top (R := K) (M := K1)
  let f : K1 →+* PadicAlgCl p := (ι.comp e.toRingHom).comp (algebraMap K1 _)
  have : Finite (f '' B) := (B.finite_toSet.image f).to_subtype
  have : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (f '' B)) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have le : adjoin ℚ_[p] (Set.range f) ≤ adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c)) ⊔ adjoin ℚ_[p] (f '' B) := adjoin_le_iff.2 (by
    rintro _ ⟨x, rfl⟩
    induction (b.ge trivial : x ∈ _) using Submodule.span_induction with
    | mem x m => exact SetLike.le_def.1 le_sup_right (subset_adjoin _ _ ⟨x, m, rfl⟩)
    | zero => exact map_zero f ▸ zero_mem _
    | add x y _ _ u v => exact map_add f x y ▸ add_mem u v
    | smul c x _ u =>
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (SetLike.le_def.1 le_sup_left (subset_adjoin _ _ ⟨c, congrArg ι (a c).symm⟩)) u)
  exact Module.Finite.of_injective (inclusion le).toLinearMap (inclusion le).injective
theorem conj_compatible_iff_of_surjective [Group Q] [Group E] {j : Q →* E} {φ : (Ω ≃ₐ[L] Ω) →* E} {h : Ge L →* Q} (j2 : Function.Injective j) (hs : Function.Surjective h)
    (a : ∀ s, j (h s) = φ s.1) (s c) : (∀ x y : Ge L, y.1 = s * x.1 * s⁻¹ → h y = c (h x)) ↔ IsConjugationBy₂ j (φ s) c :=
  ⟨fun u => hs.forall.2 fun x => by rw [← u x ⟨_, (Ge_normal₃ L).1 _ x.2 s⟩ rfl, a, a, map_mul, map_mul, map_inv],
    fun u x y v => j2 (by rw [u, a, a, v, map_mul, map_mul, map_inv])⟩
theorem on_hc {G : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G] (φ : G →* E) (c : Continuous φ) {r R R' χ χ'}
    (a : ∀ s (d : Q → Q), R' s d → R (φ s) d) (b : ∀ s, χ (φ s) = χ' s) (H : HasTopPowerWeightCofinally p r R χ) : HasTopPowerWeightCofinally p r R' χ' := fun W => (H W).imp fun _ => .imp_right fun h N n =>
  (h N n).imp fun _ ⟨u, v, w, U, x, y⟩ => ⟨u, v, w, U.comap φ c, x, fun s m d z => b s ▸ y _ m d (a s d z)⟩
include g
theorem isInducedByPadicInertia_iff (ι : k →+* PadicAlgCl p) : IsInducedByPadicInertia₂ p (ι.comp e.toRingHom) s ↔ IsPadicInertiaElement p ι σ := exists_congr fun _ => and_congr_right' ⟨fun u => e.surjective.forall.2 fun x =>
  (congrArg ι (g x (restrictToConstants L s x) rfl)).symm.trans (u x (restrictToConstants L s x) rfl), fun u x y v => (congrArg ι (g x y v)).trans (u _)⟩
theorem ck_eq_cyclotomicCharacter [CharZero K1] [IsAlgClosed Ω] : ck p σ = (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K1 Ω).injective
  have : IsAlgClosed (algebraicClosure K1 Ω) := IsAlgClosure.isAlgClosed K1
  have : IsAlgClosed k := .of_ringEquiv _ _ e
  have : CharZero k := e.symm.toRingHom.charZero
  rw [CurvesBelowTowersStatements.chi_eq p (algebraMap _ Ω) (restrictToConstants L s).toRingEquiv s.toRingEquiv fun _ => rfl, ck,
    CurvesBelowTowersStatements.chi_eq p e.toRingHom (restrictToConstants L s).toRingEquiv σ.toRingEquiv fun x => g x _ rfl]
end
variable (oq : CurveSurjectionAsGeometricQuotient)
include oq
theorem on_E : SurjectiveCurveCase True sE := by
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm ⟨sp, g, a, b, sf, U, u⟩ sr
  obtain ⟨K1, Ω, _, _, _, _, _, _, L, C, e, φ, h, c1, c2, c3, c4, c5, c6, c7, c8, c9, d1, d2⟩ := oq p P K k Q E j π fm sr
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  obtain ⟨M, m1, m2, i, m3, m4⟩ := (ProSigmaSurfaceGroups.proSigmaSurface_PS p P K1 Ω Q L C g a b h fm.1.1 fm.1.2.1 c1 sf c4 c5 c6 c7 (vs_holds₂ p K K1 (fg_top_iff.2 inferInstance) sp)
    ⟨U.comap φ c2, fun s m c v => ck_eq_cyclotomicCharacter (p := p) (d1 s) ▸ u _ m c ((conj_compatible_iff_of_surjective fm.2.2.1 c5 c8 s c).1 v)⟩).exists
  exact d2 _ M ∅ i m1 m2 Set.finite_empty (fun _ => rfl) m3 m4
theorem on_L : SurjectiveCurveCase True sL := by
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm ⟨ι, l, g, a, b, sf, u⟩ sr
  obtain ⟨K1, Ω, _, _, _, _, _, _, L, C, e, φ, h, c1, c2, c3, c4, c5, c6, c7, c8, c9, d1, d2⟩ := oq p P K k Q E j π fm sr
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have := c1.2.2.2.1
  have := hs_gal L
  obtain ⟨M, m1, m2, i, m3, m4⟩ := ((ProSigmaSurfaceGroups.pl_holds₂ p P K1 Ω Q L C g a b h fm.1.1 fm.1.2.1 c1 sf c4 c5 c6 c7 _ (on_lc c9 l)).2 fun U => by
    obtain ⟨_, ⟨s, m, rfl⟩, v, w⟩ := u ⟨_, ProSigmaSurfaceGroups.res_open φ c2 c3 U.isOpen⟩
    exact ⟨s, m, fun z => w fun c y => z c ((conj_compatible_iff_of_surjective fm.2.2.1 c5 c8 s c).2 y), (isInducedByPadicInertia_iff (d1 s) ι).2 v⟩).exists
  exact d2 _ M ∅ i m1 m2 Set.finite_empty (fun _ => rfl) m3 m4
theorem on_S (rs : FreeQuotientSubPadicCase) : SurjectiveCurveCase False sS := by
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm ⟨sp, r, a, fe, u⟩ sr
  obtain ⟨K1, Ω, _, _, _, _, _, _, L, C, e, φ, h, c1, c2, c3, c4, c5, c6, c7, c8, c9, d1, d2⟩ := oq p P K k Q E j π fm sr
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  obtain ⟨M, m1, m2, D, i, m0, m3, m4⟩ := (rs p P K1 Ω Q L C r a h fm.1.1 fm.1.2.1 c1 fe c4 c5 c6 c7 (vs_holds₂ p K K1 (fg_top_iff.2 inferInstance) sp)
    (on_hc φ c2 (fun s c v => (conj_compatible_iff_of_surjective fm.2.2.1 c5 c8 s c).1 v.2) (fun s => ck_eq_cyclotomicCharacter (d1 s)) u)).exists
  exact d2 _ M D i m1 m2 m0 False.elim m3 m4
theorem on_F (rl : FreeQuotientPadicSubfieldCase) : SurjectiveCurveCase False sF := by
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π fm ⟨ι, l, r, a, fe, u⟩ sr
  obtain ⟨K1, Ω, _, _, _, _, _, _, L, C, e, φ, h, c1, c2, c3, c4, c5, c6, c7, c8, c9, d1, d2⟩ := oq p P K k Q E j π fm sr
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  obtain ⟨M, m1, m2, D, i, m0, m3, m4⟩ := ((rl p P K1 Ω Q L C r a h fm.1.1 fm.1.2.1 c1 fe c4 c5 c6 c7 _ (on_lc c9 l)).2
    (on_hc φ c2 (fun s c v => ⟨(isInducedByPadicInertia_iff (d1 s) ι).1 v.1, (conj_compatible_iff_of_surjective fm.2.2.1 c5 c8 s c).1 v.2⟩) (fun s => ck_eq_cyclotomicCharacter (d1 s)) u)).exists
  exact d2 _ M D i m1 m2 m0 False.elim m3 m4
end ProPGrothendieck.OpenImageReduction
