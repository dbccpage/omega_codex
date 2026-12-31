import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.GaloisActionStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.PlacesAbove
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F12_zero
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := ArtinGaloisProofs.LevelGaloisStability.mem_gal

section
variable {K : Fld} [NumberField K] {g : AbsGaloisRat}

theorem mem_of_fixed {x : Qb} (h : ∀ s ∈ Gal K, s x = x) : x ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
  exact fun s hs => h s (mem_gal.2 fun y hy => (IntermediateField.mem_fixingSubgroup_iff K s).1 hs y hy)

theorem under_congr (hg : ∀ x ∈ K, g⁻¹ x ∈ K) {P P' : Ideal Zb} (h : P.under (𝓞 K) = P'.under (𝓞 K)) :
    (g • P).under (𝓞 K) = (g • P').under (𝓞 K) := by
  ext y
  have hm : g⁻¹ ((y : K) : Qb) ∈ K := hg _ (y : K).2
  have hi : IsIntegral ℤ (⟨_, hm⟩ : K) := by
    refine (CompatibilityTheory.isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := Qb) (algebraMap K Qb).injective).1 ?_
    exact (g⁻¹ • algebraMap (𝓞 K) Zb y).2
  let x : 𝓞 K := ⟨⟨_, hm⟩, hi⟩
  have e : g⁻¹ • algebraMap (𝓞 K) Zb y = algebraMap (𝓞 K) Zb x := RingOfIntegers.ext rfl
  simp only [Ideal.under_def, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, e]
  exact iff_of_eq (congrArg (fun I : Ideal (𝓞 K) => x ∈ I) h)

theorem smul_max {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_def]
  exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb g)

theorem exists_movedPlace (g : AbsGaloisRat) (w : RamanujanSelberg.Pl K) : ∃ w', MvP g w w' := by
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8E_pol.exists_lies w
  exact ⟨ArtinGaloisProofs.b1_b91.pl K _ (smul_max hP.1), P, hP, smul_max hP.1, (ArtinGaloisProofs.b1_b91.asIdeal_pl_eq_under K _ _).symm⟩

theorem movedPlace_unique (hg : ∀ x ∈ K, g⁻¹ x ∈ K) {w w₁ w₂ : RamanujanSelberg.Pl K} (h₁ : MvP g w w₁) (h₂ : MvP g w w₂) : w₁ = w₂ := by
  obtain ⟨P, hP, h1⟩ := h₁
  obtain ⟨P', hP', h2⟩ := h₂
  exact HeightOneSpectrum.ext (h1.2.symm.trans ((under_congr hg (hP.2.trans hP'.2.symm)).trans h2.2))

theorem movedPlace_symm {w w' : RamanujanSelberg.Pl K} (h : MvP g w w') : MvP g⁻¹ w' w := by
  obtain ⟨P, hP, h'⟩ := h
  exact ⟨g • P, h', by rwa [inv_smul_smul]⟩

theorem movedPlace_injective (hg : ∀ x ∈ K, g x ∈ K) {w₁ w₂ w' : RamanujanSelberg.Pl K} (h₁ : MvP g w₁ w') (h₂ : MvP g w₂ w') : w₁ = w₂ :=
  movedPlace_unique (g := g⁻¹) (by rwa [inv_inv]) (movedPlace_symm h₁) (movedPlace_symm h₂)

end

theorem liesOver_of_movedPlace {k k' : Fld} [NumberField k] [NumberField k'] {g : AbsGaloisRat} (h : k ≤ k') (hg : ∀ x ∈ k', g⁻¹ x ∈ k')
    {w w' : RamanujanSelberg.Pl k'} {v v' : RamanujanSelberg.Pl k} (hw : MvP g w w') (hv : PlaceLiesAbove w v) (hgk : ∀ x ∈ k, g⁻¹ x ∈ k) (hv' : MvP g v v') :
    PlaceLiesAbove w' v' := by
  obtain ⟨P, hP, h'⟩ := hw
  obtain ⟨Q, hQ, h2⟩ := hv'
  have hPk := ArtinGaloisProofs.F8E_pol.lies_place_below h hP
  rw [ArtinGaloisProofs.F8R_T.placeBelow_eq_of_liesOver h hv] at hPk
  exact ⟨g • P, h'.1, h'.2, (under_congr hgk (hPk.2.trans hQ.2.symm)).trans h2.2⟩

section
variable {B : Base} {D D' : Datum B} {c : Coef B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f)

include Y in
theorem apply_mem_F_of_mem_gal {g : AbsGaloisRat} (hg : g ∈ Gal D.F) : ∀ x ∈ D'.F, g x ∈ D'.F := fun x hx => mem_of_fixed fun s hs => by
  have h := ArtinGaloisProofs.b1_b91.conj_mem_gal_of_cyclic Y.cF (inv_mem hg) hs
  rw [inv_inv] at h
  have h1 : g⁻¹ (s (g x)) = x := mem_gal.1 h x hx
  have h2 := congrArg g h1
  rwa [show g (g⁻¹ (s (g x))) = s (g x) from g.apply_symm_apply _] at h2

include Y in
theorem apply_mem_K_of_mem_gal {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : ∀ x ∈ D'.K, g x ∈ D'.K := fun x hx => mem_of_fixed fun s hs => by
  have h := ArtinGaloisProofs.b1_b91.conj_mem_gal_of_cyclic Y.cK (inv_mem hg) hs
  rw [inv_inv] at h
  have h1 : g⁻¹ (s (g x)) = x := mem_gal.1 h x hx
  have h2 := congrArg g h1
  rwa [show g (g⁻¹ (s (g x))) = s (g x) from g.apply_symm_apply _] at h2

theorem mem_gal_F_of_mem_gal {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : g ∈ Gal D.F := mem_gal.2 fun x hx => mem_gal.1 hg x (D.hFK hx)

theorem generator_apply_mem_K : ∀ x ∈ D'.K, Y.γ x ∈ D'.K := apply_mem_K_of_mem_gal Y Y.hγ.1
theorem generator_inv_apply_mem_K : ∀ x ∈ D'.K, Y.γ⁻¹ x ∈ D'.K := apply_mem_K_of_mem_gal Y (inv_mem Y.hγ.1)
theorem generator_apply_mem_F : ∀ x ∈ D'.F, Y.γ x ∈ D'.F := apply_mem_F_of_mem_gal Y (mem_gal_F_of_mem_gal Y.hγ.1)
theorem generator_inv_apply_mem_F : ∀ x ∈ D'.F, Y.γ⁻¹ x ∈ D'.F := apply_mem_F_of_mem_gal Y (inv_mem (mem_gal_F_of_mem_gal Y.hγ.1))

def mv (w : RamanujanSelberg.Pl D'.K) : RamanujanSelberg.Pl D'.K := (exists_movedPlace Y.γ w).choose
theorem mv_spec (w : RamanujanSelberg.Pl D'.K) : MvP Y.γ w (mv Y w) := (exists_movedPlace Y.γ w).choose_spec
theorem mv_eq {w w' : RamanujanSelberg.Pl D'.K} (h : MvP Y.γ w w') : mv Y w = w' := movedPlace_unique (generator_inv_apply_mem_K Y) (mv_spec Y w) h
theorem mv_inj : Function.Injective (mv Y) := fun a b h => movedPlace_injective (generator_apply_mem_K Y) (mv_spec Y a) (h ▸ mv_spec Y b)

theorem mv_surj : Function.Surjective (mv Y) := fun w => by
  obtain ⟨w', h⟩ := exists_movedPlace Y.γ⁻¹ w
  exact ⟨w', mv_eq Y (by simpa using movedPlace_symm h)⟩

def generatorActionOnPlaces (v : RamanujanSelberg.Pl D'.F) : RamanujanSelberg.Pl D'.F := (exists_movedPlace Y.γ v).choose
theorem movesPlace_generatorActionOnPlaces (v : RamanujanSelberg.Pl D'.F) : MvP Y.γ v (generatorActionOnPlaces Y v) := (exists_movedPlace Y.γ v).choose_spec
theorem generatorActionOnPlaces_eq {v v' : RamanujanSelberg.Pl D'.F} (h : MvP Y.γ v v') : generatorActionOnPlaces Y v = v' := movedPlace_unique (generator_inv_apply_mem_F Y) (movesPlace_generatorActionOnPlaces Y v) h
theorem generatorActionOnPlaces_injective : Function.Injective (generatorActionOnPlaces Y) := fun a b h => movedPlace_injective (generator_apply_mem_F Y) (movesPlace_generatorActionOnPlaces Y a) (h ▸ movesPlace_generatorActionOnPlaces Y b)
theorem generatorActionOnPlaces_surjective : Function.Surjective (generatorActionOnPlaces Y) := fun w => by
  obtain ⟨w', h⟩ := exists_movedPlace Y.γ⁻¹ w
  exact ⟨w', generatorActionOnPlaces_eq Y (by simpa using movedPlace_symm h)⟩

theorem ov_generatorActionOnPlaces {v : RamanujanSelberg.Pl D'.F} {u : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove v u) : PlaceLiesAbove (generatorActionOnPlaces Y v) u := by
  have hu : ∀ x ∈ D.F, Y.γ⁻¹ x ∈ D.F := fun x hx => by rw [mem_gal.1 (inv_mem (mem_gal_F_of_mem_gal Y.hγ.1)) x hx]; exact hx
  refine liesOver_of_movedPlace Y.L.hF (generator_inv_apply_mem_F Y) (movesPlace_generatorActionOnPlaces Y v) h hu ?_
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8E_pol.exists_lies u
  refine ⟨P, hP, smul_max hP.1, ?_⟩
  rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul (mem_gal_F_of_mem_gal Y.hγ.1) P]
  exact hP.2

theorem liesOver_generatorActionOnPlaces {w : RamanujanSelberg.Pl D'.K} {v : RamanujanSelberg.Pl D'.F} (h : PlaceLiesAbove w v) : PlaceLiesAbove (mv Y w) (generatorActionOnPlaces Y v) :=
  liesOver_of_movedPlace D'.hFK (generator_inv_apply_mem_K Y) (mv_spec Y w) h (generator_inv_apply_mem_F Y) (movesPlace_generatorActionOnPlaces Y v)

theorem generatorActionOnPlaces_mem_iff [CanP] {c' : Coef B} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (hS : Seed A' c' φ0') {v : RamanujanSelberg.Pl D'.F} :
    generatorActionOnPlaces Y v ∈ D'.S0 ↔ v ∈ D'.S0 := by
  rw [hS.2.1, hS.2.1]
  obtain ⟨P, hP, h'⟩ := movesPlace_generatorActionOnPlaces Y v
  rw [← h'.2, ← hP.2, Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, map_natCast,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact iff_of_eq (congrArg (· ∈ P) (map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb Y.γ⁻¹) _))

theorem perm_exists : ∃ π : Equiv.Perm (Fin D'.r),
    (∀ᶠ n in NatHyperfilter₂, ∀ i, MvP Y.γ (D'.q i n) (D'.q (π i) n)) ∧ ∀ i, Y.L.ρ (π i) = Y.L.ρ i := by
  have hn : ∀ᶠ n in NatHyperfilter₂, n ≠ 0 := Filter.hyperfilter_le_cofinite (Filter.eventually_cofinite_ne 0)
  have hex : ∀ᶠ n in NatHyperfilter₂, ∀ i, ∃ j, generatorActionOnPlaces Y (D'.q i n) = D'.q j n ∧ Y.L.ρ j = Y.L.ρ i := by
    filter_upwards [Y.L.hR] with n hn i
    obtain ⟨j, hj, e⟩ := hn.2.1 _ _ (ov_generatorActionOnPlaces Y (hn.1 i).1)
    exact ⟨j, e, hj⟩
  have key : ∀ i, ∃ j, ∀ᶠ n in NatHyperfilter₂, generatorActionOnPlaces Y (D'.q i n) = D'.q j n ∧ Y.L.ρ j = Y.L.ρ i := fun i =>
    Ultrafilter.eventually_exists_iff.1 (hex.mono fun n h => h i)
  choose π hπ using key
  have hall := Filter.eventually_all.2 hπ
  have inj : Function.Injective π := fun a b h => by
    obtain ⟨n, hn⟩ := hall.exists
    have e := generatorActionOnPlaces_injective Y ((hn a).1.trans (by rw [h, (hn b).1]))
    exact congrArg Prod.fst (D'.hq (a₁ := (a, n)) (a₂ := (b, n)) e)
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), hall.mono fun n h i => ?_, fun i => ?_⟩
  · exact (h i).1 ▸ movesPlace_generatorActionOnPlaces Y _
  · obtain ⟨n, hn⟩ := hall.exists
    exact (hn i).2

end
end ArtinGaloisProofs.F12_zero
