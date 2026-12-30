import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.ToralComponents
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8T_form
open ArtinGalois.Fam ArtinGalois.Fam.F8T_form
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (lf)

def rK (K : Fld) (g : AbsGaloisRat) (hg : ∀ x ∈ K, g x ∈ K) (hg' : ∀ x ∈ K, g⁻¹ x ∈ K) : K ≃+* K where
  toFun x := ⟨g x, hg x x.2⟩
  invFun x := ⟨g⁻¹ x, hg' x x.2⟩
  left_inv x := by ext; exact AlgEquiv.symm_apply_apply g (x : Qb)
  right_inv x := by ext; exact AlgEquiv.apply_symm_apply g (x : Qb)
  map_mul' x y := by ext; exact map_mul g (x : Qb) y
  map_add' x y := by ext; exact map_add g (x : Qb) y

theorem under_smul (K : Fld) [NumberField K] (g : AbsGaloisRat) (hg : ∀ x ∈ K, g x ∈ K) (hg' : ∀ x ∈ K, g⁻¹ x ∈ K)
    (P : Ideal Zb) : (g • P).under (𝓞 K) =
      (P.under (𝓞 K)).comap (RingOfIntegers.mapRingEquiv (rK K g hg hg').symm : 𝓞 K →+* 𝓞 K) := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, Ideal.under,
    Ideal.mem_comap]
  rfl

theorem absNorm_comap (K : Fld) [NumberField K] (e : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.comap (e : 𝓞 K →+* 𝓞 K)) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  refine Nat.card_congr (Ideal.quotientEquiv _ I e ?_).toEquiv
  exact (Ideal.map_comap_of_surjective (e : 𝓞 K →+* 𝓞 K) e.surjective I).symm

theorem norm_smul (K : Fld) [NumberField K] (g : AbsGaloisRat) (hg : ∀ x ∈ K, g x ∈ K) (hg' : ∀ x ∈ K, g⁻¹ x ∈ K)
    (P : Ideal Zb) : Ideal.absNorm ((g • P).under (𝓞 K)) = Ideal.absNorm (P.under (𝓞 K)) := by
  rw [under_smul K g hg hg', absNorm_comap]

section sat
variable {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {v : RamanujanSelberg.Pl K}

theorem satAt_of_sat (h : IsAlmostSphericalCuspForm φ) {a : Multiset ℂ} (ha : RamanujanSelberg.Sat v φ a) : SatAt v φ a :=
  ⟨φ, Submodule.subset_span ⟨h.2, h.1, Eventually.of_forall fun _ _ h => h⟩, h.1.ne, ha⟩

theorem satAt_unique (hI : AutomorphicInputs) (hn : 0 < n) (h : IsAlmostSphericalCuspForm φ) {a b : Multiset ℂ} (ha : SatAt v φ a)
    (hb : SatAt v φ b) : a = b := by
  obtain ⟨-, hSan, ⟨ar, ε, r, hL⟩, -⟩ := hI.llc
  obtain ⟨Φ, hΦ⟩ := (hSan.1 (lf v)).2.2
  obtain ⟨⟨V, hV⟩, -, h3⟩ := (hI.smo K n φ hn h).1 ar ε r hL v
  rw [← ((h3 V a hV).1 ha).2 Φ hΦ, ← ((h3 V b hV).1 hb).2 Φ hΦ]
end sat

theorem tendsto_place_below_cofinite {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') :
    Tendsto (AutomorphicTensorProduct.und h) cofinite cofinite := by
  intro s hs
  rw [mem_map, mem_cofinite] at *
  have : (AutomorphicTensorProduct.und h ⁻¹' s)ᶜ = ⋃ v ∈ sᶜ, {w | AutomorphicTensorProduct.und h w = v} := by
    ext w; simp
  rw [this]
  exact hs.biUnion fun v _ => AutomorphicTensorProduct.finite_places_above₂ h v

variable {B : Base}

theorem invariant_baseChange : BaseChangeInvariant := by
  intro B D D' L _ hIns hT φ φ' hbc hG hG' hinv
  have := tcK D
  have hK := reach_le L.reach
  have hTw := hT B D.K D'.K D.N (n_pos B) L.reach φ φ' hbc
  intro g hg
  have hgF : g ∈ Gal D.F := IntermediateField.fixingSubgroup_antitone L.hF hg.1
  have hgK : GalK D g := ⟨hgF, hG g hgF⟩
  have hiK : ∀ x ∈ D.K, g⁻¹ x ∈ D.K := hG g⁻¹ (inv_mem hgF)
  have hiK' : ∀ x ∈ D'.K, g⁻¹ x ∈ D'.K := hG' g⁻¹ (inv_mem hg.1)
  have h1 := (hinv g hgK).and hbc.2.2.1
  filter_upwards [tendsto_place_below_cofinite hK h1] with w' hw'
  obtain ⟨hQ, a, hsat⟩ := hw'
  intro w'' a' hmv hsat'
  obtain ⟨P, hPm, hP1, hP2⟩ := hmv
  have hPw : P.under (𝓞 D.K) = (AutomorphicTensorProduct.und hK w').asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hP1
  have hPg : (g • P).under (𝓞 D.K) = (AutomorphicTensorProduct.und hK w'').asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hP2
  have hsA : SatAt (AutomorphicTensorProduct.und hK w') φ a := satAt_of_sat ⟨hbc.1, hbc.2.2.1⟩ hsat
  obtain ⟨f, hf⟩ := exists_liesOverWithResidueDegree_below hK w'
  have e1 : a' = a.map (· ^ f) :=
    satAt_unique hIns (n_pos B) ⟨hbc.2.1, hbc.2.2.2.1⟩ hsat' (hTw.1 w' _ f a hf hsA)
  have hsg := hQ (AutomorphicTensorProduct.und hK w'') a ⟨P, hPm, hPw, hPg⟩ hsA
  have hf'' : LiesOverWithResidueDegree w'' (AutomorphicTensorProduct.und hK w'') f := by
    refine ⟨place_liesOver_placeBelow hK w'', ?_⟩
    rw [← hP2, ← hPg, norm_smul _ g hg.2 hiK', norm_smul _ g hgK.2 hiK, hP1, hPw]
    exact hf.2
  have := hTw.1 w'' _ f _ hf'' hsg
  rw [e1]
  split_ifs with hE
  · simp only [hE, if_true] at this
    exact this
  · simp only [hE, if_false, Multiset.map_map] at this
    rw [Multiset.map_map]
    have hc : ((fun x : ℂ => x⁻¹) ∘ fun x => x ^ f) = ((fun x => x ^ f) ∘ fun x => x⁻¹) := by
      funext z
      simp [inv_pow]
    rw [hc]
    exact this
end ArtinGaloisProofs.F8T_form
