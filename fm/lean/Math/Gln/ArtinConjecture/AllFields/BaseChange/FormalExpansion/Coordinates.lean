import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.RemainderVanishingKey
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.BaseChange₃.FormalExpansion
open ArtinSoluble Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {A B O G Γ κ : Type} [CommRing A] [CommRing B] [CommRing O] [PComplete p A] [PComplete p B] [IsCoef p O]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [Field κ] [CharP κ p]

variable (p Γ) in
structure BasisModTorsion₂ where
  n : ℕ
  π : Γ →ₜ* Multiplicative (Fin n → ℤ_[p])
  s : Multiplicative (Fin n → ℤ_[p]) →ₜ* Γ
  πs : ∀ a, π (s a) = a
  ker : ∀ g, π g = 1 → IsOfFinOrder g

variable (Γ) in
theorem nonempty_co : Nonempty (BasisModTorsion₂ p Γ) := by
  obtain ⟨n, e, h⟩ := IsFiniteZpModule.exists_equiv Γ
  refine ⟨n, (ContinuousMonoidHom.snd _ _).comp (.toContinuousMonoidHom e), (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (.inr _ _),
    fun a => congrArg Prod.snd (e.apply_symm_apply (1, a)), fun g (hg : (e g).2 = 1) => ?_⟩
  have := h (e g).1
  rw [← hg, e.symm_apply_apply] at this
  rw [this]; exact (e g).1.2

namespace BasisModTorsion₂
variable (c : BasisModTorsion₂ p Γ) (A)
def co : Iwasawa A Γ →+* MvPowerSeries (Fin c.n) A := ((coords A (.refl _)).toAlgHom.comp (push A c.π)).toRingHom
theorem co_apply (μ) : c.co A μ = coords A (.refl _) (push A c.π μ) := rfl
theorem surj : Function.Surjective (c.co A) := (coords A _).surjective.comp (push_surjective fun a => ⟨_, c.πs a⟩)
theorem ker_co : RingHom.ker (c.co A) = tors A Γ := by
  ext μ
  rw [tors, show (CommGroup.torsion Γ : Set Γ) = {g | c.π g = 1} from
    Set.ext fun g => ⟨fun h => (c.π.toMonoidHom.isOfFinOrder h).eq_one', c.ker g⟩, ← ker_push]
  simp [co_apply]
def red [IsLocalRing A] : Iwasawa A Γ →+* MvPowerSeries (Fin c.n) (ResidueField A) := (MvPowerSeries.map (residue A)).comp (c.co A)
theorem red_surj [IsLocalRing A] : Function.Surjective (c.red A) := residue_surjective.comp_left.comp (c.surj A)
variable {A}
theorem co_alg (a : A) : c.co A (algebraMap A _ a) = .C a := AlgHom.commutes _ a
theorem map_co (f : A →+* B) (μ) : (c.co A μ).map f = c.co B (mapCoeff Γ f μ) := by
  rw [co_apply, co_apply, ← coords_mapCoeff, push_mapCoeff]
theorem const (μ) : (c.co A μ).constantCoeff = aug A Γ μ := by rw [co_apply, constantCoeff_coords, aug_push]
theorem ker_red [IsLocalRing A] [IsNoetherianRing A] : (maximalIdeal A).map (algebraMap A _) ⊔ tors A Γ = RingHom.ker (c.red A) := by
  rw [← c.ker_co A, ← Ideal.comap_map_of_surjective' _ (c.surj A), Ideal.map_map, show (c.co A).comp _ = _ from RingHom.ext c.co_alg]
  exact Ideal.ext fun _ => mem_max
theorem red_ne [IsLocalRing A] [CharP (ResidueField A) p] {μ} : c.red A μ ≠ 0 ↔ IsPrimitive μ := by
  rw [isPrimitive_iff c.π c.ker, red, RingHom.comp_apply, co_apply, ← coords_mapCoeff, EmbeddingLike.map_ne_zero_iff]

theorem moment_measureIntegral_eq_sum_coeff {η : Γ → ℤ_[p]} (hc : Continuous η) (h : ∀ a b, η (a * b) = η a + η b) (μ : Iwasawa A Γ) :
    measureIntegral μ η = ∑ j, (c.co A μ).coeff (.single j 1) * padicIntHom p A (η (c.s (.ofAdd (Pi.single j 1)))) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : Iwasawa A Γ →ₗ[A] A, ∀ μ, measureIntegral μ η = δ μ := ⟨⟨⟨(measureIntegral · η), fun _ _ => moment_add_left _ _ hc⟩, fun _ _ => moment_smul_left _ hc _⟩, fun _ => rfl⟩
  have mul (μ ν) : δ (μ * ν) = δ μ * aug A Γ ν + aug A Γ μ * δ ν := by
    simpa [hδ, sub_eq_zero] using dvd_moment_mul_sub_sum μ ν (u := ![η, 1]) (v := ![1, η]) (c := 0) hc (by simp [Fin.forall_fin_two, hc, continuous_one])
      (by simp [Fin.forall_fin_two, hc, continuous_one]) (by simp [h])
  have one : δ 1 = 0 := by simpa using mul 1 1
  have dir (g) : δ (of A g) = padicIntHom p A (η g) := by rw [← hδ, measureIntegral_of hc]
  have T (ν) (hν : ν ∈ tors A Γ) : aug A Γ ν = 0 ∧ δ ν = 0 := by
    induction hν using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨g, hg, rfl⟩ := m
      simp [dir, one, show η g = 0 from ((MonoidHom.mk' (fun g => Multiplicative.ofAdd (η g)) h).isOfFinOrder hg).eq_one']
    | zero => simp
    | add _ _ _ _ a b => simp [a, b]
    | smul _ _ _ a => simp [mul, a]
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 (CA.ker_constantCoeff.le (show c.co A μ - .C (aug A Γ μ) ∈ _ by simp [const]))
  obtain ⟨g, rfl⟩ := (c.surj A).comp_left g
  rw [eq_sub_iff_add_eq] at hg
  have X (j) : c.co A (of A (c.s (.ofAdd (Pi.single j 1)))) = 1 + .X j := by rw [co_apply, push_of, c.πs]; exact coords_of_basis (.refl _) j
  have := (T (μ - algebraMap A _ (aug A Γ μ) - ∑ j, g j * (of A (c.s (.ofAdd (Pi.single j 1))) - 1))
    ((c.ker_co A).le (by simp [← hg, X, co_alg]))).2
  have e (j) : (c.co A μ).coeff (.single j 1) = aug A Γ (g j) := by
    rw [← hg, map_add, map_sum, Fintype.sum_eq_single j fun k h => ?_]
    · simp [MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_C, const]
    · simp [MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial, h]
  simpa [e, hδ, Algebra.algebraMap_eq_smul_one, mul, one, dir, sub_eq_zero] using this
end BasisModTorsion₂

include p in
theorem tors_le_ker (ρ : Pt O G κ) : tors O G ≤ RingHom.ker ρ := ρ.augIdeal_le_ker.2 fun a h => by
  obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) h
  exact Units.ext (iterateFrobenius_inj κ p k (by simp [iterateFrobenius_def, Pt.coe_chr, ← map_pow, hk]))

theorem of_mem_max [IsLocalRing A] (g : Γ) : of A g - 1 ∈ maximalIdeal _ := fun u => by simpa using u.map (aug A Γ)

variable [IsTopologicalGroup G]
def shift (ρ : Pt O G A) (χ : Γ →ₜ* G) : Pt O (G × Γ) (Iwasawa A Γ) := (ρ.germ Γ).pull (((ContinuousMonoidHom.id _).coprod χ⁻¹).prod (.snd _ _))

variable (ρ : Pt O G A) (χ χ' : Γ →ₜ* G)
theorem shift_of (a) : shift ρ χ (of O a) = algebraMap A _ (ρ.chr (a.1 * (χ a.2)⁻¹) : A) * of A a.2 := by
  rw [shift, Pt.pull_apply, push_of, Pt.germ_of]; rfl
theorem shift_congr (h : ∀ a, ρ.chr (χ a) = ρ.chr (χ' a)) : shift ρ χ = shift ρ χ' := Pt.pull_congr _ fun a => Units.ext <| by
  rw [← Pt.chr_pull, ← Pt.chr_pull]
  exact (shift_of ρ χ a).trans (.trans (by simp only [map_mul ρ.chr, map_inv, h]) (shift_of ρ χ' a).symm)
theorem shift_one : shift ρ 1 = ρ.germ Γ := by
  refine .trans (congrArg (ρ.germ Γ).pull ?_) (Pt.pull_id _)
  exact ContinuousMonoidHom.ext fun a => Prod.ext (show a.1 * (1 : G)⁻¹ = a.1 by simp) rfl
theorem shift_fst : (shift ρ χ).fst = ρ.map (algebraMap A _) := by
  rw [← Pt.germ_fst, shift, Pt.fst, Pt.pull_pull]
  exact congrArg _ (ContinuousMonoidHom.ext fun a => Prod.ext (show a * (χ 1)⁻¹ = a by simp) rfl)
theorem zp_shift_eq_taylor (ζ) : ((shift ρ χ).pull (χ'.prod (.id _))).zp ζ = (ρ.pull (χ' / χ)).zp.taylor ζ := by
  refine .trans ?_ (Pt.taylor_mapCoeff _ _ _)
  rw [← Pt.germ_pull_prod, shift, Pt.pull_pull, div_eq_mul_inv]; rfl
theorem taylor_one (ρ : Pt O G κ) : (ρ.pull (1 : Γ →ₜ* G)).zp.taylor = mapCoeff Γ (padicIntHom p κ) :=
  (ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _) (fun g => by rw [mapCoeff_of]; exact of_mem_max g)
    (RingHom.congr_fun ((padicIntHom_unique (RingHom.comp _ _)).trans (padicIntHom_unique (RingHom.comp _ _)).symm)) fun g => by
      simp [Pt.taylor_of]).symm

theorem BasisModTorsion₂.exists_shift (c : BasisModTorsion₂ p Γ) : ∃ w : MvPowerSeries (Fin c.n) (Iwasawa O G) ≃ₐ[Iwasawa O G] MvPowerSeries (Fin c.n) (Iwasawa O G),
    ∀ {A : Type} [CommRing A] [PComplete p A] (ρ : Pt O G A), tors O G ≤ RingHom.ker ρ →
      ∀ μ, (w (c.co _ ((Pt.univ O G).germ Γ μ))).map ρ = c.co A (shift ρ χ μ) := by
  have hp := PComplete.mem_maximalIdeal p (Iwasawa O G)
  obtain ⟨t, ht⟩ := exists_twist _ hp ((Pt.univ O G).chr.comp (χ⁻¹.comp c.s).toMonoidHom) (.of_sub_one_mem hp fun _ => of_mem_max _)
  have : (push _ c.π).toRingHom.comp (shift (.univ O G) (χ.comp (c.s.comp c.π))) = (t.toAlgHom.comp (push _ c.π)).toRingHom.comp ((Pt.univ O G).germ Γ) := by
    refine ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _) (fun g u => ?_) (fun a => ?_) fun g => ?_
    · simpa [shift_of, ↓Pt.coe_chr, Pt.univ] using (u.map (aug _ _)).map (aug O G)
    · simp [shift, Pt.pull_apply]
    · simp [shift_of, Pt.germ_of, ht, mul_assoc, show ∀ a, χ⁻¹ a = (χ a)⁻¹ from fun _ => rfl]
  refine ⟨(coords _ (.refl _)).symm.trans (t.trans (coords _ (.refl _))), fun {A} _ _ ρ h μ => ?_⟩
  rw [shift_congr ρ χ (χ.comp (c.s.comp c.π)) fun a => ?_]
  · rw [co_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.trans_apply]
    refine (congrArg (fun x => (coords _ (.refl _) x).map ρ) (RingHom.congr_fun this μ)).symm.trans ((c.map_co ρ _).trans (congrArg _ ?_))
    exact (RingHom.congr_fun ((Pt.univ O G).germ_map (Δ := Γ) ρ) _).symm
  · simpa [div_eq_one] using ρ.augIdeal_le_ker.1 h _ (χ.toMonoidHom.isOfFinOrder (c.ker (a / c.s (c.π a)) (by simp [c.πs])))

structure BasisModTorsion₂.IsWd (c : BasisModTorsion₂ p Γ) {ι : Type} (χ : ι → Γ →ₜ* G) (ζ : Iwasawa ℤ_[p] Γ) (W : WeierstrassDivisionData p (Fin c.n) ι (Iwasawa O G)) : Prop where
  w : ∀ i {A : Type} [CommRing A] [PComplete p A] (ρ : Pt O G A), tors O G ≤ RingHom.ker ρ →
    ∀ μ, (W.w i (c.co _ ((Pt.univ O G).germ Γ μ))).map ρ = c.co A (shift ρ (χ i) μ)
  z : ∀ {κ : Type} [Field κ] [CharP κ p] (ρ : Pt O G κ) i k, (W.w i (W.z k)).map ρ = c.co κ ((ρ.pull (χ k / χ i)).zp.taylor ζ)
  zeta : ∀ (κ : Type) [Field κ] [CharP κ p], W.zeta κ = c.co κ (mapCoeff Γ (padicIntHom p κ) ζ)

theorem charP_residue (A : Type) [CommRing A] [IsLocalRing A] [PComplete p A] : CharP (ResidueField A) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p A))

theorem BasisModTorsion₂.exists_wd (c : BasisModTorsion₂ p Γ) {ι : Type} [Fintype ι] (χ : ι → Γ →ₜ* G) {ζ} (h : c.red ℤ_[p] ζ ≠ 0) (m : ℕ) :
    ∃ W, c.IsWd χ ζ W ∧ W.Z = (∏ i, c.co _ ((((Pt.univ O G).germ Γ).pull ((χ i).prod (.id _))).zp ζ)) ^ m := by
  choose w hw using fun i => c.exists_shift (O := O) (χ i)
  let z (i) := (((Pt.univ O G).germ Γ).pull ((χ i).prod (.id _))).zp ζ
  have hz {κ : Type} [Field κ] [CharP κ p] (ρ : Pt O G κ) (i k) : (w i (c.co _ (z k))).map ρ = c.co κ ((ρ.pull (χ k / χ i)).zp.taylor ζ) :=
    (hw i ρ (tors_le_ker ρ) _).trans (congrArg _ (zp_shift_eq_taylor ρ _ _ ζ))
  have hζ (κ : Type) [Field κ] [CharP κ p] : ((c.co _ ζ).map PadicInt.toZMod).map (ZMod.castHom dvd_rfl κ) = c.co κ (mapCoeff Γ (padicIntHom p κ) ζ) := by
    rw [MvPowerSeries.map_map, padicIntHom_unique (RingHom.comp _ _), map_co]
  have := charP_residue (p := p) ℤ_[p]
  have ne : (c.co _ ζ).map PadicInt.toZMod ≠ 0 := fun e => h <| by
    rw [red, RingHom.comp_apply, map_co, padicIntHom_unique (residue _), ← hζ, e, map_zero]
  have pr (i) : c.red _ (z i) ≠ 0 := by
    let ρ : Pt O G _ := residue (Iwasawa O G)
    have e := zp_shift_eq_taylor ρ (χ i) (χ i) ζ
    rw [div_self', taylor_one, shift_congr ρ _ 1 fun a => (Units.ext (Ideal.Quotient.eq.2 (of_mem_max _))).trans ρ.chr.map_one.symm,
      shift_one, ← ρ.univ_map, Pt.germ_map] at e
    rw [red, RingHom.comp_apply, map_co, show mapCoeff Γ (residue _) (z i) = _ from e, ← hζ]
    exact fun h => ne (MvPowerSeries.ext fun d => (map_eq_zero (ZMod.castHom (dvd_refl p) (ResidueField (Iwasawa O G)))).1 (congrArg (MvPowerSeries.coeff d) h))
  refine ⟨⟨w, fun i => c.co _ (z i), (∏ i, c.co _ (z i)) ^ m, _, ne, pow_mem (prod_mem fun i _ => Submonoid.subset_closure (Set.mem_range_self i)) m,
    fun ρ i => by rw [hz, hζ, div_self', taylor_one], ?_⟩, ⟨hw, hz, hζ⟩, rfl⟩
  have : c.red _ ((∏ i, z i) ^ m) ≠ 0 := by rw [map_pow, map_prod]; exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => pr i)
  rw [c.red_ne, isPrimitive_iff c.π c.ker] at this
  obtain ⟨q, hq⟩ := IsPrimitive.exists_retraction (θ := push _ c.π ((∏ i, z i) ^ m)) fun n => this n.eq_zero
  rw [← map_prod, ← map_pow, co_apply]
  exact ⟨(coords _ (.refl _)).toLinearMap ∘ₗ q ∘ₗ (coords _ (.refl _)).symm.toLinearMap, fun x => by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, AlgEquiv.symm_apply_apply, hq, AlgEquiv.apply_symm_apply]⟩

end ArtinAllFields.BaseChange₃.FormalExpansion
