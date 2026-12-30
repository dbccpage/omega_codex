import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.SubsequentRank
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.LowRank
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.MovedStalk
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Stalk
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1
open ArtinSoluble ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev Iwasawa ArtinAllFields.CyclicPatchedModules IsLocalRing ArtinAllFields.EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Pa : Patched E O} {Th : Theory E O}
  {S : F.Lev} {n : ℕ} {j : Fin (n + 1)}

def Vals (σ : Spot Th S j) [PComplete p σ.B] (z : List (S.LevelClassGroup → S.𝔸 O (j + 1))) (e : ℕ → Bool) (y : (ℕ → S.𝔸 O (n + 2)) →+* σ.B) : Prop :=
  (∃ μ u, IsUnit u ∧ Pa.IsThetaZetaMeasure z e (.id _) y j.succ μ ∧
      μ - u * specialPointMeasure σ ∈ (RingHom.ker σ.π ⊔ (tors O (S.Tor (n + 2))).map σ.δ).map (algebraMap σ.B (Iwasawa σ.B S.LevelClassGroup)) ⊔ tors σ.B S.LevelClassGroup) ∧
    ∀ i : Fin (n + 1), j < i → ∃ μ u, IsUnit u ∧ Pa.IsThetaZetaMeasure z e (.id _) y i.succ μ ∧
      μ - u * ((σ.δ.pull (S.glob i.castSucc / S.glob i.succ)).zp).taylor S.zeta ∈
        (RingHom.ker σ.π).map (algebraMap σ.B (Iwasawa σ.B S.LevelClassGroup)) ⊔ tors σ.B S.LevelClassGroup

theorem point_good (H : IsReal Pa Th) (σ : Spot Th S j) [PComplete p σ.B] {z : List (S.LevelClassGroup → S.𝔸 O (j + 1))} (e : ℕ → Bool)
    {y : (ℕ → S.𝔸 O (n + 2)) →+* σ.B} (hy : base y = σ.δ) (ul : IsUltra σ.δ.centre y)
    (hz : Pa.IsSeedWord (.id _) (σ.δ.pull (head S (j + 1) _)).centre z) {R : Type} [CommRing R] [IsLocalRing R]
    (g : σ.B →+* R) (𝔥 : Ideal σ.Λ) [𝔥.IsPrime] [PComplete p 𝔥.ResidueField] (hp : (p : σ.Λ) ∈ 𝔥)
    (d : IsFibreTaylorCondition S (mapCoeff S.LevelClassGroup ((algebraMap σ.Λ 𝔥.ResidueField).comp σ.π) (specialPointMeasure σ)))
    (cen : (maximalIdeal R).comap g = 𝔥.comap σ.π) (vals : Vals (Pa := Pa) σ z e y) :
    Pa.IsGoodPt z e (.id _) (g.comp y) := by
  have := σ.stalk.cnl
  have ulh := isUltra_comap ul (push O (head S (j + 1) (n + 2))).toRingHom
  refine { large := σ.large, par := ⟨.id _, fun _ => rfl⟩, pos := j.1.succ_pos, le := by omega
           ultra := ⟨_, hz, ?_⟩, global := ?_, on := ?_, simple := ?_ }
  · exact isUltra_comap (isUltra_comp ul g) (push O (head S (j + 1) (n + 2))).toRingHom
  · have e₁ : base (g.comp y) = σ.δ.map g := by rw [base, RingHom.comp_assoc, ← hy]; rfl
    refine (eisFrom_le σ hp).trans (le_of_eq ?_)
    rw [e₁, Pt.pull_id, ← cen, Ideal.comap_comap]; rfl
  · let δh : S.Tor (j + 1) →ₜ* S.Tor (n + 2) := (ContinuousMonoidHom.id _).comp (head S (j + 1) _)
    have hb : (base y).pull δh = σ.δ.pull (head S (j + 1) _) := by rw [hy]; rfl
    have near : S.Near ((base y).pull δh) := hb ▸ Sh.near_low σ.eis_le σ.sp1
    have hc : ((base y).pull δh).centre = (σ.δ.pull (head S (j + 1) _)).centre := by rw [hb]
    have le := hat_le_sheet H.imports H.gives H.partI σ.large e hz (δ := δh) ulh hc near
    show ¬ Pa.LowVal z e δh (((residue R).comp g).comp y) 0 1
    refine not_lowVal H.imports σ.large e ⟨_, hz, ulh⟩ _ ?_
    refine (lowestRankIdeal_eq_hat H.imports σ.large e hz (δ := δh) ulh hc).trans_le ?_
    refine le.trans fun r hr => (residue_eq_zero_iff _).2 ?_
    rw [hb] at hr
    have hk : r ∈ RingHom.ker σ.π := σ.ker ▸ Ideal.mem_sup_left (Ideal.mem_sup_left hr)
    have : r ∈ 𝔥.comap σ.π := by rw [Ideal.mem_comap, hk]; exact zero_mem _
    rwa [← cen] at this
  · have U : MovedPoints.IsUltraMove Pa z ((ContinuousMonoidHom.id _).comp (head S (j + 1) (n + 2))) y := MovedPoints.IsUltraMove.mk H.imports σ.large ⟨_, hz, ulh⟩
    let gK := (residue R).comp g
    have kg : RingHom.ker gK = 𝔥.comap σ.π := by rw [← cen, ← RingHom.comap_ker, ker_residue]
    have pK : (p : ResidueField R) = 0 := by
      rw [← map_natCast gK, ← RingHom.mem_ker, kg, Ideal.mem_comap, map_natCast]; exact hp
    have : PComplete p (ResidueField R) := .of_isNilpotent ⟨1, by rw [pow_one, pK]⟩
    have kπ : RingHom.ker σ.π ≤ RingHom.ker gK := kg ▸ fun r hr => by rw [Ideal.mem_comap, hr]; exact zero_mem _
    let φ : σ.Λ →+* ResidueField R := RingHom.liftOfSurjective σ.π σ.onto ⟨gK, kπ⟩
    have φπ : φ.comp σ.π = gK := RingHom.liftOfSurjective_comp σ.π σ.onto ⟨gK, kπ⟩
    have kφ : RingHom.ker φ = 𝔥 := by
      ext r
      obtain ⟨b, rfl⟩ := σ.onto r
      rw [RingHom.mem_ker, ← RingHom.comp_apply, φπ, ← RingHom.mem_ker, kg, Ideal.mem_comap]
    let ι : 𝔥.ResidueField →+* ResidueField R := Ideal.ResidueField.lift 𝔥 φ kφ.ge fun r hr =>
      isUnit_iff_ne_zero.2 fun h0 => hr (kφ ▸ h0)
    have ιφ : ι.comp (algebraMap σ.Λ 𝔥.ResidueField) = φ := RingHom.ext fun r => Ideal.ResidueField.lift_algebraMap 𝔥 φ kφ.ge
      (fun r hr => isUnit_iff_ne_zero.2 fun h0 => hr (kφ ▸ h0)) r
    have d' : IsFibreTaylorCondition S (mapCoeff S.LevelClassGroup gK (specialPointMeasure σ)) := by
      rw [← φπ, ← ιφ, RingHom.comp_assoc, ← mapCoeff_mapCoeff]
      have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 pK
      have : CharP 𝔥.ResidueField p := ι.charP ι.injective p
      exact (MovedPoints.isFibreTaylorCondition_mapCoeff_iff (p := p) (S := S) ι _).2 d
    intro i hi
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x := i) (fun h => by subst h; simp at hi)
    refine ⟨this, ?_⟩
    rcases (show j ≤ i by change j.1 ≤ i.1; simp at hi; omega).eq_or_lt with rfl | lt
    · obtain ⟨μ, u, hu, hμ, m⟩ := vals.1
      refine ⟨_, U.isL_mapCoeff hμ gK, isFibreTaylorCondition_mapCoeff_of_congr pK gK (sup_le kπ (Ideal.map_le_iff_le_comap.2 (augIdeal_le.2 fun t ht => ?_))) hu m d'⟩
      obtain ⟨k, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) ht
      have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 pK
      rw [Ideal.mem_comap, RingHom.mem_ker, map_sub, map_one, map_sub, map_one]
      refine eq_zero_of_pow_eq_zero (n := p ^ k) ?_
      rw [sub_pow_char_pow, one_pow, ← map_pow, ← map_pow, ← map_pow, e, map_one, map_one, map_one, sub_self]
    · obtain ⟨μ, u, hu, hμ, m⟩ := vals.2 i lt
      refine ⟨_, U.isL_mapCoeff hμ gK, ?_⟩
      rw [← φπ]
      exact isD_mapCoeff_of_unit_mul_zeta σ pK φ lt hu (I := RingHom.ker σ.π) (φπ ▸ kπ) m

end ArtinAllFields.CyclicPatchedModules.S1
