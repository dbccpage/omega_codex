import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
noncomputable section
namespace TotallyRealModularity.OrdinaryLocalFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb}

theorem cris_c1 (fd : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {ψ : G → (Ol l)ˣ}
    (r : IsRep (loc F P) (PolarisedDeformation.c1 ψ)) (u : ∀ g ∈ Ine P ⊓ Gal F, ψ g = 1) :
    PadicHodge.D.cris 1 l F P (PolarisedDeformation.c1 ψ) ∧ PadicHodge.D.dR 1 l F P (PolarisedDeformation.c1 ψ) fun _ => {0} := by
  have hL := PadicHodge.local_admissibility_laws l
  have hT := PadicHodge.trans l
  have key : ∀ j, PadicHodge.Ind j P → PadicHodge.Crys (PadicHodge.localGaloisComap j F P) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ)) ∧
      ∀ γ, PadicHodge.HasHT (PadicHodge.localGaloisComap j F P) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ)) γ (Multiset.replicate 1 0) := fun j hj =>
    hL.unr 1 _ _ ((hT.rep 1 P j F _ hj fd).1 r) fun g hg d => by
      have m : PadicHodge.res j g ∈ Ine P ⊓ Gal F := ⟨(hT.ine P j g hj).2 d, (Subgroup.mem_inf.1 hg).2⟩
      show gen (PolarisedDeformation.c1 ψ) (PadicHodge.res j g) = 1
      have : PolarisedDeformation.c1 ψ (PadicHodge.res j g) = 1 := Units.ext (by
        rw [TensorProductLifting.diagonalCharacters_val₂, u _ m]; simp)
      rw [gen, this, map_one]
  exact ⟨⟨⟨fd, hP, hl, r⟩, fun j hj => (key j hj).1⟩, ⟨⟨fd, hP, hl, r⟩, fun j hj =>
    ⟨hL.cris_dR _ _ _ (key j hj).1, by simpa using (key j hj).2 1⟩⟩⟩

theorem box_twist (t : At l F P) {σ σ' : Rep 2 (Ol l)} {ψ : G → (Ol l)ˣ} (i1 : IsRep (loc F P) σ)
    (i2 : IsRep (loc F P) σ') (i3 : IsRep (loc F P) (PolarisedDeformation.c1 ψ)) (u : ∀ g ∈ Ine P ⊓ Gal F, ψ g = 1)
    (h : ∀ g ∈ loc F P, (gen σ g).val = ((ψ g : Ol l) : Ql l) • (gen σ' g).val)
    (hb : TameTaylorWilesSystems.Box 2 1 F P σ') : TameTaylorWilesSystems.Box 2 1 F P σ := by
  obtain ⟨c, d⟩ := cris_c1 t.1 t.2.1 t.2.2 i3 u
  obtain ⟨c₁, M, dM, bd⟩ := hb
  have ht : ∀ g ∈ loc F P, TensorProductLifting.tw σ' ψ g = σ g := fun g hg => Units.ext (by
    ext a b
    have h1 := congrFun (congrFun (h g hg) a) b
    rw [tw_val]
    exact h1.symm)
  have i4 : IsRep (loc F P) (TensorProductLifting.tw σ' ψ) :=
    ⟨fun a ha b hb => by rw [ht _ ((loc F P).mul_mem ha hb), ht a ha, ht b hb, i1.1 a ha b hb],
      i1.2.congr fun g hg => by simp only [gen, ht g hg]⟩
  have b' : TameTaylorWilesSystems.Box 2 1 F P (TensorProductLifting.tw σ' ψ) := ⟨DworkFamily.ClearedFamilyPolarisation.cris_tw PolarisedDeformation.K.sim t i2 i3 c₁ c, _, DworkFamily.ClearedFamilyPolarisation.deRham_twist_weights_sum PolarisedDeformation.K.sim t i2 i3 dM d,
    fun j hj a ha => bd j hj a (by simpa [PolarisedDeformation.multisetSumset] using ha)⟩
  exact PolarisedDeformation.th3.box_iso t i4 i1 ⟨1, fun g hg => by rw [one_mul, inv_one, mul_one, gen, gen, ht g hg]⟩ b'

theorem emb_fin (fK : FiniteDimensional ℚ F) (P : Ideal Zb) : (PerfectRingCohomology.Emb l F P).Finite := by
  have : Finite (F →+* Ql l) := Finite.of_equiv _ (RingHom.equivRatAlgHom (R := F) (S := Ql l)).symm
  exact Set.toFinite _

theorem deg_pos (fK : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : 1 ≤ PerfectRingCohomology.deg l F P := by
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P hP hl
  exact (Set.ncard_pos (emb_fin fK P)).2 ⟨j.comp (algebraMap F Qb), j, hj, fun _ => rfl⟩

theorem residue_cyclotomic_mul_det_dual (A : CompleteNoetherianLocalAlgebra E) (i : ZMod l →+* kl l) {H : Subgroup G} {r : Rep 2 (ZMod l)}
    (h : ∀ g ∈ H, (r g).val.det = eb l g) : ∀ g ∈ H, rs E (integralCyclotomicChar E g) * (KhareWintenbergerLifts.dl i r g).val.det = 1 := fun g hg => by
  have e1 : (KhareWintenbergerLifts.dl i r g).val.det = i ((r g)⁻¹.val).det := by
    have : (KhareWintenbergerLifts.dl i r g).val = (((r g)⁻¹.val)ᵀ).map i := rfl
    rw [this, ← Matrix.det_transpose ((r g)⁻¹.val), i.map_det]
    rfl
  have e2 : (r g).val.det * ((r g)⁻¹.val).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [e1, residue_cyclotomic_eq_modCyclotomic A i, ← h g hg, ← map_mul, e2, map_one]

theorem locLOf : KhareWintenbergerLifts.T.LocLOf := by
  intro hFL hBR hBE hDE hRe hCr
  obtain ⟨C₁, hC₁⟩ := hFL 2 1
  obtain ⟨C₂, hC₂⟩ := hCr
  refine ⟨max (max C₁ C₂) 2, fun l _ E F P i r R ρ hC fdF hP hl hdec fd lar hr hdet hord hU => ?_⟩
  have h1 : C₁ < l := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hC
  have h2 : C₂ < l := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hC
  have hl2 : l ≠ 2 := (lt_of_le_of_lt (le_max_right _ _) hC).ne'
  have t : At l F P := ⟨fdF, hP, hl⟩
  obtain ⟨⟨σ₀, hσ₀, cσ₀, dσ₀⟩, hdet1⟩ := hC₂ l F P i r h2 fdF hP hl hdec hr hdet hord
  have sit : PerfectRingCohomology.UniversalLiftingRingData F P E _ R ρ := ⟨t, fd, lar, hU⟩
  obtain ⟨J, qJ, -⟩ := hBR 2 l F P E _ R ρ 1 sit
  have hpt : ∀ (x : Pt R) σ, IsPt (loc F P) ρ (x : R.R →+* Ql l) σ → (x ∈ V R J ↔ TameTaylorWilesSystems.Box 2 1 F P σ) :=
    fun x σ hx => qJ.pts x σ hx
  have hex : ∀ x : Pt R, ∃ σ, IsPt (loc F P) ρ (x : R.R →+* Ql l) σ := fun x =>
    ((ptInt l E R x fd).2.2 2 _ _ ρ hU.1).1
  have hlift : ∀ (x : Pt R) σ, IsPt (loc F P) ρ (x : R.R →+* Ql l) σ → σ ∈ Lifts (loc F P) (KhareWintenbergerLifts.dl i r) :=
    fun x σ hx => ((ptInt l E R x fd).2.2 2 _ _ ρ hU.1).2 σ hx
  have hbox0 : TameTaylorWilesSystems.Box 2 1 F P σ₀ := ⟨cσ₀, _, dσ₀, fun j _ a ha => by
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
    have := b.2
    exact ⟨by positivity, by norm_cast; omega⟩⟩
  obtain ⟨y₀, py₀, -⟩ := (LocalLiftingRing.regIff alg l 2 E (loc F P) _ R ρ fd (LocalLiftingRing.goodLoc l F P Fact.out fdF hP) hU).1 σ₀ hσ₀
  have hZne : (V R J).Nonempty := ⟨y₀, (hpt y₀ σ₀ py₀).2 hbox0⟩
  have hZe : V R J = {y : Pt R | ∃ σ, IsPt (loc F P) ρ (y : R.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box 2 1 F P σ} := by
    ext x; obtain ⟨σ, hσ⟩ := hex x
    exact ⟨fun h => ⟨σ, hσ, (hpt x σ hσ).1 h⟩, fun ⟨σ', a, b⟩ => (hpt x σ' a).2 b⟩
  obtain ⟨hG, μ, hμ, hdR⟩ := hC₁ l E F P _ R ρ _ h1 t hdec fd hU hZe hZne
  have L := BreuilKisin.deformationRing_hypotheses_holds.L
  have hη : ∀ σ ∈ Lifts (loc F P) (KhareWintenbergerLifts.dl i r), TameTaylorWilesSystems.Box 2 1 F P σ → PadicHodge.D.dR 2 l F P σ (PerfectRingCohomology.eta l 2) := fun σ hσ hb => by
    have e1 := (L.uniq 2 l F P σ₀ _ _ t hσ₀.1 dσ₀).1 (hdR σ₀ hσ₀ hbox0)
    exact (L.uniq 2 l F P σ _ _ t hσ.1 (hdR σ hσ hb)).2 fun j hj => (e1 j hj).symm
  have hV : V R (van R (V R J)) = V R J := PolarisedDeformation.th3.V_van J
  have qD : IsQuot (loc F P) R ρ (PadicHodge.D.S F F P (PerfectRingCohomology.eta l 2)) (van R (V R J)) := by
    refine ⟨(Ideal.isRadical_iff_quotient_reduced _).1 fun r ⟨n, hn⟩ => PolarisedDeformation.ca1.mem_van.2 fun y hy =>
      eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact PolarisedDeformation.ca1.mem_van.1 hn y hy), PolarisedDeformation.th3.quotientEllTorsionFree_van _, fun x σ hx => ?_⟩
    change x ∈ V R (van R (V R J)) ↔ _
    rw [hV, hpt x σ hx]
    refine ⟨fun hb => ⟨hη σ (hlift x σ hx) hb, hb.1⟩, fun hs => ⟨hs.2, _, hs.1, fun j _ z hz => ?_⟩⟩
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hz
    have := b.2
    exact ⟨by positivity, by norm_cast; omega⟩
  have hPr : (van R (V R J)).IsPrime := PolarisedDeformation.ca1.van_prime hG
  have hB := hBE 2 l F P E _ R ρ J _ sit qJ qD
  have hk := hDE 2 l F P E _ R ρ _ _ sit qD _ ⟨⟨hPr, le_rfl⟩, fun _ h _ => h.2⟩
  have hdeg := deg_pos (l := l) fdF hP hl
  have hk6 : ((4 + 2 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R (van R (V R J)) := by
    rw [hk, hB.1]
    have : 4 + 2 ≤ 2 ^ 2 + PerfectRingCohomology.deg l F P * (2 * (2 - 1) / 2) + 1 := by
      norm_num; omega
    exact_mod_cast this
  have hres := residue_cyclotomic_mul_det_dual R i hdet
  have hIH : ∀ σ ∈ Ine P ⊓ Gal F, σ ∈ loc F P := fun σ hσ => ⟨Ideal.inertia_le_stabilizer P hσ.1, hσ.2⟩
  have hI : KhareWintenbergerLifts.dI (Ine P ⊓ Gal F) R ρ ≤ van R (V R J) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    refine mem_van.2 fun y hy => ?_
    obtain ⟨σ, hσ⟩ := hex y
    have e1 := hdet1 σ (hlift y σ hσ) ((hpt y σ hσ).1 hy) g hg.1
    have e2 : y (ρ g).val.det = (gen σ g).val.det := by
      have := (y : R.R →+* Ql l).map_det (ρ g).val
      rw [← hσ g (hIH g hg)]
      exact this
    have e3 : y (algebraMap _ R.R (integralCyclotomicChar E g)) = eps l g := y.commutes _
    rw [map_sub, map_mul, map_one, e2, e3, e1, sub_self]
  obtain ⟨Z₀, g0, k0, d0, c0⟩ := hRe l E F P _ R ρ _ 4 hl2 fdF hP fd hU hres hG hk6 hI
  refine ⟨Z₀, g0, by simpa using k0, d0, ?_⟩
  have hJZ : J ≤ van R Z₀ := fun r hr => mem_van.2 fun y hy => by
    obtain ⟨y₁, hy₁, ψ, hψ, hu, he⟩ := c0 y hy
    obtain ⟨σ₁, p₁⟩ := hex y₁
    obtain ⟨σ₂, p₂⟩ := hex y
    have hb : TameTaylorWilesSystems.Box 2 1 F P σ₂ := box_twist t (hlift _ _ p₂).1 (hlift _ _ p₁).1 hψ hu (fun g hg => by
      rw [← p₂ g hg, ← p₁ g hg]; exact he g hg) ((hpt y₁ σ₁ p₁).1 hy₁)
    exact (hpt y σ₂ p₂).2 hb hr
  intro y hy σ hσ
  exact (hpt y σ hσ).1 fun r hr => hy (hJZ hr)

end TotallyRealModularity.OrdinaryLocalFamily
end
end
section
namespace TotallyRealModularity
theorem retr : KhareWintenbergerLifts.T.Retr := OrdinaryLocalFamily.retr
theorem locAOf' : KhareWintenbergerLifts.T.LocAOf' := OrdinaryLocalFamily.locAOf'
theorem locLOf : KhareWintenbergerLifts.T.LocLOf := OrdinaryLocalFamily.locLOf
end TotallyRealModularity
end
