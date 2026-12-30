import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.BigImageIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.DualImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.GenericPrime
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields.U
namespace SplitPrimesLargeImage
variable {l : ℕ} [Fact l.Prime]

section
open EllipticTateModule ModularityOverCMFields.FrobeniusPolynomialPairs
theorem isGenericWithConjugatesIn_of_split {k F N : Fld} {ρb : Rep 2 (kl l)} {q : ℕ} (hg : L.IsDecomposedGenericPrime k ρb q) (hS : EllipticTateModule.SplC q N) : IsGenericWithConjugatesIn F N ρb := by
  obtain ⟨hp, hql, -, h12, hc⟩ := hg
  obtain ⟨P, hm, pP⟩ := EllipticTateModule.CMCurveGaloisSide.ex_P hp
  have := hm
  obtain ⟨σ, hσ⟩ := WeilDeligneTheory.ex_frob ⊥ P
  have fix : σ • P = P := (WeilDeligneTheory.frob_loc hσ).1
  have q0 : normOfPlaceUnder ⊥ P = q := card_bot hp hm pP
  have D : ∀ x : G, x * σ * x⁻¹ ∈ Gal N ∧ IsFrob ⊥ (x • P) (x * σ * x⁻¹) := fun x => by
    have q1 : normOfPlaceUnder ⊥ (x • P) = q := card_bot hp (max_x hm x) (mem_x pP x)
    refine ⟨hS _ (max_x hm x) (mem_x pP x) ?_, frob_x hσ x (CharactersWithLocalConditions.mem_Gal.2 fun y hy => by
      obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact (x * σ * x⁻¹).commutes r) (q1.trans q0.symm)⟩
    show (x * σ * x⁻¹) • (x • P) = x • P
    rw [mul_smul, mul_smul, inv_smul_smul, fix]
  have lP : (l : Zb) ∉ P := fun c => by
    have h1 := Int.natCast_dvd_natCast.1 ((int_mem hp hm pP l).1 (by simpa using c))
    exact hql ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).1 h1)
  have heb : eb l σ = (q : kl l) := by
    unfold eb
    rw [TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob inferInstance hm lP hσ, q0, map_natCast, map_natCast]
  refine ⟨σ, fun x => (D x).1, by rwa [heb], fun x s α β α' β' _ h1 h2 => ?_⟩
  rw [show s * (x * σ * x⁻¹) * s⁻¹ = (s * x) * σ * (s * x)⁻¹ by group] at h2
  rw [heb]
  exact (hc _ _ _ _ (max_x hm x) (max_x hm (s * x)) (mem_x pP x) (mem_x pP (s * x)) (D x).2 (D (s * x)).2).2
    α β α' β' h1 h2

theorem qq_eq_prime_of_split {C : ℕ} {F : Fld} [NumberField F] (h : Lrg C l F) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    GaloisComparison.qq F P = l := by
  have := nf ⊥
  rw [BigImageIrreducibility.residueCard_eq_of_local_le hP bot_le (inf_le_left.trans (h.2 P hP hl))]
  exact card_bot Fact.out hP hl
end

theorem largeUnramifiedSplitPrime_of {C : ℕ} {F : Fld} [NumberField F] (h : Lrg C l F) (b : IsAdmissibleCMField F) : LargeUnramifiedSplitPrime C l F where
  lt := h.1
  unr := fun P hP hl => (Ine_le_Dec P).trans (h.2 P hP hl)
  spl := fun P hP hl => inf_le_left.trans (h.2 P hP hl)
  deg := fun P P' hP hP' hl hl' => by rw [qq_eq_prime_of_split h hP hl, qq_eq_prime_of_split h hP' hl']
  two := by
    by_contra hn
    push Not at hn
    obtain ⟨Q, hQ, qQ⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
    have all : ∀ g : G, g ∈ Gal (kp F) := fun g => by
      have m := BigImageIrreducibility.isMaximal_galois_smul₃ g hQ
      obtain ⟨u, hu, e⟩ := hn Q (g • Q) hQ m qQ (BigImageIrreducibility.natCast_mem_galois_smul (Gal_bot g) qQ)
      have d : u⁻¹ * g ∈ Dec Q := by
        show (u⁻¹ * g) • Q = Q
        rw [mul_smul, e, inv_smul_smul]
      have := Gal_anti (inf_le_left : kp F ≤ F) (h.2 Q hQ qQ d)
      simpa using mul_mem hu this
    have e : kp F = ⊥ := le_bot_iff.1 fun x hx => mem_of_fixed fun g _ => mem_Gal.1 (all g) x hx
    have := b.2.2
    rw [e, IntermediateField.finrank_bot] at this
    omega

theorem nml {F : Fld} [NumberField F] [IsCMField F] {h x : G} (hh : h ∈ Gal (kp F)) (hx : x ∈ Gal F) :
    h * x * h⁻¹ ∈ Gal F := by
  have i2 : (Gal F).relIndex (Gal (kp F)) = 2 := PolarisedDeformation.kb.maximalReal_eq_maximalReal F ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two F
  have hN : ((Gal F).subgroupOf (Gal (kp F))).Normal := Subgroup.normal_of_index_eq_two i2
  have := hN.conj_mem ⟨x, Gal_anti (inf_le_left : kp F ≤ F) hx⟩ (by simpa [Subgroup.mem_subgroupOf] using hx) ⟨h, hh⟩
  simpa [Subgroup.mem_subgroupOf] using this

theorem two_of {F : Fld} [NumberField F] [IsCMField F] {g h : G} (hg : g ∈ Gal (kp F)) (hh : h ∈ Gal (kp F))
    (gn : g ∉ Gal F) (hn : h ∉ Gal F) : g * h ∈ Gal F := by
  have i2 : (Gal F).relIndex (Gal (kp F)) = 2 := PolarisedDeformation.kb.maximalReal_eq_maximalReal F ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two F
  exact (Subgroup.mul_mem_iff_of_index_two (H := (Gal F).subgroupOf (Gal (kp F))) i2
      (a := ⟨g, hg⟩) (b := ⟨h, hh⟩)).2 (iff_of_false gn hn)

theorem conj_notin {F : Fld} [NumberField F] [IsCMField F] {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c ∉ Gal F := by
  intro m
  obtain ⟨φ, hφ⟩ := hc
  let ψ : F →+* ℂ := φ.comp (algebraMap F Qb)
  have hr : ComplexEmbedding.IsReal ψ := by
    rw [ComplexEmbedding.isReal_iff]
    ext x
    have h := hφ (x : Qb)
    rw [mem_Gal.1 m x x.2] at h
    simpa [ψ, ComplexEmbedding.conjugate_coe_eq] using h.symm
  have h1 := IsTotallyComplex.isComplex (InfinitePlace.mk ψ)
  have h2 : (InfinitePlace.mk ψ).IsReal := ⟨ψ, hr, rfl⟩
  exact InfinitePlace.not_isReal_iff_isComplex.2 h1 h2

theorem stab {k K : Fld} [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] (hg : GalOver k K) {s h : G}
    (hs : s ∈ Gal (kp k)) (hh : h ∈ Gal K) : s * h * s⁻¹ ∈ Gal K := by
  by_cases m : s ∈ Gal k
  · exact hg.2 s m h hh
  obtain ⟨ψ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc'⟩ := CharactersWithLocalConditions.exists_conj ψ
  have hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c := ⟨ψ, hc'⟩
  have u : s * c ∈ Gal k := two_of hs (PolarisedDeformation.kb.conj_mem hc) m (conj_notin hc)
  have i : c⁻¹ * h * c ∈ Gal K := by
    simpa using nml (F := K) (inv_mem (PolarisedDeformation.kb.conj_mem hc)) hh
  have := hg.2 _ u _ i
  simpa [mul_assoc] using this

theorem gal_N {k F K : Fld} [NumberField k] [IsCMField k] [NumberField F] [IsCMField F] [NumberField K] [IsCMField K]
    (hkF : k ≤ F) (hg : GalOver k K) : GalOver (kp F) (F ⊔ K) :=
  ⟨(inf_le_left : kp F ≤ F).trans le_sup_left, fun s hs h hh => by
    rw [Gal_sup] at hh ⊢
    exact ⟨nml hs hh.1, stab hg (Gal_anti (inf_le_inf_right _ hkF) hs) hh.2⟩⟩

theorem prod_of {k F K₁ K₂ Y : Fld} (dj : LinearlyDisjointFromGalois k K₂ K₁) (hF : LinearlyDisjointFromGalois k F Y) (h₁ : K₁ ≤ Y) (h₂ : K₂ ≤ Y) (hkF : k ≤ F)
    (hk : k ≤ K₂) (g : G) (hg : g ∈ Gal F) : ∃ a ∈ Gal (F ⊔ K₁), ∃ b ∈ Gal (F ⊔ K₂), g = a * b := by
  obtain ⟨h, hK, e⟩ := dj g⁻¹ (inv_mem (Gal_anti hkF hg))
  obtain ⟨h', hF', e'⟩ := hF h (Gal_anti hk hK)
  have y1 := Gal_anti h₁ e'
  have y2 := Gal_anti h₂ e'
  have b2 : h' ∈ Gal K₂ := by simpa using mul_mem hK (inv_mem y2)
  have a1 : g * h' ∈ Gal K₁ := by simpa [mul_assoc] using mul_mem (inv_mem e) (inv_mem y1)
  refine ⟨g * h', ?_, h'⁻¹, ?_, by group⟩
  · rw [Gal_sup]; exact ⟨mul_mem hg hF', a1⟩
  · rw [Gal_sup]; exact Subgroup.mem_inf.2 ⟨inv_mem hF', inv_mem b2⟩

theorem res_mid {k M L' : Fld} {r : Rep 2 (ZMod l)} (h : TotallyRealModularity.IsBigResidualCyclotomicDet k r) (h' : TotallyRealModularity.IsBigResidualCyclotomicDet L' r) (a : Gal L' ≤ Gal M)
    (b : Gal M ≤ Gal k) : TotallyRealModularity.IsBigResidualCyclotomicDet M r :=
  ⟨⟨fun x hx y hy => h.fz.1 x (b hx) y (b hy), let ⟨N, f, e⟩ := h.fz.2; ⟨N, f, fun g hg => e g ⟨b hg.1, hg.2⟩⟩⟩,
    fun g hg => h.det g (b hg), fun s hs => let ⟨g, m, e⟩ := h'.full s hs; ⟨g, a m, e⟩⟩

theorem img_mid {k M L' : Fld} {r : Rep 2 (ZMod l)} {R : Rep 2 (Ol l)} (h : TotallyRealModularity.IsBigResidualCyclotomicDet k r) (d : TotallyRealModularity.DualRed (Gal k) R r)
    (h' : TotallyRealModularity.IsBigResidualCyclotomicDet L' r) (a : Gal L' ≤ Gal M) (b : Gal M ≤ Gal k) : ImA M (red R) :=
  ModelFieldAutomorphy.imG l M r R (res_mid h h' a b) (let ⟨i, X, e⟩ := d; ⟨i, X, fun g hg => e g (b hg)⟩)

theorem poly_of {R : Rep 2 (Ol l)} {ι : Ql l ≃+* ℂ} {φ : G} {H : ℂ[X]}
    (hf : (gen R φ⁻¹).val.charpoly.map ι.toRingHom = H) : ∃ A : (Ol l)[X],
    (A.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = H ∧ A.map (residue (Ol l)) = (red R φ⁻¹).val.charpoly := by
  refine ⟨(R φ⁻¹).val.charpoly, ?_, ?_⟩
  · rw [← hf, ← Matrix.charpoly_map]; rfl
  · rw [← Matrix.charpoly_map]; rfl

end SplitPrimesLargeImage
end ModularityOverCMFields.U
