import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open AutomorphicComparison (Rp GLv)
namespace Up
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem mem_pullbackSubmodule_iff {e : RamanujanSelberg.G K n ≃ₜ* GK K n} {U : Submodule ℂ (Fa K n)} {f : AdelicFunction K n} :
    f ∈ pl e U ↔ ∃ φ ∈ U, f = φ ∘ e := by
  constructor
  · rintro ⟨φ, h, rfl⟩
    exact ⟨φ, h, rfl⟩
  · rintro ⟨φ, h, rfl⟩
    exact ⟨φ, h, rfl⟩

theorem pullbackSubmodule_bot_eq_bot (e : RamanujanSelberg.G K n ≃ₜ* GK K n) : pl e (⊥ : Submodule ℂ (Fa K n)) = ⊥ := Submodule.map_bot _

theorem lie_zero {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (X) : lieDerivativeAlong j X (0 : Fa K n) = 0 := by
  funext g
  show deriv (fun _ : ℝ => (0 : ℂ)) 0 = 0
  simp

theorem bot_isAdelicLieCompactSubmodule : IsAdelicLieCompactSubmodule (⊥ : Submodule ℂ (Fa K n)) := by
  intro φ hφ
  rw [Submodule.mem_bot] at hφ
  subst hφ
  refine ⟨⟨fun w X => ?_, fun w => ⟨fun X => ?_, fun X => ?_⟩⟩, fun k _ => ?_, fun h => ?_⟩
  · rw [lie_zero]; exact Submodule.zero_mem _
  · rw [lie_zero]; exact Submodule.zero_mem _
  · rw [lie_zero]; exact Submodule.zero_mem _
  · rw [SymplecticTransfer.rightTranslate_zero]; exact Submodule.zero_mem _
  · rw [SymplecticTransfer.rightTranslate_zero]; exact Submodule.zero_mem _

theorem irreducibleSubquotient_bot_of_irreducible {V : Submodule ℂ (Fa K n)} (h : IsIrreducibleAdelicModule V) : IsIrreducibleAdelicSubquotient ⊥ V :=
  ⟨bot_isAdelicLieCompactSubmodule, h.1, bot_lt_iff_ne_bot.2 h.2.1, fun U hU _ hl => by
    rcases h.2.2 U hl hU with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'⟩

theorem irreducible_of_irreducibleSubquotient_bot {V : Submodule ℂ (Fa K n)} (h : IsIrreducibleAdelicSubquotient ⊥ V) : IsIrreducibleAdelicModule V :=
  ⟨h.2.1, (bot_lt_iff_ne_bot.1 h.2.2.1), fun Q hl hQ => h.2.2.2 Q hQ bot_le hl⟩

theorem rep_of {e : RamanujanSelberg.G K n ≃ₜ* GK K n} {W V : Submodule ℂ (Fa K n)}
    (h1 : ∀ φ : Fa K n, IsAut (φ ∘ e) ↔ Pre φ ∧ IsCapelliFinite φ) (hi : IrrSub (pl e W) (pl e V) ↔ IsIrreducibleAdelicSubquotient W V)
    (h : IsRep W V) : ∃ ρ : Rep K n, ρ.W = pl e W ∧ ρ.V = pl e V :=
  ⟨{ V := pl e V, W := pl e W, irr := hi.2 h.1, aut := fun f hf => by
      obtain ⟨φ, hφ, rfl⟩ := mem_pullbackSubmodule_iff.1 hf
      exact (h1 φ).2 (h.2 φ hφ) }, rfl, rfl⟩

theorem asUpR : E0 → E1 → E2 → U1 → U2 → U4 → TwP → U5 → UpR := by
  intro h0 h1 h2 hU1 hU2 hU4 hT hU5 K _ _ n e he hn π
  obtain ⟨hC, hZ, -⟩ := hU5 hU1 hU2 hU4 hT K n hn π
  have H2 := (h2 h0 K n e he).2 ⊥ (fin π)
  have hr : IsRep ⊥ (fin π) := ⟨irreducibleSubquotient_bot_of_irreducible hC.1, fun φ hφ => ⟨(hC.2 φ hφ).1, hZ φ hφ⟩⟩
  obtain ⟨ρ, hW, hV⟩ := rep_of (fun φ => (h1 h0 K n e he φ).2.1) H2.2.1 hr
  exact ⟨ρ, hW.trans (pullbackSubmodule_bot_eq_bot e), hV⟩

theorem asDnP : E0 → E1 → E2 → CuspidalModuleIsFiniteVectors → DnR := by
  intro h0 h1 h2 hD K _ _ n e he ρ hc
  obtain ⟨hn, hW, hcu⟩ := hc
  have H2 := h2 h0 K n e he
  obtain ⟨V, hV⟩ := H2.1 ρ.V
  have hI : IsIrreducibleAdelicSubquotient ⊥ V := ((H2.2 ⊥ V).2.1).1 (by
    rw [pullbackSubmodule_bot_eq_bot, ← hV, ← hW]; exact ρ.irr)
  have hP : ∀ φ ∈ V, (Pre φ ∧ IsCapelliFinite φ) ∧ IsCuspidalFunction φ := fun φ hφ => by
    have hm : φ ∘ e ∈ ρ.V := hV ▸ mem_pullbackSubmodule_iff.2 ⟨φ, hφ, rfl⟩
    have H1 := h1 h0 K n e he φ
    have ha := H1.2.1.1 (ρ.aut _ hm)
    exact ⟨ha, (H1.2.2.2 ha.1).1 (hcu _ hm)⟩
  obtain ⟨π, hπ⟩ := hD K n hn V ⟨irreducible_of_irreducibleSubquotient_bot hI, fun φ hφ => ⟨(hP φ hφ).1.1, (hP φ hφ).2⟩⟩
    fun φ hφ => (hP φ hφ).1.2
  exact ⟨π, hW, hV.trans (by rw [hπ])⟩

theorem hecke_eq_sum_rightTranslate {v : Pl K} {t : GLv (Fin n) v}
    (hf : (MulAction.orbit (RamanujanSelberg.KO v n) (t : _ ⧸ RamanujanSelberg.KO v n)).Finite) (φ : Fa K n) :
    hk v t φ = ∑ h ∈ hf.toFinset, rt (finitePlaceEmbeddingGL v h.out) φ := by
  funext g
  rw [hk, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_apply]
  rfl

theorem rightTranslate_finitePlace_mem {U : Submodule ℂ (Fa K n)} (h : IsAdelicLieCompactSubmodule U) {φ : Fa K n} (hφ : φ ∈ U) (v : Pl K) (g : GLv (Fin n) v) :
    rt (finitePlaceEmbeddingGL v g) φ ∈ U := (h φ hφ).2.2 _

theorem avg {V W : Submodule ℂ (Fa K n)} (hV : IsAdelicLieCompactSubmodule V) {v : Pl K} {ψ : Fa K n} (hψ : ψ ∈ V) (hW : IsAdelicLieCompactSubmodule W)
    (hl : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U ψ)
    (hq : ∀ k ∈ RamanujanSelberg.KO v n, rt (finitePlaceEmbeddingGL v k) ψ - ψ ∈ W) :
    ∃ ψ' ∈ V, ψ' - ψ ∈ W ∧ ∀ k ∈ RamanujanSelberg.KO v n, rt (finitePlaceEmbeddingGL v k) ψ' = ψ' := by
  obtain ⟨U, hUo, hU⟩ := hl
  have hKO : RamanujanSelberg.KO v n = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := (RamanujanSelberg.hkL K n v).1
  have hc : IsCompact (RamanujanSelberg.KO v n : Set (GLv (Fin n) v)) := hKO ▸ SymplecticTransfer.integralGLSubgroup_compact
  have : CompactSpace (RamanujanSelberg.KO v n) := isCompact_iff_compactSpace.1 hc
  let f : RamanujanSelberg.KO v n →* GF K n := (MonoidHom.snd _ _).comp ((finitePlaceEmbeddingGL v).comp (RamanujanSelberg.KO v n).subtype)
  have hfc : Continuous f := continuous_snd.comp ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).comp continuous_subtype_val)
  let S : Subgroup (RamanujanSelberg.KO v n) := U.comap f
  have hSo : IsOpen (S : Set (RamanujanSelberg.KO v n)) := hUo.preimage hfc
  have hfin : Finite (RamanujanSelberg.KO v n ⧸ S) := Subgroup.quotient_finite_of_isOpen S hSo
  have := Fintype.ofFinite (RamanujanSelberg.KO v n ⧸ S)
  let F : RamanujanSelberg.KO v n → Fa K n := fun k => rt (finitePlaceEmbeddingGL v k.1) ψ
  have hF1 : ∀ s ∈ S, rt (finitePlaceEmbeddingGL v (s : RamanujanSelberg.KO v n).1) ψ = ψ := fun s hs => by
    funext g
    exact hU _ hs g
  have hFe : ∀ x y : RamanujanSelberg.KO v n, x⁻¹ * y ∈ S → F x = F y := fun x y h => by
    have e : y = x * (x⁻¹ * y) := by group
    show rt (finitePlaceEmbeddingGL v x.1) ψ = rt (finitePlaceEmbeddingGL v y.1) ψ
    rw [e, Subgroup.coe_mul, map_mul, ← SymplecticTransfer.rightTranslate_rightTranslate, hF1 _ h]
  let G : (RamanujanSelberg.KO v n ⧸ S) → Fa K n := fun q => F q.out
  have hG : ∀ k : RamanujanSelberg.KO v n, ∀ q, rt (finitePlaceEmbeddingGL v k.1) (G q) = G (k • q) := fun k q => by
    have e1 : rt (finitePlaceEmbeddingGL v k.1) (G q) = F (k * q.out) := by
      show rt (finitePlaceEmbeddingGL v k.1) (rt (finitePlaceEmbeddingGL v q.out.1) ψ) = rt (finitePlaceEmbeddingGL v (k * q.out).1) ψ
      rw [Subgroup.coe_mul, map_mul, SymplecticTransfer.rightTranslate_rightTranslate]
    rw [e1]
    refine hFe _ _ (QuotientGroup.eq.1 ?_)
    rw [QuotientGroup.out_eq']
    have e2 : ((k * q.out : RamanujanSelberg.KO v n) : RamanujanSelberg.KO v n ⧸ S) = k • ((q.out : RamanujanSelberg.KO v n) : RamanujanSelberg.KO v n ⧸ S) := rfl
    rw [e2, QuotientGroup.out_eq']
  have hN : (Fintype.card (RamanujanSelberg.KO v n ⧸ S) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Fintype.card (RamanujanSelberg.KO v n ⧸ S) : ℂ)⁻¹ • ∑ q, G q, ?_, ?_, ?_⟩
  · exact V.smul_mem _ (V.sum_mem fun q _ => rightTranslate_finitePlace_mem hV hψ v _)
  · have e : (Fintype.card (RamanujanSelberg.KO v n ⧸ S) : ℂ)⁻¹ • ∑ q, G q - ψ =
        (Fintype.card (RamanujanSelberg.KO v n ⧸ S) : ℂ)⁻¹ • ∑ q, (G q - ψ) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ hN, one_smul]
    rw [e]
    exact W.smul_mem _ (W.sum_mem fun q _ => hq _ q.out.2)
  · intro k hk
    rw [SymplecticTransfer.rightTranslate_smul, SymplecticTransfer.rightTranslate_sum]
    congr 1
    rw [← Equiv.sum_comp (MulAction.toPerm (⟨k, hk⟩ : RamanujanSelberg.KO v n)) G]
    exact Finset.sum_congr rfl fun q _ => hG ⟨k, hk⟩ q

theorem sat_tr {V₀ V₁ W V : Submodule ℂ (Fa K n)} (h1 : IsIrreducibleAdelicSubquotient V₀ V₁) (h2 : IsRep W V) (hI : IsAdelicSubquotientIso V₀ V₁ W V)
    {v : Pl K} {a : Multiset ℂ} (h : HasSubquotientSatakeParameter V₀ V₁ v a) : HasSubquotientSatakeParameter W V v a := by
  obtain ⟨T, hTV, hT⟩ := hI
  obtain ⟨hc, φ, hφ, hφ0, hk, hh⟩ := h
  have hSW := h2.1.1
  have hSV := h2.1.2.1
  have hTm : ∀ f ∈ V₁, T f ∈ V := fun f hf => hTV ▸ Submodule.mem_sup_left (Submodule.mem_map_of_mem hf)
  have hcm : ∀ f ∈ V₁, ∀ g : GLv (Fin n) v, T (rt (finitePlaceEmbeddingGL v g) f) - rt (finitePlaceEmbeddingGL v g) (T f) ∈ W :=
    fun f hf g => (hT f hf).2.2.2 _
  have hq : ∀ k ∈ RamanujanSelberg.KO v n, rt (finitePlaceEmbeddingGL v k) (T φ) - T φ ∈ W := fun k hk' => by
    have := hcm φ hφ k
    rw [hk k hk'] at this
    simpa using W.neg_mem this
  obtain ⟨ψ, hψ, hd, hfix⟩ := avg hSV (hTm φ hφ) hSW ((h2.2 _ (hTm φ hφ)).1.lev) hq
  refine ⟨hc, ψ, hψ, fun hw => hφ0 ?_, hfix, fun ϖ hϖ i hi => ?_⟩
  · refine (hT φ hφ).1.1 ?_
    have := W.sub_mem hw hd
    simpa using this
  · have hfin := ((RamanujanSelberg.hkL K n v).2.2.2 ϖ hϖ i hi).1
    have hh' := hh ϖ hϖ i hi
    rw [hecke_eq_sum_rightTranslate hfin] at hh' ⊢
    generalize ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) * a.esymm i) = c at hh' ⊢
    have hA : ∑ h ∈ hfin.toFinset, rt (finitePlaceEmbeddingGL v h.out) ψ - ∑ h ∈ hfin.toFinset, rt (finitePlaceEmbeddingGL v h.out) (T φ) ∈ W := by
      rw [← Finset.sum_sub_distrib]
      refine W.sum_mem fun h _ => ?_
      rw [← SymplecticTransfer.rightTranslate_sub]
      exact rightTranslate_finitePlace_mem hSW hd v _
    have hB : T (∑ h ∈ hfin.toFinset, rt (finitePlaceEmbeddingGL v h.out) φ) - ∑ h ∈ hfin.toFinset, rt (finitePlaceEmbeddingGL v h.out) (T φ) ∈ W := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact W.sum_mem fun h _ => hcm φ hφ _
    have hC := (hT _ (h1.2.2.1.le hh')).1.2 hh'
    have hD := W.smul_mem c hd
    have := W.sub_mem (W.add_mem (W.sub_mem hA hB) hC) hD
    convert this using 1
    rw [map_sub, map_smul, smul_sub]
    abel

end Up

theorem asUp : AsUp := Up.asUpR

theorem asDn : AsDn := Up.asDnP

theorem langlandsFromModuleComparison_holds : LanglandsFromModuleComparison := by
  intro h0 h1 h2 h3 hD hO hA F _ _ r m σ hσ
  choose e he using RamanujanSelberg.exists_adelicModelComparison F
  have hm : ∀ i, 0 < m i := fun i => (hσ i).1
  have hπ : ∀ i, ∃ π, IsFiniteVectorModuleOf (e (m i)) (σ i) π := fun i => hD F (m i) (e _) (he _) (σ i) (hσ i)
  choose π hπ using hπ
  have hOf := fun i => hO F (m i) (e _) (he _) (hm i) (σ i) (π i) (hπ i)
  have hind : ∀ f : Fa F (∑ i, m i), InInd σ (f ∘ e _) ↔ InIndI π f :=
    h3 h0 h1 F r m e he σ π fun i => (hOf i).2.1
  obtain ⟨hA1, U₀, U₁, hI, hInd, hSat⟩ := hA F r m π hm
  have H2 := h2 h0 F (∑ i, m i) (e _) (he _)
  have H1 := fun φ => (h1 h0 F (∑ i, m i) (e _) (he _) φ).2.1
  refine ⟨fun V₀ V₁ hJ hf => ?_, ?_⟩
  · obtain ⟨X₀, rfl⟩ := H2.1 V₀
    obtain ⟨X₁, rfl⟩ := H2.1 V₁
    obtain ⟨W, V, hR, hIso⟩ := hA1 X₀ X₁ ((H2.2 X₀ X₁).2.1.1 hJ)
      fun f hf' => (hind f).1 (hf _ (Up.mem_pullbackSubmodule_iff.2 ⟨f, hf', rfl⟩))
    obtain ⟨P, hW, hV⟩ := Up.rep_of H1 (H2.2 W V).2.1 hR
    exact ⟨P, (((H2.2 W V).2.2 P hW hV).2.2.2.1 X₀ X₁).2 hIso⟩
  · obtain ⟨W, V, hR, hIso⟩ := hA1 U₀ U₁ hI hInd
    obtain ⟨P, hW, hV⟩ := Up.rep_of H1 (H2.2 W V).2.1 hR
    have HP := (H2.2 W V).2.2 P hW hV
    refine ⟨P, ⟨_, _, (H2.2 U₀ U₁).2.1.2 hI, fun f hf => ?_, (HP.2.2.2.1 U₀ U₁).2 hIso⟩, fun v a ha => ?_⟩
    · obtain ⟨φ, hφ, rfl⟩ := Up.mem_pullbackSubmodule_iff.1 hf
      exact (hind φ).2 (hInd φ hφ)
    · have hs := fun i => ((hOf i).2.2.2.2.2.1 v (a i)).1 (ha i)
      have ea : ∑ i, a i = ∑ i, RamanujanSelberg.satR (π i) v := Finset.sum_congr rfl fun i _ => (hs i).2.symm
      rw [HP.2.2.1 v, ea]
      exact Up.sat_tr hI hR hIso (hSat v fun i => (hs i).1)

end AutomorphicRepComparison
end
