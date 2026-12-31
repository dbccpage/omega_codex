import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Profiniteness
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

namespace ArtinAllFieldsLemmas.SmoothPartHeckeCharacter

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem mem_range_of_pow (ι : ℂ →+* ℂ_[p]) (x : ℂ_[p]) (N : ℕ) (hN : N ≠ 0) (c : ℂ) (h : x ^ N = ι c) :
    ∃ z : ℂ, ι z = x := by
  by_cases hc : c = 0
  · rw [hc, map_zero] at h
    exact ⟨0, by rw [map_zero, pow_eq_zero_iff hN |>.mp h]⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hN)
  have hb0 : ι b ^ N ≠ 0 := by rw [← map_pow, hb]; exact (_root_.map_ne_zero ι).mpr hc
  have h1 : (x / ι b) ^ N = 1 := by
    rw [div_pow, h, ← map_pow, hb, div_self ((_root_.map_ne_zero ι).mpr hc)]
  have hz := (Complex.isPrimitiveRoot_exp N hN).map_of_injective ι.injective
  have : NeZero N := ⟨hN⟩
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one h1
  exact ⟨_ ^ i * b, by rw [map_mul, map_pow, hi, div_mul_cancel₀ _ (fun e => hb0 (by rw [e, zero_pow hN]))]⟩

theorem exists_pow_mem (U : Subgroup (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) (hU : IsOpen (U : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ y, y ^ N ∈ (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range ⊔ U := by
  let V : Subgroup (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ := (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range ⊔ U
  have : DiscreteTopology ((ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ V) :=
    QuotientGroup.discreteTopology (Subgroup.isOpen_mono (show U ≤ V from le_sup_right) hU)
  obtain ⟨X, hX⟩ := ComplementsTheory.IdelicClassFields.B.idele_fin' (E := K)
  have hfin : (Set.univ : Set ((ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ V)).Finite := by
    refine (((ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.isCompact_units K).prod X.finite_toSet.isCompact).image
      (f := fun q : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ × (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ => ((q.1 * q.2 : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ V))
      (QuotientGroup.continuous_mk.comp continuous_mul)).finite_of_discrete.subset ?_
    intro q _
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨z, hz, a, e⟩ := hX y
    refine ⟨(y * (FiniteAdeleRing.unitEmbedding (𝓞 K) K a * z)⁻¹, z), ⟨⟨fun v => (e v).le, fun v => ?_⟩, hz⟩, ?_⟩
    · exact ((map_inv (ComplementsTheory.TC9.vl v) _).trans (by rw [e v, inv_one])).le
    · rw [QuotientGroup.eq]
      have hm : FiniteAdeleRing.unitEmbedding (𝓞 K) K a ∈ V := Subgroup.mem_sup_left ⟨a, rfl⟩
      convert hm using 1
      simp [mul_comm, mul_left_comm]
  have : Finite ((ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ V) := Set.finite_univ_iff.mp hfin
  refine ⟨Nat.card ((ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ ⧸ V), Nat.card_pos.ne', fun y => ?_⟩
  exact (QuotientGroup.eq_one_iff (N := V) _).mp (by rw [QuotientGroup.mk_pow, pow_card_eq_one'])

theorem padic_mul (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) : ∃ e : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K →+* ℂ_[p],
    (∀ x, e x = ArtinSoluble.Z.K.padicEmb ι σ x) ∧ ∀ a : K, e (algebraMap K (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) a) = ι (σ a) := by
  obtain ⟨w, h, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
  obtain ⟨e, -, he, -, hp⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec h
  exact ⟨e.comp (AutomorphicRepresentationsGL.ev w), fun x => (hp x).symm, fun a => he a⟩

theorem exists_smoothPart_hom (ι : ℂ →+* ℂ_[p]) (S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) (χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) :
    ∃ s : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ →* ℂ_[p]ˣ, (∀ y, (s y : ℂ_[p]) = ArtinAllFieldsProofs.Z.sm ι χ k y) ∧
      ∀ a : Kˣ, (s (FiniteAdeleRing.unitEmbedding (𝓞 K) K a) : ℂ_[p]) = ι (∏ σ, σ (a : K) ^ (-k σ)) := by
  choose e he ha using padic_mul (p := p) (K := K) ι
  refine ⟨χ.comp (QuotientGroup.mk' (ArtinAllFieldsProofs.Z.clKer K S)) * ∏ σ, (Units.map (e σ).toMonoidHom) ^ (-k σ),
    fun y => ?_, fun a => ?_⟩
  · simp [ArtinAllFieldsProofs.Z.sm, ArtinAllFieldsProofs.Z.cls, ← he, MonoidHom.finsetProd_apply, Units.coe_prod]
  · have h1 : QuotientGroup.mk' (ArtinAllFieldsProofs.Z.clKer K S) (FiniteAdeleRing.unitEmbedding (𝓞 K) K a) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.emb_mem K S a)
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, h1, map_one, one_mul, MonoidHom.finsetProd_apply,
      Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_zpow₀, ← ha σ a]
    simp

theorem main (ι : ℂ →+* ℂ_[p]) (S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K))
    (χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ) (U : Subgroup (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ)
    (hU : IsOpen (U : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ)) (hU1 : ∀ y ∈ U, ArtinAllFieldsProofs.Z.sm ι χ k y = 1) :
    ∃ η : AutomorphicRepresentationsGL.Hecke K, LocalCoefficients.Alg η (-k) ∧ ∀ y, ι (η.χ (1, y)) = ArtinAllFieldsProofs.Z.sm ι χ k y := by
  obtain ⟨s, hs, hsa⟩ := exists_smoothPart_hom ι S χ k
  obtain ⟨N, hN, hpow⟩ := exists_pow_mem U hU
  have hr : ∀ y, ∃ z : ℂ, ι z = (s y : ℂ_[p]) := fun y => by
    obtain ⟨_, ⟨a, rfl⟩, u, hu, e⟩ := Subgroup.mem_sup.mp (hpow y)
    refine mem_range_of_pow ι _ N hN (∏ σ, σ (a : K) ^ (-k σ)) ?_
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← e, map_mul, Units.val_mul, hsa, hs u, hU1 u hu, mul_one]
  choose g hg using hr
  have hg1 : g 1 = 1 := ι.injective (by rw [hg, map_one, map_one, Units.val_one])
  have hgm : ∀ x y, g (x * y) = g x * g y := fun x y =>
    ι.injective (by rw [hg, map_mul, map_mul, hg, hg, Units.val_mul])
  let G : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ →* ℂˣ := (⟨⟨g, hg1⟩, hgm⟩ : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ →* ℂ).toHomUnits
  have hG : ∀ y, (G y : ℂ) = g y := fun y => rfl
  have hGc : Continuous G := by
    refine continuous_of_continuousAt_one G (Filter.Tendsto.congr' ?_ (tendsto_const_nhds (x := G 1)))
    filter_upwards [hU.mem_nhds U.one_mem] with u hu
    exact Units.ext (ι.injective (by rw [hG, hG, hg, hg, hs, hs, hU1 u hu, hU1 1 U.one_mem]))
  let T : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℂˣ := G.comp (MonoidHom.snd _ _) * ∏ τ, (WeilDeligneTheory.R.archimedeanComponentAt τ) ^ k τ
  have hT : ∀ x, T x = G x.2 * ∏ τ, WeilDeligneTheory.R.archimedeanComponentAt τ x ^ k τ := fun x => by
    simp [T, MonoidHom.finsetProd_apply]
  refine ⟨⟨T, ?_, fun a => ?_⟩, ?_, fun y => ?_⟩
  · rw [show ⇑T = _ from funext hT]
    exact (hGc.comp continuous_snd).mul (continuous_finsetProd _ fun τ _ => (WeilDeligneTheory.R.iAt_cont τ).zpow _)
  · apply Units.ext
    apply ι.injective
    have e1 : ∀ τ, (WeilDeligneTheory.R.archimedeanComponentAt τ (AutomorphicRepresentationsGL.principalIdele₂ K a) : ℂ) = τ (a : K) := fun τ => WeilDeligneTheory.R.archimedeanComponentAt_principal τ a
    have e2 : (AutomorphicRepresentationsGL.principalIdele₂ K a).2 = FiniteAdeleRing.unitEmbedding (𝓞 K) K a := rfl
    rw [hT, Units.val_mul, map_mul, hG, hg, e2, hsa, ← map_mul, Units.coe_prod, ← Finset.prod_mul_distrib,
      Units.val_one]
    refine congrArg ι (Finset.prod_eq_one fun τ _ => ?_)
    rw [Units.val_zpow_eq_zpow_val, e1, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (by simp))]
  · intro x hx _
    change T x = _
    rw [hT, hx, map_one, one_mul]
    simp
  · change ι ((T (1, y) : ℂˣ) : ℂ) = _
    rw [hT, Finset.prod_eq_one fun τ _ => by rw [WeilDeligneTheory.R.iAt_fin τ (x := (1, y)) rfl, one_zpow], mul_one, hG, hg, hs]

end ArtinAllFieldsLemmas.SmoothPartHeckeCharacter

theorem ArtinAllFieldsProofs.Z.G.heckeOfSmoothPartAllPrimes_holds : ArtinAllFieldsProofs.Z.G.HeckeOfSmoothPartAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.HeckeOfSmoothPartAllPrimes ArtinAllFieldsProofs.Z.G.HeckeOfSmoothPart
  intro p _ ι K _ _ _ S χ k ⟨U, hU, hU1⟩
  exact ArtinAllFieldsLemmas.SmoothPartHeckeCharacter.main ι S χ k U hU hU1
