import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.SimilitudeComponents
open scoped NumberField TensorProduct Matrix Classical Topology
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix Filter
open QuaternionJacquetLanglands (FiniteAdelicGL2 θ pw IsSplitPlaceEmbedding U2 FormsOfLevel₃)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
open UnitarySimilitudeShimura (RationalFiniteAdeles SplitE Far Over GLw KOs Opp HFn hk subgroupFixedVectors rt DoubleCosetFunctions EigV HeckeIndicator₂)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.IsDiagonalGL2₂
variable {d : CMQuaternionData}

theorem kos_iff {u : Pl d.K} {g : GLw u 2} : g ∈ KOs u 2 ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]

theorem sc_K {u : Pl d.K} {g : GLw u 2} {b : Ew d.K u} (h : g.val = Matrix.scalar _ b) (hb : Valued.v b = 1) :
    g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2) := by
  have h0 : b ≠ 0 := fun e => by simp [e] at hb
  have e : g = GeneralLinearGroup.scalar _ (Units.mk0 b h0) := Units.ext h
  have ei : (g⁻¹).val = Matrix.scalar _ b⁻¹ := by
    rw [e, ← map_inv]; rfl
  refine kos_iff.1 ((UnitarySimilitudeShimura.LocalHeckeLift.mem_kos _).2 ⟨fun i j => ?_, fun i j => ?_⟩)
  · rw [h]
    by_cases hij : i = j
    · simp [hij, hb]
    · simp [hij]
  · rw [ei]
    by_cases hij : i = j
    · simp [hij, hb]
    · simp [hij]

theorem unitaryInclusion_similitude_one (u : d.Γ) : S2 d (jU d u).1 1 := by
  have h : θ d.C u.1 = u.1 := u.2
  simp [S2, unitaryInclusion_val, h]

theorem I2_of {w : Pl d.K} {iw : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w iw) : I2 d w ((jU d).comp iw) :=
  fun h => ⟨(hi h).1, unitaryInclusion_similitude_one _, (hi h).2⟩

theorem conj_I (kit : SimilitudeGroupFacts d) {w : Pl d.K} (hw : conjPlace d.K w ≠ w) {iw : GLw w 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C w iw) (k : G2 d)
    (h : GLw w 2) : k * jU d (iw h) * k⁻¹ = jU d (iw (p2 d w k * h * (p2 d w k)⁻¹)) := by
  obtain ⟨I, hI, -, -, cm, uq⟩ := kit.inc w hw
  have e : ∀ x, jU d (iw x) = I x := fun x => by rw [← uq _ (I2_of hi)]; rfl
  rw [e, e]
  set a := p2 d w k
  have h1 : p2 d w ((I a)⁻¹ * k) = 1 := by rw [map_mul, map_inv, (hI a).1, inv_mul_cancel]
  have h2 := cm h _ h1
  have h3 : k = I a * ((I a)⁻¹ * k) := by group
  calc k * I h * k⁻¹ = I a * ((I a)⁻¹ * k) * I h * k⁻¹ := by rw [← h3]
    _ = I a * (I h * ((I a)⁻¹ * k)) * k⁻¹ := by rw [mul_assoc (I a), h2.eq]
    _ = I a * I h * (I a)⁻¹ := by group
    _ = I (a * h * a⁻¹) := by simp

variable {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)

theorem u2_of {g : G2 d} (h : S2 d g.1 1) : ∃ u, jU d u = g :=
  ⟨⟨g.1, show θ d.C g.1 = g.1 by simpa [S2] using h⟩, Subtype.ext rfl⟩

theorem jU_eq_iA {i : GLw s 2 →* d.Γ} (hi : IsSplitPlaceEmbedding d.C s i) (h : GLw s 2) : jU d (i h) = t.iA' h := by
  have e := decomposition_localInclusion_GL2 t h
  have h1 : S2 d (t.iA' h).1 1 := (t.Γ_ν _ 1).2 (by rw [e]; simp [S2])
  obtain ⟨u, hu⟩ := u2_of h1
  rw [← hu]
  congr 1
  refine QuaternionJacquetLanglands.UnitaryQuadraticExtension.ext_of_pw_eq d.C (w := s) ?_ fun v h2 h3 => ?_
  · rw [(hi h).1, show pw d.C s u = p2 d s (jU d u) from rfl, hu, ← t.Γ_s, e]
  · rw [(hi h).2 v h2 h3, show pw d.C v u = p2 d v (jU d u) from rfl, hu, ← t.Γ_u _ v h2 h3, e]
    exact (map_one _).symm

variable {kit : SimilitudeGroupFacts d} {U : Subgroup d.Γ} {K' : Subgroup (GLw s 2)} {i : GLw s 2 →* d.Γ} {f : d.Γ → ℂ} {w₀ : Pl d.K}
  {i₀ : GLw w₀ 2 →* d.Γ} {J : ∀ u : Pl d.K, Subgroup (GLw u 2)}

structure ExtensionByZeroData₂ (kit : SimilitudeGroupFacts d) (U : Subgroup d.Γ) (K' : Subgroup (GLw s 2)) (i : GLw s 2 →* d.Γ) (f : d.Γ → ℂ) (w₀ : Pl d.K)
    (i₀ : GLw w₀ 2 →* d.Γ) (J : ∀ u : Pl d.K, Subgroup (GLw u 2)) : Prop where
  hi : IsSplitPlaceEmbedding d.C s i
  hw : SplitE d.E₀ w₀
  far : Far {s} w₀
  at₀ : d.At U i₀ (KOs w₀ 2)
  hf : f ∈ FormsOfLevel₃ d.Δ ℂ (U ⊓ (pw d.C s).ker)
  hK : ∀ h ∈ K', SymplecticTransfer.rt (i h) f = f
  lv : IsControllingLevel U w₀ J

theorem opp_c (hw : SplitE d.E₀ w₀) : Opp d.E₀ w₀ (conjPlace d.K w₀) := by
  obtain ⟨p, hp, a⟩ := _root_.UnitarySimilitudeShimura.FromSplitPrimes.exists_prime_mem_asIdeal w₀
  exact ⟨⟨p, hp, a, (DefiniteUnitaryGroup.nat_c w₀ p).2 a⟩, hw⟩

theorem L_nu {k : G2 d} (hk : k ∈ t.K₁' (KHs kit s w₀ J) K') : nu kit k ∈ Mx d := by
  have hk1 : (t.eΓ k).1 ∈ KHs kit s w₀ J := hk.1
  obtain ⟨ν, hν⟩ := (kit.mem _).1 k.2
  have h2 := (t.Γ_ν k ν).1 hν
  have := (mem_awayLevel_iff.1 hk1).1
  rw [nu_of kit h2] at this
  rw [nu_of kit hν]; exact this

theorem L_dec (k : G2 d) : k = (t.eΓ k).1.1 * t.iA' (t.eΓ k).2 := by
  apply t.eΓ.injective
  rw [map_mul, t.Γ_H, decomposition_localInclusion_GL2]
  exact Prod.ext (by simp) (by simp)

variable (D : ExtensionByZeroData₂ kit U K' i f w₀ i₀ J)
include D

theorem mem_of_unitaryInclusion_mem_awayLevel {x : H2 d s} (hx : x ∈ KHs kit s w₀ J) {u₁ : d.Γ} (e : x.1 = jU d u₁) : u₁ ∈ U := by
  obtain ⟨S, V, h1, hU, hV⟩ := D.lv.ex
  have hM := mem_maximalCompact_of_mem_awayLevel D.hw D.lv.lev hx
  have hc : ∀ v, pw d.C v u₁ = p2 d v x.1 := fun v => by rw [e]; rfl
  have hx2 := (mem_awayLevel_iff.1 hx).2
  have hp : pw d.C w₀ u₁ ∈ KOs w₀ 2 := by
    have := hx2 w₀ (not_opp _ _)
    rw [D.lv.top] at this
    rw [hc]; exact kos_iff.2 this
  have I := D.at₀.1 (pw d.C w₀ u₁)
  set u₂ := (i₀ (pw d.C w₀ u₁))⁻¹ * u₁ with hu₂
  have a0 : pw d.C w₀ u₂ = 1 := by rw [hu₂, map_mul, map_inv, I.1, inv_mul_cancel]
  have a1 : pw d.C (conjPlace d.K w₀) u₂ = 1 := QuaternionJacquetLanglands.UnitaryQuadraticExtension.pw_cPl_eq_one d.C a0
  have a2 : ∀ v, v ≠ w₀ → v ≠ conjPlace d.K w₀ → pw d.C v u₂ = pw d.C v u₁ := fun v h h' => by
    rw [hu₂, map_mul, map_inv, I.2 v h h', inv_one, one_mul]
  have b : u₂ ∈ U := by
    refine hU u₂ (fun v hv => ?_) fun v hv => ?_
    · by_cases e0 : v = w₀
      · subst e0; rw [a0]; exact h1 _
      by_cases e1 : v = conjPlace d.K w₀
      · subst e1; rw [a1]; exact h1 _
      rw [a2 v e0 e1, hc]
      by_cases ho : Opp d.E₀ w₀ v
      · obtain ⟨p, hp', a, b⟩ := ho.1
        have hn : ¬ Opp d.E₀ w₀ (conjPlace d.K v) := fun h => (_root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_one d.base D.hw hp' a b).2 ⟨ho, h⟩
        have hne : conjPlace d.K v ≠ w₀ := fun h => e1 (by rw [← h, AutomorphyLiftingStatement.cPl_cPl])
        have := (hV _ hne _ (hx2 _ hn)).2 v (AutomorphyLiftingStatement.cPl_cPl v) hv
        have e2 := QuaternionJacquetLanglands.UnitaryQuadraticExtension.unitaryComponent_conjPlace d.C (AutomorphyLiftingStatement.cPl_cPl v) u₁
        rw [← hc v, e2, hc]
        exact this
      · exact (hV v e0 _ (hx2 v ho)).1 hv
    · by_cases e0 : v = w₀
      · subst e0; rw [a0]; exact one_mem _
      by_cases e1 : v = conjPlace d.K w₀
      · subst e1; rw [a1]; exact one_mem _
      rw [a2 v e0 e1, hc]
      exact QuaternionJacquetLanglands.UnitaryQuadraticExtension.mem_prod_integralGL2_iff.1 hM v
  have : u₁ = i₀ (pw d.C w₀ u₁) * u₂ := by rw [hu₂]; group
  rw [this]
  exact mul_mem (D.at₀.2.2 _ hp) b

theorem apply_mul_eq_of_mem_productLevel {κ : d.Γ} (hκ : jU d κ ∈ t.K₁' (KHs kit s w₀ J) K') (x : d.Γ) : f (x * κ) = f x := by
  have h1 : (t.eΓ (jU d κ)).1 ∈ KHs kit s w₀ J := hκ.1
  have h2 : (t.eΓ (jU d κ)).2 ∈ K' := hκ.2
  have e := L_dec t (jU d κ)
  rw [← jU_eq_iA t D.hi] at e
  set kH := (t.eΓ (jU d κ)).1
  set k' := (t.eΓ (jU d κ)).2
  have e2 : kH.1 = jU d (κ * (i k')⁻¹) := by
    rw [map_mul, map_inv]; exact eq_mul_inv_of_mul_eq e.symm
  have hm : κ * (i k')⁻¹ ∈ U ⊓ (pw d.C s).ker := ⟨mem_of_unitaryInclusion_mem_awayLevel D h1 e2, by
    refine MonoidHom.mem_ker.2 ?_
    show p2 d s (jU d (κ * (i k')⁻¹)) = 1
    rw [← e2]; exact kH.2⟩
  calc f (x * κ) = f ((x * (κ * (i k')⁻¹)) * i k') := by simp [mul_assoc]
    _ = f (x * (κ * (i k')⁻¹)) := congrFun (D.hK k' h2) _
    _ = f x := D.hf.2 _ hm x

theorem wd : IsWellDefinedExtension (jU d) (D2 d) (t.K₁' (KHs kit s w₀ J) K') f := by
  intro δ hδ k hk u u' e
  have n := congrArg (nu kit) e
  rw [map_mul, map_mul, similitude_unitaryInclusion, similitude_unitaryInclusion, mul_one] at n
  have h1 : nu kit δ = 1 := nu_D_one kit hδ (by
    rw [eq_inv_of_mul_eq_one_left n]; exact inv_mem (L_nu t hk))
  have h2 : nu kit k = 1 := by rwa [h1, one_mul] at n
  obtain ⟨η, rfl⟩ := nu_one kit h1
  obtain ⟨κ, rfl⟩ := nu_one kit h2
  have hη : η ∈ d.Δ := by
    obtain ⟨x, z, c, -, hv, -⟩ := (kit.memD _).1 hδ
    have hv' : η.1.val = (z : d.K) • (d.Q.ι x).map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ d.F d.K) := hv
    refine Subgroup.subset_closure ?_
    show η.1.val ∈ Submodule.span d.K _
    rw [hv']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.val, rfl⟩)
  have e' : u' = η * u * κ := unitaryInclusion_injective (by rw [map_mul, map_mul]; exact e.symm)
  rw [e', mul_assoc, D.hf.1 η hη, apply_mul_eq_of_mem_productLevel t D hk]

theorem gd2_level_at_base_place : IsGoodSimilitudeLevel d (t.K₁' (KHs kit s w₀ J) K') w₀ := by
  have hne := far_ne D.far
  have ho := far_opp D.far
  have hw' := (kit.cz w₀ 1 D.hw one_ne_zero).1
  refine ⟨fun g hg => ?_, fun i' hi' h hh => ?_, fun a c ha hc => ?_⟩
  · have h1 : (t.eΓ g).1 ∈ KHs kit s w₀ J := hg.1
    have := (mem_awayLevel_iff.1 h1).2 w₀ (not_opp _ _)
    rw [D.lv.top, t.Γ_u g w₀ hne.1.symm fun e => hne.2 (by rw [e, AutomorphyLiftingStatement.cPl_cPl])] at this
    exact kos_iff.2 this
  · obtain ⟨I, hI, -, -, -, uq⟩ := kit.inc w₀ hw'
    have e : i' = (jU d).comp i₀ := (uq _ hi').trans (uq _ (I2_of D.at₀.1)).symm
    rw [e]
    let x : H2 d s := ⟨jU d (i₀ h), (D.at₀.1 h).2 s hne.1 hne.2⟩
    have hx : x ∈ KHs kit s w₀ J := mem_awayLevel_iff.2 ⟨by
      rw [show nu kit x.1 = 1 from similitude_unitaryInclusion kit _]; exact one_mem _, fun u hu => by
      by_cases e0 : u = w₀
      · subst e0
        rw [D.lv.top]
        show pw d.C u (i₀ h) ∈ _
        rw [(D.at₀.1 h).1]; exact kos_iff.1 hh
      by_cases e1 : u = conjPlace d.K w₀
      · subst e1; exact absurd (opp_c D.hw) hu
      show pw d.C u (i₀ h) ∈ _
      rw [(D.at₀.1 h).2 u e0 e1]; exact one_mem _⟩
    exact H_K1 t hx
  · have ps : p2 d s c = 1 := Units.ext ((hc s).trans (by rw [if_neg ho.1]; simp))
    have hM : c.1 ∈ Mx d := QuaternionJacquetLanglands.UnitaryQuadraticExtension.mem_prod_integralGL2_iff.2 fun u => sc_K (hc u) (by
      split_ifs with h
      · obtain ⟨p, hp, a1, a2⟩ := h.1
        exact _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_unit_same hp a2 a1 ha
      · simp)
    let x : H2 d s := ⟨c, ps⟩
    have hx : x ∈ KHs kit s w₀ J := mem_awayLevel_iff.2 ⟨similitude_mem_maximalCompact kit hM, fun u hu => by
      rw [show p2 d u x.1 = 1 from Units.ext ((hc u).trans (by rw [if_neg hu]; simp))]
      exact one_mem _⟩
    exact H_K1 t hx

end HilbertGaloisRepresentation.IsDiagonalGL2₂
namespace HilbertGaloisRepresentation
open HilbertGaloisRepresentation.IsDiagonalGL2₂
theorem xe : SimilitudeExtensionByZero := by
  intro d s A t U K' i f w₀ i₀ k0 kit hs oc ho hc hi hw far at₀ hf hK
  obtain ⟨J, lv⟩ := exists_level_of_isOpen₂ oc.1 w₀
  have D : ExtensionByZeroData₂ kit U K' i f w₀ i₀ J := ⟨hi, hw, far, at₀, hf, hK, lv⟩
  have W := wd t D
  have hcs : conjPlace d.K s ≠ s := (kit.cz s 1 hs one_ne_zero).1
  refine ⟨KHs kit s w₀ J, ye (jU d) (D2 d) (t.K₁' (KHs kit s w₀ J) K') f, isOpen_awayLevel lv.lev, isCompact_awayLevel hw lv.lev,
    gd2_level_at_base_place t D, ⟨fun g => funext fun x => ye_mul_right W g.2 x, fun γ hγ x => ye_mul_left W hγ x⟩, ye_apply_map W, fun cf hcf => ?_,
    jU_eq_iA t hi, fun w iw α h1 h2 h3 h4 G => ⟨I2_of h4, fun he => ?_⟩⟩
  · funext x
    have hp := ye_translate_eq_zero_or_eq (I := i) (pk := p2 d s) W (fun k _ h => conj_I kit hcs hi k h) (fun k hk x => by
      have h2 : p2 d s k ∈ K' := by
        have : (t.eΓ k).2 ∈ K' := hk.2
        rwa [t.Γ_s] at this
      exact congrFun (hK _ (inv_mem h2)) x) x
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, rightTranslation_apply₆, ← jU_eq_iA t hi, smul_eq_mul, Pi.zero_apply]
    rcases hp with h0 | ⟨u', hu⟩
    · simp [h0]
    · have := congrFun hcf u'
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, SymplecticTransfer.rt] at this
      simpa [hu] using this
  · obtain ⟨hfix, a, ha, hp⟩ := he
    have hcw : conjPlace d.K w ≠ w := (kit.cz w 1 h3 one_ne_zero).1
    have hL : ∀ h ∈ KOs w 2, jU d (iw h) ∈ t.K₁' (KHs kit s w₀ J) K' := fun h hh => G.2.1 _ (I2_of h4) h hh
    refine ⟨fun g => funext fun x => ye_mul_right W (hL g.1 g.2) x, a, fun j hj => hecke_extensionByZero_eq_smul W
      (fun k _ h => conj_I kit hcw h4 k h) (fun k hk x => apply_mul_eq_of_mem_productLevel t D (hL _ (inv_mem (G.1 k hk))) x)
      (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator j) (ha j hj), hp⟩
end HilbertGaloisRepresentation
