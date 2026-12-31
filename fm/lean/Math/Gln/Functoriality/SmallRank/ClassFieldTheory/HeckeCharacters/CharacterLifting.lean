import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclotomicCharacterNorm
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Teichmuller
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Defs
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.SplitPlaces
section
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField Filter Topology WithZero WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Lift
variable {l : ℕ} [Fact l.Prime]
def rU (l : ℕ) [Fact l.Prime] : (Ol l)ˣ →* (kl l)ˣ := Units.map (IsLocalRing.residue (Ol l)).toMonoidHom
def B1 (l : ℕ) [Fact l.Prime] : Subgroup (Ql l)ˣ := (rU l).ker.map (uq l)
theorem B1_pow {x} (h : x ∈ B1 l) {n : ℕ} (hn : ¬ l ∣ n) (e : x ^ n = 1) : x = 1 := by
  obtain ⟨u, hu, rfl⟩ := h
  have e1 : IsLocalRing.residue (Ol l) (u : Ol l) = 1 := congrArg Units.val hu
  have e2 : (u : Ol l) ^ n = 1 := by
    simpa using congrArg Units.val (uq_injective (a₂ := 1) ((map_pow _ _ _).trans (e.trans (map_one _).symm)))
  have e3 := geom_sum_mul (u : Ol l) n
  rw [e2, sub_self, mul_eq_zero] at e3
  rcases e3 with e | e
  · have := congrArg (IsLocalRing.residue (Ol l)) e
    simp only [map_sum, map_pow, e1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, map_zero] at this
    rw [CharP.cast_eq_zero_iff (kl l) l] at this
    exact absurd this hn
  · rw [show u = 1 from Units.ext (sub_eq_zero.1 e), map_one]
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {c : K →+* L} {S : Finset (HeightOneSpectrum (𝓞 K))}
lemma descend {σ : L ≃+* L} (e : σ.toRingHom.comp c = c) (cm : ∀ (φ : L →+* ℂ) x, ‖φ (σ x)‖ = ‖φ x‖)
    (nz : ∀ ζ : L, ζ ^ l = 1 → ζ = 1) {a u} {x : Lˣ} (u1 : ∀ w, evI w u ∈ CompletionUnits w)
    (h : io c a * u * principalIdele₄ L x = 1) : ∃ n : ℕ, ¬ l ∣ n ∧ σ (x ^ n) = x ^ n := by
  have sx : σ x ≠ 0 := by simp
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L (x / σ x) fun w' => by
    obtain ⟨w, F, -, a, b⟩ := desc_key e h w'
    rw [← val_alg, b, map_div₀, a, mem_completionUnits_iff_valued.1 (u1 _), mem_completionUnits_iff_valued.1 (u1 _), div_one]
  obtain ⟨n, n0, hn⟩ := Embeddings.pow_eq_one_of_norm_eq_one L ℂ (x := x / σ x) (hz ▸ z.isIntegral_coe)
    fun φ => by rw [map_div₀, norm_div, cm, div_self (by simp)]
  have f : 0 < orderOf (x / σ x : L) := (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, hn⟩).orderOf_pos
  refine ⟨orderOf (x / σ x : L), fun ⟨d, hd⟩ => ?_, ?_⟩
  · have d0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have := orderOf_dvd_of_pow_eq_one (nz ((x / σ x) ^ d) (by rw [← pow_mul, mul_comm, ← hd, pow_orderOf_eq_one]))
    rw [hd] at this
    have := Nat.le_of_dvd d0 this
    nlinarith [(Fact.out : l.Prime).two_le]
  · have := pow_orderOf_eq_one (x / σ x : L)
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ sx)] at this
    rw [map_pow, ← this]
theorem ext_mu {σ : L ≃+* L} (e : σ.toRingHom.comp c = c) (cm : ∀ (φ : L →+* ℂ) x, ‖φ (σ x)‖ = ‖φ x‖)
    (fx : ∀ x, σ x = x → ∃ y, c y = x) {η : IdeleGroup₄ K →* (Ql l)ˣ} (η0 : Continuous η) (η1 : ∀ y, η (principalIdele₄ K y) = 1)
    (η2 : ∀ x, η (x, 1) = 1) (η3 : ∀ v ∉ S, ∀ b ∈ CompletionUnits v, η (atF v b) = 1)
    (nz : ∀ ζ : L, ζ ^ l = 1 → ζ = 1) (η4 : ∀ a, η a ∈ B1 l)
    {Ψ : IdeleGroup₄ L →* (Ql l)ˣ} (Ψ0 : Continuous Ψ) (Ψ4 : ∀ a, Ψ a ∈ B1 l) (Ψ1 : ∀ a, (∀ w, und c w ∈ S → evI w a = 1) → Ψ a = 1)
    (Ψ2 : ∀ v ∈ S, ∀ z ∈ CompletionUnits v, Ψ (io c (atF v z)) = η (atF v z)) :
    ∃ μ : IdeleGroup₄ L →* (Ql l)ˣ, Continuous μ ∧ (∀ x, μ (principalIdele₄ L x) = 1) ∧ (∀ x, μ (x, 1) = 1) ∧
      (∀ a, μ (io c a) = η a) ∧ ∀ w, ∀ b ∈ CompletionUnits w, μ (atF w b) = Ψ (atF w b) := by
  let t : IdeleGroup₄ K := 1
  have t3 : ∀ v ∉ S, ∀ b ∈ PrincipalUnits₅ v (-od (evI v t)), η (atF v b) = 1 := fun v hv b hb => η3 v hv b (mem_completionUnits_iff_valued.2 hb.1)
  obtain ⟨μ, hμ⟩ := ext_hom (((io c).coprod (CongruenceUnitIdeles₃ c S t).subtype).coprod (principalIdele₄ L))
    ((η.coprod (Ψ.comp (CongruenceUnitIdeles₃ c S t).subtype)).comp (MonoidHom.fst _ _)) (by
      rintro ⟨⟨a, u, hu⟩, x⟩ h
      change io c a * u * principalIdele₄ L x = 1 at h
      change η a * Ψ u = 1
      obtain ⟨n, n1, n2⟩ := descend e cm nz (mem_congruenceUnitIdeles.1 hu).1 h
      refine B1_pow (mul_mem (η4 _) (Ψ4 _)) n1 ?_
      replace h := congrArg (· ^ n) h
      replace hu := pow_mem hu n
      simp only [mul_pow, one_pow, ← map_pow] at h n2 ⊢
      rw [← Units.val_pow_eq_pow_val] at n2
      generalize a ^ n = a, u ^ n = u, x ^ n = x at *
      obtain ⟨y, hy⟩ := fx _ n2
      obtain ⟨y, rfl⟩ : ∃ y : Kˣ, un c y = x :=
        ⟨Units.mk0 y (by rintro rfl; exact x.ne_zero (hy.symm.trans (map_zero c))), Units.ext hy⟩
      obtain ⟨u1, u2⟩ := mem_congruenceUnitIdeles.1 hu
      have q : η a = η (a * principalIdele₄ K y) := by rw [map_mul, η1, mul_one]
      have k : ∀ w, evI w (io c (a * principalIdele₄ K y)) = (evI w u)⁻¹ := fun w => by
        rw [map_mul, map_mul, ideleInclusion_principalIdele₂, eq_inv_iff_mul_eq_one, mul_right_comm, ← map_mul, ← map_mul, h, map_one]
      rw [q]
      generalize a * principalIdele₄ K y = a at k
      have ou : ∀ v, evI v a ∈ CompletionUnits v := fun v => by
        obtain ⟨w, hw⟩ := exists_place_above₅ c v
        obtain ⟨f, hf⟩ := hw.ex
        obtain ⟨n, n0, hn⟩ := exists_ord_map_eq_mul hw hf
        have := mem_completionUnits_iff_ord.1 (inv_mem (u1 w))
        rw [← k, ideleComponent_ideleInclusion₂ hw hf, hn] at this
        exact (mul_eq_zero.1 this).resolve_left n0.ne'
      rw [prod_formula η0 S (η2 _) fun v hv => t3 v hv _ (by
        obtain ⟨w, hw⟩ := exists_place_above₅ c v
        obtain ⟨f, hf⟩ := hw.ex
        have := inv_mem (u2 w (placeUnder_eq_of_liesOver₂ hw ▸ hv))
        rw [← k, ideleComponent_ideleInclusion₂ hw hf, ideleComponent_ideleInclusion₂ hw hf] at this
        exact mem_principalUnits_of_map_mem hw hf this), ← Finset.prod_congr rfl fun v hv => Ψ2 v hv _ (ou v), ← map_prod, ← map_prod,
        ← part_eq, ← map_mul]
      refine Ψ1 _ fun w hw => ?_
      obtain ⟨f, hf⟩ := (liesOver_placeBelow₂ c w).ex
      rw [map_mul, ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c w) hf, ideleComponent_part₂, if_pos hw, ← ideleComponent_ideleInclusion₂ (liesOver_placeBelow₂ c w) hf, k, inv_mul_cancel])
  have m1 : ∀ u ∈ CongruenceUnitIdeles₃ c S t, μ u = Ψ u := fun u hu => by simpa using hμ ((1, ⟨u, hu⟩), 1)
  refine ⟨μ, continuous_of_continuousAt_one μ (Ψ0.continuousAt.congr (mem_of_superset congruenceUnitIdeles_mem_nhds_one fun u hu =>
    (m1 u hu).symm)), fun x => by simpa using hμ (1, x), fun x => ?_, fun a => by simpa using hμ ((a, 1), 1),
    fun w b hb => m1 _ (mem_congruenceUnitIdeles.2 ⟨fun u => ?_, fun u hu => ?_⟩)⟩
  · rw [m1 _ (mem_congruenceUnitIdeles.2 ⟨fun w => by simp [ideleComponent_infinite_eq_one₂], fun w _ => by simp [ideleComponent_infinite_eq_one₂]⟩), Ψ1 _ fun w _ => ideleComponent_infinite_eq_one₂ _ _]
  · by_cases h : u = w
    · subst h; rwa [(localIdele_spec _ _).self]
    · rw [(localIdele_spec _ _).ne h]; exact one_mem _
  · by_cases h : u = w
    · subst h
      rw [(localIdele_spec _ _).self, map_one, map_one]
      exact ⟨mem_completionUnits_iff_valued.1 hb, by simpa [od] using Valuation.map_sub_le _ (mem_completionUnits_iff_valued.1 hb).le (map_one _).le⟩
    · rw [(localIdele_spec _ _).ne h]; exact one_mem _
end
variable {K L : Fld} [NumberField K] [NumberField L] {le : K ≤ L} {σ : L ≃+* L}
theorem core2 [IsTotallyReal K] [IsTotallyComplex L] (q : Qd K L le σ) (hc : CFT) {I : Type} [Finite I]
    (P : I → Ideal Zb) (hP : ∀ i, (P i).IsMaximal) (χ : Gal K →* (Ql l)ˣ) (hχ : Continuous χ)
    (ev : ∀ v (c : Gal K), IsConjAt K v c → χ c = 1) (ψ : ∀ i, AutomorphyLiftingStatement.loc L (P i) →* (Ql l)ˣ)
    (hψ : ∀ i, Continuous (ψ i)) (h1 : ∀ i i', Same L (P i) (P i') → i = i')
    (_h2 : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i, Same L (P i) Q)
    (h3 : ∀ i, ∀ s ∈ Gal K, ∃ i', Same L (P i') (s • P i))
    (h4 : ∀ i i', ∀ s ∈ Gal K, s ∉ Gal L → P i' = s • P i → ∀ (g : AutomorphyLiftingStatement.loc L (P i)) (g' : AutomorphyLiftingStatement.loc L (P i'))
      (g₀ : Gal K), (g : G) ∈ LocalInertiaGroup L (P i) → (g' : G) = s * g * s⁻¹ → (g₀ : G) = g → ψ i g * ψ i' g' = χ g₀)
    (h5 : ∀ i, LocalInertiaGroup K (P i) ≤ Gal L) (nz : NoZeta l L) (b1 : ∀ g, χ g ∈ B1 l) (b2 : ∀ i g, ψ i g ∈ B1 l)
    (un : ∀ Q : Ideal Zb, Q.IsMaximal → (∀ i, ¬ Same K (P i) Q) → ∀ g : Gal K, (g : G) ∈ Ine Q → χ g = 1) : ∃ θ : Gal L →* (Ql l)ˣ, Continuous θ ∧
      (∀ s ∈ Gal K, s ∉ Gal L → ∀ (g g' : Gal L) (g₀ : Gal K), (g' : G) = s * g * s⁻¹ → (g₀ : G) = g →
        θ g * θ g' = χ g₀) ∧
      (∀ i (g : Gal L) (g' : AutomorphyLiftingStatement.loc L (P i)), (g : G) ∈ LocalInertiaGroup L (P i) → (g' : G) = g → θ g = ψ i g') ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (∀ i, ¬ Same K (P i) Q) → ∀ g : Gal L, (g : G) ∈ Ine Q → θ g = 1 := by
  have := q.isCMField_of_isTotallyComplex
  have := Fintype.ofFinite I
  let y : I → Pt := fun i => ⟨L, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i), P i, hP i, rfl⟩
  let x : I → Pt := fun i => ⟨K, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i), P i, hP i, rfl⟩
  have ov : ∀ i, F.PlaceLiesOverAlong₂ (ic le) (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i)) (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) := fun i => liesOver_inclusion_of_le (x := x i) (y := y i) ⟨le, rfl⟩
  choose lam l1 l2 using fun i => loc_lift hc (y i) (hψ i)
  let Ψ : IdeleGroup₄ L →* (Ql l)ˣ := ∏ i, (lam i).comp (evI (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)))
  have Ψe : ∀ a, Ψ a = ∏ i, lam i (evI (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) a) := fun a => by simp [Ψ]
  have Ψa : ∀ i b, Ψ (atF (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) b) = lam i b := fun i b => by
    rw [Ψe, Finset.prod_eq_single i (fun j _ hj => ?_) (by simp), (localIdele_spec _ _).self]
    rw [(localIdele_spec _ _).ne fun e => hj (h1 _ _ (trans_primes L _ _ (congrArg (·.asIdeal) e))), map_one]
  obtain ⟨s, s1, s2⟩ := q.ex
  obtain ⟨η0, η1, η5, -⟩ := (hecke' hc weil).spec K _ χ hχ
  obtain ⟨μ, a1, a2, a3, a4, a5⟩ := ext_mu (S := Finset.univ.image fun i => CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i)) q.comp q.cm q.fx
    η0 η1 (hecke_even hc.gr hχ ev) (fun v hv b hb => by
      obtain ⟨Q, a, o⟩ := exists_over K v
      obtain ⟨w, rfl⟩ := rec_surj hc ⟨K, inferInstance, v, Q, a, o⟩ b
      have hg : (w : G) ∈ LocalInertiaGroup K Q := (deg_eq_zero w.2).1 (neg_eq_zero.1 ((ord_weilReciprocityMap hc _ w).symm.trans hb))
      rw [loc_rec hc hχ, ext1_mem _ hg.2]
      exact un Q a (fun i s => hv (Finset.mem_image.2 ⟨i, Finset.mem_univ _, HeightOneSpectrum.ext
        ((Same.under s).trans o)⟩)) _ hg.1)
    (fun ζ h => Subtype.ext (nz ζ ζ.2 (congrArg Subtype.val h))) (fun a => by
      obtain ⟨g, hg⟩ := toAb_surj (globalArtinMap₂ K a)
      rw [η5 a g hg]; exact inv_mem (b1 g)) (Ψ := Ψ)
    ((continuous_finsetProd _ fun i _ => (l1 i).comp (continuous_ideleComponent₄ _)).congr fun a => (Ψe a).symm)
    (fun a => by
      rw [Ψe]
      exact prod_mem fun i _ => by
        obtain ⟨w, hw⟩ := rec_surj hc (y i) (evI _ a)
        rw [← hw, l2]; exact b2 _ _)
    (fun a ha => by
      rw [Ψe]
      exact Finset.prod_eq_one fun i _ => by
        rw [ha _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, (placeUnder_eq_of_liesOver₂ (ov i)).symm⟩), map_one])
    (fun v hv z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨g₀, rfl⟩ := rec_surj hc (x i) z
      have hg : (g₀ : G) ∈ LocalInertiaGroup K (P i) := (deg_eq_zero g₀.2).1 (neg_eq_zero.1 ((ord_weilReciprocityMap hc (x i) g₀).symm.trans hz))
      have hg' : (g₀ : G) ∈ LocalInertiaGroup L (P i) := ⟨hg.1, h5 i hg⟩
      obtain ⟨i', r, r1, e⟩ := h3 i s s1
      have t1 := mul_mem (inv_mem (Gal_anti le r1)) s1
      have t2 : r⁻¹ * s ∉ Gal L := by rwa [mul_mem_cancel_left (inv_mem r1)]
      have t3 : P i' = (r⁻¹ * s) • P i := by rw [mul_smul, e, inv_smul_smul]
      obtain ⟨g', b1, b2⟩ := q.recL_eq_atF_mul_atF hc t1 t2 (hP := hP i) (hP' := hP i') (v := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K (P i))
        (w := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i)) (w' := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (P i')) (ho := rfl) (ho1 := rfl) (ho2 := rfl) t3
        ⟨g₀, localInertiaGroup_le_weilGroup hg'⟩ g₀ rfl
      refine (congrArg Ψ b2).trans ?_
      rw [map_mul, Ψa, Ψa]
      exact ((congrArg₂ _ (l2 i ⟨g₀, localInertiaGroup_le_weilGroup hg'⟩) (l2 i' g')).trans (h4 i i' _ t1 t2 t3
        (weilGroupInclusion (y i) ⟨g₀, localInertiaGroup_le_weilGroup hg'⟩) (weilGroupInclusion (y i') g') ⟨_, hg.2⟩ hg' b1 rfl)).trans
        ((loc_rec hc hχ _ (P i) (hP i) (x i).ov g₀).trans (ext1_mem _ hg.2)).symm)
  obtain ⟨θ, b1, rfl⟩ := gal_of_hecke hc μ a1 a2 a3
  refine ⟨θ, b1, fun s s1 s2 g g' g₀ e1 e2 => ?_, fun i g g' hg e => ?_, fun Q hQ n g hg => ?_⟩
  · let cj : Gal L →* Gal L := MonoidHom.mk' (fun g => ⟨_, conj_mem_gal_of_relIndex_two q.two le s1 g.2⟩) fun a b =>
      Subtype.ext (by simp [mul_assoc])
    let inc : Gal L →* Gal K := Subgroup.inclusion (Gal_anti le)
    have := eq_one_of_loc hc (ρ := θ * θ.comp cj * (χ.comp inc)⁻¹) ((b1.mul (b1.comp
      (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _))).mul
      (hχ.comp (continuous_subtype_val.subtype_mk _)).inv) (fun w Q hQ ho g hg => by
        have := max_smul hQ s
        obtain ⟨g', c1, c2⟩ := q.recL_eq_atF_mul_atF hc s1 s2 (hP := hQ) (hP' := this) (v := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q) (w := w)
          (w' := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (s • Q)) (ho := rfl) (ho1 := ho) (ho2 := rfl) rfl ⟨g, hg⟩ ⟨g, weilGroup_le_of_le le hg⟩ rfl
        have c3 := congrArg (hecke L θ) c2
        rw [a4, map_mul] at c3
        have d1 := (loc_rec hc hχ (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q) Q hQ rfl ⟨g, weilGroup_le_of_le le hg⟩).trans (ext1_mem _ (inc g).2)
        have d2 := (loc_rec hc b1 w Q hQ ho ⟨g, hg⟩).trans (ext1_mem _ g.2)
        have d3 := (loc_rec hc b1 (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (s • Q)) _ this rfl g').trans
          ((congrArg _ c1).trans (ext1_mem _ (cj g).2))
        exact mul_inv_eq_one.2 ((congrArg₂ _ d2 d3).symm.trans (c3.symm.trans d1))) g
    rw [show g' = cj g from Subtype.ext e1, show g₀ = inc g from Subtype.ext e2]
    exact mul_inv_eq_one.1 this
  · have := loc_rec hc b1 _ (P i) (hP i) (y i).ov ⟨g, localInertiaGroup_le_weilGroup hg⟩
    rw [a5 _ _
      ((ord_weilReciprocityMap hc (y i) _).trans (neg_eq_zero.2 ((deg_eq_zero (localInertiaGroup_le_weilGroup hg)).2 hg))), Ψa, ext1_coe] at this
    exact this.symm.trans ((l2 i _).trans (congrArg _ (Subtype.ext e.symm)))
  · have hg' : (g : G) ∈ LocalInertiaGroup L Q := ⟨hg, g.2⟩
    let z : Pt := ⟨L, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L Q, Q, hQ, rfl⟩
    have := loc_rec hc b1 _ Q hQ z.ov ⟨g, localInertiaGroup_le_weilGroup hg'⟩
    rw [a5 _ _ ((ord_weilReciprocityMap hc z _).trans (neg_eq_zero.2 ((deg_eq_zero (localInertiaGroup_le_weilGroup hg')).2 hg'))), Ψe, ext1_coe] at this
    refine this.symm.trans (Finset.prod_eq_one fun i _ => ?_)
    rw [(localIdele_spec _ _).ne fun e => n i ?_, map_one]
    obtain ⟨r, r1, r2⟩ := trans_primes L _ _ (congrArg (·.asIdeal) e)
    exact ⟨r, Gal_anti le r1, r2⟩
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {ν μ : G → Ql l}
def G1 : Prop := ∀ (π : FC 1) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), π.π.IsRegularAlgebraic → ∃ ρ, IsGal0 π l ι ρ
theorem generalLinear_fin_one_mul_comm {A : Type} [CommRing A] (a b : GL (Fin 1) A) : a * b = b * a :=
  c1_ext (by simp [mul_apply, mul_comm])
theorem prod_zpow_embeddings_eq_finprod_local_embeddings (ι : Ql l ≃+* ℂ) (x : Pt) (b : x.Kˣ) (a : (x.k →+* ℂ) → ℤ) :
    ∏ τ : x.k →+* ℂ, (R.lAt (ι.symm.toRingHom.comp τ) (R.atF x.v b) : Ql l) ^ a τ =
      ∏ᶠ τ : ContinuousLocalEmbedding x l, τ.1 b ^ a (ι.toRingHom.comp (τ.1.comp (algebraMap x.k x.K))) := by
  have := Fintype.ofFinite (ContinuousLocalEmbedding x l)
  rw [finprod_eq_prod_of_fintype]
  refine (Fintype.prod_of_injective (fun τ : ContinuousLocalEmbedding x l => ι.toRingHom.comp (τ.1.comp (algebraMap x.k x.K)))
    (fun τ τ' h => LB.continuousLocalEmbedding_restrict_injective x (RingHom.ext fun z => ι.injective (DFunLike.congr_fun h z))) _ _
    (fun σ h => ?_) fun τ => ?_).symm
  · obtain ⟨w, τ, e⟩ := R.exists_ellAdicCharacterLocal (ι.symm.toRingHom.comp σ)
    rw [e.lAt, (R.localIdele_spec _ _).ne (by
      rintro rfl; exact h ⟨⟨τ, e.1⟩, by simp only [e.2]; ext; simp⟩), Units.val_one, map_one, _root_.one_zpow]
  · rw [R.ExtendsEmbeddingToCompletion.lAt (τ := τ.1) ⟨τ.2, by ext; simp⟩, (R.localIdele_spec _ _).self]
theorem norm_chr (h : IsChr (Gal k) ν) {g} (hg : g ∈ Gal k) : ‖ν g‖ = 1 := by
  have a := R.norm_le (continuous_uH h) ⟨g, hg⟩
  have b := R.norm_le (continuous_uH h) ⟨g, hg⟩⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at b
  exact le_antisymm a ((inv_le_one₀ (norm_pos_iff.2 (chr_ne h hg))).1 b)
theorem algebraic_hecke_isOrdinary {η : Hecke k} {a} (A : IsAlgebraicHeckeCharOf ι ν η a) : (fc η).IsIotaOrdinary l ι := fun a' w P hP _ => by
  have ea : ∀ τ, a' τ 0 = a τ := fun τ => by simpa using (w τ).2.symm.trans (A.wt τ).2
  let x := ptk k P hP
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL
    (Loc.char_open ((η.loc x.v).comp GeneralLinearGroup.det) ((η.loc_cont x.v).comp (det_cont (ι := Fin 1))))
  obtain ⟨y, hy⟩ := loc_ne η x.v
  refine ⟨m + 1, y, m.succ_pos, hy, fun g hg => ?_, fun j j1 j2 => ?_⟩
  · have : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin 1) m := (Subgroup.closure_le _).2 (fun (g : AutomorphicComparison.GLv (Fin 1) x.v) h => (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff (g := g)).2 ⟨h.1, fun i j =>
      (h.2 i j (Subsingleton.elim j i).le).trans (pow_le_pow_of_le_one (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ _).le)
        (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ _).le) m.le_succ)⟩) hg
    exact (loc_act η x.v g y).trans ((congrArg (· • y) (hm g this)).trans (one_smul _ _))
  obtain rfl : j = 1 := le_antisymm j2 j1
  obtain ⟨u, hu⟩ := LocalCoefficients.wlf.rc.surj x (SymplecticTransfer.unif x.v)
  refine ⟨ν u, norm_chr A.rc.1 ((weil.le x).2 u.2).2, {SymplecticTransfer.tμ 1 _ (SymplecticTransfer.om 1 1)}, fun z hz =>
    ⟨1, one_mem _, 1, one_mem _, by simpa using hz⟩, fun g hg => ⟨_, ⟨Finset.mem_singleton_self _, by
      rwa [generalLinear_fin_one_mul_comm g, inv_mul_cancel_left]⟩, fun z hz => by simpa using hz.1⟩, ?_⟩
  rw [Finset.sum_singleton]
  refine (loc_act η x.v _ y).trans (congrArg (· • y) ?_)
  have := (A.lp P hP u).trans (congrArg (fun z => ι (ν u * z)) (prod_zpow_embeddings_eq_finprod_local_embeddings ι x (weilReciprocityMap x u) a))
  have e0 : GeneralLinearGroup.det (SymplecticTransfer.tμ 1 x.v (SymplecticTransfer.om 1 1)) = SymplecticTransfer.unif x.v := Units.ext (by simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, SymplecticTransfer.om])
  change ((η.loc x.v (weilReciprocityMap x u) : ℂˣ) : ℂ) = _ at this
  rw [hu] at this
  refine (congrArg (fun z => ((η.loc x.v z : ℂˣ) : ℂ)) e0).trans <| this.trans (congrArg (fun z => ι (_ * z)) (finprod_congr fun τ => ?_))
  simp [Finset.filter_true_of_mem, ea]
  rfl
theorem locallyAlgebraic_of_ordinary {E : Cf l} {ρ : Rep 1 (OE E)} (r : IsRep (Gal k) (push (oE E) ρ))
    (h : ∀ v : HeightOneSpectrum (𝓞 k), (l : 𝓞 k) ∈ v.asIdeal → IsOrdinaryAtPlace E (ptV k v) ρ) : LA (uH (c1_chr r)) := by
  intro v hv
  obtain ⟨lam, X, -, -, h⟩ := h v (R.mem_Sl.1 hv)
  obtain ⟨n, hn⟩ := F.exists_principalUnits_subset h
  have := Fintype.ofFinite (ContinuousLocalEmbedding (ptV k v) l)
  refine ⟨Finset.univ.image (Subtype.val : ContinuousLocalEmbedding (ptV k v) l → _), fun τ => if h : Continuous τ then -lam ⟨τ, h⟩ 0 else 0,
    _, fun τ hτ => ?_, F.isOpen_principalUnits₃ v n, fun b hb => ?_⟩
  · obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hτ; exact τ.2
  obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj (ptV k v) b
  have := hn hb w rfl 0
  rw [generalLinear_fin_one_mul_comm X, mul_inv_cancel_right, finprod_eq_prod_of_fintype] at this
  rw [show hecke k _ (R.atF v (weilReciprocityMap (ptV k v) w)) = _ from R.loc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity (continuous_uH _) v _ _ _ w,
    R.ext1_mem _ ((weil.le (ptV k v)).2 w.2).2, Finset.prod_image Subtype.val_injective.injOn]
  exact this.trans (Finset.prod_congr rfl fun τ _ => congrArg (_ ^ ·) (Eq.trans (by simp) (dif_pos τ.2).symm))
theorem hodgeTateCharacter_of_mul_conj_eq {F : Fld} [NumberField F] (p : Plus F k) (t : HodgeTateCharacter k ν) (h : IsChr (Gal F) μ) {c} (hc : IsCx c)
    (e : ∀ g ∈ Gal k, ν g * ν (c * g * c) = μ g) : HodgeTateCharacter F μ := by
  obtain ⟨r, e1, t⟩ := t
  have v : ∀ g ∈ Gal F, c1 (r1 (R.ext1 (uH h))) g = μ g := fun g hg => by
    simp [c1, TensorProductLifting.diagonalCharacters_val₂, R.ext1_mem _ hg, coe_uH_apply]
  have ci := inv_eq_of_mul_eq_one_right (complexConjugation_sq hc)
  refine ⟨_, v, fun j => ((PadicHodge.local_admissibility_laws l).desc 1 _ ((Gal k).comap (PadicHodge.res j)) _ (Subgroup.comap_mono (gal_anti (P.le p)))
    ⟨(isOpen_Gal F).preimage ((PadicHodge.trans l).inj j).2.1, fun a ha b hb => c1_ext ?_, ?_⟩).2 ?_⟩
  · have := h.1 _ ha _ hb
    rw [← v _ ha, ← v _ hb, ← v _ (mul_mem ha hb)] at this
    simpa [c1, mul_apply] using this
  · refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    exact (h.2.2.comp ((PadicHodge.trans l).inj j).2.1.continuousOn fun _ h => h).congr fun g hg => v _ hg
  · have t2 := ((PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws l) (t j).1.1 (fun g hg => by
      show PadicHodge.res _ g ∈ Gal k
      rw [PadicHodge.res_comp, ci]; exact P.conj_mul_conj_mem_gal p hc hg) (X := 1) (ρ' := fun γ => r (PadicHodge.res (j.comp (c : Qb →+* Qb)) γ))
      fun _ _ => by simp).2.2.2.1 (t (j.comp (c : Qb →+* Qb)))).1
    refine (((PadicHodge.local_admissibility_laws l).tens 1 1 _ _ _ _ fun g hg => ?_).2.2 (t j) t2).1
    ext x y
    have : Subsingleton (Fin (1 * 1)) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Subsingleton.elim x (finProdFinEquiv (0, 0)), Subsingleton.elim y (finProdFinEquiv (0, 0))]
    have := (v _ (gal_anti (P.le p) hg)).trans (e _ hg).symm
    rw [← e1 _ hg, ← e1 _ (P.conj_mul_conj_mem_gal p hc hg)] at this
    exact Eq.trans this (by simp [PadicHodge.res_comp, ci, c1])
theorem conjDual_rank_one_iff {r : Rep 1 (Ql l)} : CjD k r μ ↔ ∀ c, IsCx c → ∀ g ∈ Gal k, c1 r g * c1 r (c * g * c) = μ g := by
  refine forall₂_congr fun c _ => ⟨fun ⟨X, h⟩ g hg => mul_right_cancel₀ (b := X.val 0 0) (by
    simpa using X.det_ne_zero) ?_, fun h => ⟨1, fun g hg => ?_⟩⟩
  · have := congrFun (congrFun (h g hg) 0) 0
    simp only [mul_apply, Fin.sum_univ_one, transpose_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [← this, c1, c1]; ring
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← h g hg]; simp [mul_apply, c1, mul_comm]
theorem ex_odd {F : Fld} [NumberField F] (p : Plus F k) (cm : IsCMField k) (ι : Ql l ≃+* ℂ) (h : IsChr (Gal F) μ)
    (t : HodgeTateCharacter F μ) (e : ∀ c c', IsCx c → IsCx c' → μ c = μ c') : ∃ (χ : Hecke F) (μ' : G → Ql l), IsGaloisCharacterOfHecke ι χ μ' ∧
      (∀ g ∈ Gal k, μ' g = μ g) ∧ ∀ v, χ.re v (-1) = (-1) ^ 1 := by
  obtain ⟨χ, a, A⟩ := exists_algebraicHeckeChar ι h (t.la _)
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  obtain ⟨w, hw⟩ := A.pureWeight
  have sg : ∀ v : RP F, (χ.re v (-1) : ℂ) = ι (μ c) * (-1) ^ (w / 2) := fun v => by
    obtain ⟨c', q⟩ := exists_conjAt F v.1
    obtain ⟨φ, -, q'⟩ := id q
    have := hw v.1.embedding
    rw [show ComplexEmbedding.conjugate v.1.embedding = _ from embeddingConj_real v] at this
    rw [A.sgn v c' q, e c' c ⟨φ, q'⟩ hc, show w / 2 = a v.1.embedding by omega]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ι (μ c) * (-1) ^ (w / 2) * (-1) ^ j = -1 := by
    have : (ι (μ c) * (-1) ^ (w / 2)) * (ι (μ c) * (-1) ^ (w / 2)) = 1 := by
      rw [mul_mul_mul_comm, ← map_mul, ← h.1 _ (P.cx p hc) _ (P.cx p hc), complexConjugation_sq hc, h.2.1, ← mul_zpow]; simp
    rcases mul_self_eq_one_iff.1 this with s | s
    exacts [⟨1, by simp [s]⟩, ⟨0, by simp [s]⟩]
  obtain ⟨δ, a1, -, a3, -⟩ := ex_chi LocalCoefficients.wlf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr p 0 j
  refine ⟨_, _, rc_mul A.rc (a1 l ι), fun g hg => by simp [nu_mem hg], fun v => Units.ext ?_⟩
  obtain ⟨c', q⟩ := exists_conjAt F v.1
  obtain ⟨φ, -, q'⟩ := id q
  show ((χ.re v (-1) * δ.re v (-1) : ℂˣ) : ℂ) = _
  rw [Units.val_mul, sg, a3 v c' q (conjAt_mem v.2 q), dl_eq_neg_one_of_not_mem_gal (P.complexConj_not_mem_gal_of_isCMField p cm ⟨φ, q'⟩), hj]; simp
def GlobalCharacterLift (C : GaloisRepPredicateFamily 1) : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] ι R, C l k R →
  ∀ η : Hecke k, IsGaloisCharacterOfHecke ι η (c1 (gen R)) → η.cusp.IsRegularAlgebraic → ∃ ρ, IsGal0 (fc η) l ι ρ
theorem GlobalCharacterLift.gc {C} (h : GlobalCharacterLift C) : RankOneGaloisRepCondition C := fun l _ k _ ι R c η _ _ _ a b _ => h l k ι R c η a b
theorem thorne_adequateAutomorphyLiftingFamily_one_of_globalCharacterLift (S : SupercuspidalCorrespondenceExists) {C} (H : GlobalCharacterLift C) : AdequateAutomorphyLiftingFamily 1 C := by
  intro F k _ _ l _ E ρ _ μ _ ι _ _ _ hC _ _ p cm _ _ r h cj e _ od _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨η, a, A⟩ := exists_algebraicHeckeChar ι (c1_chr r) (locallyAlgebraic_of_ordinary r od)
  obtain ⟨s, g⟩ := H l k ι _ hC η A.rc ⟨_, A.wt⟩
  have q := isRC_of_isGal0 S g
  have es := rc_uniq q A.rc
  replace cj : ∀ c, IsCx c → ∀ x ∈ Gal k, c1 (gen s) x * c1 (gen s) (c * x * c) = μ x := fun c hc x hx => by
    rw [es _ hx, es _ (P.conj_mul_conj_mem_gal p hc hx), conjDual_rank_one_iff.1 cj c hc x hx]; simp
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  obtain ⟨χ, μ', b1, b2, b3⟩ := ex_odd p cm ι h (hodgeTateCharacter_of_mul_conj_eq p (hodgeTateCharacter_of_deRham fun P hP hl => ⟨_, g.dR _ A.wt P hP hl⟩) h hc (cj c hc))
    fun c c' a b => congrArg Subtype.val (e c c' a b)
  refine ⟨ι, fc η, χ, μ', s, rfl, ⟨_, A.wt⟩, ⟨polA0_of_isRC p q b1 hc (fun x hx => by rw [cj c hc x hx, b2 x hx])
    fun v v' => by rw [b3, b3], fun _ => b3⟩, b1, algebraic_hecke_isOrdinary A, ⟨g.rep, g.ss, conjDual_rank_one_iff.2 fun c hc x hx => by
      rw [cj c hc x hx, b2 x hx]; simp, fun P hP nl w hw => by
      rw [← g.ne P hP nl]; exact PotentialAutomorphySpecializations.tr_of_par (x := ptk k P hP) nl (isRep_genericFibre (g.rep.mono inf_le_right)) hw,
      fun P hP hl => ⟨fun a w => g.dR a w P hP hl, fun s => (g.iw P hP hl (s.imp fun _ h => ⟨h.1, fun k hk => h.2 k
        ((Subgroup.closure_le _).2 (fun _ a => a.1) hk)⟩)).2.2 s⟩⟩, iso_of fun x hx => c1_ext (es x hx)⟩
theorem thorne_adequateAutomorphyLifting_rank_one (S : SupercuspidalCorrespondenceExists) (H : G1) : AdequateAutomorphyLiftingRank 1 := fun F k _ _ l _ E ρ ρ' μ μ' ι π χ r =>
  thorne_adequateAutomorphyLiftingFamily_one_of_globalCharacterLift S (C := fun _ _ _ _ => True) (fun l _ _ _ ι _ _ η _ a => H (fc η) l ι a) F k l E ρ ρ' μ μ' ι π χ r trivial
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
open WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {F k : Fld} {H : Subgroup G} {a b : G → (Ol l)ˣ}
theorem plus_tr (p : Plus F k) : IsTotallyReal F := ⟨fun w => InfinitePlace.isReal_iff.2 (RingHom.ext fun x => by
  obtain ⟨φ, h⟩ := ext_emb w.embedding
  simpa [h] using ((p.2.2 x).1 x.2).2 φ)⟩
theorem plus_two (p : Plus F k) (cm : IsCMField k) : (Gal k).relIndex (Gal F) = 2 := by
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  rw [Subgroup.relIndex, Subgroup.index_eq_two_iff']
  refine ⟨⟨c, P.cx p hc⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  by_cases h : (b : G) ∈ Gal k
  · exact .inr ⟨h, fun e => P.complexConj_not_mem_gal_of_isCMField p cm hc ((mul_mem_cancel_right h).1 e)⟩
  · exact .inl ⟨P.idx p (P.cx p hc) b.2 (P.complexConj_not_mem_gal_of_isCMField p cm hc) h, h⟩
def om (l : ℕ) [Fact l.Prime] : (kl l)ˣ →* (Ol l)ˣ := (TensorProductLifting.teich l).choose
theorem rU_om_eq_self (x) : rU l (om l x) = x := Units.ext ((TensorProductLifting.teich l).choose_spec x)
theorem isCharacter_teichmuller_of_locallyConstant {f : G → (kl l)ˣ} (h : IsHom H f) (c : ∀ g ∈ H, ∀ᶠ x in 𝓝[H] g, f x = f g) :
    TensorProductLifting.IsCh H fun g => om l (f g) :=
  ⟨fun x hx y hy => by simp only [h x hx y hy, map_mul], fun g hg =>
    (continuousWithinAt_const (b := ((om l (f g) : Ol l) : Ql l))).congr_of_eventuallyEq
      ((c g hg).mono fun x e => by simp only [e]) rfl⟩
theorem isCh_om_rU (h : TensorProductLifting.IsCh H a) : TensorProductLifting.IsCh H fun g => om l (rU l (a g)) :=
  isCharacter_teichmuller_of_locallyConstant (fun x hx y hy => by simp only [h.1 x hx y hy, map_mul]) fun g hg =>
    ((h.2 g hg).eventually (Metric.ball_mem_nhds _ one_pos)).mono fun x e => Units.ext (sub_eq_zero.1 (by
      show IsLocalRing.residue _ (a x : Ol l) - IsLocalRing.residue _ (a g : Ol l) = 0
      rw [← map_sub]; exact res_zero (by simpa [dist_eq_norm] using e)))
theorem mem_B1 {x : (Ol l)ˣ} (h : rU l x = 1) : uq l x ∈ B1 l := ⟨x, h, rfl⟩
theorem exists_character_prescribed_inertia [NumberField k] (p : Plus F k) (cm : IsCMField k) (nz : NoZeta l k) (l2 : l ≠ 2) (T : Finset (Ideal Zb))
    (hm : ∀ P ∈ T, P.IsMaximal ∧ SplitAt P F k) (hd : ∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P')
    (hl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T, Same F P' P)
    {m : G → (Ol l)ˣ} (m0 : TensorProductLifting.IsCh (Gal F) m) (m1 : ∀ g ∈ Gal F, rU l (m g) = 1)
    (m2 : ∀ Q : Ideal Zb, Q.IsMaximal → (∀ P ∈ T, ¬ Same F P Q) → ∀ g ∈ Ine Q ⊓ Gal F, m g = 1)
    (ψ : Ideal Zb → G → (Ol l)ˣ) (hψ : ∀ P ∈ T, TensorProductLifting.IsCh (loc k P) (ψ P) ∧ ∀ g ∈ loc k P, rU l (ψ P g) = 1) :
    ∃ θ : G → (Ol l)ˣ, TensorProductLifting.IsCh (Gal k) θ ∧ (∀ c, IsCx c → ∀ g ∈ Gal k, θ g * θ (c * g * c) = m g) ∧
      (∀ g ∈ Gal k, rU l (θ g) = 1) ∧ (∀ P ∈ T, ∀ g ∈ LocalInertiaGroup k P, θ g = ψ P g) ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (∀ P ∈ T, ¬ Same F P Q) → ∀ g ∈ Ine Q ⊓ Gal k, θ g = 1 := by
  have := P.fd p
  have := nf F
  have := plus_tr p
  have le := P.le p
  have two := plus_two p cm
  obtain ⟨σ, q⟩ := exists_isQuadraticWithConj le two
  obtain ⟨s, s1, s2⟩ := q.ex
  have cn : ∀ {s g}, s ∈ Gal F → g ∈ Gal k → s⁻¹ * g * s ∈ Gal k := fun hs hg => by
    simpa using P.nml p (inv_mem hs) hg
  let t : Bool → G := fun b => _root_.cond b s 1
  have t1 : ∀ b, t b ∈ Gal F := fun b => by cases b; exacts [one_mem _, s1]
  let P' : T × Bool → Ideal Zb := fun x => t x.2 • x.1.1
  let ψ' : T × Bool → G → (Ol l)ˣ := fun x g => _root_.cond x.2 (m g * (ψ x.1 (s⁻¹ * g * s))⁻¹) (ψ x.1 g)
  have key : ∀ x y, ∀ g ∈ Gal F, P' y = g • P' x →
      x.1 = y.1 ∧ (t y.2)⁻¹ * g * t x.2 ∈ loc k x.1.1 := fun x y g hg e => by
    have m := mul_mem (mul_mem (inv_mem (t1 y.2)) hg) (t1 x.2)
    have e' : y.1.1 = ((t y.2)⁻¹ * g * t x.2) • x.1.1 := by
      rw [mul_smul, mul_smul, eq_inv_smul_iff]; exact e
    have i := hd _ x.1.2 _ y.1.2 ⟨_, m, e'⟩
    have d : _ ∈ Dec x.1.1 := e'.symm.trans i.symm
    exact ⟨Subtype.ext i, d, (hm _ x.1.2).2 ⟨d, m⟩⟩
  have all : ∀ i : T, ∀ g ∈ Gal F, ∃ b, Same k (P' (i, b)) (g • i.1) := fun i g hg => by
    by_cases c : g ∈ Gal k
    · exact ⟨false, g, c, by simp [P', t]⟩
    · exact ⟨true, g * s⁻¹, P.idx p hg (inv_mem s1) c (mt inv_mem_iff.1 s2), by simp [P', t, mul_smul]⟩
  have lc : ∀ (i : T) b, ∀ g ∈ loc k (P' (i, b)), (t b)⁻¹ * g * t b ∈ loc k i.1 := fun i b g hg =>
    ⟨mem_Dec_smul.1 hg.1, cn (t1 b) hg.2⟩
  have rp : ∀ x, TensorProductLifting.IsCh (loc k (P' x)) (ψ' x) := fun ⟨i, b⟩ => by
    cases b
    · simpa [P', t, ψ'] using (hψ i i.2).1
    · exact isWeilCharacter_mul ⟨fun x hx y hy => m0.1 x (gal_anti le hx.2) y (gal_anti le hy.2), m0.2.mono fun _ h => gal_anti le h.2⟩
        (isWeilCharacter_inv (isWeilCharacter_conj (hψ i i.2).1 s (lc i true) fun _ _ => rfl))
  have r1 : ∀ x, ∀ g ∈ loc k (P' x), rU l (ψ' x g) = 1 := fun ⟨i, b⟩ g hg => by
    have := (hψ i i.2).2 _ (lc i b g hg)
    cases b
    · simpa [t, ψ'] using this
    · simp only [t, cond_true] at this
      simp [ψ', this, m1 g (gal_anti le hg.2)]
  have ns : ∀ Q, (∀ i, ¬ Same F (P' i) Q) ↔ ∀ P ∈ T, ¬ Same F P Q := fun Q =>
    ⟨fun h P hP e => h (⟨P, hP⟩, false) (by simpa [P', t] using e),
      fun h i e => h _ i.1.2 (Same.trans ⟨_, t1 i.2, rfl⟩ e)⟩
  obtain ⟨θ, a1, a2, a3, a4⟩ := core2 q ClassFieldsTheory.classFieldTheory_of_reciprocity P' (fun x => max_smul (hm _ x.1.2).1 _) (toH m0) (continuous_toHom_of_isWeilCharacter m0)
    (fun v c hc => B1_pow (n := 2) (mem_B1 (m1 _ c.2)) (fun h => l2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h))
      (by rw [sq, ← map_mul, show c * c = 1 from Subtype.ext (conj_sq hc), map_one]))
    (fun x => toH (rp x)) (fun x => continuous_toHom_of_isWeilCharacter _) (fun ⟨i, b⟩ ⟨i', b'⟩ ⟨g, hg, e⟩ => by
      obtain ⟨rfl, c⟩ := key _ _ g (gal_anti le hg) e
      have c := c.2
      cases b <;> cases b' <;> simp [t, mul_mem_cancel_left hg, mul_mem_cancel_right hg, s2] at c ⊢)
    (fun Q a b => by
      obtain ⟨i, hi, g, hg, rfl⟩ := hl Q a b
      exact (all ⟨i, hi⟩ g hg).elim fun b hb => ⟨_, hb⟩)
    (fun x g hg => by
      obtain ⟨b, hb⟩ := all x.1 _ (mul_mem hg (t1 x.2))
      exact ⟨_, by simpa only [mul_smul] using hb⟩)
    (fun ⟨i, b⟩ ⟨i', b'⟩ g hg hg' e ⟨x, hx⟩ ⟨x1, _⟩ ⟨x2, _⟩ _ e1 e2 => by
      obtain rfl : x1 = g * x * g⁻¹ := e1
      obtain rfl : x = x2 := e2.symm
      change uq l (ψ' _ x) * uq l (ψ' _ (g * x * g⁻¹)) = uq l (m x)
      rw [← map_mul]
      refine congrArg _ ?_
      obtain ⟨rfl, c⟩ := key _ _ g hg e
      have c' := c.2
      have k := hom_conj (hψ i i.2).1.1 (inv_mem c) (lc i b x hx)
      have mm := hom_conj m0.1 (inv_mem hg) (gal_anti le hx.2)
      rw [inv_inv] at mm
      cases b <;> cases b'
      · simp [t, hg'] at c'
      · simp only [t, cond_true, cond_false, ψ'] at k ⊢
        rw [show s⁻¹ * (g * x * g⁻¹) * s = (s⁻¹ * g * 1)⁻¹⁻¹ * (1⁻¹ * x * 1) * (s⁻¹ * g * 1)⁻¹ by group, k, mm]
        simp [mul_comm (ψ i x)]
      · simp only [t, cond_true, cond_false, ψ'] at k ⊢
        rw [← k, show g * x * g⁻¹ = (1⁻¹ * g * s)⁻¹⁻¹ * (s⁻¹ * x * s) * (1⁻¹ * g * s)⁻¹ by group]
        simp
      · exact absurd (by simpa [t, mul_assoc] using P.nml p s1 c') hg')
    (fun x g hg => by
      have m := mul_mem (mul_mem (inv_mem (t1 x.2)) hg.2) (t1 x.2)
      simpa [mul_assoc] using P.nml p (t1 x.2) ((hm _ x.1.2).2 ⟨mem_Dec_smul.1 (Ine_le_Dec _ hg.1), m⟩))
    nz (fun g => mem_B1 (m1 _ g.2)) (fun i g => mem_B1 (r1 i _ g.2))
    (fun Q hQ n g hg => (congrArg (uq l) (m2 Q hQ ((ns Q).1 n) g ⟨hg, g.2⟩)).trans (map_one _))
  obtain ⟨u, u1, u2⟩ := ofH a1
  have b2 : ∀ c, IsCx c → ∀ g ∈ Gal k, u g * u (c * g * c) = m g := fun c hc g hg => uq_injective (by
    rw [map_mul, u2 ⟨g, hg⟩, u2 ⟨_, P.conj_mul_conj_mem_gal p hc hg⟩, a2 c (P.cx p hc) (P.complexConj_not_mem_gal_of_isCMField p cm hc) _ _ ⟨g, gal_anti le hg⟩
      (by rw [inv_eq_of_mul_eq_one_right (complexConjugation_sq hc)]) rfl]; rfl)
  refine ⟨_, isWeilCharacter_mul u1 (isWeilCharacter_inv (isCh_om_rU u1)), fun c hc g hg => ?_, fun g _ => by simp [rU_om_eq_self], fun P hP g hg => ?_,
    fun Q hQ n g hg => ?_⟩
  · rw [mul_mul_mul_comm, ← mul_inv, ← map_mul, ← map_mul, b2 c hc g hg, m1 g (gal_anti le hg)]; simp
  · have : u g = ψ P g := uq_injective ((u2 ⟨g, hg.2⟩).trans (a3 (⟨P, hP⟩, false) _ ⟨g, by simpa [P', t] using localInertiaGroup_le_loc hg⟩
      (by simpa [P', t] using hg) rfl))
    rw [this, (hψ P hP).2 g (localInertiaGroup_le_loc hg)]; simp
  · have : u g = 1 := uq_injective ((u2 ⟨g, hg.2⟩).trans ((a4 Q hQ ((ns Q).2 n) _ hg.1).trans (map_one _).symm))
    simp [this]
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
open WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {F k k' : Fld} {H : Subgroup G} {a b : G → (Ol l)ˣ} {P : Ideal Zb}
theorem eq_r1 {A : Type} [CommRing A] (ρ : Rep 1 A) : ρ = TensorProductLifting.dg fun _ g => GeneralLinearGroup.det (ρ g) :=
  funext fun g => c1_ext (by simp [TensorProductLifting.diagonalCharacters_val₂])
theorem c1_r1 (g) : c1 (gen (r1 a)) g = ((a g : Ol l) : Ql l) := by simp [c1, gen, TensorProductLifting.diagonalCharacters_val₂]
theorem red_r1 (g) : (red (r1 a) g).val 0 0 = rU l (a g) := by simp [red, TensorProductLifting.diagonalCharacters_val₂, rU]
theorem hodgeTateCharacter_gen_of_exists_cris [NumberField k] {R : Rep 1 (Ol l)} (r : IsRep (Gal k) R) (h : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    ∃ k', k ≤ k' ∧ PadicHodge.cris 1 l k' P R) : HodgeTateCharacter k (c1 (gen R)) := ⟨gen R, fun _ _ => rfl, fun j => by
  obtain ⟨P, p⟩ := PadicHodge.exists_P j
  obtain ⟨k', le, d⟩ := h P p.max (LarsenPink.Ind.mem p)
  have a := ((PadicHodge.local_admissibility_laws l).desc 1 (PadicHodge.localGaloisComap j k P) _ _ (Subgroup.comap_mono (loc_mono le))
    (((PadicHodge.trans l).rep 1 P j k _ p inferInstance).1 (r.mono inf_le_right))).2
    ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws l).cris_dR _ _ _ (d.2 j p)))
  rwa [show PadicHodge.localGaloisComap j k P = (Gal k).comap (PadicHodge.res j) from Subgroup.ext fun _ => LarsenPink.mem_localGaloisSubgroup_iff p] at a⟩
theorem isCharacter_mono {H' : Subgroup G} (h : TensorProductLifting.IsCh H a) (le : H' ≤ H) : TensorProductLifting.IsCh H' a := isRep_rankOne_iff_isWeilCharacter.1 ((isRep_rankOne_iff_isWeilCharacter.2 h).mono le)
theorem cris_up (h : PadicHodge.cris 1 l k P (r1 a)) (fd : FiniteDimensional ℚ k') (le : k ≤ k')
    (e : ∀ g ∈ loc k' P, b g = a g) : PadicHodge.cris 1 l k' P (r1 b) := by
  simpa using cris_conj (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) (a' := b) h 1 fd (fun g hg => by simpa using gal_anti le hg.2)
    (by simpa using e)
theorem character_connects_of_crystalline_deRham (fd : FiniteDimensional ℚ k) (hP : P.IsMaximal) (ra : TensorProductLifting.IsCh (loc k P) a) (rb : TensorProductLifting.IsCh (loc k P) b)
    (e : ∀ g ∈ LocalInertiaGroup k P, a g = b g) (e' : ∀ g ∈ loc k P, rU l (a g) = rU l (b g))
    (c : (l : Zb) ∈ P → (∃ k', k ≤ k' ∧ PadicHodge.cris 1 l k' P (r1 a)) ∧ ∃ h, PadicHodge.deRhamWithHodgeTateWeights 1 l k P (r1 a) h) :
    LocalLiftingRing.simB phD 1 l k P (r1 a) (r1 b) := by
  have z := (BreuilKisin.deformationRing_hypotheses_holds.cu l 1 k P fd hP).2 (fun _ => a) (fun _ => b) (isRep_rankOne_iff_isWeilCharacter.2 ra) (isRep_rankOne_iff_isWeilCharacter.2 rb) (fun _ => e)
    fun g hg => c1_ext (by rw [red_r1, red_r1, e' g hg])
  by_cases hl : (l : Zb) ∈ P
  · obtain ⟨⟨k', le, c⟩, h, hh⟩ := c hl
    have t : At l k P := ⟨fd, hP, hl⟩
    have t' : At l k' P := ⟨c.1.1, hP, hl⟩
    refine BreuilKisin.deformationRing_hypotheses_holds.of_conn (h := h) t le t'.1 (z.mono ?_)
    rintro _ r ⟨u, rfl, x⟩
    have ra' := (isRep_rankOne_iff_isWeilCharacter.2 ra).mono (loc_mono le)
    have := BreuilKisin.deformationRing_hypotheses_holds.L.ine 1 l k' P u _ t' (r.mono (loc_mono le)) ra' (fun j g hg => x j g ⟨hg.1, gal_anti le hg.2⟩) c
    exact ⟨BreuilKisin.deformationRing_hypotheses_holds.L.desc 1 l k k' P _ h t t' le r (BreuilKisin.deformationRing_hypotheses_holds.L.dep 1 l k P _ h t (isRep_rankOne_iff_isWeilCharacter.2 ra) hh) this.1
      (this.2 h ((BreuilKisin.deformationRing_hypotheses_holds.L.res 1 l k k' P _ _ t t' (loc_mono le) (isRep_rankOne_iff_isWeilCharacter.2 ra) ra' (.refl _ _)).2 h hh)), this.1⟩
  · exact BreuilKisin.deformationRing_hypotheses_holds.of_conn' (X := 1) fd hP hl (by rw [conjRep_one₂]; exact z.mono fun _ _ _ => trivial)
theorem potentiallyCrystalline_conj_places (p : Plus F k) (cm : IsCMField k) {m : G → (Ol l)ˣ} (r : TensorProductLifting.IsCh (Gal k) a) {c} (hc : IsCx c)
    (e : ∀ g ∈ Gal k, a g * a (c * g * c) = m g) {z : ℤ} {N : Fld} (fN : FiniteDimensional ℚ N)
    (ev : ∀ g ∈ Gal F ⊓ Gal N, m g = integralCyclotomicCharacter₂ l g ^ z) (le : k ≤ k') (h : PadicHodge.cris 1 l k' P (r1 a)) {s} (hs : s ∈ Gal F) :
    ∃ k', k ≤ k' ∧ PadicHodge.cris 1 l k' (s • P) (r1 a) := by
  have := fd_sup h.1.1 fN
  obtain ⟨M, f, lM, nM⟩ := exists_normal (k' ⊔ N)
  have l1 : k' ≤ M := le_sup_left.trans lM
  have l2 : k ≤ M := le.trans l1
  have q := cris_conj (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) (k' := M) (a' := fun g => a (s⁻¹ * g * s)) h s f
    (fun g hg => gal_anti l1 (by simpa using nM s⁻¹ _ hg.2)) fun _ _ => rfl
  refine ⟨M, l2, ?_⟩
  by_cases m : s ∈ Gal k
  · exact cris_up q f le_rfl fun g hg => (hom_conj r.1 m (gal_anti l2 hg.2)).symm
  have one : PadicHodge.cris 1 l M (s • P) (r1 fun _ => 1) := cris_unr (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l)
    ⟨f, q.1.2.1, q.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 ⟨fun _ _ _ _ => (mul_one _).symm, continuousOn_const⟩⟩ fun _ _ => rfl
  refine cris_up (cris_mul (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) (cris_tw (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) one z)
    (cris_inv (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) q)) f le_rfl fun g hg => ?_
  have gk := gal_anti l2 hg.2
  have t := AutomorphicRepresentationsGL.La.P.idx p (AutomorphicRepresentationsGL.La.P.cx p hc) hs (AutomorphicRepresentationsGL.La.P.complexConj_not_mem_gal_of_isCMField p cm hc) m
  have := hom_conj r.1 t (AutomorphicRepresentationsGL.La.P.conj_mul_conj_mem_gal p hc gk)
  rw [show (c * s)⁻¹ * (c * g * c) * (c * s) = s⁻¹ * g * (c * c) * s by group, complexConjugation_sq hc, mul_one] at this
  rw [this, mul_one, ← ev g ⟨gal_anti (AutomorphicRepresentationsGL.La.P.le p) gk, gal_anti (le_sup_right.trans lM) hg.2⟩, ← e g gk]; simp
def CharacterLiftMemFamily (C : LocalRepDataPredicateFamily 1) (C' : GaloisRepPredicateFamily 1) : Prop := ∀ (l : ℕ) [Fact l.Prime] (F k : Fld) μ T (a : Ideal Zb → G → (Ol l)ˣ)
  (R : G → (Ol l)ˣ) c, C l F k μ T (fun P => r1 (a P)) → Plus F k → IsCMField k →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T, Same F P' P) → TensorProductLifting.IsCh (Gal k) R → IsCx c →
  (∀ g ∈ Gal k, c1 (gen (r1 R)) g * c1 (gen (r1 R)) (c * g * c) = μ g) → (∀ P ∈ T, ∀ g ∈ LocalInertiaGroup k P, R g = a P g) → C' l k (r1 R)
theorem automorphic_lift_local_data_rank_one (S : SupercuspidalCorrespondenceExists) {C C'} (H : RankOneGaloisRepCondition C') (H' : CharacterLiftMemFamily C C') : AutomorphicLiftLocalDataFamily 1 C := by
  intro F k l _ ι rb μ μb T ρ hC _ p cm ll nz hm hd hl ⟨M, M1, _, M2⟩ rc ev un hb ⟨N, fN, hN⟩ ⟨c, e, hc, q⟩ ub _ _ hρ
  have := p.1
  have := nf k
  have l2 : l ≠ 2 := by omega
  have le := AutomorphicRepresentationsGL.La.P.le p
  obtain ⟨q1, rfl⟩ := polAt1 q
  obtain ⟨mu, rfl⟩ : ∃ mu, M = r1 mu := ⟨_, eq_r1 M⟩
  obtain ⟨a, rfl⟩ : ∃ a : Ideal Zb → G → (Ol l)ˣ, ρ = fun P => r1 (a P) := ⟨_, funext fun P => eq_r1 (ρ P)⟩
  obtain ⟨f, rfl⟩ : ∃ f : G → (kl l)ˣ, rb = TensorProductLifting.dg fun _ => f := ⟨_, eq_r1 rb⟩
  replace M1 := isRep_rankOne_iff_isWeilCharacter.1 M1
  replace M2 : ∀ g ∈ Gal F, μ g = ((mu g : Ol l) : Ql l) := fun g hg => (M2 g hg).trans (c1_r1 g)
  replace rc : ∀ g ∈ Gal F, μb g = rU l (mu g) := fun g hg => by
    obtain ⟨o, o1, o2⟩ := rc g hg
    rw [← o2, show o = mu g from Subtype.ext (o1.trans (M2 g hg))]; rfl
  have hf : IsHom (Gal k) f := TensorProductLifting.isHom_diagonalCharacters_iff.1 hb 0
  replace q1 : ∀ g ∈ Gal k, f g * f (c * g * c) = rU l (mu g) := fun g hg => Units.ext (by
    rw [← rc g (gal_anti le hg), ← q1 g hg]; simp [c1, TensorProductLifting.diagonalCharacters_val₂])
  have τ : TensorProductLifting.IsCh (Gal k) fun g => om l (f g) := isCharacter_teichmuller_of_locallyConstant hf fun g hg => by
    have : ∀ᶠ x in 𝓝 g, g⁻¹ * x ∈ Gal N := ((isOpen_Gal N).preimage (by fun_prop)).mem_nhds (by simp)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2
    have m := mul_mem (inv_mem hg) h2
    rw [← mul_inv_cancel_left g x, hf _ hg _ m, TensorProductLifting.diagonalCharacters_eq_one_iff.1 (hN _ ⟨m, h1⟩) 0, mul_one]
  have ar : ∀ P ∈ T, ∀ g ∈ loc k P, rU l (a P g) = f g := fun P hP g hg => Units.ext (by
    rw [← red_r1, (hρ P hP).2.1 g hg]; simp [TensorProductLifting.diagonalCharacters_val₂])
  have m1 : ∀ Q : Ideal Zb, Q.IsMaximal → (∀ P ∈ T, ¬ Same F P Q) → ∀ g ∈ Ine Q ⊓ Gal F, mu g = 1 :=
    fun Q hQ n g hg => Units.ext (Subtype.ext ((M2 g hg.2).symm.trans ((un Q hQ n).2 g hg)))
  obtain ⟨θ, a1, a2, a3, a4, a5⟩ := exists_character_prescribed_inertia p cm nz l2 T hm hd hl (isWeilCharacter_mul M1 (isWeilCharacter_inv (isCh_om_rU M1))) (fun g _ => by simp [rU_om_eq_self])
    (fun Q hQ n g hg => by simp [m1 Q hQ n g hg]) (fun P g => a P g * (om l (f g))⁻¹) fun P hP =>
      ⟨isWeilCharacter_mul (isRep_rankOne_iff_isWeilCharacter.1 (hρ P hP).1) (isWeilCharacter_inv (isCharacter_mono τ inf_le_right)), fun g hg => by simp [rU_om_eq_self, ar P hP g hg]⟩
  have r := isWeilCharacter_mul a1 τ
  set R : G → (Ol l)ˣ := fun g => θ g * om l (f g) with hR
  have R1 : ∀ g ∈ Gal k, R g * R (c * g * c) = mu g := fun g hg => by
    simp only [hR]; rw [mul_mul_mul_comm, a2 c hc g hg, ← map_mul, q1 g hg]; simp
  have R2 : ∀ g ∈ Gal k, rU l (R g) = f g := fun g hg => by simp [hR, a3 g hg, rU_om_eq_self]
  have R3 : ∀ P ∈ T, ∀ g ∈ LocalInertiaGroup k P, R g = a P g := fun P hP g hg => by simp [hR, a4 P hP g hg]
  have hμ : IsChr (Gal F) μ := by
    have := c1_chr (isRep_rankOne_iff_isWeilCharacter.2 M1)
    simp only [IsChr, IsHom, c1_r1] at this
    exact ⟨fun x hx y hy => by rw [M2 x hx, M2 y hy, M2 _ (mul_mem hx hy), this.1 x hx y hy],
      (M2 1 (one_mem _)).trans this.2.1, this.2.2.congr fun g hg => (M2 g hg).trans (c1_r1 g).symm⟩
  have cF := AutomorphicRepresentationsGL.La.P.cx p hc
  have mc : μ c = -1 := by
    refine (mul_self_eq_one_iff.1 (by rw [← hμ.1 _ cF _ cF, complexConjugation_sq hc, hμ.2.1])).resolve_left fun h1 => l2 ?_
    have h2 := q.2.1 cm
    rw [rc c cF, show mu c = 1 from Units.ext (Subtype.ext ((M2 c cF).symm.trans h1)), map_one, Units.val_one,
      eq_neg_iff_add_eq_zero] at h2
    have : CharP (kl l) l := inferInstance
    exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff (kl l) l 2).1 (by
      rw [← h2]; norm_num))
  have pc : ∀ P ∈ T, (l : Zb) ∈ P → ∃ k', k ≤ k' ∧ PadicHodge.cris 1 l k' P (r1 (a P)) := fun P hP h =>
    ((hρ P hP).2.2 h).1.imp fun _ x => ⟨x.1, x.2.2.1⟩
  obtain ⟨z, N', fN', ev'⟩ := id ev
  have R4 : ∀ g ∈ Gal k, c1 (gen (r1 R)) g * c1 (gen (r1 R)) (c * g * c) = μ g := fun g hg => by
    rw [c1_r1, c1_r1, M2 g (gal_anti le hg), ← R1 g hg]; simp
  obtain ⟨η, ρ', A, B, C⟩ := core S p cm ι (H l k ι _ (H' l F k μ T a R c hC p cm hl r hc R4 R3)) (isRep_rankOne_iff_isWeilCharacter.2 r) hμ ev hc R4 mc
    (hodgeTateCharacter_gen_of_exists_cris (isRep_rankOne_iff_isWeilCharacter.2 r) fun Q hQ lQ => by
      obtain ⟨P, hP, s, hs, rfl⟩ := hl Q hQ lQ
      obtain ⟨k', lk, x⟩ := pc P hP (Same.nat (k := F) (Same.symm ⟨s, hs, rfl⟩) lQ)
      exact potentiallyCrystalline_conj_places p cm r hc R1 fN' (z := 1 - ((1 : ℕ) : ℤ) + 2 * z) (fun g hg => uq_injective (Units.ext (by
        rw [map_zpow, Units.val_zpow_eq_zpow_val, coe_integralUnit_inclusion, coe_integralUnit_inclusion, coe_integralCyclotomicCharacter, ← M2 g hg.1, ev' g hg]))) lk
        (crystalline_of_eq_on_inertia (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) x (isCharacter_mono r (inf_le_right.trans (gal_anti lk)))
          fun g hg => R3 P hP g ⟨hg.1, gal_anti lk hg.2⟩) hs)
  refine ⟨fc η, ρ', red ρ', rfl, PotentialAutomorphySpecializations.isSemisimplificationOn_self (irr_le le_rfl _ _), iso_of fun g hg => c1_ext ?_, A, localProperty_rankOne_of_supercuspidalCorrespondence S η l,
    fun P hP n => sph_of (rc_unr B (fun h => ?_) fun g hg => ?_), fun P hP => ?_⟩
  · rw [show red ρ' g = red (r1 R) g by simp only [red, C g hg], red_r1, R2 g hg]; simp [TensorProductLifting.diagonalCharacters_val₂]
  · obtain ⟨P', h1, h2⟩ := hl P hP h
    exact n P' h1 h2
  · rw [c1_r1]; simp [hR, a5 P hP n g hg, TensorProductLifting.diagonalCharacters_eq_one_iff.1 ((ub P hP n).1 g hg) 0]
  · exact BreuilKisin.deformationRing_hypotheses_holds.res p.1 le_rfl (.refl _ _) (iso_of fun g hg => C g hg.2) (character_connects_of_crystalline_deRham p.1 (hm P hP).1 (isRep_rankOne_iff_isWeilCharacter.1 (hρ P hP).1)
      (isCharacter_mono r inf_le_right) (fun g hg => (R3 P hP g hg).symm) (fun g hg => by rw [ar P hP g hg, R2 g hg.2])
      fun h => ⟨pc P hP h, ((hρ P hP).2.2 h).2.imp fun _ => And.left⟩)
theorem automorphicLiftLocalData_rank_one (S : SupercuspidalCorrespondenceExists) (H : PolarizedGaloisRepRankOne) : AutomorphicLiftLocalDataRank 1 := fun F k l _ ι rb μ μb T ρ =>
  automorphic_lift_local_data_rank_one S (C := fun _ _ _ _ _ _ _ => True) (gc_top H) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) F k l ι rb μ μb T ρ trivial
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
open WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {ν : G → Ql l}
theorem hecke_eventually_eq_one_of_potentially_unramified (h : IsChr (Gal k) ν) (u : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ g ∈ Ine P ⊓ Gal k, g ∈ Gal N → ν g = 1) : ∀ᶠ a in 𝓝 1, hecke k (uH h) a = 1 := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have : ∀ v ∈ R.PlacesOverPrime₅ k l, ∃ m, 0 < m ∧ ∀ b ∈ F.CompletionUnits v, hecke k (uH h) (R.atF v b) ^ m = 1 := fun v hv => by
    obtain ⟨N, fN, e⟩ := u (ptV k v).P (ptV k v).max ((R.mem_over (ptV k v).ov).2 (R.mem_Sl.1 hv))
    obtain ⟨M, fM, le, nM⟩ := exists_normal N
    have : (Gal M).Normal := ⟨fun a ha g => nM g a ha⟩
    have : (Gal M).FiniteIndex := ⟨by rw [gal_index]; exact Module.finrank_pos.ne'⟩
    refine ⟨(Gal M).index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun b hb => ?_⟩
    obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj (ptV k v) b
    have i := mem_inertia_of_norm_recL_eq_one (ptV k v) (w := w) (by
      rw [SymplecticTransfer.norm_of_val _ (k := 0) ((F.mem_completionUnits_iff_valued.1 hb).trans (by simp))]; simp)
    rw [show hecke k _ (R.atF v (weilReciprocityMap (ptV k v) w)) = _ from R.loc_rec hc (continuous_uH _) v _ _ _ w,
      R.ext1_mem _ i.2, ← map_pow]
    exact Units.ext (e _ (pow_mem i _) (gal_anti le (Subgroup.pow_index_mem _ _)))
  choose! m m0 hm using this
  obtain ⟨c, c0, e⟩ := R.fin_unit hc (continuous_uH h)
  have hμ := ((hecke' hc weil).spec k _ _ (continuous_uH h)).1
  refine R.open_ker hμ ((WeilDeligneTheory.isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _)) (c := 2 * (c * ∏ v ∈ R.PlacesOverPrime₅ k l, m v))
    (by have := Finset.prod_pos m0; positivity) fun a ha => ?_
  simpa using R.prod_formula (μ := hecke k (uH h) ^ (2 * (c * ∏ v ∈ R.PlacesOverPrime₅ k l, m v))) (hμ.pow _) ∅ (a := a) (by
      rw [MonoidHom.pow_apply, pow_mul, R.hecke_sq hc.gr k (continuous_uH h), one_pow]) fun v _ => by
    have hv := F.mem_completionUnits_iff_valued.2 (WeilDeligneTheory.mem_idelesUnitOutside₂.1 ha v (by simp))
    rw [MonoidHom.pow_apply]
    by_cases hl : v ∈ R.PlacesOverPrime₅ k l
    · obtain ⟨d, hd⟩ : m v ∣ 2 * (c * ∏ v ∈ R.PlacesOverPrime₅ k l, m v) := ((Finset.dvd_prod_of_mem m hl).mul_left _).mul_left _
      rw [hd, pow_mul, hm v hl _ hv, one_pow]
    · rw [mul_left_comm, pow_mul, e v (mt R.mem_Sl.2 hl) _ hv, one_pow]
theorem par_of {η : Hecke k} (r : IsGaloisCharacterOfHecke ι η ν) {z : ℤ} (u : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal k, g ∈ Gal N → ν g = eps l g ^ z) : HasParallelWeight (fc η) := by
  have q := rc_mul r (rc_inv (Gal.rc_abs z))
  have e := hecke_eventually_eq_one_of_potentially_unramified q.1 fun P hP hl => (u P hP hl).imp fun N h => ⟨h.1, fun g a b => by
    rw [h.2 g a b, mul_inv_cancel₀ (zpow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne _))]⟩
  have sp := (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k _ _ (continuous_uH q.1)
  let θ : IdeleGroup₄ k →* ℂˣ := (Units.map ι.toRingHom.toMonoidHom).comp (hecke k (uH q.1))
  let η0 : Hecke k := ⟨θ, F.cont_of_ker θ e fun x hx => (congrArg (Units.map _) hx).trans (map_one _),
    fun u => (congrArg (Units.map _) (sp.2.1 u)).trans (map_one _)⟩
  have r0 : IsGaloisCharacterOfHecke ι η0 _ := ⟨q.1, fun P hP _ w => by
    rw [loc_eq_chi_atF]
    show _ = ι (hecke k _ _ : (Ql l)ˣ)
    rw [show hecke k _ (R.atF _ (weilReciprocityMap (ptk k P hP) w)) = _ from R.loc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity (continuous_uH _) _ P hP _ w,
      R.ext1_mem _ ((weil.le (ptk k P hP)).2 w.2).2]; rfl⟩
  have e0 : η = η0.mul (Hecke.abs k z) := rc_inj r (rc_mul r0 (Gal.rc_abs z)) fun g _ => by
    rw [inv_mul_cancel_right₀ (zpow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne _))]
  rw [e0]
  refine ⟨fun _ => -z, wt_of (a := fun _ => -z) fun ⟨x, y⟩ h1 h2 => ?_⟩
  obtain rfl : y = 1 := h1
  show θ _ * _ = _
  rw [Gal.alg_norm k z (x, 1) rfl h2, show θ (x, 1) = 1 from (congrArg (Units.map _)
    (sp.2.2.1 _ 1 ((Gal.phi_inf ClassFieldsTheory.classFieldTheory_of_reciprocity h2).trans F.toAb_one.symm))).trans (by simp), one_mul]
theorem gc_par (S : SupercuspidalCorrespondenceExists) : GlobalCharacterLift ParallelHodgeTateFamily := fun l _ _ _ ι _ ⟨_, c⟩ η r a => exists_isGal0_of_hasParallelWeight S (fc η) l ι (par_of r c) a
theorem characterLiftMemFamily_parallel : CharacterLiftMemFamily ParallelLocalDataFamily ParallelHodgeTateFamily := by
  rintro l _ F k μ T a R c ⟨z, ⟨N', fN', m⟩, h⟩ p cm hl r hc e i
  refine ⟨z, fun Q hQ lQ => ?_⟩
  obtain ⟨P, hP, s, hs, rfl⟩ := hl Q hQ lQ
  obtain ⟨N, fN, h⟩ := h P hP (Same.nat (k := F) (Same.symm ⟨s, hs, rfl⟩) lQ)
  have := fd_sup fN fN'
  obtain ⟨M, fM, le, nM⟩ := exists_normal (N ⊔ N')
  refine ⟨M, fM, fun g hg gM => ?_⟩
  have m1 : s⁻¹ * g * s ∈ Ine P ⊓ Gal k := ⟨mem_Ine_smul.1 hg.1, by simpa using AutomorphicRepresentationsGL.La.P.nml p (inv_mem hs) hg.2⟩
  have e1 : ((R (s⁻¹ * g * s) : Ol l) : Ql l) = eps l g ^ z := by
    rw [i P hP _ m1, ← c1_r1, c1, h _ m1 (gal_anti (le_sup_left.trans le) (by simpa using nM s⁻¹ _ gM)),
      ← coe_integralCyclotomicCharacter, ← coe_integralCyclotomicCharacter, hom_conj (H := ⊤) isWeilCharacter_integralCyclotomicCharacter.1 trivial trivial]
  refine (c1_r1 g).trans ?_
  by_cases t : s ∈ Gal k
  · rw [← e1, hom_conj r.1 t hg.2]
  have := hom_conj r.1 (AutomorphicRepresentationsGL.La.P.idx p (AutomorphicRepresentationsGL.La.P.cx p hc) hs (AutomorphicRepresentationsGL.La.P.complexConj_not_mem_gal_of_isCMField p cm hc) t) (AutomorphicRepresentationsGL.La.P.conj_mul_conj_mem_gal p hc hg.2)
  rw [show (c * s)⁻¹ * (c * g * c) * (c * s) = s⁻¹ * g * (c * c) * s by group, complexConjugation_sq hc, mul_one] at this
  have e2 := e g hg.2
  rw [c1_r1, c1_r1, ← this, e1, m g ⟨gal_anti (AutomorphicRepresentationsGL.La.P.le p) hg.2, gal_anti (le_sup_right.trans le) gM⟩, two_mul,
    zpow_add₀ (AutomorphicRepresentationsGL.eps_ne _)] at e2
  exact mul_right_cancel₀ (zpow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne _)) e2
end LocalCoefficients.Lift
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial IsDedekindDomain Topology
open EllipticTateModule (IsOpenKernelHom ez)
open WeilDeligneTheory WeilDeligneTheory.F
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace CMTypeCharacterWeights₂
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {k : Fld}

lemma r1v (χ : G → (Ql l)ˣ) (g : G) : (WeilDeligneTheory.r1 χ g).val 0 0 = (χ g : Ql l) := by simp [WeilDeligneTheory.r1, TensorProductLifting.dg]

lemma hom1 {H : Subgroup G} {χ : G → (Ql l)ˣ} (h : IsHom H (WeilDeligneTheory.r1 χ)) : IsHom H χ := fun a ha b hb => Units.ext <| by
  have := congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) (h a ha b hb)
  simpa [WeilDeligneTheory.r1, TensorProductLifting.dg, Matrix.diagonal_mul_diagonal] using this

lemma continuousOn_character_of_rankOne {H : Subgroup G} {χ : G → (Ql l)ˣ} (h : ContinuousOn (fun g => (WeilDeligneTheory.r1 χ g).val) H) :
    ContinuousOn (fun g => (χ g : Ql l)) H := by
  simpa only [r1v] using continuousOn_pi.1 (continuousOn_pi.1 h 0) 0

lemma hom_one {H : Subgroup G} {χ : G → (Ql l)ˣ} (h : IsHom H χ) : χ 1 = 1 := by
  have := h 1 (one_mem _) 1 (one_mem _)
  simpa using this

lemma chp (χ : G → (Ql l)ˣ) (g : G) : (WeilDeligneTheory.r1 χ g).val.charpoly = X - C (χ g : Ql l) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, r1v]

lemma nat_zpow {N : ℕ} (h : 1 < N) {a : ℤ} (e : (N : Ql l) ^ a = 1) : a = 0 := by
  have key : ∀ b : ℕ, (N : Ql l) ^ b = 1 → b = 0 := fun b hb => by
    have : N ^ b = 1 := by exact_mod_cast hb
    by_contra b0
    exact absurd this (Nat.one_lt_pow b0 h).ne'
  obtain ⟨b, rfl | rfl⟩ := a.eq_nat_or_neg
  · simpa using key b (by simpa using e)
  · have := key b (by simpa using e)
    simp [this]

lemma padicCyclotomic_pow (g : G) (n : ℕ) : ez l (g ^ n) = ez l g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact map_one (cyclotomicCharacter Qb l)
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact map_mul (cyclotomicCharacter Qb l) _ _

lemma isUnit_one_add_prime₂ : IsUnit (1 + (l : ℤ_[l])) := by
  by_contra h
  have h1 := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 h)
  have h2 : (l : ℤ_[l]) ∣ 1 := (dvd_add_left (dvd_refl _)).1 h1
  exact (PadicInt.prime_p (p := l)).not_isUnit (isUnit_of_dvd_one h2)

lemma ex_g (fd : FiniteDimensional ℚ k) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    ∃ g ∈ Ine P ⊓ Gal k, ∀ a : ℤ, eps l g ^ a = 1 → a = 0 := by
  obtain ⟨g, hg, e⟩ := EllipticTateModule.ine.2.1 l P hP hl isUnit_one_add_prime₂.unit
  have := finiteIndex_gal_of_finiteDimensional k
  refine ⟨g ^ (Gal k).index.factorial, ⟨pow_mem hg _, Subgroup.pow_mem_of_index_ne_zero_of_dvd
    Subgroup.FiniteIndex.index_ne_zero _ fun m _ _ => Nat.dvd_factorial ‹_› ‹_›⟩, fun a h => ?_⟩
  have v : eps l (g ^ (Gal k).index.factorial) = (((1 + l) ^ (Gal k).index.factorial : ℕ) : Ql l) := by
    show algebraMap ℚ_[l] (Ql l) ((ez l (g ^ (Gal k).index.factorial) : ℤ_[l]) : ℚ_[l]) = _
    rw [padicCyclotomic_pow, e]
    simp
  rw [v] at h
  exact nat_zpow (Nat.one_lt_pow (Nat.factorial_ne_zero _)
    (by have := (Fact.out : l.Prime).pos; omega)) h

theorem c2 (fd : FiniteDimensional ℚ k) {χ : G → (Ql l)ˣ} {m m' : Ideal Zb → ℤ} (h : HasInertiaType k χ m) (h' : HasInertiaType k χ m')
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : m P = m' P := by
  obtain ⟨g, hg, e⟩ := ex_g fd hP hl
  have a := (h P hP hl g hg).symm.trans (h' P hP hl g hg)
  have z : eps l g ≠ 0 := AutomorphicRepresentationsGL.eps_ne g
  have := e (m P - m' P) (by rw [zpow_sub₀ z, a, div_self (zpow_ne_zero _ z)])
  omega

lemma sl (g : G) : g • (l : Zb) = l := map_natCast (MulSemiringAction.toRingHom G Zb g) l

lemma l_smul {P : Ideal Zb} (hl : (l : Zb) ∈ P) (g : G) : (l : Zb) ∈ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, sl]; exact hl

theorem c3 (fd : FiniteDimensional ℚ k) {χ : G → (Ql l)ˣ} {m : Ideal Zb → ℤ} (hc : IsHom (Gal k) χ) (T : HasInertiaType k χ m)
    {g : G} (hg : g ∈ Gal k) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : m (g • P) = m P := by
  obtain ⟨h, hh, e⟩ := ex_g fd hP hl
  have i : g * h * g⁻¹ ∈ Ine (g • P) ⊓ Gal k :=
    ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hh.1), (Gal k).mul_mem ((Gal k).mul_mem hg hh.2) ((Gal k).inv_mem hg)⟩
  have a := T (g • P) (WeilDeligneTheory.max_smul g hP) (l_smul hl g) _ i
  have b := T P hP hl h hh
  have c : χ (g * h * g⁻¹) = χ h := by
    rw [hc _ ((Gal k).mul_mem hg hh.2) _ ((Gal k).inv_mem hg), hc _ hg _ hh.2, mul_comm (χ g), mul_assoc,
      ← hc _ hg _ ((Gal k).inv_mem hg), mul_inv_cancel, hom_one hc, mul_one]
  have d : eps l (g * h * g⁻¹) = eps l h := by simpa using GaloisComparison.eps_conj l g⁻¹ h
  rw [c, b, d] at a
  have z : eps l h ≠ 0 := AutomorphicRepresentationsGL.eps_ne h
  have := e (m (g • P) - m P) (by rw [zpow_sub₀ z, ← a, div_self (zpow_ne_zero _ z)])
  omega

theorem c4 {χ : G → (Ql l)ˣ} (hc : IsHom (Gal k) χ) (hO : InertiaEigenvaluesOneOrCyclotomic k (WeilDeligneTheory.r1 χ)) :
    ∃ m, HasInertiaType k χ m ∧ ∀ P, m P = 0 ∨ m P = 1 := by
  refine ⟨fun P => if ∀ g ∈ Ine P ⊓ Gal k, χ g = 1 then 0 else 1, fun P hP hl g hg => ?_,
    fun P => by dsimp only; split_ifs <;> simp⟩
  have o : ∀ g ∈ Ine P ⊓ Gal k, (χ g : Ql l) = 1 ∨ (χ g : Ql l) = eps l g := fun g hg =>
    hO P hP hl g hg _ (by rw [chp, roots_X_sub_C]; simp)
  dsimp only
  split_ifs with a
  · simp [a g hg]
  · push Not at a
    obtain ⟨b, hb, nb⟩ := a
    rw [zpow_one]
    rcases o g hg with e | e
    · have nb' : (χ b : Ql l) ≠ 1 := fun h => nb (Units.ext h)
      have eb := (o b hb).resolve_left nb'
      have m : (χ (g * b) : Ql l) = χ g * χ b := by rw [hc _ hg.2 _ hb.2]; rfl
      rcases o (g * b) (mul_mem hg hb) with x | x
      · rw [m, e, one_mul] at x
        exact absurd x nb'
      · rw [m, e, one_mul, eb, WeilDeligneTheory.R.eps_mul'] at x
        have := mul_right_cancel₀ (AutomorphicRepresentationsGL.eps_ne b) ((one_mul _).trans x)
        rw [e, ← this]
    · exact e

theorem fin1 (fd : FiniteDimensional ℚ k) {χ : G → (Ql l)ˣ} (hR : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ)) (hT : HasInertiaType k χ 0) :
    IsOpenKernelHom (Gal k) χ := by
  have := EllipticTateModule.InertiaCyclotomicReciprocity.numberField_intermediateField k fd
  have hh := hom1 hR.hom
  have h : AutomorphicRepresentationsGL.IsChr (Gal k) (fun g => (χ g : Ql l)) :=
    ⟨fun a ha b hb => by simp [hh a ha b hb], by simp [hom_one hh], continuousOn_character_of_rankOne hR.cont⟩
  have e := LocalCoefficients.Lift.hecke_eventually_eq_one_of_potentially_unramified h fun P hP hl => ⟨k, fd, fun g hg _ => by simpa using hT P hP hl g hg⟩
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have cc := LocalCoefficients.Lift.continuous_uH h
  have sp := (hecke' hc weil).spec k _ _ cc
  have op : IsOpen ((hecke k (LocalCoefficients.Lift.uH h)).ker : Set (IdeleGroup₄ k)) := Subgroup.isOpen_of_mem_nhds _ e
  have fi : (hecke k (LocalCoefficients.Lift.uH h)).ker.FiniteIndex :=
    (ClassFieldsTheory.openSub k _ op).2.2.1 (by rintro _ ⟨a, rfl⟩; exact sp.2.1 a)
  have r0 := fi.index_ne_zero
  have pw : ∀ x, hecke k (LocalCoefficients.Lift.uH h) x ^ (hecke k (LocalCoefficients.Lift.uH h)).ker.index = 1 := fun x =>
    (map_pow _ _ _).symm.trans ((hecke k (LocalCoefficients.Lift.uH h)).ker.pow_index_mem x)
  generalize (hecke k (LocalCoefficients.Lift.uH h)).ker.index = r at r0 pw
  have fr : ∀ g : Gal k, LocalCoefficients.Lift.uH h g ^ r = 1 := WeilDeligneTheory.R.dense_frob (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (Fact.out : l.Prime)
    (Z := {g | LocalCoefficients.Lift.uH h g ^ r = 1}) (isClosed_eq (cc.pow r) continuous_const) fun P hP hl φ hφ => by
      obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal :=
        ⟨(ptP k inferInstance P hP).v, rfl⟩
      let x : Pt := ⟨k, inferInstance, v, P, hP, ho⟩
      have hw : (φ : G)⁻¹ ∈ WW k P := inv_mem (mem_weilGroup_of_isFrob hφ)
      have h1 : hecke k (LocalCoefficients.Lift.uH h) (WeilDeligneTheory.R.atF v (weilReciprocityMap x ⟨_, hw⟩)) = LocalCoefficients.Lift.uH h φ⁻¹ :=
        (WeilDeligneTheory.R.loc_rec hc cc v P hP ho ⟨_, hw⟩).trans (WeilDeligneTheory.R.ext1_coe _ φ⁻¹)
      show LocalCoefficients.Lift.uH h φ⁻¹ ^ r = 1
      rw [← h1, pw]
  refine ⟨hh, ?_⟩
  have fin : ({z : Ql l | z ^ r = 1}).Finite :=
    (nthRoots r (1 : Ql l)).toFinset.finite_toSet.subset fun z hz => by
      simpa [mem_nthRoots (Nat.pos_of_ne_zero r0)] using hz
  have cl : IsClosed ({z : Ql l | z ^ r = 1} \ {1}) := (fin.subset Set.sdiff_subset).isClosed
  have W : IsOpen {g : Gal k | (LocalCoefficients.Lift.uH h g : Ql l) ∈ ({z : Ql l | z ^ r = 1} \ {1})ᶜ} :=
    cl.isOpen_compl.preimage (Units.continuous_val.comp cc)
  have o : Subtype.val '' {g : Gal k | (LocalCoefficients.Lift.uH h g : Ql l) ∈ ({z : Ql l | z ^ r = 1} \ {1})ᶜ} ∈ 𝓝 (1 : G) :=
    ((isOpen_Gal k).isOpenMap_subtype_val _ W).mem_nhds ⟨1, by simp, rfl⟩
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 o
  refine ⟨N, hN, fun g hg => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hs hg.2
  exact Units.ext (by_contra fun ne => hx ⟨congrArg Units.val (fr x), ne⟩)

end CMTypeCharacterWeights₂
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField TensorProductLifting
open EllipticTateModule (IsOpenKernelHom ez IsQuadraticExtensionFld IsComplexConjugation₄)
open WeilDeligneTheory WeilDeligneTheory.A
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace CMTypeCharacterWeights₂
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {F k : Fld} {m : Ideal Zb → ℤ}

def IsCMTypeAtPlaces (l : ℕ) [Fact l.Prime] (k : Fld) (m : Ideal Zb → ℤ) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
  (m P = 0 ∨ m P = 1) ∧ (∀ g ∈ Gal k, m (g • P) = m P) ∧ ∀ c, IsComplexConjugation₄ c → m P + m (c • P) = 1

lemma relfinrank_eq_two_of_quadratic (hQ : IsQuadraticExtensionFld F k) : F.relfinrank k = 2 := by
  have := hQ.fd
  obtain ⟨s, s1, s2⟩ := hQ.ne
  rw [(relfinrank_eq hQ.le).1, Subgroup.relIndex, Subgroup.index_eq_two_iff']
  refine ⟨⟨s, s1⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  by_cases h : (b : G) ∈ Gal k
  · exact .inr ⟨h, fun c => s2 ((Subgroup.mul_mem_cancel_right _ h).1 c)⟩
  · exact .inl ⟨hQ.two _ s1 _ b.2 s2 h, h⟩

lemma tc [NumberField k] (hc : ∀ c, IsComplexConjugation₄ c → c ∉ Gal k) : IsTotallyComplex k := ⟨fun w => by
  by_contra n
  obtain ⟨c, hc'⟩ := AutomorphicRepresentationsGL.exists_conjAt k w
  refine hc c ?_ (AutomorphicRepresentationsGL.conjAt_mem (InfinitePlace.not_isComplex_iff_isReal.1 n) hc')
  obtain ⟨φ, -, h⟩ := hc'
  exact ⟨φ, h⟩⟩

lemma cmType_smul_eq_one_sub (hF : TR F) (hQ : IsQuadraticExtensionFld F k) (hc : ∀ c, IsComplexConjugation₄ c → c ∉ Gal k) (hm : IsCMTypeAtPlaces l k m) {s : G} (hs : s ∈ Gal F)
    (hn : s ∉ Gal k) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : m (s • P) = 1 - m P := by
  obtain ⟨c, c1, c2, c3, -⟩ := EllipticTateModule.TeichmullerQuadraticTwisting.ex_s (l := l) hF
  have g : c * s ∈ Gal k := hQ.two _ c1 _ hs (hc c c2) hn
  have e : s = c * (c * s) := by rw [← mul_assoc, c3, one_mul]
  have h1 := (hm P hP hl).2.1 _ g
  have h2 := (hm ((c * s) • P) (WeilDeligneTheory.max_smul (c * s) hP) (l_smul hl (c * s))).2.2 c c2
  rw [← mul_smul, ← e, h1] at h2
  omega

lemma inertia_le_gal_of_isCMTypeAtPlaces (hF : TR F) (hQ : IsQuadraticExtensionFld F k) (hc : ∀ c, IsComplexConjugation₄ c → c ∉ Gal k) (hm : IsCMTypeAtPlaces l k m) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : LocalInertiaGroup F P ≤ Gal k := fun g hg => by
  by_contra n
  have e : g • P = P := Ine_le_Dec P hg.1
  have := cmType_smul_eq_one_sub hF hQ hc hm hg.2 n hP hl
  rw [e] at this
  omega

lemma coe_epsO_zpow (g : G) (n : ℤ) : (((integralCyclotomicCharacter₂ l g ^ n : (Ol l)ˣ) : Ol l) : Ql l) = eps l g ^ n := by
  rw [← coe_integralUnit_inclusion, map_zpow, Units.val_zpow_eq_zpow_val, coe_integralUnit_inclusion, coe_integralCyclotomicCharacter]

lemma eps_d (g : G) (n : ℤ) : eps l g ^ (-n) * (((integralCyclotomicCharacter₂ l g ^ n : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
  rw [coe_epsO_zpow, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne g))]

theorem exists_character_mul_conj_eq_cyclotomic (hF : TR F) (hQ : IsQuadraticExtensionFld F k) (hc : ∀ c, IsComplexConjugation₄ c → c ∉ Gal k) (hm : IsCMTypeAtPlaces l k m) :
    ∃ θ : G → (Ol l)ˣ, IsRep (Gal k) (r1 θ) ∧
      (∀ s ∈ Gal F, s ∉ Gal k → ∀ g ∈ Gal k, θ g * θ (s * g * s⁻¹) = integralCyclotomicCharacter₂ l g) ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q ⊓ Gal k, θ g = integralCyclotomicCharacter₂ l g ^ m Q := by
  have fd := hQ.fd
  have := EllipticTateModule.InertiaCyclotomicReciprocity.numberField_intermediateField k fd
  obtain ⟨T, t1, t2, t3⟩ := reps fd (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l}
    (fun P h => ⟨h.1, fun o => o l (by simp) Fact.out h.2⟩)
  have hT : ∀ i : T, (i.1).IsMaximal ∧ (l : Zb) ∈ i.1 := fun i => t1 _ i.2
  have co : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i : T, Same k i.1 Q := fun Q a b => by
    obtain ⟨P', h1, h2⟩ := t3 Q ⟨a, b⟩
    exact ⟨⟨P', h1⟩, h2⟩
  obtain ⟨θ, a1, a2, a3⟩ := WeilDeligneTheory.cmCharacterExistence_of_classFieldTheory ClassFieldsTheory.classFieldTheory_of_reciprocity l F k T (fun i => i.1) (integralCyclotomicCharacter₂ l) (fun i g => integralCyclotomicCharacter₂ l g ^ m i.1) hF hQ.le
    (relfinrank_eq_two_of_quadratic hQ) (tc hc) (fun i => (hT i).1) (fun i i' h => Subtype.ext (t2 _ i.2 _ i'.2 h)) co
    (fun i s _ => co _ (WeilDeligneTheory.max_smul _ (hT i).1) (l_smul (hT i).2 s))
    (isRep_rankOne_iff_isWeilCharacter.2 isWeilCharacter_integralCyclotomicCharacter) (fun i => isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter _))
    (fun i i' s hs hn e g _ => by
      have f := cmType_smul_eq_one_sub hF hQ hc hm hs hn (hT i).1 (hT i).2
      have e' : i'.1 = s • i.1 := e
      rw [← e'] at f
      have c : integralCyclotomicCharacter₂ l (s * g * s⁻¹) = integralCyclotomicCharacter₂ l g := by simp [map_mul]
      simp only [c, f]
      rw [← zpow_add]
      simp)
    (fun i hl j hj => (PadicHodge.local_admissibility_laws l).cris_dR _ _ _ ((EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.character_crystalline_and_deRham (t := fun g => integralCyclotomicCharacter₂ l g ^ m i.1)
      (b := fun g => integralCyclotomicCharacter₂ l g ^ m i.1) (c := -m i.1) fd (hT i).1 hl (isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter _))
      (fun g => eps_d g _) fun _ _ => rfl).1.2 j hj))
    (fun i => inertia_le_gal_of_isCMTypeAtPlaces hF hQ hc hm (hT i).1 (hT i).2)
    (fun v v' c c' a b => Units.ext (Subtype.ext (by
      obtain ⟨φ, -, h⟩ := a
      obtain ⟨φ', -, h'⟩ := b
      rw [coe_integralCyclotomicCharacter, coe_integralCyclotomicCharacter, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation (c := c) ⟨φ, h⟩, AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation (c := c') ⟨φ', h'⟩])))
  refine ⟨θ, a1, a2, fun Q hQ' hl g hg => ?_⟩
  obtain ⟨i, h, hh, rfl⟩ := co Q hQ' hl
  have j : h⁻¹ * g * h ∈ LocalInertiaGroup k i.1 := ⟨mem_Ine_smul.1 hg.1, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hh) hg.2) hh⟩
  have b := a3 i _ j
  have c := hom_conj (isRep_rankOne_iff_isWeilCharacter.1 a1).1 hh hg.2
  have d : integralCyclotomicCharacter₂ l (h⁻¹ * g * h) = integralCyclotomicCharacter₂ l g := by simp [map_mul, mul_comm]
  rw [(hm _ (hT i).1 (hT i).2).2.1 h hh, ← c, b, d]

end CMTypeCharacterWeights₂
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial IsDedekindDomain Filter Topology
open EllipticTateModule (IsOpenKernelHom ez IsQuadraticExtensionFld IsComplexConjugation₄ normOfPlaceUnder)
open WeilDeligneTheory WeilDeligneTheory.A WeilDeligneTheory.F
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace CMTypeCharacterWeights₂
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {F k : Fld} {m : Ideal Zb → ℤ}

lemma r1_one' {χ : G → (Ql l)ˣ} {g : G} (h : χ g = 1) : WeilDeligneTheory.r1 χ g = 1 :=
  Units.ext (by ext i j; simp [WeilDeligneTheory.r1, TensorProductLifting.dg, h, Matrix.one_apply])

theorem fin_ram [NumberField k] {ν : G → Ql l} (h : AutomorphicRepresentationsGL.IsChr (Gal k) ν) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal k, ν g = 1 := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have cc := LocalCoefficients.Lift.continuous_uH h
  obtain ⟨c, c0, e⟩ := WeilDeligneTheory.R.fin_unit hc cc
  have : NeZero c := ⟨c0.ne'⟩
  have f : ((rootsOfUnity c (Ql l) : Set (Ql l)ˣ) \ {1}).Finite :=
    Set.Finite.sdiff (inferInstanceAs (Finite (rootsOfUnity c (Ql l))))
  have h1 := eventually_comap.1 (WeilDeligneTheory.A.tendsto_localIdele_units_one (K := k).eventually
    ((f.isClosed.isOpen_compl.preimage ((hecke' hc weil).spec k _ _ cc).1).mem_nhds (x := 1) (by simp)))
  have hp : ∀ v : HeightOneSpectrum (𝓞 k), ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
    have := hP
    obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
    exact ⟨p, hp, e ▸ (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP⟩
  choose p p1 p2 using hp
  refine ⟨insert l ((eventually_cofinite.1 h1).toFinset.image p), fun P hP off g hg => ?_⟩
  have lP : (l : Zb) ∉ P := off l (by simp) Fact.out
  let x : Pt := ptP k inferInstance P hP
  have hv : ¬ ¬ ∀ a : (Σ v : HeightOneSpectrum (𝓞 k), CompletionUnits v), a.1 = x.v → _ := fun hn =>
    off (p x.v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 hn)))
      (p1 _) ((CharactersWithLocalConditions.nat_mem_under k P _).1 (x.ov ▸ p2 _))
  have m : g ∈ x.W := (weil.le x).1 hg
  have hb : weilReciprocityMap x ⟨g, m⟩ ∈ CompletionUnits x.v := mem_completionUnits_iff_valued.2 ((rec_val hc x _).trans (by
    rw [(deg_eq_zero m).2 hg]; rfl))
  have e1 := WeilDeligneTheory.R.loc_rec hc cc x.v P hP x.ov ⟨g, m⟩
  have e2 := e x.v (fun hl => lP ((WeilDeligneTheory.R.mem_over x.ov).2 hl)) _ hb
  have e3 := (not_not.1 hv) ⟨x.v, _, hb⟩ rfl
  have e4 : hecke k (LocalCoefficients.Lift.uH h) (WeilDeligneTheory.R.atF x.v (weilReciprocityMap x ⟨g, m⟩)) = 1 := by
    by_contra n
    exact e3 ⟨(mem_rootsOfUnity _ _).2 e2, n⟩
  have e5 : WeilDeligneTheory.R.ext1 (LocalCoefficients.Lift.uH h) g = 1 := e1.symm.trans e4
  rw [WeilDeligneTheory.R.ext1_mem _ hg.2] at e5
  exact congrArg Units.val e5

lemma deRham_of_inertia_eq_cyclotomic_zpow (fd : FiniteDimensional ℚ k) {θ : G → (Ol l)ˣ} (hr : IsRep (Gal k) (r1 θ))
    (ty : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q ⊓ Gal k, θ g = integralCyclotomicCharacter₂ l g ^ m Q) :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights 1 l k P (PolarisedDeformation.c1 θ) M := fun P hP hl =>
  ⟨_, (EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.character_crystalline_and_deRham (t := θ) (b := fun g => integralCyclotomicCharacter₂ l g ^ m P) (c := -m P) fd hP hl hr
    (fun g => eps_d g _) (ty P hP hl)).2⟩

lemma nrm [NumberField k] {θ : G → (Ol l)ˣ} (ι : Ql l ≃+* ℂ) (η : AutomorphicRepresentationsGL.Hecke k)
    (rc : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η fun g => ((θ g : Ol l) : Ql l)) {r : ℝ} (hr : ∀ x, ‖(η.χ x : ℂ)‖ = AutomorphicRepresentationsGL.abI x ^ r)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ) :
    ‖ι ((θ φ : Ol l) : Ql l)‖ = (GaloisComparison.qq k P : ℝ) ^ r := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  let x : Pt := AutomorphicRepresentationsGL.ptk k P hP
  have w : φ ∈ x.W := mem_weilGroup_of_isFrob hφ
  let v : AdelicSymplecticBasics.Pl k := x.v
  let b : (AdelicSymplecticBasics.Fv k v)ˣ := weilReciprocityMap x ⟨φ, w⟩
  have e : ι ((θ φ : Ol l) : Ql l) = ((η.loc v b : ℂˣ) : ℂ) := rc.2 P hP hl ⟨φ, w⟩
  have hv : Valued.v (b : AdelicSymplecticBasics.Fv k v) = WithZero.exp (1 : ℤ) :=
    (rec_val hc x _).trans (congrArg _ (deg_frob hφ))
  have n1 := SymplecticTransfer.norm_of_val _ hv
  have q : GaloisComparison.qq k P = Ideal.absNorm v.asIdeal := (weil.phi x).2.2.2
  have q' : SymplecticTransfer.qv v = (GaloisComparison.qq k P : ℝ) := by rw [q]; rfl
  rw [e, AutomorphicRepresentationsGL.Hecke.loc_apply, hr, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, n1, zpow_one, q']

theorem wt_of (hQ : IsQuadraticExtensionFld F k) [NumberField k] {θ : G → (Ol l)ˣ} (hr : IsRep (Gal k) (r1 θ))
    (nm : ∀ s ∈ Gal F, s ∉ Gal k → ∀ g ∈ Gal k, θ g * θ (s * g * s⁻¹) = integralCyclotomicCharacter₂ l g)
    (ty : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q ⊓ Gal k, θ g = integralCyclotomicCharacter₂ l g ^ m Q) :
    IsPureOfWeight₅ 1 k (WeilDeligneTheory.r1 fun g => uq l (θ g)) := by
  refine ⟨{l}, fun P hP off φ hφ z hz ι => ?_⟩
  have fd : FiniteDimensional ℚ k := inferInstance
  have lP : (l : Zb) ∉ P := off l (by simp) Fact.out
  obtain ⟨η, a, ν, rc, -, -, -⟩ := PolarisedDeformation.quotientKrullDim.setup ι θ hr (deRham_of_inertia_eq_cyclotomic_zpow fd hr ty)
  obtain ⟨r, hr'⟩ := ((AutomorphicRepresentationsGL.heckeAbs k).2 η).1
  obtain ⟨s, s1, s2⟩ := hQ.ne
  have ts : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr s k k := fun g => ⟨fun h => EllipticTateModule.DihedralAuxiliaryChoice.conj_mem_gal_of_isQuadraticExtension hQ s s1 g h, fun h => by
    simpa [mul_assoc] using EllipticTateModule.DihedralAuxiliaryChoice.conj_mem_gal_of_isQuadraticExtension hQ s⁻¹ ((Gal F).inv_mem s1) _ h⟩
  have := hP
  have f' : IsFrob k (s • P) (s * φ * s⁻¹) := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.frob (P := P) ts).2 (by simpa [mul_assoc] using hφ)
  have lP' : (l : Zb) ∉ s • P := fun h => lP (by simpa [smul_smul] using l_smul h s⁻¹)
  have n1 := nrm ι η rc hr' hP lP hφ
  have n2 := nrm ι η rc hr' (WeilDeligneTheory.max_smul s hP) lP' f'
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.qq ts P] at n2
  have e1 : ((θ φ : Ol l) : Ql l) * ((θ (s * φ * s⁻¹) : Ol l) : Ql l) = eps l φ := by
    rw [← coe_integralCyclotomicCharacter, ← nm s s1 s2 φ hφ.1]; rfl
  have ep : eps l φ = (GaloisComparison.qq k P : Ql l) := by
    rw [WeilDeligneTheory.eps_W lP (mem_weilGroup_of_isFrob hφ), deg_frob hφ, zpow_one]
  have e2 : ‖ι ((θ φ : Ol l) : Ql l)‖ * ‖ι ((θ (s * φ * s⁻¹) : Ol l) : Ql l)‖ = (GaloisComparison.qq k P : ℝ) := by
    rw [← norm_mul, ← map_mul, e1, ep, map_natCast, Complex.norm_natCast]
  rw [n2] at e2
  rw [chp, roots_X_sub_C, Multiset.mem_singleton] at hz
  subst hz
  rw [pow_one]
  show ‖ι ((θ φ : Ol l) : Ql l)‖ = √(GaloisComparison.qq k P : ℝ)
  rw [← e2, n1, Real.sqrt_mul_self (Real.rpow_nonneg (by positivity) _)]

theorem psi1 : T.CMTypeCharacterExists := by
  rintro l _ k m ⟨F, hF, hQ, hc⟩ hm
  obtain ⟨θ, a1, a2, a3⟩ := exists_character_mul_conj_eq_cyclotomic hF hQ hc hm
  have := EllipticTateModule.InertiaCyclotomicReciprocity.numberField_intermediateField k hQ.fd
  have hθ := (isRep_rankOne_iff_isWeilCharacter.1 a1).1
  have ct := (isRep_rankOne_iff_isWeilCharacter.1 a1).2
  have one : θ 1 = 1 := by simpa using hθ 1 (one_mem _) 1 (one_mem _)
  have ch : AutomorphicRepresentationsGL.IsChr (Gal k) (fun g => ((θ g : Ol l) : Ql l)) :=
    ⟨fun a ha b hb => by simp [hθ a ha b hb], by simp [one], ct⟩
  obtain ⟨B, hB⟩ := fin_ram ch
  refine ⟨fun g => uq l (θ g), ⟨TensorProductLifting.isHom_diagonalCharacters_iff.2 fun _ a ha b hb => by simp [hθ a ha b hb], ?_, B, fun P hP off g hg => ?_⟩,
    fun P hP hl g hg => ?_, wt_of hQ a1 a2 a3⟩
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [r1v]
    exact ct
  · exact r1_one' (Units.ext (hB P hP off g hg))
  · show (uq l (θ g) : Ql l) = _
    rw [a3 P hP hl g hg]
    exact coe_epsO_zpow g _

end CMTypeCharacterWeights₂

end AbelianSurfaceModularity
end
end
section
noncomputable section
namespace AbelianSurfaceModularity

theorem unramifiedAtLFiniteOrder_holds : T.UnramifiedAtLFiniteOrder := fun _ _ _ _ fd => ⟨fun hR hT => CMTypeCharacterWeights₂.fin1 fd hR hT,
  fun _ _ h h' _ hP hl => CMTypeCharacterWeights₂.c2 fd h h' hP hl,
  fun hc _ T _ hg _ hP hl => CMTypeCharacterWeights₂.c3 fd hc T hg hP hl, fun hc hO => CMTypeCharacterWeights₂.c4 hc hO⟩

theorem psi : T.CMTypeCharacterExists := CMTypeCharacterWeights₂.psi1

end AbelianSurfaceModularity

end
end
