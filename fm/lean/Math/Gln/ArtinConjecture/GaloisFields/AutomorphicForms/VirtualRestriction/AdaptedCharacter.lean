import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.VirtualRestriction.DistinctConjugates
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex UniqueFactorizationMonoid
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantMultiplierVirtual
open ArtinGalois.Pair ArtinGalois.Aut ArtinGalois.LocalGlobalCompatibilityInputs ArtinGaloisProofs.HeckeCharacterOfForm

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]

theorem char_of_dens (hD : Dens) (C : Finset (InfiniteAdeleRing K)ˣ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : (RamanujanSelberg.Ad K)ˣ →* Circle, IsUnitaryHeckeCharacter₇ χ ∧ ∀ Y ∈ C, dist (χ (infiniteIdeleInclusion Y)) (XiU Y) < δ := by
  let B : Subgroup (RamanujanSelberg.Ad K)ˣ :=
    { carrier := IdelesSupportedOn (∅ : Finset (RamanujanSelberg.Pl K))
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {a b} ha hb v hv => by
        show a.val.2 v * b.val.2 v = 1
        rw [ha v hv, hb v hv, mul_one]
      inv_mem' := fun {a} ha v hv => by
        have h : a.val.2 v * (a⁻¹).val.2 v = 1 := congrArg (fun y : RamanujanSelberg.Ad K => y.2 v) a.mul_inv
        rwa [ha v hv, one_mul] at h }
  let p : (RamanujanSelberg.Ad K)ˣ →* (InfiniteAdeleRing K)ˣ := Units.map (MonoidHom.fst (InfiniteAdeleRing K) _)
  have pc : Continuous p := Continuous.units_map _ continuous_fst
  let ξ : B →* Circle := (XiU.comp p).comp B.subtype
  have hξ : Continuous ξ := XiU_cont.comp (pc.comp continuous_subtype_val)
  have hm : ∀ Y, infiniteIdeleInclusion Y ∈ B := fun Y v _ => rfl
  obtain ⟨χ, h1, h2⟩ := ((hD K ∅ B ξ (subset_of_eq rfl) hξ).1 rfl)
    ((fun Y => (⟨infiniteIdeleInclusion Y, hm Y⟩ : B)) '' (C : Set (InfiniteAdeleRing K)ˣ)) δ (C.finite_toSet.image _).isCompact hδ
  refine ⟨χ, h1, fun Y hY => ?_⟩
  have := h2 _ ⟨Y, hY, rfl⟩
  rwa [show ξ ⟨infiniteIdeleInclusion Y, hm Y⟩ = XiU Y from congrArg XiU (Units.ext rfl)] at this

variable [Algebra K M]

theorem norm_cong [IsGalois K M] {m : ℕ} (hm : 0 < m) {x : 𝓞 M} (h : (m : 𝓞 M) ∣ x - 1) :
    (m : 𝓞 K) ∣ Algebra.intNorm (𝓞 K) (𝓞 M) x - 1 := by
  set y := Algebra.intNorm (𝓞 K) (𝓞 M) x with hy
  let I : Ideal (𝓞 M) := Ideal.span {(m : 𝓞 M)}
  have e : algebraMap (𝓞 K) (𝓞 M) y = ∏ s : M ≃ₐ[K] M, galRestrict (𝓞 K) K M (𝓞 M) s x :=
    RingOfIntegers.ext (by
      rw [show ((algebraMap (𝓞 K) (𝓞 M) y : 𝓞 M) : M) = algebraMap K M (y : K) from rfl,
        show (y : K) = Algebra.norm K (x : M) from Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := M) x,
        Algebra.norm_eq_prod_automorphisms]
      refine Eq.trans ?_ (map_prod (algebraMap (𝓞 M) M) _ _).symm
      exact Finset.prod_congr rfl fun s _ => (algebraMap_galRestrict_apply (𝓞 K) s x).symm)
  have h1 : ∀ s : M ≃ₐ[K] M, Ideal.Quotient.mk I (galRestrict (𝓞 K) K M (𝓞 M) s x) = 1 := by
    intro s
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    simpa using map_dvd (galRestrict (𝓞 K) K M (𝓞 M) s) h
  have h2 : (m : 𝓞 M) ∣ algebraMap (𝓞 K) (𝓞 M) y - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_one, e, map_prod]
    exact Finset.prod_eq_one fun s _ => h1 s
  obtain ⟨q, hq⟩ := h2
  have hi : IsIntegral ℤ (((y : K) - 1) / m) := by
    rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K M).injective]
    have : algebraMap K M (((y : K) - 1) / m) = (q : M) := by
      have hm' : (m : M) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      have := congrArg (fun z : 𝓞 M => (z : M)) hq
      simp at this
      rw [map_div₀, map_sub, map_one, map_natCast, div_eq_iff hm', mul_comm]
      exact this
    rw [this]; exact q.isIntegral_coe
  refine ⟨⟨_, hi⟩, RingOfIntegers.ext ?_⟩
  have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  show ((y : K) - 1 : K) = (m : K) * (((y : K) - 1) / m)
  rw [mul_div_cancel₀ _ hm']

theorem adapted [IsGalois ℚ M] (hD : Dens) : ∃ f : RamanujanSelberg.Form K, f.n = 1 ∧ Sph f.φ ∧
    ∀ g : M ≃ₐ[ℚ] M, (∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x) → ∀ N : ℕ, 0 < N →
      ¬ EqAtAlmostAllPlaces ((cj g (res M (cuspFormDatum f))) ^ N) ((res M (cuspFormDatum f)) ^ N) := by
  have : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  choose x hx1 hx2 using fun g : {g : M ≃ₐ[ℚ] M // ∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x} =>
    witness g.1 g.2
  let Y1 := fun g => atInf (nm (K := K) (gU g.1 (x g)))
  let Y2 := fun g => atInf (nm (K := K) (x g))
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > (0 : ℝ), ∀ g, 3 * δ ≤ dist (XiU (Y1 g)) (XiU (Y2 g)) := by
    rcases isEmpty_or_nonempty {g : M ≃ₐ[ℚ] M // ∃ x : K, g (algebraMap K M x) ≠ algebraMap K M x} with h | h
    · exact ⟨1, one_pos, fun g => h.elim g⟩
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun g => dist (XiU (Y1 g)) (XiU (Y2 g))) / 3,
        div_pos ((Finset.lt_inf'_iff _).2 fun g _ => dist_pos.2 (hx2 g)) three_pos, fun g => ?_⟩
      rw [mul_div_cancel₀ _ (three_ne_zero' ℝ)]
      exact Finset.inf'_le _ (Finset.mem_univ g)
  obtain ⟨χ, hχ, hC⟩ := char_of_dens hD (Finset.univ.image Y1 ∪ Finset.univ.image Y2) δ0
  refine ⟨⟨1, one_pos, toG χ, isCuspForm_formOfCharacter hχ⟩, rfl, spherical_formOfCharacter hχ, fun g hg N hN hAE => ?_⟩
  set f : RamanujanSelberg.Form K := ⟨1, one_pos, toG χ, isCuspForm_formOfCharacter hχ⟩
  obtain ⟨m1, hm1, hpr⟩ := principal hχ
  set r := res M (cuspFormDatum f) with hr
  have hev : ∀ᶠ P : RamanujanSelberg.Pl M in cofinite, (∀ j, r P j = (χ (uF (P.under (𝓞 K)) (unif (P.under (𝓞 K)))) : ℂ) ^ (P.asIdeal.inertiaDeg (𝓞 K) * j)) ∧
      (∀ j, r (gp g P) j = (χ (uF ((gp g P).under (𝓞 K)) (unif ((gp g P).under (𝓞 K)))) : ℂ) ^ ((gp g P).asIdeal.inertiaDeg (𝓞 K) * j)) ∧
      ∀ j, 0 < j → ((cj g r) ^ N) P j = (r ^ N) P j := by
    have e := ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := M) (eventually_formDatum_heckeCharacter_eq_pow hχ)
    filter_upwards [e, (galoisPlace_injective g).tendsto_cofinite.eventually e, hAE] with P h1 h2 h3
    exact ⟨fun j => h1 _, fun j => h2 _, h3⟩
  rw [eventually_cofinite] at hev
  set m := m1 * ∏ P ∈ hev.toFinset, Ideal.absNorm P.asIdeal with hm
  have m0 : 0 < m := Nat.mul_pos hm1 (Finset.prod_pos fun P _ =>
    Nat.pos_of_ne_zero fun e => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 e))
  have local' : ∀ P : RamanujanSelberg.Pl M, (m : 𝓞 M) ∉ P.asIdeal →
      psi χ (Ideal.relNorm (𝓞 K) (g • P.asIdeal)) ^ N = psi χ (Ideal.relNorm (𝓞 K) P.asIdeal) ^ N := by
    intro P hP
    have good : P ∉ hev.toFinset := fun hmem => hP (by
      rw [hm, ← Finset.prod_erase_mul _ _ hmem, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _))
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at good
    obtain ⟨h1, h2, h3⟩ := good
    have pn : ∀ Q : RamanujanSelberg.Pl M, psi χ (Ideal.relNorm (𝓞 K) Q.asIdeal) =
        χ (uF (Q.under (𝓞 K)) (unif (Q.under (𝓞 K)))) ^ Q.asIdeal.inertiaDeg (𝓞 K) := fun Q => by
      haveI : Q.asIdeal.LiesOver (Q.under (𝓞 K)).asIdeal := ⟨rfl⟩
      rw [Ideal.relNorm_eq_pow_of_isMaximal Q.asIdeal (Q.under (𝓞 K)).asIdeal, psi_pow]
    refine Circle.ext ?_
    rw [show g • P.asIdeal = (gp g P).asIdeal from rfl, pn, pn, Circle.coe_pow, Circle.coe_pow, Circle.coe_pow,
      Circle.coe_pow]
    have := h3 1 one_pos
    simp only [Pi.pow_apply, cj, h1, h2, mul_one] at this
    exact this
  let G : Mˣ →* Circle := ((χ.comp infiniteIdeleInclusion).comp atInf).comp ((nm (K := K)).comp (gU g)) /
    ((χ.comp infiniteIdeleInclusion).comp atInf).comp (nm (K := K))
  have ψI : ∀ J : Ideal (𝓞 M), J ≠ 0 → (∀ P : RamanujanSelberg.Pl M, P.asIdeal ∣ J → (m : 𝓞 M) ∉ P.asIdeal) →
      psi χ (Ideal.relNorm (𝓞 K) (g • J)) ^ N = psi χ (Ideal.relNorm (𝓞 K) J) ^ N := by
    intro J
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun h => absurd rfl h
    | h₂ u hu =>
      intro _ _
      obtain rfl := Ideal.isUnit_iff.1 hu
      rw [← Ideal.one_eq_top, smul_one]
    | h₃ a p ha hp ih =>
      intro _ hd
      have hg' : ∀ I : Ideal (𝓞 M), I ≠ 0 → g • I ≠ 0 := fun I hI e => hI (by simpa using congrArg (fun I => g⁻¹ • I) e)
      have hrn : ∀ I : Ideal (𝓞 M), I ≠ 0 → Ideal.relNorm (𝓞 K) I ≠ 0 := fun I hI e => hI (Ideal.relNorm_eq_bot_iff.1 e)
      rw [smul_mul', map_mul, map_mul, psi_mul χ (hrn _ (hg' _ hp.ne_zero)) (hrn _ (hg' _ ha)),
        psi_mul χ (hrn _ hp.ne_zero) (hrn _ ha), mul_pow, mul_pow, ih ha fun P hP => hd P (hP.mul_left _)]
      exact congrArg (· * _) (local' ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ (hd ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ (dvd_mul_right _ _)))
  have hG : ∀ y : Mˣ, ∀ y₀ : 𝓞 M, (y₀ : M) = y → (m : 𝓞 M) ∣ y₀ - 1 → G y ^ N = 1 := by
    intro y y₀ hy hd
    have hy0 : y₀ ≠ 0 := fun e => y.ne_zero (by rw [← hy, e]; rfl)
    have hd' : (m : 𝓞 M) ∣ g • y₀ - 1 := by
      obtain ⟨q, hq⟩ := hd
      refine ⟨g • q, ?_⟩
      rw [← smul_one g, ← smul_sub, hq, smul_mul']
      congr 1
      exact map_natCast (MulSemiringAction.toRingHom _ (𝓞 M) g) m
    have key : ∀ z : Mˣ, ∀ z₀ : 𝓞 M, (z₀ : M) = z → (m : 𝓞 M) ∣ z₀ - 1 →
        χ (infiniteIdeleInclusion (atInf (nm (K := K) z))) * psi χ (Ideal.relNorm (𝓞 K) (Ideal.span {z₀})) = 1 := by
      intro z z₀ hz hdz
      rw [Ideal.relNorm_singleton]
      refine hpr _ _ ?_ ((Nat.cast_dvd_cast (dvd_mul_right _ _)).trans (norm_cong m0 hdz))
      exact (Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := M) z₀).trans (congrArg _ hz)
    have k1 := key (gU g y) (g • y₀) (by show g (y₀ : M) = g (y : M); rw [hy]) hd'
    have k2 := key y y₀ hy hd
    have e := ψI (Ideal.span {y₀}) (by simpa using hy0) fun P hP hmP => P.isPrime.ne_top (by
      refine (Ideal.eq_top_iff_one _).2 ?_
      obtain ⟨q, hq⟩ := hd
      have h1 : y₀ ∈ P.asIdeal := Ideal.dvd_span_singleton.1 hP
      rw [show (1 : 𝓞 M) = y₀ - m * q by rw [← hq]; ring]
      exact sub_mem h1 (Ideal.mul_mem_right _ _ hmP))
    rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton, MulSemiringAction.toRingHom_apply] at e
    show (χ (infiniteIdeleInclusion (atInf (nm (K := K) (gU g y)))) / χ (infiniteIdeleInclusion (atInf (nm (K := K) y)))) ^ N = 1
    rw [eq_inv_of_mul_eq_one_left k1, eq_inv_of_mul_eq_one_left k2, div_pow, inv_pow, inv_pow, e, div_self']
  have hc : ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ y : Mˣ, (∀ s : M →+* ℂ, ‖s y - 1‖ < ε) → ‖(G y : ℂ) - 1‖ < δ := by
    intro d hd
    obtain ⟨η, η0, hη⟩ := near_one (χ.comp infiniteIdeleInclusion) (hχ.1.comp (Continuous.units_map _ (continuous_id.prodMk continuous_const))) (d / 2) (half_pos hd)
    have ev : ∀ᶠ X in 𝓝 (fun _ : M →+* ℂ => (1 : ℂ)), ∀ w : InfinitePlace K,
        ‖prodAt w.embedding (fun t => X (t.comp (g : M →+* M))) - 1‖ < η ∧ ‖prodAt w.embedding X - 1‖ < η := by
      refine eventually_all.2 fun w => .and ?_ ?_
      · refine (((prodAt_cont _).comp (continuous_pi fun t => continuous_apply _)).sub continuous_const).norm.continuousAt.eventually_lt
          continuousAt_const ?_
        simpa [prodAt] using η0
      · refine ((prodAt_cont _).sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const ?_
        simpa [prodAt] using η0
    obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 ev
    refine ⟨ε, ε0, fun y hy => ?_⟩
    have hh := hε (y := fun t : M →+* ℂ => t (y : M)) ((dist_pi_lt_iff ε0).2 fun t => by rw [dist_eq_norm]; exact hy t)
    have a := hη (nm (K := K) (gU g y)) fun w => lt_of_eq_of_lt (congrArg (‖· - 1‖) (norm_emb _ _)) (hh w).1
    have b := hη (nm (K := K) y) fun w => lt_of_eq_of_lt (congrArg (‖· - 1‖) (norm_emb _ _)) (hh w).2
    show ‖((χ (infiniteIdeleInclusion (atInf (nm (K := K) (gU g y)))) / χ (infiniteIdeleInclusion (atInf (nm (K := K) y))) : Circle) : ℂ) - 1‖ < d
    rw [Circle.coe_div, div_sub_one (Circle.coe_ne_zero _), norm_div, Circle.norm_coe, div_one]
    simp only [MonoidHom.comp_apply] at a b
    refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ 1 _) ?_
    rw [norm_sub_rev (1 : ℂ)]
    linarith
  have h1 : G (x ⟨g, hg⟩) = 1 := vanish G hc hN m0 hG _ (hx1 _)
  have e : χ (infiniteIdeleInclusion (Y1 ⟨g, hg⟩)) = χ (infiniteIdeleInclusion (Y2 ⟨g, hg⟩)) := div_eq_one.1 h1
  have a := hC (Y1 ⟨g, hg⟩) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have b := hC (Y2 ⟨g, hg⟩) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have t := dist_triangle_left (XiU (Y1 ⟨g, hg⟩)) (XiU (Y2 ⟨g, hg⟩)) (χ (infiniteIdeleInclusion (Y1 ⟨g, hg⟩)))
  rw [← e] at b
  linarith [hδ ⟨g, hg⟩]

end ArtinGaloisProofs.InvariantMultiplierVirtual
