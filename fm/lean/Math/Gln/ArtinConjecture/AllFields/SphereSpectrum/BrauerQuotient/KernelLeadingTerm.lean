import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.StaircaseDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.AbsoluteClassEquivariant
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.AbsoluteClass
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.NormalFrame
noncomputable section
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient
open Ch ArtinAllFields.Cx Kron K
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K L R G G₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G]
  [MulSemiringAction G L] [Group G₀] {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G}

theorem IsLayer.exists_isKernelStaircase [MulSemiringAction G₀ K] (h : IsLayer X T Y S i σ) {E : Type} [Field E] [NumberField E] [Algebra E K] [Algebra E L]
    [SMulCommClass G E L] [SMulCommClass G₀ E K] (hi : ∀ x, i (algebraMap E K x) = algebraMap E L x) {P χ} {μ : Set (Af E) → R} (base : IsBase Y P χ μ)
    {e : EqKer N L R G} {e₀ : EqKer N K R G₀} (k : IsKerOf P χ μ e) (k₀ : IsKerOf P (χ ^ p) (μ ^ p) e₀) :
    ∃ (n : ℤ) (a : Eˣ) (B H : _), IsUnit (n : R) ∧ IsKernelStaircase Y S i σ e e₀ (n * χ a) B H := by
  obtain ⟨d, b, c, hc, sy, rfl⟩ := k
  obtain ⟨d₀, b₀, c₀, hc₀, sy₀, rfl⟩ := k₀
  obtain ⟨e, ψ, ψσ, ψγ, ψy⟩ := exists_frame hi h.order h.fixed b b₀ P (Fin N × Fin N)
  have := b₀.index_nonempty
  replace ψσ : tau E e = ψ * galoisMatrix b _ σ * ψ⁻¹ := eq_mul_inv_of_mul_eq ψσ.symm
  obtain ⟨ρ, hρ⟩ : ∃ ρ : GeneralLinearOver L N × GeneralLinearOver L N →* GL ((Fin N × Fin N) × Fin d) E, ∀ γ, ρ γ = ψ * restrictScalarsGL₂ b (Zeta.homSpaceRep γ) * ψ⁻¹ :=
    ⟨(MulAut.conj ψ).toMonoidHom.comp ((restrictScalarsGL₂ b).comp Zeta.homSpaceRep), fun _ => rfl⟩
  have it (j : ℕ) : (generalLinearEmbeddingMap (N := N) (gal L σ))^[j] = generalLinearEmbeddingMap (gal L (σ ^ j)) := by
    induction j with
    | zero => ext γ a c; simp
    | succ j ih => ext γ a c; rw [Function.iterate_succ, ih, pow_succ]; exact smul_smul ..
  have inj : Function.Injective (generalLinearEmbeddingMap (N := N) i) := Units.map_injective (Matrix.map_injective i.injective)
  have fix (γ : GeneralLinearOver L N) : generalLinearEmbeddingMap (gal L σ) γ = γ ↔ γ ∈ Set.range (generalLinearEmbeddingMap i) := by
    rw [h.fixed.gk]
    refine ⟨fun f τ => Units.ext (Matrix.ext fun a c => ?_), fun f => f ⟨σ, Subgroup.mem_zpowers σ⟩⟩
    exact smul_eq_self_of_mem_zpowers τ.2 (congrArg (fun γ : GeneralLinearOver L N => γ.val a c) f)
  obtain ⟨κ, uκ, B, Bm, H, Hm, all⟩ := exists_abs e base.char (h.up.odd.of_dvd_nat (h.order ▸ orderOf_dvd_natCard σ)) hc sy hc₀ sy₀ base.unit ρ
    ((restrictScalarsGL₂ b₀).comp Zeta.homSpaceRep) ((generalLinearEmbeddingMap i).prodMap (generalLinearEmbeddingMap i)) ((generalLinearEmbeddingMap (gal L σ)).prodMap (generalLinearEmbeddingMap (gal L σ))) (inj.prodMap inj)
    (fun γ => by simp only [MonoidHom.coe_prodMap, Set.range_prodMap, Set.mem_prod, ← fix]; exact Prod.ext_iff)
    (by rw [MonoidHom.coe_prodMap, Prod.map_iterate, it, ← h.order, pow_orderOf_eq_one, gal_one]; rfl)
    (fun γ => by simp [hρ, ψσ, homGeneralLinear_map, restrictScalars_map_eq_galoisMatrix_conj, mul_assoc]) (fun γ => by simp [hρ, homGeneralLinear_map, ψγ]) h.order (ψ * galoisMatrix b _ ·)
    fun g => by simp [ψσ, mul_assoc]
  have := X.totallyComplex
  have := Y.totallyComplex
  rw [card_eq_symmetricSpace_dim b base.rank, card_eq_symmetricSpace_dim b₀ base.rank] at all
  obtain ⟨dB, dH, cl, ht, ld⟩ := all
  have m := chart_punct (N := N) b h.up base.side base.ne
  let ker (x : List (((GeneralLinearOver L N × GeneralLinearOver L N) × G) × Bool) → _ → R) : EqKer N L R G := fun s U => χ ψ.det * ab x s (mv P ψ (chart b P '' U))
  have pre {x} (xm : x ∈ endCo P χ (fun γ => Prod.map (γ * ·) (@id G)) ρ) : IsPreKer Y S (ker x) :=
    ⟨funext fun _ => mul_zero _, fun s => (((ab_dist xm s).image (actHomeo P ψ) fun y => (act_mem_punct P ψ y).2).image _ m).const_mul _, fun γ s U _ => by
      refine congrArg _ (.trans ?_ (ab_eqv xm γ s _))
      rw [show χ (ρ γ).det = 1 by simp [hρ, RestrictionOfScalars.det_restrictScalarsGL, base.one], one_mul]
      simp only [mv, Set.image_image, chart_mvMat b base.side, hρ, Kron.act_mul, act_inv_act]⟩
  have gl (j : ℕ) (U : Set (Mat L N N)) :
      mv P ψ (chart b P '' ((·.map (finiteAdeleEmbeddingMap (gal L (σ ^ j)))) '' U)) = (mv P (tau E e))^[j] (mv P ψ (chart b P '' U)) := by
    rw [mv_iterate, ψσ, conj_pow]; simp only [mv, Set.image_image, chart_gal, Kron.act_mul, act_inv_act, map_pow]
  have am (n) (x : ℕ → R) : alt p n (fun j => χ ψ.det * x j) = χ ψ.det * alt p n x := alt_smul (χ ψ.det) x
  simp only [tot_apply, MonoidHom.coe_prodMap, Prod.map_iterate, it, mul_left_iterate, Units.neg_smul, one_smul, add_neg_eq_zero] at cl ht
  refine ⟨κ, ψ.det, _, _, uκ, pre (comap_mem Bm (Prod.map Prod.fst id) id (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl), pre Hm,
    fun s => ?_, fun s l => ?_, fun s l => ?_, fun s U t => ?_, fun s U t => ?_, fun s U l t _ => ?_⟩
  · ext U; simp only [ker, ← ab_map, List.map_map]; rfl
  · ext U; simp [ker, ← ab_map, dB (s.map Prod.fst) (by rwa [List.length_map])]
  · ext U; simp [ker, dH s l]
  · simp only [kerAct, ker, ← ab_map, gl, am, ArtinSoluble.Z.K.cob_mul]
    refine congrArg _ ?_
    simpa only [ArtinSoluble.Z.K.cob_map, List.length_map, List.map_map, Prod.map_fst'] using cl (s.map Prod.fst) (mv P ψ (chart b P '' U))
  · simp only [kerAct, ker, ← ab_map, gl, am, ArtinSoluble.Z.K.cob_mul]
    rw [← mul_add, add_assoc, ht s _ (test_mv.2 (t.image _ m)), mul_sub, resKer, resSet_chart b P t, ← absKer_eqv hc (t.image _ m) ψ]
    simp [absKer, Function.comp_def, hρ, mul_assoc]
  · have ce : Topology.IsClosedEmbedding fun y : Mat K N N => y.map (finiteAdeleEmbeddingMap i) := (isClosedEmbedding_finiteAdeleEmbeddingMap i).matrix_map
    have t₀ : IsTest .univ ((·.map (finiteAdeleEmbeddingMap i)) ⁻¹' U : Set (Mat K N N)) := ⟨ce.isCompact_preimage t.1, t.2.preimage ce.continuous, Set.subset_univ _⟩
    have st : dl e ⁻¹' mv P ψ (chart b P '' U) = chart b₀ P '' ((·.map (finiteAdeleEmbeddingMap i)) ⁻¹' U) := Set.ext <| (chart b₀ P).surjective.forall.2 fun y => by
      rw [(chart b₀ P).injective.mem_set_image, Set.mem_preimage, chart_apply, ← ψy, mv, (act_injective P ψ).mem_set_image]
      exact (chart b P).injective.mem_set_image (a := y.map (finiteAdeleEmbeddingMap i))
    simp only [ker, ← ab_map, List.map_map]
    refine (congrArg _ (ld s _ l (test_mv.2 (t.image _ m)))).trans ?_
    rw [resKer, resSet_chart b₀ P t₀, st, mul_left_comm, mul_assoc]
    simp [absKer, Function.comp_def]

end ArtinAllFields.SphereSpectrum.BrauerQuotient
