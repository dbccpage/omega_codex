import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.Saturation
namespace AbsoluteGrothendieck.DeterminantFactorization.Hi
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hi_four (Q : Type) [CommGroup Q] [Finite Q] [Fintype (Q →* ℂ_[p]ˣ)] (β : Q → ℂ_[p]) :
    ∃ a : (Q →* ℂ_[p]ˣ) → ℂ_[p], ∀ q, β q = ∑ ψ, a ψ * (ψ q : ℂ_[p]) := by
  haveI := Fintype.ofFinite Q
  haveI : NeZero (Monoid.exponent Q) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have li : LinearIndependent ℂ_[p] fun (ψ : Q →* ℂ_[p]ˣ) (q : Q) => (ψ q : ℂ_[p]) :=
    (linearIndependent_monoidHom Q ℂ_[p]).comp (fun ψ : Q →* ℂ_[p]ˣ => (Units.coeHom ℂ_[p]).comp ψ)
      fun ψ ψ' h => MonoidHom.ext fun q => Units.ext (DFunLike.congr_fun h q)
  have top := li.span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity])
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (top ▸ Submodule.mem_top (x := β))
  exact ⟨a, fun q => by rw [← ha]; simp⟩

theorem hi_beta (Q ι : Type) [CommGroup Q] [Fintype ι] (Sb : Subgroup Q) (s : ι → Q) (hs : Function.Injective s)
    (hr : ∀ t, t ∈ Sb ↔ ∃ i, s i = t) : ∃ β : Q → ℂ_[p], (∀ q, ‖β q‖ ≤ 1) ∧ ∀ q, ∑ i, β (s i * q) = 1 := by
  classical
  refine ⟨fun q => if q = (q : Q ⧸ Sb).out then 1 else 0, fun q => by dsimp only; split_ifs <;> simp, fun q => ?_⟩
  obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul Sb q
  obtain ⟨i, hi⟩ := (hr t).1 t.2
  have e : ∀ j, ((s j * q : Q) : Q ⧸ Sb) = (q : Q ⧸ Sb) := fun j => by
    rw [mul_comm]
    exact QuotientGroup.mk_mul_of_mem q ((hr _).2 ⟨j, rfl⟩)
  simp only [e, ht, ← hi, mul_comm q, mul_left_inj, hs.eq_iff]
  simp

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem hi_m (hG : GalHyp p H0 F ρ) (V S : Subgroup F) [V.Normal] (hV : IsOpen (V : Set F))
    (hc : ∀ a b : F, (a * b)⁻¹ * (b * a) ∈ V) (hS : V ≤ S) [Fintype (S ⧸ V.subgroupOf S)] (l : F → ℤ_[p])
    (hl : IsHom p ⊤ l) : ∃ m ∈ ContinuousPadicComplexHoms p V, (∀ v, ‖m v‖ ≤ 1) ∧ ∀ u : V, padicIntToComplexPadic p (l u) =
      ∑ i : S ⧸ V.subgroupOf S, m ⟨(i.out : F) * u * (i.out : F)⁻¹, Subgroup.Normal.conj_mem ‹_› _ u.2 _⟩ := by
  classical
  obtain ⟨R, b, hb⟩ := hG.2.2.2.1
  obtain ⟨e, he⟩ := hG.2.2.1 V hV ‹_›
  haveI : Finite (F ⧸ V) := Subgroup.index_ne_zero_iff_finite.1 (he ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  letI : CommGroup (F ⧸ V) := { (inferInstance : Group (F ⧸ V)) with
    mul_comm := fun a b => QuotientGroup.induction_on a fun a => QuotientGroup.induction_on b fun b =>
      QuotientGroup.eq.2 (hc a b) }
  haveI := Fintype.ofFinite ((F ⧸ V) →* ℂ_[p]ˣ)
  obtain ⟨β, hβ1, hβ⟩ := hi_beta (p := p) (F ⧸ V) (S ⧸ V.subgroupOf S) (S.map (QuotientGroup.mk' V))
    (fun i => ((i.out : F) : F ⧸ V)) (fun i j h => by
      rw [← QuotientGroup.out_eq' i, ← QuotientGroup.out_eq' j]
      exact QuotientGroup.eq.2 (QuotientGroup.eq (s := V).1 h)) fun t => ⟨by
      rintro ⟨g, hg, rfl⟩
      obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (V.subgroupOf S) ⟨g, hg⟩
      exact ⟨(⟨g, hg⟩ : S), by rw [hv]; exact QuotientGroup.mk_mul_of_mem g v.2⟩, by
      rintro ⟨i, rfl⟩
      exact ⟨_, i.out.2, rfl⟩⟩
  obtain ⟨a, ha⟩ := hi_four (F ⧸ V) β
  have ex := fun ψ : (F ⧸ V) →* ℂ_[p]ˣ => ((free_basis_exists_homs p F ⊤ R b isOpen_univ hb).2.2
    ((ψ.comp (QuotientGroup.mk' V)).comp (⊤ : Subgroup F).subtype) ⟨by
      haveI : DiscreteTopology (F ⧸ V) := QuotientGroup.discreteTopology hV
      exact (IsLocallyConstant.of_discrete ψ).comp_continuous
        (QuotientGroup.continuous_mk.comp continuous_subtype_val), e, fun v => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_pow, ← he, Subgroup.index, pow_card_eq_one', map_one]⟩
    fun i => padicIntToComplexPadic p (l (b i))).exists
  choose φ hφ hφb using ex
  let D : F → F ⧸ V → ℂ_[p] := fun x q => ∑ ψ, a ψ * (ψ q : ℂ_[p]) * φ ψ ⟨x, Subgroup.mem_top x⟩
  have Dc : ∀ q, Continuous fun x => D x q := fun q => continuous_finsetSum _ fun ψ _ =>
    continuous_const.mul ((hφ ψ).1.comp (continuous_id.subtype_mk fun _ => Subgroup.mem_top _))
  have Dm : ∀ x y q, D (x * y) q = D x q + D y (q * (x : F ⧸ V)) := fun x y q => by
    simp only [D, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    have := (hφ ψ).2 ⟨x, Subgroup.mem_top x⟩ ⟨y, Subgroup.mem_top y⟩
    rw [show (⟨x * y, Subgroup.mem_top _⟩ : (⊤ : Subgroup F)) = ⟨x, Subgroup.mem_top x⟩ * ⟨y, Subgroup.mem_top y⟩
      from rfl, this, map_mul, Units.val_mul]
    show _ * (_ + (ψ (x : F ⧸ V) : ℂ_[p]) * _) = _
    ring
  have D1 : ∀ q, D 1 q = 0 := fun q => by
    have := Dm 1 1 q
    rw [mul_one, QuotientGroup.mk_one, mul_one] at this
    linear_combination -this
  have Db : ∀ i q, D (b i) q = β q * padicIntToComplexPadic p (l (b i)) := fun i q => by
    simp only [D, ha, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ψ _ => by rw [← hφb ψ i]
  have dens := (AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates.magnusExpansion_holds₂ p F R b hG.2.2.1 hb).1
  have ιc : Continuous (padicIntToComplexPadic p) := (AddMonoidHomClass.isometry_of_norm (rankOneBaseCp p).ι
    (AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic p)).continuous
  have lc : Continuous l := continuousOn_univ.1 hl.1
  have bd : ∀ x q, ‖D x q‖ ≤ 1 := fun x => by
    have := dens {x | ∀ q, ‖D x q‖ ≤ 1} (by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun q => isClosed_le (Dc q).norm continuous_const) (fun q => by simp [D1])
      fun v hv r q => by
        rw [Dm, Db]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv q) ?_)
        rw [norm_mul, AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds.norm_padicIntToComplexPadic]
        exact mul_le_one₀ (hβ1 _) (norm_nonneg _) (PadicInt.norm_le_one _)
    exact (this ▸ Set.mem_univ x : x ∈ {x | ∀ q, ‖D x q‖ ≤ 1})
  have sm : ∀ x q, ∑ i : S ⧸ V.subgroupOf S, D x (((i.out : F) : F ⧸ V) * q) = padicIntToComplexPadic p (l x) := fun x => by
    have := dens {x | ∀ q, ∑ i : S ⧸ V.subgroupOf S, D x (((i.out : F) : F ⧸ V) * q) = padicIntToComplexPadic p (l x)} (by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun q => isClosed_eq (continuous_finsetSum _ fun i _ => Dc _) (ιc.comp lc))
      (fun q => by simp [D1, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_one₂ p hl, padicIntToComplexPadic])
      fun v hv r q => by
        simp only [Dm, Db, Finset.sum_add_distrib, hv q, mul_assoc, ← Finset.sum_mul, hβ, one_mul,
          hl.2 v (Subgroup.mem_top _) _ (Subgroup.mem_top _), padicIntToComplexPadic, map_add]
    exact (this ▸ Set.mem_univ x : x ∈ {x | ∀ q, ∑ i : S ⧸ V.subgroupOf S,
      D x (((i.out : F) : F ⧸ V) * q) = padicIntToComplexPadic p (l x)})
  have one : ∀ v : V, ((v : F) : F ⧸ V) = 1 := fun v => (QuotientGroup.eq_one_iff _).2 v.2
  refine ⟨fun v => D v 1, ⟨(Dc 1).comp continuous_subtype_val, fun u v => ?_⟩, fun v => bd _ _, fun u => ?_⟩
  · show D (u * v) 1 = D u 1 + D v 1
    rw [Dm, one, mul_one]
  · rw [← sm u 1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Dm (i.out : F) (i.out : F)⁻¹ 1
    rw [mul_inv_cancel, D1] at this
    show _ = D (_ * _ * _) 1
    rw [Dm, Dm, QuotientGroup.mk_mul, one]
    simp only [mul_one, one_mul] at this ⊢
    linear_combination this
end
end AbsoluteGrothendieck.DeterminantFactorization.Hi
