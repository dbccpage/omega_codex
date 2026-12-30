import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.FiniteMarking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.FrattiniBasisCompletion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.CommutatorsAndCharacters

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem mk_last {n : ℕ} (x : Fin (n + 1) → F) (h : Vals p x) (χ : F →* Multiplicative (ZMod p))
    (hχ : IsLocallyConstant χ) (h1 : ∀ c : Fin n, χ (x c.castSucc) = 1) : ∀ c, χ (x c) = 1 := by
  let E : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have hl := isLocallyConstantCharacter_toAdd χ hχ
  have hc : IsLocallyConstantCharacter (p ^ 1) ⊤ fun v => E.symm (Multiplicative.toAdd (χ v)) :=
    ⟨hl.1.comp E.symm, fun u hu v hv => by beta_reduce; rw [map_mul, toAdd_mul, map_add]⟩
  have h2 := (h 1 _).1 ⟨_, hc, fun c => rfl⟩
  rw [Fin.sum_univ_castSucc] at h2
  simp only [h1, toAdd_one, map_zero, Finset.sum_const_zero, zero_add] at h2
  exact Fin.lastCases (E.symm.injective (h2.trans (map_zero _).symm)) h1

theorem mk_all {n : ℕ} (x : Fin n → F) (h : Vals p x) (k : ℕ) (χ : F →* Multiplicative (ZMod (p ^ k)))
    (hχ : IsLocallyConstant χ) : χ (List.ofFn x).prod = 1 := by
  have h2 := (h k _).1 ⟨_, isLocallyConstantCharacter_toAdd χ hχ, fun c => rfl⟩
  apply Multiplicative.toAdd.injective
  rw [mk_map_prod, List.prod_ofFn, toAdd_prod, h2, toAdd_one]

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem mk_quot {m n' d : ℕ} {e : Fin m → (⊤ : Subgroup F)} (hP : ProP p F) (he : FreeSys p ⊤ m e)
    (x : Fin (n' + 1) → F) (hV : Vals p x) (hN : CupProductNondegenerateAt p x (Fin.last n')) (y : Fin d → F)
    (hS : mk_Sur p (fun c : Fin n' => x c.castSucc) y)
    (hG : ∀ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ → (∀ c : Fin n', χ (x c.castSucc) = 1) →
      (∀ j, χ (y j) = 1) → χ = 1) (N : Subgroup F) (hNo : IsOpen (N : Set F)) :
    ∃ (g : ℕ) (α β : Fin g → F) (u : Fin (n' + 1) → F), d = 2 * g ∧
      rel α β (fun c => u c * x c * (u c)⁻¹) ∈ N ∧
      ∀ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ → (∀ i, χ (α i) = 1) → (∀ i, χ (β i) = 1) →
        (∀ c, χ (x c) = 1) → χ = 1 := by
  have hH : ∀ κ : {κ : Fin d → ZMod p // κ ≠ 0}, ∃ (K K' : F →* Multiplicative (ZMod p)) (μ : F → ZMod p),
      IsLocallyConstant K ∧ IsLocallyConstant K' ∧ IsLocallyConstant μ ∧
      (∀ v w, μ (v * w) = μ v + μ w + Multiplicative.toAdd (K v) * Multiplicative.toAdd (K' w)) ∧
      (∀ c, K (x c) = 1) ∧ (∀ c, K' (x c) = 1) ∧ (∀ j, Multiplicative.toAdd (K (y j)) = κ.1 j) ∧
      μ (x (Fin.last n')) ≠ 0 ∧ ∀ c : Fin n', μ (x c.castSucc) = 0 := fun κ => by
    obtain ⟨K, h1, h2, h3⟩ := hS (fun _ => 1) (fun j => Multiplicative.ofAdd (κ.1 j))
    have h4 := mk_last x hV K h1 h2
    obtain ⟨κ', μ, ⟨-, h5, h6, h7⟩, h8, h9, h10⟩ := hN _ (isLocallyConstantCharacter_toAdd K h1)
      (fun h => κ.2 (funext fun j => by
        have := congrFun h (y j)
        beta_reduce at this
        rw [h3] at this
        exact this)) (fun c => by beta_reduce; rw [h4]; rfl)
    exact ⟨K, mk_hom κ' h5, μ, h1, mk_hom_lc _ _, h6, h7, h4, fun c => congrArg Multiplicative.ofAdd (h8 c),
      fun j => by rw [h3]; rfl, h9, fun c => h10 _ (Fin.castSucc_lt_last c).ne⟩
  choose K K' μ k1 k2 k3 k4 k5 k6 k7 k8 k9 using hH
  obtain ⟨E⟩ := nonempty_locallyConstant_hom_equiv_of_freeSys he (Multiplicative (ZMod p)) (PuncturedLineInertia.ProPGroups.isPGroup_multiplicative_zmod₇ p)
  have : Finite {t : F →* Multiplicative (ZMod p) // IsLocallyConstant t} := Finite.of_equiv _ E.symm
  have hU : IsOpen ((N : Set F) ∩ ((⋂ t : {t : F →* Multiplicative (ZMod p) // IsLocallyConstant t},
      {v | t.1 v = 1}) ∩ ⋂ κ, {v | μ κ v = 0})) :=
    hNo.inter ((isOpen_iInter_of_finite fun t => t.2.isOpen_fiber 1).inter
      (isOpen_iInter_of_finite fun κ => (k3 κ).isOpen_fiber 0))
  obtain ⟨M0, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    ⟨N.one_mem, Set.mem_iInter.2 fun t => map_one t.1, Set.mem_iInter.2 fun κ => mk_mu_one _ _ _ (k4 κ)⟩
  let M : Subgroup F := M0.toSubgroup
  have hMo : IsOpen (M : Set F) := M0.isOpen'
  have hMn : M.Normal := M0.isNormal'
  have hM1 : ∀ (t : F →* Multiplicative (ZMod p)), IsLocallyConstant t → ∀ v ∈ M, t v = 1 := fun t ht v hv =>
    Set.mem_iInter.1 (hM hv).2.1 ⟨t, ht⟩
  have hM2 : ∀ κ, ∀ v ∈ M, μ κ v = 0 := fun κ v hv => Set.mem_iInter.1 (hM hv).2.2 κ
  obtain ⟨k, hk⟩ := hP M hMo hMn
  have : M.FiniteIndex := ⟨by rw [hk]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hQ : IsPGroup p (F ⧸ M) := IsPGroup.of_card (n := k) (by rw [← hk]; rfl)
  have hlc : ∀ {G : Type} [Group G] (χ : F ⧸ M →* G), IsLocallyConstant (χ.comp (QuotientGroup.mk' M)) :=
    fun χ => PuncturedLineInertia.ProPGroups.isLocallyConstant_of_open_le_ker _ M hMo fun w hw => by
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff w).2 hw, map_one]
  obtain ⟨g, a, b, u, hd, hr, hg⟩ := mk_fin p hQ (fun c => (x c : F ⧸ M)) (fun j => (y j : F ⧸ M))
    (fun χ h1 h2 => by
      have h0 := hG _ (hlc χ) (fun c => h1 _) h2
      exact MonoidHom.ext fun q => QuotientGroup.induction_on q fun z => DFunLike.congr_fun h0 z)
    (PuncturedLineInertia.ProPGroups.mem_commutator_of_characters_eq_one hQ _ fun j χ => by
      have := mk_all x hV j _ (hlc χ)
      rw [MonoidHom.comp_apply, mk_map_prod] at this
      exact this)
    (fun κ hκ => by
      have hμ : ∀ v : F, μ ⟨κ, hκ⟩ (v : F ⧸ M).out = μ ⟨κ, hκ⟩ v := fun v => by
        obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul M v
        rw [hh, k4, hM2 _ _ h.2, hM1 _ (k2 _) _ h.2, toAdd_one, mul_zero, add_zero, add_zero]
      refine ⟨QuotientGroup.lift M (K ⟨κ, hκ⟩) (hM1 _ (k1 _)), QuotientGroup.lift M (K' ⟨κ, hκ⟩) (hM1 _ (k2 _)),
        fun z => μ ⟨κ, hκ⟩ z.out, fun v w => ?_, k5 _, k6 _, k7 ⟨κ, hκ⟩, ?_, fun c => ?_⟩
      · obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective v
        obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
        beta_reduce
        rw [← QuotientGroup.mk_mul, hμ, hμ, hμ]
        exact k4 _ v w
      · exact fun h => k8 _ ((hμ _).symm.trans h)
      · exact (hμ _).trans (k9 _ c))
  choose α hα using fun i => QuotientGroup.mk_surjective (a i)
  choose β hβ using fun i => QuotientGroup.mk_surjective (b i)
  choose v hv using fun i => QuotientGroup.mk_surjective (u i)
  refine ⟨g, α, β, v, hd, (hM (show _ ∈ M from ?_)).1, fun χ h0 h1 h2 h3 => ?_⟩
  · rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, as_rel_map, ← hr]
    simp only [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hα, hβ, hv]
  · have := hg (QuotientGroup.lift M χ (hM1 χ h0)) (fun i => by rw [← hα]; exact h1 i)
      (fun i => by rw [← hβ]; exact h2 i) h3
    exact MonoidHom.ext fun z => DFunLike.congr_fun this (z : F ⧸ M)

end

theorem mk_mark (p : ℕ) [Fact p.Prime] : MarkingTheorem p := by
  intro F _ _ _ _ _ _ m n e x hP he hn hV hN
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, y, hm, hS, hG⟩ := mk_comp he _ (surjective_castSucc_elim0_of_values x hV)
  have h := mk_quot hP he x hV (hN _) y hS hG
  obtain ⟨g, -, -, -, hd, -⟩ := h ⊤ isOpen_univ
  obtain ⟨α, β, x', h1, h2⟩ := exists_conj_marking_of_finite_level (g := g) hP he (by omega) x fun N hNo _ => by
    obtain ⟨g', α, β, u, hd', h3⟩ := h N hNo
    obtain rfl : g' = g := by omega
    exact ⟨α, β, u, h3⟩
  exact ⟨g, α, β, x', by omega, h1, h2⟩

end AbsoluteGrothendieck.CurveSurfaceGroup
