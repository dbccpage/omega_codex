import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.IdeleRoots
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology ArtinAllFieldsProofs.Z
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzArtinCriticality

variable {K : Type} [Field K] [NumberField K] {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K K₁]

theorem cls_mul (S : Set (FinitePlaceType K)) (x y : (FiniteAdeles₆ K)ˣ) : cls K S (x * y) = cls K S x * cls K S y := rfl

theorem cls_one (S : Set (FinitePlaceType K)) : cls K S 1 = 1 := rfl

theorem cls_pow (S : Set (FinitePlaceType K)) (x : (FiniteAdeles₆ K)ˣ) (d : ℕ) : cls K S (x ^ d) = cls K S x ^ d := rfl

theorem continuous_cls (S : Set (FinitePlaceType K)) : Continuous (cls K S) := continuous_quot_mk

def nm (b : K₁ˣ) : Kˣ := Units.map (Algebra.norm K (S := K₁)) b

variable (p : ℕ) [Fact p.Prime]

theorem mem_of_over {Q : FinitePlaceType K₁} {w : FinitePlaceType K} (h : Over K K₁ Q w) :
    (p : 𝓞 K₁) ∈ Q.asIdeal ↔ (p : 𝓞 K) ∈ w.asIdeal := by
  rw [← h, Ideal.mem_comap, map_natCast]

theorem exists_over {Q : FinitePlaceType K₁} (h : (p : 𝓞 K₁) ∈ Q.asIdeal) :
    ∃ w ∈ placesAboveP K p, Over K K₁ Q w := by
  have m : (p : 𝓞 K) ∈ Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K₁)) := by
    rwa [Ideal.mem_comap, map_natCast]
  exact ⟨⟨_, inferInstance, (Submodule.ne_bot_iff _).2 ⟨_, m, by simp [NeZero.ne p]⟩⟩,
    mem_pPl.2 m, rfl⟩

variable {p} {S : Set (FinitePlaceType K)} {N : Gal K₁ (above K K₁ S) →ₜ* Gal K S}

theorem norm_cut (hN : IsNorm K K₁ S N) (b : K₁ˣ) :
    N (cls K₁ _ (cut (placesAboveP K₁ p) (principalIdele₅ b))) = cls K S (cut (placesAboveP K p) (principalIdele₅ (nm b))) := by
  have key : ∀ s : Finset (FinitePlaceType K), s ⊆ placesAboveP K p →
      N (cls K₁ _ (cut ((placesAboveP K₁ p).filter fun Q => ∃ w ∈ s, Over K K₁ Q w) (principalIdele₅ b))) =
        cls K S (cut s (principalIdele₅ (nm b))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have e₂ : cut (∅ : Finset (FinitePlaceType K)) (principalIdele₅ (nm b)) = 1 := ext fun w => by simp [cut_apply]; rfl
      have e : cut ((placesAboveP K₁ p).filter fun Q => ∃ w ∈ (∅ : Finset (FinitePlaceType K)), Over K K₁ Q w) (principalIdele₅ b) = 1 :=
        ext fun Q => by simp [cut_apply]; rfl
      rw [e, e₂, cls_one, cls_one, map_one]
    | @insert a s ha ih =>
      intro sub
      obtain ⟨hap, hs⟩ := Finset.insert_subset_iff.1 sub
      have e : cut (insert a s) (principalIdele₅ (nm b)) = cut {a} (principalIdele₅ (nm b)) * cut s (principalIdele₅ (nm b)) :=
        ext fun w => by
          rw [mul_apply]; simp only [cut_apply, Finset.mem_insert, Finset.mem_singleton]
          by_cases h : w = a
          · subst h; simp [ha]
          · simp [h]
      have e₁ : cut ((placesAboveP K₁ p).filter fun Q => ∃ w ∈ insert a s, Over K K₁ Q w) (principalIdele₅ b) =
          cut ((placesAboveP K₁ p).filter fun Q => Over K K₁ Q a) (principalIdele₅ b) *
            cut ((placesAboveP K₁ p).filter fun Q => ∃ w ∈ s, Over K K₁ Q w) (principalIdele₅ b) :=
        ext fun Q => by
          rw [mul_apply]; simp only [cut_apply, Finset.mem_filter, Finset.exists_mem_insert]
          by_cases h : Over K K₁ Q a
          · have : ¬ ∃ w ∈ s, Over K K₁ Q w := fun ⟨w, hw, h'⟩ =>
              ha ((HeightOneSpectrum.ext (h.symm.trans h') : a = w) ▸ hw)
            simp [h, this]
          · simp [h]
      rw [e, e₁, cls_mul, cls_mul, map_mul, ih hs]
      congr 1
      refine hN a b _ _ (fun Q h => ?_) (fun Q h => ?_) ?_ (fun w h => ?_)
      · rw [cut_apply, if_pos (Finset.mem_filter.2 ⟨mem_pPl.2 ((mem_of_over p h).2 (mem_pPl.1 hap)), h⟩)]
        rfl
      · have m' : Q ∉ (placesAboveP K₁ p).filter fun Q => Over K K₁ Q a :=
          fun m => h (Finset.mem_filter.1 m).2
        rw [cut_apply, if_neg m']
      · rw [cut_apply, if_pos (Finset.mem_singleton_self a)]
        rfl
      · rw [cut_apply, if_neg (mt Finset.mem_singleton.1 h)]
  convert key (placesAboveP K p) subset_rfl using 5
  exact (Finset.filter_true_of_mem fun Q m => exists_over p (mem_pPl.1 m)).symm

variable (ι : ℂ →+* ℂ_[p])

theorem near_emb {n : ℕ} {y : (FiniteAdeles₆ K)ˣ} (h : Near (p := p) n y) (σ : K →+* ℂ) :
    ‖ArtinSoluble.Z.K.padicEmb ι σ y.val - 1‖ ≤ ‖(p : ℂ_[p]) ^ n‖ := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι σ
  obtain ⟨e, -, -, le, he⟩ := ArtinSoluble.Z.K.padicEmb_spec hw
  have := (le _ _).2 ((h w).1 ((ArtinSoluble.Z.K.exists_induces ι w).1 ⟨σ, hw⟩))
  rwa [map_sub, map_one, ← he, map_pow, map_natCast] at this

theorem padicEmb_algebraMap₂ (σ : K →+* ℂ) (x : K) :
    ArtinSoluble.Z.K.padicEmb ι σ (algebraMap K (FiniteAdeles₆ K) x) = ι (σ x) := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι σ
  obtain ⟨e, -, a, -, he⟩ := ArtinSoluble.Z.K.padicEmb_spec hw
  rw [he, ← a]; rfl

theorem emb_cut (σ : K →+* ℂ) (y : (FiniteAdeles₆ K)ˣ) :
    ArtinSoluble.Z.K.padicEmb ι σ (cut (placesAboveP K p) y).val = ArtinSoluble.Z.K.padicEmb ι σ y.val := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι σ
  obtain ⟨e, -, -, -, he⟩ := ArtinSoluble.Z.K.padicEmb_spec hw
  rw [he, he, cut_apply, if_pos (mem_pPl.2 ((ArtinSoluble.Z.K.exists_induces ι w).1 ⟨σ, hw⟩))]

theorem emb_ne_zero (σ : K →+* ℂ) (y : (FiniteAdeles₆ K)ˣ) : ArtinSoluble.Z.K.padicEmb ι σ y.val ≠ 0 := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.existsUnique_induces ι σ
  obtain ⟨e, -, -, -, he⟩ := ArtinSoluble.Z.K.padicEmb_spec hw
  rw [he]; exact ((y.isUnit.map (ev w)).map e).ne_zero

variable (K₁) in
def fibre (σ : K →+* ℂ) :
    letI := σ.toAlgebra
    {τ : K₁ →+* ℂ // τ.comp (algebraMap K K₁) = σ} ≃ (K₁ →ₐ[K] ℂ) :=
  letI := σ.toAlgebra
  { toFun := fun τ => { τ.1 with commutes' := fun x => RingHom.congr_fun τ.2 x }
    invFun := fun f => ⟨f.toRingHom, RingHom.ext f.commutes⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem prod_fibre (σ : K →+* ℂ) (x : K₁) :
    ∏ τ : K₁ →+* ℂ with τ.comp (algebraMap K K₁) = σ, τ x = σ (Algebra.norm K x) := by
  let := σ.toAlgebra
  rw [Finset.prod_subtype (p := fun τ : K₁ →+* ℂ => τ.comp (algebraMap K K₁) = σ) _ (by simp)
    fun τ => τ x]
  refine ((fibre K₁ σ).prod_comp fun f => f x).trans ?_
  exact (Algebra.norm_eq_prod_embeddings K ℂ x).symm

theorem card_fibre (σ : K →+* ℂ) :
    (Finset.univ.filter fun τ : K₁ →+* ℂ => τ.comp (algebraMap K K₁) = σ).card =
      Module.finrank K K₁ := by
  let := σ.toAlgebra
  rw [← AlgHom.card K K₁ ℂ, ← Fintype.card_subtype]
  exact Fintype.card_congr (fibre K₁ σ)

theorem isAlg_norm (hN : IsNorm K K₁ S N) {χ : Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ}
    (hc : Cont χ) (h : IsAlg ι χ k) :
    IsAlg ι (χ.comp N.toMonoidHom) (fun τ => k (τ.comp (algebraMap K K₁))) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun y hy => ?_⟩
  have r0 : ‖(p : ℂ_[p]) ^ n‖ ≠ 0 := norm_ne_zero_iff.2 (pow_ne_zero _ (NeZero.ne _))
  have t (τ : K₁ →+* ℂ) : Tendsto (fun b => ι (τ b)) (approach y)
      (𝓝 (ArtinSoluble.Z.K.padicEmb ι τ y.val)) :=
    (((ArtinSoluble.Z.K.Ad.continuous_padicEmb ι τ).tendsto _).comp tendsto_comap).congr (padicEmb_algebraMap₂ ι τ)
  have near : ∀ᶠ b in approach y, ∀ τ : K₁ →+* ℂ, ι (τ b) ∈ Metric.closedBall 1 ‖(p : ℂ_[p]) ^ n‖ :=
    eventually_all.2 fun τ => (t τ).eventually_mem
      ((IsUltrametricDist.isOpen_closedBall 1 r0).mem_nhds (mem_closedBall_iff_norm.2 (near_emb ι hy τ)))
  have lhs : Tendsto (fun b => (χ (N (cls K₁ _ (cut (placesAboveP K₁ p) (principalIdele₅ (unit b))))) : ℂ_[p]))
      (approach y) (𝓝 ((χ.comp N.toMonoidHom) (cls K₁ _ y) : ℂ_[p])) := by
    have c : Continuous fun z => (χ (N (cls K₁ (above K K₁ S) z)) : ℂ_[p]) :=
      hc.comp (N.continuous_toFun.comp (continuous_cls _))
    have := (c.tendsto _).comp (tendsto_cut (placesAboveP K₁ p) y)
    rwa [Near.cut_eq hy] at this
  have rhs : Tendsto (fun b => ∏ τ : K₁ →+* ℂ, ι (τ b) ^ k (τ.comp (algebraMap K K₁)))
      (approach y) (𝓝 (∏ τ : K₁ →+* ℂ,
        ArtinSoluble.Z.K.padicEmb ι τ y.val ^ k (τ.comp (algebraMap K K₁)))) :=
    tendsto_finsetProd _ fun τ _ => (t τ).zpow₀ _ (.inl (emb_ne_zero ι τ y))
  refine tendsto_nhds_unique lhs (rhs.congr' ?_)
  filter_upwards [near, eventually_ne_zero y] with b hb h0
  have e (σ : K →+* ℂ) : ι (σ (Algebra.norm K b)) =
      ∏ τ : K₁ →+* ℂ with τ.comp (algebraMap K K₁) = σ, ι (τ b) := by
    rw [← prod_fibre, map_prod]
  have nb : Near (p := p) n (cut (placesAboveP K p) (principalIdele₅ (nm (unit b)))) := fun w => by
    refine ⟨fun hw => ?_, fun hw => by rw [cut_apply, if_neg (mt mem_pPl.1 hw)]⟩
    rw [cut_apply, if_pos (mem_pPl.2 hw), principalIdele_apply]
    obtain ⟨σ, hσ⟩ := (ArtinSoluble.Z.K.exists_induces ι w).2 hw
    obtain ⟨f, -, a, le, -⟩ := ArtinSoluble.Z.K.padicEmb_spec hσ
    refine (le _ _).1 ?_
    simp only [map_sub, map_one, map_pow, map_natCast, a, nm, Units.coe_map, unit_val h0]
    rw [e, ← mem_closedBall_iff_norm]
    refine Finset.prod_induction _ (· ∈ Metric.closedBall (1 : ℂ_[p]) _) (fun u v hu hv => ?_)
      (Metric.mem_closedBall_self (norm_nonneg _)) fun τ _ => hb τ
    rw [mem_closedBall_iff_norm] at *
    have hp1 : ‖(p : ℂ_[p]) ^ n‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ArtinSoluble.Z.K.Ad.norm_nat.2 dvd_rfl).le
    have hu1 : ‖u‖ ≤ 1 := by
      simpa using (IsUltrametricDist.norm_add_le_max (u - 1) 1).trans (max_le (hu.trans hp1) norm_one.le)
    calc ‖u * v - 1‖ = ‖u * (v - 1) + (u - 1)‖ := by ring_nf
      _ ≤ max ‖u * (v - 1)‖ ‖u - 1‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := max_le (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hu1).trans hv) hu
  rw [norm_cut hN, hn _ nb, ← Finset.prod_fiberwise Finset.univ fun τ : K₁ →+* ℂ => τ.comp (algebraMap K K₁)]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [emb_cut, Finset.prod_congr rfl fun τ hτ => by rw [(Finset.mem_filter.1 hτ).2],
    Finset.prod_zpow, ← e]
  show _ = ArtinSoluble.Z.K.padicEmb ι σ (algebraMap K (FiniteAdeles₆ K) _) ^ k σ
  rw [padicEmb_algebraMap₂]
  simp [nm, unit_val h0]

theorem trivial_near {G' : Type} [CommGroup G'] (hN : IsNorm K K₁ S N) {α : Gal K S →* G'}
    (hα : ∀ g, α (N g) = 1) : ∃ n, ∀ y, Near (p := p) n y → α (cls K S y) = 1 := by
  obtain ⟨n, hn⟩ := exists_root (K := K) p (Module.finrank_pos (R := K) (M := K₁)).ne'
  refine ⟨n, fun y hy => ?_⟩
  obtain ⟨z, rfl⟩ := hn y hy
  let up : (FiniteAdeles₆ K)ˣ →* (FiniteAdeles₆ K₁)ˣ := Units.map (ArtinAllFieldsLemmas.AdelicBaseChangeMap.upRing K K₁).toMonoidHom
  have cu : Continuous up := Continuous.units_map _ (ArtinAllFieldsLemmas.AdelicBaseChangeMap.continuous_upRing K K₁)
  let z' := cut (placesAboveP K p) z
  have hz : cut (placesAboveP K p) z' = z' := cut_self fun w m => by rw [cut_apply, if_neg m]
  have l : Tendsto (fun b => N (cls K₁ _ (cut (placesAboveP K₁ p) (up (cut (placesAboveP K p) (principalIdele₅ (unit b)))))))
      (approach z') (𝓝 (N (cls K₁ _ (cut (placesAboveP K₁ p) (up z'))))) := by
    have ct : Continuous (cut (placesAboveP K₁ p)) := by
      refine Units.continuous_iff.2 ⟨(continuous_glue₀ _).comp (continuous_pi fun w => ?_),
        (continuous_glue₀ _).comp (continuous_pi fun w => ?_)⟩
      · exact (ArtinSoluble.Z.K.Ad.continuous_ev w).comp Units.continuous_val
      · exact (ArtinSoluble.Z.K.Ad.continuous_ev w).comp Units.continuous_coe_inv
    have := (((N.continuous_toFun.comp (continuous_cls _)).comp (ct.comp cu)).tendsto _).comp
      (tendsto_cut (placesAboveP K p) z')
    rwa [hz] at this
  have eq : N (cls K₁ _ (cut (placesAboveP K₁ p) (up z'))) = cls K S (z' ^ Module.finrank K K₁) := by
    have r := ((continuous_cls S).comp (continuous_pow (Module.finrank K K₁))).tendsto _ |>.comp
      (tendsto_cut (placesAboveP K p) z')
    rw [hz] at r
    have : IsClosed (clKer K S : Set (FiniteAdeles₆ K)ˣ) := Subgroup.isClosed_topologicalClosure _
    refine tendsto_nhds_unique l (r.congr fun b => ?_)
    have e : cut (placesAboveP K₁ p) (up (cut (placesAboveP K p) (principalIdele₅ (unit b)))) =
        cut (placesAboveP K₁ p) (principalIdele₅ (Units.map (algebraMap K K₁).toMonoidHom (unit b))) := ext fun Q => by
      simp only [cut_apply]
      split_ifs with hQ
      · show ArtinAllFieldsLemmas.AdelicBaseChangeMap.loc K K₁ Q ((cut (placesAboveP K p) (principalIdele₅ (unit b))).val (Q.under (𝓞 K))) = _
        rw [cut_apply, if_pos]
        · exact ArtinAllFieldsLemmas.AdelicBaseChangeMap.loc_algebraMap K K₁ Q _
        · obtain ⟨w, hw, h⟩ := exists_over (K := K) p (mem_pPl.1 hQ)
          rwa [show Q.under (𝓞 K) = w from HeightOneSpectrum.ext h]
      · rfl
    have e' : principalIdele₅ (nm (Units.map (algebraMap K K₁).toMonoidHom (unit b))) =
        principalIdele₅ (unit b) ^ Module.finrank K K₁ := by
      rw [principalIdele₅, principalIdele₅, ← map_pow]
      congr 1
      ext
      simp [nm, Algebra.norm_algebraMap]
    show cls K S (cut (placesAboveP K p) (principalIdele₅ (unit b)) ^ Module.finrank K K₁) = _
    rw [e, norm_cut hN, e', cut_pow]
  exact (congrArg α eq).symm.trans (hα _)

end ArtinAllFieldsLemmas.KatzArtinCriticality

namespace ArtinAllFieldsProofs.Z.B
open ArtinAllFieldsLemmas.KatzArtinCriticality

theorem headCrit_holds : ArtinAllFieldsProofs.Z.B.HeadCrit := by
  intro p _ ι E _ _ ιE _ K _ _ _ K₁ _ _ _ _ _ S _ N hN χ k hc hk
  have mΦ (τ : K₁ →+* ℂ) : τ ∈ Φ E ιE K₁ ↔ τ.comp (algebraMap K K₁) ∈ Φ E ιE K := by
    simp [Φ, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  refine ⟨⟨isAlg_norm ι hN hc hk.1, fun τ => ?_⟩, ?_, fun α hα => ⟨?_, hk.2⟩⟩
  · rw [mΦ]; exact hk.2 _
  · unfold Per
    rw [← Finset.prod_fiberwise_of_maps_to (fun τ h => (mΦ τ).1 h), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun σ hσ => ?_
    rw [← card_fibre (K₁ := K₁) σ, ← Finset.prod_const]
    refine Finset.prod_congr (Finset.ext fun τ => ?_) fun τ hτ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mΦ, and_iff_right_iff_imp]
      rintro rfl; exact hσ
    · have e := (Finset.mem_filter.1 hτ).2
      subst e
      rfl
  · obtain ⟨n₀, hn₀⟩ := hk.1
    obtain ⟨n₁, hn₁⟩ := trivial_near (p := p) hN hα
    refine ⟨max n₀ n₁, fun y hy => ?_⟩
    rw [MonoidHom.mul_apply, hn₁ y (Near.mono (le_max_right _ _) hy), mul_one]
    exact hn₀ y (Near.mono (le_max_left _ _) hy)

end ArtinAllFieldsProofs.Z.B
