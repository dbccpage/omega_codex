import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.BorelSerreDuality
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.HermitianForms
import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.Duality
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldFunctoriality
noncomputable section
open NumberField Matrix
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch Ch.Fn Ch.PD
open ArtinAllFields.Cx (vertexEmbeddingMap subspaceBaseChange generalLinearEmbeddingMap)
variable {K V k : Type} [Field K] [NumberField K] {N : ℕ} [AddCommGroup V] [Module ℝ V] [Field k]

theorem IsCone.degree_ne {X : Set V} {b : SubspaceFlagVertex K N → V} (h : IsCone X b) (v : (tits K N).Valid) {Δ D c} (n : IsNeat Δ) (du : (tits K N).IsDual Δ D c)
    {θ : List V → k} (t : IsThom θ) {Q} (m : Q ∈ X) : ∑ᶠ s, θ (-Q :: s.map b) * c s ≠ 0 := fun e => by
  have su := du.toIsPer.toSup
  obtain ⟨w, s, e⟩ := h.bounds Δ n k k θ t Q m D _ (su.smul 1) (fun t => by rw [(su.lf v).del_smul, del_eq_zero.2 du.closed, zero_smul]) (by simpa using e)
  exact one_ne_zero (dual_uniq v du s e)

theorem ev_one (x : Fin N → K) : HermitianFamily.ev x 1 = ∑ w : InfinitePlace K, ∑ i, w (x i) ^ 2 := by
  simp [HermitianFamily.ev, HermitianFamily.evalComplex_one, Fintype.sum_prod_type, HermitianFamily.emb, InfinitePlace.norm_embedding_eq]

theorem exists_conj_rat (σ : K ≃+* K) (g : GeneralLinearOver K N) (F) : ∃ Q, ∀ x, HermitianFamily.ev x Q = HermitianFamily.ev (σ ∘ x) (HermitianFamily.rat g F) := by
  obtain ⟨A, e⟩ : ∃ A : Matrix (Fin N) (Fin N) K, HermitianFamily.rat g F = HermitianFamily.pull A 1 := ⟨_, rfl⟩
  refine ⟨HermitianFamily.pull (A.map σ.symm) 1, fun x => ?_⟩
  simp only [e, HermitianFamily.ev_pull, ev_one]
  refine Fintype.sum_equiv (MulAction.toPerm σ.toRatAlgEquiv) _ _ fun w => Finset.sum_congr rfl fun i _ => ?_
  change _ = w (σ.symm _) ^ 2
  simp [mulVec, dotProduct]

theorem finite_short (Λ : Submodule ℤ (Fin N → K)) (f : Λ.FG) (Q) (m : Q ∈ HermitianFamily.pos K N) (R) : {x | x ∈ Λ ∧ HermitianFamily.ev x Q ≤ R}.Finite := by
  obtain ⟨c, c0, hc⟩ := HermitianFamily.compare (isCompact_singleton (x := ⟨Q, m⟩))
  obtain ⟨n, n0, hn⟩ := ArithmeticLattices.full_std.den f
  refine .of_injOn (f := (n • ·)) ?_ (nsmul_right_injective n0).injOn (Set.Finite.pi' fun _ => Embeddings.finite_of_norm_le K ℂ (n * √(R / c)))
  refine fun x h i => ⟨ArithmeticLattices.mem_std.1 (hn x h.1) i, (InfinitePlace.le_iff_le _ _).1 fun w => ?_⟩
  rw [← InfinitePlace.norm_embedding_eq]
  simp only [Pi.smul_apply, map_nsmul]
  refine norm_nsmul_le.trans ?_
  gcongr
  exact Real.le_sqrt_of_sq_le ((HermitianFamily.norm_sq_le_evalComplex_one (HermitianFamily.emb x) w i).trans ((le_div_iff₀' c0).2 ((hc _ rfl x).1.trans h.2)))

variable [IsTotallyComplex K] [NeZero N]

theorem IsIdeal.cone {b : SubspaceFlagVertex K N → HermitianFamily K N} (h : IsIdeal HermitianFamily.ev b) : IsCone (HermitianFamily.pos K N) b := h.isCone (HermitianFamily.isForms K N) finite_short

def last (v : SubspaceFlagVertex K N) : CoordSubspace K N := ⨆ F ∈ v.fl, ⨆ _ : F ≠ ⊤, F

theorem last_ne (v : SubspaceFlagVertex K N) : last v ≠ ⊤ := by
  obtain ⟨F, m, h⟩ := exists_maximal_of_wellFoundedGT (fun F : CoordSubspace K N => F ∈ insert ⊥ v.fl ∧ F ≠ ⊤) ⟨⊥, by simp⟩
  exact ne_top_of_le_ne_top m.2 (iSup₂_le fun F' a => iSup_le fun n =>
    ((v.chain.insert (a := ⊥) (by simp)).total (.inr a) m.1).elim id (h ⟨.inr a, n⟩))

theorem last_smul (γ : GeneralLinearOver K N) (v : SubspaceFlagVertex K N) : last (γ • v) = CoordSubspace.move γ (last v) := by
  let e : CoordSubspace K N ≃o CoordSubspace K N := Submodule.orderIsoMapComap (GeneralLinearGroup.toLin γ).toLinearEquiv
  change ⨆ F ∈ e '' v.fl, _ = e _
  simp only [iSup_image, last, e.map_iSup, ne_eq, map_eq_top_iff]

variable (K N) in
theorem exists_ideal : ∃ b : SubspaceFlagVertex K N → HermitianFamily K N, IsIdeal HermitianFamily.ev b ∧ ∀ (σ : K ≃+* K) v x, HermitianFamily.ev (σ ∘ x) (b (vertexEmbeddingMap (σ : K →+* K) v)) = HermitianFamily.ev x (b v) := by
  have : Fintype (K ≃+* K) := .ofInjective RingEquiv.toRatAlgEquiv fun _ _ e => RingEquiv.ext (AlgEquiv.congr_fun e)
  have h := HermitianFamily.isForms K N
  obtain ⟨b, e⟩ : ∃ b : SubspaceFlagVertex K N → HermitianFamily K N, ∀ v x,
      HermitianFamily.ev x (b v) = ∑ σ : K ≃+* K, HermitianFamily.ev (σ ∘ x) (HermitianFamily.rat (vertexEmbeddingMap (σ : K →+* K) v).g (last (vertexEmbeddingMap (σ : K →+* K) v))) := by
    choose c hc using exists_conj_rat (K := K) (N := N)
    simp only [← hc, ← map_sum]; exact ⟨_, fun _ _ => rfl⟩
  refine ⟨b, ⟨fun γ v x => ?_, fun v x => e v x ▸ Finset.sum_nonneg fun _ _ => h.q_nonneg .., fun v =>
    ⟨last v, last_ne v, fun F a n => le_iSup₂_of_le F a (by simp [n]), fun x m => ?_, fun Λ f => ?_⟩⟩, fun τ v x => ?_⟩ <;> simp only [e]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ArtinAllFields.Cx.vertexEmbeddingMap_smul, last_smul, ← h.q_smul (generalLinearEmbeddingMap (σ : K →+* K) γ) _ _ (σ ∘ x)]
    congr 2; ext i; exact (σ : K →+* K).map_mulVec ..
  · refine Finset.sum_eq_zero fun σ _ => h.q_zero _ _ _ ?_
    suffices last v ≤ ArtinAllFields.Cx.FieldEmbedding.subspaceComap (σ : K →+* K) (last (vertexEmbeddingMap (σ : K →+* K) v)) from this m
    refine iSup₂_le fun F a => iSup_le fun n => (ArtinAllFields.Cx.FieldEmbedding.subspaceBaseChange_le _).1 ?_
    exact le_iSup₂_of_le _ (Set.mem_image_of_mem _ a) (le_iSup_of_le (by simpa using (ArtinAllFields.Cx.FieldEmbedding.subspaceBaseChange_injective (σ : K →+* K)).ne n) le_rfl)
  · obtain ⟨c, c0, hc⟩ := h.q_pos v.g (last v) Λ f
    exact ⟨c, c0, fun x a n => le_trans (by rw [RingEquiv.coe_ringHom_refl, ArtinAllFields.Cx.vertexEmbeddingMap_id]; exact hc x a n) (Finset.single_le_sum (fun _ _ => h.q_nonneg ..) (Finset.mem_univ (.refl K)))⟩
  · exact Fintype.sum_equiv (.mulRight τ) _ _ fun σ => by rw [← ArtinAllFields.Cx.vertexEmbeddingMap_comp]; rfl

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
