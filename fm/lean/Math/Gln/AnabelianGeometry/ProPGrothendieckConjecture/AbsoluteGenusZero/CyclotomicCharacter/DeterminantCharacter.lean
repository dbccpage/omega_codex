import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.RationalCombinationRestriction

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels Pf Matrix Classical
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
set_option maxHeartbeats 1600000 in
theorem q6_h5 {l : ℕ} [Fact l.Prime] {Ω κ F F' : Type} [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
    {b : ConstantFieldWithResidueMap l Ω κ} (e : κ) (ε : ℤˣ) (M : GaussModel b F) (M' : GaussModel b F') (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (τ' : Au l → ConstantPreservingAut₃ Ω F') (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω F')
    {V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} {W : Submodule ℚ_[l] (Fin T'.w → ℚ_[l])} (ζ' : ConstantPreservingAut₃ Ω F) (d : ℕ)
    {n : Fin M'.n → ℕ} (u u' : ∀ i, Fin (n i) → PtL e (M'.Fb i)) (N0 : ℕ) (ps : V →ₗ[ℚ_[l]] W)
    (g : Au l → Module.End ℚ_[l] V) (v : (Σ i, Fin (n i)) → ∀ i, PtL e (M.Fb i))
    (Ns : (Σ i, Fin (n i)) → ℤ) (w : Fin (4 * d) → ∀ i, PtL e (M.Fb i)) (Xs : Set κ)
    (Nv : (Σ i, Fin (n i)) → ℤ) (cv : (Σ i, Fin (n i)) → Pt e) (Nw : Fin (4 * d) → ℤ) (cw : Fin (4 * d) → Pt e)
    (hNs : ∀ s, Ns s ≠ 0) (hNv : ∀ s, Nv s ≠ 0) (hNw : ∀ q, Nw q ≠ 0)
    (hMpv : ∀ s, GaussModel.IsModelMapAvoiding M e (fun i => Nv s • v s i + ct e (cv s)) Xs) (hMpw : ∀ q, GaussModel.IsModelMapAvoiding M e (fun i => Nw q • w q i + ct e (cw q)) Xs)
    (hXs : Xs.Finite) (hac : Ac b.j k τ) (hvaluesAtInfinity : ValuesAtInfinityMem M' u Xs) (hDk : IsCommutingOrderPrimeAut τ M.t k ζ') (hd : Module.finrank ℚ_[l] V = 2 * d)
    (hg : ∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (LinearMap.det (g σ)) = chi σ ^ d ∧ ∀ v, (g σ v).1 = mq T (Pic.push (τ σ)) v)
    (hVp : V = LinearMap.range (mq T (Pic.push ζ') - 1)) :
    ∃ k₀ : FinitePadicSubfield l, ∀ (k1 : FinitePadicSubfield l) (L : Lw b e ε k1) (r r' : ℕ) (S : Sv L.P r) (S' : Sv L.P r') (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ' S'.C)
      (io : V →ₗ[ℚ_[l]] S.Z) (io' : W →ₗ[ℚ_[l]] S'.Z), k₀.1 ≤ k1.1 → k.1 ≤ k1.1 → M.ActsWithinComponentClasses k1 τ → (∃ n u u' N, IsRationalDualBasisFamily (n := n) M k1 τ e u u' N) →
      CoverInclusionCondition X T io → CoverInclusionCondition X' T' io' → IsRationalDualBasisFamily M' k1 τ' e u u' N0 →
      (∀ s (J : CoverHom L.E S') (Jv : Fin M.n → CoverHom L.E S), IsInducedByPoint X' L.E s.1 (u' s.1 s.2) J → (∀ i, IsInducedByPoint X L.E i (v s i) (Jv i)) →
        Ns s • (J ∘ₗ io' ∘ₗ ps) = (∑ i, Jv i) ∘ₗ io) →
      (∀ Jw : Fin (4 * d) → Fin M.n → CoverHom L.E S, (∀ q i, IsInducedByPoint X L.E i (w q i) (Jw q i)) → LinearIndependent ℚ_[l] fun q => (∑ i, Jw q i) ∘ₗ io) →
      (∀ j : Fin (4 * d) → V →ₗ[ℚ_[l]] L.E.toSv.Z, LinearIndependent ℚ_[l] j → (∀ q σ, IsIsometryFixingField k1 σ → j q ∘ₗ g σ = L.E.V.g σ ∘ₗ j q) →
        ∀ x, S'.V.π (io' (ps x)) = ((ε : ℤ) * l) ^ L.f • io' (ps x)) →
      ∃ φ, ∃ N ≠ (0 : ℤ), IsCorrespondence₂ φ ∧ ∀ v v' : V, v'.1 = (mq T (Pic.push ζ') - 1) v → φ (T.b v) = T'.b (N • (ps v').1) := by
  have thv := fun s => hU7 l Ω κ F b M k τ e ε (fun i => Nv s • v s i + ct e (cv s)) Xs hac hXs (hMpv s)
  have thw := fun q => hU7 l Ω κ F b M k τ e ε (fun i => Nw q • w q i + ct e (cw q)) Xs hac hXs (hMpw q)
  choose kv hkv using thv
  choose kw hkw using thw
  let ιt := (Σ i, Fin (n i)) ⊕ Fin (4 * d)
  let ks : Fin (Fintype.card ιt) → FinitePadicSubfield l := fun x => Sum.elim kv kw ((Fintype.equivFin ιt).symm x)
  obtain ⟨k₀, -, hk₀⟩ := exists_common_extension_field k ks
  refine ⟨k₀, fun k1 L r r' S S' X X' io io' hk₀L hkk hSrM ⟨nM, uM, uM', NM, hBlM⟩ hIc hIc' hBl hRel hInd hπ0 => ?_⟩
  have hkv' : ∀ s, (kv s).1 ≤ k1.1 := fun s => by
    have := hk₀ ((Fintype.equivFin ιt) (Sum.inl s)); simp only [ks, Equiv.symm_apply_apply, Sum.elim_inl] at this
    exact le_trans this hk₀L
  have hkw' : ∀ q, (kw q).1 ≤ k1.1 := fun q => by
    have := hk₀ ((Fintype.equivFin ιt) (Sum.inr q)); simp only [ks, Equiv.symm_apply_apply, Sum.elim_inr] at this
    exact le_trans this hk₀L
  have hk1 : ∀ σ, IsIsometryFixingField k1 σ → IsIsometryFixingField k σ := fun σ hσ => ⟨hσ.1, fun c hc => hσ.2 c (hkk hc)⟩
  obtain ⟨hOnK', hl1, hζ'M, hcomL⟩ := hDk
  have hcom' : ∀ σ, IsIsometryFixingField k1 σ → (τ σ).σ * ζ'.σ = ζ'.σ * (τ σ).σ := fun σ hσ => hcomL σ (hk1 σ hσ)
  obtain ⟨ζz, s', -, -, hIn', -⟩ := hO6 l L.f r r' k1 L.ρ L.R Ω κ L.P b e ε L.E S S' F M τ X ζ' hOnK' hζ'M hcom'
  have hVr := span_sub_eq_range_inclusion X T io hIc ζ' hl1 s' hVp hIn'
  have hgal : ∀ σ, IsIsometryFixingField k1 σ → ∀ v, S.V.g σ (io v) = io (g σ v) := fun σ hσ v =>
    galois_apply_inclusion_eq L.E L.Y X T io hIc hSrM hσ v _ ((hg σ (hk1 σ hσ)).2 v)
  have hinj := injective_of_coverInclusionCondition X T io hIc
  obtain ⟨xt, yt, et, Jt, Jp, hU4a, hU4π, -⟩ :=
    hU4 l L.f r' k1 L.ρ L.R Ω κ F' L.B L.P b e ε L.E L.Y M' τ' S' X' n u u' N0 hBl
  obtain ⟨xM, yM, eM, JM, JM', -, -, -, hLaM⟩ := hU4 l L.f r k1 L.ρ L.R Ω κ F L.B L.P b e ε L.E L.Y M τ S X nM uM uM' NM hBlM
  obtain ⟨x8, y8, hSh8, hUp8⟩ := hU8 l L.f r r' k1 L.ρ L.R Ω κ L.P b e ε L.E S S'
  choose Jv hJv using fun s i => (existsUnique_Uc hG3 hY0 hU0 X L.E i (v s i)).exists
  choose Jw hJw using fun q i => (existsUnique_Uc hG3 hY0 hU0 X L.E i (w q i)).exists
  have hJv' : ∀ s i, IsInducedByPoint X L.E i (Nv s • v s i + ct e (cv s)) (Nv s • Jv s i) := fun s i =>
    (Uc_add_ct_iff X L.E i _ (cv s) _).2 (Uc_zsmul hG3 hY0 hU0 hE2 X L.E i (hJv s i) (Nv s))
  have hJw' : ∀ q i, IsInducedByPoint X L.E i (Nw q • w q i + ct e (cw q)) (Nw q • Jw q i) := fun q i =>
    (Uc_add_ct_iff X L.E i _ (cw q) _).2 (Uc_zsmul hG3 hY0 hU0 hE2 X L.E i (hJw q i) (Nw q))
  have hTw : ∀ q, ∃ T0 : Tm L.E S L.E.toSv, T0.ComputesComposite (∑ i, Nw q • Jw q i) LinearMap.id := fun q =>
    hkw q k1 L.ρ L.f r 0 L.R L.P L.E S L.E.toSv X x8 y8 1 (fun i => Nw q • Jw q i) LinearMap.id (hkw' q)
      hSh8 hUp8 (fun j h => absurd h one_ne_zero) (hJw' q)
  have hTv : ∀ s, ∃ T0 : Tm L.E S S', T0.ComputesComposite (∑ i, Nv s • Jv s i) (Jp s) := fun s =>
    hkv s k1 L.ρ L.f r r' L.R L.P L.E S S' X (xt s) (yt s) (et s) (fun i => Nv s • Jv s i) (Jp s) (hkv' s)
      (hU4a s).1 (hU4a s).2.1 (fun j hj => by
        obtain ⟨c, hc1, hc2⟩ := (hU4a s).2.2.2.2 j hj
        refine ⟨c, hc1, ?_⟩
        rcases hc2 with h0 | ⟨W, y', hW, hCo⟩
        · rw [h0]; exact hvaluesAtInfinity.1
        · exact hvaluesAtInfinity.2 s W _ y' hW hCo) (hJv' s)
  obtain ⟨Nb, tt, hNb0, htt, mJ, Jf, J'f, hJf, hsumf⟩ := exists_family_sum_eq_weighted_sum (R := ℚ_[l]) (fun s => Nv s * Ns s)
    (fun s => mul_ne_zero (hNv s) (hNs s)) (fun s => ∑ i, Nv s • Jv s i) Jp
    (fun J J' => ∃ T0 : Tm L.E S S', T0.ComputesComposite J J') hTv (fun J J' ⟨T0, hT0⟩ => ⟨NegatedTerm T0, negatedTerm_computes_neg T0 J J' hT0⟩)
  let jq : Fin (4 * d) → CoverHom L.E S := fun q => ∑ i, Nw q • Jw q i
  have hjmem : ∀ q, jq q ∈ InducedHomLattice X L.E := fun q =>
    AddSubgroup.sum_mem _ fun i _ => AddSubgroup.subset_closure ⟨i, _, hJw' q i⟩
  have hindq : LinearIndependent ℚ_[l] fun q => jq q ∘ₗ io := linearIndependent_smul_sum_comp Jw io Nw hNw (hInd Jw hJw)
  have hπ := hπ0 (fun q => jq q ∘ₗ io) hindq fun q σ hσ => LinearMap.ext fun x => by
    show jq q (io (g σ x)) = L.E.V.g σ (jq q (io x))
    rw [← hgal σ hσ]
    exact LinearMap.congr_fun ((hLaM (jq q) (hjmem q)).2.2.1 σ hσ) (io x)
  have hio : ∀ x : V, ∑ i, J'f i (Jf i (io x)) = io' ((Nb * N0) • ps x) := fun x => by
    rw [hsumf]
    exact weighted_sum_apply_eq_smul (fun s i => Jv s i) Jt Jp io io' ps Nv Ns tt Nb N0
      (fun s => hRel s (Jt s) (Jv s) (hU4a s).2.2.1 (hJv s)) htt (fun x => hU4π _ (hπ x)) x
  obtain ⟨hfd, hfr, ⟨gV, hgV⟩, hind'⟩ := span_eq_image_of_injective io hinj _ hVr d hd
    g S.V.g (fun σ => IsIsometryFixingField k1 σ) chi (fun σ hσ w => hgal σ hσ w) (fun σ hσ => (hg σ (hk1 σ hσ)).1)
    jq hindq
  have hLc : ∀ z ∈ Submodule.span ℚ_[l] {x | ∃ z, S.at z 0 = 0 ∧ x = s' z - z},
      S'.V.L (S'.at (∑ i, J'f i (Jf i z)) 0) = 0 := by
    intro z hz
    rw [hVr] at hz
    obtain ⟨x, rfl⟩ := hz
    rw [hio x]
    exact q6_L X' T' io' hIc' ((Nb * N0) • ps x)
  obtain ⟨φc, Nφ, hNφ, hCr, hOPr⟩ := hOP l L.f r r' k1 L.ρ L.R Ω κ L.P b e ε L.E S S' F M τ X F' M' τ' X' ζ' s'
    _ d mJ gV jq Jf J'f hSrM hOnK' hζ'M hcom' hIn' rfl hfd hfr hgV
    (fun q => ⟨hTw q, (hLaM (jq q) (hjmem q)).2.2.1⟩) hind' hJf hLc
  have hVst : ∀ x ∈ V, mq T (Pic.push ζ') x ∈ V := by
    intro x hx
    rw [hVp] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨mq T (Pic.push ζ') y, by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]⟩
  have hN0 : (N0 : ℤ) ≠ 0 := by
    have := ((hBl (X'.w 0).1).1).1
    exact_mod_cast this.ne'
  refine ⟨φc, Nφ * (Nb * N0), mul_ne_zero hNφ (mul_ne_zero hNb0 hN0), hCr, ?_⟩
  exact comp_basis_eq_smul_on_push_sub_one X X' T T' io io' ps ζ' s' (∑ i, J'f i ∘ₗ Jf i) φc Nφ (Nb * N0) hIc hIc' hIn' hVst
    (fun d => by simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using hio d)
    (fun y z hy hy0 => by simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using hOPr y z hy hy0)
end ProPGrothendieck.AbsoluteGenusZero.N
