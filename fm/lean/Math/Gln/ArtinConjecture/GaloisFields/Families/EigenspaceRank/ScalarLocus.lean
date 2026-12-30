import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceRank.GeneralizedEigenspace
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.GeneralisedEigenspaceDimension
open ArtinGalois.Fam

theorem map_scal {n S : Type} [Fintype n] [DecidableEq n] [CommRing S] {L : Type} [Field L] (ψ : S →+* L) (s : S) :
    (s • (1 : Matrix n n S)).map ψ = ψ s • (1 : Matrix n n L) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem single_map {k : ℕ} {R L : Type} [CommRing R] [Field L] (yb : R →+* L) (a b : Fin k) :
    (Matrix.single a b (1 : R)).map yb = Matrix.single a b (1 : L) := by
  ext i j
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h; simp [Matrix.single]
  · simp [Matrix.single, h]

theorem span_all {k : ℕ} {H R L : Type} [CommRing R] [Field L] (yb : R →+* L) (G : H → Matrix (Fin k) (Fin k) R)
    (hspan : ∀ M, M ∈ Submodule.span R (Set.range G)) (F : Matrix (Fin k) (Fin k) L) :
    F ∈ Submodule.span L (Set.range fun h => (G h).map yb) := by
  have hmap : ∀ M : Matrix (Fin k) (Fin k) R, M ∈ Submodule.span R (Set.range G) →
      M.map yb ∈ Submodule.span L (Set.range fun h => (G h).map yb) := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem x hx => obtain ⟨h, rfl⟩ := hx; exact Submodule.subset_span ⟨h, rfl⟩
    | zero => rw [Matrix.map_zero _ (map_zero yb)]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add']; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul'']; exact Submodule.smul_mem _ _ hx
  rw [Matrix.matrix_eq_sum_single F]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  have : Matrix.single a b (F a b) = F a b • Matrix.single a b (1 : L) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, ← single_map yb]
  exact Submodule.smul_mem _ _ (hmap _ (hspan _))

theorem main {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) {R : Type} [CommRing R]
    (σ : bS D c →+* R) (r : ℕ → ℕ) {K : Type} [Field K] (ρ : R →+* K) (y : bT D c →+* K)
    (e : List (bT D c × R)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (rD : ℕ → ℕ)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R)
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R) (θ : bT D c →+* R ⧸ firstDifferentialIdeal dD D.β)
    (hE : C.IsIdempotentChainMapData σ r ρ y e Ep) (hD : C.IsMinimalModelOfSummand σ r ρ Ep rD dD f g) (hS : C.Simple D.β y)
    (hspan : ∀ M : Matrix (Fin (rD D.β)) (Fin (rD D.β)) R,
      M ∈ Submodule.span R (Set.range fun h : H => g D.β * C.hR σ r h D.β * f D.β))
    (hlow : ∀ i < D.β, rD i = 0)
    (hθt : ∀ t : bT D c, (g D.β * C.tR σ r t D.β * f D.β).map (Ideal.Quotient.mk (firstDifferentialIdeal dD D.β)) =
      θ t • (1 : Matrix (Fin (rD D.β)) (Fin (rD D.β)) (R ⧸ firstDifferentialIdeal dD D.β)))
    (L : Type) [Field L] (yt : bT D c →+* L) (yb : R →+* L) (hc : yt.comp (levelwiseAlgebraMap D c) = yb.comp σ)
    (hlam : (e.map fun p => yb p.2 * yt p.1).sum ≠ 0) :
    (C.OccursInDegree D.β yt ↔ PointFactorsThroughQuotient θ yt yb) ∧ (PointFactorsThroughQuotient θ yt yb → C.Simple D.β yt ∧ C.hdim yt D.β = rD D.β) := by
  obtain ⟨hPat, hcK, hsum1, hEpc, hEpP, hEpE, hEpT, hEpH, -, -⟩ := hE
  obtain ⟨-, -, -, hf, hg, hgf, hfg⟩ := hD
  have hd := baseChangedDifferential_sq_eq_zero C σ r hPat
  have hrL : ∀ i, rankAtPoint yt (fun n => C.rk n i) = r i := rk_conv C σ yt yb hc r hPat
  have hrK : ∀ i, rankAtPoint y (fun n => C.rk n i) = r i := rk_conv C σ y ρ hcK r hPat
  have gne : ∀ {L' : Type} [Field L'] (yt' : bT D c →+* L') (yb' : R →+* L'),
      (e.map fun p => yb' p.2 * yt' p.1).sum ≠ 0 → ∀ {i : ℕ} {x : Fin (r i) → L'},
      x ∈ C.GeneralizedEigenCycles σ r yt' yb' i → x ∉ C.BaseChangedBoundaries₃ σ r yb' i → (g i).map yb' *ᵥ x ∉ BaseChangedBoundaries₂ yb' dD i := by
    intro L' _ yt' yb' hl i x hx hnb hgx
    exact hnb (by
      rw [boundariesOverBase_eq_baseChangedBoundaries]
      exact fix_zero yb' (C.baseChangedDifferential σ r) dD f g Ep hf hfg (fix_of_mem_GER C σ r hPat e Ep hEpc hEpP hEpE yt' yb' hl hx) hgx)
  have hrD : rD D.β ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hnb⟩ := (occurs_iff_exists_genEigen_not_mem_boundaries C σ y ρ r hcK hrK D.β).1 hS.2.1
    have hlK : (e.map fun p => ρ p.2 * y p.1).sum ≠ 0 := by rw [hsum1]; exact one_ne_zero
    exact gne y ρ hlK hx hnb (by rw [vec_eq_zero_of_dim_eq_zero h0 ((g D.β).map ρ *ᵥ x)]; exact Submodule.zero_mem _)
  have hgTgen : ∀ (t : bT D c) (μ : L), (g D.β).map yb * (C.tR σ r t D.β).map yb * (f D.β).map yb = μ • 1 →
      ∀ z, Fix yb (C.baseChangedDifferential σ r) Ep D.β z →
      (g D.β).map yb *ᵥ ((C.tR σ r t D.β).map yb *ᵥ z) = μ • ((g D.β).map yb *ᵥ z) := by
    intro t μ hGT z hz
    have h1 := fix_fg yb (C.baseChangedDifferential σ r) Ep f g hfg hz
    have h2 := cm_B yb (C.baseChangedDifferential σ r) dD g hg (cm_B yb (C.baseChangedDifferential σ r) (C.baseChangedDifferential σ r) _ (tR_chain C σ r hPat t) h1)
    rw [mulVec_sub, mulVec_sub] at h2
    have h3 := sub_eq_zero.1 (eq_zero_of_mem_Bl_of_rank_eq_zero yb dD D.β hlow _ h2)
    rw [h3, mulVec_mulVec, mulVec_mulVec, hGT, smul_mulVec, one_mulVec]
  have facT_fwd : C.OccursInDegree D.β yt → PointFactorsThroughQuotient θ yt yb := by
    intro hO
    obtain ⟨x, hx, hnb⟩ := (occurs_iff_exists_genEigen_not_mem_boundaries C σ yt yb r hc hrL D.β).1 hO
    have hfx := fix_of_mem_GER C σ r hPat e Ep hEpc hEpP hEpE yt yb hlam hx
    have hgx := gne yt yb hlam hx hnb
    have hvZ : (g D.β).map yb *ᵥ x ∈ BaseChangedCycles₂ yb dD D.β := cm_Z yb (C.baseChangedDifferential σ r) dD g hg hfx.1
    have hv0 : (g D.β).map yb *ᵥ x ≠ 0 := fun h => hgx (by rw [h]; exact Submodule.zero_mem _)
    have hpres : ∀ M : Matrix (Fin (rD D.β)) (Fin (rD D.β)) R, ∀ v, (dD D.β).map yb *ᵥ v = 0 →
        (dD D.β).map yb *ᵥ (M.map yb *ᵥ v) = 0 := by
      intro M v hv
      have := span_pres (m := 0) yb (fun h : H => g D.β * C.hR σ r h D.β * f D.β) (BaseChangedCycles₂ yb dD D.β) ?_ M (hspan M) v
        ((mem_baseChangedCycles_iff yb dD).2 hv)
      · exact (mem_baseChangedCycles_iff yb dD).1 this
      · intro h w hw
        rw [map_mul', map_mul', ← mulVec_mulVec, ← mulVec_mulVec]
        exact cm_Z yb (C.baseChangedDifferential σ r) dD g hg (cm_Z yb (C.baseChangedDifferential σ r) (C.baseChangedDifferential σ r) _ (isChain_baseChangedHeckeOperator C σ r hPat h)
          (cm_Z yb dD (C.baseChangedDifferential σ r) f hf hw))
    have hz := zero_of_pres yb (dD D.β) hpres _ ((mem_baseChangedCycles_iff yb dD).1 hvZ) hv0
    have hIle : firstDifferentialIdeal dD D.β ≤ RingHom.ker yb := by
      unfold firstDifferentialIdeal; rw [Ideal.span_le]; rintro _ ⟨a, b, rfl⟩; exact hz a b
    have hI : ∀ a ∈ firstDifferentialIdeal dD D.β, yb a = 0 := fun a ha => hIle ha
    refine ⟨Ideal.Quotient.lift (firstDifferentialIdeal dD D.β) yb hI, RingHom.ext fun a => Ideal.Quotient.lift_mk (firstDifferentialIdeal dD D.β) yb hI, ?_⟩
    refine RingHom.ext fun t => ?_
    have hGT : (g D.β).map yb * (C.tR σ r t D.β).map yb * (f D.β).map yb =
        Ideal.Quotient.lift (firstDifferentialIdeal dD D.β) yb hI (θ t) • 1 := by
      have h1 := congrArg (fun M => M.map (Ideal.Quotient.lift (firstDifferentialIdeal dD D.β) yb hI)) (hθt t)
      simp only [Matrix.map_map] at h1
      rw [map_scal] at h1
      rw [← map_mul', ← map_mul', ← h1]
      rfl
    set μ := Ideal.Quotient.lift (firstDifferentialIdeal dD D.β) yb hI (θ t) with hμ
    have hN : ∀ z, Fix yb (C.baseChangedDifferential σ r) Ep D.β z →
        Fix yb (C.baseChangedDifferential σ r) Ep D.β (((C.tR σ r t D.β).map yb - yt t • 1) *ᵥ z) := by
      intro z hz
      rw [sub_mulVec, smul_mulVec, one_mulVec]
      exact (IdempotentFixedSubmodule yb (C.baseChangedDifferential σ r) Ep D.β).sub_mem (fix_T yb (C.baseChangedDifferential σ r) Ep _ (tR_chain C σ r hPat t) (hEpT t) hz)
        ((IdempotentFixedSubmodule yb (C.baseChangedDifferential σ r) Ep D.β).smul_mem _ hz)
    have hpow : ∀ k, Fix yb (C.baseChangedDifferential σ r) Ep D.β ((((C.tR σ r t D.β).map yb - yt t • 1) ^ k) *ᵥ x) ∧
        (g D.β).map yb *ᵥ ((((C.tR σ r t D.β).map yb - yt t • 1) ^ k) *ᵥ x) = (μ - yt t) ^ k • ((g D.β).map yb *ᵥ x) := by
      intro k
      induction k with
      | zero => exact ⟨by simpa using hfx, by simp⟩
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec]
        refine ⟨hN _ ih.1, ?_⟩
        rw [sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul, hgTgen t μ hGT _ ih.1, ih.2, ← sub_smul,
          smul_smul, ← pow_succ']
    obtain ⟨k, hk⟩ := hx.2 t
    rw [boundariesOverBase_eq_baseChangedBoundaries] at hk
    have h0 := eq_zero_of_mem_Bl_of_rank_eq_zero yb dD D.β hlow _ (cm_B yb (C.baseChangedDifferential σ r) dD g hg hk)
    rw [(hpow k).2] at h0
    have h5 := (smul_eq_zero.1 h0).resolve_right hv0
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h5)
  have facT_bwd : PointFactorsThroughQuotient θ yt yb → C.OccursInDegree D.β yt ∧ C.Simple D.β yt ∧ C.hdim yt D.β = rD D.β := by
    rintro ⟨ψ, hψ1, hψ2⟩
    have hψmk : ∀ a, ψ (Ideal.Quotient.mk (firstDifferentialIdeal dD D.β) a) = yb a := fun a => by rw [← hψ1]; rfl
    have hdz : (dD D.β).map yb = 0 := by
      ext a b
      have hmem : dD D.β a b ∈ firstDifferentialIdeal dD D.β := by
        unfold firstDifferentialIdeal; exact Ideal.subset_span ⟨a, b, rfl⟩
      rw [Matrix.map_apply, ← hψmk, (Ideal.Quotient.eq_zero_iff_mem).2 hmem, map_zero]
      rfl
    have hallZ : ∀ v, v ∈ BaseChangedCycles₂ yb dD D.β := fun v => (mem_baseChangedCycles_iff yb dD).2 (by rw [hdz, zero_mulVec])
    have hGT : ∀ t, (g D.β).map yb * (C.tR σ r t D.β).map yb * (f D.β).map yb = yt t • 1 := by
      intro t
      have h1 := congrArg (fun M => M.map ψ) (hθt t)
      simp only [Matrix.map_map] at h1
      rw [map_scal, ← RingHom.comp_apply ψ θ, hψ2] at h1
      rw [← map_mul', ← map_mul', ← h1]
      congr 1; funext a; exact (hψmk a).symm
    have hgf' : ∀ v, (g D.β).map yb *ᵥ ((f D.β).map yb *ᵥ v) = v := fun v => mulVec_mulVec_eq_self_of_mem_baseChangedCycles yb dD f g hgf D.β hlow (hallZ v)
    have hfGE : ∀ v : Fin (rD D.β) → L, (f D.β).map yb *ᵥ v ∈ C.GeneralizedEigenCycles σ r yt yb D.β := by
      intro v
      have hfv := fix_f yb (C.baseChangedDifferential σ r) dD f g Ep hf hfg hgf (hallZ v)
      refine ⟨hfv.1, fun t => ⟨1, ?_⟩⟩
      rw [pow_one, boundariesOverBase_eq_baseChangedBoundaries, sub_mulVec, smul_mulVec, one_mulVec]
      have hTf := fix_T yb (C.baseChangedDifferential σ r) Ep _ (tR_chain C σ r hPat t) (hEpT t) hfv
      have h1 := fix_fg yb (C.baseChangedDifferential σ r) Ep f g hfg hTf
      rw [hgTgen t (yt t) (hGT t) _ hfv, hgf', mulVec_smul] at h1
      exact h1
    obtain ⟨a0⟩ : Nonempty (Fin (rD D.β)) := ⟨⟨0, Nat.pos_of_ne_zero hrD⟩⟩
    have hocc : ∃ x ∈ C.GeneralizedEigenCycles σ r yt yb D.β, x ∉ C.BaseChangedBoundaries₃ σ r yb D.β := by
      refine ⟨(f D.β).map yb *ᵥ (fun _ => 1), hfGE _, fun hb => ?_⟩
      rw [boundariesOverBase_eq_baseChangedBoundaries] at hb
      have := eq_zero_of_mem_Bl_of_rank_eq_zero yb dD D.β hlow _ (cm_B yb (C.baseChangedDifferential σ r) dD g hg hb)
      rw [hgf'] at this
      exact one_ne_zero (congrFun this a0)
    refine ⟨(occurs_iff_exists_genEigen_not_mem_boundaries C σ yt yb r hc hrL D.β).2 hocc, ?_, ?_⟩
    · refine simple_of C σ yt yb r hc hrL D.β ?_ hocc ?_
      · rintro i hi ⟨x, hx, hnb⟩
        exact gne yt yb hlam hx hnb (by rw [vec_eq_zero_of_dim_eq_zero (hlow i hi) ((g i).map yb *ᵥ x)]; exact Submodule.zero_mem _)
      · intro F' hF1 hF2
        let Fm : Matrix (Fin (rD D.β)) (Fin (rD D.β)) L :=
          LinearMap.toMatrix' (((g D.β).map yb).mulVecLin ∘ₗ F' ∘ₗ ((f D.β).map yb).mulVecLin)
        have hFm := span_all yb (fun h : H => g D.β * C.hR σ r h D.β * f D.β) hspan Fm
        obtain ⟨cf, hcf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hFm
        let m : Matrix (Fin (r D.β)) (Fin (r D.β)) L := cf.sum fun h a => a • (C.hR σ r h D.β).map yb
        let MS : Submodule L (Matrix (Fin (r D.β)) (Fin (r D.β)) L) :=
          { carrier := {M | (∀ w, Fix yb (C.baseChangedDifferential σ r) Ep D.β w → Fix yb (C.baseChangedDifferential σ r) Ep D.β (M *ᵥ w)) ∧
              ∀ w ∈ BaseChangedBoundaries₂ yb (C.baseChangedDifferential σ r) D.β, M *ᵥ w ∈ BaseChangedBoundaries₂ yb (C.baseChangedDifferential σ r) D.β}
            zero_mem' := ⟨fun w _ => by rw [zero_mulVec]; exact (IdempotentFixedSubmodule yb (C.baseChangedDifferential σ r) Ep D.β).zero_mem,
              fun w _ => by rw [zero_mulVec]; exact Submodule.zero_mem _⟩
            add_mem' := fun {M N} hM hN => ⟨fun w hw => by
                rw [add_mulVec]; exact (IdempotentFixedSubmodule yb (C.baseChangedDifferential σ r) Ep D.β).add_mem (hM.1 w hw) (hN.1 w hw),
              fun w hw => by rw [add_mulVec]; exact Submodule.add_mem _ (hM.2 w hw) (hN.2 w hw)⟩
            smul_mem' := fun a M hM => ⟨fun w hw => by
                rw [smul_mulVec]; exact (IdempotentFixedSubmodule yb (C.baseChangedDifferential σ r) Ep D.β).smul_mem a (hM.1 w hw),
              fun w hw => by rw [smul_mulVec]; exact Submodule.smul_mem _ a (hM.2 w hw)⟩ }
        have hm_span : m ∈ Submodule.span L (Set.range fun h : H => (C.hR σ r h D.β).map yb) :=
          Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨cf, rfl⟩
        have hmMS : m ∈ MS := by
          refine (Submodule.span_le.2 ?_) hm_span
          rintro _ ⟨h, rfl⟩
          exact ⟨fun w hw => fix_T yb (C.baseChangedDifferential σ r) Ep _ (isChain_baseChangedHeckeOperator C σ r hPat h) (hEpH h) hw,
            fun w hw => cm_B yb (C.baseChangedDifferential σ r) (C.baseChangedDifferential σ r) _ (isChain_baseChangedHeckeOperator C σ r hPat h) hw⟩
        let Ψ : Matrix (Fin (r D.β)) (Fin (r D.β)) L →ₗ[L] Matrix (Fin (rD D.β)) (Fin (rD D.β)) L :=
          { toFun := fun M => (g D.β).map yb * M * (f D.β).map yb
            map_add' := fun M N => by rw [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun a M => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
        have hΨ : (g D.β).map yb * m * (f D.β).map yb = Fm := by
          change Ψ m = Fm
          rw [← hcf]
          simp only [m]
          rw [map_finsuppSum]
          refine Finsupp.sum_congr fun h _ => ?_
          rw [map_smul]
          congr 1
          change (g D.β).map yb * (C.hR σ r h D.β).map yb * (f D.β).map yb = _
          rw [map_mul', map_mul']
        refine ⟨m, hm_span, fun x hx => ?_⟩
        have hfx := fix_of_mem_GER C σ r hPat e Ep hEpc hEpP hEpE yt yb hlam hx
        have hF'x := fix_of_mem_GER C σ r hPat e Ep hEpc hEpP hEpE yt yb hlam (hF1 x hx)
        have hz : Fix yb (C.baseChangedDifferential σ r) Ep D.β (m *ᵥ x - F' x) :=
          (IdempotentFixedSubmodule yb (C.baseChangedDifferential σ r) Ep D.β).sub_mem (hmMS.1 x hfx) hF'x
        rw [boundariesOverBase_eq_baseChangedBoundaries]
        refine fix_zero yb (C.baseChangedDifferential σ r) dD f g Ep hf hfg hz ?_
        have e1 := fix_fg yb (C.baseChangedDifferential σ r) Ep f g hfg hfx
        have e2 : (g D.β).map yb *ᵥ (m *ᵥ x) =
            (g D.β).map yb *ᵥ (m *ᵥ ((f D.β).map yb *ᵥ ((g D.β).map yb *ᵥ x))) := by
          have := eq_zero_of_mem_Bl_of_rank_eq_zero yb dD D.β hlow _ (cm_B yb (C.baseChangedDifferential σ r) dD g hg (hmMS.2 _ e1))
          rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this; exact this
        have e3 : (g D.β).map yb *ᵥ (F' x) = (g D.β).map yb *ᵥ (F' ((f D.β).map yb *ᵥ ((g D.β).map yb *ᵥ x))) := by
          have h := hF2 _ (by rw [boundariesOverBase_eq_baseChangedBoundaries]; exact e1)
          rw [map_sub, boundariesOverBase_eq_baseChangedBoundaries] at h
          have := eq_zero_of_mem_Bl_of_rank_eq_zero yb dD D.β hlow _ (cm_B yb (C.baseChangedDifferential σ r) dD g hg h)
          rw [mulVec_sub, sub_eq_zero] at this; exact this
        have e4 : Fm *ᵥ ((g D.β).map yb *ᵥ x) =
            (g D.β).map yb *ᵥ (F' ((f D.β).map yb *ᵥ ((g D.β).map yb *ᵥ x))) := by
          rw [LinearMap.toMatrix'_mulVec]; rfl
        rw [mulVec_sub, e2, e3, mulVec_mulVec, mulVec_mulVec, hΨ, e4, sub_self]
        exact Submodule.zero_mem _
    · rw [hdim_eq_finrank_sub_finrank_boundaries C σ yt yb r hc hrL D.β (GenEigenSubmodule yb (C.baseChangedDifferential σ r) (C.tR σ r) yt (tR_chain C σ r hPat) hd D.β)
        (GER_eq_genEigenSubmodule C σ r yt yb hPat D.β).symm, boundariesOverBase_eq_baseChangedBoundaries]
      refine finrank_count _ _ ?_ ((g D.β).map yb) ?_ ?_
      · intro x hx
        exact ⟨mem_Zl_of_mem_Bl yb _ hd hx, fun t => ⟨0, by rw [pow_zero, one_mulVec]; exact hx⟩⟩
      · intro v
        refine ⟨(f D.β).map yb *ᵥ v, ?_, hgf' v⟩
        have := hfGE v
        rw [GER_eq_genEigenSubmodule C σ r yt yb hPat] at this
        exact this
      · intro x hx
        constructor
        · intro h0
          have hx' : x ∈ C.GeneralizedEigenCycles σ r yt yb D.β := by rw [GER_eq_genEigenSubmodule C σ r yt yb hPat]; exact hx
          exact fix_zero yb (C.baseChangedDifferential σ r) dD f g Ep hf hfg (fix_of_mem_GER C σ r hPat e Ep hEpc hEpP hEpE yt yb hlam hx')
            (by rw [h0]; exact Submodule.zero_mem _)
        · intro hb
          exact eq_zero_of_mem_Bl_of_rank_eq_zero yb dD D.β hlow _ (cm_B yb (C.baseChangedDifferential σ r) dD g hg hb)
  exact ⟨⟨facT_fwd, fun h => (facT_bwd h).1⟩, fun h => (facT_bwd h).2⟩

end ArtinGaloisProofs.GeneralisedEigenspaceDimension
