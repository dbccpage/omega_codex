import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.OldformCombinatorics

open NumberField RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays
open GeneralLinearForms.IwahoriForms (NormalizedWhittakerSequence)
open GeneralLinearForms.EigenvectorFromZeros (ElementaryShiftOnSequences ep)

namespace LocalOldformTheory
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k} {L : Loc F v}

theorem torusValue_eq_snoc (φ y) (x : Fin m → ℤ) : NormalizedWhittakerSequence v L.c L.ϖ φ y x = L.S 0 φ y (Fin.snoc x 0) := by
  rw [Loc.S, if_pos (.inl rfl), Proofs₂.RadiusFactorisation.twoRho_snoc_zero, NormalizedWhittakerSequence, Proofs₂.RankinSelbergPairLocalFactors.blockEmbedding_diagonal_eq_diagonal_pad, mul_comm]
  congr 5
  funext i
  induction i using Fin.lastCases <;> simp

theorem torusValue_new_eq_schur_mul (B : L.Base) (hV : L.Values) {φ y} (h : L.New φ) (hy : gv v y = 1) (x : Fin m → ℤ) :
    NormalizedWhittakerSequence v L.c L.ϖ φ y x = schur L.β (Fin.snoc x 0 : Fin (m + 1) → ℤ) * co L.c 0 φ y := by
  by_cases h0 : φ = 0
  · obtain ⟨W, hW⟩ := B.existsWhittakerLinearMap L.c
    simp only [NormalizedWhittakerSequence, ← congrFun (hW φ h.1)]
    simp [h0]
  · rw [torusValue_eq_snoc, (hV.2 φ h h0).1 y _ hy (by simp)]

theorem raise (B : L.Base) (hR : L.Raise) (hV : L.Values) (γ : Fin m → ℕ) : ∃ c, Tri γ c ∧ ∀ φ, L.New φ → L.raise γ φ ∈ spn {v} φ ∧
    Fix v (L.a.toNat + ∑ i, γ i) (L.raise γ φ) ∧ ∀ y, gv v y = 1 → NormalizedWhittakerSequence v L.c L.ϖ (L.raise γ φ) y = fun x => c x * co L.c 0 φ y := by
  refine fold (fun i => ep v L.ϖ (i.val + 1)) (fun γ T => ∃ c, Tri γ c ∧ ∀ φ, L.New φ → T φ ∈ spn {v} φ ∧
    Fix v (L.a.toNat + ∑ i, γ i) (T φ) ∧ ∀ y, gv v y = 1 → NormalizedWhittakerSequence v L.c L.ϖ (T φ) y = fun x => c x * co L.c 0 φ y)
    ⟨_, tri_zero L.β, fun φ h => ⟨(B.local_span_stable φ h.1).1, by simpa using h.2, fun y hy => funext (torusValue_new_eq_schur_mul B hV h hy)⟩⟩ ?_ γ
  rintro γ T i ⟨c, hc, h⟩
  refine ⟨_, hc.step i, fun φ hφ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h φ hφ
  have hs := (B.local_span_stable φ hφ.1).2
  obtain ⟨h4, h5, h6⟩ := hR _ _ (hs _ h1).1 h2 (i.val + 1) i.2
  refine ⟨B.spanLeOfStable _ hs _ h1 h4, by simpa [Finset.sum_add_distrib, add_assoc] using h5, fun y hy => (h6 y hy).trans (funext fun x => ?_)⟩
  simp only [h3 y hy, ElementaryShiftOnSequences, ite_mul, zero_mul, Finset.sum_mul]

end LocalOldformTheory
open LocalOldformTheory in
theorem oldformDimensionCount_of_lemmas (hb : St_base) (hs : St_simple) (hl : St_least) (hr : St_raise) (hn : St_new) : OldformDimensionCount := by
  refine ⟨card_Mon, fun k _ _ _ m F v L j => ?_⟩
  have B : L.Base := hb k m F v L
  have hV : L.Values := hn k m F v L
  obtain ⟨⟨-, S1⟩, S2⟩ := hs k m F v L
  obtain ⟨a0, hL⟩ := hl k m F v L
  choose c hc h using raise B (hr k m F v L) hV
  obtain ⟨W, hW⟩ := B.existsWhittakerLinearMap L.c
  obtain ⟨V, -, mV⟩ := B.sub
  choose Fx mF using B.fix_sub
  have mN : ∀ φ, φ ∈ V ⊓ Fx L.a.toNat ↔ L.New φ := fun φ => and_congr (mV φ) (mF _ φ)
  let w : {y : G k (m + 1) // gv v y = 1} → _ →ₗ[ℂ] ℂ := fun y => LinearMap.proj y.1 ∘ₗ W
  let Λ : {y : G k (m + 1) // gv v y = 1} → Mon m j → _ →ₗ[ℂ] ℂ := fun y γ => (√(q v) : ℂ) ^ (twoRhoPairing (mu γ.1) + ∑ i, mu γ.1 i) •
    (LinearMap.proj (y.1 * finitePlaceEmbedding v (up m.le_succ (dg fun i => L.ϖ ^ mu γ.1 i))) ∘ₗ W)
  have hw : ∀ y φ, F.V φ → w y φ = co L.c 0 φ y.1 := fun y φ hφ => congrFun (hW φ hφ) _
  have hΛ : ∀ y γ φ, F.V φ → Λ y γ φ = NormalizedWhittakerSequence v L.c L.ϖ φ y.1 (mu γ.1) := fun y γ φ hφ =>
    (mul_comm _ _).trans (congrArg (· * _) (congrFun (hW φ hφ) _))
  have hU : ∀ U, F.Stable v U → ∀ γ, ∀ φ ∈ U, L.New φ → L.raise γ φ ∈ U := fun U hU γ φ a b => B.spanLeOfStable U hU φ a (h γ φ b).1
  have hv : ∀ γ φ, L.New φ → F.V (L.raise γ φ) := fun γ φ b => ((B.local_span_stable φ b.1).2 _ (h γ φ b).1).1
  have sys : Sys (V ⊓ Fx L.a.toNat) (V ⊓ Fx (L.a.toNat + j)) (fun γ : Mon m j => L.raise γ) Λ w (of fun γ' γ => c γ.1 (mu γ'.1)) :=
    { mem := fun γ φ a => ⟨(mV _).2 (hv _ _ ((mN φ).1 a)),
        (mF _ _).2 (B.fix_mono _ _ _ (Nat.add_le_add_left (mem_Mon.1 γ.2) _) (h γ φ ((mN φ).1 a)).2.1)⟩
      val := fun y γ γ' φ a => by
        have b := (mN φ).1 a
        rw [hΛ _ _ _ (hv _ _ b), hw _ _ b.1, (h γ φ b).2.2 _ y.2, of_apply]
      inj := fun u hu => tri_inj hc u (congrFun hu)
      sepO := fun φ a z => hV.1 j φ ((mV φ).1 a.1) ((mF _ φ).1 a.2) fun y x hy h1 h2 h3 => by
        obtain ⟨γ, hγ, rfl⟩ := mu_surj h1 h2 h3
        exact (hΛ ⟨y, hy⟩ ⟨γ, hγ⟩ φ ((mV φ).1 a.1)).symm.trans (z _ _)
      sepN := fun φ a z => hV.1 0 φ ((mV φ).1 a.1) ((mF _ φ).1 a.2) fun y x hy _ _ _ => by
        rw [torusValue_new_eq_schur_mul B hV ((mN φ).1 a) hy, ← hw ⟨y, hy⟩ φ ((mV φ).1 a.1), z, mul_zero] }
  have key : ∀ E, F.Simple v E → ∃ φ ∈ E, φ ≠ 0 ∧ L.New φ ∧ ∀ ψ ∈ E, Fix v (L.a.toNat + j) ψ → ∃ u : Mon m j → ℂ, ∑ γ, u γ • L.raise γ φ = ψ := fun E hE => by
    obtain ⟨e0, eS, -⟩ := B.simple E hE
    obtain ⟨φ, h1, h2, h3⟩ := (hL E eS e0 L.a.toNat).2 (by omega)
    obtain ⟨⟨y₀, b, hy, hb⟩, -⟩ := S1 E hE
    have h4 : L.New φ := ⟨(eS φ h1).1, h3⟩
    refine ⟨φ, h1, h2, h4, fun ψ h5 h6 => sys.onto (y₀ := ⟨y₀, hy⟩) (b := fun y => b y.1) (fun ψ a y => ⟨?_, fun γ => ?_⟩) ((mN φ).2 h4) h2 h1
      (fun γ => hU E eS γ φ h1 h4) h5 ⟨(mV ψ).2 (eS ψ h5).1, (mF _ ψ).2 h6⟩⟩
    · simpa only [hw _ _ (eS ψ a).1, map_one, mul_one] using hb ψ a y.1 1 y.2
    · simp only [hΛ _ _ _ (eS ψ a).1, NormalizedWhittakerSequence, hb ψ a y.1 _ y.2, mul_assoc]
  intro U sU
  refine ⟨⟨fun φ a => ⟨U.sum_mem fun γ _ => hU U sU _ _ (a γ).1 (a γ).2, (mF _ _).1 (Submodule.sum_mem _ fun γ _ => (sys.mem γ _ ((mN _).2 (a γ).2)).2)⟩,
    fun φ a φ' b e => sys.uniq (fun γ => (mN _).2 (a γ).2) (fun γ => (mN _).2 (b γ).2) e, fun ψ a => ?_⟩, fun hE => ?_⟩
  · refine (sys.span U ?_ (S2 U sU _ ψ a.1 a.2)).imp fun φ b => ⟨fun γ => ⟨(b.1 γ).1, (mN _).1 (b.1 γ).2⟩, b.2⟩
    rintro ψ ⟨h1, E, h2, h3, h4⟩
    obtain ⟨φ, b1, -, b2, b3⟩ := key E h3
    obtain ⟨u, hu⟩ := b3 ψ h4 h1
    exact ⟨fun γ => u γ • φ, fun γ => ⟨U.smul_mem _ (h2 b1), Submodule.smul_mem _ _ ((mN φ).2 b2)⟩,
      (Finset.sum_congr rfl fun γ _ => sys.smul γ _ ((mN φ).2 b2)).trans hu⟩
  · obtain ⟨φ, b1, b0, b2, b3⟩ := key U hE
    rw [← card_Mon, ← Fintype.card_coe, ← finrank_span_eq_card (sys.indep ((mN φ).2 b2) b0), Set.finrank]
    refine congrArg (fun P : Submodule ℂ (G k (m + 1) → ℂ) => Module.finrank ℂ P) (le_antisymm (Submodule.span_le.2 fun ψ a => (Submodule.mem_span_range_iff_exists_fun ℂ).2 (b3 ψ a.1 a.2)) (Submodule.span_mono ?_))
    rintro _ ⟨γ, rfl⟩
    exact ⟨hU U sU _ φ b1 b2, (mF _ _).1 (sys.mem γ φ ((mN φ).2 b2)).2⟩

end GeneralLinearForms.Newforms
