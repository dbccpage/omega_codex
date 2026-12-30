import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.Statement
import Mathlib.RingTheory.RootsOfUnity.Complex
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.BernsteinCentre
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.CompactCoefficientsCuspidal
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {M' : Type} [Group M'] [TopologicalSpace M'] [IsTopologicalGroup M'] {DM' : JD v (Fin n) M'} {j' : M' →* G}
  {μ μ' ν lam lam' : Fin n → ℤ} {m : ℕ} {s : Equiv.Perm (Fin n)}
  {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  {π : Representation ℂ G V} {τ : Representation ℂ G X} {σ : Representation ℂ M W}
def IsSubquotientOfQuotient (π : Representation ℂ G V) (K : Submodule ℂ V) (τ : Representation ℂ G X) : Prop :=
  ∃ (A : Submodule ℂ V) (T : V →ₗ[ℂ] X), Inv π A ∧ A.map T = ⊤ ∧ EqOn π τ A T ∧ ∀ x ∈ A, x ∈ K → T x = 0
theorem IsSubquotientOfQuotient.mono {K K'} (h : IsSubquotientOfQuotient π K τ) (e : K' ≤ K) : IsSubquotientOfQuotient π K' τ :=
  let ⟨A, T, a, b, c, d⟩ := h; ⟨A, T, a, b, c, fun x hx h => d x hx (e h)⟩
theorem IsSubquotientOfQuotient.subquotient_of_ker_le {K} (h : IsSubquotientOfQuotient π K τ) {ρ : Representation ℂ G W} {η : V →ₗ[ℂ] W} (e : EqOn π ρ ⊤ η)
    (k : ∀ x, η x = 0 → x ∈ K) : SubQ ρ τ := by
  obtain ⟨A, T, a, b, c, d⟩ := h
  obtain ⟨S, hS⟩ := exists_fac' A η T fun x hx h => d x hx (k x h)
  refine ⟨A.map η, S, e.map a le_top, eq_top_iff.2 fun y _ => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := b.ge (Submodule.mem_top (x := y)); exact ⟨_, ⟨x, hx, rfl⟩, hS x hx⟩
  · rintro g _ ⟨x, hx, rfl⟩; rw [← e g x trivial, hS _ (a g x hx), hS x hx, c g x hx]
theorem SubQ.sq {ρ : Representation ℂ G W} (h : SubQ ρ τ) {η : V →ₗ[ℂ] W} (e : EqOn π ρ ⊤ η) (su : Function.Surjective η) :
    IsSubquotientOfQuotient π (LinearMap.ker η) τ := by
  obtain ⟨A, T, a, b, c⟩ := h
  refine ⟨A.comap η, T ∘ₗ η, e.comap a, by rw [Submodule.map_comp, Submodule.map_comap_eq_of_surjective su, b],
    fun g x hx => by simp [e g x trivial, c g _ hx], fun x _ h => by simp [LinearMap.mem_ker.1 h]⟩
theorem IsSubquotientOfQuotient.inf (hi : Irred τ) {K K'} (hK : Inv π K) (h : IsSubquotientOfQuotient π (K ⊓ K') τ) : IsSubquotientOfQuotient π K τ ∨ IsSubquotientOfQuotient π K' τ := by
  obtain ⟨A, T, a, b, c, d⟩ := h
  have i : Inv π (A ⊓ K) := fun g x hx => ⟨a g x hx.1, hK g x hx.2⟩
  rcases hi.2 _ (c.map i inf_le_left) with e | e
  · exact .inl ⟨A, T, a, b, c, fun x hx h => e.le ⟨x, ⟨hx, h⟩, rfl⟩⟩
  · exact .inr ⟨_, T, i, e, fun g x hx => c g x hx.1, fun x hx h => d x hx.1 ⟨hx.2, h⟩⟩
theorem IsSubquotientOfQuotient.iInf (hi : Irred τ) {I : Type} [Finite I] {K : I → Submodule ℂ V} (hK : ∀ i, Inv π (K i))
    (h : IsSubquotientOfQuotient π (⨅ i, K i) τ) : ∃ i, IsSubquotientOfQuotient π (K i) τ := by
  classical
  have := Fintype.ofFinite I
  have : ∀ s : Finset I, IsSubquotientOfQuotient π (s.inf K) τ → ∃ i, IsSubquotientOfQuotient π (K i) τ := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rintro ⟨A, T, -, b, -, d⟩
      have := hi.1
      obtain ⟨y, hy⟩ := exists_ne (0 : X)
      obtain ⟨x, hx, rfl⟩ := b.ge (Submodule.mem_top (x := y))
      exact absurd (d x hx (by simp)) hy
    | insert i s _ ih => intro h; rw [Finset.inf_insert] at h; exact (h.inf hi (hK i)).elim (fun h => ⟨i, h⟩) ih
  exact this Finset.univ (by rwa [Finset.inf_univ_eq_iInf])
def SameOrderOnBlocks (ν μ μ' : Fin n → ℤ) : Prop := ∀ a b, ν a = ν b → (μ a ≤ μ b ↔ μ' a ≤ μ' b)
theorem IsLeviSubgroupDatum.unipotentRadical_eq_of_orderEquiv (h : IsLeviSubgroupDatum D ν) (e : SameOrderOnBlocks ν μ μ') : D.U μ = D.U μ' := by
  have : ∀ μ μ', SameOrderOnBlocks ν μ μ' → D.U μ ≤ D.U μ' := fun μ μ' e u hu => mem_unipotentRadicalGL.2 fun a b c => by
    by_cases r : ν a = ν b
    · exact mem_unipotentRadicalGL.1 hu a b ((e a b r).2 c)
    · rw [D.blk u a b fun x => r ((h.r a b).1 x), one_apply_ne fun e => r (by rw [e])]
  exact le_antisymm (this _ _ e) (this _ _ fun a b r => (e a b r).symm)
theorem leviRootSum_eq_of_orderEquiv (e : SameOrderOnBlocks ν μ μ') (x) : SS' ν μ 0 x = SS' ν μ' 0 x :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    by_cases r : ν a = ν b
    · simp only [← not_le, e a b r]
    · simp [r]
theorem exists_fin_order_type (μ : Fin n → ℤ) : ∃ o : Fin n → Fin n, ∀ a b, μ a ≤ μ b ↔ (o a : ℤ) ≤ o b := by
  refine ⟨fun a => ⟨(Finset.univ.filter fun b => μ b < μ a).card, (Finset.card_lt_card (s := _) (t := Finset.univ)
    ⟨Finset.subset_univ _, fun h => by simpa using h (Finset.mem_univ a)⟩).trans_eq (by simp)⟩, fun a b => ?_⟩
  simp only [Nat.cast_le]
  refine ⟨fun h => Finset.card_le_card fun c hc => by simp only [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, by omega⟩,
    fun h => not_lt.1 fun h' => absurd h (not_le.2 (Finset.card_lt_card ⟨fun c hc => by
      simp only [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, by omega⟩, fun e => by simpa using @e b (by simpa using h')⟩))⟩
theorem IsLeviIdentification.re (L : IsLeviIdentification D DM j ν lam μ) (e : ∀ a b, lam a = lam b ↔ ν a = ν b ∧ μ' a = μ' b) : IsLeviIdentification D DM j ν lam μ' :=
  ⟨L.gt, L.gm, L.φ, e⟩
theorem IsLeviIdentification.blocks_eq_iff_of_orderEquiv (L : IsLeviIdentification D DM j ν lam μ) (g : Gd lam lam' s) (hs : ∀ a, ν (s a) = ν a) (e : SameOrderOnBlocks ν (μ ∘ s) μ') (a b) :
    lam' a = lam' b ↔ ν a = ν b ∧ μ' a = μ' b := by
  rw [← g, L.e, hs, hs]
  exact and_congr_right fun r => by simp only [le_antisymm_iff, ← e a b r, ← e b a r.symm]; rfl
section conj
variable (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM' j' ν lam' μ') (g : Gd lam lam' s) (hs : ∀ a, ν (s a) = ν a)
  (e : SameOrderOnBlocks ν (μ ∘ s) μ')
include L L' g hs e
theorem dl_cw_eq_dl (m) : dl DM ν μ (cw L.gm L'.gm g m) = dl DM' ν μ' m := Units.ext (by
  rw [leviModulus_eq_leviHalfSumRealCharacter, leviModulus_eq_leviHalfSumRealCharacter, Complex.ofReal_inj]
  refine (div_eq_one_iff_eq (leviRealCharacter_pos _ _ _).ne').1 (char_ext L'.gm ⟨⟨fun m => leviHalfSumRealCharacter DM ν μ (cw L.gm L'.gm g m) / leviHalfSumRealCharacter DM' ν μ' m,
    by simp⟩, fun a b => by simp only [map_mul]; ring⟩ (fun m => div_pos (leviRealCharacter_pos _ _ _) (leviRealCharacter_pos _ _ _)) (fun k hk => by
      simp [leviHalfSumRealCharacter, realCharacter_eq_one_of_mem_normOne _ _ (DM'.K_le_G0 hk), realCharacter_eq_one_of_mem_normOne _ _ (DM.K_le_G0 (weylConjugation_mem_maximalCompact L.gm L'.gm g hk))]) (fun x c => ?_) m)
  obtain ⟨x, rfl⟩ : ∃ y, x = y ∘ s := ⟨x ∘ s.symm, by ext; simp⟩
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, weylConjugation_torus, leviHalfSumRealCharacter, realCharacter_torus_eq_rpow _ _ (L'.gm.all _) c,
    realCharacter_torus_eq_rpow _ _ (L.gm.all _) ((cen_comp_iff L.gm L'.gm g).1 c), ← leviRootSum_eq_of_orderEquiv e, leviRootSum_comp_perm hs]
  exact div_self (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).ne')
theorem exists_equiv_nJ_comp_cw (π : Representation ℂ G V) : ∃ T : (V ⧸ cv π (D.U μ')) ≃ₗ[ℂ] (V ⧸ cv π (D.U μ)),
    (∀ x, T (Submodule.Quotient.mk x) = Submodule.Quotient.mk (π (D.w s) x)) ∧
    EqOn (L'.normalisedJacquetModule π) ((L.normalisedJacquetModule π).comp (cw L.gm L'.gm g)) ⊤ T.toLinearMap := by
  have U := L.gt.unipotentRadical_eq_of_orderEquiv e
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofLinear (π (D.w s)) (π (D.w s)⁻¹) (LinearMap.ext (pi_inv' _))
    (LinearMap.ext (pi_inv _))) (le_antisymm ?_ fun x hx => ⟨π (D.w s)⁻¹ x, action_mem_coinvariantsKer_of_conj (fun a ha => U ▸ (L.gt.weyl_conj_mem_unipotent_iff hs).1
      (by simpa [mul_assoc] using ha)) hx, pi_inv' _ x⟩), fun _ => rfl, fun m x _ => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact action_mem_coinvariantsKer_of_conj (fun a ha => (L.gt.weyl_conj_mem_unipotent_iff hs).2 (U ▸ ha)) hx
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [L'.nJ_quotient_mk, map_smul]
    show _ • Submodule.Quotient.mk (π _ (π _ x)) = L.normalisedJacquetModule π (cw L.gm L'.gm g m) (Submodule.Quotient.mk (π _ x))
    rw [L.nJ_quotient_mk, dl_cw_eq_dl L L' g hs e, L.levi_embedding_weyl_conj L' g hs, ← pi_mul, ← pi_mul, inv_mul_cancel_right]
theorem exists_injective_leviInduced_weylConjugation : ∃ T, EqOn (leviInducedRepresentation j (D.U μ) (nS DM ν μ σ)) (leviInducedRepresentation j' (D.U μ') (nS DM' ν μ' (σ.comp (cw L.gm L'.gm g)))) ⊤ T ∧
    Function.Injective T := by
  refine ⟨⟨⟨fun f => ⟨fun x => f.1 (D.w s * x), f.2.1.lt _, fun m u hu x => ?_⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun a f _ => Subtype.ext (funext fun x => congrArg f.1 (mul_assoc _ _ _)), fun f f' h => Subtype.ext (funext fun x => ?_)⟩
  · have := f.2.2 (cw L.gm L'.gm g m) _ ((L.gt.weyl_conj_mem_unipotent_iff hs).2 (L.gt.unipotentRadical_eq_of_orderEquiv e ▸ hu)) (D.w s * x)
    rw [L.levi_embedding_weyl_conj L' g hs] at this
    refine Eq.trans (congrArg f.1 (by group)) (this.trans ?_)
    simp [dl_cw_eq_dl L L' g hs e]
  · simpa using congrFun (congrArg Subtype.val h) ((D.w s)⁻¹ * x)
end conj
theorem EqOn.symm {H : Type} [Group H] {a : Representation ℂ H V} {b : Representation ℂ H W} {T : V ≃ₗ[ℂ] W}
    (e : EqOn a b ⊤ T.toLinearMap) : EqOn b a ⊤ T.symm.toLinearMap := fun g x _ => T.injective (by
  simpa using (e g (T.symm x) trivial).symm)
theorem IsLeviSubgroupDatum.exists_supp (h : IsLeviSubgroupDatum D ν) (hs : Smooth τ) (hi : Irred τ) : ∃ (o : Fin n → Fin n) (Y : Type) (_ : AddCommGroup Y)
    (_ : Module ℂ Y) (σ : Representation ℂ (D.L fun a => o a) Y), Irred σ ∧ (D.levi _ (h.all _)).Cusp σ ∧
      SubQ (D.jac τ fun a => o a) σ := by
  have := hi.1
  obtain ⟨μ, hμ, h0, hc⟩ := D.exists_cusp_jac (π := τ)
  obtain ⟨o, ho⟩ := exists_fin_order_type μ
  rw [h.unipotentRadical_eq_of_orderEquiv fun a b _ => ho a b] at h0
  have := Submodule.Quotient.nontrivial_iff.2 h0
  obtain ⟨B, hB, hi'⟩ := exists_max (D.jac_fg (h.all fun a => o a) hs (irr_fg hi))
  refine ⟨o, _, _, _, _, hi', JD.Cusp.cuspidal_of_subquotient (fun κ _ c => eq_top_iff.2 fun y _ => ?_) (D.jac_smooth hs) (subquotient_quotient hB), subquotient_quotient hB⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨N, hN⟩ := exists_big κ
  have eq : ∀ a b, (o a : ℤ) = o b ↔ μ a = μ b := fun a b => by simp only [le_antisymm_iff, ho]
  exact (D.trans (h.all _) (lam := N • μ + κ) (fun a b e => hN μ a b (by rwa [← not_le, ← ho, not_le] at e))
    (fun a b e => by simp [(eq a b).1 e]) x).1 ((D.trans (ν := κ) hμ (hN μ) (fun a b e => by simp [e]) x).2
      ((hc κ (h.all _) fun c' => c fun a b r => c' a b ⟨r.1, (eq a b).1 r.2⟩).ge trivial))
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
theorem typF_unit_eq_typ {G0 : Subgroup G} (ρ : CR G0) : typF (fun _ : Unit => ρ) π = typ ρ π := iSup_const
theorem SubQ.typ_eq_bot_of_subQ {G0 : Subgroup G} {ρ : CR G0} (s : SubQ π τ) (k : OpenNormalSubgroupData G0) (hs : Smooth π) (h : typ ρ π = ⊥) :
    typ ρ τ = ⊥ := (typF_unit_eq_typ ρ).symm.trans (s.typF_eq_bot_of_subQ k hs ((typF_unit_eq_typ ρ).trans h))
theorem IsSubgroupEquivariant.typF_ne_bot_of_injective {G0 : Subgroup G} {I : Type} {𝒯 : I → CR G0} {T} (e : IsSubgroupEquivariant G0 π τ T) (hi : Function.Injective T)
    (h : Jac.typF 𝒯 π ≠ ⊥) : Jac.typF 𝒯 τ ≠ ⊥ := fun h' => h (eq_bot_iff.2 fun x hx =>
  hi ((h'.le (e.map_mem_familyIsotypicPart hx)).trans (map_zero T).symm))
theorem isSubgroupEquivariant_jacquet_normalizedJacquet (h : IsLeviSubgroupDatum D ν) {lam} (L : IsLeviIdentification D (D.levi μ (h.all μ)) (D.L μ).subtype ν lam μ) :
    IsSubgroupEquivariant (D.levi μ (h.all μ)).G0 (D.jac π μ) (L.normalisedJacquetModule π) LinearMap.id := fun m hm x => by
  show _ = (dl _ ν μ m : ℂ) • D.jac π μ m x
  rw [dl_eq_one_of_mem_G0 hm]; simp
def InBernsteinBlock (D : JD v (Fin n) G) (j : M →* G) (ν lam : Fin n → ℤ) (ρ : IrreducibleUnitaryCuspidal DM) (τ : Representation ℂ G X) : Prop :=
  ∃ (μ : Fin n → ℤ) (L : IsLeviIdentification D DM j ν lam μ), typF (ρ.cls L.gm) (L.normalisedJacquetModule τ) ≠ ⊥
theorem IsLeviIdentification.exists_coinvariantKernel_ne_top_of_subquotient (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) (hc : DM.Cusp σ) (hi : Irred τ) (h : SubQ (L.X σ) τ) :
    ∃ μ', ∃ L' : IsLeviIdentification D DM j ν lam μ', cv τ (D.U μ') ≠ ⊤ := by
  have sX := smooth_leviInducedRepresentation (j := j) (σ := nS DM ν μ σ) (D.U μ)
  obtain ⟨o, Y, _, _, σ', a, b, c⟩ := L.gt.exists_supp (h.smooth sX) hi
  have := locallyCompactSpace_closed_subgroup (D.L_closed fun a => o a)
  obtain ⟨lam', L'⟩ := L.gt.lv fun a => o a
  have q := (D.subquotient_jacquetModule sX (L.gt.all _) h).trans c
  obtain ⟨ρ, T, hT⟩ := exists_irreducibleUnitaryCuspidal_equiv (q.smooth (D.jac_smooth sX)) a b
  have := a.1
  obtain ⟨s, g, h1, -⟩ := L.cuspidal_support_unique L' hs hc (𝒯 := fun _ : Unit => ρ) ((isSubgroupEquivariant_jacquet_normalizedJacquet (π := L.X σ) L.gt L').typF_ne_bot_of_injective (fun _ _ e => e)
    fun e => (top_ne_bot (α := Submodule ℂ Y)) (by
      rw [← q.typF_eq_bot_of_subQ L'.gm.ok (D.jac_smooth sX) e, typF_unit_eq_typ, eq_comm, eq_top_iff]
      exact fun y _ => T.apply_symm_apply y ▸ hT.apply_mem_typ_of_Eq0 _))
  have e : SameOrderOnBlocks ν (((fun a => (o a : ℤ)) ∘ s.symm) ∘ s) fun a => o a := fun a b _ => by simp
  have L'' := L.re (L'.blocks_eq_iff_of_orderEquiv g.symm (fun a => by rw [← h1]; simp) (μ' := (fun a => (o a : ℤ)) ∘ s.symm)
    fun _ _ _ => Iff.rfl)
  refine ⟨_, L'', fun e' => ?_⟩
  obtain ⟨S, -⟩ := exists_equiv_nJ_comp_cw L'' L' g h1 e τ
  have := S.toEquiv.subsingleton_congr.2 (Submodule.Quotient.subsingleton_iff.2 e')
  obtain ⟨A, T', -, su, -⟩ := c
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨x, -, rfl⟩ := su.ge (Submodule.mem_top (x := y))
  exact hy (by rw [Subsingleton.elim x 0, map_zero])
theorem IsLeviIdentification.inS (L : IsLeviIdentification D DM j ν lam μ) (ρ : IrreducibleUnitaryCuspidal DM) (hs : Smooth σ) (hc : DM.Cusp σ) (ht : typF (ρ.cls L.gm) σ = ⊤)
    (hi : Irred τ) (h : SubQ (L.X σ) τ) : ∃ μ', ∃ L' : IsLeviIdentification D DM j ν lam μ', cv τ (D.U μ') ≠ ⊤ ∧
      typF (ρ.cls L.gm) (L'.normalisedJacquetModule τ) = ⊤ := by
  obtain ⟨μ', L', e⟩ := L.exists_coinvariantKernel_ne_top_of_subquotient hs hc hi h
  exact ⟨μ', L', e, (L'.subquotient_normalizedJacquet (smooth_leviInducedRepresentation _) h).typF_eq_top_of_subQ L.gm.ok (L'.smooth_nJ (smooth_leviInducedRepresentation _))
    (L.typF_nJ_eq_top L' hs hc fun s g _ => top_le_iff.1 (ht.ge.trans (familyIsotypicPart_le_comp_weylConjugation ρ L.gm g)))⟩
theorem IsLeviIdentification.inS' (L : IsLeviIdentification D DM j ν lam μ) (ρ : IrreducibleUnitaryCuspidal DM) (hs : Smooth σ) (hc : DM.Cusp σ) (ht : typF (ρ.cls L.gm) σ = ⊤)
    (hi : Irred τ) (h : SubQ (L.X σ) τ) : InBernsteinBlock D j ν lam ρ τ :=
  let ⟨μ', L', a, b⟩ := L.inS ρ hs hc ht hi h
  ⟨μ', L', fun e => have := Submodule.Quotient.nontrivial_iff.2 a; top_ne_bot (b.symm.trans e)⟩
abbrev IsLeviIdentification.JacquetTypeQuotient (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth π) {I : Type} (𝒯 : I → IrreducibleUnitaryCuspidal DM) :=
  quo (L.normalisedJacquetModule π) _ (invariant_familyAnnihilator (𝒯 := fun i => (𝒯 i).toCR) L.gm.ok (L.smooth_nJ hs))
theorem IsLeviIdentification.typF_Wq_eq_top (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth π) {I : Type} [Finite I] (𝒯 : I → IrreducibleUnitaryCuspidal DM) :
    typF (fun i => (𝒯 i).toCR) (L.JacquetTypeQuotient hs 𝒯) = ⊤ := eq_top_iff.2 fun y _ => by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨z, a, b, -⟩ := exists_familyIsotypicPart_sub_mem_familyAnnihilator (𝒯 := fun i => (𝒯 i).toCR) L.gm.ok (L.smooth_nJ hs) x
  rw [show Submodule.mkQ _ x = Submodule.mkQ _ z from (Submodule.Quotient.eq _).2 b]
  exact (eqOn_mkQ _).eq0.map_mem_familyIsotypicPart a
theorem IsLeviIdentification.cusp_Wq (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth π) {I : Type} [Finite I] (𝒯 : I → IrreducibleUnitaryCuspidal DM) :
    DM.Cusp (L.JacquetTypeQuotient hs 𝒯) := fun κ h c => top_le_iff.1 ((L.typF_Wq_eq_top hs 𝒯).ge.trans (familyIsotypicPart_le_coinvariantKernel 𝒯 h c))
theorem IsLeviIdentification.qm (L : IsLeviIdentification D DM j ν lam μ) {T} (e : EqOn (L.normalisedJacquetModule π) σ ⊤ T) :
    IsLeviUnipotentMap π j (D.U μ) (nS DM ν μ σ) (T ∘ₗ (cv π (D.U μ)).mkQ) :=
  ⟨fun m x => by
    have := e m (Submodule.Quotient.mk x) trivial
    rw [L.nJ_quotient_mk, map_smul] at this
    simp [← this, smul_smul], fun u hu x => congrArg T ((Submodule.Quotient.eq _).2 (action_sub_mem_coinvariantsKer hu x))⟩
def IsLeviIdentification.η (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth π) {I : Type} (𝒯 : I → IrreducibleUnitaryCuspidal DM) := leviFrobeniusMap hs (L.qm (eqOn_mkQ
  (invariant_familyAnnihilator (𝒯 := fun i => (𝒯 i).toCR) L.gm.ok (L.smooth_nJ hs))))
theorem IsLeviIdentification.η_eq (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth π) {I : Type} (𝒯 : I → IrreducibleUnitaryCuspidal DM) :
    EqOn π (L.X (L.JacquetTypeQuotient hs 𝒯)) ⊤ (L.η hs 𝒯) := equivariant_leviFrobeniusMap _ _
theorem IsLeviIdentification.η_bot (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth π) {I : Type} [Finite I] (𝒯 : I → IrreducibleUnitaryCuspidal DM) {K} (hK : Inv π K)
    (h : K ≤ LinearMap.ker (L.η hs 𝒯)) : typF (fun i => (𝒯 i).toCR) (L.normalisedJacquetModule (sub π K hK)) = ⊥ := eq_bot_iff.2 fun y hy => by
  have e := L.jacquetMap_equivariant (eqOn_val hK)
  refine (injective_iff_map_eq_zero _).1 (jm_injective (D.exh (L.gt.all μ)) hs _ K.subtype_injective) y
    (eq_zero_of_mem_typF_of_mem_annF L.gm.ok (L.smooth_nJ hs) (e.eq0.map_mem_familyIsotypicPart hy) ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [jm_quotient_mk]
  simpa using (leviFrobeniusMap_eq_zero_iff hs _).1 (h x.2) 1
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {M' : Type} [Group M'] [TopologicalSpace M'] [IsTopologicalGroup M'] {DM' : JD v (Fin n) M'} {j' : M' →* G}
  {μ μ' ν lam lam' : Fin n → ℤ} {m : ℕ} {s : Equiv.Perm (Fin n)}
  {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  {π : Representation ℂ G V} {τ : Representation ℂ G X} {σ : Representation ℂ M W} {p : (Fin n → ℤ) →₀ ℂ}
def piR {I : Type} {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] (a : ∀ i, Representation ℂ G (Y i)) :
    Representation ℂ G (∀ i, Y i) where
  toFun g := LinearMap.pi fun i => a i g ∘ₗ LinearMap.proj i
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
section
variable {I : Type} [Finite I] {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] {a : ∀ i, Representation ℂ G (Y i)}
theorem smooth_piRepresentation (h : ∀ i, Smooth (a i)) : Smooth (piR a) := smooth_iff.2 fun x =>
  (eventually_all.2 fun i => smooth_iff.1 (h i) (x i)).mono fun _ h => funext h
theorem exists_subquotient_of_piRepresentation (hi : Irred τ) (h : SubQ (piR a) τ) : ∃ i, SubQ (a i) τ := by
  have e : ∀ i, EqOn (piR a) (a i) ⊤ (LinearMap.proj i) := fun _ _ _ _ => rfl
  obtain ⟨i, h⟩ := IsSubquotientOfQuotient.iInf hi (K := fun i => LinearMap.ker (LinearMap.proj i : (∀ i, Y i) →ₗ[ℂ] Y i))
    (fun i => (e i).comap (B := ⊥) fun g x hx => by simp_all)
    ((h.sq (π := piR a) (η := LinearMap.id) (fun _ _ _ => rfl) fun x => ⟨x, rfl⟩).mono (by simp [LinearMap.iInf_ker_proj]))
  exact ⟨i, h.subquotient_of_ker_le (e i) fun _ h => h⟩
theorem mem_coinvariantKernel_piRepresentation {U : Subgroup G} {x : ∀ i, Y i} (h : ∀ i, x i ∈ cv (a i) U) : x ∈ cv (piR a) U := by
  classical
  have := Fintype.ofFinite I
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun i _ => EqOn.cv (T := LinearMap.single ℂ Y i) (fun g y _ => funext fun k => ?_) U (h i)
  by_cases e : k = i
  · subst e; simp [piR]
  · simp [piR, e]
end
theorem JD.jacquet_generated_by_fixed_vectors (D : JD v (Fin n) G) (h : μ ∈ D.Λ) (hg : gen π (fx π (D.J m)) = ⊤) :
    gen (D.jac π μ) (fx (D.jac π μ) ((D.levi μ h).J m)) = ⊤ := top_le_iff.1
  (D.jac_gen h (fun k hk x => D.compact_apply_mem_fixed hk) hg ▸ gen_le (gen_inv _) fun y hy => mem_gen' (D.fixedVectors_map_le_jacquet h hy))
theorem ker_inv {T : V →ₗ[ℂ] X} (e : EqOn π τ ⊤ T) : Inv π (LinearMap.ker T) := e.comap (B := ⊥) fun g x hx => by simp_all
def zb (DM : JD v (Fin n) M) (j : M →* G) (ν μ : Fin n → ℤ) (p : (Fin n → ℤ) →₀ ℂ) (π : Representation ℂ G V) : End ℂ V :=
  ∑ x ∈ p.support, p x • (dl DM ν μ (DM.t x) : ℂ) • π (j (DM.t x))
theorem IsLeviIdentification.quotient_mk_zb_eq_zop (L : IsLeviIdentification D DM j ν lam μ) (x : V) : Submodule.Quotient.mk (zb DM j ν μ p π x) =
    centralOperator DM p (L.normalisedJacquetModule π) (Submodule.Quotient.mk x) := by
  simp only [zb, centralOperator, LinearMap.sum_apply, LinearMap.smul_apply, L.nJ_quotient_mk]
  exact map_sum (cv π (D.U μ)).mkQ _ _
theorem EqOn.zb {A T} (e : EqOn π τ A T) {x} (hx : x ∈ A) : T (zb DM j ν μ p π x) = zb DM j ν μ p τ (T x) := by
  simp [Jac.zb, LinearMap.sum_apply, e _ x hx]
theorem zb_mem_of_invariant {A} (hA : Inv π A) {x} (hx : x ∈ A) : zb DM j ν μ p π x ∈ A := by
  rw [zb, LinearMap.sum_apply]; exact A.sum_mem fun y _ => A.smul_mem _ (A.smul_mem _ (hA _ x hx))
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M'] [LocallyCompactSpace M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
theorem IsLeviIdentification.key' (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ') (hs : Smooth σ) (hc : DM.Cusp σ) (hp : IsSymmetricCentralElement lam p) (x) :
    cmp _ (equivariant_normalizedTwist (equivariant_centralOperator (σ := σ) L.gm hp)) x - zb DM j ν μ' p (L.X σ) x ∈ cv (L.X σ) (D.U μ') :=
  (Submodule.Quotient.eq _).1 ((L.key L' hs hc hp (Submodule.Quotient.mk x)).trans (L'.quotient_mk_zb_eq_zop x).symm)
theorem IsLeviIdentification.not_inBernsteinBlock_of_isotypic_eq_bot (L' : IsLeviIdentification D DM' j' ν lam' μ') (h : IsLeviSubgroupDatum DM lam) (ρ : IrreducibleUnitaryCuspidal DM) {σ : Representation ℂ M' W} (hs : Smooth σ)
    (hc : DM'.Cusp σ) {I : Type} {𝒯 : I → IrreducibleUnitaryCuspidal DM'} (ht : typF (fun i => (𝒯 i).toCR) σ = ⊤)
    (aw : ∀ i s (g : Gd lam' lam s), (∀ a, ν (s a) = ν a) → typF (ρ.cls h) ((𝒯 i).pull L'.gm h g).π = ⊥) (q : SubQ (L'.X σ) τ) :
    ¬ InBernsteinBlock D j ν lam ρ τ := by
  rintro ⟨μ, L, h0⟩
  have sX := smooth_leviInducedRepresentation (j := j') (σ := nS DM' ν μ' σ) (D.U μ')
  obtain ⟨s, g, h2, h1⟩ := L'.cuspidal_support_unique L hs hc (𝒯 := fun s : {s // Gd lam lam s} => ρ.pull h h s.2)
    fun e => h0 ((L.subquotient_normalizedJacquet sX q).typF_eq_bot_of_subQ h.ok (L.smooth_nJ sX) e)
  have sm := smooth_comp hs _ (continuous_weylConjugation L'.gm h g)
  refine h1 (eq_bot_iff.2 fun x hx => eq_zero_of_mem_typF_of_mem_annF h.ok sm hx ?_)
  refine (ht.ge.trans (iSup_le fun i => (typ_le_typ_pull _ L'.gm h g).trans (typ_le_of_forall_mem fun T e y => ?_))) (Submodule.mem_top (x := x))
  obtain ⟨z, a, b, -⟩ := exists_familyIsotypicPart_sub_mem_familyAnnihilator (𝒯 := ρ.cls h) h.ok ((𝒯 i).pull L'.gm h g).adm.1 y
  rw [show z = 0 from (aw i s g h2).le a, sub_zero] at b
  exact e.map_mem_familyAnnihilator h.ok _ sm b
theorem IsLeviIdentification.decomp (L : IsLeviIdentification D DM j ν lam μ) (ρ : IrreducibleUnitaryCuspidal DM) (hs : Smooth π) (hm : 0 < m) (hg : gen π (fx π (D.J m)) = ⊤) :
    ∃ A, Inv π A ∧ (∀ (X : Type) [AddCommGroup X] [Module ℂ X] (τ : Representation ℂ G X), Irred τ → IsSubquotientOfQuotient π A τ →
      ¬ InBernsteinBlock D j ν lam ρ τ) ∧ ∀ K, Inv π K → K ≤ A → (∀ (o : Fin n → Fin n) (L' : IsLeviIdentification D DM j ν lam fun a => o a),
        K ≤ LinearMap.ker (L'.η hs fun s : {s // Gd lam lam s} => ρ.pull L.gm L.gm s.2)) → K = ⊥ := by
  choose lam' L' using fun o : Fin n → Fin n => L.gt.lv fun a => o a
  have := fun o : Fin n → Fin n => locallyCompactSpace_closed_subgroup (D.L_closed fun a => o a)
  choose I fin 𝒯 h𝒯 using fun o => (L' o).gm.fin_types hm
  let 𝒜 := fun o (i : {i // ∀ s (g : Gd (lam' o) lam s), (∀ a, ν (s a) = ν a) →
    typF (ρ.cls L.gm) ((𝒯 o i).pull (L' o).gm L.gm g).π = ⊥}) => 𝒯 o i.1
  have hk := fun o => ker_inv ((L' o).η_eq hs (𝒜 o))
  refine ⟨⨅ o, LinearMap.ker ((L' o).η hs (𝒜 o)), fun g x hx => (Submodule.mem_iInf _).2 fun o =>
    hk o g x ((Submodule.mem_iInf _).1 hx o), fun X _ _ τ hi h => ?_, fun K hK h1 h2 => by_contra fun h0 => ?_⟩
  · obtain ⟨o, h⟩ := h.iInf hi hk
    exact (L' o).not_inBernsteinBlock_of_isotypic_eq_bot L.gm ρ (smooth_quo ((L' o).smooth_nJ hs) _) ((L' o).cusp_Wq hs _) ((L' o).typF_Wq_eq_top hs _)
      (fun i => i.2) (h.subquotient_of_ker_le ((L' o).η_eq hs _) fun _ h => h)
  have := Submodule.nontrivial_iff_ne_bot.2 h0
  have sK := smooth_sub hs hK
  obtain ⟨Y, _, _, τ, hi, q⟩ := exists_irreducible_subquotient (sub π K hK)
  obtain ⟨o, Y', _, _, σ, a, b, c⟩ := L.gt.exists_supp (q.smooth sK) hi
  have q1 := (D.subquotient_jacquetModule sK (L.gt.all _) q).trans c
  have q2 := (D.subquotient_jacquetModule hs (L.gt.all _) (subquotient_subrepresentation hK)).trans q1
  have g2 := D.jacquet_generated_by_fixed_vectors (L.gt.all fun a => o a) hg
  have h3 := h𝒯 o _ σ (q2.smooth (D.jac_smooth hs)) a b ((D.levi _ (L.gt.all _)).level (D.jac_smooth hs) hm g2 q2 a)
  obtain ⟨i, h4⟩ : ∃ i, typ (𝒯 o i).toCR σ ≠ ⊥ := by
    by_contra! h; exact h3 (iSup_eq_bot.2 h)
  have h5 : typ (𝒯 o i).toCR ((L' o).normalisedJacquetModule (sub π K hK)) ≠ ⊥ := by
    rw [← typF_unit_eq_typ]
    exact (isSubgroupEquivariant_jacquet_normalizedJacquet (π := sub π K hK) L.gt (L' o)).typF_ne_bot_of_injective (fun _ _ e => e) fun e => h4 (q1.typ_eq_bot_of_subQ (L' o).gm.ok (D.jac_smooth sK)
      ((typF_unit_eq_typ _).symm.trans e))
  by_cases aw : ∀ s (g : Gd (lam' o) lam s), (∀ a, ν (s a) = ν a) →
    typF (ρ.cls L.gm) ((𝒯 o i).pull (L' o).gm L.gm g).π = ⊥
  · exact h5 (eq_bot_iff.2 ((typ_le_typF (𝒯 := fun i => (𝒜 o i).toCR) ⟨i, aw⟩).trans
      ((L' o).η_bot hs _ hK (h1.trans (iInf_le _ o))).le))
  push Not at aw
  obtain ⟨s, g, h6, h7⟩ := aw
  obtain ⟨o', e⟩ := exists_fin_order_type ((fun a => (o a : ℤ)) ∘ s)
  have e' : SameOrderOnBlocks ν ((fun a => (o a : ℤ)) ∘ s) fun a => o' a := fun a b _ => e a b
  have L2 := L.re ((L' o).blocks_eq_iff_of_orderEquiv g h6 e')
  obtain ⟨T, -, hT⟩ := exists_equiv_nJ_comp_cw (L' o) L2 g h6 e' (sub π K hK)
  have h8 := (((𝒯 o i).pull (L' o).gm L.gm g).irr.2 _ (invariant_typF L.gm.ok)).resolve_left h7
  refine hT.symm.eq0.typF_ne_bot_of_injective T.symm.injective (fun e => h5 (eq_bot_iff.2 ((typ_le_typ_pull _ (L' o).gm L.gm g).trans
    ((typ_le_of_forall_mem fun S hS y => hS.map_mem_familyIsotypicPart (h8.ge trivial)).trans e.le)))) (L2.η_bot hs _ hK (h2 o' L2))
theorem InBernsteinBlock.od {ρ : IrreducibleUnitaryCuspidal DM} (h : InBernsteinBlock D j ν lam ρ τ) : ∃ (o : Fin n → Fin n) (L : IsLeviIdentification D DM j ν lam fun a => o a),
    typF (ρ.cls L.gm) (L.normalisedJacquetModule τ) ≠ ⊥ := by
  obtain ⟨μ, L, h⟩ := h
  obtain ⟨o, e⟩ := exists_fin_order_type μ
  have g : Gd lam lam 1 := fun _ _ => Iff.rfl
  have e' : SameOrderOnBlocks ν (μ ∘ (1 : Equiv.Perm (Fin n))) fun a => o a := fun a b _ => e a b
  have L2 := L.re (L.blocks_eq_iff_of_orderEquiv g (fun _ => rfl) e')
  obtain ⟨T, -, hT⟩ := exists_equiv_nJ_comp_cw L L2 g (fun _ => rfl) e' τ
  exact ⟨o, L2, hT.symm.eq0.typF_ne_bot_of_injective T.symm.injective fun e => h (eq_bot_iff.2 ((familyIsotypicPart_le_comp_weylConjugation ρ L.gm g).trans e.le))⟩
theorem z_abs (gt : IsLeviSubgroupDatum D ν) (ρ : IrreducibleUnitaryCuspidal DM) {A} (hA : Inv π A) (h1 : ∀ (X : Type) [AddCommGroup X] [Module ℂ X]
    (τ : Representation ℂ G X), Irred τ → IsSubquotientOfQuotient π A τ → ¬ InBernsteinBlock D j ν lam ρ τ) {Y : Representation ℂ G W} (sY : Smooth Y)
    {η : V →ₗ[ℂ] W} (eη : EqOn π Y ⊤ η) {Z : End ℂ W} (eZ : EqOn Y Y ⊤ Z)
    (key : ∀ μ', IsLeviIdentification D DM j ν lam μ' → ∀ y, Z y - zb DM j ν μ' p Y y ∈ cv Y (D.U μ'))
    (inY : ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (τ : Representation ℂ G X), Irred τ → SubQ Y τ →
      InBernsteinBlock D j ν lam ρ τ ∧ ∃ μ', IsLeviIdentification D DM j ν lam μ' ∧ cv τ (D.U μ') ≠ ⊤) (dis : A ⊓ LinearMap.ker η = ⊥) :
    ∃ z : End ℂ V, EqOn π π ⊤ z ∧ ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (τ : Representation ℂ G X)
      (φ : V →ₗ[ℂ] X), Smooth τ → Irred τ → EqOn π τ ⊤ φ → (¬ InBernsteinBlock D j ν lam ρ τ → ∀ x, φ (z x) = 0) ∧
      (InBernsteinBlock D j ν lam ρ τ → ∀ μ', IsLeviIdentification D DM j ν lam μ' → ∀ x, φ (z x) - zb DM j ν μ' p τ (φ x) ∈ cv τ (D.U μ')) := by
  have hK := ker_inv eη
  have cod : A ⊔ LinearMap.ker η = ⊤ := by_contra fun h => by
    have := Submodule.Quotient.nontrivial_iff.2 h
    have hB : Inv π (A ⊔ LinearMap.ker η) := fun g x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]; exact Submodule.add_mem_sup (hA g a ha) (hK g b hb)
    obtain ⟨X, _, _, τ, hi, q⟩ := exists_irreducible_subquotient (quo π _ hB)
    have := q.sq (eqOn_mkQ hB) (Submodule.mkQ_surjective _)
    rw [Submodule.ker_mkQ] at this
    exact h1 X τ hi (this.mono le_sup_left) (inY X τ hi ((this.mono le_sup_right).subquotient_of_ker_le eη fun _ h => h)).1
  have rng : ∀ x, Z (η x) ∈ LinearMap.range η := by
    have hR : Inv Y (LinearMap.range η) := by rintro g _ ⟨x, rfl⟩; exact ⟨_, eη g x trivial⟩
    let θ := (LinearMap.range η).mkQ ∘ₗ Z ∘ₗ η
    have eθ : EqOn π (quo Y _ hR) ⊤ θ := fun g x _ => by
      simp only [θ, LinearMap.comp_apply, eη g x trivial, eZ g _ trivial]; rfl
    have hC : Inv (quo Y _ hR) (LinearMap.range θ) := by rintro g _ ⟨x, rfl⟩; exact ⟨_, eθ g x trivial⟩
    suffices LinearMap.range θ = ⊥ from fun x => (Submodule.Quotient.mk_eq_zero _).1 (this.le ⟨x, rfl⟩)
    by_contra h
    have := Submodule.nontrivial_iff_ne_bot.2 h
    obtain ⟨X, _, _, τ, hi, q⟩ := exists_irreducible_subquotient (sub _ _ hC)
    obtain ⟨-, μ', L', h3⟩ := inY X τ hi ((subquotient_quotient hR).trans ((subquotient_subrepresentation hC).trans q))
    obtain ⟨B, T, hB, hT, e⟩ := q
    refine h3 (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨x, hx, rfl⟩ := hT.ge (Submodule.mem_top (x := y))
    have ex := D.exh (gt.all μ')
    refine (e.sub hB).cv _ (ex.inter (smooth_sub (smooth_quo sY hR) hC) hB (x := ⟨x, hx⟩) (ex.inter (smooth_quo sY hR) hC ?_))
    obtain ⟨_, w, rfl⟩ := x
    have := (eqOn_mkQ hR).cv _ (key μ' L' (η w))
    rwa [map_sub, show (LinearMap.range η).mkQ (zb DM j ν μ' p Y (η w)) = 0 from
      (Submodule.Quotient.mk_eq_zero _).2 (zb_mem_of_invariant hR ⟨w, rfl⟩), sub_zero] at this
  have inj : ∀ x ∈ A, η x = 0 → x = 0 := fun x a b => dis.le ⟨a, b⟩
  have part : ∀ x, ∃ a ∈ A, η a = η x := fun x => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (cod.ge (Submodule.mem_top (x := x)))
    exact ⟨a, ha, by rw [map_add, show η b = 0 from hb, add_zero]⟩
  have : ∀ x, ∃ a ∈ A, η a = Z (η x) := fun x => let ⟨y, e⟩ := rng x; e ▸ part y
  choose z z1 z2 using this
  have ext : ∀ a ∈ A, ∀ b ∈ A, η a = η b → a = b := fun a ha b hb e =>
    sub_eq_zero.1 (inj _ (sub_mem ha hb) (by rw [map_sub, e, sub_self]))
  refine ⟨⟨⟨z, fun x y => ext _ (z1 _) _ (add_mem (z1 x) (z1 y)) (by simp [z2])⟩, fun c x =>
    ext _ (z1 _) _ (A.smul_mem c (z1 x)) (by simp [z2])⟩, fun g x _ => ext _ (z1 _) _ (hA g _ (z1 x)) (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, z2, eη g _ trivial, eZ g _ trivial]), fun X _ _ τ φ sτ hi e =>
    ⟨fun h x => by_contra fun h0 => h (inY X τ hi (IsSubquotientOfQuotient.subquotient_of_ker_le (K := LinearMap.ker η) ⟨A, φ, hA, (hi.2 _ (e.map hA le_top)).resolve_left
      fun h => h0 (h.le ⟨_, z1 x, rfl⟩), fun g x _ => e g x trivial, fun x a b => by rw [inj x a b, map_zero]⟩ eη
      fun _ h => h)).1, fun h μ' L' x => ?_⟩⟩
  have h0 : ∀ y, η y = 0 → φ y = 0 := fun y hy => by_contra fun h0 => h1 X τ hi ⟨_, φ, hK,
    (hi.2 _ (e.map hK le_top)).resolve_left fun h => h0 (h.le ⟨_, hy, rfl⟩), fun g x _ => e g x trivial,
    fun x a b => by rw [inj x b a, map_zero]⟩ h
  obtain ⟨a, ha, ea⟩ := part x
  rw [show φ x = φ a from (sub_eq_zero.1 (by rw [← map_sub]; exact h0 _ (by rw [map_sub, ea, sub_self]))),
    ← e.zb trivial, ← map_sub]
  have h4 := jm_injective (D.exh (gt.all μ')) sY (EqOn.sub hA (fun g x _ => eη g x trivial : EqOn π Y A η))
    ((injective_iff_map_eq_zero _).2 fun x h => Subtype.ext (inj _ x.2 h))
  refine e.cv _ ((eqOn_val hA).cv _ (x := ⟨_, sub_mem (z1 x) (zb_mem_of_invariant hA ha)⟩) ((Submodule.Quotient.mk_eq_zero _).1
    ((injective_iff_map_eq_zero _).1 h4 _ ((Submodule.Quotient.mk_eq_zero _).2 ?_))))
  simpa [z2, eη.zb trivial, ea] using key μ' L' (η x)
theorem IsLeviIdentification.exists_z (L : IsLeviIdentification D DM j ν lam μ) (ρ : IrreducibleUnitaryCuspidal DM) (hs : Smooth π) (hm : 0 < m) (hg : gen π (fx π (D.J m)) = ⊤)
    (hp : IsSymmetricCentralElement lam p) : ∃ z : End ℂ V, EqOn π π ⊤ z ∧ ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (τ : Representation ℂ G X)
      (φ : V →ₗ[ℂ] X), Smooth τ → Irred τ → EqOn π τ ⊤ φ → (¬ InBernsteinBlock D j ν lam ρ τ → ∀ x, φ (z x) = 0) ∧
      (InBernsteinBlock D j ν lam ρ τ → ∀ μ', IsLeviIdentification D DM j ν lam μ' → ∀ x, φ (z x) - zb DM j ν μ' p τ (φ x) ∈ cv τ (D.U μ')) := by
  obtain ⟨A, hA, h1, h2⟩ := L.decomp ρ hs hm hg
  let 𝒟 := fun s : {s // Gd lam lam s} => ρ.pull L.gm L.gm s.2
  let O := {o : Fin n → Fin n // IsLeviIdentification D DM j ν lam fun a => o a}
  let Y := piR fun o : O => o.2.X (o.2.JacquetTypeQuotient hs 𝒟)
  let η := LinearMap.pi fun o : O => o.2.η hs 𝒟
  have sW := fun o : O => smooth_quo (o.2.smooth_nJ hs) (invariant_familyAnnihilator (𝒯 := fun i => (𝒟 i).toCR) L.gm.ok (o.2.smooth_nJ hs))
  have sY : Smooth Y := smooth_piRepresentation fun o => smooth_leviInducedRepresentation _
  have eη : EqOn π Y ⊤ η := fun g x _ => funext fun o => o.2.η_eq hs 𝒟 g x trivial
  let Z := LinearMap.pi fun o : O => cmp (j := j) (D.U fun a => o.1 a) (equivariant_normalizedTwist (DM := DM) (ν := ν) (μ := fun a => o.1 a)
    (equivariant_centralOperator (σ := o.2.JacquetTypeQuotient hs 𝒟) L.gm hp)) ∘ₗ LinearMap.proj (φ := fun o : O => leviInductionSpace j (D.U fun a => o.1 a) _) o
  have eZ : EqOn Y Y ⊤ Z := fun _ _ _ => rfl
  have key : ∀ μ', IsLeviIdentification D DM j ν lam μ' → ∀ y, Z y - zb DM j ν μ' p Y y ∈ cv Y (D.U μ') := fun μ' L' y => mem_coinvariantKernel_piRepresentation fun o => by
    have := o.2.key' L' (sW o) (o.2.cusp_Wq hs 𝒟) hp (y o)
    rw [← show zb DM j ν μ' p Y y o = zb DM j ν μ' p (o.2.X (o.2.JacquetTypeQuotient hs 𝒟)) (y o) from EqOn.zb (DM := DM) (π := Y) (τ := o.2.X (o.2.JacquetTypeQuotient hs 𝒟))
      (T := LinearMap.proj o) (A := ⊤) (x := y) (fun _ _ _ => rfl) trivial] at this
    exact this
  have inY : ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (τ : Representation ℂ G X), Irred τ → SubQ Y τ →
      InBernsteinBlock D j ν lam ρ τ ∧ ∃ μ', IsLeviIdentification D DM j ν lam μ' ∧ cv τ (D.U μ') ≠ ⊤ := fun X _ _ τ hi h => by
    obtain ⟨o, h⟩ := exists_subquotient_of_piRepresentation hi h
    exact ⟨o.2.inS' ρ (sW o) (o.2.cusp_Wq hs 𝒟) (o.2.typF_Wq_eq_top hs 𝒟) hi h,
      (o.2.exists_coinvariantKernel_ne_top_of_subquotient (sW o) (o.2.cusp_Wq hs 𝒟) hi h).imp fun _ ⟨a, b⟩ => ⟨a, b⟩⟩
  exact z_abs L.gt ρ hA h1 sY eη eZ key inY (h2 _ (fun g x hx => ⟨hA g x hx.1, ker_inv eη g x hx.2⟩) inf_le_left
    fun o L' x hx => congrFun hx.2 ⟨o, L'⟩)
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {μ μ' ν lam κ : Fin n → ℤ} {m : ℕ} {s : Equiv.Perm (Fin n)}
  {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  {π : Representation ℂ G V} {τ : Representation ℂ G X} {σ : Representation ℂ M W}
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
section
variable {G0 : Subgroup G} {ρ ρ' : CR G0} (k : OpenNormalSubgroupData G0) (hs : Smooth π)
theorem familyAnnihilator_unit : familyAnnihilator₂ (fun _ : Unit => ρ) π hs k = ann ρ π hs k := iInf_const
theorem typ_le_ann_of_eq_bot (h : typ ρ ρ'.π = ⊥) : typ ρ' π ≤ ann ρ π hs k := typ_le_of_forall_mem fun T e y => by
  obtain ⟨z, a, b, -⟩ := exists_part (ρ := ρ) k ρ'.adm.1 y
  rw [show z = 0 from h.le a, sub_zero] at b
  exact e.ann k _ hs b
include k hs in
theorem mem_typ_sub {A} (hA : Inv π A) {x : A} (h : x.1 ∈ typ ρ π) : x ∈ typ ρ (sub π A hA) :=
  (typF_unit_eq_typ ρ).le (mem_typF_sub k hs hA ((typF_unit_eq_typ ρ).ge h))
include k hs in
theorem EqOn.exists_mem_typ_map_eq {A T} (e : EqOn π τ A T) (hA : Inv π A) (hs' : Smooth τ) {y} (hy : y ∈ typ ρ τ)
    (h : y ∈ A.map T) : ∃ x ∈ A, x ∈ typ ρ π ∧ T x = y := by
  simpa only [typF_unit_eq_typ] using e.exists_mem_typF_map_eq (𝒯 := fun _ : Unit => ρ) k hs hA hs' ((typF_unit_eq_typ ρ).ge hy) h
include k hs in
theorem exists_prj : ∃ e : End ℂ V, EqOn π π ⊤ e ∧ (∀ x, e x ∈ typ ρ π) ∧ ∀ x ∈ typ ρ π, e x = x := by
  have c : IsCompl (typ ρ π) (ann ρ π hs k) := ⟨Submodule.disjoint_def.2 fun x => eq_zero_of_mem_typ_of_mem_ann k hs,
    codisjoint_iff.2 (eq_top_iff.2 fun x _ => let ⟨y, a, b, _⟩ := exists_part (ρ := ρ) k hs x
      Submodule.mem_sup.2 ⟨y, a, _, b, by abel⟩)⟩
  let e := (typ ρ π).subtype ∘ₗ LinearMap.ofIsCompl c LinearMap.id 0
  have h1 : ∀ x ∈ typ ρ π, e x = x := fun x hx => congrArg Subtype.val (LinearMap.ofIsCompl_apply_left c ⟨x, hx⟩)
  have h2 : ∀ x ∈ ann ρ π hs k, e x = 0 := fun x hx => congrArg Subtype.val (LinearMap.ofIsCompl_apply_right c ⟨x, hx⟩)
  refine ⟨e, fun g x _ => ?_, fun x => Subtype.property _, h1⟩
  obtain ⟨y, a, b, -⟩ := exists_part (ρ := ρ) k hs x
  rw [show x = y + (x - y) by abel, map_add, map_add, map_add, h1 _ a, h2 _ b, h1 _ (invariant_typ k g _ a),
    h2 _ (ann_inv k hs g _ b), add_zero, add_zero]
end
variable {ρ : IrreducibleUnitaryCuspidal DM}
theorem typ_pull_le_typ (h : IsLeviSubgroupDatum DM lam) (g : Gd lam lam s) : typ (ρ.pull h h g).toCR (σ.comp (cw h h g)) ≤ typ ρ.toCR σ :=
  typ_le_of_forall_mem fun T e y => IsSubgroupEquivariant.apply_mem_typ_of_Eq0 (ρ := ρ.toCR) (π := σ) (T := T) (fun m hm x => by
    have := e _ (cw_mem_G0 h h g.symm hm) x
    have e' : cw h h g (cw h h g.symm m) = m := (weylConjugation_weylConjugation h h h g g.symm m).trans (weylConjugation_one h _ (mul_inv_cancel s) m)
    exact (congrArg (fun a => T (ρ.π a x)) e').symm.trans (this.trans (congrArg (fun a => σ a (T x)) e'))) y
theorem isotypic_normalizedJacquet_ne_bot_of_conj (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ') (g : Gd lam lam s) (hs : ∀ a, ν (s a) = ν a)
    (e : SameOrderOnBlocks ν (μ ∘ s) μ') (h : typ (ρ.pull L.gm L.gm g).toCR (L'.normalisedJacquetModule τ) ≠ ⊥) : typ ρ.toCR (L.normalisedJacquetModule τ) ≠ ⊥ := fun h' => by
  obtain ⟨T, -, hT⟩ := exists_equiv_nJ_comp_cw L L' g hs e τ
  exact h (eq_bot_iff.2 fun x hx => T.injective ((h'.le (typ_pull_le_typ L.gm g (hT.eq0.typ hx))).trans (map_zero _).symm))
theorem typ_nJ_ne_bot_of_OE (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ') (e : SameOrderOnBlocks ν μ μ') (h : typ ρ.toCR (L'.normalisedJacquetModule τ) ≠ ⊥) :
    typ ρ.toCR (L.normalisedJacquetModule τ) ≠ ⊥ := by
  have g : Gd lam lam 1 := fun _ _ => Iff.rfl
  refine isotypic_normalizedJacquet_ne_bot_of_conj L L' g (fun _ => rfl) e fun h' => h (eq_bot_iff.2 ((typ_le_typ_of_eq_top (eq_top_iff.2 fun y _ => ?_)).trans h'.le))
  exact IsSubgroupEquivariant.apply_mem_typ_of_Eq0 (ρ := (ρ.pull L.gm L.gm g).toCR) (π := ρ.π) (T := (LinearMap.id : ρ.V →ₗ[ℂ] ρ.V))
    (fun m _ x => congrArg (fun a => ρ.π a x) (weylConjugation_one L.gm g rfl m)) y
theorem exists_typ_nJ_ne_bot_of_pull (L : IsLeviIdentification D DM j ν lam μ) (g : Gd lam lam s) (hs : ∀ a, ν (s a) = ν a)
    (h : typ (ρ.pull L.gm L.gm g).toCR (L.normalisedJacquetModule τ) ≠ ⊥) : ∃ κ, ∃ L' : IsLeviIdentification D DM j ν lam κ, typ ρ.toCR (L'.normalisedJacquetModule τ) ≠ ⊥ :=
  have L' := L.re (L.blocks_eq_iff_of_orderEquiv g.symm (fun a => by rw [← hs]; simp) (μ' := μ ∘ s.symm) fun _ _ _ => Iff.rfl)
  ⟨_, L', isotypic_normalizedJacquet_ne_bot_of_conj L' L g hs (fun a b _ => by simp) h⟩
theorem cusp_of_typ_eq_top (h : typ ρ.toCR σ = ⊤) : DM.Cusp σ := fun κ a c =>
  top_le_iff.1 (h.ge.trans ((typF_unit_eq_typ _).ge.trans (familyIsotypicPart_le_coinvariantKernel (fun _ : Unit => ρ) a c)))
theorem IsLeviIdentification.exists_typ_nJ_ne_bot_of_subQ (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) (ht : typ ρ.toCR σ = ⊤) [Nontrivial X] (h : SubQ (L.X σ) τ) :
    ∃ κ, ∃ L' : IsLeviIdentification D DM j ν lam κ, typ ρ.toCR (L'.normalisedJacquetModule τ) ≠ ⊥ := by
  obtain ⟨Y, _, _, τ', hi, q⟩ := exists_irreducible_subquotient τ
  have sX := smooth_leviInducedRepresentation (j := j) (σ := nS DM ν μ σ) (D.U μ)
  obtain ⟨μ', L', e⟩ := L.exists_coinvariantKernel_ne_top_of_subquotient hs (cusp_of_typ_eq_top ht) hi (h.trans q)
  have := (L'.subquotient_normalizedJacquet sX (h.trans q)).typF_eq_top_of_subQ L.gm.ok (L'.smooth_nJ sX) (L.typF_nJ_eq_top L' hs (cusp_of_typ_eq_top ht)
    (𝒯 := fun s : {s // Gd lam lam s ∧ ∀ a, ν (s a) = ν a} => (ρ.pull L.gm L.gm s.2.1).toCR) fun s g h =>
      top_le_iff.1 (ht.ge.trans ((typ_le_typ_pull ρ L.gm L.gm g).trans (typ_le_typF (𝒯 := fun s : {s // Gd lam lam s ∧
        ∀ a, ν (s a) = ν a} => (ρ.pull L.gm L.gm s.2.1).toCR) ⟨s, g, h⟩))))
  obtain ⟨s, hs'⟩ : ∃ s : {s // Gd lam lam s ∧ ∀ a, ν (s a) = ν a}, typ (ρ.pull L.gm L.gm s.2.1).toCR (L'.normalisedJacquetModule τ') ≠ ⊥ := by
    by_contra! h0
    have := Submodule.Quotient.nontrivial_iff.2 e
    exact top_ne_bot (‹typF _ _ = ⊤›.symm.trans (iSup_eq_bot.2 h0))
  obtain ⟨κ, L2, h2⟩ := exists_typ_nJ_ne_bot_of_pull L' s.2.1 s.2.2 hs'
  exact ⟨κ, L2, fun e => h2 ((L2.subquotient_normalizedJacquet (h.smooth sX) q).typ_eq_bot_of_subQ L.gm.ok (L2.smooth_nJ (h.smooth sX)) e)⟩
def Rig (h : IsLeviSubgroupDatum DM lam) (ν : Fin n → ℤ) (ρ : IrreducibleUnitaryCuspidal DM) : Prop := ∀ s (g : Gd lam lam s), (∀ a, ν (s a) = ν a) →
  (∀ a, lam (s a) = lam a) ∨ typ ρ.toCR (ρ.pull h h g).π = ⊥
theorem IsLeviIdentification.piece (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ') (r : Rig L.gm ν ρ) (hs : Smooth σ) (hi : Irred σ)
    (ht : typ ρ.toCR σ = ⊤) (o : D.U μ' ≤ D.P μ ∨ D.U μ' = D.U (-μ)) : ∃ S, EqOn (L'.normalisedJacquetModule (L.X σ)) σ ⊤ S ∧ S ≠ 0 ∧
      ∀ x ∈ typ ρ.toCR (L'.normalisedJacquetModule (L.X σ)), S x = 0 → x = 0 := by
  obtain ⟨N, A, s, a0, aN, mono, hA, -, h1, h2, ⟨i0, e0⟩, H⟩ := L.exists_jacquet_filtration_leviInduced L' hs (cusp_of_typ_eq_top ht)
  have sm := L'.smooth_nJ (smooth_leviInducedRepresentation (j := j) (σ := nS DM ν μ σ) (D.U μ))
  have step : ∀ i : Fin N, i ≠ i0 → ∀ x ∈ typ ρ.toCR (L'.normalisedJacquetModule (L.X σ)), x ∈ A (i + 1) → x ∈ A i := fun i ne x hx h => by
    rcases H i with ⟨-, h' | ⟨h', -⟩⟩ | ⟨g, S, e, k, -⟩
    · exact h' h
    · exact absurd rfl h'
    rcases r _ g (h1 i) with c | c
    · exact absurd (h2 i i0 fun a => by rw [e0]; exact ((L.e _ _).1 (c a)).2) ne
    · have sm' := smooth_comp hs _ (continuous_weylConjugation L.gm L.gm g)
      exact (k x h).1 (eq_zero_of_mem_typ_of_mem_ann L.gm.ok sm' ((e.sub (hA _)).eq0.typ (mem_typ_sub L.gm.ok sm (hA _) (x := ⟨x, h⟩) hx))
        (typ_le_ann_of_eq_bot L.gm.ok sm' c (typ_le_typ_pull ρ L.gm L.gm g (ht.ge trivial))))
  have low : ∀ x ∈ typ ρ.toCR (L'.normalisedJacquetModule (L.X σ)), x ∈ A i0 → x = 0 := fun x hx =>
    ind_fin (N := i0) (p := fun k => x ∈ A k → x = 0) (by simp [a0]) fun k ih h =>
      ih (step ⟨k, k.2.trans i0.2⟩ (fun e => k.2.ne (congrArg Fin.val e)) x hx h)
  have up : ∀ x ∈ typ ρ.toCR (L'.normalisedJacquetModule (L.X σ)), x ∈ A (i0 + 1) := fun x hx =>
    ind_fin (N := N) (p := fun k => (i0 : ℕ) < k → x ∈ A k → x ∈ A (i0 + 1)) (by simp) (fun k ih h h' => by
      by_cases e : k = i0
      · exact e ▸ h'
      · exact ih (by have := Fin.val_ne_of_ne e; omega) (step k e x hx h')) i0.2 (by simp [aN])
  rcases H i0 with ⟨h, -⟩ | ⟨g, S, e, k, -, ne⟩
  · exact absurd (e0 ▸ fun _ _ => Iff.rfl) h
  have e' : EqOn (L'.normalisedJacquetModule (L.X σ)) σ (A (i0 + 1)) S := fun m x hx => by
    rw [e m x hx, MonoidHom.comp_apply, weylConjugation_one L.gm g e0]
  obtain ⟨P, p1, p2, p3⟩ := exists_prj (ρ := ρ.toCR) L.gm.ok sm
  refine ⟨S ∘ₗ P, fun m x _ => by simp [p1 m x trivial, e' m _ (up _ (p2 x))], fun h => ?_,
    fun x hx h => low x hx ((k x (up x hx)).1 (by simpa [p3 x hx] using h))⟩
  obtain ⟨x, hx, x0⟩ := ne (by simpa [e0] using o) hi.1
  obtain ⟨y, -, a, b⟩ := e'.exists_mem_typ_map_eq (ρ := ρ.toCR) L.gm.ok sm (hA _) hs (ht.ge trivial) ⟨x, hx, rfl⟩
  exact x0 (by rw [← b, ← p3 y a]; exact LinearMap.congr_fun h y)
theorem IsLeviIdentification.sub_ne (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) (ht : typ ρ.toCR σ = ⊤) (sπ : Smooth π) {B : V →ₗ[ℂ] _}
    (hB : EqOn π (L.X σ) ⊤ B) (h0 : B ≠ 0) : typ ρ.toCR (L.normalisedJacquetModule π) ≠ ⊥ := fun e => h0 (LinearMap.ext fun f => by
  let T := (cv π (D.U μ)).liftQ (LinearMap.proj 1 ∘ₗ (leviInductionSpace j (D.U μ) (nS DM ν μ σ)).subtype ∘ₗ B)
    (coinvariantsKer_le₂ fun u hu f => by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply, hB u f trivial]
      exact (congrArg (B f).1 (by simp)).trans (((B f).2.2 1 u hu 1).trans (by simp)))
  have hT : ∀ x, T (Submodule.Quotient.mk x) = (B x).1 1 := fun _ => rfl
  have eT : EqOn (L.normalisedJacquetModule π) σ ⊤ T := fun m x _ => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have := (B f).2.2 m 1 (one_mem _) 1
    rw [L.nJ_quotient_mk, map_smul, hT, hT, hB _ f trivial]
    show _ • (B f).1 (1 * j m) = _
    rw [one_mul, ← mul_one (j m), ← mul_one (j m * 1), this]; simp [smul_smul]
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨y, -, a, b⟩ := eT.exists_mem_typ_map_eq (ρ := ρ.toCR) L.gm.ok (L.smooth_nJ sπ) inv_top hs
    (ht.ge trivial) ⟨Submodule.Quotient.mk (π g f), trivial, rfl⟩
  rw [show y = 0 from e.le a, map_zero, hT, hB g f trivial] at b
  exact (congrArg (B f).1 (one_mul g)).symm.trans b.symm)
theorem subquotient_of_le_range {T : V →ₗ[ℂ] X} (e : EqOn π τ ⊤ T) {B} (hB : Inv τ B) (h : B ≤ Submodule.map T ⊤) : SubQ π (sub τ B hB) := by
  obtain ⟨r, hr⟩ := B.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have h' : ∀ y (hy : y ∈ B), r y = ⟨y, hy⟩ := fun y hy => LinearMap.congr_fun hr ⟨y, hy⟩
  refine ⟨B.comap T, r ∘ₗ T, e.comap hB, eq_top_iff.2 fun y _ => ?_, fun g y hy => ?_⟩
  · obtain ⟨w, -, hw⟩ := h y.2
    exact ⟨w, by simp [hw], by simp [hw, h']⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, e g y trivial, h' _ hy, h' _ (hB g _ hy)]; rfl
theorem exists_invariant_subquotient_sub_and_quotient (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ') (hi : Irred σ) (sX : Smooth π) (sX' : Smooth τ)
    {η1 η2} (e1 : EqOn τ π ⊤ η1) (e2 : EqOn π τ ⊤ η2) (b2 : η2 ≠ 0)
    (a3 : ∀ x, η1 x = 0 → Submodule.Quotient.mk x ∈ typ ρ.toCR (L.normalisedJacquetModule τ) → x ∈ cv τ (D.U μ))
    {S3} (c1 : EqOn (L'.normalisedJacquetModule τ) σ ⊤ S3) (c3 : ∀ x ∈ typ ρ.toCR (L'.normalisedJacquetModule τ), S3 x = 0 → x = 0)
    (sn : ∀ B (hB : Inv τ B), B ≠ ⊥ → typ ρ.toCR (L'.normalisedJacquetModule (sub τ B hB)) ≠ ⊥)
    (Z : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (a : Representation ℂ G Y), Nontrivial Y → SubQ τ a →
      typ ρ.toCR (L.normalisedJacquetModule a) ≠ ⊥ ∨ typ ρ.toCR (L'.normalisedJacquetModule a) ≠ ⊥) :
    ∃ (K : Submodule ℂ X) (hK : Inv τ K), SubQ π (sub _ K hK) ∧ SubQ π (quo _ K hK) := by
  have hK := ker_inv e1
  have hI := e2.map inv_top le_rfl
  have k1 : typ ρ.toCR (L.normalisedJacquetModule (sub _ _ hK)) = ⊥ := eq_bot_iff.2 fun y hy => by
    refine (injective_iff_map_eq_zero _).1 (jm_injective (D.exh (L.gt.all μ)) sX' (eqOn_val hK) (Submodule.subtype_injective _)) y ?_
    have := (L.jacquetMap_equivariant (eqOn_val hK)).eq0.typ hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).2 (a3 _ x.2 this)
  have k2 : typ ρ.toCR (L'.normalisedJacquetModule (quo _ _ hI)) = ⊥ := eq_bot_iff.2 fun y hy => by
    obtain ⟨x, -, h1, rfl⟩ := (L'.jacquetMap_equivariant (eqOn_mkQ hI)).exists_mem_typ_map_eq L.gm.ok (L'.smooth_nJ sX') inv_top
      (L'.smooth_nJ (smooth_quo sX' hI)) hy (let ⟨x, e⟩ := jm_surjective _ (Submodule.mkQ_surjective _) y; ⟨x, trivial, e⟩)
    have eI := L'.jacquetMap_equivariant (eqOn_val hI)
    have hB := eI.map (invariant_typ (ρ := ρ.toCR) L.gm.ok) le_top
    have nz : (typ ρ.toCR (L'.normalisedJacquetModule (sub _ _ hI))).map (jm (D.U μ') (eqOn_val hI)) ≠ ⊥ := fun e => sn _ hI (fun e => b2
      (LinearMap.ext fun x => e.le ⟨x, trivial, rfl⟩)) (Submodule.map_injective_of_injective
        (jm_injective (D.exh (L.gt.all μ')) sX' (eqOn_val hI) (Submodule.subtype_injective _)) (by rw [e, Submodule.map_bot]))
    have le : (typ ρ.toCR (L'.normalisedJacquetModule (sub _ _ hI))).map (jm (D.U μ') (eqOn_val hI)) ≤ typ ρ.toCR (L'.normalisedJacquetModule τ) := by
      rintro _ ⟨z, hz, rfl⟩; exact eI.eq0.typ hz
    obtain ⟨w, hw, e⟩ := ((hi.2 _ (c1.map hB le_top)).resolve_left fun e => nz (eq_bot_iff.2 fun z hz =>
      c3 z (le hz) (e.le ⟨z, hz, rfl⟩))).ge (Submodule.mem_top (x := S3 x))
    rw [← sub_eq_zero.1 (c3 _ (sub_mem (le hw) h1) (by rw [map_sub, e, sub_self]))]
    obtain ⟨z, -, rfl⟩ := hw
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [jm_quotient_mk, jm_quotient_mk, show Submodule.mkQ _ (Submodule.subtype _ z) = 0 from (Submodule.Quotient.mk_eq_zero _).2 z.2]; simp
  have eθ : EqOn (sub _ _ hK) (quo _ _ hI) ⊤ (Submodule.mkQ _ ∘ₗ Submodule.subtype _) := fun _ _ _ => rfl
  have hC := eθ.map inv_top le_rfl
  refine ⟨_, hK, subquotient_of_le_range e2 hK fun x hx => by_contra fun h => ?_, IsSubquotientOfQuotient.subquotient_of_ker_le (K := LinearMap.ker η1)
    ⟨⊤, _, inv_top, by simp, eqOn_mkQ hK, fun x _ h => (Submodule.Quotient.mk_eq_zero _).2 h⟩ e1 fun _ h => h⟩
  rcases Z _ (sub _ _ hC) (Submodule.nontrivial_iff_ne_bot.2 fun e => h ((Submodule.Quotient.mk_eq_zero _).1
    (e.le ⟨⟨x, hx⟩, trivial, rfl⟩))) ((subquotient_quotient hI).trans (subquotient_subrepresentation hC)) with e | e
  · exact e ((L.subquotient_normalizedJacquet (smooth_sub sX' hK) (subquotient_of_le_range eθ hC le_rfl)).typ_eq_bot_of_subQ L.gm.ok (L.smooth_nJ (smooth_sub sX' hK)) k1)
  · exact e ((L'.subquotient_normalizedJacquet (smooth_quo sX' hI) (subquotient_subrepresentation hC)).typ_eq_bot_of_subQ L.gm.ok (L'.smooth_nJ (smooth_quo sX' hI)) k2)
theorem IsLeviIdentification.rank_one (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ') (r : Rig L.gm ν ρ) (o : D.U μ' = D.U (-μ))
    (o' : D.U μ = D.U (-μ')) (two : ∀ κ, IsLeviIdentification D DM j ν lam κ → SameOrderOnBlocks ν μ κ ∨ SameOrderOnBlocks ν μ' κ) (hs : Smooth σ) (hi : Irred σ)
    (ht : typ ρ.toCR σ = ⊤) : ∃ (K : Submodule ℂ _) (hK : Inv (L'.X σ) K), SubQ (L.X σ) (sub _ K hK) ∧
      SubQ (L.X σ) (quo _ K hK) := by
  have sX := smooth_leviInducedRepresentation (j := j) (σ := nS DM ν μ σ) (D.U μ)
  have sX' := smooth_leviInducedRepresentation (j := j) (σ := nS DM ν μ' σ) (D.U μ')
  obtain ⟨S1, a1, -, a3⟩ := L'.piece L r hs hi ht (.inr o')
  obtain ⟨S2, b1, b2, -⟩ := L.piece L' r hs hi ht (.inr o)
  obtain ⟨S3, c1, -, c3⟩ := L'.piece L' r hs hi ht (.inl (D.U_le _))
  refine exists_invariant_subquotient_sub_and_quotient L L' hi sX sX' (equivariant_leviFrobeniusMap sX' (L.qm a1)) (equivariant_leviFrobeniusMap sX (L'.qm b1)) (fun e => b2 (LinearMap.ext fun x => ?_))
    (fun x h h' => (Submodule.Quotient.mk_eq_zero _).1 (a3 _ h' (by simpa using (leviFrobeniusMap_eq_zero_iff sX' _).1 h 1))) c1 c3
    (fun B hB h => L'.sub_ne hs ht (smooth_sub sX' hB) (eqOn_val hB) fun e => h (eq_bot_iff.2 fun x hx =>
      LinearMap.congr_fun e ⟨x, hx⟩)) fun Y _ _ a _ q => ?_
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simpa using (leviFrobeniusMap_eq_zero_iff sX (L'.qm b1)).1 (LinearMap.congr_fun e x) 1
  · obtain ⟨κ, L2, h2⟩ := L'.exists_typ_nJ_ne_bot_of_subQ hs ht q
    exact (two κ L2).imp (fun e => typ_nJ_ne_bot_of_OE L L2 e h2) fun e => typ_nJ_ne_bot_of_OE L' L2 e h2
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {DH : JD v (Fin n) H} {i : H →* G} {k : M →* H}
  {μ μ' ν ν' lam κ : Fin n → ℤ} {m : ℕ} {s : Equiv.Perm (Fin n)}
  {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  {π : Representation ℂ G V} {τ : Representation ℂ G X} {σ : Representation ℂ M W}
section stage
variable (LG : IsLeviIdentification D DH i 0 ν ν') (e : ∀ m, i (k m) = j m) (h : ∀ a b, ν' a < ν' b → μ a < μ b)
include LG e h
theorem st1 : ∃ T, EqOn (W := leviInductionSpace i (D.U ν') (leviInducedRepresentation k (DH.U μ) σ)) (leviInducedRepresentation j (D.U μ) σ) (leviInducedRepresentation i (D.U ν') (leviInducedRepresentation k (DH.U μ) σ)) ⊤ T ∧ Function.Injective T := by
  have le : D.U ν' ≤ D.U μ := fun u hu => mem_unipotentRadicalGL.2 fun a b c => mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun x => by
    have := h _ _ x; omega)
  let q : leviInductionSpace j (D.U μ) σ →ₗ[ℂ] leviInductionSpace k (DH.U μ) σ :=
    ⟨⟨fun f => ⟨fun l => f.1 (i l), smooth_of_eventually_rightTranslate_eq ((LG.cont.tendsto' 1 1 (map_one i)).eventually
      (f.2.1.mem_nhds (show rt 1 f.1 = f.1 by ext; simp)) |>.mono fun x hx => funext fun l => by
        simpa using congrFun hx (i l)), fun m u hu l => by
      simpa only [map_mul, e] using f.2.2 m _ (LG.U.2 hu) (i l)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hq : IsLeviUnipotentMap (leviInducedRepresentation j (D.U μ) σ) i (D.U ν') (leviInducedRepresentation k (DH.U μ) σ) q :=
    ⟨fun l f => Subtype.ext (funext fun x => congrArg f.1 (map_mul i x l).symm), fun u hu f => Subtype.ext (funext fun l => by
      have := f.2.2 1 _ (le (D.conj_mem_unipotentRadical₂ ν' _ (D.L_le _ (LG.mem l)) u hu)) (i l)
      exact (congrArg f.1 (by simp)).trans (this.trans (by simp; rfl)))⟩
  exact ⟨_, equivariant_leviFrobeniusMap (smooth_leviInducedRepresentation _) hq, (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun g => by
    exact (congrArg f.1 (by simp)).trans (congrFun (congrArg Subtype.val ((leviFrobeniusMap_eq_zero_iff _ hq).1 hf g)) 1))⟩
theorem st2 : ∃ T, EqOn (V := leviInductionSpace i (D.U ν') (leviInducedRepresentation k (DH.U μ) σ)) (leviInducedRepresentation i (D.U ν') (leviInducedRepresentation k (DH.U μ) σ)) (leviInducedRepresentation j (D.U μ) σ) ⊤ T ∧ Function.Injective T := by
  have le : D.U ν' ≤ D.U μ := fun u hu => mem_unipotentRadicalGL.2 fun a b c => mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun x => by
    have := h _ _ x; omega)
  let q : leviInductionSpace i (D.U ν') (leviInducedRepresentation k (DH.U μ) σ) →ₗ[ℂ] W := ⟨⟨fun f => (f.1 1).1 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have ev : ∀ (f : leviInductionSpace i (D.U ν') (leviInducedRepresentation k (DH.U μ) σ)) l, ∀ u ∈ D.U ν', ∀ g, (f.1 (i l * u * g)).1 1 = (f.1 g).1 l :=
    fun f l u hu g => by rw [f.2.2 l u hu]; exact congrArg (f.1 g).1 (one_mul l)
  have hq : IsLeviUnipotentMap (V := leviInductionSpace i (D.U ν') (leviInducedRepresentation k (DH.U μ) σ)) (leviInducedRepresentation i (D.U ν') (leviInducedRepresentation k (DH.U μ) σ)) j (D.U μ) σ q := ⟨fun m f => by
    have h1 := ev f (k m) 1 (one_mem _) 1
    have h2 := (f.1 1).2.2 m 1 (one_mem _) 1
    simp only [mul_one, e] at h1 h2
    exact (congrArg (fun x => (f.1 x).1 1) (one_mul _)).trans (h1.trans h2), fun u hu f => by
    obtain ⟨l, u', h1, rfl⟩ := LG.dec (p := u) fun a b c => D.U_le _ hu a b (h a b c)
    have h2 := (f.1 1).2.2 1 l (LG.U.1 ((D.U μ).mul_mem_cancel_right (le h1) |>.1 hu)) 1
    simp only [mul_one, map_one, one_mul, End.one_apply] at h2
    exact (congrArg (fun x => (f.1 x).1 1) (by simp)).trans ((ev f l u' h1 1).trans h2)⟩
  exact ⟨_, equivariant_leviFrobeniusMap (smooth_leviInducedRepresentation _) hq, (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun g =>
    Subtype.ext (funext fun l => (ev f l 1 (one_mem _) g).symm.trans
      ((congrArg (fun x => (f.1 x).1 1) (by simp)).trans ((leviFrobeniusMap_eq_zero_iff _ hq).1 hf (i l * g)))))⟩
end stage
theorem apply_eq_of_OE_comp (hs : ∀ a, ν (s a) = ν a) (e : SameOrderOnBlocks ν μ (μ ∘ s)) (a) : μ (s a) = μ a := by
  have H : ∀ μ : Fin n → ℤ, SameOrderOnBlocks ν μ (μ ∘ s) → ∀ a, ¬ μ a < μ (s a) := fun μ e a h => by
    have : ∀ k : ℕ, μ ((s ^ k) a) < μ (s ((s ^ k) a)) ∧ μ a ≤ μ ((s ^ k) a) := fun k => by
      induction k with
      | zero => simpa using h
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ⟨not_le.1 fun c => not_le.2 ih.1 ((e _ _ (hs _)).2 c), ih.2.trans ih.1.le⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos s).ne'
    have := (this k).2.trans_lt (this k).1
    rw [← Equiv.Perm.mul_apply, ← pow_succ', ← Nat.succ_eq_add_one, ← hk, pow_orderOf_eq_one] at this
    exact lt_irrefl _ this
  have := H μ e a
  have := H (-μ) (fun a b r => by simpa using e b a r.symm) a
  simp only [Pi.neg_apply] at this; omega
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {ρ : IrreducibleUnitaryCuspidal DM}
theorem IsLeviIdentification.ind_two (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth σ) {K} (hK : Inv σ K) (hi : Irred τ)
    (h : SubQ (leviInducedRepresentation j (D.U μ) σ) τ) :
    SubQ (leviInducedRepresentation j (D.U μ) (sub σ K hK)) τ ∨ SubQ (leviInducedRepresentation j (D.U μ) (quo σ K hK)) τ := by
  obtain ⟨A, T, a, b, c⟩ := h
  have e := cmp_eq (j := j) (D.U μ) (eqOn_mkQ hK)
  have e' := cmp_eq (j := j) (D.U μ) (eqOn_val hK)
  have i : Inv _ (A ⊓ LinearMap.ker (cmp (D.U μ) (eqOn_mkQ hK))) := fun g x hx => ⟨a g x hx.1, ker_inv e g x hx.2⟩
  rcases hi.2 _ (c.map i inf_le_left) with h | h
  · exact .inr (IsSubquotientOfQuotient.subquotient_of_ker_le ⟨A, T, a, b, c, fun x hx h' => h.le ⟨x, ⟨hx, h'⟩, rfl⟩⟩ e fun _ h => h)
  refine .inl ⟨_, T ∘ₗ cmp (D.U μ) (eqOn_val hK), e'.comap a, eq_top_iff.2 fun y _ => ?_,
    fun g x hx => (congrArg T (e' g x trivial)).trans (c g _ hx)⟩
  obtain ⟨f, hf, rfl⟩ := h.ge (Submodule.mem_top (x := y))
  have m : ∀ g, f.1 g ∈ K := fun g => (Submodule.Quotient.mk_eq_zero _).1 (congrFun (congrArg Subtype.val hf.2) g)
  exact ⟨⟨fun g => ⟨f.1 g, m g⟩, smooth_of_eventually_rightTranslate_eq (mem_of_superset (f.2.1.mem_nhds (show rt 1 f.1 = f.1 by ext; simp))
    fun x hx => funext fun g => Subtype.ext (congrFun hx g)), fun x u hu g => Subtype.ext (f.2.2 x u hu g)⟩, hf.1, rfl⟩
theorem IsLeviIdentification.ind_rank (L : IsLeviIdentification D DM j ν lam μ) {σ' : Representation ℂ M V} (hs : Smooth σ) (hs' : Smooth σ') {K} (hK : Inv σ K)
    (q1 : SubQ σ' (sub σ K hK)) (q2 : SubQ σ' (quo σ K hK)) (hi : Irred τ) (h : SubQ (leviInducedRepresentation j (D.U μ) σ) τ) :
    SubQ (leviInducedRepresentation j (D.U μ) σ') τ :=
  (L.ind_two hs hK hi h).elim (L.subquotient_leviInducedRepresentation hs' q1).trans (L.subquotient_leviInducedRepresentation hs' q2).trans
def TT (L : IsLeviIdentification D DM j ν lam μ) (ρ : IrreducibleUnitaryCuspidal DM) (τ : Representation ℂ G X) : Prop := ∃ (W : Type) (_ : AddCommGroup W)
  (_ : Module ℂ W) (σ : Representation ℂ M W), Smooth σ ∧ Irred σ ∧ typ ρ.toCR σ = ⊤ ∧ SubQ (L.X σ) τ
theorem IsLeviIdentification.tt (L : IsLeviIdentification D DM j ν lam μ) (hs : Smooth τ) (hi : Irred τ) (h : typ ρ.toCR (L.normalisedJacquetModule τ) ≠ ⊥) : TT L ρ τ := by
  have sm := L.smooth_nJ hs
  have hA := ann_inv (ρ := ρ.toCR) L.gm.ok sm
  have : Nontrivial (_ ⧸ ann ρ.toCR (L.normalisedJacquetModule τ) sm L.gm.ok) := Submodule.Quotient.nontrivial_iff.2 fun e =>
    h (eq_bot_iff.2 fun x hx => eq_zero_of_mem_typ_of_mem_ann L.gm.ok sm hx (e.ge trivial))
  obtain ⟨S, hS⟩ := L.fg_nJ_of_fg hs (irr_fg hi)
  classical
  obtain ⟨B, hB, h1⟩ := exists_max (π := quo _ _ hA) ⟨S.image (Submodule.mkQ _), by
    rw [Finset.coe_image, ← (eqOn_mkQ hA).gen, hS]; simp⟩
  have e : EqOn (L.normalisedJacquetModule τ) (quo _ B hB) ⊤ (B.mkQ ∘ₗ Submodule.mkQ _) := fun _ _ _ => rfl
  have su := (B.mkQ_surjective.comp (Submodule.mkQ_surjective _))
  refine ⟨_, _, _, _, smooth_quo (smooth_quo sm hA) hB, h1, eq_top_iff.2 fun y _ => ?_,
    (equivariant_leviFrobeniusMap hs (L.qm e)).subquotient_of_injective ((equivariant_leviFrobeniusMap hs (L.qm e)).inj hi fun z => ?_)⟩
  · obtain ⟨x, rfl⟩ := su y
    obtain ⟨z, a, b, -⟩ := exists_part (ρ := ρ.toCR) L.gm.ok sm x
    rw [Function.comp, show Submodule.mkQ _ x = Submodule.mkQ _ z from (Submodule.Quotient.eq _).2 b]
    exact e.eq0.typ a
  · have := h1.1
    obtain ⟨y, hy⟩ := exists_ne (0 : _ ⧸ B)
    obtain ⟨x, rfl⟩ := su y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact hy (by simpa using (leviFrobeniusMap_eq_zero_iff hs (L.qm e)).1 (LinearMap.congr_fun z x) 1)
theorem TT.cw (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ') (g : Gd lam lam s) (hs : ∀ a, ν (s a) = ν a)
    (e : SameOrderOnBlocks ν (μ' ∘ s) μ) (t : typ ρ.toCR (ρ.pull L.gm L.gm g).π = ⊤) (h : TT L' ρ τ) : TT L ρ τ := by
  obtain ⟨W, _, _, σ, a, b, c, d⟩ := h
  obtain ⟨T, h1, h2⟩ := exists_injective_leviInduced_weylConjugation (σ := σ) L' L g hs e
  exact ⟨W, _, _, σ.comp (Jac.cw L.gm L.gm g), smooth_comp a _ (continuous_weylConjugation _ _ g), (irr_comp (cw_surjective _ _ g)).2 b,
    top_le_iff.1 (c.ge.trans ((typ_le_typ_pull ρ L.gm L.gm g).trans (typ_le_typ_of_eq_top t))), (h1.subquotient_of_injective h2).trans d⟩
theorem TT.oe (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ') (e : SameOrderOnBlocks ν μ' μ) (h : TT L' ρ τ) : TT L ρ τ :=
  have g : Gd lam lam 1 := fun _ _ => Iff.rfl
  h.cw L L' g (fun _ => rfl) e (eq_top_iff.2 fun y _ => IsSubgroupEquivariant.apply_mem_typ_of_Eq0 (ρ := ρ.toCR) (π := (ρ.pull L.gm L.gm g).π)
    (T := (LinearMap.id : ρ.V →ₗ[ℂ] ρ.V)) (fun m _ x => congrArg (fun a => ρ.π a x) (weylConjugation_one L.gm g rfl m).symm) y)
theorem nS_nS_eq_nS (h : ∀ a b, ν' a < ν' b → μ a < μ b) (e : ∀ a b, ν a = ν b ↔ ν' a = ν' b) :
    nS DM ν μ (nS DM 0 ν' σ) = nS DM 0 μ σ := by
  have : ∀ x, SS' 0 μ 0 x = SS' ν μ 0 x + SS' 0 ν' 0 x := fun x => by
    simp only [SS', ← Finset.sum_add_distrib, Pi.zero_apply, le_refl, e, true_and, and_true]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have := h a b; have := h b a
    split_ifs <;> omega
  have h2 : ∀ m, leviHalfSumRealCharacter DM 0 μ m = leviHalfSumRealCharacter DM ν μ m * leviHalfSumRealCharacter DM 0 ν' m := fun m => by
    simp only [leviHalfSumRealCharacter, rch, MonoidHom.coe_mk, OneHom.coe_mk, this, ← Real.rpow_add (residueCard_pos₃ v)]; congr 1; push_cast; ring
  ext m x; simp [smul_smul, leviModulus_eq_leviHalfSumRealCharacter, h2, mul_comm]
theorem TT.swap (L : IsLeviIdentification D DM j 0 lam μ) (L' : IsLeviIdentification D DM j 0 lam μ') (h : ∀ a b, ν' a < ν' b → μ a < μ b)
    (h' : ∀ a b, ν' a < ν' b → μ' a < μ' b) (o : SameOrderOnBlocks ν' μ' (-μ))
    (two : ∀ κ : Fin n → ℤ, (∀ a b, lam a = lam b ↔ ν' a = ν' b ∧ κ a = κ b) → SameOrderOnBlocks ν' μ κ ∨ SameOrderOnBlocks ν' μ' κ)
    (hi : Irred τ) (t : TT L' ρ τ) : TT L ρ τ := by
  have fine : ∀ a b, lam a = lam b → ν' a = ν' b := fun a b e => by
    have := ((L.e a b).1 e).2; have := h a b; have := h b a; omega
  have LG : IsLeviIdentification D (D.levi ν' (L.gt.all _)) (D.L ν').subtype 0 ν' ν' :=
    ⟨L.gt, L.gt.levi ν' (by simp), fun _ => rfl, by simp⟩
  have := locallyCompactSpace_closed_subgroup (D.L_closed ν')
  let k : M →* D.L ν' := j.codRestrict _ fun m => mem_weightLeviGL.2 fun a b c =>
    L.φ m ▸ DM.blk m a b fun r => c (fine a b ((L.gm.r a b).1 r))
  have lv : ∀ μ, IsLeviIdentification D DM j 0 lam μ → IsLeviIdentification (D.levi ν' (L.gt.all _)) DM k ν' lam μ := fun μ L =>
    ⟨LG.gm, L.gm, L.φ, fun a b => ⟨fun e => ⟨fine a b e, ((L.e a b).1 e).2⟩, fun e => (L.e a b).2 ⟨rfl, e.2⟩⟩⟩
  by_cases r : Rig L.gm ν' ρ
  · obtain ⟨W, _, _, σ, a, b, c, d⟩ := t
    have a' := smooth_nS (DM := DM) (ν := 0) (μ := ν') a
    obtain ⟨K, hK, q1, q2⟩ := (lv μ L).rank_one (lv μ' L') r (LG.gm.unipotentRadical_eq_of_orderEquiv o) (LG.gm.unipotentRadical_eq_of_orderEquiv fun a b e => by
      simpa using (o b a e.symm).symm) (fun κ L2 => two κ L2.e) a' (irr_tw b) (top_le_iff.1 (c.ge.trans fun x hx =>
        IsSubgroupEquivariant.typ (T := LinearMap.id) (fun m hm y => by simp [dl_eq_one_of_mem_G0 hm]) hx))
    obtain ⟨T1, e1, i1⟩ := st1 (σ := nS DM ν' μ' (nS DM 0 ν' σ)) (k := k) (j := j) LG (fun _ => rfl) h'
    obtain ⟨T2, e2, i2⟩ := st2 (σ := nS DM ν' μ (nS DM 0 ν' σ)) (k := k) (j := j) LG (fun _ => rfl) h
    refine ⟨W, _, _, σ, a, b, c, ?_⟩
    rw [IsLeviIdentification.X, ← nS_nS_eq_nS (ν := ν') h (by simp)]
    rw [IsLeviIdentification.X, ← nS_nS_eq_nS (ν := ν') h' (by simp)] at d
    exact (e2.subquotient_of_injective i2).trans (LG.ind_rank (smooth_leviInducedRepresentation _) (smooth_leviInducedRepresentation _) hK q1 q2 hi ((e1.subquotient_of_injective i1).trans d))
  · simp only [Rig, not_forall, not_or] at r
    obtain ⟨s, g, hs, ⟨a₀, n1⟩, n2⟩ := r
    refine t.cw L L' g (fun _ => rfl) ?_ (((ρ.pull L.gm L.gm g).irr.2 _ (invariant_typ L.gm.ok)).resolve_left n2)
    rcases two (μ' ∘ s) (fun a b => by rw [← g, (lv μ' L').e, hs, hs]; rfl) with e | e
    · intro a b _
      rcases lt_trichotomy (ν' a) (ν' b) with c | c | c
      · exact iff_of_true (h' _ _ (by rwa [hs, hs])).le (h _ _ c).le
      · exact (e a b c).symm
      · exact iff_of_false (h' _ _ (by rwa [hs, hs])).not_ge (h _ _ c).not_ge
    · exact absurd ((L'.e (s a₀) a₀).2 ⟨rfl, apply_eq_of_OE_comp hs e a₀⟩) n1
theorem TT.all (L : IsLeviIdentification D DM j 0 lam μ) (L' : IsLeviIdentification D DM j 0 lam μ') {r : ℕ} {blk : Fin n → Fin r} (su : Function.Surjective blk)
    (hb : ∀ a b, lam a = lam b ↔ blk a = blk b) (hi : Irred τ) (t : TT L' ρ τ) : TT L ρ τ := by
  have lv : ∀ t : Equiv.Perm (Fin r), IsLeviIdentification D DM j 0 lam fun a => t (blk a) := fun t =>
    L.re fun a b => by simp [hb, Fin.val_inj]
  have ex : ∀ μ, IsLeviIdentification D DM j 0 lam μ → ∃ t : Equiv.Perm (Fin r), SameOrderOnBlocks 0 μ fun a => t (blk a) := fun μ L => by
    choose c hc using su
    have e : ∀ a, μ (c (blk a)) = μ a := fun a => ((L.e _ _).1 ((hb _ _).2 (hc _))).2
    have inj : Function.Injective (μ ∘ c) := fun x y e => by rw [← hc x, ← hc y, ← hb]; exact (L.e _ _).2 ⟨rfl, e⟩
    have sm := (Tuple.monotone_sort (μ ∘ c)).strictMono_of_injective (inj.comp (Equiv.injective _))
    refine ⟨(Tuple.sort (μ ∘ c)).symm, fun a b _ => ?_⟩
    have := sm.le_iff_le (a := (Tuple.sort (μ ∘ c)).symm (blk a)) (b := (Tuple.sort (μ ∘ c)).symm (blk b))
    simpa [e] using this
  have step : ∀ u t : Equiv.Perm (Fin r), TT (lv (u * t)) ρ τ → TT (lv t) ρ τ := fun u => by
    cases r with
    | zero => intro t h; rwa [Subsingleton.elim (u * t) t] at h
    | succ r =>
    have hu : u ∈ Submonoid.closure (Set.range fun i : Fin r => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hu using Submonoid.closure_induction with
    | one => intro t h; rwa [one_mul] at h
    | mul x y _ _ a b => intro t h; rw [mul_assoc] at h; exact b t (a _ h)
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro t
      have sw : ∀ a, (((Equiv.swap i.castSucc i.succ * t) (blk a) : Fin _) : ℤ) = if (t (blk a) : ℤ) = i then (i : ℤ) + 1
          else if (t (blk a) : ℤ) = i + 1 then (i : ℤ) else t (blk a) := fun a => by
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> (try simp only [Fin.val_castSucc, Fin.val_succ]) <;> omega
      refine TT.swap (ν' := fun a => if (t (blk a) : ℤ) ≤ i then (t (blk a) : ℤ) else t (blk a) - 1) _ _ (fun a b => ?_)
        (fun a b => ?_) (fun a b => ?_) (fun κ hκ => ?_) hi
      · split_ifs <;> omega
      · simp only [sw]; split_ifs <;> omega
      · simp only [sw, Pi.neg_apply]; split_ifs <;> omega
      obtain ⟨a₀, h1⟩ := su (t.symm i.castSucc); obtain ⟨b₀, h2⟩ := su (t.symm i.succ)
      have h1' : (t (blk a₀) : ℤ) = i := by simp [h1]
      have h2' : (t (blk b₀) : ℤ) = i + 1 := by simp [h2]
      have k1 : ∀ a b, (t (blk a) : ℤ) = t (blk b) → κ a = κ b := fun a b e => ((hκ a b).1 (((lv t).e a b).2 ⟨rfl, e⟩)).2
      have k2 : κ a₀ ≠ κ b₀ := fun e => by
        have := (((lv t).e _ _).1 ((hκ a₀ b₀).2 ⟨by simp [h1', h2'], e⟩)).2; omega
      refine (lt_or_gt_of_ne k2).imp (fun c a b => ?_) fun c a b => ?_ <;>
        have := k1 a b <;> have := k1 a a₀ <;> have := k1 a b₀ <;> have := k1 b a₀ <;> have := k1 b b₀
      · dsimp only; split_ifs <;> omega
      · simp only [sw]; split_ifs <;> omega
  obtain ⟨a, ha⟩ := ex μ L
  obtain ⟨b, hb'⟩ := ex μ' L'
  exact TT.oe L (lv a) (fun x y r => (ha x y r).symm) (step (b * a⁻¹) a (by
    rw [inv_mul_cancel_right]; exact TT.oe _ L' hb' t))
end LocalHarmonicAnalysis.Jac
end
end
section
open Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer SymplecticTransfer.LB Complex
section lau
variable {r N : ℕ} {q : ℝ} (hq : 1 < q) (hN : 0 < N)
def eta (q : ℝ) (N : ℕ) : ℂ := 2 * Real.pi * I / (N * Real.log q)
include hq in
theorem qc (x : ℂ) : (q : ℂ) ^ x = exp (Real.log q * x) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast (by linarith : q ≠ 0)), ofReal_log (by linarith)]
include hq hN
theorem q_eta (k : ℤ) : (q : ℂ) ^ (k * eta q N) = exp (2 * Real.pi * I / N) ^ k := by
  have : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  rw [qc hq, ← exp_int_mul, eta]; congr 1; field_simp
theorem avg_eta (e : ℤ) : ∑ k : Fin N, (q : ℂ) ^ (((k : ℤ) * e : ℤ) * eta q N) = if (N : ℤ) ∣ e then N else 0 := by
  have h := isPrimitiveRoot_exp N hN.ne'
  simp only [q_eta hq hN, mul_comm _ e, zpow_mul, zpow_natCast]
  split_ifs with c
  · simp [(h.zpow_eq_one_iff_dvd e).2 c]
  · rw [Fin.sum_univ_eq_sum_range (fun k => (exp (2 * Real.pi * I / N) ^ e) ^ k),
      geom_sum_eq (mt (h.zpow_eq_one_iff_dvd e).1 c), ← zpow_natCast, ← zpow_mul, mul_comm e, zpow_mul, zpow_natCast,
      h.pow_eq_one]; simp
theorem exists_eq_sum_perm_of_laurent (l : Fin r → ℂ) (a : (Fin r → ℂ) → ℂ) (ha : LocalFactorsTheory.Laurent q a)
    (h : ∀ (π : Equiv.Perm (Fin r)) (k : Fin r → Fin N) z, a (fun i => z (π i) + (l i - l (π i) + (k i : ℤ) * eta q N)) = a z) :
    ∃ (s : Finset (Fin r →₀ ℕ)) (c : (Fin r →₀ ℕ) → ℂ) (κ : (Fin r →₀ ℕ) → Fin r → ℤ), ∀ z, a z =
      ∑ d ∈ s, ∑ π : Equiv.Perm (Fin r), c d * ∏ i, ((q : ℂ) ^ (-(N * (z i - l i)))) ^ κ d (π i) := by
  classical
  obtain ⟨P, M, hP⟩ := ha
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have N0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let e : (Fin r →₀ ℕ) → Fin r → ℤ := fun d i => d i - M
  have h1 : ∀ z, a z = ∑ d ∈ P.support, P.coeff d * ∏ i, (q : ℂ) ^ (e d i * z i) := fun z => by
    have n0 : (∏ i, LocalFactorsTheory.powerPoint q z i) ^ M ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => by simp [LocalFactorsTheory.powerPoint, q0])
    rw [eq_div_of_mul_eq n0 (hP z), MvPolynomial.eval_eq', Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_div_assoc, ← Finset.prod_pow, ← Finset.prod_div_distrib]; congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [LocalFactorsTheory.powerPoint, qc hq, e, ← exp_nat_mul, ← exp_sub]; congr 1; push_cast; ring
  have h2 : ∀ z, a z = ∑ d ∈ P.support.filter fun d => ∀ i, (N : ℤ) ∣ e d i, P.coeff d * ∏ i, (q : ℂ) ^ (e d i * z i) :=
    fun z => by
    have : (N : ℂ) ^ r * a z = ∑ k : Fin r → Fin N, a fun i => z i + (k i : ℤ) * eta q N := by
      rw [Finset.sum_congr rfl fun k _ => show _ = a z by simpa using h 1 k z]; simp
    refine mul_left_cancel₀ (pow_ne_zero r N0) ?_
    rw [this, Finset.sum_filter, Finset.mul_sum]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    have : ∀ k : Fin r → Fin N, ∏ i, (q : ℂ) ^ (e d i * (z i + (k i : ℤ) * eta q N)) =
        (∏ i, (q : ℂ) ^ (e d i * z i)) * ∏ i, (q : ℂ) ^ ((((k i : ℕ) : ℤ) * e d i : ℤ) * eta q N) := fun k => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [← cpow_add _ _ q0]; congr 1; push_cast; ring
    simp only [this, ← mul_assoc, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun i (k : Fin N) => (q : ℂ) ^ ((((k : ℕ) : ℤ) * e d i : ℤ) * eta q N))]
    simp only [avg_eta hq hN]
    split_ifs with c
    · simp [c]; ring
    · obtain ⟨i, hi⟩ := not_forall.1 c
      rw [Finset.prod_eq_zero (f := fun i => ((if (N : ℤ) ∣ e d i then N else 0 : ℕ) : ℂ)) (Finset.mem_univ i)
        (by simp [hi])]; simp
  refine ⟨P.support.filter fun d => ∀ i, (N : ℤ) ∣ e d i, fun d => (Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ *
    (P.coeff d * ∏ i, (q : ℂ) ^ (e d i * l i)), fun d i => -(e d i / N), fun z => ?_⟩
  have c0 : (Fintype.card (Equiv.Perm (Fin r)) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : a z = ∑ π : Equiv.Perm (Fin r), (Fintype.card (Equiv.Perm (Fin r)) : ℂ)⁻¹ *
      a fun i => z (π⁻¹ i) + (l i - l (π⁻¹ i)) := by
    rw [Finset.sum_congr rfl fun π _ => congrArg _ (show _ = a z by simpa using h π⁻¹ (fun _ => ⟨0, hN⟩) z)]
    simp [← mul_assoc, c0]
  rw [this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_assoc, mul_assoc, ← Equiv.prod_comp π, ← Equiv.prod_comp π (fun i => (q : ℂ) ^ (e d i * l i)), ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨m, hm⟩ := (Finset.mem_filter.1 hd).2 (π i)
  simp only [qc hq, ← exp_int_mul, ← exp_add, hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hN.ne' : (N : ℤ) ≠ 0)]
  congr 1; simp; ring
end lau
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G)
  {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ G V}
def CosetPermutationRep₂ : Representation ℂ G (G ⧸ J →₀ ℂ) where
  toFun g := Finsupp.lmapDomain ℂ ℂ (g • ·)
  map_one' := Finsupp.lhom_ext fun x w => by simp
  map_mul' a b := Finsupp.lhom_ext fun x w => by simp [mul_smul]
theorem VJ_single_eq_single_smul (g : G) (x : G ⧸ J) (w : ℂ) : CosetPermutationRep₂ J g (Finsupp.single x w) = Finsupp.single (g • x) w := by simp [CosetPermutationRep₂]
theorem smooth_VJ (ho : IsOpen (J : Set G)) : Smooth (CosetPermutationRep₂ J) := smooth_iff.2 fun f => by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g a b => filter_upwards [a, b] with m a b; rw [map_add, a, b]
  | single x w =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    have : ∀ᶠ g in 𝓝 (1 : G), (g * x)⁻¹ * x ∈ (J : Set G) :=
      (show Continuous fun g : G => (g * x)⁻¹ * x by fun_prop).continuousAt.eventually_mem (ho.mem_nhds (by simp))
    filter_upwards [this] with g hg
    rw [VJ_single_eq_single_smul]; congr 1; exact QuotientGroup.eq.2 hg
def δJ : G ⧸ J →₀ ℂ := Finsupp.single ((1 : G) : G ⧸ J) 1
theorem VJ_deltaJ_eq_single (g : G) : CosetPermutationRep₂ J g (δJ J) = Finsupp.single (g : G ⧸ J) 1 := by
  rw [δJ, VJ_single_eq_single_smul]; simp
theorem cosetDelta_mem_fixed : δJ J ∈ fx (CosetPermutationRep₂ J) J := fun j hj => by rw [VJ_deltaJ_eq_single, δJ]; congr 1; exact QuotientGroup.eq.2 (by simpa using hj)
theorem gen_VJ_fx_eq_top : gen (CosetPermutationRep₂ J) (fx (CosetPermutationRep₂ J) J) = ⊤ := eq_top_iff.2 fun f _ => by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g a b => exact add_mem (a trivial) (b trivial)
  | single x w =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    simpa [VJ_deltaJ_eq_single] using Submodule.smul_mem _ w (mem_gen (π := CosetPermutationRep₂ J) (cosetDelta_mem_fixed J) x)
def φJ (τ : Representation ℂ G V) (x : V) : (G ⧸ J →₀ ℂ) →ₗ[ℂ] V := Finsupp.linearCombination ℂ fun q => τ q.out x
theorem quotient_out_apply_fixed {x} (hx : x ∈ fx τ J) (g : G) : τ (g : G ⧸ J).out x = τ g x := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul J g; rw [e, pi_mul, hx h h.2]
theorem φJ_eq {x} (hx : x ∈ fx τ J) : EqOn (CosetPermutationRep₂ J) τ ⊤ (φJ J τ x) := fun g f _ => LinearMap.congr_fun
  (Finsupp.lhom_ext fun q w => by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    simp [φJ, quotient_out_apply_fixed J hx, pi_mul, VJ_single_eq_single_smul] : φJ J τ x ∘ₗ CosetPermutationRep₂ J g = τ g ∘ₗ φJ J τ x) f
theorem φJ_δ {x} (hx : x ∈ fx τ J) : φJ J τ x (δJ J) = x := by simp [φJ, δJ, quotient_out_apply_fixed J hx]
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem hecke_cc (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (c : G ⧸ J →₀ ℂ) (b : ℂ) :
    IsLocallyConstantCompactSupport₃ fun g : G => c g * b := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, HasCompactSupport.intro
    (c.support.finite_toSet.isCompact_biUnion fun q _ => hc.image (continuous_const_mul q.out)) fun g hg => ?_⟩
  · filter_upwards [(continuous_const_mul g⁻¹).continuousAt.eventually_mem (ho.mem_nhds (by simp : g⁻¹ * g ∈ (J : Set G)))]
      with a ha
    rw [QuotientGroup.eq.2 ha]
  · obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul J g
    rw [Finsupp.notMem_support_iff.1 fun m => hg (Set.mem_iUnion₂.2 ⟨_, m, h⁻¹, J.inv_mem h.2, by simp [e]⟩), zero_mul]
theorem hecke_int (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (hs : Smooth τ) (c : G ⧸ J →₀ ℂ) (x : V) (L : V →ₗ[ℂ] ℂ) :
    ∫ g, c g * ((μ.real J : ℝ) : ℂ)⁻¹ * L (τ g x) ∂μ = L (φJ J τ (ej hs hc x) c) := by
  have int : ∀ (c : G ⧸ J →₀ ℂ) y, Integrable (fun g : G => c g * ((μ.real J : ℝ) : ℂ)⁻¹ * L (τ g y)) μ := fun c y =>
    ((hecke_cc J ho hc c _).1.continuous.mul ((orb_lc hs y).comp L).continuous).integrable_of_hasCompactSupport
      (hecke_cc J ho hc c _).2.mul_right
  let Λ : V →ₗ[ℂ] ℂ := ⟨⟨fun y => ∫ g, c g * ((μ.real J : ℝ) : ℂ)⁻¹ * L (τ g y) ∂μ, fun a b => by
    simp only [map_add, mul_add]; exact integral_add (int c a) (int c b)⟩, fun a y => by
    simp only [map_smul, smul_eq_mul, mul_left_comm _ a, RingHom.id_apply]; exact integral_const_mul _ _⟩
  have : Λ (ej hs hc x - x) = 0 := coinvariantsKer_le₂ (S := LinearMap.ker Λ) (fun a ha y => by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← integral_mul_right_eq_self (fun g : G => c g * ((μ.real J : ℝ) : ℂ)⁻¹ * L (τ g y)) a]
    simp [pi_mul, QuotientGroup.mk_mul_of_mem _ ha]) (ej_sub_mem_cv hs hc x)
  rw [map_sub, sub_eq_zero] at this
  refine this.symm.trans ?_
  have hx := ej_mem_fx hs hc x
  generalize ej hs hc x = y at hx
  show ∫ g, c g * ((μ.real J : ℝ) : ℂ)⁻¹ * L (τ g y) ∂μ = _
  clear this Λ
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g a b => simp only [Finsupp.add_apply, add_mul, map_add, ← a, ← b]; exact integral_add (int f y) (int g y)
  | single q w =>
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
    have p : ((μ.real J : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (ENNReal.toReal_pos (ho.measure_pos μ ⟨1, J.one_mem⟩).ne' hc.measure_lt_top.ne).ne'
    rw [← integral_mul_left_eq_self _ q, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) fun g hg => by
      rw [Finsupp.single_eq_of_ne fun e => hg (by simpa using QuotientGroup.eq.1 e.symm)]; simp,
      setIntegral_congr_fun ho.measurableSet (g := fun _ => w * ((μ.real J : ℝ) : ℂ)⁻¹ * L (τ q y)) fun g hg => by
        simp [QuotientGroup.mk_mul_of_mem _ hg, pi_mul, hx g hg]]
    simp [φJ, quotient_out_apply_fixed J hx]; field_simp
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} (𝔤 : Fam n v)
  {X : Type} [AddCommGroup X] [Module ℂ X]
def m0 (a : Fin n) : ℤ := -(𝔤.β.blk a : ℤ)
theorem hb0 (a b) : 𝔤.β.blk a ≤ 𝔤.β.blk b ↔ m0 𝔤 b ≤ m0 𝔤 a := by simp [m0]
abbrev MM := (glD v (Fin n)).L (m0 𝔤)
abbrev StandardLeviDatum : JD v (Fin n) (MM 𝔤) := (glD v (Fin n)).levi (m0 𝔤) trivial
instance : LocallyCompactSpace (MM 𝔤) := locallyCompactSpace_closed_subgroup ((glD v (Fin n)).L_closed _)
theorem L0 : IsLeviIdentification (glD v (Fin n)) (StandardLeviDatum 𝔤) (MM 𝔤).subtype 0 (m0 𝔤) (m0 𝔤) :=
  ⟨gt_gl, gt_gl.levi _ (by simp), fun _ => rfl, by simp⟩
def eE : G4.LL 𝔤 ≃* MM 𝔤 := MulEquiv.ofBijective (eL (hb0 𝔤)) ⟨fun l l' e => funext fun i => Units.ext (Matrix.ext fun a b => by
  rw [← leviEquiv_val (hb0 𝔤), ← leviEquiv_val (hb0 𝔤), e]), surjective_eL _⟩
theorem val_eE_symm_apply (m : MM 𝔤) (i) (a b : 𝔤.β.B i) : ((eE 𝔤).symm m i).val a b = m.1.val a.1 b.1 := by
  rw [← leviEquiv_val (hb0 𝔤)]; exact congrArg (fun x : MM 𝔤 => x.1.val a.1 b.1) ((eE 𝔤).apply_symm_apply m)
theorem continuous_leviBlockEquiv_symm : Continuous (eE 𝔤).symm := continuous_pi fun i => cont_gl
  (fun a b => by simp only [val_eE_symm_apply]; exact (gl_entry_cont _ _).comp continuous_subtype_val) fun a b => by
    refine ((gl_inv_entry_cont a.1 b.1).comp continuous_subtype_val).congr fun m => ?_
    rw [← Pi.inv_apply, ← map_inv, val_eE_symm_apply]; rfl
theorem norm_det_eE_symm_eq_one {m} (h : m ∈ (StandardLeviDatum 𝔤).G0) (i) : ‖((eE 𝔤).symm m i).val.det‖ = 1 := by
  rw [← (StandardLeviDatum 𝔤).blockNorm_eq_one_of_mem (p := fun a => 𝔤.β.blk a = i) (fun a b r => by simp only [(blk_eq (hb0 𝔤) a b).1 r.2]) h]
  exact congrArg (fun x => ‖det x‖) (Matrix.ext (val_eE_symm_apply 𝔤 m i))
theorem eE_symm_t_eq_tG (x : Fin n → ℤ) (i) : (eE 𝔤).symm ((StandardLeviDatum 𝔤).t x) i = tG v fun a : 𝔤.β.B i => x a :=
  Units.ext (Matrix.ext fun a b => by
    rw [val_eE_symm_apply, show ((StandardLeviDatum 𝔤).t x).1 = tG v x from (StandardLeviDatum 𝔤).φ_t trivial]; simp [uniformizerTorus_val, diagonal_apply, Subtype.ext_iff])
theorem norm_det_torusElement_eq_pow {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℤ) : ‖(tG v x).val.det‖ = qv v ^ (-∑ a, x a) := by
  rw [uniformizerTorus_val, det_diagonal, norm_prod, ← Finset.sum_neg_distrib, ← G4.q_prod]; simp only [norm_unif_zpow]
def auxChoiceValue (z : 𝔤.Z) : G4.LL 𝔤 →* ℂˣ := MonoidHom.toHomUnits
  { toFun := fun l => ∏ i, (‖(l i).val.det‖ : ℂ) ^ z i
    map_one' := by simp
    map_mul' := fun a b => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        simp [Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)] }
theorem coe_chz_eq_prod_norm_det_pow (z l) : (auxChoiceValue 𝔤 z l : ℂ) = ∏ i, (‖(l i).val.det‖ : ℂ) ^ z i := rfl
def sz (z : 𝔤.Z) : Representation ℂ (MM 𝔤) 𝔤.Y :=
  tw ((G4.dl 𝔤).comp (eE 𝔤).symm.toMonoidHom) ((auxChoiceValue 𝔤 z).comp (eE 𝔤).symm.toMonoidHom)
theorem sz_apply (z m y) : sz 𝔤 z m y = (∏ i, (‖((eE 𝔤).symm m i).val.det‖ : ℂ) ^ z i) • G4.dl 𝔤 ((eE 𝔤).symm m) y := rfl
theorem chz_comp_eE_symm_eq_one (z) : ∀ m ∈ (StandardLeviDatum 𝔤).G0, (auxChoiceValue 𝔤 z).comp (eE 𝔤).symm.toMonoidHom m = 1 := fun m h =>
  Units.ext ((coe_chz_eq_prod_norm_det_pow 𝔤 z _).trans (Finset.prod_eq_one fun i _ => by
    simp [norm_det_eE_symm_eq_one 𝔤 h i]))
theorem smooth_leviInducingDatum : Smooth (G4.dl 𝔤) := smooth_iff.2 fun y => by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    filter_upwards [eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (smooth_iff.1 (𝔤.δ i).smooth (x i))]
      with l hl
    simp [G4.dl_tprod_eq_tprod_apply, hl]
  | add a b ha hb => filter_upwards [ha, hb] with g a b; rw [map_add, a, b]
theorem sz_smooth (z) : Smooth (sz 𝔤 z) := (StandardLeviDatum 𝔤).smooth_tw (chz_comp_eE_symm_eq_one 𝔤 z) (smooth_comp (smooth_leviInducingDatum 𝔤) _ (continuous_leviBlockEquiv_symm 𝔤))
theorem nontrivial_inducingSpace : Nontrivial 𝔤.Y := by
  choose x hx using fun i => have := (𝔤.δ i).irr.1; exists_ne (0 : (𝔤.δ i).V)
  refine ⟨⟨PiTensorProduct.tprod ℂ x, 0, fun e => ?_⟩⟩
  have := congrArg (𝔤.cof x) e
  rw [G1.cof_tprod, map_zero, Finset.prod_eq_zero_iff] at this
  obtain ⟨i, -, h⟩ := this
  exact ((𝔤.δ i).ip_pos _ (hx i)).ne' (congrArg Complex.re h)
theorem sz_irr (z) : Irred (sz 𝔤 z) := irr_tw ((irr_comp (eE 𝔤).symm.surjective).2 ⟨nontrivial_inducingSpace 𝔤, invariant_dl_eq_bot_or_top 𝔤⟩)
theorem slot_eq (i) (x : ∀ i, (𝔤.δ i).V) :
    EqOn (𝔤.δ i).π (res (G4.dl 𝔤) i) ⊤ ((PiTensorProduct.tprod ℂ).toLinearMap x i) := fun g z _ => by
  simp only [MultilinearMap.toLinearMap_apply, MonoidHom.comp_apply, G4.dl, MonoidHom.coe_mk, OneHom.coe_mk,
    PiTensorProduct.map_tprod]
  congr 1; funext j
  by_cases e : j = i
  · subst e; simp
  · simp [e]
theorem sz_cusp (sc : 𝔤.IsSupercuspidalFamily₂) (z) : (StandardLeviDatum 𝔤).Cusp (sz 𝔤 z) := (StandardLeviDatum 𝔤).cusp_tw (chz_comp_eE_symm_eq_one 𝔤 z) fun κ _ c => by
  obtain ⟨a, b, r, e⟩ : ∃ a b, (StandardLeviDatum 𝔤).r a b ∧ κ a ≠ κ b := by by_contra! h; exact c h
  let i := 𝔤.β.blk a
  let κ' : Fin n → ℤ := fun a => if 𝔤.β.blk a = i then κ a else 0
  have := sq_cusp _ (sc i) (fun a => κ a.1) trivial fun c => e (c ⟨a, rfl⟩ ⟨b, ((blk_eq (hb0 𝔤) a b).1 r.2).symm⟩ trivial)
  refine eq_top_iff.2 fun y _ => ?_
  induction y using PiTensorProduct.induction_on with
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | smul_tprod a x =>
    refine Submodule.smul_mem _ a (coinvariantsKer_le₂ (π := res (G4.dl 𝔤) i) (fun u hu ξ => ?_)
      (by simpa using (slot_eq 𝔤 i x).cv _ (this.ge (Submodule.mem_top (x := x i)))))
    have := action_sub_mem_coinvariantsKer (π := (G4.dl 𝔤).comp (eE 𝔤).symm.toMonoidHom) (A := (StandardLeviDatum 𝔤).U κ) (a := eE 𝔤 (Pi.mulSingle i u))
      (mem_unipotentRadicalGL.2 fun a b e => ?_) ξ
    · simpa using this
    by_cases h : 𝔤.β.blk a = 𝔤.β.blk b
    · refine (leviEquiv_val (hb0 𝔤) _ _ ⟨a, h⟩ ⟨b, rfl⟩).trans ?_
      by_cases h' : 𝔤.β.blk b = i
      · have : ∀ k (hk : k = i) (a b : 𝔤.β.B k), κ a ≤ κ b → (Pi.mulSingle (M := fun i => GL (𝔤.β.B i) (Fv F v)) i u k).val a b =
            (1 : Matrix _ _ _) a.1 b.1 := by
          rintro _ rfl a b e
          rw [Pi.mulSingle_eq_same, mem_unipotentRadicalGL.1 hu a b e]; simp [one_apply, Subtype.ext_iff]
        exact this _ h' _ _ e
      · rw [Pi.mulSingle_eq_of_ne h']; simp [one_apply]
    · rw [one_apply_ne fun e => h (by rw [e])]
      exact mem_weightLeviGL.1 (eE 𝔤 _).2 a b fun e => h ((blk_eq (hb0 𝔤) a b).1 e)
theorem inv_leviModulus_eq_prod_norm_det_pow_rho (m) : ((dl (StandardLeviDatum 𝔤) 0 (m0 𝔤) m : ℂ))⁻¹ = ∏ i, (‖((eE 𝔤).symm m i).val.det‖ : ℂ) ^ 𝔤.β.rho i := by
  have re : ∀ i, 𝔤.β.rho i = ((𝔤.β.rho i).re : ℝ) := fun i => by simp [Blocks.rho, Complex.ext_iff]
  have pos : ∀ m i, 0 < ‖((eE 𝔤).symm m i).val.det‖ := fun m i => norm_pos_iff.2 (GeneralLinearGroup.det_ne_zero _)
  have := char_ext (L0 𝔤).gm ⟨⟨fun m => leviHalfSumRealCharacter (StandardLeviDatum 𝔤) 0 (m0 𝔤) m * ∏ i, ‖((eE 𝔤).symm m i).val.det‖ ^ (𝔤.β.rho i).re,
    by simp⟩, fun a b => by simp [Real.mul_rpow, Finset.prod_mul_distrib]; ring⟩
    (fun m => mul_pos (leviRealCharacter_pos _ _ _) (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (pos m i) _))
    (fun k hk => by simp [leviHalfSumRealCharacter, realCharacter_eq_one_of_mem_normOne _ _ ((StandardLeviDatum 𝔤).K_le_G0 hk), norm_det_eE_symm_eq_one 𝔤 ((StandardLeviDatum 𝔤).K_le_G0 hk)]) (fun x c => by
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, leviHalfSumRealCharacter, realCharacter_torus_eq_rpow _ _ (show x ∈ (StandardLeviDatum 𝔤).Λ from trivial) c, eE_symm_t_eq_tG, norm_det_torusElement_eq_pow,
        ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ v).le, ← Real.rpow_sum_of_pos (residueCard_pos₃ v), ← Real.rpow_add (residueCard_pos₃ v)]
      rw [← Real.rpow_zero (qv v)]; congr 1
      have h1 : (SS' 0 (m0 𝔤) 0 x : ℝ) = ∑ a, x a * (2 * (𝔤.β.rho (𝔤.β.blk a)).re) := by
        simp only [SS', m0, Pi.zero_apply, le_refl, and_true, neg_lt_neg_iff, Nat.cast_lt, Fin.val_fin_lt]
        push_cast
        have : ∀ a b, (if 𝔤.β.blk a < 𝔤.β.blk b then (x a : ℝ) - x b else 0) =
            (if 𝔤.β.blk a < 𝔤.β.blk b then (x a : ℝ) else 0) - if 𝔤.β.blk a < 𝔤.β.blk b then (x b : ℝ) else 0 :=
          fun a b => by split_ifs <;> simp
        simp only [this, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (f := fun a b => if 𝔤.β.blk a < 𝔤.β.blk b then (x b : ℝ) else 0), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [← Finset.sum_filter, Blocks.rho]; ring
      rw [h1, ← Finset.sum_fiberwise (s := Finset.univ) (g := 𝔤.β.blk), Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], ← Finset.sum_mul,
        Finset.sum_subtype (p := fun a => 𝔤.β.blk a = i) _ (by simp)]
      push_cast; ring) m
  rw [leviModulus_eq_leviHalfSumRealCharacter, eq_inv_of_mul_eq_one_left this]
  push_cast
  rw [inv_inv]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.ofReal_cpow (norm_nonneg _), ← re]
theorem Pi_eq (z) : 𝔤.InducedFamilySpace z = leviInductionSpace (MM 𝔤).subtype ((glD v (Fin n)).U (m0 𝔤)) (nS (StandardLeviDatum 𝔤) 0 (m0 𝔤) (sz 𝔤 z)) := by
  have e : ∀ m y, nS (StandardLeviDatum 𝔤) 0 (m0 𝔤) (sz 𝔤 z) m y = (∏ i, (‖((eE 𝔤).symm m i).val.det‖ : ℂ) ^ (z i + 𝔤.β.rho i)) •
      G4.dl 𝔤 ((eE 𝔤).symm m) y := fun m y => by
    rw [tw_apply, sz_apply, smul_smul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_leviModulus_eq_prod_norm_det_pow_rho, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by
      rw [add_comm, Complex.cpow_add _ _ (by exact_mod_cast (norm_pos_iff.2 (GeneralLinearGroup.det_ne_zero _)).ne')]
  ext f
  rw [Fam.mem_Pi]
  refine and_congr_right fun _ => ⟨fun h m u hu g => ?_, fun h l p g hp => ?_⟩
  · obtain ⟨l, rfl⟩ := (eE 𝔤).surjective m
    rw [e, MulEquiv.symm_apply_apply]
    exact h l _ g (by convert (𝔤.β.hasLeviComponent_levi l).mul (Blocks.hasLeviComponent_one_iff.2 hu) using 1; exacts [(mul_one l).symm, rfl])
  · have := h (eE 𝔤 l) _ ((glD v _).conj_mem_unipotentRadical₂ _ _ (inv_mem ((glD v _).L_le _ (eE 𝔤 l).2)) _ (Blocks.hasLeviComponent_iff_mul_inv_mem.1 hp)) g
    rw [e, MulEquiv.symm_apply_apply] at this
    refine Eq.trans (congrArg f ?_) this
    show _ = 𝔤.β.levi l * ((𝔤.β.levi l)⁻¹ * (p * (𝔤.β.levi l)⁻¹) * (𝔤.β.levi l)⁻¹⁻¹) * g
    group
theorem subquotient_iff_subquotient_induced (z) {𝒱 : Submodule ℂ (FnL n v)} (h : IsRightInvariantSpace 𝒱) : 𝔤.SubQ z 𝒱 ↔ SubQ ((L0 𝔤).X (sz 𝔤 z)) h.rep := by
  rw [Fam.SubQ, Pi_eq]
  constructor
  · rintro ⟨A, a, b, T, c, d⟩
    obtain ⟨r, hr⟩ := 𝒱.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    have h' : ∀ y (hy : y ∈ 𝒱), r y = ⟨y, hy⟩ := fun y hy => LinearMap.congr_fun hr ⟨y, hy⟩
    refine ⟨A.comap (Submodule.subtype _), r ∘ₗ T ∘ₗ Submodule.subtype _, fun g x hx => b g _ hx, eq_top_iff.2 fun y _ => ?_,
      fun g x hx => ?_⟩
    · obtain ⟨x, hx, e⟩ := c.ge y.2; exact ⟨⟨x, a hx⟩, hx, by simp [e, h']⟩
    · have m := c.le ⟨_, hx, rfl⟩
      exact (congrArg r (d g _ hx)).trans ((h' _ (h g _ m)).trans (congrArg (h.rep g) (h' _ m).symm))
  · rintro ⟨A, T, a, b, c⟩
    obtain ⟨S, hS⟩ := LinearMap.exists_extend (𝒱.subtype ∘ₗ T)
    have hS : ∀ x, S x.1 = (T x).1 := LinearMap.congr_fun hS
    refine ⟨A.map (Submodule.subtype _), Submodule.map_subtype_le _ _, by rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, a g x hx, rfl⟩,
      S, le_antisymm (by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact hS x ▸ (T x).2) fun y hy => ?_, ?_⟩
    · obtain ⟨x, hx, e⟩ := b.ge (Submodule.mem_top (x := ⟨y, hy⟩))
      exact ⟨_, ⟨x, hx, rfl⟩, (hS x).trans (congrArg Subtype.val e)⟩
    · rintro g _ ⟨x, hx, rfl⟩
      exact (hS ((L0 𝔤).X (sz 𝔤 z) g x)).trans ((congrArg Subtype.val (c g x hx)).trans (congrArg (rt g) (hS x).symm))
variable {𝔤} {ρ : IrreducibleUnitaryCuspidal (StandardLeviDatum 𝔤)} {T : ρ.V ≃ₗ[ℂ] 𝔤.Y} (hT : IsSubgroupEquivariant (StandardLeviDatum 𝔤).G0 ρ.π (sz 𝔤 0) T.toLinearMap)
include hT
theorem typ_sz_eq_top (z) : typ ρ.toCR (sz 𝔤 z) = ⊤ := eq_top_iff.2 fun y _ => T.apply_symm_apply y ▸
  IsSubgroupEquivariant.apply_mem_typ_of_Eq0 (ρ := ρ.toCR) (π := sz 𝔤 z) (T := T.toLinearMap) (fun m hm x => by
    rw [hT m hm]; simp [sz_apply, norm_det_eE_symm_eq_one 𝔤 hm]) _
theorem exists_sz (sc : 𝔤.IsSupercuspidalFamily₂) {σ : Representation ℂ (MM 𝔤) X} (hs : Smooth σ) (hi : Irred σ) (ht : typ ρ.toCR σ = ⊤) :
    ∃ z S, EqOn σ (sz 𝔤 z) ⊤ S ∧ Function.Injective S := by
  have := hi.1; have := nontrivial_inducingSpace 𝔤
  obtain ⟨χ, a, S, e⟩ := (L0 𝔤).gm.eq_tw ρ hs hi (ht ▸ top_ne_bot)
  obtain ⟨χ', a', S', e'⟩ := (L0 𝔤).gm.eq_tw ρ (sz_smooth 𝔤 0) (sz_irr 𝔤 0) (typ_sz_eq_top hT 0 ▸ top_ne_bot)
  obtain ⟨z, hz⟩ := unr_prod ((χ / χ').comp (eE 𝔤).toMonoidHom) fun l hl => by
    have := eL_of_norm_det_eq_one (hb0 𝔤) hl
    simp [show χ (eE 𝔤 l) = 1 from a _ this, show χ' (eE 𝔤 l) = 1 from a' _ this]
  refine ⟨z, S'.toLinearMap ∘ₗ S.symm.toLinearMap, fun m x _ => ?_, S'.injective.comp S.symm.injective⟩
  have h1 := e.symm m x trivial
  have h2 := e' m (S.symm x) trivial
  simp only [LinearEquiv.coe_coe, tw_apply, map_smul, sz_apply, Pi.zero_apply, Complex.cpow_zero, Finset.prod_const_one,
    one_smul] at h1 h2
  simp [h1, sz_apply, ← hz, ← h2, smul_smul]
theorem exists_subquotient_of_inBernsteinBlock (sc : 𝔤.IsSupercuspidalFamily₂) {𝒱 : Submodule ℂ (FnL n v)} (h : IrrAdmFn 𝒱)
    (i : InBernsteinBlock (glD v (Fin n)) (MM 𝔤).subtype 0 (m0 𝔤) ρ h.1.rep) : ∃ z, 𝔤.SubQ z 𝒱 := by
  obtain ⟨μ, L, i⟩ := i
  obtain ⟨s, hs⟩ : ∃ s : {s // Gd (m0 𝔤) (m0 𝔤) s}, typ (ρ.cls L.gm s) (L.normalisedJacquetModule h.1.rep) ≠ ⊥ := by
    by_contra! e; exact i (iSup_eq_bot.2 e)
  obtain ⟨κ, L', e⟩ := exists_typ_nJ_ne_bot_of_pull L s.2 (fun _ => rfl) hs
  have hi := rep_irr h.1 h.2.1 h.2.2.2.1
  obtain ⟨W, _, _, σ, a, b, c, d⟩ := TT.all (L0 𝔤) L' 𝔤.β.surj (blk_eq (hb0 𝔤)) hi (L'.tt (rep_smooth h.1 h.2.2.1) hi e)
  obtain ⟨z, S, e1, e2⟩ := exists_sz hT sc a b c
  exact ⟨z, (subquotient_iff_subquotient_induced 𝔤 z h.1).2 (((cmp_eq _ (equivariant_normalizedTwist e1)).subquotient_of_injective (cmp_inj _ _ e2)).trans d)⟩
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} (𝔤 : Fam n v)
  {X : Type} [AddCommGroup X] [Module ℂ X]
def co0 (i : Fin 𝔤.β.r) : ℕ := JD.NN (Fin n) / Fintype.card (𝔤.β.B i)
theorem co0_mul (i) : Fintype.card (𝔤.β.B i) * co0 𝔤 i = JD.NN (Fin n) := Nat.mul_div_cancel'
  (Nat.dvd_factorial (Fintype.card_pos_iff.2 (let ⟨a, h⟩ := 𝔤.β.surj i; ⟨⟨a, h⟩⟩)) (Fintype.card_subtype_le _))
def XX (κ : Fin 𝔤.β.r → ℤ) (a : Fin n) : ℤ := κ (𝔤.β.blk a) * co0 𝔤 (𝔤.β.blk a)
theorem rep_zpow {H : Type} [Group H] {π : Representation ℂ H X} {g} {w : ℂ} (h : π g = w • 1) (w0 : w ≠ 0) (k : ℤ) :
    π (g ^ k) = w ^ k • 1 := by
  have hi : π g⁻¹ = w⁻¹ • 1 := LinearMap.ext fun x => by
    have := pi_inv (π := π) g x
    rw [h] at this
    simp only [LinearMap.smul_apply, End.one_apply, map_smul] at this ⊢
    rw [← this, inv_smul_smul₀ w0, this]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [_root_.zpow_add_one, map_mul, ih, h, zpow_add_one₀ w0]; simp [smul_smul, mul_comm]
  | pred k ih => rw [_root_.zpow_sub_one, map_mul, ih, hi, zpow_sub_one₀ w0]; simp [smul_smul, mul_comm]
theorem tG_zsmul_eq_zpow {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℤ) (k : ℤ) : tG v (k • x) = tG v x ^ k :=
  map_zpow (⟨⟨fun x => tG v x.toAdd, tG_map_zero⟩, fun _ _ => tG_map_add⟩ : Multiplicative (ι → ℤ) →* GL ι (Fv F v))
    (Multiplicative.ofAdd x) k
theorem exists_l : ∃ l : 𝔤.Z, ∀ z κ, sz 𝔤 z ((StandardLeviDatum 𝔤).t (XX 𝔤 κ)) =
    (∏ i, ((qv v : ℂ) ^ (-(JD.NN (Fin n) * (z i - l i)))) ^ κ i) • 1 := by
  choose w hw using fun i => (glD v _).cen_scalar (𝔤.δ i).smooth (𝔤.δ i).irr (fun _ => co0 𝔤 i) trivial fun _ _ _ => rfl
  have w0 : ∀ i, w i ≠ 0 := fun i e => by
    have := (𝔤.δ i).irr.1
    obtain ⟨x, hx⟩ := exists_ne (0 : (𝔤.δ i).V)
    exact hx (pi_eq_zero.1 (by rw [hw i, e]; simp))
  have l0 : (Real.log (qv v) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (one_lt_residueCard₇ v)).ne'
  have N0 : (JD.NN (Fin n) : ℂ) ≠ 0 := by exact_mod_cast JD.NN_pos.ne'
  refine ⟨fun i => Complex.log (w i) / (JD.NN (Fin n) * Real.log (qv v)), fun z κ => LinearMap.ext fun y => ?_⟩
  have e : ∀ i, (eE 𝔤).symm ((StandardLeviDatum 𝔤).t (XX 𝔤 κ)) i = tG v (κ i • fun _ => (co0 𝔤 i : ℤ)) := fun i => by
    rw [eE_symm_t_eq_tG]; congr 1; funext a; simp [XX, a.2]
  have e2 : ∀ i, (𝔤.δ i).π ((eE 𝔤).symm ((StandardLeviDatum 𝔤).t (XX 𝔤 κ)) i) = w i ^ κ i • 1 := fun i => by
    rw [e, tG_zsmul_eq_zpow]; exact rep_zpow ((congrArg _ ((glD v (𝔤.β.B i)).φ_t trivial).symm).trans (hw i)) (w0 i) _
  rw [sz_apply, G4.tensorRep_apply₂]
  simp only [e2, GenericIrreducibility.map_smul', PiTensorProduct.map_one, smul_smul, LinearMap.smul_apply, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [e, norm_det_torusElement_eq_pow, show w i ^ κ i = Complex.exp (Complex.log (w i)) ^ κ i by rw [Complex.exp_log (w0 i)], Complex.cpow_def_of_ne_zero (by exact_mod_cast (zpow_pos (residueCard_pos₃ v) _).ne'),
    ← Complex.ofReal_log (zpow_pos (residueCard_pos₃ v) _).le, Real.log_zpow, qc (one_lt_residueCard₇ v),
    ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  have := congrArg (Nat.cast (R := ℂ)) (co0_mul 𝔤 i)
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this ⊢
  push_cast at this ⊢
  rw [← this] at N0 ⊢
  have := right_ne_zero_of_mul N0
  have := left_ne_zero_of_mul N0
  field_simp; ring
theorem exists_b {s} (g : Gd (m0 𝔤) (m0 𝔤) s) : ∃ b : Equiv.Perm (Fin 𝔤.β.r), ∀ κ, XX 𝔤 (κ ∘ b) = XX 𝔤 κ ∘ s := by
  choose c hc using 𝔤.β.surj
  have g' : ∀ a b, 𝔤.β.blk (s a) = 𝔤.β.blk (s b) ↔ 𝔤.β.blk a = 𝔤.β.blk b := fun a b => by
    rw [← blk_eq (hb0 𝔤), ← blk_eq (hb0 𝔤)]; exact g a b
  have inj : Function.Injective fun i => 𝔤.β.blk (s (c i)) := fun i k e => by rw [← hc i, ← hc k, ← g']; exact e
  have e : ∀ a, 𝔤.β.blk (s (c (𝔤.β.blk a))) = 𝔤.β.blk (s a) := fun a => (g' _ _).2 (hc _)
  refine ⟨Equiv.ofBijective _ inj.bijective_of_finite, fun κ => funext fun a => ?_⟩
  simp only [XX, Function.comp, Equiv.ofBijective_apply, e, co0]
  rw [Fintype.card_congr (s.subtypeEquiv (q := fun x => 𝔤.β.blk x = 𝔤.β.blk (s a)) fun x => (g' x a).symm)]
theorem exists_p (a : 𝔤.Z → ℂ) {l : 𝔤.Z} (hl : ∀ z κ, sz 𝔤 z ((StandardLeviDatum 𝔤).t (XX 𝔤 κ)) =
    (∏ i, ((qv v : ℂ) ^ (-(JD.NN (Fin n) * (z i - l i)))) ^ κ i) • 1) (ha : LocalFactorsTheory.Laurent (qv v) a)
    (h : ∀ (π : Equiv.Perm _) (k : _ → Fin (JD.NN (Fin n))) z,
      a (fun i => z (π i) + (l i - l (π i) + (k i : ℤ) * eta (qv v) (JD.NN (Fin n)))) = a z) :
    ∃ p, IsSymmetricCentralElement (m0 𝔤) p ∧ ∀ z, centralOperator (StandardLeviDatum 𝔤) p (sz 𝔤 z) = a z • 1 := by
  classical
  obtain ⟨s, c, κ, e⟩ := exists_eq_sum_perm_of_laurent (one_lt_residueCard₇ v) JD.NN_pos l a ha h
  refine ⟨∑ d ∈ s, ∑ π : Equiv.Perm _, Finsupp.single (XX 𝔤 (κ d ∘ π)) (c d), ⟨fun x hx a b r => ?_, fun s g x => ?_⟩,
    fun z => ?_⟩
  · obtain ⟨d, -, hx⟩ := Finsupp.mem_support_finsetSum _ hx
    obtain ⟨π, -, hx⟩ := Finsupp.mem_support_finsetSum _ hx
    rw [(Finsupp.mem_support_single _ _ _).1 hx |>.1]; simp only [XX, (blk_eq (hb0 𝔤) a b).1 r]
  · obtain ⟨b, hb⟩ := exists_b 𝔤 g
    simp only [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun d _ => (Fintype.sum_equiv (Equiv.mulRight b) _ _ fun π => ?_).symm
    have := hb (κ d ∘ π)
    simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, ← Function.comp_assoc, this, Finsupp.single_apply,
      s.surjective.injective_comp_right.eq_iff]
  · refine (Finsupp.linearCombination_apply ℂ (v := fun x => sz 𝔤 z ((StandardLeviDatum 𝔤).t x)) _).symm.trans ?_
    simp only [map_sum, Finsupp.linearCombination_single, hl, smul_smul, e z, Finset.sum_smul, Function.comp]
theorem IsLeviIdentification.perm {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G} [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {M : Type} [Group M]
    [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G} {ν lam μ μ'} {W : Type} [AddCommGroup W]
    [Module ℂ W] {σ : Representation ℂ M W} {σ' : Representation ℂ M X} (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM j ν lam μ')
    (hs : Smooth σ) (hc : DM.Cusp σ) (hi : Irred σ') (q : SubQ (L'.normalisedJacquetModule (L.X σ)) σ') :
    ∃ s, ∃ g : Gd lam lam s, SubQ (σ.comp (cw L.gm L.gm g)) σ' := by
  obtain ⟨N, A, s, a0, aN, -, hA, -, -, -, -, H⟩ := L.exists_jacquet_filtration_leviInduced L' hs hc
  obtain ⟨B, T, b1, b2, b3⟩ := q
  by_contra! hn
  have := hi.1
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  obtain ⟨x, hx, rfl⟩ := b2.ge (Submodule.mem_top (x := y))
  refine hy (ind_fin (N := N) (p := fun i => ∀ x ∈ B, x ∈ A i → T x = 0) (by simp +contextual [a0])
    (fun i ih x hx h => ?_) x hx (by simp [aN]))
  rcases H i with ⟨-, h' | ⟨h', -⟩⟩ | ⟨g, S, e, k, -⟩
  · exact ih x hx (h' h)
  · exact absurd rfl h'
  have iB : Inv _ (B ⊓ A (i + 1)) := fun m x hx => ⟨b1 m x hx.1, hA _ m x hx.2⟩
  refine ((hi.2 _ (b3.map iB inf_le_left)).resolve_right fun t => hn _ g ?_).le ⟨x, ⟨hx, h⟩, rfl⟩
  obtain ⟨R, hR⟩ := exists_fac' (B ⊓ A (i + 1)) S T fun x hx h => ih x hx.1 ((k x hx.2).1 h)
  refine ⟨_, R, e.map iB inf_le_right, eq_top_iff.2 fun y _ => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := t.ge (Submodule.mem_top (x := y)); exact ⟨_, ⟨x, hx, rfl⟩, hR x hx⟩
  · rintro m _ ⟨x, hx, rfl⟩; rw [← e m x hx.2, hR _ (iB m x hx), hR x hx, b3 m x hx.1]
theorem integral_map_eq_map_ej {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {τ : Representation ℂ G X} (hs : Smooth τ)
    {J : Subgroup G} (hc : IsCompact (J : Set G)) [MeasurableSpace J] [BorelSpace J] (μ : Measure J) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] (x : X) (L : X →ₗ[ℂ] ℂ) : ∫ j : J, L (τ j x) ∂μ = L (ej hs hc x) := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hc
  have int : ∀ y, Integrable (fun j : J => L (τ j y)) μ := fun y =>
    (((orb_lc hs y).comp L).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let Λ : X →ₗ[ℂ] ℂ := ⟨⟨fun y => ∫ j : J, L (τ j y) ∂μ, fun a b => by
    simp only [map_add]; exact integral_add (int a) (int b)⟩, fun a y => by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]; exact integral_const_mul _ _⟩
  have : Λ _ = 0 := coinvariantsKer_le₂ (S := LinearMap.ker Λ) (fun a ha y => by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    refine Eq.trans ?_ (integral_mul_right_eq_self (fun j : J => L (τ j y)) ⟨a, ha⟩)
    simp [Λ, pi_mul]) (ej_sub_mem_cv hs hc x)
  rw [map_sub, sub_eq_zero] at this
  refine this.symm.trans ?_
  simp [Λ, fun j : J => ej_mem_fx hs hc x j.1 j.2]
theorem eJ_eq_ej {𝒱 : Submodule ℂ (FnL n v)} (h : IsRightInvariantSpace 𝒱) (hs : Smooth h.rep) (m : ℕ) (f : 𝒱) :
    eJ (PrincipalCongruenceSubgroupGL v (Fin n) m) f.1 = (ej hs (principalCongruenceSubgroupGL_compact m) f).1 := funext fun g =>
  have : CompactSpace (PrincipalCongruenceSubgroupGL v (Fin n) m) := isCompact_iff_compactSpace.1 (principalCongruenceSubgroupGL_compact m)
  integral_map_eq_map_ej hs (principalCongruenceSubgroupGL_compact m) (normalizedHaar _ Set.univ) f ((LinearMap.proj g : FnL n v →ₗ[ℂ] ℂ) ∘ₗ 𝒱.subtype)
end LocalHarmonicAnalysis.Jac
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem supp_uniq (𝔤 : Fam n v) (sc : 𝔤.IsSupercuspidalFamily₂) {ρ : IrreducibleUnitaryCuspidal (StandardLeviDatum 𝔤)} {T : ρ.V ≃ₗ[ℂ] 𝔤.Y}
    (hT : IsSubgroupEquivariant (StandardLeviDatum 𝔤).G0 ρ.π (sz 𝔤 0) T.toLinearMap) (z) {𝒱 : Submodule ℂ (FnL n v)} (h : IrrAdmFn 𝒱) (q : 𝔤.SubQ z 𝒱) :
    ∃ μ, ∃ L : IsLeviIdentification (glD v (Fin n)) (StandardLeviDatum 𝔤) (MM 𝔤).subtype 0 (m0 𝔤) μ, cv h.1.rep ((glD v (Fin n)).U μ) ≠ ⊤ ∧
      typF (ρ.cls L.gm) (L.normalisedJacquetModule h.1.rep) = ⊤ :=
  (L0 𝔤).inS ρ (sz_smooth 𝔤 z) (sz_cusp 𝔤 sc z) (top_le_iff.1 ((typ_sz_eq_top hT z).ge.trans (typ_le_typF_cls ρ _)))
    (rep_irr h.1 h.2.1 h.2.2.2.1) ((subquotient_iff_subquotient_induced 𝔤 z h.1).1 q)
theorem supp_perm (𝔤 : Fam n v) (sc : 𝔤.IsSupercuspidalFamily₂) (z) {𝒱 : Submodule ℂ (FnL n v)} (h : IsRightInvariantSpace 𝒱) (q : 𝔤.SubQ z 𝒱) {μ}
    (L : IsLeviIdentification (glD v (Fin n)) (StandardLeviDatum 𝔤) (MM 𝔤).subtype 0 (m0 𝔤) μ) {W : Type} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (MM 𝔤) W} (hi : Irred σ) (q' : SubQ (L.normalisedJacquetModule h.rep) σ) :
    ∃ s, ∃ g : Gd (m0 𝔤) (m0 𝔤) s, SubQ ((sz 𝔤 z).comp (cw L.gm L.gm g)) σ :=
  (L0 𝔤).perm L (sz_smooth 𝔤 z) (sz_cusp 𝔤 sc z) hi ((L.subquotient_normalizedJacquet (smooth_leviInducedRepresentation _) ((subquotient_iff_subquotient_induced 𝔤 z h).1 q)).trans q')
variable (n v) in
theorem inBern0 : WhittakerFunctionals.BernsteinCentreOfBlock n v := fun 𝔤 sc => by
  classical
  obtain ⟨ρ, T, hT⟩ := exists_irreducibleUnitaryCuspidal_equiv (sz_smooth 𝔤 0) (sz_irr 𝔤 0) (sz_cusp 𝔤 sc 0)
  obtain ⟨l, hl⟩ := exists_l 𝔤
  set N := JD.NN (Fin n)
  have N0 : 0 < N := JD.NN_pos
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero (@Fintype.card_ne_zero (Equiv.Perm (Fin 𝔤.β.r) × (Fin 𝔤.β.r → Fin N)) _
    ⟨1, fun _ => ⟨0, N0⟩⟩)
  let E := (Fintype.equivFinOfCardEq hK).symm
  obtain ⟨m, hm, lv⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun s : {s // Gd (m0 𝔤) (m0 𝔤) s} =>
    (L0 𝔤).gm.level0 (ρ.pull (L0 𝔤).gm (L0 𝔤).gm s.2))).exists
  refine ⟨K, fun j => (E j).1, fun j i => l i - l ((E j).1 i) + ((E j).2 i : ℤ) * eta (qv v) N, PrincipalCongruenceSubgroupGL v _ m, principalCongruenceSubgroupGL_open m,
    principalCongruenceSubgroupGL_le₄ m, fun j j' => ⟨E.symm ((E j).1 * (E j').1, fun i => ⟨((E j).2 ((E j').1 i) + (E j').2 i) % N, Nat.mod_lt _ N0⟩),
    fun z i => ?_⟩, ⟨E.symm (1, fun _ => ⟨0, N0⟩), by simp, by ext; simp⟩, fun z 𝒱 h q => ?_, fun a ha hinv => ?_⟩
  · have q0 : (qv v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v
    have h1 := q_eta (one_lt_residueCard₇ v) N0 (N * ((((E j).2 ((E j').1 i) + (E j').2 i) / N : ℕ) : ℤ))
    rw [_root_.zpow_mul, zpow_natCast _ N, (Complex.isPrimitiveRoot_exp N N0.ne').pow_eq_one, _root_.one_zpow] at h1
    have h2 := congrArg (Nat.cast (R := ℂ)) (Nat.mod_add_div ((E j).2 ((E j').1 i) + (E j').2 i) N)
    simp only [LocalFactorsTheory.powerPoint, Equiv.apply_symm_apply, Equiv.Perm.mul_apply]
    refine Eq.trans ?_ (mul_one _)
    rw [← h1, ← Complex.cpow_add _ _ q0]; congr 1
    simp only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast, Int.cast_mul] at h2 ⊢
    linear_combination (-eta (qv v) N) * h2
  · obtain ⟨μ, L, h1, h2⟩ := supp_uniq 𝔤 sc hT z h q
    have hs := rep_smooth h.1 h.2.2.1
    have := Submodule.Quotient.nontrivial_iff.2 h1
    obtain ⟨s, h3⟩ : ∃ s, typ (ρ.cls L.gm s) (L.normalisedJacquetModule h.1.rep) ≠ ⊥ := by
      by_contra! e; exact top_ne_bot (h2.symm.trans (iSup_eq_bot.2 e))
    obtain ⟨f, a, b⟩ := (Submodule.ne_bot_iff _).1 ((glD v _).fixedVectors_ne_bot_of_jacquet hs hm (μ := μ) trivial fun e => lv s _ _ h3
      (eq_bot_iff.2 fun y hy => e.le fun x hx => by
        obtain ⟨x, rfl⟩ := L.eM_surj x
        have h4 := L.J.1 hx
        have := hy x h4
        rwa [IsLeviIdentification.normalisedJacquetModule, tw_apply, dl_eq_one_of_mem_G0 ((StandardLeviDatum 𝔤).K_le_G0 ((StandardLeviDatum 𝔤).J_le _ h4)), Units.val_one, one_smul] at this))
    exact ⟨f, f.2, by rw [eJ_eq_ej h.1 hs, ej_eq_self_of_mem_fx hs (principalCongruenceSubgroupGL_compact m) a]; exact fun e => b (Subtype.ext e)⟩
  obtain ⟨p, hp, hz⟩ := exists_p 𝔤 a hl ha fun π k z => by simpa using hinv (E.symm (π, k)) z
  obtain ⟨Z, eZ, H⟩ := (L0 𝔤).exists_z ρ (smooth_VJ _ (principalCongruenceSubgroupGL_open m)) hm (gen_VJ_fx_eq_top _) hp
  have : (localHaarGL n v).IsHaarMeasure := haarGL_haar
  have cc := hecke_cc _ (principalCongruenceSubgroupGL_open m) (principalCongruenceSubgroupGL_compact m) (Z (δJ _)) (((localHaarGL n v).real (PrincipalCongruenceSubgroupGL v (Fin n) m) : ℝ) : ℂ)⁻¹
  refine ⟨_, cc.1, cc.2, fun 𝒱 h => ?_⟩
  have hs := rep_smooth h.1 h.2.2.1
  have hi := rep_irr h.1 h.2.1 h.2.2.2.1
  have act : ∀ f : 𝒱, rightConvolution₂ (fun g => Z (δJ _) g * (((localHaarGL n v).real (PrincipalCongruenceSubgroupGL v (Fin n) m) : ℝ) : ℂ)⁻¹) f.1 =
      (φJ _ h.1.rep (ej hs (principalCongruenceSubgroupGL_compact m) f) (Z (δJ _))).1 := fun f => funext fun g =>
    hecke_int _ (principalCongruenceSubgroupGL_open m) (principalCongruenceSubgroupGL_compact m) (localHaarGL n v) hs (Z (δJ _)) f ((LinearMap.proj g : FnL n v →ₗ[ℂ] ℂ) ∘ₗ 𝒱.subtype)
  have eφ := fun f : 𝒱 => φJ_eq _ (ej_mem_fx hs (principalCongruenceSubgroupGL_compact m) f)
  refine ⟨fun z q f hf => ?_, fun q f hf => ?_⟩
  · obtain ⟨μ, L, h1, h2⟩ := supp_uniq 𝔤 sc hT z h q
    have := Submodule.Quotient.nontrivial_iff.2 h1
    have h3 := (H _ _ _ hs hi (eφ ⟨f, hf⟩)).2 ⟨μ, L, fun e => top_ne_bot (h2.symm.trans e)⟩ μ L
    have h4 : ∀ y, a z • y - zb (StandardLeviDatum 𝔤) (MM 𝔤).subtype 0 μ p h.1.rep y ∈ cv h.1.rep ((glD v (Fin n)).U μ) := fun y => by
      obtain ⟨A, S, a1, a2, a3⟩ := (subquotient_iff_subquotient_induced 𝔤 z h.1).1 q
      obtain ⟨x, hx, rfl⟩ := a2.ge (Submodule.mem_top (x := y))
      have := (L0 𝔤).key' L (sz_smooth 𝔤 z) (sz_cusp 𝔤 sc z) hp x
      rw [show cmp _ _ x = a z • x from Subtype.ext (funext fun g => LinearMap.congr_fun (hz z) (x.1 g))] at this
      have := (a3.sub a1).cv _ (((glD v _).exh trivial).inter (smooth_leviInducedRepresentation _) a1
        (x := ⟨_, sub_mem (A.smul_mem (a z) hx) (zb_mem_of_invariant a1 hx)⟩) this)
      rwa [LinearMap.comp_apply, Submodule.subtype_apply, map_sub, map_smul, a3.zb hx] at this
    have e : EqOn (CosetPermutationRep₂ _) h.1.rep ⊤ (φJ _ h.1.rep (ej hs (principalCongruenceSubgroupGL_compact m) ⟨f, hf⟩) ∘ₗ Z -
        a z • φJ _ h.1.rep (ej hs (principalCongruenceSubgroupGL_compact m) ⟨f, hf⟩)) := fun g x _ => by
      simp [eZ g x trivial, eφ _ g _ trivial]
    have h5 := (hi.2 _ (e.map inv_top le_rfl)).resolve_right fun e' => h1 (top_le_iff.1 (e'.ge.trans (by
      rintro _ ⟨x, -, rfl⟩; simpa using sub_mem (h3 x) (h4 (φJ _ h.1.rep (ej hs (principalCongruenceSubgroupGL_compact m) ⟨f, hf⟩) x)))))
    have h6 := h5.le ⟨δJ _, trivial, rfl⟩
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, φJ_δ _ (ej_mem_fx _ _ _)] at h6
    rw [act ⟨f, hf⟩, eJ_eq_ej h.1 hs m ⟨f, hf⟩]; exact congrArg Subtype.val h6
  · rw [act ⟨f, hf⟩, (H _ _ _ hs hi (eφ ⟨f, hf⟩)).1 fun i => let ⟨z, e⟩ := exists_subquotient_of_inBernsteinBlock hT sc h i; q z e]; rfl
end LocalHarmonicAnalysis
end
end
