import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.Assembly.KummerAndValuations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricIsomorphism.LargerConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.Transcendence.TranscendentalSource
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.Transcendence.ClosedSubfieldMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.AlgebraicCurves.TowerCentralizer

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup ProPGrothendieck.HyperbolicCurves
theorem z3_im {l n : ℕ} [Fact l.Prime] (X : Fd) (k : Type) [Field k] [CharZero k] (ba : Ba l k) (tw : IsGaloisOrFiniteTower k n X.L) (nc : ¬ IsAlgClosed X.L) :
    ∃ (_ : Algebra k X.kb) (_ : IsAlgClosure k X.kb) (B : Subgroup (X.kb ≃ₐ[k] X.kb)), IsSubnormalUpToFiniteIndex (n + 2) B ∧ B ≠ ⊥ ∧ ∀ g ∈ B, ∃ s : X.G, ∀ z, (g z).1 = s z := by
  classical
  let A := algebraicClosure X.L X.Ω
  obtain ⟨_, _, _, al, sn⟩ := auxiliary_proposition_holds k X.L A n tw
  have ac : IsAlgClosure k A := ⟨IsAlgClosure.isAlgClosed X.L, .trans k X.L A⟩
  have : IsAlgClosure X.F X.Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero X.F := charZero_of_injective_algebraMap (algebraMap X.L X.F).injective
  have : MeasureValuedCocycles.Pf X.G := {}
  have : MeasureValuedCocycles.Pf (A ≃ₐ[k] A) := {}
  obtain ⟨ρ, hρ⟩ : ∃ ρ : X.G →* (A ≃ₐ[k] A), ∀ g z, (ρ g z).1 = g z := by
    have e : ∀ (g : X.G) (z : A), ((((g.restrictScalars X.L).restrictNormal A).restrictScalars k) z).1 = g z := fun g z => (g.restrictScalars X.L).restrictNormal_commutes A z
    exact ⟨.mk' (fun g => ((g.restrictScalars X.L).restrictNormal A).restrictScalars k) fun g h => AlgEquiv.ext fun z => Subtype.ext (by rw [e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, e]), e⟩
  have c : Continuous ρ := RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun g z => (RestrictedRamification.eventually_algEquiv_apply_eq₃ g z.1).mono fun s e => Subtype.ext ((hρ _ _).trans (e.trans (hρ _ _).symm))
  have ke : Ge X.F = ρ.ker := Subgroup.ext fun g => (mem_fixingSubgroup_iff _).trans ⟨fun h => AlgEquiv.ext fun z => Subtype.ext ((hρ _ _).trans (h _ (mem_algebraicClosure_iff.1 z.2))),
    fun h y m => (hρ g ⟨y, mem_algebraicClosure_iff.2 m⟩).symm.trans (by rw [show ρ g = 1 from h]; rfl)⟩
  have cl : ∀ B : Subgroup X.G, IsClosed (B : Set X.G) → IsClosed (B.map ρ : Set (A ≃ₐ[k] A)) := fun B h => (h.isCompact.image c).isClosed
  generalize hE : (IsScalarTower.toAlgHom k X.L A).fieldRange = E at sn
  have mE : ∀ g, g ∈ E.fixingSubgroup ↔ ∀ y, g (algebraMap X.L A y) = algebraMap X.L A y := fun g => (IntermediateField.mem_fixingSubgroup_iff _ _).trans
    (hE ▸ ⟨fun h y => h _ ⟨y, rfl⟩, by rintro h _ ⟨y, rfl⟩; exact h y⟩)
  have le : ∀ B : Subgroup X.G, B.map ρ ≤ E.fixingSubgroup := by
    rintro B _ ⟨g, -, rfl⟩
    exact (mE _).2 fun y => Subtype.ext ((hρ _ _).trans (g.commutes (algebraMap X.L X.F y)))
  have ix : ((⊤ : Subgroup X.G).map ρ).relIndex E.fixingSubgroup ≠ 0 := by
    obtain ⟨S, a, b⟩ := openImage_empty_top X
    have := IntermediateField.isAlgebraic_adjoin (K := X.L) (S := ((∅ : Finset X.Ω) : Set X.Ω)) (by simp)
    let U := ⨅ z : S, MulAction.stabilizer (A ≃ₐ[k] A) (⟨z, mem_algebraicClosure_iff'.2 (isIntegral_trans _ (a z z.2).isIntegral)⟩ : A)
    have := U.quotient_finite_of_isOpen (by rw [coe_iInf]; exact isOpen_iInter_of_finite fun z => stabilizer_isOpen_of_isIntegral _)
    refine fun o => U.index_ne_zero_of_finite (index_eq_zero_of_relIndex_eq_zero ((inf_relIndex_right U _).symm.trans (relIndex_eq_zero_of_le_left ?_ o)))
    rintro g ⟨u, v⟩
    obtain ⟨τ, e⟩ := exists_ringEquiv_extend_of_isAlgClosed (K := X.Ω) g.toRingEquiv
    obtain ⟨s, m, f⟩ := b (.ofRingEquiv (f := τ) fun y => (e (algebraMap X.L A y)).trans (congrArg Subtype.val ((mE g).1 v y))) (by simp) fun x i =>
      (e ⟨x, _⟩).trans (congrArg Subtype.val (mem_iInf.1 u ⟨x, i⟩))
    exact ⟨s, m, AlgEquiv.ext fun z => Subtype.ext ((hρ _ _).trans ((f _ ((mem_algebraicClosure_iff.1 z.2).tower_top _)).trans (e z)))⟩
  have ie := (k2_of kf_holds (k0_of k0a_holds) subnormalKummerSpanBound_holds l k A ba _ _ sn fun o => nc (by
    have t : E = ⊤ := by rw [← InfiniteGalois.fixedField_fixingSubgroup E, o, IntermediateField.fixedField_bot]
    have := IsAlgClosure.isAlgClosed (K := A) X.L
    exact .of_ringEquiv A _ (RingEquiv.ofBijective (algebraMap X.L A) ⟨RingHom.injective _, fun z => (hE.trans t).ge IntermediateField.mem_top⟩).symm)).1
  refine ⟨_, ac, _, ⟨cl ⊤ isClosed_univ, _, le ⊤, .inl ix, sn⟩, fun o => ix (by rw [o, relIndex_bot_left, Nat.card_eq_zero_of_infinite]), ?_⟩
  rintro _ ⟨s, -, rfl⟩
  exact ⟨s, hρ s⟩
theorem z3_of (p0 : P0) (cz : SubnormalCentralizerTrivial) (et : EquivariantMapExtendsLinearly) : Z3 := by
  intro p n hp X p2 tw c U h z
  obtain ⟨_, kT⟩ := p0 X
  have := hs_gal X.F
  have : IsAlgClosure X.T X.Ω := ⟨inferInstance, .tower_top (K := X.F) _⟩
  have : IsAlgClosed X.kb := IsAlgClosure.isAlgClosed X.L
  let θ := IsAlgClosure.equivOfEquiv X.Ω X.Ω c
  have hθ : ∀ z : X.T, θ z = c z := IsAlgClosure.equivOfEquiv_algebraMap X.Ω X.Ω c
  clear_value θ
  obtain ⟨S, hS⟩ := hs_fin ((U.isOpen.preimage (InfiniteGalois.restrictNormalHom_continuous X.T)).mem_nhds (x := 1) (by rw [Set.mem_preimage, map_one]; exact U.one_mem))
  have H : ∀ g : X.G, (∀ x ∈ S, g x = x) → ∀ z ∈ X.T, g (θ z) = θ (g z) := fun g o z m => by
    have e : ∀ z : X.T, ((AlgEquiv.restrictNormalHom X.T g z : X.T) : X.Ω) = g z := g.restrictNormal_commutes X.T
    rw [hθ ⟨z, m⟩, ← e, ← h _ (hS g o), ← hθ, e]
  have kk : ∀ b : X.kb, θ b ∈ X.kb := fun b => by
    obtain ⟨y, e⟩ := q4_rng X.fg X.kb.val (θ.toRingHom.comp X.kb.val.toRingHom) S (fun s o w b => (H s o _ (kT _ b.2)).trans (congrArg θ (w b))) b
    exact (show (y : X.Ω) = θ b from e) ▸ y.2
  obtain ⟨M, f, le, sM, _, -⟩ := n4_up X.fg S
  obtain ⟨_, _, B, sn, nb, hB⟩ := z3_im (l := p) (.mk X.L X.Ω M f (by rw [hs_tr, ← hs_tr X.F]; exact X.tr)) ℚ_[p] (.inr ⟨.refl _⟩) tw X.ncl
  let τ : X.kb →+* X.kb := (θ.toRingHom.comp X.kb.val.toRingHom).codRestrict X.kb kk
  have cm : ∀ g ∈ B, ∀ x, τ (g x) = g (τ x) := fun g m x => by
    obtain ⟨s, e⟩ := hB g m
    exact Subtype.ext (((congrArg θ (e x)).trans (H (hsC (M1 := X.F) 1 le s) (fun y o => s.commutes ⟨y, sM y o⟩) _ (kT _ x.2)).symm).trans (e (τ x)).symm)
  have : IsAlgClosed (⊤ : Subfield X.kb) := .of_ringEquiv _ _ Subfield.topEquiv.symm
  obtain ⟨σ, hσ⟩ := et p X.kb _ B sn nb X.kb ⊤ (τ.comp (Subfield.subtype _)) fun g m => ⟨g, fun x => ⟨⟨g x, trivial⟩, rfl, cm g m x⟩⟩
  replace hσ : ∀ x, σ x = τ x := fun x => hσ ⟨x, trivial⟩
  obtain rfl := cz p ℚ_[p] X.kb (.inr ⟨.refl _⟩) _ B σ sn nb fun g m => AlgEquiv.ext fun x => (hσ _).trans ((cm g m x).trans (congrArg g (hσ x).symm))
  exact Subtype.ext ((hθ z).symm.trans (z1_core p2 (algebraicClosure_tower_embeds_padicAlgCl galois_tower_basic_holds (pt_gt p ℚ_[p] (.id _) n _ tw)) X.fg X.one X.fin (X.hyp p hp.out) (Set.mem_univ p) S.finite_toSet θ
    (fun x a => (congrArg Subtype.val (hσ ⟨x, mem_algebraicClosure_iff.2 a⟩)).symm) (fun u o y j => H u o y (by rintro ⟨_, v, o, rfl⟩; exact j v o)) z fun u i => z.2 ⟨u, u, i, rfl⟩))
end ProPGrothendieck.Birational₂
