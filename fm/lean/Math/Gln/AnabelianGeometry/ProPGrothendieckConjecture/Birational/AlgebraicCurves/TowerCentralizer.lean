import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.ClosureEmbedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.Basic

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField ProPGrothendieck.HyperbolicCurves
theorem z1_core {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)} {p : ℕ} [Fact p.Prime] {P : Set ℕ}
    (p2 : p ≠ 2) (ι : Nonempty (AlgebraicClosure K →+* PadicAlgCl p)) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (na : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p})
    (pP : p ∈ P) {S : Set Ω} (fS : S.Finite) (θ : Ω ≃+* Ω) (hθ : ∀ x, IsAlgebraic K x → θ x = x)
    (H : ∀ u : Ge L, (∀ x ∈ S, u.1 x = x) → ∀ z, (∀ u ∈ NuS L C P, u.1 z = z) → u.1 (θ z) = θ (u.1 z)) (z : Ω) (hz : ∀ u ∈ NuS L C P, u.1 z = z) : θ z = z := by
  obtain ⟨T, hT⟩ := id f
  let M := adjoin K (insert z (T : Set Ω))
  have h : L ≤ M := hT.ge.trans (adjoin.mono _ _ _ (Set.subset_insert _ _))
  have g : M.FG := fg_adjoin_of_finite (T.finite_toSet.insert z)
  have zM : z ∈ M := subset_adjoin _ _ (Set.mem_insert _ _)
  have fx : ∀ u ∈ NuS L C P, ∀ x ∈ M, u.1 x = x := fun u hu => hs_fix u.1 fun x hx => hx.elim (fun e => e ▸ hz u hu) fun e => u.1.commutes ⟨x, hT.le (subset_adjoin _ _ e)⟩
  have := hs_alg h
  obtain ⟨k1, -, -, k2, -⟩ := kl_main p P K Ω L M h C _ f g d c rfl
  refine fixes_tower_of_trivial_on_open_subgroup fixed_tower_holds p2 ι g (by rw [hs_tr, ← hs_tr L, d]) k1 (exists_commutator_notMem_extension fixed_tower_holds p2 ι f d c na h g le_rfl) fS θ hθ (fun u hu => ?_) z fun u _ => u.1.commutes ⟨z, zM⟩
  let u' : Ge L := ⟨hsC (M1 := L) 1 h u.1, (hs_mem _).2 ((hs_mem u.1).1 u.2)⟩
  let v : Ge L := ⟨.ofRingEquiv (f := θ.trans (u'.1.toRingEquiv.trans θ.symm)) fun x => θ.symm_apply_eq.2 ((H u' hu x fun s _ => s.1.commutes x).trans (congrArg θ (u'.1.commutes x))),
    (hs_mem _).2 fun x a => θ.symm_apply_eq.2 (by rw [hθ x a]; exact (congrArg u'.1 (hθ x a)).trans ((hs_mem _).1 u'.2 x a))⟩
  have m : v * u'⁻¹ ∈ NuS L C P := (nuS_normal₂ P).mem_comm (mem_unramifiedKernel_of_fixes_fixedField_via_galois f d c _ fun x a => u'.1.symm_apply_eq.2 (θ.symm_apply_eq.2 (H u' hu x a)))
  let n : Ge M := ⟨hsU _ (fx _ m), (hs_mem _).2 ((hs_mem _).1 (v * u'⁻¹).2)⟩
  refine ⟨n * u, fun x => ?_, by rw [mul_inv_cancel_right]; exact (k2 n _ fun _ => rfl).2 pP fx m⟩
  show u'.1 (θ x) = θ ((v * u'⁻¹ * u').1 x)
  rw [inv_mul_cancel_right]
  exact (θ.apply_symm_apply _).symm
theorem z1_of (w0 : W0) : Z1 := by
  rintro X μ ν ⟨p, n, hp, p2, gt⟩ ⟨S, h⟩
  obtain ⟨_, kb, -, e⟩ := w0 X
  obtain ⟨φ, a⟩ := (e μ).1
  obtain ⟨ψ, b⟩ := (e ν).1
  obtain ⟨T, hT⟩ := X.fg
  have al : ∀ (ρ : X.A) x, IsAlgebraic X.L x → ρ x = x := fun ρ x i => ρ.commutes ⟨x, mem_algebraicClosure_iff.2 i⟩
  refine Subtype.ext (RingHom.ext fun z => Subtype.ext ((a z).symm.trans ((ψ.symm_apply_eq.1 ?_).trans (b z))))
  refine z1_core p2 (algebraicClosure_tower_embeds_padicAlgCl galois_tower_basic_holds gt) X.fg X.one X.fin (X.hyp p hp.out) (Set.mem_univ p) ((T.finite_toSet.union (S.finite_toSet.image Subtype.val)).image ψ.symm) (ψ⁻¹ * φ).toRingEquiv (al _)
    (fun u i y j => ?_) z fun u i => z.2 ⟨u, u, i, rfl⟩
  let t : X.A := ψ * .ofRingEquiv (f := u.1.toRingEquiv) (fun x => (hs_mem _).1 u.2 x (mem_algebraicClosure_iff.1 x.2)) * ψ⁻¹
  have t1 : ∀ x ∈ (T : Set X.Ω) ∪ Subtype.val '' (S : Set X.T), t x = x := fun x o => (congrArg ψ (i _ ⟨x, o, rfl⟩)).trans (ψ.apply_symm_apply x)
  let g : X.G := hsU t (hT ▸ hs_fix t fun x o => t1 x (.inl o))
  have r : ∀ x : X.T, (g.restrictNormal X.T x : X.Ω) = t x := g.restrictNormal_commutes X.T
  obtain ⟨s, q⟩ := h (g.restrictNormal X.T) (fun x o => Subtype.ext ((r x).trans (t1 _ (.inr ⟨x, o, rfl⟩)))) fun x o =>
    Subtype.ext ((r x).trans (t.commutes ⟨x, (kb x).1.1 (o.algHom (algebraMap X.T X.Ω).toIntAlgHom)⟩))
  let y' : X.T := ⟨y, by rintro ⟨_, v, o, rfl⟩; exact j v o⟩
  have q1 := congrArg Subtype.val (q y').1
  have q2 := congrArg Subtype.val (q y').2
  rw [r, ← a, ← a] at q1
  rw [r, ← b, ← b] at q2
  replace q2 : (s y' : X.Ω) = u.1 y := ψ.injective (q2.trans (congrArg (fun x => ψ (u.1 x)) (ψ.symm_apply_apply y)))
  exact ψ.eq_symm_apply.2 (q1.symm.trans (congrArg φ q2))
end ProPGrothendieck.Birational₂
