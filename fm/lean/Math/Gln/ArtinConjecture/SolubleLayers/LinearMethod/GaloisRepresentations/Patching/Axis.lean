import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerVanishing.AxisExpansion
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.WideTori
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Lev D.K} {X : ArtinSoluble.R.Slice D.toR} [X.Principal]
  {R : Type} [CommRing R] [IsLocalRing R] [Algebra (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) R]

theorem Sys.IsTrue.isKur {θ : Sys D X.Λ} (h : θ.IsTrue) (hX : HeckeLaws X) (hH : θ.H = X.H) (hS : D.IsGoodModulus S.S) (hne : (S.S \ pPlaces p).Nonempty)
    (x : 𝔸 D.B X.Λbar S →+* R) (hj : ∀ a : Iwasawa X.Λbar (Torus D.K.toSubgroup S.S), x (algebraMap _ _ a) = algebraMap _ R a) :
    ∃ c : Fin (half D.K (ZMod p)) → _, Indep (K := D.K) (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) ((axisRep S X θ.b).map x) c ∧
      ∀ (n : ℕ) (Q : Fin n → Marked p) (ℓ : Fin n → ZMod p → R),
        θ.Through (x.comp (Fix.push D.B S S le_rfl subset_rfl (Ideal.Quotient.mk X.𝔓))) Q →
        (∀ i, IsLineMat 1 ((axisRep S X θ.b).map x (inK D.K (Q i).φ)) (ℓ i) 0 0) →
        ∀ M : LModel (K := D.K) (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) ((axisRep S X θ.b).map x) S.S Q,
          ∃ u : Rˣ, θ.IsKurihara₂ (x.comp (Fix.push D.B S S le_rfl subset_rfl (Ideal.Quotient.mk X.𝔓))) Q (u • M.num Q ℓ c) := by
  obtain ⟨c, hc, H⟩ := SelmerVanishing.expands h hS hne x hj
  refine ⟨c, hc, fun n Q ℓ t hℓ M => ?_⟩
  have np (i) : (Q i).w ∉ D.pR := fun m => t.not_mem i (Set.union_subset hS.pPlaces_subset hS.R_subset m)
  have gd : ∀ w ∈ primes D.K Q, D.Good w ∧ w.IsDeep D.K := fun w m => by
    obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 m
    exact ⟨(D.good_smul (D.K_le_F hg)).2 (t.good i), (t.deep i).deep.smul hg⟩
  obtain ⟨T, le, hT, -, free, un⟩ := exists_tame x (T := ⟨_, Bundle.level S.level Q⟩) (Q := Q)
    ⟨⟨Bundle.level S.level Q, fun _ m => .inl (hS.R_subset m)⟩, fun w m a => m.elim (hS.good w · a) fun m => (gd w m).1,
      fun w m a => m.elim (hS.deep w · a) fun m => (gd w m).2⟩ Set.subset_union_left
    ⟨t.deep, fun i m => np i (.inl m), t.inj⟩ System.mem_add S.level.toIsPrimeSet
  have k : S.S ⊆ T.S := Set.subset_union_left.trans le
  have tm : ∀ w ∈ T.S \ (S.S ∪ primes D.K Q), w ∉ pPlaces p := fun w m a => m.2 (.inl (hS.pPlaces_subset a))
  have thru (i) : x (univ D.B X.Λbar S (inK D.K (Q i).φ)) = 1 := by
    simpa [chi, Fix.push_univ] using congrArg Units.val (t.through i)
  obtain ⟨u, ex⟩ := H n Q ℓ t.toIsNew hℓ thru (fun i => by
      rw [MatRep.twist_apply, ← D.map_branch (Ideal.Quotient.mk X.𝔓), t.branch, Units.val_one, map_one, one_smul,
        ← hX.H_axis _ (np i) _ (by rw [Bundle.coe_φ (t.deep i)]; exact (t.deep i).isFrob), eval_one_map, ← hH, t.root, map_zero])
    T le (fun w m => ⟨hT.deep w m.1 (tm w m), fun φ hφ => by
      rw [SelmerVanishing.axisRep_map, ← System.eval₂_charpolyRev, ← hom_eval₂]
      exact ((un w m).2 φ hφ).2 _ (by rw [coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev])⟩) M
  obtain ⟨d, hd⟩ := t.exists_isKur
  have ex' := (hd T k hT fun i => le (System.mem_add i)).push (SelmerVanishing.bar T X) (x.comp (lower D.B k))
    fun a => congrArg x (SelmerVanishing.lower_bar k a)
  obtain ⟨v, hv⟩ : IsUnit (x.comp (SelmerVanishing.bar S X) (θ.eul S (T.S \ (S.S ∪ primes D.K Q)))) := by
    refine finprod_mem_induction (s := {v : MulAction.orbitRel.Quotient D.K.toSubgroup (Place p) | v.out ∈ T.S \ (S.S ∪ primes D.K Q)})
      (fun a => IsUnit (x.comp (SelmerVanishing.bar S X) a)) (by simp) (fun _ _ a b => by rw [map_mul]; exact a.mul b) fun w m => ?_
    have fr := Classical.epsilon_spec (w.out.exists_isFrob D.K)
    rw [RingHom.comp_apply, Fix.push_at]
    refine ((un _ m).2 _ (by rwa [inK_of_mem fr.1])).2 _ ?_
    rw [coeff_map, comp_C_mul_X_coeff]
    simp [θ.normRel.coeff_zero _ (fun a => m.2 (.inl (hS.R_subset a))) (hT.good _ m.1 (tm _ m)) (hT.deep _ m.1 (tm _ m))]
  simp only [map_sub, map_one, Fix.push_univ, ← hv] at ex'
  have e : u • M.num Q ℓ c = v • d := SelmerVanishing.expansion_unique (fun _ => free.free fun i => by
    simp [Units.ext_iff, chi, Fix.push_univ, thru, SelmerVanishing.univ_τ (t.deep i) (t.not_mem i)]) ex ex'
  exact ⟨v⁻¹ * u, by rwa [mul_smul, e, inv_smul_smul]⟩

end ArtinSoluble.L.Rep
