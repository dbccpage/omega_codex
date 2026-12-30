import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers
open ProPGrothendieck.SurfaceActionWeightCriterion

theorem exists_isLocallyConstant_surjective_zmod_pi {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) : ∃ φ : Y.Q →* Multiplicative (Fin Y.g ⊕ Fin Y.g → ZMod p), IsLocallyConstant φ ∧ Function.Surjective φ := by
  have hP : IsPGroup p (Multiplicative (Fin Y.g ⊕ Fin Y.g → ZMod p)) := fun x => ⟨1, by
    rw [pow_one, ← ofAdd_toAdd x, ← ofAdd_nsmul, ofAdd_eq_one]
    ext i; simp⟩
  obtain ⟨φ, ⟨h1, h2, h3⟩, -⟩ := Y.sf.2.2 _ hP (fun i => .ofAdd (Pi.single (.inl i) 1)) (fun i => .ofAdd (Pi.single (.inr i) 1))
    (List.prod_eq_one fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      rw [mul_inv_cancel_comm, mul_inv_cancel])
  refine ⟨φ, h1, fun v => ?_⟩
  have h : ∀ i, Multiplicative.ofAdd (Pi.single i 1) ∈ φ.range := by
    rintro (i | i)
    exacts [⟨_, congrFun h2 i⟩, ⟨_, congrFun h3 i⟩]
  have e : v.toAdd = ∑ i, (v.toAdd i).val • Pi.single i (1 : ZMod p) := by
    ext j; simp only [Finset.sum_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]; simp [Pi.single_apply]
  show v ∈ φ.range
  rw [← ofAdd_toAdd v, e, ofAdd_sum]
  exact prod_mem fun i _ => by rw [ofAdd_nsmul]; exact pow_mem (h i) _

theorem deeperRetractionLayers_holds : DeeperRetractionLayers := by
  intro p _ Y t S ⟨tc, _, z, hz⟩ hS
  obtain ⟨φ, lc, su⟩ := exists_isLocallyConstant_surjective_zmod_pi Y
  have : ∀ i, ∃ s ∈ S.toSubgroup, t s = z i := fun i => by
    have : z i ∈ t.range := by
      rw [← SetLike.mem_coe, hz]; exact subset_closure (Subgroup.subset_closure ⟨i, rfl⟩)
    rwa [← hS] at this
  choose s hs ht using this
  let W := Submodule.span (ZMod p) (Set.range fun i => (φ (s i)).toAdd)
  let H : OpenSubgroup Y.Q := ⟨(AddSubgroup.toSubgroup W.toAddSubgroup).comap φ, lc _⟩
  refine ⟨S ⊓ H, inf_le_left, le_antisymm (Subgroup.map_le_range _ _) fun y hy => ?_, ?_⟩
  · rw [← SetLike.mem_coe, hz] at hy
    have c : IsClosed (((S ⊓ H).toSubgroup.map t : Subgroup Y.Q) : Set Y.Q) := ((S ⊓ H).isClosed.isCompact.image tc).isClosed
    refine closure_minimal (fun x hx => ?_) c hy
    refine (Subgroup.closure_le ((S ⊓ H).toSubgroup.map t)).mpr ?_ hx
    rintro _ ⟨i, rfl⟩
    exact ⟨s i, ⟨hs i, Submodule.subset_span (R := ZMod p) (s := Set.range fun i => (φ (s i)).toAdd) ⟨i, rfl⟩⟩, ht i⟩
  · have pp : p.Prime := Fact.out
    obtain ⟨e, he⟩ := Y.pro (S ⊓ H)
    have h1 : H.toSubgroup.index ≤ (S ⊓ H).toSubgroup.index :=
      Nat.le_of_dvd (he ▸ pow_pos pp.pos e) (Subgroup.index_dvd_of_le (show S ⊓ H ≤ H from inf_le_right))
    have h2 : H.toSubgroup.index = Nat.card ((Fin Y.g ⊕ Fin Y.g → ZMod p) ⧸ W) :=
      (Subgroup.index_comap_of_surjective _ su).trans (AddSubgroup.index_toSubgroup _)
    have h3 := W.finrank_quotient_add_finrank
    have h4 : Module.finrank (ZMod p) W ≤ Fintype.card (Fin Y.g) := finrank_range_le_card _
    have h5 := Y.sf.1
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h2
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h3 h4
    have h6 : 3 ≤ p := by have := pp.two_le; have := Y.odd; omega
    have h7 : 3 ^ 2 ≤ p ^ Module.finrank (ZMod p) ((Fin Y.g ⊕ Fin Y.g → ZMod p) ⧸ W) :=
      (Nat.pow_le_pow_left h6 2).trans (Nat.pow_le_pow_right pp.pos (by omega))
    omega
end ProPGrothendieck.CurveTowers
