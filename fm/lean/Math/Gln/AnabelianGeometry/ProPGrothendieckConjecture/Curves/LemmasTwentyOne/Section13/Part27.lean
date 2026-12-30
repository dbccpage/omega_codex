import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter IntermediateField ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.CurveTowers.U.M
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_finset_class_representatives₂ {A : Type} (c : A → A → Prop) (e : Equivalence c) (o : A) (s : Finset A) : ∃ R : Finset A, o ∈ R ∧ (∀ a ∈ R, (a = o ∨ a ∈ s) ∧ ∀ b ∈ R, c a b → a = b) ∧ ∀ a ∈ s, ∃ b ∈ R, c b a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{o}, by simp, by simp, by simp⟩
  | insert a s _ ih =>
    obtain ⟨R, h1, h2, h3⟩ := ih
    by_cases k : ∃ b ∈ R, c b a
    · exact ⟨R, h1, fun b m => (h2 b m).imp_left (.imp_right Finset.mem_insert_of_mem), Finset.forall_mem_insert .. |>.2 ⟨k, h3⟩⟩
    refine ⟨insert a R, Finset.mem_insert_of_mem h1, ?_, ?_⟩ <;> simp only [Finset.forall_mem_insert, Finset.exists_mem_insert]
    · exact ⟨⟨.inr (Finset.mem_insert_self ..), fun _ => trivial, fun b m i => (k ⟨b, m, e.symm i⟩).elim⟩, fun b m => ⟨(h2 b m).1.imp_right Finset.mem_insert_of_mem, fun i => (k ⟨b, m, i⟩).elim, (h2 b m).2⟩⟩
    · exact ⟨.inl (e.refl a), fun b m => .inr (h3 b m)⟩
theorem exists_md_ge_containing_finset {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {N : Subfield T.KK} (h : IsModelSubfield T N) (B : Finset T.KK) (b : ∀ a ∈ B, a ∈ fx (Qb p) T.af ⊤) : ∃ N' ≥ N, IsModelSubfield T N' ∧ ∀ a ∈ B, a ∈ N' := by
  classical
  obtain ⟨⟨A, h1⟩, h2, h3⟩ := h
  refine ⟨Subfield.closure B ⊔ N, le_sup_right, ⟨⟨B ∪ A, by rw [Finset.coe_union, Set.union_assoc, Subfield.closure_union, ← h1]⟩, le_antisymm (adjoin_le_iff.2 (show _ ≤ (fx (Qb p) T.af ⊤).toSubfield from
    sup_le (Subfield.closure_le.2 b) fun a m => h2.le (subset_adjoin _ _ m))) (h2.ge.trans (adjoin.mono _ _ _ (le_sup_right (a := Subfield.closure (B : Set T.KK)) (b := N)))), ?_⟩,
    fun a m => (le_sup_left (b := N)) (Subfield.subset_closure m)⟩
  let _ := (Subfield.inclusion (le_sup_right (a := Subfield.closure (B : Set T.KK)) (b := N))).toAlgebra
  have : IsScalarTower N ↥(Subfield.closure (B : Set T.KK) ⊔ N) T.KK := .of_algebraMap_eq fun _ => rfl
  exact Normal.tower_top_of_normal N _ _
theorem metabelianQuotients_of : W.W1 → M.LimitCurveAuxiliaryStatement → M.LeadInFunctionFields → M.EllipticLayerLemma → M.EllipticCircleLemma → M.EllipticDiscLemma → M.EllipticLeadLemma → T.B.LeadingTermExists := by
  classical
  intro w1 ab le lw mc mq ml p hp Y T N md r S mk
  obtain ⟨⟨t, t', V, a1, cu⟩, a2⟩ := ab p Y T N md r S mk
  obtain ⟨e, eO, ok⟩ := w1 p Y T t t' (V 0) a1 (cu.1 0).1
  obtain ⟨N', n1, n2, n3⟩ := exists_md_ge_containing_finset md {e.x ⊤, e.y ⊤} fun a m => (ok.2.2 ⊤ le_top).1.le (subset_adjoin _ _ (by simpa using m))
  obtain ⟨ζ, hζ⟩ := ProPGrothendieck.SenTheoryCharts.exists_compatible_primitiveRoots_prime_pow p
  refine ⟨N', n1, n2, fun m m0 𝓨 => ?_⟩
  obtain ⟨R, r1, r2, r3⟩ := exists_finset_class_representatives₂ (PlaceRelationOverLayer T (t.ker ⊓ t'.ker)) ⟨fun _ => conjugatePlaces_refl, conjugatePlaces_symm, conjugatePlaces_trans⟩ (V 0) (𝓨.image fun y => mv T y.2 (V y.1))
  have r4 : ∀ W ∈ R, ∃ i q, W = mv T q (V i) := fun W i => (r2 W i).1.elim (fun o => ⟨0, 1, o.trans ProPGrothendieck.CurveTowers.U.w3_m1.symm⟩) fun o => let ⟨y, _, k⟩ := Finset.mem_image.1 o; ⟨_, _, k.symm⟩
  obtain ⟨τ, τ', σ, d, b1, s1, s2, dR, fr⟩ := le p Y T t t' e a1 ok ζ N R m hζ md (eO ▸ r1) (fun W i => ⟨let ⟨j, q, k⟩ := r4 W i; k ▸ ProPGrothendieck.CurveTowers.U.isPlace_translate_of_isPlace q (cu.1 j).1, (r2 W i).2⟩)
    (fun U u W i W' j => (a2 t t' V a1 cu).2.1 U u W (r4 W i) W' (r4 W' j)) m0
  rw [a1.2.2.2.2, ← b1.2.2.2.2] at ok r3
  refine (fr.and_eventually (eventually_ne_atTop 0)).mono fun x ⟨⟨k, J, n, u, k0, h1, h2, h⟩, x0⟩ => ?_
  obtain ⟨β, ⟨c1, c2⟩, c3⟩ := (((mc p).and (ml p x J)).and self_mem_nhdsWithin).exists
  obtain ⟨a, g, z, v, α, ϖ, X, na, vc, g1, g2, g3, g4, h⟩ := h β c3
  obtain ⟨sz, ci, lead⟩ := h _ rfl
  rw [eO] at dR
  have m1 := Finset.mem_insert_of_mem (b := mv T d (V 0)) r1
  obtain ⟨l, rfl, rfl, rfl, l1, ft⟩ := lw p Y T N' n2 r S mk V τ τ' e cu b1 ok eO σ a ((insert (mv T d (V 0)) R).erase (V 0)) x x0 k k0 s1 s2
    ⟨mv T d (V 0), Finset.mem_erase.2 ⟨fun o => dR (by rwa [o]), Finset.mem_insert_self ..⟩⟩ fun W i => by
      obtain ⟨i, j⟩ := Finset.mem_erase.1 i
      have := ci.2.2.2.1 W
      rw [eO, ← Finset.coe_insert] at this
      obtain ⟨u, -, w⟩ := (this j).resolve_left i
      exact ⟨(Finset.mem_insert.1 j).elim (fun o => ⟨0, d, o⟩) (r4 W), u, fun W' o => w W' (Finset.mem_of_mem_erase o)⟩
  rw [← Finset.coe_insert, Finset.insert_erase m1, Finset.coe_insert] at ft
  rw [Finset.card_erase_of_mem m1, Finset.card_insert_of_notMem dR, Nat.add_sub_cancel] at l1
  rw [eO] at sz ci lead
  have x1 := n3 _ (Finset.mem_insert_self ..)
  have y1 := n3 (e.y ⊤) (by simp)
  obtain ⟨d1, d2⟩ := c1 p Y T N' n2 r S mk V τ τ' e cu b1 ok eO l v ζ a α ϖ _ X rfl na vc hζ x1 y1 ft sz ci
  choose rt hrt using fun c : Qb p => IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  refine ⟨l, rfl, ft.2.2.1, fun y i => ?_, v, _, ζ, fun k => rt^[k] (α * ϖ), X, n, na, vc, hζ, d1, h2, d2 _ rfl fun k => by rw [Function.iterate_succ_apply', hrt],
    mq p β p Y T N' n2 r S mk V τ τ' e cu b1 ok eO l v ζ a α ϖ _ X rfl na vc hζ x1 y1 ft sz ci n g z g1 g2 g3 g4,
    c2 p Y T N' n2 r S mk V τ τ' e cu b1 ok eO l v ζ a α ϖ _ X rfl na vc hζ x1 y1 ft sz ci n u rfl (by rw [h1, ← l1]; rfl) lead⟩
  obtain ⟨W, j, c⟩ := r3 _ (Finset.mem_image_of_mem _ i)
  have k := (a2 τ τ' V b1 cu).2.2 _ (ker_inf_ker_le_level a 0) y.1 y.2
  replace c := conjugatePlaces_mono (ker_inf_ker_le_level a 0) c
  rw [ft.1, ft.2.2.1]
  exact (ft.2.2.2.le (.inr j)).imp (fun o => (k 0 1).1 (by rwa [ProPGrothendieck.CurveTowers.U.w3_m1, ← o])) fun ⟨m, o, f⟩ => ⟨m, o, (k _ _).1 (f ▸ c)⟩
end ProPGrothendieck.CurveTowers.U
