import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.FormalNeighbourhood.LocalCohomology
import Gln.GaussianModel.Ramanujan.Laminations.Operators.InfiniteRoot

noncomputable section

namespace ArthurParameters.Near

open RamanujanBound Variety Covering Filter

variable {k : Type} [Field k] [PerfectField k] {X : Variety k} [X.Projective] (p : ℕ) [hp : Fact p.Prime] [CharP k p] {Γ : Type} [Group Γ]
  {C : X.Covering Γ} (sm : X.SmoothAlong C.I) {M : X.Mod} (flat : X.FlatOn .univ M) (reg : M.IsRegular) {J : Ideal X.A} {y : X.Point}

include sm

theorem exists_inf (hy : y ∈ C.Z) (J J' : Ideal X.A) : ∃ t : X.Form, t.val ∉ y.ideal ∧
    ∀ e, ∀ a ∈ J.map (X.frobenius p e).ring ⊓ J'.map (X.frobenius p e).ring, t.val ^ p ^ e * a ∈ (J ⊓ J').map (X.frobenius p e).ring := by
  obtain ⟨d, B, hs⟩ := y.exists_coneBasis p (sm.regular y hy)
  refine ⟨B.s, hs, fun e a h => ?_⟩
  have θ α {J : Ideal X.A} {a} (h : a ∈ J.map (X.frobenius p e).ring) (b) : (B.dual e).θ α (a * b) ∈ J := by
    induction h using Submodule.span_induction generalizing b with
    | mem _ h => obtain ⟨a, h, rfl⟩ := h; rw [frobenius_ring, FrobDual.θ_mul]; exact J.mul_mem_right _ h
    | zero => simp
    | add _ _ _ _ h k => rw [add_mul, map_add]; exact add_mem (h _) (k _)
    | smul r a _ h => rw [smul_eq_mul, mul_comm r, mul_assoc]; exact h _
  rw [← mul_one a, ← (B.dual e).sum_θ]
  exact sum_mem fun α _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (X.frobenius p e).ring ⟨θ α h.1 1, θ α h.2 1⟩)

include flat reg

theorem exists_witness (hy : y ∈ C.Z) (J : Ideal X.A) [X.Homog J] (l g : X.G) : ∃ t : X.Form, t.val ∉ y.ideal ∧ ∀ᶠ e in atTop, ∀ m ∈ M.deg (p ^ e • l + g),
    ∀ u : X.Form, u.val ∉ y.ideal → u.val • m ∈ (J.map (X.frobenius p e).ring • ⊤ : Submodule X.A M) →
      t.val ^ p ^ e • m ∈ (J.map (X.frobenius p e).ring • ⊤ : Submodule X.A M) :=
  let ⟨_, hs, H⟩ := LeafTransversalData.exists_witness p sm hy J
  ((tame_modIdeal flat reg (sm.regular y hy) J 0).colon flat hs l g).imp fun _ => .imp_right fun h => h.mono fun e h m hm u hu => h m hm _ (H e · u hu)

theorem exists_piece [X.Homog J] (z : X.zeros J ⊆ C.Z) (y : X.Point) (l g : X.G) : ∃ s : X.Form, s.val ∉ y.ideal ∧ ∀ᶠ e in atTop, ∀ T : C.Piece,
    X.zeros J ⊆ T.base → ∀ φ ∈ C.formal M (p ^ e • l + g), ∃ m ∈ M.deg (p ^ e • s.deg + (p ^ e • l + g)),
      s.val ^ p ^ e • φ - C.toGerms m ∈ C.vanish M T (J.map (X.frobenius p e).ring) := by
  by_cases hy : y ∈ X.zeros J
  swap
  · exact (exists_form hy).imp fun s h => ⟨h.2, .of_forall fun e T _ φ _ => ⟨0, zero_mem _, by
      simpa using smul_mem_vanish (Ideal.mem_map_of_mem (X.frobenius p e).ring h.1) φ⟩⟩
  refine (tame_modIdeal (p := p) flat reg (sm.regular y (z hy)) J 1 l g).imp fun s => .imp_right fun h => h.mono fun e h T base φ f => ?_
  rw [← X.zeros_map_frobenius p e] at base
  have flat := flat.mono (Set.subset_univ C.Z)
  obtain ⟨m, q⟩ := (Submodule.Quotient.mk_surjective _).exists.1 (h _ (res_mem flat base f))
  exact ⟨_, M.proj_mem _ m, numerator_proj flat base f (X.pow_mem s.mem _) ((smul_res_eq_iff flat base f).1 q.symm)⟩

theorem exists_near [X.Homog J] (z : X.zeros J ⊆ C.Z) (y : X.Point) (l g : X.G) : ∃ s : X.Form, s.val ∉ y.ideal ∧ ∀ᶠ e in atTop, ∀ γ,
    ∀ φ ∈ C.formal M (p ^ e • l + g), ∃ m ∈ M.deg (p ^ e • s.deg + (p ^ e • l + g)),
      s.val ^ p ^ e • φ - C.toGerms m ∈ C.vanishNear M y γ (J.map (X.frobenius p e).ring) := by
  by_cases hy : y ∈ C.Z
  swap; · exact ⟨1, y.ideal.one_notMem, .of_forall fun _ _ _ _ => ⟨0, zero_mem _, mem_vanishNear.2 fun _ z l => (hy (le_trans (α := Ideal X.A) z l)).elim⟩⟩
  revert J
  refine @fun J _ z => C.ideal_induction (P := fun J _ => ∃ s : X.Form, s.val ∉ y.ideal ∧ ∀ᶠ e in atTop, ∀ γ, ∀ φ ∈ C.formal M (p ^ e • l + g),
    ∃ m ∈ M.deg (p ^ e • s.deg + (p ^ e • l + g)), s.val ^ p ^ e • φ - C.toGerms m ∈ C.vanishNear M y γ (J.map (X.frobenius p e).ring)) (fun J _ T base => ?_) ?_ J z
  · refine (exists_piece p sm flat reg (base.trans T.base_subset) y l g).imp fun s => .imp_right fun h => h.mono fun e h γ φ f => ?_
    obtain ⟨ε, l⟩ := T.exists_vanish_le (M := M) y γ
    exact (h (ε • T) (by simpa) φ f).imp fun _ h => ⟨h.1, l _ (by simpa) h.2⟩
  rintro J J' _ _ z z' ⟨s, hs, H⟩ ⟨s', hs', H'⟩
  obtain ⟨t, ht, w⟩ := exists_witness p sm flat reg hy (J ⊔ J') ((s' * s).deg + l) g
  obtain ⟨u, hu, inf⟩ := exists_inf p sm hy J J'
  refine ⟨t * (s' * s), y.isPrime.mul_notMem ht (y.isPrime.mul_notMem hs' hs), ?_⟩
  filter_upwards [H, H', w] with e H H' w γ φ f
  obtain ⟨⟨m, hm, v⟩, m', hm', v'⟩ := H γ φ f, H' γ φ f
  have a := Submodule.smul_mem _ (s'.val ^ p ^ e) v
  have b := Submodule.smul_mem _ (s.val ^ p ^ e) v'
  rw [smul_sub (A := C.Germs _), ← mul_smul, ← map_smul, ← mul_pow] at a b
  rw [mul_comm] at b
  rw [Ideal.map_sup, smul_add, add_assoc] at w
  rw [Form.deg_mul, smul_add, add_assoc, Form.val_mul, mul_pow, mul_smul]
  exact (exists_numerator_inf (flat.mono (Set.subset_univ _)) (smul_mem_formal (X.pow_mem (s' * s).mem (p ^ e)) f rfl) (by simpa) (by simpa)
    (M.smul_mem' (X.pow_mem s'.mem _) hm (by rw [Form.deg_mul]; module)) (M.smul_mem' (X.pow_mem s.mem _) hm' (by rw [Form.deg_mul]; module)) a b (t ^ p ^ e) w).imp
    fun _ h => ⟨h.1, vanishNear_le (u ^ p ^ e) (mt (y.isPrime.mem_of_pow_mem _) hu) (inf e) h.2⟩

end ArthurParameters.Near
