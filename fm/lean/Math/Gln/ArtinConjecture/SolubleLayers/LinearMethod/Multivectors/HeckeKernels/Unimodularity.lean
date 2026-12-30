import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.CongruenceSubgroupMeans
namespace ArtinSoluble.L.Multivectors.HeckeKernels
open Matrix Subgroup
variable {K G : Type} [Field K] [CharZero K] {N : ℕ} [Group G]

theorem char_zero (χ : GL (Fin N) K → ℝ) (mul : ∀ a b, χ (a * b) = χ a + χ b) (cen : ∀ a, (∀ b, a * b = b * a) → χ a = 0) (g) : χ g = 0 := by
  obtain _ | N := N
  · exact cen _ fun _ => Subsingleton.elim _ _
  have conj {a b} (c : GL (Fin (N + 1)) K) (e : c * a = b * c) : χ a = χ b := by have := congrArg χ e; simp only [mul] at this; linarith
  obtain ⟨D, hD⟩ : ∃ D : (Fin (N + 1) → Kˣ) →* GL (Fin (N + 1)) K, ∀ d, (D d).1 = diagonal fun i => (d i).1 :=
    ⟨(Units.map (diagonalRingHom _ K).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom, fun _ => rfl⟩
  refine diagonal_transvection_induction_of_det_ne_zero (fun M => ∀ g : GL _ K, g.1 = M → χ g = 0) g.1 g.det.ne_zero (fun d n g e => ?_) (fun t g e => ?_) (fun A B a b h k g e => ?_) g rfl
  · obtain ⟨d, rfl⟩ : ∃ d, D d = g := ⟨fun i => .mk0 (d i) (by simp [Finset.prod_eq_zero_iff] at n; exact n i), Units.ext ((hD _).trans e.symm)⟩
    have sum (s : Finset (Fin (N + 1))) : χ (D (∏ j ∈ s, fun i => d (i + j))) = s.card * χ (D d) := by
      induction s using Finset.cons_induction with
      | empty => simpa using cen 1
      | cons j s n ih =>
        rw [Finset.prod_cons, map_mul, mul, ih, Finset.card_cons, conj (a := D d) (b := D fun i => d (i + j))
          (.mkOfDetNeZero ((Equiv.addRight j).permMatrix K) (by simp)) (by ext; simp +contextual [hD])]
        push_cast; ring
    have := sum .univ
    rw [cen _ fun b => by ext; simp [hD, show ∀ i, ∏ j, (d (i + j)).1 = ∏ j, (d j).1 from fun i => Equiv.prod_comp (Equiv.addLeft i) (d · |>.1), mul_comm]] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by positivity)
  · simpa [mul] using conj (a := g) (b := g * g) (D fun i => if t.i = i then .mk0 2 two_ne_zero else 1) <| by
      ext i j
      simp only [Units.val_mul, e, hD, TransvectionStruct.toMatrix, transvection_mul_transvection_same _ _ t.hij, diagonal_mul, mul_diagonal]
      have := t.hij
      simp [transvection, one_apply, single_apply, apply_ite Units.val]; grind
  · rw [show g = .mkOfDetNeZero A a * .mkOfDetNeZero B b from Units.ext e, mul, h _ rfl, k _ rfl, add_zero]

def cj (g : G) (H : Subgroup G) : Subgroup G := H.comap (MulAut.conj g).toMonoidHom
@[simp] theorem mem_conjugate_iff₂ {g x : G} {H} : x ∈ cj g H ↔ g * x * g⁻¹ ∈ H := .rfl

theorem avg_inv {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℂ_[p] M] {f : G → M} (h : Periodic f) : avg p (f ·⁻¹) = avg p f := by
  have := Fintype.ofFinite (G ⧸ (periods f).normalCore)
  rw [avg_eq (normalCore_le (periods f)), avg_eq (U := (periods f).normalCore) fun u m g => by simpa [mul_assoc] using (periods f).normalCore.inv_mem m g g⁻¹]
  exact congrArg _ (Fintype.sum_equiv (.inv _) _ _ fun q => by rw [← apply_out (normalCore_le (periods f))]; simp)

variable [TopologicalSpace G] [IsTopologicalGroup G]
abbrev IsOpenCompact₂ (H : Subgroup G) : Prop := IsOpen (H : Set G) ∧ IsCompact (H : Set G)

theorem index_ne {A B : Subgroup G} (a : IsOpen (A : Set G)) (b : IsCompact (B : Set G)) : A.relIndex B ≠ 0 :=
  have : CompactSpace B := isCompact_iff_compactSpace.1 b
  have := quotient_finite_of_isOpen _ (B.subgroupOf_isOpen A a)
  index_ne_zero_of_finite

noncomputable def lg (A B : Subgroup G) : ℝ := .log (A.relIndex B) - .log (B.relIndex A)

theorem logIndex_add₂ {A B C : Subgroup G} (a : IsOpenCompact₂ A) (b : IsOpenCompact₂ B) (c : IsOpenCompact₂ C) : lg A C = lg A B + lg B C := by
  obtain ⟨D, o, da, db, dc⟩ : ∃ D : Subgroup G, IsOpen (D : Set G) ∧ D ≤ A ∧ D ≤ B ∧ D ≤ C := ⟨A ⊓ (B ⊓ C), a.1.inter (b.1.inter c.1), by simp only [← le_inf_iff, le_rfl]⟩
  have key {A B} (a : IsOpenCompact₂ A) (b : IsOpenCompact₂ B) (l : D ≤ A) : Real.log (A.relIndex B) = .log (D.relIndex B) - .log (D.relIndex (A ⊓ B)) := by
    have e := relIndex_inf_mul_relIndex D A B
    rw [inf_eq_left.2 l] at e
    have := mul_ne_zero_iff.1 (e.trans_ne (index_ne o b.2))
    simp [← e, Real.log_mul, this]
  simp only [lg, key a b da, key a c da, key b a db, key b c db, key c a dc, key c b dc, inf_comm]; ring

theorem relIndex_conjugate_eq [TopologicalSpace K] [IsTopologicalRing K] {H J : Subgroup (GL (Fin N) K)} (h : IsOpenCompact₂ H) (j : IsOpenCompact₂ J) {g} (l : H ≤ J) (l' : cj g H ≤ J) :
    (cj g H).relIndex J = H.relIndex J := by
  have co g : IsOpenCompact₂ (cj g H) := let e := (Homeomorph.mulLeft g).trans (.mulRight g⁻¹); ⟨h.1.preimage e.continuous, e.isCompact_preimage.2 h.2⟩
  have := logIndex_add₂ (co g) h j
  rw [char_zero (fun g => lg (cj g H) H) (fun a b => ?_) (fun a c => ?_) g] at this
  · exact Nat.cast_injective (Real.log_injOn_pos (by simpa [Nat.pos_iff_ne_zero] using index_ne (co g).1 j.2) (by simpa [Nat.pos_iff_ne_zero] using index_ne h.1 j.2)
      (by simpa [lg, relIndex_eq_one.2 l, relIndex_eq_one.2 l'] using this))
  · rw [logIndex_add₂ (co _) (co b) h, show cj (a * b) H = cj b (cj a H) by ext1; simp [mul_assoc]]
    have e A B : (cj b A).relIndex (cj b B) = A.relIndex B := by rw [cj, relIndex_comap, cj, map_comap_eq_self_of_surjective (MulAut.conj b).surjective]
    simp only [lg, e]
  · rw [show cj a H = H by ext1; simp [c], lg, sub_self]

end ArtinSoluble.L.Multivectors.HeckeKernels
