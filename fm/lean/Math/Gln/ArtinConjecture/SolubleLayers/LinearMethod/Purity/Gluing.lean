import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingTower
namespace ArtinSoluble.L.Purity₂.PreBlocks.Tower
variable {k Γ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Γ] {B : Blocks k Γ} {N L L₁ L₂ : Subgroup Γ} {χ ν : Γ → kˣ}
  {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {h b : B.S}

theorem gaussian (B : Blocks k Γ) (L : Subgroup Γ) : ∃ n : ℕ, ∀ (N χ F) (T : Set B.S) (h : B.S), B.Tower N L χ F → ⁅L, L⁆ ≤ N →
    Odd (N.relIndex L) → n ≤ N.relIndex L → (∀ s : B.S, NonSplit N L s) → (∀ x, Inv N x → B.PureAt N χ h (F N 1) x) →
    (∀ η, CharOf N L η → ∀ s ∈ T, B.Coupled L (F L η) s h) → B.Gaussian L χ T (F L 1) := by
  classical
  have c1 : ∀ N, CharOf N L (1 : Γ → kˣ) := fun _ => ⟨by simp [IsChar], fun _ _ => rfl⟩
  by_cases fin : L.FiniteIndex
  swap; · exact ⟨0, fun N χ F _ _ t => (fin (t.isForm L 1 t.galois.1 .refl (c1 N)).finite).elim⟩
  have := B.finite
  let Q := MulAction.orbitRel.Quotient L B.X
  have : Fintype Q := .ofFinite _
  have rep : ∀ r : B.X, ∃ (q : Q) (l : L), l.1 • q.out = r := fun r => ⟨⟦r⟧, (MulAction.orbitRel L B.X).symm' (Quotient.mk_out r)⟩
  obtain ⟨n, hn⟩ := B.bound L fin
  refine ⟨Fintype.card Q + n * Fintype.card Q, fun N χ F T h t ab odd big ns pure cp x hx ne => ?_⟩
  have le := t.galois.1
  have hχ : IsChar L χ := by simpa using (t.isForm L 1 le .refl (c1 N)).isChar
  obtain ⟨a, b, c, A, hA⟩ := Coords.exists_basis hχ T
  have hb : b ≤ Fintype.card Q := by
    suffices LinearIndependent k fun i (q : Q) => A.φ i q.out by simpa using this.fintype_card_le_finrank
    refine Fintype.linearIndependent_iff.2 fun u z => Fintype.linearIndependent_iff.1 hA.indφ u (funext fun r => ?_)
    obtain ⟨q, l, rfl⟩ := rep r
    simpa [fun i => (A.isRow i).eig l l.2, mul_left_comm (u _), ← Finset.mul_sum] using congrFun z q
  have hc : c ≤ n * Fintype.card Q := by
    have : ∀ j, ∃ q : Q, B.IsCol L χ (B.slot q.out) (A.e j) := fun j => by
      obtain ⟨r, e⟩ := B.slot_surj (A.slot (A.c j))
      obtain ⟨q, l, rfl⟩ := rep r
      exact ⟨q, (A.isCol j).mem, (A.isCol j).eig, fun r n => (A.isCol j).on r fun ⟨g, m, z⟩ =>
        n ⟨_, mul_mem m l.2, by rw [mul_smul, ← B.slot_smul, e, z]⟩⟩
    choose ρ hρ using this
    refine (Finset.card_fin c).ge.trans (Finset.card_le_mul_card_image_of_maps_to (f := ρ) (fun _ _ => Finset.mem_univ _) n fun q _ => ?_)
    let W : Submodule k B.Pt := .span k {e | B.IsCol L χ (B.slot q.out) e}
    let v (j : {j // ρ j = q}) : W := ⟨A.e j, Submodule.subset_span (by simpa [j.2] using hρ j)⟩
    have li : LinearIndependent k v := .of_comp W.subtype (by exact hA.linearIndependent₂.comp _ Subtype.val_injective)
    have := li.cardinal_le_rank.trans (hn χ hχ _)
    simpa [Fintype.card_subtype] using this
  have G := Glue.core (h := h) t le_rfl le (inf_eq_right.2 le) le_rfl ab (sup_eq_left.2 le) odd ns (c1 N) A.slot (Sum.elim A.r A.c)
    (by simp; omega) (fun _ _ _ _ => rfl) (fun x m => by rw [mul_one]; exact pure x (Glue.org_le_pts le_rfl m)) (fun a ω ch => by
      obtain ⟨x, y, z, hx, hy, hz, p, q, n⟩ := cp ω ch _ (hA.mem a)
      obtain ⟨d, hd, e⟩ := Glue.exists_mem_dirs_mix_eq (t.isForm L ω le .refl ch) hx hz hy p
      exact ⟨x, z, hx, hz, q, d, hd, by rwa [one_mul, Glue.symm', ← e, Glue.symm']⟩) hx (Sum.elim A.φ 0) (Sum.elim 0 A.e)
    (Sum.forall.2 ⟨A.isRow, fun _ => ⟨by simp [Eig], fun _ _ => rfl⟩⟩) (Sum.forall.2 ⟨fun _ => ⟨zero_mem _, by simp [Eig], fun _ _ => rfl⟩, A.isCol⟩)
  obtain ⟨G, hG⟩ := Lin.isGaussian_iff.1 G 0 (fun _ _ _ => rfl) (by simpa)
  refine (hA.exists_lifts (M := G.toBlocks₂₁) fun w bl => ?_).imp fun _ => And.left
  have := hG (.fromBlocks 0 w 0 0) (by rintro (i | i) (j | j) n <;> first | rfl | exact bl i j n)
  rw [← G.fromBlocks_toBlocks, ← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add] at this
  simpa [Glue.lc, Coords.pt] using this

theorem transfer (t : B.Tower N L χ F) (le₁ : L₁ ≤ L) (le₂ : L₂ ≤ L) (hN : N ≤ L₁ ⊓ L₂) (ab : ⁅L, L⁆ ≤ L₁ ⊓ L₂) (sup : L₁ ⊔ L₂ = L)
    (odd : Odd (L₂.relIndex L)) (ne : L₂ ≠ L) (ns : ∀ s : B.S, NonSplit (L₁ ⊓ L₂) L s) (hν : CharOf N L₁ ν) (triv : SameAt L₁ b ν 1)
    (hb : b ∉ orb L h)
    (pure : ∀ x y, Inv L₂ x → Inv (L₁ ⊓ L₂) y → B.VanishesOutsideSlots (orb L h) y → B.PureAt (L₁ ⊓ L₂) (χ * ν) h (F (L₁ ⊓ L₂) ν) (x + y))
    (c : ∀ ω, CharOf L₂ L ω → ∃ x y, Inv L x ∧ Inv L₁ y ∧ B.VanishesOutsideSlots (orb L h) y ∧ ∃ d ∈ B.dirs L (χ * ω) {b}, mix (F L₁ (ν * ω)) x d y ≠ 0)
    {x} (hx : Inv L x) : B.PureAt L χ b (F L₁ ν) x := by
  intro φ φ' e e' p p' q q'
  obtain ⟨K, A, C, G⟩ := Glue.core (h := h) t le₁ le₂ rfl hN ab sup odd ns hν (fun _ => b) (fun _ : Fin 2 => ())
    ((Nat.two_le_iff _).2 ⟨odd.pos.ne', fun e => ne (le₂.antisymm (Subgroup.relIndex_eq_one.1 e))⟩) (fun _ => triv)
    (fun _ m => by obtain ⟨x, a, y, b, rfl⟩ := Submodule.mem_sup.1 m; exact pure x y a b.1 b.2) (fun _ => c) hx ![φ, φ'] ![e, e']
    (Fin.forall_fin_two.2 ⟨p, p'⟩) (Fin.forall_fin_two.2 ⟨q, q'⟩)
  replace G := fun w => G w fun _ _ n => (n rfl).elim
  have := And.intro (And.intro (G 0) (G 1)) fun i j => G (.single i j 1)
  simp [Glue.lc, Fin.forall_fin_two, Matrix.det_fin_two, ← add_assoc] at this
  simp only [defect, mix, this]; ring

end ArtinSoluble.L.Purity₂.PreBlocks.Tower
