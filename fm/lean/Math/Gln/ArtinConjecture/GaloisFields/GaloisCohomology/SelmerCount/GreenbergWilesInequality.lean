import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerCount.Annihilator
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
noncomputable section
open ArtinSoluble ArtinSoluble.PoitouTate₃ ArtinSoluble.PoitouTate₃.GreenbergWiles₃
namespace ArtinGaloisProofs.SelmerCountProof

variable {p : ℕ} [Fact p.Prime] {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]

theorem card_eq_dual {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A} {H : Subgroup GQ}
    (d : IsDual (ratCyclotomicCharacter p) H ρ ρ' B) : Nat.card M' = Nat.card M := by
  have := d.left.finite; have := d.right.finite; have := d.finiteA; have := d.cyclic
  have e := card_ker_pairing_mul_eq_card_ker_flip_mul B
  have h1 : B.ker = ⊥ := (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => d.sepLeft x fun y => by
    rw [AddMonoidHom.mem_ker.1 hx]; rfl
  have h2 : B.flip.ker = ⊥ := (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => d.sepRight y fun x => by
    have := DFunLike.congr_fun (AddMonoidHom.mem_ker.1 hy) x
    simpa using this
  simp only [h1, h2, AddSubgroup.card_bot, one_mul] at e
  exact e

theorem selmer_count_orthogonality_and_finiteness {inv : Subgroup GQ → QPlace → InvMap GQ} (b : Base p inv) (hp2 : p ≠ 2) (hGW : ArtinGalois.Sel.GreenbergWilesTotallyReal)
    {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A} {U : Subgroup GQ} {ι : Type} [Fintype ι]
    {v : ι → QPlace} (hv : ArtinGalois.Newton.NumberFieldLevel p U v) (d : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) (t : Triv ρ (InertiaOutsidePlaces U v)) (r : ℕ)
    (hr : ∀ g : GQ, g * Qb.conj * g⁻¹ ∈ U ∧ Nat.card {m : M // ρ (g * Qb.conj * g⁻¹) m = m} = r)
    (L : ∀ i, AddSubgroup (↥((v i).D ⊓ U) → M)) (hc : ∀ i m, cob _ ρ m ∈ L i)
    (hl : ∀ i, L i ≤ Loc ((v i).D ⊓ U) ρ) :
    ∃ L' : ∀ i, AddSubgroup (↥((v i).D ⊓ U) → M'),
      (∀ i, ∀ y ∈ L' i, ∀ F F', Z1 ρ ((v i).D ⊓ U) F → Z1 ρ' ((v i).D ⊓ U) F' → res _ F ∈ L i → res _ F' = y →
        inv U (v i) A (cupOneOne B F F') = 0) ∧
      Finite (LevelCocycles ρ U v) ∧ Finite (LevelCocycles ρ' U v) ∧ (∀ i, Finite (L i)) ∧
      Nat.card {h // h ∈ LevelCocycles ρ U v ∧ ∀ i, lz (v i) h ∈ L i} * r ^ U.index * Nat.card M ^ Fintype.card ι ≤
        Nat.card {h // h ∈ LevelCocycles ρ' U v ∧ ∀ i, lz (v i) h ∈ L' i} * ∏ i, Nat.card (L i) := by
  classical
  have hvA : ALevel p U v := ⟨hv.isOpen, .inr hp2, hv.inj, hv.over_p⟩
  have := d.left.finite; have := d.right.finite
  choose β hβ using fun i => exists_pair (b.loc U hv.isOpen (v i)) (d.mono inf_le_right)
  have hP : ∀ i, Perp (β i) (L i) (localAnnihilator (β i) (L i)) := fun i => perp_of (β i) (L i) (hc i) (hl i)
  obtain ⟨r0, obj589, e, -⟩ := b.switch hvA d t hβ hP
  have fZ : Finite (LevelCocycles ρ U v) := finite_Z hv.isOpen (dual_res d t (out_eps hvA)).left
  have fZ' : Finite (LevelCocycles ρ' U v) := finite_Z hv.isOpen (dual_res d t (out_eps hvA)).right
  have fL : ∀ i, Finite (L i) := fun i => finite_loc b.euler hv.isOpen (d.mono inf_le_right) (hl i)
  refine ⟨fun i => localAnnihilator (β i) (L i), fun i y hy F F' hF hF' hx e' => ?_, fZ, fZ', fL, ?_⟩
  · have hy' : y ∈ Loc ((v i).D ⊓ U) ρ' := e' ▸ res_mem d.right.act.one hF' nofun
    have h0 := (mem_localAnnihilator (β i) (L i) ⟨y, hy'⟩).1 hy ⟨res _ F, res_mem d.left.act.one hF nofun⟩ hx
    exact ((hβ i).eq _ _ hF hF' rfl e').symm.trans h0
  · have hJ : InertiaOutsidePlaces U v ⊆ U := fun x hx => hx.1
    have t' : Triv ρ' (InertiaOutsidePlaces U v) := triv_dual d t (out_eps hvA)
    have gw := hGW p M M' A ρ ρ' B U ι v r hp2 hv d t hr
    have n1 := numClasses_eq d.left t hJ v Finset.univ
    have n2 := numClasses_eq d.right t' hJ v ∅
    have zc := card_ZcS_eq_card_levelCocycles_mul (ρ := ρ) (U := U) (v := v)
    have nM := card_eq_dual d
    have s1 : Nat.card {h // h ∈ Z (fil U (InertiaOutsidePlaces U v)) (res U ρ) ∧
        ∀ i ∈ (Finset.univ : Finset ι), lz (v i) h ∈ (cob _ ρ).range} =
        Nat.card {h // h ∈ LevelCocycles ρ U v ∧ ∀ i, lz (v i) h ∈ (cob _ ρ).range} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun h => by simp)
    have s2 : Nat.card {h // h ∈ Z (fil U (InertiaOutsidePlaces U v)) (res U ρ') ∧
        ∀ i ∈ (∅ : Finset ι), lz (v i) h ∈ (cob _ ρ').range} = Nat.card (LevelCocycles ρ' U v) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun h => by simp)
    rw [s1] at n1
    rw [s2] at n2
    set s := Nat.card {h // h ∈ LevelCocycles ρ U v ∧ ∀ i, lz (v i) h ∈ (cob _ ρ).range} with hs
    set Hp := ∏ i, Nat.card (H0 ρ ((v i).D ⊓ U)) with hHp
    set z' := Nat.card (LevelCocycles ρ' U v)
    set h0 := Nat.card (H0 ρ U)
    set h0' := Nat.card (H0 ρ' U)
    set nc1 := numClasses ρ U (SelmerCocycles₃ ρ U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) Finset.univ)
    set nc2 := numClasses ρ' U (SelmerCocycles₃ ρ' U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) ∅)
    set c := r ^ U.index
    have ph0 : 0 < h0 := @Nat.card_pos _ ⟨⟨0, fun a _ => map_zero _⟩⟩ (Subtype.finite)
    have ph0' : 0 < h0' := @Nat.card_pos _ ⟨⟨0, fun a _ => map_zero _⟩⟩ (Subtype.finite)
    have pHp : 0 < Hp := Finset.prod_pos fun i _ => @Nat.card_pos _ ⟨⟨0, fun a _ => map_zero _⟩⟩ (Subtype.finite)
    have ps : 0 < s := by
      have : Finite {h // h ∈ LevelCocycles ρ U v ∧ ∀ i, lz (v i) h ∈ (cob _ ρ).range} := by
        refine Finite.of_injective (β := ↥(LevelCocycles ρ U v)) (fun x => ⟨x.1, x.2.1⟩) ?_
        intro a b h; apply Subtype.ext; simpa using congrArg Subtype.val h
      exact @Nat.card_pos _ ⟨⟨0, zero_mem _, fun i => ⟨0, by simp⟩⟩⟩ this
    have key1 : s * c * Hp ≤ z' := by
      refine Nat.le_of_mul_le_mul_right (c := h0 * h0') ?_ (Nat.mul_pos ph0 ph0')
      calc s * c * Hp * (h0 * h0') = (nc1 * h0' * c * Hp) * Nat.card M := by
            rw [show (nc1 * h0' * c * Hp) * Nat.card M = (nc1 * Nat.card M) * (h0' * c * Hp) by ring, n1]; ring
        _ ≤ (nc2 * h0) * Nat.card M := Nat.mul_le_mul_right _ gw
        _ = z' * (h0 * h0') := by
            rw [show nc2 * h0 * Nat.card M = (nc2 * Nat.card M) * h0 by ring, ← nM, n2]; ring
    refine Nat.le_of_mul_le_mul_right (c := s * Hp) ?_ (Nat.mul_pos ps pHp)
    calc _ = Nat.card {h // h ∈ LevelCocycles ρ U v ∧ ∀ i, lz (v i) h ∈ L i} * Nat.card M ^ Fintype.card ι * (s * c * Hp) := by ring
      _ ≤ Nat.card {h // h ∈ LevelCocycles ρ U v ∧ ∀ i, lz (v i) h ∈ L i} * Nat.card M ^ Fintype.card ι * z' :=
          Nat.mul_le_mul_left _ key1
      _ ≤ Nat.card {h // h ∈ LevelCocycles ρ U v ∧ ∀ i, lz (v i) h ∈ L i} * Nat.card M ^ Fintype.card ι * z' * r0 :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero obj589)
      _ = _ := e
      _ = _ := by rw [zc]

end ArtinGaloisProofs.SelmerCountProof
