import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentSummand.CommutingIdempotents
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam
open HomologicalComplex (homologyMap)
noncomputable section
namespace ArtinGaloisProofs.CommutingIdempotentAlgebra
variable {R : Type} [CommRing R]

theorem op_pow {X : CochainComplex (ModuleCat.{0} R) ℕ} (op : X ⟶ X) (x x' : End X) (s : R) (h : op ≫ x' = s • (x ≫ op)) :
    ∀ k : ℕ, op ≫ (x' ^ k) = s ^ k • ((x ^ k) ≫ op)
  | 0 => by simp [End.one_def]
  | k + 1 => by
    have ih := op_pow op x x' s h k
    calc op ≫ (x' ^ (k + 1)) = (op ≫ x') ≫ (x' ^ k) := by rw [pow_succ, End.mul_def, Category.assoc]
      _ = s • (x ≫ (op ≫ (x' ^ k))) := by rw [h, Linear.smul_comp, Category.assoc]
      _ = s ^ (k + 1) • ((x ^ (k + 1)) ≫ op) := by
        rw [ih, Linear.comp_smul, smul_smul, ← pow_succ', pow_succ x, End.mul_def, Category.assoc]

theorem exists_e [Finite R] (X : CochainComplex (ModuleCat.{0} R) ℕ) (hK : Finite (End ((HomotopyQuotientFunctor₂ R).obj X)))
    (ι κ Ω : Type) (Uops : ι → (X ⟶ X)) (Nops : κ → (X ⟶ X)) (opX : Ω → (X ⟶ X))
    (hc : ∀ a b : ι ⊕ κ, Sum.elim Uops Nops a ≫ Sum.elim Uops Nops b = Sum.elim Uops Nops b ≫ Sum.elim Uops Nops a)
    (hop : ∀ ω, ∃ σ : Equiv.Perm (ι ⊕ κ), (∀ a, (σ a).isLeft = a.isLeft) ∧
      ∀ a, ∃ s : Rˣ, opX ω ≫ Sum.elim Uops Nops (σ a) = (s : R) • (Sum.elim Uops Nops a ≫ opX ω)) :
    ∃ e : End X, qR X e * qR X e = qR X e ∧
      (∀ ω, (HomotopyQuotientFunctor₂ R).map (opX ω) ≫ qR X e = qR X e ≫ (HomotopyQuotientFunctor₂ R).map (opX ω)) ∧
      ∀ i, InvertibleNilpotentSummand X ι κ Uops Nops i = LinearMap.range (hR X i e) := by
  obtain ⟨N, hN0, hN⟩ := exists_idem_all (G := End ((HomotopyQuotientFunctor₂ R).obj X))
  have hcard : 0 < Nat.card Rˣ := Nat.card_pos
  set N' := N * Nat.card Rˣ with hN'
  have hN'0 : 0 < N' := Nat.mul_pos hN0 hcard
  have hNi : ∀ u : End ((HomotopyQuotientFunctor₂ R).obj X), u ^ N' * u ^ N' = u ^ N' := fun u => by
    rw [hN', ArtinGaloisProofs.CochainHomotopyLifting.idem_mul (hN u) _ hcard, hN u]
  have hs1 : ∀ s : Rˣ, (s : R) ^ N' = 1 := fun s => by
    rw [← Units.val_pow_eq_pow_val, hN', mul_comm, pow_mul, pow_card_eq_one', one_pow, Units.val_one]
  let x : ι ⊕ κ → End X := fun c => Sum.elim Uops Nops c
  let z : ι ⊕ κ → End X := fun c => x c ^ N'
  let gh : ι ⊕ κ → End X := fun c => if c.isLeft then z c else 1 - z c
  let g : ι ⊕ κ → End ((HomotopyQuotientFunctor₂ R).obj X) := fun c => qR X (gh c)
  have hxc : ∀ c c', Commute (x c) (x c') := fun c c' => (hc c c').symm
  have hzc : ∀ c c', Commute (z c) (z c') := fun c c' => (hxc c c').pow_pow N' N'
  have hgc : ∀ c c', Commute (gh c) (gh c') := by
    intro c c'
    have h := hzc c c'
    simp only [gh]
    split_ifs
    · exact h
    · exact (Commute.one_right _).sub_right h
    · exact (Commute.one_left _).sub_left h
    · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right h)
  have hzq : ∀ c, qR X (z c) * qR X (z c) = qR X (z c) := fun c => by
    simp only [z, map_pow]; exact hNi _
  have hgi : ∀ c, g c * g c = g c := by
    intro c
    simp only [g, gh]
    split_ifs
    · exact hzq c
    · rw [(qR X).map_sub, (qR X).map_one, sub_mul, one_mul, mul_sub, mul_one, hzq c, sub_self, sub_zero]
  have hgcK : ∀ c c', Commute (g c) (g c') := fun c c' => (hgc c c').map (qR X)
  have hstep : ∀ ω, ∃ σ : Equiv.Perm (ι ⊕ κ), ∀ c, opX ω ≫ gh (σ c) = gh c ≫ opX ω := by
    intro ω
    obtain ⟨σ, hσ, hs⟩ := hop ω
    refine ⟨σ, fun c => ?_⟩
    obtain ⟨s, hsc⟩ := hs c
    have hz : opX ω ≫ z (σ c) = z c ≫ opX ω := by
      have := op_pow (opX ω) (x c) (x (σ c)) (s : R) hsc N'
      rw [hs1, one_smul] at this
      exact this
    simp only [gh, hσ c]
    split_ifs
    · exact hz
    · rw [Preadditive.comp_sub, Preadditive.sub_comp, hz, End.one_def, Category.comp_id, Category.id_comp]
  have : Finite (End ((HomotopyQuotientFunctor₂ R).obj X)) := hK
  obtain ⟨l, hl, -⟩ := exists_list g (Equiv.refl _)
  refine ⟨(l.map gh).prod, ?_, ?_, ?_⟩
  · rw [map_list_prod, List.map_map]
    exact prod_idem g hgcK hgi l
  · intro ω
    obtain ⟨σ, hσ⟩ := hstep ω
    have hchain : ∀ L : List (ι ⊕ κ), opX ω ≫ (L.map (fun b => gh (σ b))).prod = (L.map gh).prod ≫ opX ω := by
      intro L
      induction L with
      | nil => simp [End.one_def]
      | cons b L ih =>
        simp only [List.map_cons, List.prod_cons, End.mul_def]
        rw [← Category.assoc, ih]
        simp only [Category.assoc, hσ b]
    let L := l ++ l.map σ.symm
    have e1 : qR X (L.map (fun b => gh (σ b))).prod = qR X (l.map gh).prod := by
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
      exact prod_cover g hgcK hgi l hl L (fun b => g (σ b)) (fun b => ⟨σ b, rfl⟩) (fun c => by
        obtain ⟨b, hb, e⟩ := hl c
        exact ⟨σ.symm b, List.mem_append_right _ (List.mem_map_of_mem hb), by simpa using e⟩)
    have e2 : qR X (L.map gh).prod = qR X (l.map gh).prod := by
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
      exact prod_cover g hgcK hgi l hl L g (fun b => ⟨b, rfl⟩) (fun c => by
        obtain ⟨b, hb, e⟩ := hl c
        exact ⟨b, List.mem_append_left _ hb, e⟩)
    have h3 := congrArg (HomotopyQuotientFunctor₂ R).map (hchain L)
    rw [Functor.map_comp, Functor.map_comp] at h3
    change (HomotopyQuotientFunctor₂ R).map (opX ω) ≫ qR X (L.map (fun b => gh (σ b))).prod = qR X (L.map gh).prod ≫ (HomotopyQuotientFunctor₂ R).map (opX ω) at h3
    rw [e1, e2] at h3
    exact h3
  · intro i
    have hhi : ∀ c, hR X i (gh c) * hR X i (gh c) = hR X i (gh c) := fun c => by
      rw [← map_mul]; exact hR_eq_of_qR_eq (f := gh c * gh c) (g := gh c) (by rw [map_mul]; exact hgi c) i
    have hhc : ∀ c c', Commute (hR X i (gh c)) (hR X i (gh c')) := fun c c' => (hgc c c').map _
    have hfit : ∀ c, ArtinGaloisProofs.CochainHomotopyLifting.fittingPart (Sum.elim (fun _ => true) (fun _ => false) c)
        (ArtinGaloisProofs.CochainHomotopyLifting.hm (Sum.elim Uops Nops c) i) = LinearMap.range (hR X i (gh c)) := by
      intro c
      have hz : hR X i (z c) = ArtinGaloisProofs.CochainHomotopyLifting.hm (Sum.elim Uops Nops c) i ^ N' := map_pow (hR X i) _ _
      have hzi : ArtinGaloisProofs.CochainHomotopyLifting.hm (Sum.elim Uops Nops c) i ^ N' * ArtinGaloisProofs.CochainHomotopyLifting.hm (Sum.elim Uops Nops c) i ^ N' =
          ArtinGaloisProofs.CochainHomotopyLifting.hm (Sum.elim Uops Nops c) i ^ N' := by
        have h2 := hR_eq_of_qR_eq (f := z c * z c) (g := z c) (by rw [map_mul]; exact hzq c) i
        rw [map_mul, hz] at h2
        exact h2
      rcases c with a | b
      · simp only [gh, z, x, ArtinGaloisProofs.CochainHomotopyLifting.fittingPart, Sum.elim_inl, Sum.isLeft_inl, if_true] at hz hzi ⊢
        rw [ArtinGaloisProofs.CochainHomotopyLifting.fittingInvertiblePart_eq hN'0 hzi, hz]
      · simp only [gh, z, x, ArtinGaloisProofs.CochainHomotopyLifting.fittingPart, Sum.elim_inr, Sum.isLeft_inr, Bool.false_eq_true, if_false]
          at hz hzi ⊢
        rw [ArtinGaloisProofs.CochainHomotopyLifting.fittingNilpotentPart_eq hN'0 hzi, (hR X i).map_sub, (hR X i).map_one, hz, range_one_sub hzi]
    ext v
    rw [ArtinGaloisProofs.CochainHomotopyLifting.part3_eq, Submodule.mem_iInf, map_list_prod, List.map_map,
      mem_range_prod (⇑(hR X i) ∘ gh) hhc hhi l v]
    simp only [Function.comp_apply, hfit]
    constructor
    · intro h c _; exact h c
    · intro h c
      obtain ⟨b, hb, e⟩ := hl c
      have : hR X i (gh b) = hR X i (gh c) := hR_eq_of_qR_eq (f := gh b) (g := gh c) e i
      rw [← this]; exact h b hb

end ArtinGaloisProofs.CommutingIdempotentAlgebra
