import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.EdgeValues

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

@[ext]
structure heisenbergModP where
  x : ZMod p
  y : ZMod p
  z : ZMod p

instance instMulHeisenbergModP : Mul (heisenbergModP p) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩
instance instOneHeisenbergModP : One (heisenbergModP p) := ⟨⟨0, 0, 0⟩⟩
instance instInvHeisenbergModP : Inv (heisenbergModP p) := ⟨fun a => ⟨-a.x, -a.y, -a.z + a.x * a.y⟩⟩

theorem heisenbergModP_mul_def (a b : heisenbergModP p) : a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩ :=
  rfl
theorem heisenbergModP_one_def : (1 : heisenbergModP p) = ⟨0, 0, 0⟩ := rfl
theorem heisenbergModP_inv_def (a : heisenbergModP p) : a⁻¹ = ⟨-a.x, -a.y, -a.z + a.x * a.y⟩ := rfl

instance instGroupHeisenbergModP : Group (heisenbergModP p) :=
  Group.ofLeftAxioms
    (fun a b c => by ext <;> simp only [heisenbergModP_mul_def] <;> ring)
    (fun a => by ext <;> simp only [heisenbergModP_mul_def, heisenbergModP_one_def] <;> ring)
    (fun a => by ext <;> simp only [heisenbergModP_mul_def, heisenbergModP_inv_def, heisenbergModP_one_def] <;> ring)

def heisenbergModPEquivProd : heisenbergModP p ≃ ZMod p × ZMod p × ZMod p :=
  ⟨fun h => (h.x, h.y, h.z), fun t => ⟨t.1, t.2.1, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩

instance instFiniteHeisenbergModP : Finite (heisenbergModP p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv _ (heisenbergModPEquivProd p).symm

theorem heisenbergModP_isPGroup : IsPGroup p (heisenbergModP p) := by
  apply IsPGroup.of_card (n := 3)
  rw [Nat.card_congr (heisenbergModPEquivProd p), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

theorem heisenbergModP_generators_not_commute :
    (⟨1, 0, 0⟩ : heisenbergModP p) * ⟨0, 1, 0⟩ ≠ (⟨0, 1, 0⟩ : heisenbergModP p) * ⟨1, 0, 0⟩ := by
  intro h
  have := congrArg heisenbergModP.z h
  simp [heisenbergModP_mul_def] at this

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem exists_noncommutative_hom_heisenbergModP {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hS : SurfSys p ⊤ g a b) :
    ∃ t : F →* heisenbergModP p, IsLocallyConstant t ∧ ∃ u v : F, t u * t v ≠ t v * t u := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by have := hS.1; omega⟩
  set α : heisenbergModP p := ⟨1, 0, 0⟩
  set β : heisenbergModP p := ⟨0, 1, 0⟩
  let α' : Fin (n + 2) → heisenbergModP p := fun j => if j.val = 0 then α else if j.val = 1 then β else 1
  let β' : Fin (n + 2) → heisenbergModP p := fun j => if j.val = 0 then β else if j.val = 1 then α else 1
  have hrel : (List.ofFn fun j => α' j * β' j * (α' j)⁻¹ * (β' j)⁻¹).prod = 1 := by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [α', β', Fin.val_zero, Fin.val_succ, if_true, List.prod_cons]
    have hrest : (List.ofFn fun j : Fin n => α' j.succ.succ * β' j.succ.succ *
        (α' j.succ.succ)⁻¹ * (β' j.succ.succ)⁻¹).prod = 1 := by
      have : ∀ j : Fin n, α' j.succ.succ * β' j.succ.succ * (α' j.succ.succ)⁻¹ *
          (β' j.succ.succ)⁻¹ = 1 := by
        intro j
        simp [α', β', Fin.val_succ]
      simp only [this, List.ofFn_const, List.prod_replicate, one_pow]
    simp only [α', β', Fin.val_succ] at hrest
    simp only [zero_add, one_ne_zero, if_false]
    rw [hrest]
    group
  obtain ⟨t, ⟨htl, hta, htb⟩, -⟩ := hS.2.2 (heisenbergModP p) (heisenbergModP_isPGroup p) α' β' hrel
  refine ⟨t.comp Subgroup.topEquiv.symm.toMonoidHom, ?_, a 0, b 0, ?_⟩
  · have hc : Continuous fun x : F => (⟨x, Subgroup.mem_top x⟩ : (⊤ : Subgroup F)) :=
      continuous_id.subtype_mk _
    exact htl.comp_continuous hc
  · have e1 : (t.comp Subgroup.topEquiv.symm.toMonoidHom) (a 0 : F) = α := by
      show t ⟨(a 0 : F), _⟩ = α
      rw [hta 0]
      simp [α']
    have e2 : (t.comp Subgroup.topEquiv.symm.toMonoidHom) (b 0 : F) = β := by
      show t ⟨(b 0 : F), _⟩ = β
      rw [htb 0]
      simp [β']
    rw [e1, e2]
    exact heisenbergModP_generators_not_commute p

theorem exists_locallyConstant_separating_coset {k g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (c : Fin k → F)
    (hS : SurfSys p ⊤ g a b) (i : Fin k) :
    ∃ f : locallyConstantModP p (procyclicCosetSpace c), (∀ e : procyclicCosetSpace c, e.1 ≠ i → f e = 0) ∧ f (baseEdge c i) = 0 ∧
      ∃ x : F, f (x • baseEdge c i) ≠ 0 := by
  classical
  obtain ⟨t, htl, u, v, huv⟩ := exists_noncommutative_hom_heisenbergModP p hS
  have hcyc : ∀ j : Fin k, ∀ z ∈ Cyc (c j), t z ∈ Subgroup.zpowers (t (c j)) := by
    intro j z hz
    have hcl : IsClosed ((Subgroup.zpowers (t (c j))).comap t : Set F) := by
      have := htl ((Subgroup.zpowers (t (c j)) : Set (heisenbergModP p))ᶜ)
      rw [Set.preimage_compl] at this
      exact isOpen_compl_iff.mp this
    have hle : Cyc (c j) ≤ (Subgroup.zpowers (t (c j))).comap t := by
      apply Subgroup.topologicalClosure_minimal _ _ hcl
      rw [Subgroup.zpowers_le]
      exact Subgroup.mem_zpowers _
    exact hle hz
  let φ : (j : Fin k) → F ⧸ Cyc (c j) → ZMod p := fun j q =>
    if j = i ∧ t q.out ∉ Subgroup.zpowers (t (c j)) then 1 else 0
  have hφ : ∀ (j : Fin k) (y : F), φ j (y : F ⧸ Cyc (c j)) =
      if j = i ∧ t y ∉ Subgroup.zpowers (t (c j)) then 1 else 0 := by
    intro j y
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Cyc (c j)) y
    have hm := hcyc j h h.2
    have : t y * t h ∈ Subgroup.zpowers (t (c j)) ↔ t y ∈ Subgroup.zpowers (t (c j)) :=
      Subgroup.mul_mem_cancel_right _ hm
    simp only [φ, hh, map_mul, this]
  have hloc : IsLocallyConstant fun e : procyclicCosetSpace c => φ e.1 e.2 := by
    intro s
    rw [isOpen_sigma_iff]
    intro j
    rw [← (QuotientGroup.isQuotientMap_mk (Cyc (c j))).isOpen_preimage]
    have : (QuotientGroup.mk : F → F ⧸ Cyc (c j)) ⁻¹'
        ((@Sigma.mk (Fin k) (fun j => F ⧸ Cyc (c j)) j) ⁻¹'
        ((fun e : procyclicCosetSpace c => φ e.1 e.2) ⁻¹' s)) =
        t ⁻¹' ((fun w : heisenbergModP p => if j = i ∧ w ∉ Subgroup.zpowers (t (c j)) then
          (1 : ZMod p) else 0) ⁻¹' s) := by
      ext y
      simp only [Set.mem_preimage]
      rw [hφ]
    rw [this]
    exact htl _
  refine ⟨⟨fun e => φ e.1 e.2, hloc⟩, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨j, q⟩ := e
    induction q using QuotientGroup.induction_on with
    | H y =>
      show φ j (y : F ⧸ Cyc (c j)) = 0
      rw [hφ]
      simp [show j ≠ i from he]
  · show φ i ((1 : F) : F ⧸ Cyc (c i)) = 0
    rw [hφ, map_one]
    simp
  · by_cases hu : t u ∈ Subgroup.zpowers (t (c i))
    · refine ⟨v, ?_⟩
      show φ i ((v * 1 : F) : F ⧸ Cyc (c i)) ≠ 0
      rw [hφ, mul_one]
      have hv : t v ∉ Subgroup.zpowers (t (c i)) := by
        intro hv
        apply huv
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hu
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hv
        rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
      simp [hv]
    · refine ⟨u, ?_⟩
      show φ i ((u * 1 : F) : F ⧸ Cyc (c i)) ≠ 0
      rw [hφ, mul_one]
      simp [hu]
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
