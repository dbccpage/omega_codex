import Mathlib
noncomputable section
namespace ArtinAllFields.Cx.Adic
section
open AddSubgroup
variable {Q V : Type} [AddCommGroup Q] [AddCommGroup V]

def idx (L M : AddSubgroup Q) : ℚ := M.relIndex L / L.relIndex M
def md (L : AddSubgroup Q) (h : Q →+ Q) : ℚ := idx (L.map h) L

theorem idx_map {h : Q →+ V} (i : Function.Injective h) (L M : AddSubgroup Q) : idx (L.map h) (M.map h) = idx L M := by
  simp only [idx, relIndex_map_map_of_injective _ _ i]

theorem modulus_eq_inv_relIndex_of_map_le {L : AddSubgroup Q} {h} (le : L.map h ≤ L) : md L h = ((L.map h).relIndex L : ℚ)⁻¹ := by
  simp [md, idx, relIndex_eq_one.2 le]

theorem modulus_eq_modulus_comap_of_retract (i : Q →+ V) (r : V →+ Q) (ri : ∀ x, r (i x) = x) (L : AddSubgroup V) (st : ∀ x ∈ L, i (r x) ∈ L) (h : Q →+ Q) (H : V →+ V)
    (e : ∀ x, H x = x - i (r x) + i (h (r x))) : md L H = md (L.comap i) h := by
  obtain ⟨E, hE⟩ : ∃ E : AddSubgroup Q → AddSubgroup V, ∀ M x, x ∈ E M ↔ r x ∈ M ∧ x - i (r x) ∈ L :=
    ⟨fun M => M.comap r ⊓ L.comap (AddMonoidHom.id V - i.comp r), fun _ _ => Iff.rfl⟩
  have h1 : L = E (L.comap i) := by
    ext x; rw [hE]
    exact ⟨fun m => ⟨st x m, sub_mem m (st x m)⟩, fun m => by simpa using L.add_mem m.2 m.1⟩
  have h2 : ∀ M, (E M).map H = E (M.map h) := fun M => by
    ext x; simp only [mem_map, hE]
    constructor
    · rintro ⟨y, m, rfl⟩; exact ⟨⟨_, m.1, by simp [e, ri]⟩, by simpa [e, ri] using m.2⟩
    · rintro ⟨⟨y, a, b⟩, c⟩; exact ⟨x - i (r x) + i y, by simp [e, ri, a, b, c]⟩
  have h3 : ∀ M N, (E M).relIndex (E N) = M.relIndex N := fun M N => by
    have : E M ⊓ E N = M.comap r ⊓ E N := by ext; simp [hE]; tauto
    rw [← inf_relIndex_right, this, inf_relIndex_right, relIndex_comap]
    congr 1
    exact le_antisymm (map_le_iff_le_comap.2 fun x m => ((hE _ _).1 m).1) fun x m => ⟨i x, by simp [hE, ri, m]⟩
  conv_lhs => rw [h1]
  simp only [md, idx, h2, h3]

variable [TopologicalSpace Q] [IsTopologicalAddGroup Q] {L M N : AddSubgroup Q} {h k : Q →+ Q}

def IsCompactOpenAddSubgroup (L : AddSubgroup Q) : Prop := IsCompact (L : Set Q) ∧ IsOpen (L : Set Q)

theorem IsCompactOpenAddSubgroup.ne (c : IsCompactOpenAddSubgroup L) (o : IsOpen (N : Set Q)) : (N.relIndex L : ℚ) ≠ 0 := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 c.1
  have := quotient_finite_of_isOpen (N.addSubgroupOf L) (o.preimage continuous_subtype_val)
  exact Nat.cast_ne_zero.2 index_ne_zero_of_finite

theorem IsCompactOpenAddSubgroup.map (c : IsCompactOpenAddSubgroup L) (a : IsHomeomorph h) : IsCompactOpenAddSubgroup (L.map h) := ⟨c.1.image a.1, a.2 _ c.2⟩

theorem IsCompactOpenAddSubgroup.retract [TopologicalSpace V] (c : IsCompactOpenAddSubgroup L) (i : V →+ Q) (r : Q →+ V) (ci : Continuous i) (cr : Continuous r) (ri : ∀ x, r (i x) = x)
    (st : ∀ x ∈ L, i (r x) ∈ L) : IsCompactOpenAddSubgroup (L.comap i) := by
  refine ⟨?_, c.2.preimage ci⟩
  convert c.1.image cr
  exact subset_antisymm (fun x m => ⟨_, m, ri x⟩) (Set.image_subset_iff.2 st)

theorem idx_eq (a : IsCompactOpenAddSubgroup L) (o : IsOpen (N : Set Q)) (l : N ≤ L ⊓ M) : idx L M = N.relIndex L / N.relIndex M := by
  have := a.ne o
  rw [← relIndex_mul_relIndex _ _ _ l inf_le_left, Nat.cast_mul] at this ⊢
  rw [← relIndex_mul_relIndex _ _ _ l inf_le_right, Nat.cast_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul this), inf_relIndex_left,
    inf_relIndex_right, idx]

theorem idx_trans (a : IsCompactOpenAddSubgroup L) (b : IsCompactOpenAddSubgroup M) (c : IsCompactOpenAddSubgroup N) : idx L M * idx M N = idx L N := by
  have o : IsOpen ((L ⊓ M ⊓ N : AddSubgroup Q) : Set Q) := (a.2.inter b.2).inter c.2
  rw [idx_eq a o (by order), idx_eq a o (by order), idx_eq b o (by order), div_mul_div_cancel₀ (b.ne o)]

theorem modulus_comp₂ (c : IsCompactOpenAddSubgroup L) (a : IsHomeomorph h) (b : IsHomeomorph k) : md L (h.comp k) = md L h * md L k := by
  rw [md, ← map_map, ← idx_trans ((c.map b).map a) (c.map a) c, idx_map a.3.1, mul_comm]; rfl

theorem modulus_eq_of_co_of_isHomeomorph (c : IsCompactOpenAddSubgroup L) (d : IsCompactOpenAddSubgroup M) (a : IsHomeomorph h) : md L h = md M h := by
  rw [md, ← idx_trans (c.map a) (d.map a) c, idx_map a.3.1, mul_comm, idx_trans (d.map a) c d]; rfl

def IsCompactOpenAddSubgroup.char (c : IsCompactOpenAddSubgroup L) {G : Type} [Group G] (f : G → Q →+ Q) (k : ∀ g, Continuous (f g)) (one : ∀ x, f 1 x = x)
    (mul : ∀ g h x, f (g * h) x = f g (f h x)) : G →* ℚ where
  toFun g := md L (f g)
  map_one' := by simp [show f 1 = .id _ from AddMonoidHom.ext one, md, idx]
  map_mul' g h := by
    have : ∀ g, IsHomeomorph (f g) := fun g =>
      Homeomorph.isHomeomorph ⟨⟨f g, f g⁻¹, fun x => by simp [← mul, one], fun x => by simp [← mul, one]⟩, k _, k _⟩
    rw [← modulus_comp₂ c (this g) (this h)]; congr 1; ext; apply mul

theorem modulus_nsmul_padic {p : ℕ} [hp : Fact p.Prime] {g : ℕ} {L : AddSubgroup (Fin g → ℚ_[p])} (c : IsCompactOpenAddSubgroup L) : md L (nsmulAddMonoidHom p) = ((p : ℚ) ^ g)⁻¹ := by
  let j : (Fin g → ℤ_[p]) →+ Fin g → ℚ_[p] := PadicInt.Coe.ringHom.toAddMonoidHom.compLeft _
  have e : Topology.IsOpenEmbedding j := .piMap fun _ => PadicInt.isOpenEmbedding_coe
  have h : IsHomeomorph (nsmulAddMonoidHom (α := Fin g → ℚ_[p]) p) := by
    convert isHomeomorph_smul₀ (α := Fin g → ℚ_[p]) (c := (p : ℚ_[p])) (by simpa using hp.out.ne_zero) using 1
    ext; simp
  have : (nsmulAddMonoidHom p).comp j = j.comp (nsmulAddMonoidHom p) := AddMonoidHom.ext fun x => (map_nsmul j p x).symm
  rw [modulus_eq_of_co_of_isHomeomorph c (M := .map j ⊤) ⟨isCompact_univ.image e.continuous, e.isOpenMap _ isOpen_univ⟩ h, md, map_map, this, ← map_map, idx_map e.injective]
  let q : (Fin g → ℤ_[p]) →+ Fin g → ZMod p := PadicInt.toZMod.toAddMonoidHom.compLeft _
  have k : ∀ x : ℤ_[p], x.toZMod = 0 ↔ ∃ y, p * y = x := fun x => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton']; simp only [mul_comm]
  have : AddSubgroup.map (nsmulAddMonoidHom p) ⊤ = q.ker := by ext x; simp [q, funext_iff, k, Classical.skolem]
  rw [this, idx, relIndex_top_left, relIndex_top_right, index_ker, q.range_eq_top.2 (ZMod.ringHom_surjective PadicInt.toZMod).comp_left]
  simp
end

open Matrix
variable {R J M : Type} [CommRing R] [Fintype J] [DecidableEq J] [CommGroup M]

theorem exists_shear (u v : J → R) (h : IsUnit (1 + v ⬝ᵥ u)) : ∃ A : GL J R, A.val.det = 1 + v ⬝ᵥ u ∧ ∀ y, A.val *ᵥ y = y + (v ⬝ᵥ y) • u := by
  have : (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  obtain ⟨A, e⟩ := (isUnit_iff_isUnit_det _).2 (this ▸ h)
  exact ⟨A, e ▸ this, fun y => by simp [e, add_mulVec, vecMulVec_mulVec]⟩

theorem char_eq_one (two : IsUnit (2 : R)) (sr : ∀ w a b : R, w * a + b = 1 → ∃ t, IsUnit (a + t * b)) (χ : GL J R →* M)
    (H : ∀ (A : GL J R) i, (∀ y, A.val *ᵥ y = y + ((A.val.det - 1) * y i) • Pi.single i 1) → χ A = 1) (A) : χ A = 1 := by
  have dg : ∀ i (x : R), IsUnit x → ∃ A, χ A = 1 ∧ ∀ y, A.val *ᵥ y = y + ((x - 1) * y i) • Pi.single i 1 := fun i x u => by
    obtain ⟨A, a, b⟩ := exists_shear (Pi.single i 1) (Pi.single i (x - 1)) (by simpa using u)
    exact ⟨A, H A i (by simp [a, b]), by simp [b]⟩
  have row : ∀ i (v : J → R), v i = 0 → ∃ A, χ A = 1 ∧ ∀ y, A.val *ᵥ y = y + (v ⬝ᵥ y) • Pi.single i 1 := fun i v z => by
    obtain ⟨A, -, b⟩ := exists_shear (Pi.single i 1) v (by simp [z])
    obtain ⟨D, c, d⟩ := dg i 2 two
    have : D * A = A * A * D := Units.ext (ext_iff_mulVec.2 fun y => by
      simp only [Units.val_mul, ← mulVec_mulVec, b, d]; ext; simp [z]; ring)
    exact ⟨A, by simpa [c] using congrArg χ this, b⟩
  have col : ∀ i (u : J → R), u i = 0 → ∃ A, χ A = 1 ∧ ∀ y, A.val *ᵥ y = y + y i • u := fun i u z => by
    obtain ⟨A, -, b⟩ := exists_shear u (Pi.single i 1) (by simp [z])
    obtain ⟨D, c, d⟩ := dg i 2 two
    have : A * D = D * A * A := Units.ext (ext_iff_mulVec.2 fun y => by
      simp only [Units.val_mul, ← mulVec_mulVec, b, d]; ext; simp [z]; ring)
    exact ⟨A, by simpa [c] using congrArg χ this, by simp [b]⟩
  suffices ∀ S : Finset J, (∀ j ∉ S, A.val *ᵥ Pi.single j 1 = Pi.single j 1) → χ A = 1 from this .univ (by simp)
  intro S h
  induction S using Finset.induction_on generalizing A with
  | empty => rw [show A = 1 from Units.ext (ext_of_mulVec_single fun j => by rw [h j (by simp), Units.val_one, one_mulVec]), map_one]
  | insert i S _ ih =>
    obtain ⟨w, hw⟩ : ∃ w, ∀ y, w ⬝ᵥ A.val *ᵥ y = y i := ⟨A⁻¹.val i, fun y =>
      congrFun (show A⁻¹.val *ᵥ A.val *ᵥ y = y by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]) i⟩
    obtain ⟨a, ha⟩ : ∃ a, A.val *ᵥ Pi.single i 1 = a := ⟨_, rfl⟩
    obtain ⟨t, x, hx⟩ := sr (w i) (a i) (w ⬝ᵥ a - w i * a i) (by rw [add_sub_cancel, ← ha, hw]; simp)
    obtain ⟨B, b1, b2⟩ := row i (t • (w - Pi.single i (w i))) (by simp)
    obtain ⟨D, d1, d2⟩ := dg i _ x⁻¹.isUnit
    have e1 : (B.val *ᵥ a) i = x := by simp [b2, hx]
    have e2 : (D.val *ᵥ B.val *ᵥ a) i = 1 := by rw [d2]; simp [e1, sub_mul]
    obtain ⟨C, c1, c2⟩ := col i (Pi.single i 1 - D.val *ᵥ B.val *ᵥ a) (by rw [Pi.sub_apply, e2]; simp)
    have := ih (C * D * B * A) fun j hj => by
      simp only [Units.val_mul, ← mulVec_mulVec]
      by_cases e : j = i
      · rw [e, ha, c2, e2]; simp
      have k := h j (by simp [e, hj])
      have : w j = 0 := by have := hw (Pi.single j 1); rw [k] at this; simpa [e] using this
      rw [k]; simp [b2, d2, c2, this, e]
    simpa [b1, c1, d1] using this

end ArtinAllFields.Cx.Adic
