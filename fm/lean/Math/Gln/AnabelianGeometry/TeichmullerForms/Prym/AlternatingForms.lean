import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Siegel Matrix Module

namespace AlternatingForms
variable {L : Type*} [AddCommGroup L] {E : LinearMap.BilinForm ℤ L}

theorem exists_eq_mul (φ : Dual ℤ L) {e : L} (pos : 0 < φ e) (least : ∀ y, 0 < φ y → φ e ≤ φ y) :
    ∃ α : Dual ℤ L, α e = 1 ∧ ∀ y, φ y = φ e * α y := by
  have dvd (y) : φ e ∣ φ y := by
    have h : φ (y - (φ y / φ e) • e) = φ y % φ e := by simp [Int.emod_def, mul_comm]
    refine Int.dvd_of_emod_eq_zero (le_antisymm (not_lt.1 fun h' => ?_) (Int.emod_nonneg _ pos.ne'))
    exact (Int.emod_lt_of_pos _ pos).not_ge (h ▸ least _ (h ▸ h'))
  exact ⟨(AddMonoidHom.mk' (φ · / φ e) fun y z => by simp [Int.add_ediv_of_dvd_left (dvd y)]).toIntLinearMap,
    Int.ediv_self pos.ne', fun y => (Int.mul_ediv_cancel' (dvd y)).symm⟩

theorem exists_plane (hE : E.IsAlt) (h : E ≠ 0) : ∃ (d : ℤ) (e f : L) (α β : Dual ℤ L), d ≠ 0 ∧ α e = 1 ∧
    β f = 1 ∧ (∀ y, E y f = d * α y) ∧ ∀ y, E e y = d * β y := by
  obtain ⟨_, ⟨pos, e, f, rfl⟩, least⟩ := Int.exists_least_of_bdd (P := fun d => 0 < d ∧ ∃ e f, E e f = d)
    ⟨0, fun _ h => h.1.le⟩ (by
      obtain ⟨e, f, h⟩ : ∃ e f, E e f ≠ 0 := by simpa [LinearMap.ext_iff] using h
      obtain h | h := h.lt_or_gt
      exacts [⟨_, neg_pos.2 h, f, e, (hE.neg_eq e f).symm⟩, ⟨_, h, e, f, rfl⟩])
  obtain ⟨α, hαe, hα⟩ := exists_eq_mul (E.flip f) (e := e) pos fun y h => least _ ⟨h, y, f, rfl⟩
  obtain ⟨β, hβf, hβ⟩ := exists_eq_mul (E e) pos fun y h => least _ ⟨h, e, y, rfl⟩
  exact ⟨_, e, f, α, β, pos.ne', hαe, hβf, hα, hβ⟩

variable [Module.Finite ℤ L]

theorem exists_coordinates (hE : E.IsAlt) : ∃ (h : ℕ) (d : Fin h → ℤ) (α β : Fin h → Dual ℤ L),
    (∀ i, d i ≠ 0) ∧ (∀ y z, E y z = ∑ i, d i * (α i y * β i z - β i y * α i z)) ∧
      (∀ y, E y = 0 → ∀ i, α i y = 0 ∧ β i y = 0) ∧ ∀ a b : Fin h → ℤ, ∃ y, ∀ i, α i y = a i ∧ β i y = b i := by
  induction hN : LinearMap.ker E using WellFoundedGT.induction generalizing E with | _ N ih =>
  subst hN
  obtain rfl | h := eq_or_ne E 0
  · exact ⟨0, 0, 0, 0, by simp⟩
  obtain ⟨d, e, f, α, β, hd, αe, βf, hα, hβ⟩ := exists_plane hE h
  have αf : α f = 0 := by simpa [hE f, hd] using hα f
  have βe : β e = 0 := by simpa [hE e, hd] using hβ e
  obtain ⟨E', hE'⟩ : ∃ E' : LinearMap.BilinForm ℤ L, ∀ y z, E' y z = E y z - d * (α y * β z - β y * α z) :=
    ⟨E - d • (α.smulRight β - β.smulRight α), fun _ _ => rfl⟩
  have radical {y} (hy : E y = 0) : α y = 0 ∧ β y = 0 :=
    ⟨by simpa [hy, hd] using hα y, by simpa [← hE.neg_eq y e, hy, hd] using hβ y⟩
  have le {y} (hy : E y = 0) : E' y = 0 := by ext; simp [hE', hy, radical hy]
  have he : E' e = 0 := by ext; simp [hE', hβ, αe, βe]
  have hf : E' f = 0 := by ext y; simp [hE', ← hE.neg_eq y f, hα, αf, βf]
  obtain ⟨h, d', α', β', hd', sum, radical', onto⟩ := ih (LinearMap.ker E')
    (lt_of_le_not_ge (fun _ => le) fun h => by simpa [αe] using radical (h (x := e) he))
    (fun y => by simp [hE', hE y, mul_comm]) rfl
  refine ⟨h + 1, Fin.cons d d', Fin.cons α α', Fin.cons β β', Fin.cases hd hd',
    fun y z => by simp [Fin.sum_univ_succ, ← sum, hE'],
    fun y hy => Fin.cases (radical hy) (radical' y (le hy)), fun a b => ?_⟩
  obtain ⟨y, hy⟩ := onto (a ∘ .succ) (b ∘ .succ)
  exact ⟨y + (a 0 - α y) • e + (b 0 - β y) • f,
    Fin.cases (by simp [αe, αf, βe, βf]) fun i => by simp [hy, radical' e he, radical' f hf]⟩

theorem exists_normalForm (hE : E.IsAlt) (hn : ∀ y, E y = 0 → y = 0) :
    ∃ (h : ℕ) (d : Fin h → ℤ) (b : L ≃ₗ[ℤ] Fin h ⊕ Fin h → ℤ), (∀ i, d i ≠ 0) ∧
      ∀ y z, E y z = ∑ i, d i * (b y (.inl i) * b z (.inr i) - b y (.inr i) * b z (.inl i)) := by
  obtain ⟨h, d, α, β, hd, sum, -, onto⟩ := exists_coordinates hE
  refine ⟨h, d, .ofBijective (.pi (Sum.elim α β))
    ⟨(injective_iff_map_eq_zero _).2 fun y hy => hn y ?_, fun a => ?_⟩, hd, sum⟩
  · have : (∀ i, α i y = 0) ∧ ∀ i, β i y = 0 := Sum.forall.1 (congrFun hy)
    ext
    simp [sum, this]
  · exact (onto (a ∘ .inl) (a ∘ .inr)).imp fun y hy => funext (Sum.forall.2 (forall_and.1 hy))

theorem exists_sublattice (hE : E.IsAlt) (hn : ∀ y, E y = 0 → y = 0) {c : ℤ}
    (hs : ∀ (f : Dual ℤ L) (d : ℤ) (y : L), d ≠ 0 → E y = d • f → ∃ l, E l = c • f) :
    ∃ (h : ℕ) (b : (Fin h ⊕ Fin h → ℤ) →ₗ[ℤ] L), finrank ℤ L = 2 * h ∧
      (∀ y z, E (b y) (b z) = c * pairing y z) ∧ ∀ l, ∃ y, b y = c • l := by
  obtain ⟨h, d, b, hd, sum⟩ := exists_normalForm hE hn
  have dvd (i) : ∃ q, d i * q = c := by
    obtain ⟨l, hl⟩ := hs (.proj (.inr i) ∘ₗ b.toLinearMap) (d i) (b.symm (Pi.single (.inl i) 1)) (hd i)
      (by ext; simp [sum, Pi.single_apply])
    exact ⟨b l (.inl i), by simpa [sum, Pi.single_apply] using congr($hl (b.symm (Pi.single (.inr i) 1)))⟩
  choose q hq using dvd
  refine ⟨h, b.symm.toLinearMap ∘ₗ .mulLeft ℤ (Sum.elim q 1), by simp [b.finrank_eq, two_mul], fun y z => ?_,
    fun l => ⟨Sum.elim d (fun _ => c) * b l, b.injective ?_⟩⟩
  · rw [sum, pairing, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [← hq i]; ring
  · ext (i | i) <;> simp [← mul_assoc, mul_comm (q i), hq]

end AlternatingForms

variable {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]

theorem exists_symplectic_sublattice {E : LinearMap.BilinForm ℤ L} (hE : E.IsAlt) {c : ℤ} (hc : c ≠ 0)
    (hs : ∀ f : Dual ℤ L, ∃ l, E l = c • f) :
    ∃ (h : ℕ) (b : (Fin h ⊕ Fin h → ℤ) →ₗ[ℤ] L), finrank ℤ L = 2 * h ∧
      (∀ y z, E (b y) (b z) = c * pairing y z) ∧ ∀ l, ∃ y, b y = c • l := by
  refine AlternatingForms.exists_sublattice hE (fun y hy => (forall_dual_apply_eq_zero_iff ℤ y).1 fun f => ?_)
    fun f _ _ _ _ => hs f
  obtain ⟨l, hl⟩ := hs f
  simpa [hl, hy, hc] using hE.neg_eq l y

theorem exists_symplectic_matrix {κ : Type*} [Fintype κ] [DecidableEq κ] {E : Matrix κ κ ℤ} (hE : Eᵀ = -E)
    {c : ℤ} (hc : c ≠ 0) (hd : E.det ∣ c) :
    ∃ (h : ℕ) (B : Matrix κ (Fin h ⊕ Fin h) ℤ), Fintype.card κ = 2 * h ∧
      (∀ y z, B *ᵥ y ⬝ᵥ E *ᵥ B *ᵥ z = c * pairing y z) ∧ ∀ l, ∃ y, B *ᵥ y = c • l := by
  have alt : E.toBilin'.IsAlt := fun y => by
    have := dotProduct_mulVec y E y
    rw [← mulVec_transpose, hE, neg_mulVec, neg_dotProduct, dotProduct_comm (E *ᵥ y)] at this
    rw [toBilin'_apply']
    omega
  obtain ⟨h, b, rank, hb, onto⟩ := exists_symplectic_sublattice alt hc fun f => by
    obtain ⟨q, rfl⟩ := hd
    refine ⟨(fun i => q * f (Pi.single i 1)) ᵥ* E.adjugate, (Pi.basisFun ℤ κ).ext fun i => ?_⟩
    rw [toBilin'_apply', dotProduct_mulVec, vecMul_vecMul, adjugate_mul, vecMul_smul]
    simp [mul_assoc]
  refine ⟨h, b.toMatrix', by simpa using rank, ?_⟩
  simpa only [LinearMap.toMatrix'_mulVec, toBilin'_apply'] using And.intro hb onto

end MainClauses.AnabelianReciprocity.Forms.Prym
