import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.NormRelations
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.EulerLimit
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Point V 𝔏 ι) {N L : Subgroup (𝔾 p)} {S : Set (Place p)} {χ : 𝔾 p → Cˣ}
  {w : Place p} {φ φ' : 𝔾 p}

theorem H_spec (M w) : (P.H M w).coeff 0 = 1 ∧
    ∀ L : LimitField p, L.toSubgroup = M → ∀ h : P.Ok L.toSubgroup, w ∉ D.pR → (P.lim h).forms.Euler 1 w (P.H M w) := by
  refine Classical.epsilon_spec (p := fun Q : Polynomial O.WW => Q.coeff 0 = 1 ∧
    ∀ L : LimitField p, L.toSubgroup = M → ∀ h : P.Ok L.toSubgroup, w ∉ D.pR → (P.lim h).forms.Euler 1 w Q) ?_
  by_cases h : P.Ok M ∧ w ∉ D.pR
  · obtain ⟨L, rfl⟩ := P.exists_field h.1
    have := P.isOver h.1
    obtain ⟨Q, e⟩ := LimitEulerPolynomials.exists_euler (P.lim h.1) h.2
    exact ⟨Q, e.coeff_zero, fun L' k _ _ => by obtain rfl := OpenSubgroup.toSubgroup_injective k; exact e⟩
  · exact ⟨1, by simp, fun L e a b => (h ⟨e ▸ a, b⟩).elim⟩

theorem H_roots (hL : P.Ok L) (hw : w ∉ D.pR) : ∃ r, w.resDeg L = w.resDeg P.K * r ∧
    ∀ z, (P.H P.K w).eval₂ ι z = 0 → (P.H L w).eval₂ ι (z ^ r) = 0 := by
  have re := P.reach hL
  induction re with
  | refl => exact ⟨1, by simp⟩
  | tail re st ih =>
    have hM := P.admissibleMono hL st.1 re
    obtain ⟨r, e, h⟩ := ih hM
    obtain ⟨L, rfl⟩ := P.exists_field hL
    obtain ⟨M, rfl⟩ := P.exists_field hM
    have := P.isOver hL
    have := P.isOver hM
    obtain ⟨s, e', k⟩ := LimitEulerPolynomials.roots (P.lim hM) hw ((P.H_spec _ w).2 M rfl hM hw) (P.lim hL) ((P.H_spec _ w).2 L rfl hL hw)
      st.1 st.2 (P.bc hM hL st.1) ι
    exact ⟨r * s, by rw [e', e, mul_assoc], fun z m => by rw [pow_mul]; exact k _ (h z m)⟩

theorem H_ne (L w) : (P.H L w).map ι ≠ 0 := fun e => by
  simpa [(P.H_spec L w).1] using congrArg (·.coeff 0) e

theorem H_root (hL : P.Ok L) (hχ : P.Twist P.K S χ) (hw : w ∉ S) (f : w.IsFrob P.K φ) (f' : w.IsFrob L φ')
    (h : ((P.H P.K w).map ι).eval (χ φ : C) = 0) : ((P.H L w).map ι).eval (χ φ' : C) = 0 := by
  obtain ⟨r, e, k⟩ := P.H_roots hL fun m => hw (hχ.sub (P.S₀_eq ▸ m))
  obtain ⟨L, rfl⟩ := P.exists_field hL
  have m : φ' ∈ P.K.toSubgroup := P.K_eq ▸ P.le hL f'.1
  let ψ : P.K.toSubgroup →* Cˣ := .mk' (χ ·) fun a b => hχ.isChar a a.2 b b.2
  have : ψ ((⟨φ, f.1⟩ ^ r)⁻¹ * ⟨φ', m⟩) = 1 := hχ.unr w hw _ (Place.Aux.of_le f f' (P.K_eq ▸ P.le hL) e).1 (mul_mem (inv_mem (pow_mem f.1 r)) m)
  rw [map_mul, map_inv, inv_mul_eq_one, map_pow] at this
  rw [Polynomial.eval_map] at h ⊢
  rw [← show χ φ ^ r = χ φ' from this]; exact k _ h

theorem norm (hχ : P.Twist L S χ) (hw : w ∉ S) (f : w.IsFrob L φ) (x) :
    P.z L (S ∪ w.prime L) χ x = ((P.H L w).map ι).eval (χ φ : C) * P.z L S χ x := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
  have ok := hχ.ok
  obtain ⟨L, rfl⟩ := P.exists_field ok
  have := P.isOver ok
  have := Fact.mk hχ.level
  have : Fact (IsLevel L.toSubgroup (S ∪ w.prime L)) := ⟨hχ.level.union (Place.isPrimeSet_prime _ w)⟩
  have le : S ⊆ S ∪ w.prime L := Set.subset_union_left
  have hw' : w ∉ D.pR := fun m => hw (hχ.sub (P.S₀_eq ▸ m))
  obtain ⟨b, χ₀, i⟩ := P.exists_is hχ
  have i' : IsTwistOnBranch D χ b (χ₀.comp (Cl.map le_rfl le)) := ⟨i.1, fun g => by
    rw [i.2, ← show Cl.map le_rfl le (toCl _ _ g) = toCl _ S g from congrArg (toCl _ S) (Subtype.ext (by simp))]; rfl⟩
  have e : P.blk ok b (χ₀.comp (Cl.map le_rfl le)) = P.blk ok b χ₀ :=
    funext fun v => (P.isBlk_blk ok i').unique (P.isBlk_blk ok i) (by simp [SameAt])
  rw [P.z_eq ok i, P.z_eq ok i', form, form, e]
  split_ifs with good
  swap; · rw [mul_zero]
  have eu := LimitEulerPolynomials.euler_twist (P.lim ok) hw' ((P.H_spec _ w).2 L rfl ok hw') ((Fam.isFix_branchCharacter D b).res (P.le ok)).fin
    (fun w hw _ k => Fam.br_unramifiedOutside D b _ w hw _ k) (φ := ⟨φ, f.1⟩) f (a := ((cond b (D.ω φ) 1 : ℤˣ) : ℤ)) (by
      cases b
      exacts [Int.cast_one.trans (map_one (algebraMap ℂ_[p] (Ultra ℂ_[p]))).symm, (map_intCast (algebraMap ℂ_[p] (Ultra ℂ_[p])) _).symm])
  have wide := P.mv_wide hχ b
  obtain ⟨a1, a2⟩ := (P.mv ok b).hasΘ _ wide
  obtain ⟨b1, b2⟩ := (P.mv ok b).hasΘ _ (wide.mono le)
  have pt := (P.mv ok b).point
  generalize hQ : (P.H L w).comp _ = Q at eu
  have n := Fam.Values.IsΘ.norm b1 P.laws (φ := ⟨φ, f.1⟩) hw rfl f a1 eu le true
  rw [(P.mv ok b).norm wide le (pt.hol_ev (Q.aeval (Iwasawa.of O.WW (toCl _ S ⟨φ, f.1⟩)))) ?_ χ₀ (δ := P.blk ok b χ₀) rfl fun v => (good v).1]
  · rw [MultilinearMap.smul_apply, smul_eq_mul]
    rw [LimitEulerPolynomials.ev_aeval pt, ← hQ, i.eq ⟨φ, f.1⟩, Polynomial.eval_map, Polynomial.eval₂_comp, Polynomial.eval₂_mul_X, Polynomial.eval₂_C, map_intCast]
  filter_upwards [Edge.val_map (C := C) _ pt (Fam.isHom_map D.B (L := L) le_rfl le) (.id _) (b2 true), (Fam.edge D.B L S).val_algebraMap (C := C) pt,
    (Fam.edge D.B L S).val_mul (C := C) pt (Bdry.isOver_algebraMap (Q.aeval (Iwasawa.of O.WW (toCl _ S ⟨φ, f.1⟩)))) (a2 true)] with ψ h1 h2 h3
  rw [← h2, ← h3]; exact h1.symm.trans (congrArg ((Fam.edge D.B L S).val ι · ψ) n)

end ArtinSoluble.L.Purity₂.Mod.Point
