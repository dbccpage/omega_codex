import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.RigidHomomorphism
noncomputable section
namespace ArtinSoluble.C.Lev
open Module Matrix PowerSeries

section
variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]

theorem coeff_det_ne_zero [IsDomain R] [IsPrincipalIdealRing R] (D : Matrix n n R⟦X⟧)
    (h : ∀ x y, D.map constantCoeff *ᵥ x = 0 → D.map (coeff 1) *ᵥ x + D.map constantCoeff *ᵥ y = 0 → x = 0) :
    coeff (finrank R (LinearMap.ker (D.map constantCoeff).mulVecLin)) D.det ≠ 0 := by
  obtain ⟨B, hB, hB1⟩ : ∃ B : Matrix n n R⟦X⟧, D = (X : R⟦X⟧) • B + (D.map constantCoeff).map PowerSeries.C ∧
      B.map constantCoeff = D.map (coeff 1) :=
    ⟨.of fun i j => PowerSeries.mk fun k => coeff (k + 1) (D i j), Matrix.ext fun i j => eq_X_mul_shift_add_const _,
      by ext; simp⟩
  generalize D.map constantCoeff = A at *
  obtain ⟨I, J, h1, h2, h3⟩ : ∃ (I : Matrix n (Fin (finrank R (LinearMap.ker A.mulVecLin))) R) (J : Matrix (Fin (finrank R (LinearMap.ker A.mulVecLin))) n R),
      J * I = 1 ∧ A * I = 0 ∧ ∀ x, A *ᵥ x = 0 → (I * J) *ᵥ x = x := by
    obtain ⟨s, hs⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective A.mulVecLin.range_rangeRestrict
    let r := (LinearMap.id - s ∘ₗ A.mulVecLin.rangeRestrict).codRestrict (LinearMap.ker A.mulVecLin) fun x =>
      LinearMap.sub_mem_ker_iff.2 congr(($hs (A.mulVecLin.rangeRestrict x)).1).symm
    have hr (x : LinearMap.ker A.mulVecLin) : r x = x := Subtype.ext (by
      change x.1 - s (A.mulVecLin.rangeRestrict x) = _
      rw [show A.mulVecLin.rangeRestrict x = 0 from Subtype.ext x.2]; simp)
    have e := (finBasis R (LinearMap.ker A.mulVecLin)).equivFun
    refine ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ e.symm.toLinearMap), LinearMap.toMatrix' (e.toLinearMap ∘ₗ r),
      ext_iff_mulVec.2 fun x => ?_, ext_iff_mulVec.2 fun x => ?_, fun x hx => ?_⟩ <;> rw [← mulVec_mulVec]
    · simp [hr]
    · simp; exact (e.symm x).2
    · simp [hr ⟨x, hx⟩]
  let I' := I.map PowerSeries.C
  let J' := J.map PowerSeries.C
  have k1 : J' * I' = 1 := by rw [← Matrix.map_mul, h1]; simp
  have k2 : D * (I' * J') = (X : R⟦X⟧) • (B * (I' * J')) := by
    rw [hB, add_mul, ← Matrix.mul_assoc (A.map _), ← Matrix.map_mul (L := A), h2]; simp
  have k3 : I' * J' * (I' * J') = I' * J' := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc J', k1, Matrix.one_mul]
  have e : D = (D + (1 - X : R⟦X⟧) • (B * (I' * J'))) * (1 + I' * ((X - 1 : R⟦X⟧) • J')) := by
    rw [Matrix.mul_smul, mul_add, mul_one, Matrix.mul_smul, add_mul, k2, Matrix.smul_mul, mul_assoc, k3]
    ext i j : 1; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [e, det_mul, det_one_add_mul_comm, Matrix.smul_mul, k1, sub_smul X, one_smul, add_sub_cancel, det_smul, det_one, mul_one,
    Fintype.card_fin, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, RingHom.map_det]
  have e0 : constantCoeff.mapMatrix (D + (1 - X : R⟦X⟧) • (B * (I' * J'))) = D.map (coeff 1) * (I * J) + A := by
    rw [← hB1, hB]; ext; simp [Matrix.mul_apply, I', J', add_comm]
  rw [e0, Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨v, v0, hv⟩
  rw [add_mulVec, ← mulVec_mulVec] at hv
  have := h _ _ (by rw [mulVec_mulVec, ← Matrix.mul_assoc, h2]; simp) hv
  rw [this, mulVec_zero, zero_add] at hv
  exact v0 ((h3 v hv).symm.trans this)

variable (R) in
theorem exists_jets : ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R⟦X⟧ M) (a b : M →+ R),
    (∀ (r : R⟦X⟧) m, a (r • m) = constantCoeff r * a m) ∧
    (∀ (r : R⟦X⟧) m, b (r • m) = coeff 1 r * a m + constantCoeff r * b m) ∧
    (∀ m, a m = 0 → b m = 0 → m = 0) ∧ ∀ x y, ∃ m, a m = x ∧ b m = y := by
  let _ : SMul R⟦X⟧ (R × R) := ⟨fun r m => (constantCoeff r * m.1, coeff 1 r * m.1 + constantCoeff r * m.2)⟩
  have e (r : R⟦X⟧) (m : R × R) : r • m = (constantCoeff r * m.1, coeff 1 r * m.1 + constantCoeff r * m.2) := rfl
  refine ⟨R × R, _, .ofMinimalAxioms ?_ ?_ ?_ ?_, .fst R R, .snd R R, fun _ _ => rfl, fun _ _ => rfl,
    fun m a b => Prod.ext (x := m) (y := 0) a b, fun x y => ⟨(x, y), rfl, rfl⟩⟩ <;> intros <;> ext <;> simp [e, coeff_one_mul] <;> ring
end

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {T Z : Set (Place p)}

theorem Rigid.coeff_ne_zero {l : K.toSubgroup → ℚ_[p]} (hl : Rigid T Z l) {ρ : MatRep K.toSubgroup Unit ℤ_[p]⟦X⟧}
    (ρ0 : ∀ g, constantCoeff (ρ g () ()) = 1) {d : ℚ_[p]} (d0 : d ≠ 0) (ρ1 : ∀ g, l g = (coeff 1 (ρ g () ()) : ℤ_[p]) * d)
    (hZ : IsStable K Z) {r n : ℕ} {v : Fin (r + 1) → Place p} (hv : IsReps K Z v) {D : Matrix (Fin n) (Fin n) ℤ_[p]⟦X⟧} {u}
    (P : Presents (ρ.H1 ℤ_[p]⟦X⟧ T Z) D u) : ∃ k ≤ r, coeff k D.det ≠ 0 := by
  obtain ⟨M, _, _, a, b, ha, hb, ex, sur⟩ := exists_jets ℤ_[p]
  choose jet ja jb using sur
  have ma {m} (U : Matrix m (Fin n) ℤ_[p]⟦X⟧) (x y : _ → _) (i) :
      a (mvec U (fun j => jet (x j) (y j)) i) = (U.map constantCoeff *ᵥ x) i := by simp [mvec, mulVec, dotProduct, ha, ja]
  have mb {m} (U : Matrix m (Fin n) ℤ_[p]⟦X⟧) (x y : _ → _) (i) :
      b (mvec U (fun j => jet (x j) (y j)) i) = (U.map (coeff 1) *ᵥ x + U.map constantCoeff *ᵥ y) i := by
    simp [mvec, mulVec, dotProduct, hb, ja, jb, Finset.sum_add_distrib]
  have dv (k : ℕ) : ∀ m ∈ Ring.jacobson ℤ_[p]⟦X⟧ ^ k • (⊤ : Submodule ℤ_[p]⟦X⟧ M),
      (p : ℤ_[p]) ^ k ∣ a m ∧ (p : ℤ_[p]) ^ k ∣ p * b m := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro m hm
      rw [pow_succ', Submodule.mul_smul] at hm
      refine Submodule.smul_induction_on hm (fun c hc m hm => ?_) fun x y s t => ?_
      · rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hc
        obtain ⟨e, he⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.mem_nonunits.1 (mt isUnit_iff_constantCoeff.2 hc))
        obtain ⟨⟨s, hs⟩, t, ht⟩ := ih m hm
        rw [ha, hb, he, hs]
        exact ⟨⟨e * s, by ring⟩, coeff 1 c * s + e * t, by linear_combination p * e * ht⟩
      · rw [map_add, map_add, mul_add]; exact ⟨s.1.add t.1, s.2.add t.2⟩
  have st (g : K.toSubgroup) (w) (hw : w ∈ Z) : g • w ∈ Z := hZ g g.2 w hw
  have z0 := hv.mem 0
  have kill {h : K.toSubgroup → ℤ_[p]} (hh : IsHom T h) (c : Place p → ℤ_[p]) (c0 : c (v 0) = 0)
      (e : ∀ w ∈ Z, ∀ g : K.toSubgroup, g • w = w → h g = coeff 1 (ρ g () ()) * c w) (g) : h g = 0 := by
    obtain ⟨t, ht⟩ := hl.span _ hh.coe fun w hw => ⟨c w / d, fun g hg => by
      rw [e w hw g hg, ρ1, PadicInt.coe_mul]; field_simp⟩
    obtain rfl : t = 0 := by_contra fun t0 => hl.ne _ z0 fun g hg => by simpa [e _ z0 g hg, c0, t0] using ht g
    simpa using ht g
  have sym (s) (hs : IsSymbol ℤ_[p]⟦X⟧ (ρ.tensor M) (inertiaOff K T) Z s) :
      (∀ w ∈ Z, a (s (w, v 0) ()) = 0) ∧ ∀ g : K.toSubgroup, s (v 0, g • v 0) = 0 := by
    have c := hs.cocycle st z0
    have e0 : ∀ g : K.toSubgroup, a (s (v 0, g • v 0) ()) = 0 := kill ⟨fun x y => by simp [c.mul, mvec, ha, ρ0],
      continuous_of_dvd fun k g => ((c.cont.apply ()).eventually_mem_top k g).mono fun _ e => by simpa using (dv _ _ e).1,
      fun w hw g hg => by simp [c.unr g ⟨w, hw, hg⟩]⟩ 0 rfl fun w hw g hg => by
        simp [hs.cocycle_eq st z0 hw, hg, mvec, ha, ρ0]
    have loc (w) (hw : w ∈ Z) (g : K.toSubgroup) (hg : g • w = w) :
        b (s (v 0, g • v 0) ()) = coeff 1 (ρ g () ()) * a (s (w, v 0) ()) := by
      simp [hs.cocycle_eq st z0 hw, hg, mvec, hb, ρ0]
    have e1 : ∀ g : K.toSubgroup, b (s (v 0, g • v 0) ()) = 0 := kill ⟨fun x y => by simp [c.mul, mvec, hb, ρ0, e0],
      continuous_of_dvd fun k g => ((c.cont.apply ()).eventually_mem_top (k + 1) g).mono fun _ e => by
        have := (dv _ _ e).2
        rwa [pow_succ', mul_dvd_mul_iff_left PadicInt.prime_p.ne_zero, map_sub] at this,
      fun w hw g hg => by simp [c.unr g ⟨w, hw, hg⟩]⟩ _ (by simp [hs.self]) loc
    exact ⟨fun w hw => by_contra fun e => hl.ne w hw fun g hg => by
      simp [ρ1, (mul_eq_zero_iff_right e).1 ((loc w hw g hg).symm.trans (e1 g))], fun g => funext fun _ => ex _ (e0 g) (e1 g)⟩
  have sol (x y) (h1 : D.map constantCoeff *ᵥ x = 0) (h2 : D.map (coeff 1) *ᵥ x + D.map constantCoeff *ᵥ y = 0) :
      mvec D (fun j => jet (x j) (y j)) = 0 := funext fun i => ex _ (by rw [ma, h1]; rfl) (by rw [mb, h2]; rfl)
  have inj (x) (h1 : D.map constantCoeff *ᵥ x = 0) (h2 : ∀ i : Fin r, ((u (v i.succ, v 0)).map constantCoeff *ᵥ x) () = 0) :
      x = 0 := by
    have h3 := sol 0 x (by simp) (by simpa)
    have hs : IsSymbol _ _ _ _ _ := (P M).mapsTo h3
    have := hs.ext (ρ.H1 ℤ_[p]⟦X⟧ T Z M).zero_mem st z0 (sym _ hs).2 fun w hw => by
      obtain ⟨i, g, hg, rfl⟩ := hv.surj w hw
      refine ⟨⟨g⁻¹, inv_mem hg⟩, ?_⟩
      rw [Subgroup.mk_smul, inv_smul_smul]
      exact i.cases (hs.self _) fun i => funext fun _ => ex _ ((sym _ hs).1 _ (hv.mem _)) ((mb ..).trans (by simpa using h2 i))
    have := (P M).injOn h3 (matVecLin M D).map_zero (this.trans (funext fun t => (matVecLin M (u t)).map_zero.symm))
    exact funext fun j => by simpa [jb] using congr(b ($this j))
  refine ⟨_, ?_, coeff_det_ne_zero D fun x y h1 h2 => inj x h1 fun i =>
    (ma ..).symm.trans ((sym _ ((P M).mapsTo (sol x y h1 h2))).1 _ (hv.mem _))⟩
  exact (LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero
    ((Matrix.of fun (i : Fin r) j => constantCoeff (u (v i.succ, v 0) () j)).mulVecLin.domRestrict
      (LinearMap.ker (D.map constantCoeff).mulVecLin))).2
    fun x e => Subtype.ext (inj x x.2 (congrFun e)))).trans (by simp)

end ArtinSoluble.C.Lev
