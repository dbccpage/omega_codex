import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.Vanishing
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.Intertwining

open Complex Matrix MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.B
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {z : Fin n → ℂ} {K : IntermediateField ℚ ℂ}
  {O O' : Set ℂ} {A A' : Subring (Tot Φ {z} → ℂ)} {X : Dat A 0 g Φ.ι} {X' : Dat A' 0 g Φ.ι}
  (m : Model Φ {z} O Fin.elim0 A X) (m' : Model Φ {z} O' Fin.elim0 A' X') (h : FibreProperties Φ z K)
  {E : (Fin (g + g) → ℂ) → ℂ} (dE : Differentiable ℂ E) (n0 : E ≠ 0) {H : A'} (hH : ∀ x : Dom Φ z, E x ≠ 0 → H.1 (pt x) ≠ 0)
  {U : Mx g ℂ} {x₀ : Fin (g + g) → ℂ} (hT : ∀ x : Dom Φ z, E x ≠ 0 → U *ᵥ x + x₀ ∈ Dom Φ z)

def IsScaledPullback₂ (c : A') (f : A) (y : A') : Prop := ∀ (x : Dom Φ z) (hx : E x ≠ 0), c.1 (pt x) * f.1 (pt ⟨_, hT x hx⟩) = y.1 (pt x)

include m m' h dE n0 hH in
theorem pull {S : Type} [CommRing S] (π : A' →+* S) (uπ : IsUnit (π H)) (d : Fin (g + g) → Derivation ℤ S S) (hd : ∀ s x, π (X'.d s x) = d s (π x))
    (N : Mx g A') (hN : ∀ t w, U *ᵥ dir Φ z t = ∑ s, (N s t).1 w • dir Φ z s) (fr : ∀ f : A, ∃ k y, IsScaledPullback₂ hT (H ^ k) f y) :
    ∃ F : A →+* S, (∀ c f y, IsScaledPullback₂ hT c f y → π c * F f = π y) ∧ ∀ f t, d t (F f) = ∑ s, F (X.d s f) * π (N s t) := by
  let W := {x : Dom Φ z // E x ≠ 0}
  let r : A' →+* W → ℂ := Pi.ringHom fun x => (Pi.evalRingHom _ (pt x.1)).comp A'.subtype
  let p : A →+* W → ℂ := Pi.ringHom fun x => (Pi.evalRingHom _ (pt ⟨_, hT x.1 x.2⟩)).comp A.subtype
  have q : ∀ {c f y}, IsScaledPullback₂ hT c f y → r c * p f = r y := fun e => funext fun x => e x.1 x.2
  obtain ⟨l, M, a, b, j, e1, e2, e3⟩ := alg_pull r ((injective_iff_map_eq_zero _).2 fun f e => van m' h dE n0 fun x hx => congrFun e ⟨x, hx⟩) π
    (Pi.isUnit_iff.2 fun x => (hH x.1 x.2).isUnit) uπ p fun f => (fr f).imp fun k => .imp fun y => q
  have t1 : ∀ c f y, IsScaledPullback₂ hT c f y → π c * M (b f) = π y := fun c f y e => by
    rw [← e2, ← e2, ← map_mul]; exact congrArg M (j (by rw [map_mul, e1, e1, e3, q e]))
  refine ⟨M.comp b, t1, fun f t => ?_⟩
  obtain ⟨k, y, e⟩ := fr f
  have u : IsUnit (π (H ^ k)) := map_pow π H k ▸ uπ.pow k
  generalize H ^ k = c at e u
  have t2 : r c * ∑ s, p (X.d s f) * r (N s t) + p f * r (X'.d t c) = r (X'.d t y) := by
    obtain ⟨Gc, rc⟩ := rep m' h c
    obtain ⟨Gy, ry⟩ := rep m' h y
    obtain ⟨Gf, rf⟩ := rep m h f
    funext ⟨x, hx⟩
    have D := (rc x).1.hasFDerivAt.fun_mul ((rf ⟨_, hT x hx⟩).1.hasFDerivAt.comp x.1 ((LinearMap.toContinuousLinearMap U.mulVecLin).hasFDerivAt.add_const x₀))
    have D' : HasFDerivAt Gy _ x.1 := D.congr_of_eventuallyEq (by
      filter_upwards [h.opn.mem_nhds x.2, dE.continuous.continuousAt.eventually_ne hx] with w a b
      exact ((ry ⟨w, a⟩).2.symm.trans (e ⟨w, a⟩ b).symm).trans (congrArg₂ (· * ·) (rc _).2 (rf _).2))
    refine .trans ?_ ((d_val m' h ry t x).trans (congrArg (· (dir Φ z t)) D'.fderiv)).symm
    rw [Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
    change c.1 (pt x) * ∑ s, (X.d s f).1 (pt ⟨_, hT x hx⟩) * (N s t).1 (pt x) + f.1 (pt ⟨_, hT x hx⟩) * (X'.d t c).1 (pt x) =
      Gc x * fderiv ℂ Gf (U *ᵥ x + x₀) (U *ᵥ dir Φ z t) + Gf (U *ᵥ x + x₀) * fderiv ℂ Gc x (dir Φ z t)
    rw [d_val m' h rc, (rc x).2, (rf _).2, hN t (pt x), map_sum]
    congr 2
    exact Finset.sum_congr rfl fun s _ => by rw [d_val m h rf, map_smul, smul_eq_mul, mul_comm]
  simp only [← e1, ← e3, ← map_mul, ← map_sum, ← map_add] at t2
  have t3 := congrArg M (j t2)
  simp only [map_add, map_mul, map_sum, e2, hd, ← t1 c f y e, Derivation.leibniz, smul_eq_mul, add_left_inj] at t3
  exact (u.mul_left_cancel t3).symm

variable {q : ℕ} [Fact q.Prime] {Y Y' : Amb q 0 g Φ.ι} {ρ : X.L →+* ℤ_[q]} {ρ' : X'.L →+* ℤ_[q]} {π : A →+* Y.A} {π' : A' →+* Y'.A} {e e'}

include m' in
theorem πB (y : Y'.Hat X' H ρ' π' e') (s) : ∀ x ∈ X'.B s, π' x ∈ Y'.X.B s :=
  chartRing_le_of_generators m' (V := (Y'.X.B s).comap π') (fun x hx => localisation_L_le_B y.ok s (((y.map.1 ⟨x, hx⟩).symm ▸ (e' _).2 :))) fun i hi j => ((y.map.2.1 i j).symm ▸ uB y.ok hi j :)
include m' in
theorem πn (y : Y'.Hat X' H ρ' π' e') (x) : ‖π' x‖ ≤ 1 :=
  m_all m' (V := (ub y.ok.odd.2.1).comap π') (fun x hx => y.ok.sat.1.2.1 _ (((y.map.1 ⟨x, hx⟩).symm ▸ (e' _).2 :)))
    (fun i j => ((y.map.2.1 i j).symm ▸ nu y.ok i j :)) (fun i k => ((y.map.2.2.1 i k).symm ▸ (satG y.ok i).2.1 _ (pG y.ok (Set.mem_singleton i) k) :)) x

include m m' h dE n0 hH in
theorem pull_nat (hNat : NatRow) (y : Y.Hat X 1 ρ π e) (y' : Y'.Hat X' H ρ' π' e') (hL : ∀ x : X.L, ∃ x' : X'.L, ρ' x' = ρ x ∧ ∀ w w', x.1.1 w = x'.1.1 w')
    (N : Mx g X'.L) (hN : ∀ t w, U *ᵥ dir Φ z t = ∑ s, (N s t).1.1 w • dir Φ z s) (hz : ∀ k l, N (zi k) (wi l) = 0)
    {β : Type} [Fintype β] (i : β → Φ.ι → Φ.ι) (on : ∀ k, ∃ b j, i b j = k) (c : β → Φ.ι → A') (hB : ∀ b j, c b j ∈ X'.B {j}) (dv : ∀ b j, c b j ∣ H)
    (cov : ∀ j, ∃ a : β → A', (∀ b, a b ∈ X'.B {j}) ∧ ∑ b, a b * c b j = 1)
    (hu : ∀ b j k, ∃ y ∈ X'.B {j}, IsScaledPullback₂ hT (c b j) (X.u (i b j) k) y)
    (hp : ∀ b j k, ∃ y ∈ X'.B {j}, IsScaledPullback₂ hT (c b j) (X.ph (i b j) k) (y + c b j * ∑ l, N (wi k) (wi l) * X'.ph j l))
    {F F'} {T T' : Mx g ℤ_[q]} (fr : Amb.Fr F) (fr' : Amb.Fr F') (t : Amb.Has F (T.map fun x => (e x).1)) (t' : Amb.Has F' (T'.map fun x => (e' x).1)) :
    N.map ρ' * T' = T * N.map ρ' := by
  let V : Subring A :=
    { carrier := {f | ∃ k y, IsScaledPullback₂ hT (H ^ k) f y}
      mul_mem' := fun ⟨k, y, a⟩ ⟨l, w, b⟩ => ⟨k + l, y * w, fun x hx => by
        simpa [pow_add, mul_mul_mul_comm] using congrArg₂ (· * ·) (a x hx) (b x hx)⟩
      one_mem' := ⟨0, 1, fun x hx => by simp⟩
      add_mem' := fun ⟨k, y, a⟩ ⟨l, w, b⟩ => ⟨k + l, H ^ l * y + H ^ k * w, fun x hx => by
        simp only [pow_add, Subring.coe_mul, Subring.coe_add, Pi.mul_apply, Pi.add_apply, ← a x hx, ← b x hx]; ring⟩
      zero_mem' := ⟨0, 0, fun x hx => by simp⟩
      neg_mem' := fun ⟨k, y, a⟩ => ⟨k, -y, fun x hx => by simpa using a x hx⟩ }
  have up : ∀ b j f y, IsScaledPullback₂ hT (c b j) f y → f ∈ V := fun b j f y a => by
    obtain ⟨w, hw⟩ := dv b j
    exact ⟨1, w * y, fun x hx => by simp only [pow_one, hw, Subring.coe_mul, Pi.mul_apply, ← a x hx]; ring⟩
  have fq : ∀ f, f ∈ V := m_all m (fun x hx => (hL ⟨x, hx⟩).elim fun x' a => ⟨0, x', fun _ _ => (one_mul _).trans (a.2 _ _)⟩)
    (fun k l => by obtain ⟨b, j, rfl⟩ := on k; exact (hu b j l).elim fun _ a => up _ _ _ _ a.2)
    fun k l => by obtain ⟨b, j, rfl⟩ := on k; exact (hp b j l).elim fun _ a => up _ _ _ _ a.2
  obtain ⟨v, nv, hv⟩ := y'.map.2.2.2.2.1
  have o := y'.ok.odd.2.1
  obtain ⟨f, f1, f2⟩ := pull m m' h dE n0 hH hT π' (.of_mul_eq_one_right _ hv) Y'.X.d y'.map.2.2.2.1 (N.map (↑)) hN fq
  obtain ⟨φ, p1, p2, -⟩ := y.univ 0 Y' f (Y'.X.L.subtype.comp e'.toRingHom) (fun x => by
      obtain ⟨k, w, a⟩ := fq x
      have := (ub o).mul_mem ((ub o).pow_mem nv k) (πn m' y' w)
      rwa [← f1 _ _ _ a, map_pow, ← mul_assoc, ← mul_pow, hv, one_pow, one_mul] at this)
    (fun x => y'.ok.sat.1.2.1 _ (e' x).2) (fun x => by
      obtain ⟨x', a, b⟩ := hL x
      have := f1 1 x x' fun _ _ => (one_mul _).trans (b _ _)
      rw [map_one, one_mul, y'.map.1, a] at this
      exact this) ⟨1, o.le, by simp⟩
  have p3 : ∀ x, φ (π x) = f x := RingHom.congr_fun p2
  have j0 : ∀ x t, Y'.X.d t (φ (π x)) = ∑ s, φ (Y.X.d s (π x)) * e' (N.map ρ' s t) := fun x t => by
    simp only [← y.map.2.2.2.1, p3, f2, Matrix.map_apply, y'.map.1]
  choose w hw using dv
  refine nat_w hNat y.ok y'.ok e e' φ p1 _ T T' (fun k l => by rw [Matrix.map_apply, hz, map_zero]) (fun i j => y.map.2.1 i j ▸ j0 _) (fun i j => y.map.2.2.1 i j ▸ j0 _)
    i (fun b j => π' (c b j)) (fun b j => v * π' (w b j)) (fun b j => πB m' y' _ _ (hB b j)) (fun b j => (ub o).mul_mem nv (πn m' y' _))
    (fun b j => by rw [mul_assoc, ← map_mul, mul_comm (w b j), ← hw, hv]) (fun j => ?_) (fun b j k => ?_) (fun b j k => ?_) fr fr' t t'
  · obtain ⟨a, h1, h2⟩ := cov j
    exact ⟨fun b => π' (a b), fun b => localisation_B_le_G y'.ok _ (πB m' y' _ _ (h1 b)), by simpa using congrArg π' h2⟩
  · obtain ⟨x, h1, h2⟩ := hu b j k
    rw [← y.map.2.1, p3, f1 _ _ _ h2]
    exact πB m' y' _ _ h1
  · obtain ⟨x, h1, h2⟩ := hp b j k
    rw [← y.map.2.2.1, p3, f1 _ _ _ h2]
    simp only [map_add, map_mul, map_sum, y'.map.1, y'.map.2.2.1]
    exact add_mem (localisation_B_le_G y'.ok _ (πB m' y' _ _ h1)) (mul_mem (localisation_B_le_G y'.ok _ (πB m' y' _ _ (hB b j)))
      (sum_mem fun l _ => mul_mem (localisation_B_le_G y'.ok _ (localisation_L_le_B y'.ok _ (e' _).2)) (pG y'.ok (Set.mem_singleton j) l)))

end MumfordTateTateForms.LG.LevelRing.B
