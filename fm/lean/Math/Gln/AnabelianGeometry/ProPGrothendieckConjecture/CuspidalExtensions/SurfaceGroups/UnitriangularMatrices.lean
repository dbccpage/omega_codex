import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
@[ext] structure UpperUnitriangularThree (R : Type) where
  x : R
  y : R
  z : R
section
variable {R : Type} [CommRing R]
instance InstMulUpperUnitriangularThree : Mul (UpperUnitriangularThree R) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩
instance InstOneUpperUnitriangularThree : One (UpperUnitriangularThree R) := ⟨⟨0, 0, 0⟩⟩
instance InstInvUpperUnitriangularThree : Inv (UpperUnitriangularThree R) := ⟨fun a => ⟨-a.x, -a.y, -a.z + a.x * a.y⟩⟩
private theorem mul_def (a b : UpperUnitriangularThree R) : a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩ := rfl
private theorem one_def : (1 : UpperUnitriangularThree R) = ⟨0, 0, 0⟩ := rfl
private theorem inv_def (a : UpperUnitriangularThree R) : a⁻¹ = ⟨-a.x, -a.y, -a.z + a.x * a.y⟩ := rfl
instance InstGroupUpperUnitriangularThree : Group (UpperUnitriangularThree R) := Group.ofLeftAxioms
  (fun a b c => by ext <;> simp only [mul_def] <;> ring)
  (fun a => by ext <;> simp only [mul_def, one_def] <;> ring)
  (fun a => by ext <;> simp only [mul_def, one_def, inv_def] <;> ring)
private def eqv : UpperUnitriangularThree R ≃ R × R × R := ⟨fun a => (a.x, a.y, a.z), fun a => ⟨a.1, a.2.1, a.2.2⟩, fun _ => rfl, fun _ => rfl⟩
private def unitriangularCentreHom : Multiplicative R →* UpperUnitriangularThree R := ⟨⟨fun r => ⟨0, 0, toAdd r⟩, rfl⟩, fun a b => by ext <;> simp [mul_def]⟩
private theorem zz_ofAdd_eq_central (r : R) : unitriangularCentreHom (ofAdd r) = ⟨0, 0, r⟩ := rfl
private theorem prod_ofFn_zz_eq_zz_sum {n : ℕ} (e : Fin n → R) : (List.ofFn fun i => unitriangularCentreHom (ofAdd (e i))).prod = unitriangularCentreHom (ofAdd (∑ i, e i)) := by
  rw [ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn]; rfl
private theorem pw (a : UpperUnitriangularThree R) (m : ℕ) : (a ^ m).x = m * a.x ∧ ∃ c, (a ^ m).z = m * a.z + c * a.x := by
  induction m with
  | zero => exact ⟨by simp [one_def], 0, by simp [one_def]⟩
  | succ m ih =>
    obtain ⟨h, c, hc⟩ := ih
    rw [pow_succ, mul_def]
    exact ⟨by simp only [h]; push_cast; ring, c + m * a.y, by simp only [h, hc]; push_cast; ring⟩
end
variable {p : ℕ} [hp : Fact p.Prime]
private theorem pow_prime_ne_unitriangularCentreHom_one (a : UpperUnitriangularThree (ZMod (p ^ 2))) : a ^ p ≠ unitriangularCentreHom (ofAdd 1) := by
  intro h
  obtain ⟨h1, c, h2⟩ := pw a p
  rw [h, zz_ofAdd_eq_central] at h1 h2
  simp only at h1 h2
  have h0 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self _
  push_cast at h0
  have : ((p : ℕ) : ZMod (p ^ 2)) = 0 := by linear_combination p * h2 + a.z * h0 - c * h1
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd hp.out.pos this
  have := hp.out.two_le
  nlinarith
private theorem nz : (unitriangularCentreHom (ofAdd 1) : UpperUnitriangularThree (ZMod (p ^ 2))) ≠ 1 := fun h => pow_prime_ne_unitriangularCentreHom_one 1 (by rw [h, one_pow])
private theorem fin : Finite (UpperUnitriangularThree (ZMod (p ^ 2))) := haveI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  Finite.of_equiv _ eqv.symm
private theorem pg : IsPGroup p (UpperUnitriangularThree (ZMod (p ^ 2))) := IsPGroup.of_card (n := 6) (by
  rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring)
private theorem cl (K : Subgroup (Multiplicative ℤ_[p])) (hK : IsClosed (K : Set (Multiplicative ℤ_[p]))) (h : ofAdd 1 ∈ K) (t : ℤ_[p]) : ofAdd t ∈ K := by
  refine PadicInt.denseRange_natCast.induction_on t (hK.preimage continuous_ofAdd) fun m => ?_
  have := K.pow_mem h m
  rwa [← ofAdd_nsmul, nsmul_one] at this
private def ml (s : ℤ_[p]) : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] :=
  ⟨⟨⟨fun t => ofAdd (s * toAdd t), by simp⟩, fun a b => by simp [mul_add]⟩, by
    change Continuous fun t : Multiplicative ℤ_[p] => ofAdd (s * toAdd t)
    fun_prop⟩
variable {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F]
private theorem kr {D : Type} [Group D] (t : F →* D) (ht : IsLocallyConstant t) (x : Multiplicative ℤ_[p] →ₜ* F) (s r : ℤ_[p])
    (h : t (x (ofAdd s)) = 1) : t (x (ofAdd (s * r))) = 1 :=
  cl (t.comp (x.comp (ml s)).toMonoidHom).ker ((ht.comp_continuous (x.comp (ml s)).continuous_toFun).isClosed_fiber 1)
    (show t (x (ofAdd (s * 1))) = 1 by rwa [mul_one]) r
private theorem ex (S : ProPSurfaceGroup p g n F) (hy : 2 < 2 * g + n) (i i' : Fin n) : ∃ t : F →* UpperUnitriangularThree (ZMod (p ^ 2)), IsLocallyConstant t ∧
    t (S.c i (ofAdd 1)) = unitriangularCentreHom (ofAdd 1) ∧ (i' ≠ i → t (S.c i' (ofAdd 1)) = 1) := by
  have := fin (p := p)
  cases g with
  | zero =>
    obtain ⟨j, hj⟩ : ∃ j, j ∉ ({i, i'} : Finset (Fin n)) := by
      by_contra! h
      have h1 := Finset.card_le_card (s := Finset.univ) fun j _ => h j
      have h2 := Finset.card_le_two (a := i) (b := i')
      simp at h1; omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    obtain ⟨t, ⟨h1, -, -, h4⟩, -⟩ := S.univ _ pg 1 1 (fun k => unitriangularCentreHom (ofAdd ((Pi.single i 1 - Pi.single j 1 : Fin n → ZMod (p ^ 2)) k)))
      (by rw [rel, prod_ofFn_zz_eq_zz_sum]; simp)
    exact ⟨t, h1, by rw [h4]; simp [Ne.symm hj.1], fun h => by rw [h4]; simp [h, Ne.symm hj.2]⟩
  | succ g =>
    obtain ⟨t, ⟨h1, -, -, h4⟩, -⟩ := S.univ _ pg (fun _ => ⟨0, 1, 0⟩) (Fin.cons (α := fun _ => UpperUnitriangularThree (ZMod (p ^ 2))) ⟨1, 0, 0⟩ 1)
      (fun k => unitriangularCentreHom (ofAdd ((Pi.single i 1 : Fin n → ZMod (p ^ 2)) k)))
      (by
        rw [rel, prod_ofFn_zz_eq_zz_sum, List.ofFn_succ]
        simp only [Fin.cons_succ, Fin.cons_zero, Pi.one_apply, mul_one, mul_inv_cancel, inv_one, List.ofFn_const, List.prod_cons, List.prod_replicate, one_pow]
        simp [zz_ofAdd_eq_central, mul_def, inv_def, one_def])
    exact ⟨t, h1, by rw [h4]; simp, fun h => by rw [h4]; simp [h]⟩
private theorem two (S : ProPSurfaceGroup p g n F) (hy : 2 < 2 * g + n) : ∃ (a b : F) (t t' : F →* UpperUnitriangularThree (ZMod (p ^ 2))), IsLocallyConstant t ∧ IsLocallyConstant t' ∧
    t a = unitriangularCentreHom (ofAdd 1) ∧ t b = 1 ∧ t' b = unitriangularCentreHom (ofAdd 1) ∧ t' a = 1 := by
  have := fin (p := p)
  cases g with
  | zero =>
    obtain ⟨t, h1, h2, h3⟩ := ex S hy ⟨0, by omega⟩ ⟨1, by omega⟩
    obtain ⟨t', k1, k2, k3⟩ := ex S hy ⟨1, by omega⟩ ⟨0, by omega⟩
    exact ⟨_, _, t, t', h1, k1, h2, h3 (by simp), k2, k3 (by simp)⟩
  | succ g =>
    obtain ⟨t, ⟨h1, h2, h3, -⟩, -⟩ := S.univ _ pg (fun _ => unitriangularCentreHom (ofAdd 1)) (fun _ => 1) (fun _ => 1) (by simp [rel])
    obtain ⟨t', ⟨k1, k2, k3, -⟩, -⟩ := S.univ _ pg (fun _ => 1) (fun _ => unitriangularCentreHom (ofAdd 1)) (fun _ => 1) (by simp [rel])
    exact ⟨_, _, t, t', h1, k1, h2 0, h3 0, k3 0, k2 0⟩

theorem unitriangular_CU_of_CZ : CentralisersProcyclicMalnormal → HyperbolicSurfaceCuspLemma := by
  intro hZ p hp g n F _ _ _ S hy
  refine ⟨?_, S.dense, fun i => ?_⟩
  · rw [eq_bot_iff]
    intro d hd
    by_contra h
    obtain ⟨x, -, hx, -⟩ := hZ p g n F S d hy h
    obtain ⟨a, b, t, t', h1, h2, h3, h4, h5, h6⟩ := two S hy
    obtain ⟨s, rfl⟩ := (hx a).1 (Subgroup.mem_center_iff.1 hd a)
    obtain ⟨s', rfl⟩ := (hx b).1 (Subgroup.mem_center_iff.1 hd b)
    obtain ⟨r, e | e⟩ := ValuationRing.cond (toAdd s) (toAdd s')
    · have := kr t' h2 x (toAdd s) r h6
      rw [e] at this
      exact nz (h5.symm.trans this)
    · have := kr t h1 x (toAdd s') r h4
      rw [e] at this
      exact nz (h3.symm.trans this)
  obtain ⟨t, h1, h2, -⟩ := ex S hy i i
  obtain ⟨x, xi, hx, xm⟩ := hZ p g n F S (S.c i (ofAdd 1)) hy (fun h => nz (by rw [← h2, h, map_one]))
  obtain ⟨s, hs⟩ := (hx _).1 (Commute.refl _)
  have hu : IsUnit (toAdd s) := by
    by_contra h
    obtain ⟨r, hr⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.mem_nonunits.1 h)
    refine pow_prime_ne_unitriangularCentreHom_one (t (x (ofAdd r))) ?_
    rw [← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← hr, ← h2, hs]; rfl
  have hc : ∀ r : ℤ_[p], S.c i (ofAdd r) = x (ofAdd (toAdd s * r)) :=
    cl ((S.c i).toMonoidHom.eqLocus (x.comp (ml (toAdd s))).toMonoidHom)
      (isClosed_eq (S.c i).continuous_toFun (x.comp (ml (toAdd s))).continuous_toFun)
      (show S.c i (ofAdd 1) = x (ofAdd (toAdd s * 1)) by rw [mul_one]; exact hs)
  have hi : Function.Injective (S.c i) := fun a b h =>
    hu.mul_left_cancel (b := toAdd a) (c := toAdd b) (xi (((hc _).symm.trans h).trans (hc _)))
  refine ⟨hi, fun y h => ?_, fun i' u h => ?_⟩
  · obtain ⟨r, rfl⟩ := (hx y).1 h
    obtain ⟨q, hq⟩ := hu.dvd (a := toAdd r)
    exact ⟨ofAdd q, by rw [hc, ← hq]; rfl⟩
  · obtain ⟨y, e⟩ := isConj_iff.1 h
    obtain rfl : i' = i := by
      by_contra hn
      obtain ⟨t', k1, k2, k3⟩ := ex S hy i i'
      have := kr t' k1 _ _ (u : ℤ_[p]) (k3 hn)
      rw [one_mul] at this
      rw [← e, map_mul, map_mul, this] at k2
      exact nz (k2.symm.trans (by simp))
    refine ⟨rfl, Units.ext ?_⟩
    obtain ⟨r, rfl⟩ := xm y (ofAdd (toAdd s * u)) s (hu.mul u.isUnit).ne_zero (by rw [← hc, e, hs])
    rw [hc, ← map_mul, mul_comm r, map_mul, mul_inv_cancel_right, ← hc] at e
    exact hi e
end ProPGrothendieck.CuspidalExtension
