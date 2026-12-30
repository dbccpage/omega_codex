import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ElementaryQuotients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Multiplicative
section
variable {R : Type} [CommRing R]
private def heC : Multiplicative R →* elH R R := MonoidHom.mk' (fun r => ⟨0, 0, r.toAdd⟩) fun a b => by ext <;> simp [heisenberg_mul_def₂]
private def heB : elH R R →* Multiplicative (R × R) := MonoidHom.mk' (fun x => ofAdd (x.a, x.b)) fun _ _ => rfl
private theorem heisenberg_pow_coords (x : elH R R) (n : ℕ) : (x ^ n).a = n * x.a ∧ (x ^ n).b = n * x.b ∧ 2 * (x ^ n).c = n * (2 * x.c + (n - 1) * x.a * x.b) := by
  induction n with
  | zero => simp [heisenberg_one_def]
  | succ n h =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [pow_succ, heisenberg_mul_def₂]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [smul_eq_mul, h1, h2, mul_add, h3] <;> push_cast <;> ring
private theorem rel_eq_prod_of_commGroup {A : Type} [CommGroup A] {g n : ℕ} (a b : Fin g → A) (x : Fin n → A) : CuspedSurfaceGroupWeights.rel a b x = ∏ c, x c := by
  simp [CuspedSurfaceGroupWeights.rel, List.prod_ofFn]
private theorem heisenberg_surface_relation {g n : ℕ} (o : Fin g) (c : Fin n) : CuspedSurfaceGroupWeights.rel (fun i => (⟨0, (Pi.single o 1 : Fin g → R) i, 0⟩ : elH R R)) (fun _ => ⟨1, 0, 0⟩)
    (fun d => heC (ofAdd ((Pi.single c 1 : Fin n → R) d))) = 1 := by
  have h (r : R) : (⟨0, r, 0⟩ : elH R R) * ⟨1, 0, 0⟩ * (⟨0, r, 0⟩ : elH R R)⁻¹ * (⟨1, 0, 0⟩ : elH R R)⁻¹ = heC (ofAdd (-r)) := by
    change _ = elH.mk _ _ _
    ext <;> simp [heisenberg_mul_def₂, heisenberg_inv_def₂]
  have h2 {m : ℕ} (f : Fin m → R) : (List.ofFn fun i => heC (ofAdd (f i))).prod = heC (ofAdd (∑ i, f i)) := by
    rw [ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn]; rfl
  simp only [CuspedSurfaceGroupWeights.rel, h, h2]
  rw [← map_mul, ← ofAdd_add]
  simp
end
variable {p : ℕ} [Fact p.Prime]
private theorem elH_pow_prime_pow_eq_one (hp : p ≠ 2) (k : ℕ) (x : elH (ZMod (p ^ k)) (ZMod (p ^ k))) : x ^ p ^ k = 1 := by
  obtain ⟨h1, h2, h3⟩ := heisenberg_pow_coords x (p ^ k)
  rw [ZMod.natCast_self, zero_mul] at h1 h2 h3
  have u : IsUnit ((2 : ℕ) : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime _ _).2
    (Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 hp.symm))
  exact elH.ext h1 h2 (u.mul_right_eq_zero.1 (by exact_mod_cast h3))
private theorem exists_nat_approx_map_eq_pow {H : Type} [Group H] {k : ℕ} (h : ∀ x : H, x ^ p ^ k = 1) (f : Multiplicative ℤ_[p] →* H) (s : ℤ_[p]) :
    ∃ m : ℕ, (p : ℤ_[p]) ^ k ∣ s - m ∧ f (ofAdd s) = f (ofAdd 1) ^ m := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k s)
  refine ⟨s.appr k, ⟨t, ht⟩, ?_⟩
  have : ofAdd s = ofAdd (1 : ℤ_[p]) ^ s.appr k * ofAdd t ^ p ^ k := by
    rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_pow]
    linear_combination ht
  rw [this, map_mul, map_pow, map_pow, h, mul_one]
theorem powerApproximation_holds : LevelsWithCentralMark := by
  intro p _ X N hg c k
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let H := elH (ZMod (p ^ k)) (ZMod (p ^ k))
  have : Finite H := Finite.of_equiv _ tripleGroupEquiv.symm
  have ex : ∀ x : H, x ^ p ^ k = 1 := elH_pow_prime_pow_eq_one X.odd k
  have pg : IsPGroup p H := fun x => ⟨k, ex x⟩
  let S := {t : X.Q →* H // IsLocallyConstant t ∧ ∀ d ≠ c, t (N.x d) = 1}
  have : Finite S := Finite.of_injective (fun t : S => t.1 ∘ X.z) fun t t' h =>
    Subtype.ext ((X.fr H pg (t'.1 ∘ X.z)).unique ⟨t.2.1, h⟩ ⟨t'.2.1, rfl⟩)
  have mem (y) : y ∈ (⨅ t : S, t.1.ker) ↔ ∀ t : S, t.1 y = 1 := Subgroup.mem_iInf
  refine ⟨⨅ t : S, t.1.ker, ⟨?_, fun e q hq => (mem _).2 fun t => ?_⟩, le_iInf fun t => ?_, fun y => ⟨(mem _).2 fun t => by rw [map_pow, ex], (mem _).2 fun t => ?_⟩, fun s hs => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun t => t.2.1 {1}
  · refine (mem _).1 hq ⟨t.1.comp (X.κ e).toMonoidHom, t.2.1.comp_continuous (X.con.2.2.comp (Continuous.prodMk_right e)), fun d hd => ?_⟩
    obtain ⟨q, hq⟩ := N.sm e
    obtain ⟨τ, -, h⟩ := hq d
    obtain ⟨m, -, hm⟩ := exists_nat_approx_map_eq_pow ex (t.1.comp (N.v d)) (X.χ e * 1)
    change t.1 (X.κ e (N.v d (ofAdd 1))) = 1
    have h1 : t.1 (N.v d (ofAdd 1)) = 1 := t.2.2 d hd
    simp only [MonoidHom.comp_apply, h1, one_pow] at hm
    rw [h, map_mul, map_mul, hm, mul_one, map_inv, mul_inv_cancel]
  · refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_) (t.2.1.isClosed_fiber 1)
    rintro _ ⟨d, hd, rfl⟩
    exact t.2.2 d hd
  · have h := map_cuspedSurfaceRel (heB.comp t.1) _ _ _ ▸ congrArg (heB.comp t.1) N.ms.2.2.1
    rw [(heB.comp t.1).map_one, rel_eq_prod_of_commGroup, Finset.prod_eq_single c (fun d _ hd => by rw [MonoidHom.comp_apply, t.2.2 d hd, heB.map_one]) (by simp)] at h
    have ha : (t.1 (N.x c)).a = 0 := congrArg (·.toAdd.1) h
    have hb : (t.1 (N.x c)).b = 0 := congrArg (·.toAdd.2) h
    simp only [map_mul, map_inv]
    ext <;> simp [H, heisenberg_mul_def₂, heisenberg_inv_def₂, heisenberg_one_def, ha, hb]
    ring
  · obtain ⟨t, ⟨h1, -, -, h2⟩, -⟩ := N.ms.2.2.2 H pg _ _ _ (heisenberg_surface_relation ⟨0, hg⟩ c)
    have h := (mem _).1 hs ⟨t, h1, fun d hd => by rw [h2, Pi.single_eq_of_ne hd, ofAdd_zero, map_one]⟩
    obtain ⟨m, hm, hm'⟩ := exists_nat_approx_map_eq_pow ex (t.comp (N.v c)) s
    simp only [MonoidHom.comp_apply, h2, Pi.single_eq_same] at hm'
    rw [← map_pow, ← ofAdd_nsmul] at hm'
    have h3 : ((m : ℕ) : ZMod (p ^ k)) = 0 := (nsmul_one m).symm.trans (congrArg elH.c (hm'.symm.trans h))
    have h4 : (p : ℤ_[p]) ^ k ∣ m := by exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) ((ZMod.natCast_eq_zero_iff _ _).1 h3)
    simpa using dvd_add hm h4
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
