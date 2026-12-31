import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.MalnormalSupport

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

@[ext] structure kap_Heis (q : ℕ) where
  a : ZMod q
  b : ZMod q
  c : ZMod q

instance kap_Heis_mul (q : ℕ) : Mul (kap_Heis q) :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance kap_Heis_one (q : ℕ) : One (kap_Heis q) := ⟨⟨0, 0, 0⟩⟩
instance kap_Heis_inv (q : ℕ) : Inv (kap_Heis q) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

theorem kap_t_heis_mul {q : ℕ} (x y : kap_Heis q) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl

theorem kap_t_heis_one {q : ℕ} : (1 : kap_Heis q) = ⟨0, 0, 0⟩ := rfl

theorem kap_t_heis_inv {q : ℕ} (x : kap_Heis q) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

instance kap_Heis_group (q : ℕ) : Group (kap_Heis q) :=
  Group.ofLeftAxioms
    (fun x y z => by simp only [kap_t_heis_mul]; ext <;> dsimp only <;> ring)
    (fun x => by
      show (⟨0 + x.a, 0 + x.b, 0 + x.c + 0 * x.b⟩ : kap_Heis q) = x
      ext <;> dsimp only <;> ring)
    (fun x => by
      show (⟨-x.a + x.a, -x.b + x.b, -x.c + x.a * x.b + x.c + -x.a * x.b⟩ : kap_Heis q) = ⟨0, 0, 0⟩
      ext <;> dsimp only <;> ring)

def kap_t_heis_equiv (q : ℕ) : kap_Heis q ≃ ZMod q × ZMod q × ZMod q where
  toFun x := (x.a, x.b, x.c)
  invFun r := ⟨r.1, r.2.1, r.2.2⟩
  left_inv x := rfl
  right_inv r := rfl

theorem kap_t_heis_card (q : ℕ) : Nat.card (kap_Heis q) = q ^ 3 := by
  rw [Nat.card_congr (kap_t_heis_equiv q), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

theorem kap_t_heis_finite (k : ℕ) : Finite (kap_Heis (p ^ (k + 1))) := by
  have h := kap_t_heis_card (p ^ (k + 1))
  have hp := (Fact.out : p.Prime).pos
  exact Nat.finite_of_card_ne_zero (by rw [h]; positivity)

theorem kap_t_heis_pgroup (k : ℕ) : IsPGroup p (kap_Heis (p ^ (k + 1))) :=
  IsPGroup.of_card (n := 3 * (k + 1)) (by rw [kap_t_heis_card, ← pow_mul, mul_comm])

theorem heisenberg_central_pow {q : ℕ} (z : ZMod q) (j : ℕ) :
    (⟨0, 0, z⟩ : kap_Heis q) ^ j = ⟨0, 0, (j : ZMod q) * z⟩ := by
  induction j with
  | zero => ext <;> simp [kap_t_heis_one]
  | succ j ih =>
    rw [pow_succ, ih, kap_t_heis_mul]
    ext <;> simp <;> push_cast <;> ring

theorem kap_t_cast_ne (k : ℕ) : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff _ _).1 h
  have h1 : 1 < p := (Fact.out : p.Prime).one_lt
  have := (Nat.pow_dvd_pow_iff_le_right h1).1 hd
  omega

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem kap_t_pow_ne_heis (hM : MarkSys p α β x) (hg : 1 ≤ g) (c : Fin n) (k : ℕ) :
    x c ^ (p ^ k) ≠ 1 := by
  haveI := kap_t_heis_finite p k
  let j0 : Fin g := ⟨0, hg⟩
  let a : Fin g → kap_Heis (p ^ (k + 1)) := fun j => if j = j0 then ⟨1, 0, 0⟩ else 1
  let b : Fin g → kap_Heis (p ^ (k + 1)) := fun j => if j = j0 then ⟨0, 1, 0⟩ else 1
  let ξ : Fin n → kap_Heis (p ^ (k + 1)) := fun j => if j = c then ⟨0, 0, -1⟩ else 1
  have h1 : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = ⟨0, 0, 1⟩ := by
    rw [CuspGroups₂.grp_list_single _ j0]
    · simp only [a, b, if_pos rfl, kap_t_heis_mul, kap_t_heis_inv]
      ext <;> simp
    · intro j hj; simp [a, b, if_neg hj]
  have h2 : (List.ofFn ξ).prod = ⟨0, 0, -1⟩ := by
    rw [CuspGroups₂.grp_list_single _ c]
    · simp [ξ]
    · intro j hj; simp [ξ, if_neg hj]
  have hrel : rel a b ξ = 1 := by
    simp only [rel]
    rw [h1, h2, kap_t_heis_mul, kap_t_heis_one]
    ext <;> simp
  obtain ⟨T, ⟨-, -, -, hTx⟩, -⟩ := hM.2.2.2 (kap_Heis (p ^ (k + 1))) (kap_t_heis_pgroup p k) _ _ _ hrel
  intro hx
  have h3 := congrArg T hx
  rw [map_pow, map_one, hTx] at h3
  simp only [ξ, if_pos rfl] at h3
  rw [heisenberg_central_pow, kap_t_heis_one] at h3
  have h4 := congrArg kap_Heis.c h3
  dsimp only at h4
  rw [mul_neg_one, neg_eq_zero] at h4
  exact kap_t_cast_ne p k h4

theorem kap_t_pow_ne_ab (hM : MarkSys p α β x) (c c'' : Fin n) (hcc : c ≠ c'') (k : ℕ) :
    x c ^ (p ^ k) ≠ 1 := by
  haveI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let d : Fin n → ZMod (p ^ (k + 1)) := Pi.single c 1 - Pi.single c'' 1
  have hd : ∑ j, d j = 0 := by
    simp only [d, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true, sub_self]
  have hdc : d c = 1 := by
    simp only [d, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hcc, sub_zero]
  have hrel : rel (fun _ : Fin g => (1 : Multiplicative (ZMod (p ^ (k + 1))))) (fun _ => 1)
      (fun j => Multiplicative.ofAdd (d j)) = 1 := by
    simp only [rel, mul_one, inv_one, List.ofFn_const, List.prod_replicate, one_pow, one_mul]
    rw [List.prod_ofFn, ← ofAdd_sum, hd, ofAdd_zero]
  have hpg : IsPGroup p (Multiplicative (ZMod (p ^ (k + 1)))) :=
    IsPGroup.of_card (n := k + 1) (Nat.card_zmod _)
  obtain ⟨T, ⟨-, -, -, hTx⟩, -⟩ := hM.2.2.2 (Multiplicative (ZMod (p ^ (k + 1)))) hpg _ _ _ hrel
  intro hx
  have h3 := congrArg T hx
  rw [map_pow, map_one, hTx, hdc, ← ofAdd_nsmul, nsmul_one, ofAdd_eq_one] at h3
  exact kap_t_cast_ne p k (by exact_mod_cast h3)

theorem kap_pow_ne (hM : MarkSys p α β x) (c : Fin n) (k : ℕ) : x c ^ (p ^ k) ≠ 1 := by
  by_cases hg : 1 ≤ g
  · exact kap_t_pow_ne_heis p hM hg c k
  · have hn : 3 ≤ n := by have := hM.2.1; omega
    by_cases h0 : (c : ℕ) = 0
    · exact kap_t_pow_ne_ab p hM c ⟨1, by omega⟩ (fun h => by
        have := congrArg Fin.val h; simp at this; omega) k
    · exact kap_t_pow_ne_ab p hM c ⟨0, by omega⟩ (fun h => by
        have := congrArg Fin.val h; simp at this; omega) k

theorem kap_pow_of (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (a : ℤ_[p]) (ha : a ≠ 0)
    (h1 : e (Multiplicative.ofAdd a) = 1) : e (Multiplicative.ofAdd 1) ^ (p ^ a.valuation) = 1 := by
  set u := PadicInt.unitCoeff ha with hu
  have hspec := PadicInt.unitCoeff_spec ha
  rw [← hu] at hspec
  let w : ℤ_[p] := (p : ℤ_[p]) ^ a.valuation
  let E3 : Multiplicative ℤ_[p] →* F := e.comp (CuspGroups₂.padicMulHom p (w * (u : ℤ_[p])))
  have hE3 : Continuous E3 := he.comp (CuspGroups₂.padicMulHom_cont p _)
  have hE31 : E3 (Multiplicative.ofAdd 1) = (1 : Multiplicative ℤ_[p] →* F) (Multiplicative.ofAdd 1) := by
    show e (CuspGroups₂.padicMulHom p (w * (u : ℤ_[p])) (Multiplicative.ofAdd 1)) = 1
    rw [CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd, mul_one, mul_comm]
    rw [← hspec]; exact h1
  have hall := CuspGroups₂.padicInt_hom_ext_one p E3 1 hE3 continuous_const hE31
    (Multiplicative.ofAdd ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
  have h2 : e (Multiplicative.ofAdd w) = 1 := by
    have : E3 (Multiplicative.ofAdd ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) = e (Multiplicative.ofAdd w) := by
      show e (CuspGroups₂.padicMulHom p (w * (u : ℤ_[p])) _) = _
      rw [CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd, mul_assoc, Units.mul_inv, mul_one]
    rw [← this, hall]; rfl
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
  have hw : ((p ^ a.valuation : ℕ) : ℤ_[p]) = w := by simp [w]
  rw [hw]; exact h2

theorem kap_inj (hM : MarkSys p α β x) (c : Fin n) (e : Multiplicative ℤ_[p] →* F)
    (he : Continuous e) (he1 : e (Multiplicative.ofAdd 1) = x c) : Function.Injective e := by
  refine (injective_iff_map_eq_one e).2 fun u hu => ?_
  by_contra hne
  have ha : Multiplicative.toAdd u ≠ 0 := fun h => hne (by rw [← ofAdd_toAdd u, h, ofAdd_zero])
  have h1 : e (Multiplicative.ofAdd (Multiplicative.toAdd u)) = 1 := by rw [ofAdd_toAdd]; exact hu
  have h2 := kap_pow_of p e he _ ha h1
  rw [he1] at h2
  exact kap_pow_ne p hM c _ h2

end
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution
