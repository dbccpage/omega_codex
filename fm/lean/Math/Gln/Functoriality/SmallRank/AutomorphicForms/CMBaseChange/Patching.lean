import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
section comb
variable {α : Type} (T : ℕ → α → α) (d : ℕ)
def periodicOrbitSum (A : Multiset α) : Multiset α := ∑ j ∈ Finset.range d, A.map (T j)
theorem periodicOrbitSum_add (A B : Multiset α) : periodicOrbitSum T d (A + B) = periodicOrbitSum T d A + periodicOrbitSum T d B := by
  simp [periodicOrbitSum, Multiset.map_add, Finset.sum_add_distrib]
theorem periodicOrbitSum_mono {A B : Multiset α} (h : A ≤ B) : periodicOrbitSum T d A ≤ periodicOrbitSum T d B := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [periodicOrbitSum_add]; exact Multiset.le_add_right _ _
variable (hT : ∀ k l x, T (k + l) x = T l (T k x)) (h0 : ∀ x, T 0 x = x) (hd : ∀ x, T d x = x) (dp : 0 < d)
include h0 dp in
theorem le_periodicOrbitSum (A : Multiset α) : A ≤ periodicOrbitSum T d A := by
  have e : A.map (T 0) = A := (Multiset.map_congr rfl fun x _ => h0 x).trans (Multiset.map_id' A)
  calc A = A.map (T 0) := e.symm
    _ ≤ periodicOrbitSum T d A := Finset.single_le_sum (f := fun j => A.map (T j)) (fun _ _ => Multiset.zero_le _)
      (Finset.mem_range.2 dp)
include hT h0 hd in
theorem periodicOrbitSum_singleton_shift_one (y : α) : periodicOrbitSum T d {T 1 y} = periodicOrbitSum T d {y} := by
  simp only [periodicOrbitSum, Multiset.map_singleton]
  have a := Finset.sum_range_succ (fun i => ({T i y} : Multiset α)) d
  have b := Finset.sum_range_succ' (fun i => ({T i y} : Multiset α)) d
  have e : ∀ i, T i (T 1 y) = T (i + 1) y := fun i => by rw [add_comm, hT]
  simp only [e]
  rw [a] at b
  simp only [hd, h0] at b
  exact (add_right_cancel b).symm
include hT h0 hd in
theorem periodicOrbitSum_singleton_shift (j : ℕ) (y : α) : periodicOrbitSum T d {T j y} = periodicOrbitSum T d {y} := by
  induction j with
  | zero => rw [h0]
  | succ j ih => rw [hT, periodicOrbitSum_singleton_shift_one T d hT h0 hd, ih]
include hT h0 hd dp in
theorem exists_matching_of_periodicOrbitSum_le (S : Multiset α) : ∀ Y : Multiset α, periodicOrbitSum T d S ≤ periodicOrbitSum T d Y →
    ∃ M : Multiset (α × α), M.map Prod.snd = S ∧ M.map Prod.fst ≤ Y ∧ ∀ p ∈ M, ∃ j, p.2 = T j p.1 := by
  induction S using Multiset.induction_on with
  | empty => exact fun Y _ => ⟨0, by simp, by simp, by simp⟩
  | cons b S ih =>
    intro Y h
    rw [← Multiset.singleton_add, periodicOrbitSum_add] at h
    have hb : b ∈ periodicOrbitSum T d Y := Multiset.mem_of_le (le_trans (Multiset.le_add_right _ _) h)
      (Multiset.mem_of_le (le_periodicOrbitSum T d h0 dp _) (Multiset.mem_singleton_self b))
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hb
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hj
    have eY : periodicOrbitSum T d Y = periodicOrbitSum T d {y} + periodicOrbitSum T d (Y.erase y) := by
      rw [← periodicOrbitSum_add, Multiset.singleton_add, Multiset.cons_erase hy]
    rw [periodicOrbitSum_singleton_shift T d hT h0 hd, eY] at h
    obtain ⟨M, m1, m2, m3⟩ := ih _ (le_of_add_le_add_left h)
    refine ⟨(y, T j y) ::ₘ M, by simp [m1], ?_, ?_⟩
    · rw [Multiset.map_cons]
      exact (Multiset.cons_le_cons y m2).trans (by rw [Multiset.cons_erase hy])
    · intro p hp
      rcases Multiset.mem_cons.1 hp with rfl | hp
      · exact ⟨j, rfl⟩
      · exact m3 p hp
end comb
variable {k : Fld} [NumberField k]
open BaseChangeAndInduction.TwistActionPoleCount (HeckePowerTwist Tt_add Tt_zero per_mul)
theorem twistOrbit_eq_periodicOrbitSum (η : Hecke k) (d : ℕ) (A : Isob k) : twistOrbitSum η d A = periodicOrbitSum (HeckePowerTwist η) d A := rfl
theorem twist_eq_self_of_pow_eq_one {η : Hecke k} {d : ℕ} (h : η.pow d = Hecke.one k) (a : CF k) : HeckePowerTwist η d a = a := by
  show cf (a.f.tw (η.pow (d : ℤ))) a.2 = a
  rw [h, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one _ fun _ => rfl]
  rfl
theorem satake_eq_of_twist_of_loc_trivial (I : In) {η : Hecke k} {d : ℕ} (hp : η.pow d = Hecke.one k) (dp : 0 < d) {a b : CF k} {j : ℕ}
    (e : b = HeckePowerTwist η j a) (ub : b.f.Unitary) {v : AutomorphicTensorProduct.Pl k} (hv : η.loc v = 1) (s : (b.f.loc v).Sph) :
    (a.f.loc v).Sph ∧ sat (a.f.loc v) = sat (b.f.loc v) := by
  have ea : HeckePowerTwist η (j * (d - 1)) b = a := by
    have := per_mul (HeckePowerTwist η) (Tt_add η) (Tt_zero η) (twist_eq_self_of_pow_eq_one hp a) j
    rw [e, ← Tt_add, show j + j * (d - 1) = d * j by
      obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring]
    exact this
  have l : lch (η.pow ((j * (d - 1) : ℕ) : ℤ)) v = nu _ 0 := by
    rw [localCharacter_npow, show lch η v = 1 from hv, BaseChangeAndInduction.nu_zero]
    exact one_pow (M := (ptV k v).Kˣ →* ℂˣ) _
  obtain ⟨h1, h2⟩ := sph_tw I b ub _ l s
  have e2 : cf (b.f.tw (η.pow ((j * (d - 1) : ℕ) : ℤ))) b.2 = a := ea
  rw [← e2]
  refine ⟨h1, h2.trans ?_⟩
  simp
theorem patchH (I : In) : PatchH := by
  intro k _ Gd Q 𝓕 hF hU
  by_contra hno
  have hx : ∀ X : Isob k, AutomorphicTensorProduct.Unit X → ∃ v, v ∈ Gd ∧ ¬ (SphI X v ∧ Q v (satI X v)) := fun X u => by
    by_contra h
    exact hno ⟨X, u, fun v hv => by_contra fun c => h ⟨v, hv, c⟩⟩
  obtain ⟨p, hp, -⟩ := hU ∅
  obtain ⟨pd, -, pu, pX, -⟩ := hF p hp
  have uO : AutomorphicTensorProduct.Unit (twistOrbitSum p.1 p.2.1 p.2.2) := BaseChangeAndInduction.LocalBaseChange₃.unitary_twistOrbit₂ I.glob pu _ pX
  have : Nonempty (AutomorphicTensorProduct.Pl k) := ⟨(hx _ uO).choose⟩
  choose! vX hvG hvn using hx
  obtain ⟨q, hq, hqU⟩ := hU ((Multiset.powerset (twistOrbitSum p.1 p.2.1 p.2.2)).map vX).toFinset
  obtain ⟨qd, qp, -, qX, -⟩ := hF q hq
  have comp := (hF p hp).2.2.2.2 q hq
  have le1 : periodicOrbitSum (HeckePowerTwist q.1) q.2.1 q.2.2 ≤ periodicOrbitSum (HeckePowerTwist q.1) q.2.1 (twistOrbitSum p.1 p.2.1 p.2.2) := by
    rw [← twistOrbit_eq_periodicOrbitSum, ← twistOrbit_eq_periodicOrbitSum, comp, twistOrbit_eq_periodicOrbitSum p.1]
    exact le_periodicOrbitSum _ _ (Tt_zero p.1) pd _
  obtain ⟨M, m1, m2, m3⟩ := exists_matching_of_periodicOrbitSum_le (HeckePowerTwist q.1) q.2.1 (Tt_add q.1) (Tt_zero q.1) (twist_eq_self_of_pow_eq_one qp) qd _ _ le1
  have uX : AutomorphicTensorProduct.Unit (M.map Prod.fst) := fun π h => uO π (Multiset.mem_of_le m2 h)
  have hv : vX (M.map Prod.fst) ∈ ((Multiset.powerset (twistOrbitSum p.1 p.2.1 p.2.2)).map vX).toFinset :=
    Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ (Multiset.mem_powerset.2 m2))
  have hG := hvG _ uX
  obtain ⟨l1, s2, Q2⟩ := hqU _ hv hG
  have key : ∀ r ∈ M, (r.1.f.loc (vX (M.map Prod.fst))).Sph ∧
      sat (r.1.f.loc (vX (M.map Prod.fst))) = sat (r.2.f.loc (vX (M.map Prod.fst))) := fun r hr => by
    obtain ⟨j, hj⟩ := m3 r hr
    have mem : r.2 ∈ q.2.2 := m1 ▸ Multiset.mem_map_of_mem _ hr
    exact satake_eq_of_twist_of_loc_trivial I qp qd hj (qX _ mem) l1 (s2 _ mem)
  refine hvn _ uX ⟨fun π h => ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 h
    exact (key r hr).1
  · have e : satI (M.map Prod.fst) (vX (M.map Prod.fst)) = satI q.2.2 (vX (M.map Prod.fst)) := by
      rw [← m1]
      unfold satI Multiset.bind
      rw [Multiset.map_map, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun r hr => (key r hr).2)
    rw [e]; exact Q2
end CMBaseChange
