import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.FunctionalEquationDescent
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Point
open Fam IsLocalRing
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  (P : Point V 𝔏 ι) {L N : LimitField p} [D.B.Over L.toSubgroup] [D.B.Over N.toSubgroup] (h : P.Ok L.toSubgroup) (b : Bool)

abbrev Θ (S : Set (Place p)) [Fact (IsLevel L.toSubgroup S)] : Bool → (edge D.B L S).𝔸 O.WW :=
  V.Θ (P.lim h).forms (Ch.res (br D b) (P.le h)) S

theorem ThetaBaseChange.last_step {Γ : Type} [Group Γ] {K N : Subgroup Γ} (r : Reach K N) (ne : N ≠ K) [fin : N.FiniteIndex] :
    ∃ M, Reach K M ∧ Galois N M ∧ (N.relIndex M).Prime := by
  induction r generalizing fin with
  | refl => exact (ne rfl).elim
  | @tail L N r s ih =>
    obtain rfl | lt := s.1.eq_or_lt
    · exact ih ne
    obtain ⟨q, hq, d⟩ := Nat.exists_prime_and_dvd (Subgroup.relIndex_eq_one.not.2 lt.not_ge)
    have cm : commutator L ≤ N.subgroupOf L := Subgroup.commutator_le.2 fun a _ b _ => s.2 (Subgroup.commutator_mem_commutator a.2 b.2)
    have n : (N.subgroupOf L).Normal := by apply Subgroup.Normal.of_commutator_le; exact cm
    obtain ⟨M, a, b, e⟩ : ∃ M, N ≤ M ∧ M ≤ L ∧ N.relIndex M = q := by
      have := Fact.mk hq
      obtain ⟨g, e⟩ := exists_prime_orderOf_dvd_card' (G := L ⧸ N.subgroupOf L) q d
      refine ⟨((Subgroup.zpowers g).comap (QuotientGroup.mk' _)).map L.subtype,
        fun x h => ⟨⟨x, s.1 h⟩, QuotientGroup.le_comap_mk' (N.subgroupOf L) _ h, rfl⟩, Subgroup.map_subtype_le _, ?_⟩
      rw [← Subgroup.relIndex_comap, ← show _ = N.comap L.subtype from QuotientGroup.ker_mk' (N.subgroupOf L), Subgroup.relIndex_ker,
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _), Nat.card_zpowers, e]
    exact ⟨M, r.tail ⟨b, s.2.trans a⟩, ⟨a, fun g m x k => n.conj_mem ⟨x, s.1 k⟩ k ⟨g, b m⟩⟩, e ▸ hq⟩

omit [D.B.Over L.toSubgroup] [D.B.Over N.toSubgroup] in
include h in
theorem deg_or_ω (hN : P.Ok N.toSubgroup) (g : Galois N.toSubgroup L) (pr : (N.toSubgroup.relIndex L).Prime) :
    N.toSubgroup.relIndex L = p ∨ N = L ⊓ D.Kω := by
  have : (N.toSubgroup.subgroupOf L).Normal := ⟨fun x m a => g.2 a a.2 x m⟩
  have d := Subgroup.relIndex_dvd_index_of_normal (N.toSubgroup.subgroupOf L) ((L.toSubgroup ⊓ D.Kω).subgroupOf L)
  rw [Subgroup.relIndex_subgroupOf inf_le_left] at d
  refine (pr.eq_one_or_self_of_dvd _ d).symm.imp (fun e => ?_) fun e => ?_
  · obtain ⟨n, q⟩ := P.relIndexEqPowOfAdmissible hN
    have := Subgroup.relIndex_inf_mul_relIndex N.toSubgroup L D.Kω
    rw [e, inf_eq_left.2 g.1, ← P.Kω_eq, q] at this
    exact Nat.prime_eq_prime_of_dvd_pow pr Fact.out (Dvd.intro _ this)
  rw [Subgroup.relIndex_eq_one] at e
  have k (a) (m : a ∈ L) (q : D.ω a = 1) : a ∈ N := e ⟨m, D.mem_Kω.2 ⟨P.le h m, q⟩⟩
  refine le_antisymm (fun x m => ⟨g.1 m, D.mem_Kω.2 ⟨P.le hN m, (Int.units_eq_one_or _).resolve_right fun q => pr.ne_one ?_⟩⟩) e
  exact Subgroup.relIndex_eq_one.2 fun a l => (Int.units_eq_one_or _).elim (k a l) fun r =>
    (mul_mem_cancel_right m).1 (k _ (L.toSubgroup.mul_mem l (g.1 m)) (by simp [q, r]))

omit [D.B.Over L.toSubgroup] [D.B.Over N.toSubgroup] in
theorem forms_rel (hN : P.Ok N.toSubgroup) {r : ℕ → Z.Form → Z.Form → Prop} (k : ∀ᶠ m in NatHyperfilter, r m (P.π L m) (P.π N m)) :
    (P.lim h).forms.Rel (P.lim hN).forms (.id _) r := (P.lim h).forms.dense.mono fun _ m => ⟨m, m, k⟩

variable [IsIso D.B] {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)]

variable (hS : D.pR ⊆ S)
include hS

omit hS in
include h in
theorem exists_isConj {a : 𝔾 p} (ha : a ∈ D.K) (hL : ∀ g, a * g * a⁻¹ ∈ L.toSubgroup ↔ g ∈ L.toSubgroup) :
    ∃ a' : ℕ → GQ, a⁻¹ * ofSeq p a' ∈ L ∧ ∀ᶠ m in NatHyperfilter, (P.π L m).IsConj (a' m) (P.π L m) := by
  obtain ⟨s, hs⟩ := L.exists_ofSeq a
  have bc := P.bc P.admissible_K h (P.le h)
  refine ⟨s, hs, bc.mp (bc.mp (LevelDescent₂.isConj (s := s) (P.lim P.admissible_K).field (P.lim h).field (P.lim h).field (by simpa using mul_mem ha (P.le h hs)) fun g => ?_))⟩
  rw [← L.toSubgroup.mul_mem_cancel_left (y := g) hs, ← L.toSubgroup.mul_mem_cancel_right (y := _ * g) (inv_mem hs)]
  exact .trans (by simp [mul_assoc]) (hL _)

end ArtinSoluble.L.Purity₂.Mod.Point
