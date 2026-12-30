import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisDerivations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal Ex Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]

theorem Ex.ker_gen (J : Ideal B) : RingHom.ker (gen J) = J := (RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _)).trans Ideal.mk_ker

theorem Ex.val_linear {Y : ArtinAllFields.OperatorCalculus.Cx B} {j} (c : Vec Y j) (f g) (a : B) : c.val (f + g) = c.val f + c.val g ∧ c.val (a • f) = a • c.val f :=
  ⟨c.ℓ.map_add _ _, c.ℓ.map_smul _ _⟩

open Sh in
theorem Ex.over_rules [NumberField K] (X : ArtinAllFields.Cx.Side p K) {L} (lev : ArtinAllFields.Cx.IsLev p L) (φ : B →+* B) : letI P (T : Oper n B X L) := T.Over φ T
    P 1 ∧ (∀ v k, P (Oper.hecke X L v k)) ∧ ∀ T T', P T → P T' → P (T * T') := by
  obtain ⟨f, e, -, -, k⟩ := Oper.exists_push (N := n) X lev φ lev le_rfl
  simp only [Oper.over_iff X lev φ lev le_rfl, ← e]
  refine ⟨f.map_one, fun v i => ?_, fun _ _ a b => by rw [f.map_mul, a, b]⟩
  by_cases m : v ∈ L
  · rw [Oper.hecke, if_pos m, f.map_zero]
  · exact k v m i

theorem Ex.exists_expand {I : Type} {R : I → Type} {E : I → Type*} [∀ i, CommRing (R i)] [∀ i, Ring (E i)] [∀ i, Algebra (R i) (E i)] (x : (∀ i, R i) →+* A)
    (𝔐 : Submonoid (∀ i, E i)) {s : Set (∀ i, E i)} (h : ∀ T ∈ s, T ∈ 𝔐 ∨ ∃ a : ∀ i, R i, T = fun i => a i • 1) {T} (m : T ∈ Subring.closure s) :
    ∃ z : (∀ i, E i) →₀ A, (∀ T ∈ z.support, T ∈ 𝔐) ∧ ∀ (B M : Type) [CommRing B] [AddCommGroup M] [Module B M] (ρ : A →+* B) (f : (∀ i, E i) → M),
      (∀ T T', f (T + T') = f T + f T') → (∀ (a : ∀ i, R i) (T : ∀ i, E i), f (fun i => a i • T i) = ρ (x a) • f T) → Finsupp.linearCombination B f (emap ρ z) = f T := by
  have k : T ∈ Subalgebra.toSubmodule (Algebra.adjoin (∀ i, R i) (𝔐 : Set (∀ i, E i))) := by
    refine (Subring.closure_le (t := (Algebra.adjoin (∀ i, R i) (𝔐 : Set (∀ i, E i))).toSubring)).2 (fun T m => ?_) m
    obtain m | ⟨a, rfl⟩ := h T m
    exacts [Algebra.subset_adjoin m, Subalgebra.smul_mem _ (Subalgebra.one_mem _) a]
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at k
  obtain ⟨z, l, rfl⟩ := Submodule.mem_span_set.1 k
  refine ⟨emap x z, fun T m => l (Finsupp.support_mapRange m), fun B M _ _ _ ρ f a b => ?_⟩
  rw [extendedMap_comp, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  exact ((map_finsuppSum (AddMonoidHom.mk' f a) _ _).trans (Finset.sum_congr rfl fun T _ => b _ T)).symm

theorem Ex.frac_sum {Ω : Type*} (ι : A →+* H) (g : H →+* B) (g' : H →+* B') {θ : Ω → B} {θ' : Ω → B'} {z : Ω →₀ A}
    (h : ∀ T ∈ z.support, ∃ a b, g' b * θ' T = g' a ∧ IsUnit (g b) ∧ g b * θ T = g a) :
    ∃ a b, g' b * Finsupp.linearCombination B' θ' (emap (g'.comp ι) z) = g' a ∧ IsUnit (g b) ∧ g b * Finsupp.linearCombination B θ (emap (g.comp ι) z) = g a := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp)]
  unfold Finsupp.sum
  generalize z.support = s at h
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, by simp⟩
  | cons T s _ ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨a, b, t, u, e⟩ := h.1
    obtain ⟨a', b', t', u', e'⟩ := ih h.2
    refine ⟨ι (z T) * a * b' + a' * b, b * b', ?_⟩
    simp only [Finset.sum_cons, map_add, map_mul, ← t, ← t', ← e, ← e', smul_eq_mul, RingHom.comp_apply]
    exact ⟨by ring, u.mul u', by ring⟩

namespace Frame
variable {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {Z : Set (𝔣.Ops 𝔫)} {J 𝔮 : Ideal (𝕋 (OO W) D.K n)} {g : 𝕋 (OO W) D.K n →+* B} {T T' : 𝔣.Ops 𝔫} {r r' : B}
theorem monos_le (h : T ∈ 𝔣.monos Z) : T ∈ 𝔣.polys Z := 
  (Submonoid.closure_le (S := (𝔣.polys Z).toSubmonoid)).2 (fun _ m => Subring.subset_closure (Or.imp_right .inl m)) h
theorem ThVal.map (h : 𝔣.ThVal J g T r) (f : B →+* B') : 𝔣.ThVal J (f.comp g) T (f r) := 
  let ⟨a, b, t, u, e⟩ := h
  ⟨a, b, t, u.map f, (f.map_mul ..).symm.trans (congrArg f e)⟩
theorem ThVal.eq (h : 𝔣.ThVal J g T r) (l : J ≤ RingHom.ker g) {a b} (t : 𝔣.Th J T a b) : g b * r = g a := by
  obtain ⟨a', b', t', u, e⟩ := h
  have z : gen J (b * a' - a * b') = 0 := by rw [map_sub, map_mul, map_mul, ← t, ← t']; ring
  have k : g _ = 0 := l ((ker_gen J).le z)
  rw [map_sub, map_mul, map_mul] at k
  exact u.mul_left_cancel (by linear_combination k + g b * e)
theorem ThVal.unique (h : 𝔣.ThVal J g T r) (l : J ≤ RingHom.ker g) (h' : 𝔣.ThVal J g T r') : r = r' := 
  let ⟨_, _, t, u, e⟩ := h'
  u.mul_left_cancel ((h.eq l t).trans e.symm)

namespace HasTheta
variable (h : 𝔣.HasTheta Z J)
include h
theorem const (m : T ∈ 𝔣.monos Z) : 𝔣.IsConst T := by
  have lev (i : StageIndex₂) := 𝔫.isLev S i.2
  induction m using Submonoid.closure_induction with
  | mem T m =>
    obtain m | ⟨v, k, rfl⟩ := m
    · exact (h.letter T m).const
    · exact .of_forall fun i φ => (over_rules 𝔫.X (lev i) φ.toRingHom).2.1 _ k
  | one => exact .of_forall fun i φ => (over_rules 𝔫.X (lev i) φ.toRingHom).1
  | mul T T' _ _ a b => exact (Filter.Eventually.and a b).mono fun i k φ => (over_rules 𝔫.X (lev i) φ.toRingHom).2.2 _ _ (k.1 φ) (k.2 φ)
theorem rels_le : rels _ D n S ≤ J := by
  obtain ⟨Y, -, l, rfl⟩ := h.ex
  exact (RankInduction₂.rels_le (b := 0)).trans (Ideal.comap_mono ((blockTriangularIdeal_le_all {}).trans l))
theorem w_mem : (uT _ _ n).w ∈ J := by
  obtain ⟨Y, -, l, rfl⟩ := h.ex
  have e : data (OO W) D.K n (uT _ _ n).w = (uS _ _ n).w := congrArg (·.w) (map_data (O := OO W) (F := D.K) (n := n))
  rw [Ideal.mem_comap, e]; exact l (Ideal.mem_sup_right (Ideal.subset_span Cond.Eqn.w))
theorem finite : ((Ideal.Quotient.mk J).comp 𝔣.ι).Finite := by
  obtain ⟨Y, q, l, rfl⟩ := h.ex
  exact h.line.finite h.deep q l
theorem noeth (l : J ≤ 𝔮) : IsNoetherianRing (_ ⧸ 𝔮) := by
  obtain ⟨Y, q, le, rfl⟩ := h.ex
  have := h.line.noeth h.deep q le
  exact isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective l)
theorem defAt (reg : RegAt J 𝔮) (m : T ∈ 𝔣.polys Z) : ∃ a, ∃ b ∉ 𝔮, 𝔣.Th J T a b := by
  obtain ⟨Y, q, l, rfl⟩ := h.ex
  exact h.line.defAt h.deep q l h.letter reg m
theorem mono (h' : 𝔣.IsLine 𝔫 𝔮) (le : J ≤ 𝔮) (m : T ∈ 𝔣.polys Z) (v : 𝔣.ThVal J g T r) : 𝔣.ThVal 𝔮 g T r := by
  obtain ⟨Y, q, l, rfl⟩ := h.ex
  obtain ⟨a, b, t, k⟩ := v
  exact ⟨a, b, h.line.th_mono h.deep q l h.letter h' le m t, k⟩
theorem exists_val (reg : RegAt J 𝔮) (u : ∀ b ∉ 𝔮, IsUnit (g b)) : ∃ θ : _ → B, ∀ T ∈ 𝔣.polys Z, 𝔣.ThVal J g T (θ T) := by
  choose! a b n t using fun T => h.defAt (T := T) reg
  exact ⟨fun T => Ring.inverse (g (b T)) * g (a T), fun T m => ⟨_, _, t T m, u _ (n T m), Ring.mul_inverse_cancel_left _ _ (u _ (n T m))⟩⟩
theorem theta_one : 𝔣.theta J (1 : 𝔣.Ops 𝔫) = 1 :=
  let ⟨θ, e⟩ := h.line.exists_hom h.letter
  (e 1).symm.trans θ.map_one
theorem one : 𝔣.ThVal J g (1 : 𝔣.Ops 𝔫) 1 := ⟨1, 1, by rw [Th, h.theta_one, mul_one], isUnit_one.map g, mul_one _⟩
theorem mul (m : T ∈ 𝔣.polys Z) (m' : T' ∈ 𝔣.polys Z) (a : 𝔣.ThVal J g T r) (a' : 𝔣.ThVal J g T' r') : 𝔣.ThVal J g (T * T') (r * r') := by
  obtain ⟨θ, e⟩ := h.line.exists_hom h.letter
  have k : 𝔣.theta J (T * T') = 𝔣.theta J T * 𝔣.theta J T' := (e _).symm.trans ((θ.map_mul ⟨T, m⟩ ⟨T', m'⟩).trans (by rw [e, e]))
  obtain ⟨a, b, t, u, e⟩ := a
  obtain ⟨a', b', t', u', e'⟩ := a'
  exact ⟨a * a', b * b', by rw [Th, k, map_mul, map_mul, ← t, ← t']; ring, by rw [map_mul]; exact u.mul u', by rw [map_mul, map_mul, ← e, ← e']; ring⟩
theorem hecke {v : TamePrime D.K} (hv : v.1 ∉ S.primes) (i) : 𝔣.ThVal J g (𝔫.hecke _ S _ v.1 i) (g ((uT _ D.K n).rev v i)) := by
  obtain ⟨_, -, e, -⟩ := h.line.line
  have k := (e v hv i 1).1
  rw [one_mul, h.theta_one, mul_one] at k
  exact ⟨(uT _ D.K n).rev v i, 1, by rw [Th, k, map_one, one_mul], isUnit_one.map g, by rw [map_one, one_mul]⟩

theorem linear : (∀ T T' : 𝔣.Ops 𝔫, 𝔣.theta J (T + T') = 𝔣.theta J T + 𝔣.theta J T') ∧
    ∀ (a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) (T : 𝔣.Ops 𝔫), 𝔣.theta J (fun i => a i • T i) = (gen J).comp 𝔣.ι (Sh.lim _ a) • 𝔣.theta J T := by
  obtain ⟨_, -, -, c, -, k⟩ := h.line.line
  have a := 𝔣.cxR_op_smul (𝔣.ord 𝔫) ((gen J).comp 𝔣.ι)
  rw [cxR_eq] at a
  obtain ⟨f, e⟩ := 𝔣.exists_opHom (𝔣.ord 𝔫) (gen J)
  simp only [← k]
  exact ⟨fun T T' => by rw [← e, f.map_add]; exact (val_linear c _ _ 1).1, fun s T => (congrArg c.val (a s T)).trans (val_linear c _ 0 _).2⟩

theorem expand (m : T ∈ 𝔣.polys Z) : ∃ z : 𝔣.Ops 𝔫 →₀ OO 𝔣.Λ, (∀ T ∈ z.support, T ∈ 𝔣.monos Z) ∧ ∀ (B : Type) [CommRing B],
    (∀ τ (ρ : _ →+* B), (𝔣.cxR τ ρ).act (emap ρ z) = (𝔣.cxR τ ρ).op T) ∧
    ∀ (g : _ →+* B) (θ : _ → B), (∀ T ∈ 𝔣.monos Z, 𝔣.ThVal J g T (θ T)) → 𝔣.ThVal J g T (Finsupp.linearCombination B θ (emap (g.comp 𝔣.ι) z)) := by
  obtain ⟨z, s, k⟩ := exists_expand (Sh.lim 𝔣.Λ) (𝔣.monos Z) (by
    rintro _ (m | m | m)
    exacts [.inl (Submonoid.subset_closure (.inl m)), .inl (Submonoid.subset_closure (.inr m)), .inr m]) m
  refine ⟨z, s, fun B _ => ⟨fun τ ρ => k B _ ρ _ (fun T T' => ?_) (𝔣.cxR_op_smul τ ρ), fun g θ t => ?_⟩⟩
  · obtain ⟨f, e⟩ := 𝔣.exists_ringHom_cxR_op τ ρ
    rw [← e]; exact f.map_add T T'
  · unfold ThVal Th
    rw [← k _ _ _ (𝔣.theta J) h.linear.1 h.linear.2]
    exact frac_sum _ _ _ fun T m => t T (s T m)
end HasTheta

end ArtinAllFields.EF.RankInduction₂.Frame
