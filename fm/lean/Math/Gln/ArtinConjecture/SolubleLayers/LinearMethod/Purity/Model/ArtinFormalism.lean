import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.ClassGroupTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Transport
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Theta
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaussSum
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Point V 𝔏 ι) {N L : Subgroup (𝔾 p)} {S : Set (Place p)} {χ : 𝔾 p → Cˣ}

namespace ModelArtinFormalism
open Fam (br Ch)
variable {L N : LimitField p} {a : 𝔾 p} {I : Type} [Fintype I] {ψ : Chars (Cl L.toSubgroup S) C}

def Tame (ψ : Chars (Cl L.toSubgroup S) C) : Prop := ∀ w ∈ pPlaces p, ∀ g : L.toSubgroup, g.1 ∈ w.D → ψ (toCl _ S g) = 1

theorem Tame.conj (t : Tame ψ) (m : ∀ g ∈ N.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup) (hS : ∀ w, a • w ∈ S → w ∈ S) : Tame (ψ.comp (Cl.conj a m hS)) :=
  fun w h g k => t (a • w) (Place.smul_mem_pPlaces.2 h) ⟨_, m g g.2⟩ (Place.conj_mem_D_smul.2 k)

theorem exists_tame (h : Toral L.toSubgroup S (pPlaces p) χ) : ∃ ψ : Chars (Cl L.toSubgroup S) C, Tame ψ ∧ ∀ g : L.toSubgroup, χ g = ψ (toCl _ S g) := by
  obtain ⟨κ, _, y, θ, h, t, rfl⟩ := h
  obtain ⟨π, e⟩ := exists_cl_hom h
  exact ⟨θ.comp π, fun w m g k => (congrArg θ (by rw [← e, t w m g k g.2]; rfl : π (toCl _ S g) = 1)).trans (map_one θ), fun g => congrArg θ (e g)⟩

theorem Tame.locs (t : Tame ψ) (χ₀ : Chars (Cl L.toSubgroup S) C) (v u) : (χ₀ * ψ) (Multivectors.localToClassGroup D.B L S v u) = χ₀ (Multivectors.localToClassGroup D.B L S v u) := by
  rw [D.B.comp_apply]
  exact mul_eq_left.2 (t _ (D.B.place_mem v.emb) _ (D.B.mem_D.2 ⟨_, (D.B.coe_loc ..).symm⟩))

theorem blk_tame (h : P.Ok L.toSubgroup) (b χ₀) (t : Tame ψ) : P.blk h b (χ₀ * ψ) = P.blk h b χ₀ := by
  ext v i u
  simp only [Blk.twist_apply, t.locs]

open Classical in
theorem form_eq [D.B.Over L.toSubgroup] {h : P.Ok L.toSubgroup} {b δ} (e : P.blk h b ψ = δ) (x) :
    P.form h b ψ x = if ∀ v, Multivectors.Good (δ v) then (P.mv h b).z S ψ δ (P.E.pos δ x) else 0 := by subst e; rfl

theorem base_apply [D.B.Over L.toSubgroup] (v : D.B.PrimesAboveP L) (i) (t : Blk.weil v.K) : (Multivectors.base D.basic 1 (P.η L) v i (Blk.recip t) : C) =
    P.η L v i (Blk.recip t) * algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] _ (Algebra.norm ℚ_[p] (Blk.recip t : v.K))) ^ D.basic.top := by
  classical
  have (s : Finset (Emb p v.K)) (u) : ((∏ σ ∈ s, Blk.emb C σ) u : C) = ∏ σ ∈ s, algebraMap _ C (σ u) := by
    induction s using Finset.induction <;> simp [*]
  rw [Algebra.norm_eq_prod_embeddings]
  simp [Multivectors.base, D.B.comp_apply, this]

theorem above (h : P.Ok L.toSubgroup) (hN : P.Ok N.toSubgroup) (ha : a ∈ D.K) (m : ∀ g ∈ N.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup) :
    Multivectors.Above a (P.η L) (P.η N) := fun v w s l i => by
  have := P.isOver h
  have := P.isOver hN
  have k := (P.isBlk h).link (P.isBlk hN) ha m (fun _ _ => rfl) l i
  refine ⟨i, k.conj_mem, fun t => Matrix.ext fun x y => ?_⟩
  have e := congrFun₂ (k.eq t) x y
  have n : Algebra.norm ℚ_[p] (Blk.recip ⟨_, k.conj_mem t⟩ : v.K) = Algebra.norm ℚ_[p] (Blk.recip t : w.K) := by
    rw [Blk.algNorm_recip, Blk.algNorm_recip]; simp
  rw [Blk.ofChar_apply, Blk.ofChar_apply] at e ⊢
  rw [base_apply, base_apply, n] at e
  exact mul_right_cancel₀ (right_ne_zero_of_mul ((base_apply P w i t).symm.trans_ne (Units.ne_zero _))) e

theorem mul_comp {G G' C : Type} [NormedField C] [CommGroup G] [CommGroup G'] [TopologicalSpace G] [TopologicalSpace G'] (χ ψ : Chars G C) (π : G' →ₜ* G) :
    (χ * ψ).comp π = χ.comp π * ψ.comp π := rfl

theorem dep [D.B.Over L.toSubgroup] [D.B.Over N.toSubgroup] (h : P.Ok L.toSubgroup) (hN : P.Ok N.toSubgroup) (ha : a ∈ D.K) {μ : I → 𝔾 p → Cˣ}
    (e : Tr.Extends L N a μ χ) (hS : ∀ w, a • w ∈ S → w ∈ S) {b : I → Bool} {b₁} {χ₀} {ξ : I → Chars (Cl L.toSubgroup S) C}
    (i : ∀ k, IsTwistOnBranch D (μ k) (b k) (χ₀ * ξ k)) (i₁ : IsTwistOnBranch D χ b₁ (χ₀.comp (Cl.conj a e.mem hS)))
    (m : Multivectors.Matches a (fun k => P.mv h (b k)) (P.mv hN b₁) (Cl.conj a e.mem hS) ξ) :
    (∀ ψ x, Tame ψ → Inv L.toSubgroup x → ∏ k, P.form h (b k) (χ₀ * ψ * ξ k) x = 0) ∨ ∃ c, ∀ ψ x, Tame ψ → Inv L.toSubgroup x →
      P.form hN b₁ ((χ₀ * ψ).comp (Cl.conj a e.mem hS)) (tr a⁻¹ x) = c * ∏ k, P.form h (b k) (χ₀ * ψ * ξ k) x := by
  obtain ⟨δ, B, d⟩ : ∃ δ : I → _, (∀ k, P.c.IsBlk (μ k) (δ k)) ∧ ∀ ψ, Tame ψ → ∀ k, P.blk h (b k) (χ₀ * ψ * ξ k) = δ k :=
    ⟨_, fun k => P.isBlk_blk h (i k), fun ψ t k => by rw [mul_right_comm, blk_tame P _ _ _ t]⟩
  obtain ⟨δ₁, B₁, d₁⟩ : ∃ δ : BlockCharacters D.basic.N D.B N C, P.c.IsBlk χ δ ∧ ∀ ψ : Chars (Cl L.toSubgroup S) C, Tame ψ → P.blk hN b₁ ((χ₀ * ψ).comp (Cl.conj a e.mem hS)) = δ :=
    ⟨_, P.isBlk_blk hN i₁, fun ψ t => by rw [mul_comp, blk_tame P _ _ _ (t.conj e.mem hS)]⟩
  refine or_iff_not_imp_left.2 fun n => ?_
  push Not at n
  obtain ⟨ψ', y, t', iy, n⟩ := n
  by_cases g₁ : ∀ w, Multivectors.Good (δ₁ w)
  swap; exact ⟨0, fun ψ x t _ => by rw [form_eq P (d₁ ψ t), if_neg g₁, zero_mul]⟩
  have g (k) : ∀ v, Multivectors.Good (δ k v) := by_contra fun z => n (Finset.prod_eq_zero (Finset.mem_univ k) ((form_eq P (d ψ' t' k) y).trans (if_neg z)))
  choose Y hY using P.E.exists_allPos B B₁ ha e fun w i j z => by_contra fun ne => by
    obtain ⟨u, k⟩ := (P.mv hN b₁).base_ne w ne
    have z := congrArg Units.val (DFunLike.congr_fun z u)
    rw [← d₁ ψ' t'] at z
    simp only [Blk.twist_apply] at z
    exact k.ne_zero (sub_eq_zero.2 (mul_right_cancel₀ (by simp) z))
  obtain ⟨f, s, hf⟩ := P.E.exists_isSum B B₁ ha e (P.le h) ((P.isOver P.admissible_K).le_E₀ ha)
  refine ⟨P.form hN b₁ ((χ₀ * ψ').comp (Cl.conj a e.mem hS)) (tr a⁻¹ y) / ∏ k, P.form h (b k) (χ₀ * ψ' * ξ k) y, fun ψ x t ix => ?_⟩
  have := m (χ₀ * ψ) (χ₀ * ψ') (fun v u => by rw [t.locs, t'.locs]) δ (fun k => (d ψ t k).symm) (fun k v => (g k v).1) δ₁ (d₁ ψ t).symm
    (fun w => (g₁ w).1) f s (Y x) (Y y)
  simp only [hY, hf x _ ix (hY x), hf y _ iy (hY y)] at this
  have F (ψ t k x) := (form_eq P (d ψ t k) x).trans (if_pos (g k))
  have F₁ (ψ t x) := (form_eq P (d₁ ψ t) x).trans (if_pos g₁)
  rw [div_mul_eq_mul_div, eq_div_iff n]
  simp only [F ψ t, F ψ' t', F₁ ψ t, F₁ ψ' t']
  rw [this, mul_comm]

theorem algebraMap_res_branchCharacter (b) (le : L ≤ D.K) (g : L.toSubgroup) : algebraMap ℂ_[p] C (Fam.Ch.res (br D b) le g) = ((cond b (D.ω g) 1 : ℤˣ) : ℤ) := by
  cases b
  · exact (map_one _).trans (by simp)
  · exact (congrArg _ (Fam.branchCharacter_true D _)).trans (map_intCast _ _)

theorem sign_xor (b c : Bool) (u : ℤˣ) : (((cond (b ^^ c) u 1 : ℤˣ) : ℤ) : C) = ((cond b u 1 : ℤˣ) : ℤ) * ((cond c u 1 : ℤˣ) : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> cases b <;> cases c <;> simp

theorem exists_is_char (hχ : P.Twist L.toSubgroup S χ) (hN : P.Ok N.toSubgroup) (u : UnramOutside L.toSubgroup N S) (pr : (N.toSubgroup.relIndex L).Prime)
    {η : I → 𝔾 p → Cˣ} (li : Lists N.toSubgroup L η) (k) : ∃ (b : _) (ξ : Chars (Cl L.toSubgroup S) C), IsTwistOnBranch D (η k) b ξ ∧ ∀ g, (ξ g : C) ^ p = 1 := by
  have := Fact.mk hχ.level
  have c := li.char k
  have n : (N.toSubgroup.subgroupOf L).Normal := by
    apply Subgroup.Normal.of_commutator_le
    exact Subgroup.commutator_le.2 fun a _ b _ => Gen.abel li (Subgroup.commutator_mem_commutator a.2 b.2)
  have pw (g : L.toSubgroup) (m : g.1 ∈ D.Kω) : (η k g : C) ^ p = 1 := by
    have : g.1 ^ p ∈ N := by
      obtain d | e := P.deg_or_ω hχ.ok hN ⟨li.le, fun g m x k => n.conj_mem ⟨x, li.le k⟩ k ⟨g, m⟩⟩ pr
      · have : g.1 ^ N.toSubgroup.relIndex L ∈ N := (N.toSubgroup.subgroupOf L).pow_index_mem g
        rwa [d] at this
      · exact pow_mem (e.ge ⟨g.2, m⟩) p
    exact congrArg Units.val ((map_pow (Gen.hom c.1) g p).symm.trans (c.2 _ this))
  obtain ⟨b, ξ, i⟩ := P.exists_is (L := L) (χ := η k) ⟨hχ.ok, hχ.level, hχ.sub, hχ.wide, c.1, continuousOn_iff_continuous_restrict.2
    (continuous_of_continuousAt_one (Gen.hom c.1) (continuousAt_const.congr (Filter.mem_of_superset
      ((N.isOpen.preimage continuous_subtype_val).mem_nhds (one_mem N)) fun g m => (c.2 _ m).symm))),
    fun g l m => ArtinSoluble.C.GaussSum.norm_sub_one_lt (p := p) (n := 1)
      (by rw [← map_natCast (algebraMap ℂ_[p] C), norm_algebraMap']; exact Z.norm_p_lt_one) (by simpa using pw ⟨g, l⟩ (P.Kω_eq ▸ m)),
    fun w n g i j => c.2 g (u w n ⟨i, j⟩)⟩
  refine ⟨b, ξ, i, fun x => ?_⟩
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_zpow (p := p) x
  obtain ⟨r, hr⟩ := IsUnit.exists_right_inv (PadicInt.isUnit_iff.2 ((PadicInt.norm_natCast_eq_one_iff (p := p)).2
    ((Nat.coprime_primes Fact.out Nat.prime_two).2 D.p_ne_two)))
  obtain ⟨g, hg⟩ : ∃ g, toCl L.toSubgroup S g = f (.ofAdd r) := QuotientGroup.mk_surjective _
  have e : toCl _ S (g * g) = x := by rw [map_mul, hg, ← map_mul, ← ofAdd_add, ← two_mul, ← hf, ← hr, Nat.cast_ofNat]
  have o : D.ω (g * g : L.toSubgroup) = 1 := by simp
  have := pw (g * g) (D.mem_Kω.2 ⟨P.le hχ.ok (g * g).2, o⟩)
  rw [i.eq, e, o] at this
  simpa using this

theorem inv_of {Q : 𝔾 p → Prop} (hL : ∀ l ∈ L.toSubgroup, Q l) (h : ∀ g, Q g → Q (a * g)) : Q a⁻¹ := by
  obtain ⟨n, pos, -, m⟩ := L.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero a
  have (k : ℕ) : Q (a ^ k * (a ^ n)⁻¹) := by
    induction k with
    | zero => simpa using hL _ (inv_mem m)
    | succ k ih => simpa [pow_succ', mul_assoc] using h _ ih
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simpa [pow_succ'] using this n

end ModelArtinFormalism
open ModelArtinFormalism

end ArtinSoluble.L.Purity₂.Mod.Point
