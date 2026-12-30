import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.CocompactPairing
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.ArithmeticLattices
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.FundamentalFamilies
noncomputable section
open scoped Classical Pointwise
open Function MulAction
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F
open Ch Ch.Fn
variable {p N n : ℕ} [Fact p.Prime] {K : Type} [Field K] {Δ Δ' : Subgroup (GeneralLinearOver K N)}

scoped instance instMulActionList {G A : Type} [Monoid G] [MulAction G A] : MulAction G (List A) where
  smul γ := List.map (γ • ·)
  one_smul t := show List.map _ _ = _ by simp
  mul_smul _ _ t := show List.map _ _ = List.map _ (List.map _ _) by simp [mul_smul]

theorem smul_list {G A : Type} [Monoid G] [MulAction G A] (γ : G) (t : List A) : γ • t = t.map (γ • ·) := rfl

@[simp] theorem length_smul {G A : Type} [Monoid G] [MulAction G A] (γ : G) (t : List A) : (γ • t).length = t.length := List.length_map _

variable (p K N)

abbrev Fun : Type := List (SubspaceFlagVertex K N) → ZMod p

def arith : Subgroup (GeneralLinearOver K N) := (Matrix.GeneralLinearGroup.map (algebraMap (NumberField.RingOfIntegers K) K)).range

def cocompactChains (n : ℕ) : Submodule (ZMod p) (Fun p N K) where
  carrier := {z | z [] = 0 ∧ Sup (tits K N) (arith N K) n z}
  zero_mem' := ⟨rfl, .zero⟩
  add_mem' a b := ⟨by simp [a.1, b.1], a.2.add b.2⟩
  smul_mem' _ _ a := ⟨by simp [a.1], a.2.mono fun _ h => by simp [h]⟩

theorem exists_linear_tits_boundary : ∃ f : Module.End (ZMod p) (Fun p N K), ∀ z, LF z → f z = del (tits K N) z := by
  let S : Submodule (ZMod p) (Fun p N K) :=
    { carrier := {z | LF z}
      zero_mem' := fun _ _ => ⟨∅, by simp⟩
      add_mem' := fun a b t n => (LF.pair a b t n).imp fun T h u l e => h u l (by contrapose! e; simp_all)
      smul_mem' := fun _ _ a t n => (a t n).imp fun T h u l e => h u l (right_ne_zero_of_mul e) }
  obtain ⟨f, h⟩ := LinearMap.exists_extend (p := S) (AddMonoidHom.toZModLinearMap p
    (.mk' (fun z => del (tits K N) z.1) fun a b => funext (LF.del_add a.2 b.2)))
  exact ⟨f, fun z m => LinearMap.congr_fun h ⟨z, m⟩⟩

def dl : Module.End (ZMod p) (Fun p N K) := (exists_linear_tits_boundary p N K).choose

abbrev null (n : ℕ) : Submodule (ZMod p) (Fun p N K) := (cocompactChains p N K (n + 1)).map (dl p N K)

variable {p K N} {z w : Fun p N K}

theorem vt : (tits K N).Valid := Ch.Cut.valid_tits

theorem cocompact_boundary_eq_tits_boundary (h : z ∈ cocompactChains p N K n) : dl p N K z = del (tits K N) z := (exists_linear_tits_boundary p N K).choose_spec z (h.2.lf vt)

theorem eq_zero_of_mem_bch_zero (h : z ∈ cocompactChains p N K 0) : z = 0 := by
  ext (_ | _); exacts [h.1, h.2.eq_zero (by simp)]

theorem mem_bch_cast_degree {m} (h : z ∈ cocompactChains p N K n) (e : n = m := by omega) : z ∈ cocompactChains p N K m := e ▸ h

theorem mem_bch_of_support_subset (h : z ∈ cocompactChains p N K n) (l : ∀ t, z t = 0 → w t = 0) : w ∈ cocompactChains p N K n := ⟨l _ h.1, h.2.mono l⟩

theorem sup_tits_of_mem_bch (nt : IsNeat Δ) (h : z ∈ cocompactChains p N K n) : Sup (tits K N) Δ n z := h.2.index vt nt.arith.1.1

theorem mem_bch_succ_of_sup_tits (nt : IsNeat Δ) (h : Sup (tits K N) Δ (n + 1) z) : z ∈ cocompactChains p N K (n + 1) := ⟨h.eq_zero (by simp), h.index vt nt.arith.2.1⟩

theorem cocompact_boundary_mem (h : z ∈ cocompactChains p N K n) : dl p N K z ∈ cocompactChains p N K (n - 1) := by
  rw [cocompact_boundary_eq_tits_boundary h]
  obtain ⟨T, hT⟩ := h.2.fin
  refine ⟨by simp [del], fun t e => ?_, T.biUnion fun u => (SphereSpectrum.PoincareDuality₃.finite_faces u).toFinset, fun t e => ?_⟩ <;>
    obtain ⟨-, b, u, l, len, e⟩ := SphereSpectrum.PoincareDuality₃.del_ne e
  · exact ⟨by have := (h.2.supp u e).1; omega, trivial, b⟩
  · obtain ⟨γ, m, k⟩ := hT u e
    exact ⟨γ, m, Finset.mem_biUnion.2 ⟨_, k, (Set.Finite.mem_toFinset _).2 ⟨List.map_subset _ l, by simpa using len⟩⟩⟩

theorem cocompact_boundary_boundary (h : z ∈ cocompactChains p N K n) : dl p N K (dl p N K z) = 0 := by
  rw [cocompact_boundary_eq_tits_boundary (cocompact_boundary_mem h), cocompact_boundary_eq_tits_boundary h]
  obtain ⟨T, hT⟩ := h.2.fin
  refine funext (SphereSpectrum.PoincareDuality₃.del_del (a := ()) vt ⟨_, T.finite_toSet.prod Set.finite_univ, fun t e => ?_⟩)
  obtain ⟨γ, -, k⟩ := hT t e
  exact ⟨(_, ()), ⟨k, trivial⟩, γ⁻¹, inv_mv vt _ _, rfl⟩

variable [NumberField K]

theorem symmetricSpace_dim_pos [NeZero N] : 0 < dimX K N := by have := NeZero.pos N; unfold dimX; have := Fintype.card_pos (α := NumberField.InfinitePlace K); positivity

open Ch.PD.ArithmeticLattices in
theorem mv_mem (h : z ∈ cocompactChains p N K n) (γ : GeneralLinearOver K N) : (fun t => z (γ • t)) ∈ cocompactChains p N K n := by
  have := h.2.conj (γ := γ⁻¹) (Δ' := stabilizer (GeneralLinearOver K N) (γ⁻¹ • std K N)) vt fun δ m => by
    rw [F.arith, ← stab_std, mem_stabilizer_iff] at m
    simp [mul_smul, m]
  rw [inv_inv] at this
  exact ⟨h.1, this.index vt (Ch.PD.ArithmeticLattices.arith (fg_smul fg_std _) (full_std.smul _)).2.1⟩

theorem cocompact_boundary_smul (h : z ∈ cocompactChains p N K n) (γ : GeneralLinearOver K N) (t) : dl p N K (fun t => z (γ • t)) t = dl p N K z (γ • t) := by
  rw [cocompact_boundary_eq_tits_boundary h, cocompact_boundary_eq_tits_boundary (mv_mem h γ)]; exact del_mv vt γ z t

theorem Low.null (l : Low p N K) (nt : IsNeat Δ) (lt : n < dimX K N) (h : z ∈ cocompactChains p N K n) (cl : dl p N K z = 0) : z ∈ null p N K n := by
  rcases n with _ | n
  · exact eq_zero_of_mem_bch_zero h ▸ zero_mem _
  obtain ⟨w, s, e⟩ := l Δ nt n lt z (sup_tits_of_mem_bch nt h) (congrFun (cocompact_boundary_eq_tits_boundary h ▸ cl))
  exact ⟨w, mem_bch_succ_of_sup_tits nt s, (cocompact_boundary_eq_tits_boundary (mem_bch_succ_of_sup_tits nt s)).trans (funext e).symm⟩

structure IsGen (c : Fun p N K) : Prop where
  ne : c ∉ null p N K (dimX K N)
  gen : ∀ z ∈ cocompactChains p N K (dimX K N), dl p N K z = 0 → ∃ u : ZMod p, z - u • c ∈ null p N K (dimX K N)

variable [NeZero N] {c : List (SubspaceFlagVertex K N) → ℤ}

theorem isGen (nt : IsNeat Δ) (du : (tits K N).IsDual Δ (dimX K N - 1) c) : IsGen fun t => (c t : ZMod p) := by
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_one.2 (symmetricSpace_dim_pos (K := K) (N := N))
  rw [hD, Nat.add_sub_cancel] at du
  constructor <;> rw [hD]
  · rintro ⟨w, h, e⟩
    exact one_ne_zero (α := ZMod p) (dual_uniq vt du (sup_tits_of_mem_bch nt h) fun t => by simp [← cocompact_boundary_eq_tits_boundary h, e])
  intro z h cl
  have P := (sup_tits_of_mem_bch nt h).coind vt
  obtain ⟨a, w, -, -, s, e⟩ := (dual_of vt du _).lift D le_rfl _ P fun t => funext fun γ => by
    rw [(P.1.lf vt).del_apply, del_mv vt, ← cocompact_boundary_eq_tits_boundary h, cl]; rfl
  have m : (w · 1) ∈ cocompactChains p N K (D + 2) := mem_bch_succ_of_sup_tits nt (s.1.mono fun _ h => congrFun h 1)
  refine ⟨a 1, _, m, funext fun t => ?_⟩
  have := congrFun (e t) 1
  simp only [OneMemClass.coe_one, mv_one vt, Pi.add_apply, (s.1.lf vt).del_apply] at this
  simp [cocompact_boundary_eq_tits_boundary m, this, mul_comm]

theorem periodic (nt : IsNeat Δ) (du : (tits K N).IsDual Δ (dimX K N - 1) c) (le : dimX K N ≤ n) (h : z ∈ cocompactChains p N K n) (cl : dl p N K z = 0)
    (inv : ∀ γ ∈ Δ, ∀ t, z (γ • t) = z t) (top : n = dimX K N → z ∈ null p N K n) :
    ∃ w ∈ cocompactChains p N K (n + 1), dl p N K w = z ∧ ∀ γ ∈ Δ, ∀ t, w (γ • t) = w t := by
  have pos := symmetricSpace_dim_pos (K := K) (N := N)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (pos.trans_le le)
  obtain ⟨a, w, -, o, s, e⟩ := (dual_of vt du (.trivial ℤ Δ (ZMod p))).lift n (by omega) z ⟨sup_tits_of_mem_bch nt h, fun γ => inv γ γ.2⟩ (congrFun (cocompact_boundary_eq_tits_boundary h ▸ cl))
  have m := mem_bch_succ_of_sup_tits nt s.1
  suffices a = 0 from ⟨w, m, funext fun t => by simp [cocompact_boundary_eq_tits_boundary m, e, this], fun γ k => s.2 ⟨γ, k⟩⟩
  by_contra ne
  have eq : n + 1 = dimX K N := by have := mt o ne; omega
  refine (isGen (p := p) nt du).ne ((Submodule.smul_mem_iff _ ne).1 ?_)
  rw [← eq]
  convert sub_mem (top eq) (Submodule.mem_map_of_mem m) using 1
  ext t; simp [cocompact_boundary_eq_tits_boundary m, e t, mul_comm]

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F
