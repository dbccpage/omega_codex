import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Characters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Collision
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.GlobalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.TwistWeights
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems

noncomputable section
open Function

namespace ArtinSoluble.L.Crys.PositionCondition

variable {p : ℕ} [Fact p.Prime] {C A ν n : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (F : S.Frames) {X : Geo S}

namespace PositionConditionBlocks

theorem indep_pos {x : S.Pos A} (h : ∀ b : S.β, LinearIndependent C fun k : Fin (S.a b.1) => red (A := A) (Γ := S.H b.1) C (x ⟨b, k⟩)) : LinearIndependent C (S.vec₀ x) := by
  simp only [Fintype.linearIndependent_iff] at h ⊢
  rintro c e ⟨b, k⟩
  refine h b (fun k => c ⟨b, k⟩) ?_ k
  have := congrFun e b
  simp only [Finset.sum_apply, Fintype.sum_sigma, Pi.smul_apply, Site.vec₀, Site.vec] at this
  rw [Fintype.sum_eq_single b fun a n => by simp [n]] at this
  simpa using this

theorem indep_red {Γ : Type} {x : n → Γ → A} (h : LinearIndependent A x) : LinearIndependent C fun k => red C (x k) := by
  obtain ⟨a, a0, z⟩ : ∃ a : A, a ≠ 0 ∧ ∀ y ∈ nilradical A, a * y = 0 := by
    have := IsNoetherianRing.of_finite C A
    have := (IsJet.r (C := C) (A := A)).toRingHom.domain_nontrivial
    by_contra! k
    obtain ⟨N, e⟩ := IsNoetherianRing.isNilpotent_nilradical A
    have : ∀ N : ℕ, ∃ a ∈ nilradical A ^ N, a ≠ 0 := Nat.rec ⟨1, by simp⟩ fun N ⟨a, m, n⟩ => let ⟨y, l, n⟩ := k a n; ⟨_, Ideal.mul_mem_mul m l, n⟩
    simpa [e] using this N
  rw [Fintype.linearIndependent_iff] at h ⊢
  refine fun c e i => (smul_eq_zero.1 (h (c · • a) (funext fun g => ?_) i)).resolve_right a0
  simpa [Finset.mul_sum] using z (∑ i, c i • x i g) (IsJet.nil (C := C) _ (by simpa using congrFun e g))

variable {χ₀ : S.X} {P : BallNeighbourhood χ₀} {R : Type} [NormedCommRing R] [NormedAlgebra C R]

theorem regOn {f : S.X → R} (h : P.Reg f) : P.RegOn S.gen f := ⟨f, h, .of_forall fun _ _ => rfl⟩

variable (P) in
def regularFunctionsOn : Subring (S.X → R) where
  carrier := {f | P.RegOn S.gen f}
  zero_mem' := regOn (.const 0)
  one_mem' := regOn (.const 1)
  neg_mem' := fun ⟨_, a, e⟩ => ⟨_, a.neg, e.mono fun _ h m => congrArg (-·) (h m)⟩
  add_mem' := fun ⟨_, a, e⟩ ⟨_, b, k⟩ => ⟨_, a.add b, (e.and k).mono fun _ h m => congrArg₂ (· + ·) (h.1 m) (h.2 m)⟩
  mul_mem' := fun ⟨_, a, e⟩ ⟨_, b, k⟩ => ⟨_, a.mul b, (e.and k).mono fun _ h m => congrArg₂ (· * ·) (h.1 m) (h.2 m)⟩

open Chars in
theorem nullstellensatz {s : S.X → C} {f : n → S.X → C} (hs : P.Reg s) (hf : ∀ j, P.Reg (f j)) (h : ∀ᶠ χ in P.ballZariskiNhds, s χ ≠ 0 → ∃ j, f j χ ≠ 0) :
    ∃ (N : ℕ) (q : n → S.X → C), (∀ j, P.Reg (q j)) ∧ ∀ᶠ χ in P.ballZariskiNhds, s χ ^ N = ∑ j, q j χ * f j χ := by
  have rad : ∀ (I : Ideal (tateAlg P.U)) (f : tateAlg P.U), (∀ χ, (∀ a ∈ I, a.1 χ = 0) → f.1 χ = 0) → f ∈ I.radical := by
    obtain ⟨_, a, b, _, _, ϖ, rfl⟩ := P
    have := S.torsionFree
    exact fun _ _ => tateAlg.mem_radical (p := p) (norm_pos_iff.1 a) b
  choose d hd d0 df using hf
  obtain ⟨c, hc, c0, cs⟩ := hs
  obtain ⟨k, hk, k0, H⟩ := h.and (Filter.eventually_all.2 fun j => (BallNeighbourhood.Reg.of_approx (hd j)).ne (d0 j))
  let T {f : S.X → C} (h : Approx P.U f) : tateAlg P.U := ⟨fun χ => f χ, (mem_tateAlg P.aff).2 ⟨f, h, fun _ => rfl⟩⟩
  obtain ⟨N, m⟩ := rad (.span (.range fun j => T (df j))) (T (hk.mul P.aff cs)) fun χ z => by_contra fun (n : k χ * (c χ * s χ) ≠ 0) =>
    let ⟨a, b⟩ := H χ χ.2 (left_ne_zero_of_mul n)
    (a (right_ne_zero_of_mul (right_ne_zero_of_mul n))).elim fun j n => mul_ne_zero (b j) n (z (T (df j)) (Ideal.subset_span ⟨j, rfl⟩))
  obtain ⟨q, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  choose Q hQ eQ using fun j => (mem_tateAlg P.aff).1 (q j).2
  have r : P.Reg fun χ => (k χ * c χ) ^ N := (P.regularFunctions₂ C).pow_mem (BallNeighbourhood.Reg.of_approx (hk.mul P.aff hc)) N
  have r0 := pow_ne_zero N (mul_ne_zero k0 c0)
  refine ⟨N, _, fun j => (r.inv r0).mul (.of_approx ((hQ j).mul P.aff (hd j))), ?_⟩
  filter_upwards [r.ne r0, CrystallineBlocks.eventually_mem P] with χ n m
  simp only [mul_assoc, ← Finset.mul_sum, eq_inv_mul_iff_mul_eq₀ n, ← mul_pow]
  simpa [T, eQ] using congrArg (·.1 ⟨χ, m⟩) e.symm

end PositionConditionBlocks
open PositionConditionBlocks

theorem exists_half (s) : ∀ᶠ χ in S.E.near C, χ ∈ S.gen → ∃ x : S.Pos A, LinearIndependent C (S.vec₀ x) ∧
    ∀ b, F.blocks.half s b χ = .span A (.range fun k => x ⟨b, k⟩) := by
  choose ξ like _ using CrystallineBlocks.like_ψ (S := S)
  filter_upwards [Filter.eventually_all.2 fun b => (like b).halves F] with χ h g
  suffices ∀ b : S.β, ∃ x : Fin (S.a b.1) → S.H b.1 → A, LinearIndependent A x ∧ F.blocks.half s b χ = .span A (.range x) by
    choose x a e using this
    exact ⟨fun k => x k.1 k.2, indep_pos fun b => indep_red (a b), e⟩
  intro b
  obtain ⟨B, hB⟩ := (F.B b.1).basis (δ := S.gal b χ) (h b).1
  have e := (Finset.equivFinOfCardEq (CrystallineBlocks.card_cmType (S := S) b.1 s)).symm
  have i := CrystallineBlocks.rep_injective (b := b) g.1
  rw [CrystallineBlocks.half_eq F g.1, Submodule.map_span, ← hB]
  generalize CrystallineBlocks.rep b χ = r at i
  refine ⟨_, (B.linearIndependent.comp _ (Subtype.val_injective.comp e.injective)).map_injOn r i.injOn, ?_⟩
  rw [Set.range_comp, Set.range_comp, e.surjective.range_comp, Subtype.range_coe_subtype, Finset.setOf_mem]

theorem density (D : X.Kur F.blocks) {Q : n → _} (hQ : X.AreLines Q) (P : MvPolynomial (Finset n) (Iwasawa X.Λ S.G))
    (z : S.Mostly fun χ => ∀ x : S.Pos A, (∀ k, x k ∈ F.blocks.half true k.1 χ) → P.eval₂ (X.point.evHom (p := p) χ) (D.D Q χ x) = 0) :
    ∀ χ ∈ S.gen, ∀ x : S.Pos A, (∀ k, x k ∈ S.Z k.1 χ) → P.eval₂ (X.point.evHom (p := p) χ) (D.D Q χ x) = 0 := by
  classical
  intro χ₀ g x m
  have B := Site.basis g
  let O : Subring (S.X → A) := ⨅ N : BallNeighbourhood χ₀, regularFunctionsOn N
  let c : Iwasawa X.Λ S.G →+* O := (RingHom.pi fun χ : S.X => X.point.evHom (p := p) χ).codRestrict O fun a =>
    Subring.mem_iInf.2 fun N => regOn (.of_hol (X.point.hol_ev (p := p) a))
  let d (J) (l : ∀ k : S.Slot, Fin (2 * S.a k.1.1)) : O := ⟨fun χ => D.D Q χ (fun k => (B k.1).κ (l k) χ) J, Subring.mem_iInf.2 fun N =>
    (D.hol Q hQ χ₀ (.inl g) N (fun χ k => (B k.1).κ (l k) χ) (fun k => F.laws.high g.1 (g.2 _).flat ((B k.1).sec N _)) J).imp
      fun _ h => ⟨h.1, h.2.mono fun _ h => h.1⟩⟩
  obtain ⟨R, hR⟩ : ∃ R : MvPolynomial (Σ b : S.β, Fin (S.a b.1) × Fin (2 * S.a b.1)) O, ∀ χ (x : S.Pos A),
      (∀ k, x k = ∑ l, x k ((B k.1).g l) • (B k.1).κ l χ) →
      (R.map O.subtype).eval₂ (Pi.evalRingHom _ χ) (fun j => x ⟨j.1, j.2.1⟩ ((B j.1).g j.2.2)) = P.eval₂ (X.point.evHom (p := p) χ) (D.D Q χ x) := by
    refine ⟨P.eval₂ (MvPolynomial.C.comp c) fun J => ∑ l : ∀ k : S.Slot, Fin (2 * S.a k.1.1),
      (∏ k : S.Slot, .X ⟨k.1, k.2, l k⟩) * .C (d J l), fun χ x e => ?_⟩
    rw [MvPolynomial.eval₂_map, ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    refine congrArg₂ (MvPolynomial.eval₂ · · P) (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ (c a)) (funext fun J => ?_)
    conv_rhs => rw [funext e, MultilinearMap.map_sum]
    simp [MultilinearMap.map_smul_univ, d]
  have := F.density g true B (R.map O.subtype) (fun N m => by rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact Subring.mem_iInf.1 (R.coeff m).2 N)
    (z.imp fun f h => ⟨h.1, h.2.1, h.2.2.mono fun χ h a b w m e _ =>
      (hR χ (fun k => w k.1 k.2) fun k => e _ _).trans (h a b _ fun k => m _ _)⟩)
  rw [← hR χ₀ x fun k => BallNeighbourhood.self ((B k.1).span (Classical.arbitrary _)) _ (m k), CompatibilityTheory.MvPolynomial.eval₂_eq]
  exact Finset.sum_eq_zero fun m _ => mul_eq_zero_of_left (this m) _

theorem reg_of_positions {χ₀} (h : χ₀ ∈ S.gen ∨ ∃ i, S.Special i χ₀) (P : BallNeighbourhood χ₀) (u : S.X → C)
    (H : ∀ x : S.X → S.Pos A, (∀ k, P.Sec (F.blocks.hi k.1) (x · k)) → ∃ f : n → S.X → C,
      (∀ j, P.Reg (f j) ∧ P.RegOn S.gen fun χ => f j χ * u χ) ∧ ∀ᶠ χ in P.ballZariskiNhds, LinearIndependent C (S.vec₀ (x χ)) → ∃ j, f j χ ≠ 0) :
    P.RegOn S.gen u := by
  have key : ∀ {s : S.X → C}, P.Reg s → (∀ b, Nonempty (F.blocks.Frame b P P.ballZariskiNhds s (Fin (S.a b.1)))) →
      ∃ N : ℕ, P.RegOn S.gen fun χ => s χ ^ N * u χ := fun {s} hs Y => by
    have Y := fun b => (Y b).some
    obtain ⟨f, a, b⟩ := H (fun χ k => (Y k.1).w k.2 χ) fun k => (Y k.1).sec k.2
    obtain ⟨N, q, hq, e⟩ := nullstellensatz hs (fun j => (a j).1) <| by
      filter_upwards [b, Filter.eventually_all.2 fun b => Filter.eventually_all.2 fun l => Filter.eventually_all.2 ((Y b).dual l)] with χ h d n
      exact h (indep_pos fun b => Fintype.linearIndependent_iff.2 fun c e l => by simpa [d, n] using congrArg ((Y b).ξ l χ) e)
    obtain ⟨g, r, k⟩ := (regularFunctionsOn (R := C) P).sum_mem (t := .univ) (f := fun j => q j * fun χ => f j χ * u χ) fun j _ =>
      (regularFunctionsOn P).mul_mem (regOn (hq j)) (a j).2
    refine ⟨N, g, r, ?_⟩
    filter_upwards [e, k] with χ e k m
    simp [← k m, e, Finset.sum_mul, mul_assoc]
  have L := F.laws
  obtain h | ⟨i, h⟩ := h
  · simpa using key (.const 1) fun b => ⟨((Site.basis h b).frame L h.1 (h.2 _).flat le_rfl (.const 1)).comp (Fin.castLEEmb (by omega))⟩
  obtain ⟨K, ne⟩ := h.exists_coll' P
  choose N g r e using fun l => key (K.reg_t l) fun b => by
    obtain rfl | ne := eq_or_ne b (S.v, i)
    · choose w a b using fun k => K.koszul (l.succAbove k) l
      exact ⟨.comp ⟨w, fun k => K.α (l.succAbove k), fun k => L.high h.clean (h.flat (.inl rfl)) (a k), fun _ => K.reg_α _,
        fun j k => (b k).mono fun χ e => by simp [e]⟩ (Fin.castLEEmb (Nat.le_mul_of_pos_left _ two_pos))⟩
    by_cases up : S.Up b
    · obtain ⟨u, j⟩ := b
      obtain rfl : u = S.v := up.1
      obtain ⟨w, g, a, b⟩ := L.rank i χ₀ h j up.2 (by simpa using ne) P
      exact ⟨w, _, a, fun k => (BallNeighbourhood.Form.proj (g k)).smul (K.reg_t l), fun _ _ => b.mono fun χ e => by simp [e]⟩
    · exact ⟨((Site.exists_basis h.clean (h.ne ne)).some.frame L h.clean (h.flat (.inr up)) le_rfl (K.reg_t l)).comp (Fin.castLEEmb (by omega))⟩
  obtain ⟨v, hv : P.Reg v, k⟩ := K.coords.hartogs' 0 (x := Filter.Germ.ofFun u) fun l _ => ⟨N l, g l, r l,
    (Filter.Germ.coe_eq (f := g l) (g := K.t l ^ N l * u)).2 ((K.ok.and (K.le (e l))).mono fun χ h => (h.2 h.1.1).symm)⟩
  choose _ _ z using fun l => K.regular ∅ (fun _ χ => K.t l χ ^ N l * v χ - g l χ)
    (fun _ => (BallNeighbourhood.Reg.mul ((P.regularFunctions₂ C).pow_mem (K.reg_t l) (N l)) hv).sub (r l)) l (by simp) <| by
    filter_upwards [e l, Filter.eventually_inf_principal.1 (Filter.Germ.coe_eq.1 k)] with χ e k a b
    simp [k ⟨a, b⟩, e a]
  refine ⟨v, hv, ?_⟩
  filter_upwards [ne, Filter.eventually_all.2 e, Filter.eventually_all.2 z] with χ ne e z m
  obtain ⟨l, n⟩ := ne m
  exact mul_left_cancel₀ (pow_ne_zero (N l) n) ((e l m).trans (sub_eq_zero.1 (z l)).symm)

end ArtinSoluble.L.Crys.PositionCondition
