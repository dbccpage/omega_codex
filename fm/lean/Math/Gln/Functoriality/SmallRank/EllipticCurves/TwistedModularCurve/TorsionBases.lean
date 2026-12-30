import Mathlib
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Defs
section
open Matrix
noncomputable section
namespace MoretBaillyTheory.TorsionBasis
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {l : ℕ}

def IsTorsionBasisOfGroup (A : Type) [AddCommGroup A] (l : ℕ) (β : (Fin 2 → ZMod l) →+ A) : Prop :=
  Function.Injective β ∧ ∀ P : A, l • P = 0 → P ∈ Set.range β

theorem tors (β : (Fin 2 → ZMod l) →+ A) (m : Fin 2 → ZMod l) : l • β m = 0 := by
  have h : l • m = 0 := by
    ext i
    simp
  rw [← map_nsmul, h, map_zero]

theorem ex_mat [Fact l.Prime] (e : (Fin 2 → ZMod l) ≃+ (Fin 2 → ZMod l)) :
    ∃ g : GL (Fin 2) (ZMod l), ∀ m, e m = g.val *ᵥ m := by
  let f : (Fin 2 → ZMod l) →ₗ[ZMod l] (Fin 2 → ZMod l) := e.toAddMonoidHom.toZModLinearMap l
  let f' : (Fin 2 → ZMod l) →ₗ[ZMod l] (Fin 2 → ZMod l) := e.symm.toAddMonoidHom.toZModLinearMap l
  have h1 : f ∘ₗ f' = LinearMap.id := by
    ext1 i
    ext j
    simp [f, f']
  have h2 : f' ∘ₗ f = LinearMap.id := by
    ext1 i
    ext j
    simp [f, f']
  refine ⟨⟨LinearMap.toMatrix' f, LinearMap.toMatrix' f', ?_, ?_⟩, fun m => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, h1, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, h2, LinearMap.toMatrix'_id]
  · change e m = LinearMap.toMatrix' f *ᵥ m
    rw [LinearMap.toMatrix'_mulVec]
    rfl

theorem mat_ext [Fact l.Prime] (g g' : GL (Fin 2) (ZMod l)) (h : ∀ m, g.val *ᵥ m = g'.val *ᵥ m) : g = g' := by
  apply Units.ext
  exact Matrix.ext_of_mulVec_single (fun i => h _)

theorem ex_g [Fact l.Prime] {β : (Fin 2 → ZMod l) →+ A} (hβ : IsTorsionBasisOfGroup A l β) (φ : (Fin 2 → ZMod l) →+ A)
    (hφ : Function.Injective φ) (hT : ∀ m, l • φ m = 0) :
    ∃ g : GL (Fin 2) (ZMod l), ∀ m, φ m = β (g.val *ᵥ m) := by
  choose s hs using fun m => hβ.2 (φ m) (hT m)
  have hadd : ∀ x y, s (x + y) = s x + s y := fun x y => hβ.1 (by
    rw [map_add, hs, hs, hs, map_add])
  let s' : (Fin 2 → ZMod l) →+ (Fin 2 → ZMod l) := AddMonoidHom.mk' s hadd
  have hinj : Function.Injective s' := fun x y h => hφ (by
    have h' : s x = s y := h
    rw [← hs, ← hs, h'])
  have hb : Function.Bijective s' := Finite.injective_iff_bijective.1 hinj
  obtain ⟨g, hg⟩ := ex_mat (AddEquiv.ofBijective s' hb)
  refine ⟨g, fun m => ?_⟩
  rw [← hg]
  exact (hs m).symm

theorem ex_lin [Fact l.Prime] {T : Type} [AddCommGroup T] [Module (ZMod l) T] [Finite T]
    (hc : Nat.card T = l ^ 2) : Nonempty ((Fin 2 → ZMod l) ≃ₗ[ZMod l] T) := by
  have : Module.Finite (ZMod l) T := Module.Finite.of_finite
  have h : Nat.card T = Nat.card (ZMod l) ^ Module.finrank (ZMod l) T := Module.natCard_eq_pow_finrank
  rw [hc, Nat.card_zmod] at h
  have h2 : Module.finrank (ZMod l) T = 2 :=
    (Nat.pow_right_injective (Fact.out : l.Prime).two_le h).symm
  exact ⟨LinearEquiv.ofFinrankEq (Fin 2 → ZMod l) T (by simp [h2])⟩

theorem exists_torsionBasis_of_card [Fact l.Prime] (hf : Finite {P : A // l • P = 0})
    (hc : Nat.card {P : A // l • P = 0} = l ^ 2) : ∃ β, IsTorsionBasisOfGroup A l β := by
  let T : AddSubgroup A := (nsmulAddMonoidHom l).ker
  have hT : ∀ x, x ∈ T ↔ l • x = 0 := fun x => by simp [T, AddMonoidHom.mem_ker]
  have hk : ∀ x : T, l • x = 0 := fun x => Subtype.ext (by simpa using (hT _).1 x.2)
  let _ : Module (ZMod l) T := AddCommGroup.zmodModule hk
  let e0 : {P : A // l • P = 0} ≃ T := Equiv.subtypeEquivRight (fun x => (hT x).symm)
  have : Finite T := Finite.of_equiv _ e0
  have hc' : Nat.card T = l ^ 2 := by rw [← Nat.card_congr e0, hc]
  obtain ⟨e⟩ := ex_lin hc'
  refine ⟨T.subtype.comp e.toLinearMap.toAddMonoidHom, ?_, fun P hP => ?_⟩
  · intro x y h
    exact e.injective (Subtype.ext h)
  · obtain ⟨m, hm⟩ := e.surjective ⟨P, (hT P).2 hP⟩
    exact ⟨m, congrArg Subtype.val hm⟩

theorem finite_torsionBases [Fact l.Prime] (hf : Finite {P : A // l • P = 0}) :
    Finite {β : (Fin 2 → ZMod l) →+ A // IsTorsionBasisOfGroup A l β} := by
  let F : {β : (Fin 2 → ZMod l) →+ A // IsTorsionBasisOfGroup A l β} → (Fin 2 → ZMod l) → {P : A // l • P = 0} :=
    fun β m => ⟨β.1 m, tors _ _⟩
  refine Finite.of_injective F fun x y h => ?_
  exact Subtype.ext (AddMonoidHom.ext fun m => congrArg Subtype.val (congrFun h m))

theorem exists_torsionBasis_mulVec [Fact l.Prime] {β : (Fin 2 → ZMod l) →+ A} (hβ : IsTorsionBasisOfGroup A l β) (g : GL (Fin 2) (ZMod l)) :
    ∃ β', IsTorsionBasisOfGroup A l β' ∧ ∀ m, β' m = β (g.val *ᵥ m) := by
  have hc : ∀ m, g.val *ᵥ ((g⁻¹ : GL (Fin 2) (ZMod l)).val *ᵥ m) = m := fun m => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hc' : ∀ m, (g⁻¹ : GL (Fin 2) (ZMod l)).val *ᵥ (g.val *ᵥ m) = m := fun m => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  refine ⟨β.comp (Matrix.mulVecLin g.val).toAddMonoidHom, ⟨fun x y h => ?_, fun P hP => ?_⟩, fun m => rfl⟩
  · have h' : g.val *ᵥ x = g.val *ᵥ y := hβ.1 h
    rw [← hc' x, h', hc']
  · obtain ⟨m, rfl⟩ := hβ.2 P hP
    exact ⟨(g⁻¹ : GL (Fin 2) (ZMod l)).val *ᵥ m, congrArg β (hc m)⟩

theorem torsionBasis_properties [Fact l.Prime] {β : (Fin 2 → ZMod l) →+ A} (hβ : IsTorsionBasisOfGroup A l β) :
    (∀ β', IsTorsionBasisOfGroup A l β' → ∃ g : GL (Fin 2) (ZMod l), ∀ m, β' m = β (g.val *ᵥ m)) ∧
    (∀ g : GL (Fin 2) (ZMod l), ∃ β', IsTorsionBasisOfGroup A l β' ∧ ∀ m, β' m = β (g.val *ᵥ m)) ∧
    ∀ f : A →+ A, Function.Injective f → ∃! g : GL (Fin 2) (ZMod l), ∀ m, f (β m) = β (g.val *ᵥ m) := by
  refine ⟨fun β' h' => ex_g hβ β' h'.1 (tors _), exists_torsionBasis_mulVec hβ, fun f hf' => ?_⟩
  obtain ⟨g, hg⟩ := ex_g hβ (f.comp β) (hf'.comp hβ.1) (tors _)
  refine ⟨g, hg, fun g' hg' => mat_ext _ _ fun m => hβ.1 ?_⟩
  rw [← hg', ← hg m]
  rfl

theorem surj_t {r : A →+ B} (hinj : ∀ P, l • P = 0 → r P = 0 → P = 0)
    (hf : Finite {Q : B // l • Q = 0}) (hA : Nat.card {P : A // l • P = 0} = l ^ 2)
    (hB : Nat.card {Q : B // l • Q = 0} = l ^ 2) (Q : B) (hQ : l • Q = 0) :
    ∃ P, l • P = 0 ∧ r P = Q := by
  let f : {P : A // l • P = 0} → {Q : B // l • Q = 0} :=
    fun P => ⟨r P.1, by rw [← map_nsmul, P.2, map_zero]⟩
  have hi : Function.Injective f := fun x y h => by
    have h' : r x.1 = r y.1 := congrArg Subtype.val h
    have h0 : x.1 - y.1 = 0 := hinj _ (by rw [smul_sub, x.2, y.2, sub_zero]) (by rw [map_sub, h', sub_self])
    exact Subtype.ext (sub_eq_zero.1 h0)
  have hb := hi.bijective_of_nat_card_le (by rw [hA, hB])
  obtain ⟨P, hP⟩ := hb.2 ⟨Q, hQ⟩
  exact ⟨P.1, P.2, congrArg Subtype.val hP⟩

theorem eq_t {r : A →+ B} (hinj : ∀ P, l • P = 0 → r P = 0 → P = 0) {x y : A} (hx : l • x = 0) (hy : l • y = 0)
    (h : r x = r y) : x = y :=
  sub_eq_zero.1 (hinj _ (by rw [smul_sub, hx, hy, sub_zero]) (by rw [map_sub, h, sub_self]))

theorem torsionBasis_comp {r : A →+ B} (hinj : ∀ P, l • P = 0 → r P = 0 → P = 0)
    (hs : ∀ Q, l • Q = 0 → ∃ P, l • P = 0 ∧ r P = Q) {α : (Fin 2 → ZMod l) →+ A} (hα : IsTorsionBasisOfGroup A l α) :
    IsTorsionBasisOfGroup B l (r.comp α) := by
  refine ⟨fun x y h => hα.1 (eq_t hinj (tors _ _) (tors _ _) h), fun Q hQ => ?_⟩
  obtain ⟨P, hP, rfl⟩ := hs Q hQ
  obtain ⟨m, rfl⟩ := hα.2 P hP
  exact ⟨m, rfl⟩

theorem existsUnique_torsionBasis_lift {r : A →+ B} (hinj : ∀ P, l • P = 0 → r P = 0 → P = 0)
    (hs : ∀ Q, l • Q = 0 → ∃ P, l • P = 0 ∧ r P = Q) {β : (Fin 2 → ZMod l) →+ B} (hβ : IsTorsionBasisOfGroup B l β) :
    ∃! α, IsTorsionBasisOfGroup A l α ∧ r.comp α = β := by
  choose s hs1 hs2 using fun m => hs (β m) (tors _ _)
  have hadd : ∀ x y, s (x + y) = s x + s y := fun x y =>
    eq_t hinj (hs1 _) (by rw [smul_add, hs1, hs1, add_zero]) (by rw [map_add, hs2, hs2, hs2, map_add])
  let α : (Fin 2 → ZMod l) →+ A := AddMonoidHom.mk' s hadd
  have hα : r.comp α = β := AddMonoidHom.ext hs2
  refine ⟨α, ⟨⟨fun x y h => hβ.1 ?_, fun P hP => ?_⟩, hα⟩, fun α' h' => ?_⟩
  · rw [← hs2 x, ← hs2 y]
    exact congrArg r h
  · obtain ⟨m, hm⟩ := hβ.2 (r P) (by rw [← map_nsmul, hP, map_zero])
    exact ⟨m, eq_t hinj (hs1 m) hP ((hs2 m).trans hm)⟩
  · exact AddMonoidHom.ext fun m => eq_t hinj (tors _ _) (hs1 m)
      ((DFunLike.congr_fun h'.2 m).trans (hs2 m).symm)

end MoretBaillyTheory.TorsionBasis
end
end
section
open Polynomial Matrix EllipticTateModule
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.TorsionBasis
variable {F : Type} [Field F] (Fb : Type) [Field Fb] [Algebra F Fb]

theorem isTorsionBasis_iff_group_torsionBasis {K : Type} [Field K] (W : WeierstrassCurve K) (l : ℕ) (β : (Fin 2 → ZMod l) →+ Pt W) :
    IsTorsionBasis₂ W l β ↔ IsTorsionBasisOfGroup (Pt W) l β := Iff.rfl

theorem pi_zero {K K' Γ : Type} [Field K] [Field K'] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    {π : K → K'} (h : IsResidueEmbedding v π) : π 0 = 0 :=
  (h.ker 0 (by simp)).2 (by simp)

def cf (c : F[X]) : AlgClosureRatFunc Fb := algebraMap Fb[X] (AlgClosureRatFunc Fb) (c.map (algebraMap F Fb))

variable {Fb} {a : Fb}

theorem coefficient_mem_place_ring (p : PlaceOverPoint₂ a) (c : F[X]) : cf Fb c ∈ p.O := (p.pol _).1

theorem pi_cf_eq_eval2 (p : PlaceOverPoint₂ a) (c : F[X]) : p.π (cf Fb c) = eval₂ (algebraMap F Fb) a c := by
  rw [cf, (p.pol _).2, eval_map]

theorem gen_coe (W : WeierstrassCurve F[X]) : gen Fb W = ⟨cf Fb W.a₁, cf Fb W.a₂, cf Fb W.a₃, cf Fb W.a₄, cf Fb W.a₆⟩ := rfl

theorem gen_Δ (W : WeierstrassCurve F[X]) : (gen Fb W).Δ = cf Fb W.Δ := by
  simp only [gen, WeierstrassCurve.map_Δ]
  rfl

theorem discriminant_specialisation (W : WeierstrassCurve F[X]) : (spc Fb W a).Δ = eval₂ (algebraMap F Fb) a W.Δ := by
  simp only [spc, WeierstrassCurve.map_Δ]
  rfl

theorem val_le (p : PlaceOverPoint₂ a) {x : AlgClosureRatFunc Fb} (h : x ∈ p.O) : p.O.valuation x ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff p.O x).2 h

theorem unit_of (p : PlaceOverPoint₂ a) {x : AlgClosureRatFunc Fb} (h : x ∈ p.O) (h' : p.π x ≠ 0) : p.O.valuation x = 1 :=
  le_antisymm (val_le p h) (not_lt.1 fun hl => h' ((p.rd.ker x (val_le p h)).2 hl))

theorem gd (W : WeierstrassCurve F[X]) (p : PlaceOverPoint₂ a) (hΔ : (spc Fb W a).Δ ≠ 0) :
    Gd p.O.valuation p.π (gen Fb W) (spc Fb W a) := by
  refine ⟨p.rd, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact val_le p (coefficient_mem_place_ring p _)
  · exact val_le p (coefficient_mem_place_ring p _)
  · exact val_le p (coefficient_mem_place_ring p _)
  · exact val_le p (coefficient_mem_place_ring p _)
  · exact val_le p (coefficient_mem_place_ring p _)
  · rw [gen_Δ]
    exact unit_of p (coefficient_mem_place_ring p _) (by rw [pi_cf_eq_eval2, ← discriminant_specialisation]; exact hΔ)
  · rw [gen_coe]
    simp only [pi_cf_eq_eval2]
    rfl

theorem gen_ne (W : WeierstrassCurve F[X]) (p : PlaceOverPoint₂ a) (hΔ : (spc Fb W a).Δ ≠ 0) : (gen Fb W).Δ ≠ 0 := by
  intro h
  apply hΔ
  rw [discriminant_specialisation, ← pi_cf_eq_eval2 p, ← gen_Δ, h]
  exact pi_zero p.rd

theorem nat_unit [CharZero Fb] (p : PlaceOverPoint₂ a) (n : ℕ) (hn : n ≠ 0) : p.O.valuation (n : AlgClosureRatFunc Fb) = 1 := by
  have h := p.pol (n : Fb[X])
  rw [map_natCast] at h
  refine unit_of p h.1 ?_
  rw [h.2]
  simpa using hn

end MoretBaillyTheory.TorsionBasis

namespace MoretBaillyTheory

open TorsionBasis in
theorem torsionBasisReduction_of (n1 : EllipticTateModule.T.N1) (red : EllipticTateModule.T.ReductionIsHom) (ti : MoretBaillyTheory.T.UnitOrderTorsionIntegral) : MoretBaillyTheory.T.TorsionBasisReduction := by
  refine ⟨fun K _ _ _ W l hl hΔ => ?_, fun F _ _ Fb _ _ _ W a p hΔ => ?_⟩
  · have : Fact l.Prime := ⟨hl⟩
    obtain ⟨-, hf, hc⟩ := n1 K W l hΔ hl.ne_zero
    have hc' := hc (Nat.cast_ne_zero.2 hl.ne_zero)
    exact ⟨exists_torsionBasis_of_card hf hc', finite_torsionBases hf, fun β hβ => torsionBasis_properties hβ⟩
  · have : CharZero Fb := charZero_of_injective_algebraMap (algebraMap F Fb).injective
    have hg := gen_ne W p hΔ
    have hG := gd W p hΔ
    obtain ⟨-, hadd, hker, hco, -⟩ := red _ _ _ _ _ _ _ hG
    let r : Pt (gen Fb W) →+ Pt (spc Fb W a) := AddMonoidHom.mk' _ hadd
    have hint : ∀ (n : ℕ) (P : Pt (gen Fb W)), n ≠ 0 → n • P = 0 →
        p.O.valuation (xc P) ≤ 1 ∧ p.O.valuation (yc P) ≤ 1 := fun n P hn hP =>
      ti _ _ p.O.valuation _ P n hg ⟨val_le p (coefficient_mem_place_ring p _), val_le p (coefficient_mem_place_ring p _), val_le p (coefficient_mem_place_ring p _),
        val_le p (coefficient_mem_place_ring p _), val_le p (coefficient_mem_place_ring p _)⟩ (nat_unit p n hn) hP
    have hmain : ∀ (n : ℕ) P, n ≠ 0 → n • P = 0 → xc P ∈ p.O ∧ yc P ∈ p.O ∧
        xc (r P) = p.π (xc P) ∧ yc (r P) = p.π (yc P) ∧ (r P = 0 → P = 0) := by
      intro n P hn hP
      obtain ⟨h1, h2⟩ := hint n P hn hP
      refine ⟨(ValuationSubring.valuation_le_one_iff p.O _).1 h1,
        (ValuationSubring.valuation_le_one_iff p.O _).1 h2, ?_⟩
      cases P with
      | zero =>
        have h0 : r 0 = 0 := map_zero r
        exact ⟨(congrArg xc h0).trans (pi_zero p.rd).symm, (congrArg yc h0).trans (pi_zero p.rd).symm,
          fun _ => rfl⟩
      | some x y h =>
        obtain ⟨-, h', hr⟩ := hco x y h h1
        have hr' : r (.some x y h) = .some (p.π x) (p.π y) h' := hr
        rw [hr']
        exact ⟨rfl, rfl, fun h0 => by cases h0⟩
    refine ⟨hg, r, hmain, fun l hl => ?_⟩
    have hinj : ∀ P, l • P = 0 → r P = 0 → P = 0 := fun P hP =>
      (hmain l P hl.ne_zero hP).2.2.2.2
    obtain ⟨-, -, hcA⟩ := n1 (AlgClosureRatFunc Fb) (gen Fb W) l hg hl.ne_zero
    obtain ⟨-, hfB, hcB⟩ := n1 Fb (spc Fb W a) l hΔ hl.ne_zero
    have hs := surj_t hinj hfB (hcA (Nat.cast_ne_zero.2 hl.ne_zero)) (hcB (Nat.cast_ne_zero.2 hl.ne_zero))
    exact ⟨fun α hα => torsionBasis_comp hinj hs hα, fun β hβ => existsUnique_torsionBasis_lift hinj hs hβ⟩

end MoretBaillyTheory
end
end
