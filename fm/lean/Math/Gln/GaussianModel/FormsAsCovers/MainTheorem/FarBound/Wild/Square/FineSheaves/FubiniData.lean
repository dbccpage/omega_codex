import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.Fubini
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.CoveredApproximation

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Robustness Robustness.Whole
open Halves (aside Values Loom wide)
open Robustness.Bridge (placed)
open scoped ENNReal

variable {P ι Ψ : Type} [Divisors P] [OpField Ψ] {d : ℕ} {X : Summit.Model P d}

abbrev product {R N A : Type} [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup A] [Module R A] (S : Diagonal.Pairing X) (O : Set S.U) (mul : S.U →+ N →ₗ[R] A)
    (W : Submodule R N) (D : P → ℝ) : Submodule R A := .span R {w | ∃ s ∈ X.self.secs D, Lies Loom.usedᶜ s ∧ ∃ u ∈ O, ∃ ξ ∈ W, mul (S.x s • u) ξ = w}

structure Shape {G B 𝒮 R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝒮 B] [AddSubgroupClass 𝒮 B] {𝒜 : G → 𝒮} [GradedRing 𝒜] [Ring R] [RamanujanBound.BigLength R] [Gauged R]
    (S : Diagonal.Pairing X) (k K : Type) [OpField k] [Consts k S.Φ] [OpField K] [Consts K Ψ] (O : Set S.U) (val : B → X.self.Fn) (v : Parts R S.Φ ι)
    (ρ : Ψ →+* Module.End R v.V) (𝒲 : AddSubmonoid Ψ) (𝒪 : Set Ψ) (D₀ D₁ : P → ℝ) (ε x : ℝ) (M : RamanujanBound.GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (a b : G) where
  {J : Type}
  [fintypeIndex : Fintype J]
  act : X.self.Fn → Module.End R (S.product R v.V).A
  left (s u ξ) : (S.product R v.V).mul (S.x s • u) ξ = act s ((S.product R v.V).mul u ξ)
  mul : S.U →+ (J → v.V) →ₗ[R] J → (S.product R v.V).A
  mul_eq (u ξ i) : mul u ξ i = (S.product R v.V).mul u (ξ i)
  {χ : B →+* Module.End R (J → (S.product R v.V).A)}
  (A C : Sub 𝒜 χ)
  finite : A.IsFinite
  comm (s : B) : χ s = (act (od (val s))).compLeft J
  eq : A.sp C = M
  (W Y Y₀ low : Submodule R (J → v.V))
  {δ : ℝ}
  {r ω η : ℝ≥0∞}
  values : Values K Gauged.gauge (onColumns J ρ) 𝒲 δ ω W Y Y₀
  part : ∃ i, W ≤ .pi .univ fun _ => v.W i
  near : ∀ ψ ∈ 𝒪, ∀ ξ ∈ low, onColumns J ρ (moveHom aside ψ) ξ ∈ Y₀
  full {c : k} : Lies (placed .univ)ᶜ c → ∀ ξ ∈ low, emb k S.Φ c • ξ ∈ low
  fin : Gauged.gauge (product S O mul low D₁) ⊥ ≠ ∞ ∧ ω ≠ ∞ ∧ η ≠ 0
  rank : r < Rk (.span S.Φᵐᵒᵖ (.image2 (S.x · • ·) (X.self.secs D₀) O)) ⊥
  core : Submodule R (J → (S.product R v.V).A)
  inside : core ≤ C.row b
  le : Gauged.gauge (A.row b) core + (η + (Gauged.gauge (product S O mul W D₀) (A.row a) + η) + Gauged.gauge core (product S O mul low D₁) +
    .ofReal ε * Gauged.gauge Y ⊥) ≤ r * ω + .ofReal x

theorem mod_act {G B 𝒮 R V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝒮 B] [AddSubgroupClass 𝒮 B] {𝒜 : G → 𝒮} [GradedRing 𝒜] [Ring R] [AddCommGroup V] [Module R V]
    {χ : B →+* Module.End R V} (A C : Sub 𝒜 χ) {a b x} (m : x ∈ 𝒜 (b - a)) (w : A.row a) :
    ((A.mod C).act a b x).hom (Submodule.Quotient.mk w) = Submodule.Quotient.mk ⟨χ x w, A.stable m w.2⟩ := by
  unfold Sub.mod; rw [RamanujanBound.GrMod.mk'_act m]; rfl

set_option maxHeartbeats 800000 in
theorem Fills.sp {H} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {V : Type} [AddCommGroup V] [Module 𝕋.base.Cᵐᵒᵖ V] {χ : X.self.all.Alg H →+* Module.End 𝕋.base.Cᵐᵒᵖ V}
    {A C : Sub (X.self.all.deg H) χ} {f v a b U r} (h : Fills (𝕋 := 𝕋) f v (A.row a) (A.row b) U r) (fin : A.IsFinite) (le : U ≤ C.row b)
    (same : ∀ s ∈ X.self.all.sec v, χ (X.self.all.of (b - a) s) = f s) : FillsRow ((Transport.Frame.rowModuleFunctor _ _).obj (A.sp C)) v a b r := by
  obtain ⟨p, onto⟩ := fin.exists_hom_elen_cokernel_eq_zero C
  let Z (c) := ((A.row c).subtype.prod ((C.row c).comap (A.row c).subtype).mkQ).range
  suffices k : FillsRow (A.mod C) v a b r by
    have null : Rk ⊤ (p.app b).hom.range = 0 := .trans (b := Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (_ ⧸ (p.app b).hom.range)) ⊥)
      (by rw [← Submodule.range_mkQ, ← Submodule.map_top (Submodule.mkQ _), Rk.map_left, Submodule.comap_bot, Submodule.ker_mkQ])
      ((RamanujanBound.objectLength_congr (ModuleCat.cokernelIsoRangeQuotient _)).symm.trans (onto b))
    simpa only [null, zero_add] using k.hom p
  refine (h.of_rel (f' := fun s => ((A.mod C).act a b (X.self.all.of (b - a) s)).hom) (Z := Z a) (Z' := Z b)
    (fun w m => Robustness.Values.mem_relationPreimage_iff.2 ⟨_, trivial, ⟨w, m⟩, rfl⟩) ?_).mono le_rfl (fun w m => ?_) ?_
  · rintro s m _ _ ⟨w, ⟨⟩⟩
    have mem := Tests.Filtration.of_mem (F := X.self.all) (b - a) s
    exact ⟨⟨_, A.stable mem w.2⟩, Prod.ext congr($(same s m) w) (mod_act A C mem w).symm⟩
  · obtain ⟨_, i, w, ⟨⟩⟩ := Robustness.Values.mem_fwd.1 m
    exact (Submodule.Quotient.mk_eq_zero _).2 (le i)
  rw [Rk.eq_zero (Y := Robustness.Values.fwd (Z b) (A.row b)) fun w _ => (Submodule.mkQ_surjective _ w).elim fun y e => Robustness.Values.mem_fwd.2 ⟨_, y.2, y, Prod.ext rfl e⟩, zero_add]

set_option maxHeartbeats 800000 in
theorem Shape.fillsRow {H} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {S : Loom X} {p : Parts _ _ ι} (o : IsOdd 𝕋 S p) {𝒲 𝒪 D₀ D₁ ε x M a b}
    (h : Shape (𝒜 := X.self.all.deg H) S.pairing (UltraPower X.k tripleUltrafilter) 𝕋.base.C S.gens (fun x => ev (X.self.fn (X.self.all.value x))) p o.ρ 𝒲 𝒪 D₀ D₁ ε x M a b)
    (gains : S.Gains 𝕋.base.C o.j) (const : ∀ c, o.j (emb (UltraPower X.k tripleUltrafilter) _ c) ∈ Set.range (emb 𝕋.base.C 𝕋.base.Fn)) {𝒞 D c} (bases : S.HasBases 𝒞 D ε c) (zero : 0 ∈ 𝒞)
    (E : 𝒞) (has : ∀ φ ∈ wide X (c + E.1), o.j φ ∈ 𝒲) (near : ∀ φ ∈ wide X c, o.j φ ∈ 𝒪) {v : P → ℝ} (cv : IsConvex v) (low : v + D₀ ≤ D + E.1) (high : D₁ ≤ D)
    (le : v ≤ ↑(b - a)) : FillsRow ((Transport.Frame.rowModuleFunctor _ _).obj M) v a b (.ofReal x) := by
  have := h.fintypeIndex
  have mem {s} : X.self.all.of (b - a) s ∈ X.self.all.deg H (b - a) := Tests.Filtration.of_mem ..
  have same {s} (m : s ∈ X.self.all.sec v) : h.χ (X.self.all.of (b - a) s) = (h.act (od (ev (X.self.fn s)))).compLeft h.J := by
    rw [h.comm, Tests.Filtration.value_of (X.self.sec_le le m)]
  have key := Loom.IsProduct.fills (ρ := onColumns h.J o.ρ) ((S.isProduct (y := (o.ρ <| o.j ·)) o.eq h.left).pi h.mul_eq) gains o.same const h.values (h.part.elim fun i l =>
    bot_unique ((Rk.mono (by simpa using l) (Submodule.span_mono fun _ => And.right)).trans (spans_blocks Rk (fun _ : h.J => True) (o.spans i)).le)) bases zero E has
    (fun φ m ξ i => Halves.hom_aside o.j φ ▸ h.near _ (near φ m) ξ i) (fun _ l ξ i => Set.mem_of_eq_of_mem (s := (h.low : Set (h.J → p.V))) (funext fun _ => o.eq ..) (h.full l ξ i))
    cv low high h.fin.1 h.rank h.fin.2.1 h.fin.2.2 (fun s m => same m ▸ h.A.stable mem) h.le
  exact h.eq ▸ key.sp h.finite h.inside fun _ => same

end FormsAsCovers.Summit.Far.Fine
