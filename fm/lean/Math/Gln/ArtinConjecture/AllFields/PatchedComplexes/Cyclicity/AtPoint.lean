import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Summands
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Compression
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.BoundedAbove
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory IsLocalRing ArtinSoluble.CA Ideal
variable {A R : Type} [CommRing A] [CommRing R] [IsCNL R] {r p q : ℕ} {σ : Fin (r + 1)} {j : ℤ} {𝔯₀ : Ideal R}

theorem IsLine.reduce {P : Cx R} {u : Fin (r + 1) → R} (h : IsLine P ⊥ j 𝔯₀) (ff : IsTermwiseFiniteFree P) (bd : ∀ i > j, Subsingleton (P.X i))
    (hu : IsUnits p q u σ) [IsLocalRing (R ⧸ 𝔯₀)] (hu' : IsUnits p q (Ideal.Quotient.mk 𝔯₀ ∘ u) σ) : IsLine P (ParameterIdeal u) j (𝔯₀ ⊔ ParameterIdeal u) := 
  Compression₂.reduce bd h ff hu hu'

theorem Compression₂.mem_bdy_bot_iff_mem_range {P : Cx A} {y : P.X j} : y ∈ boundary₂ P ⊥ j ↔ y ∈ Set.range (P.d (j - 1) j).hom := by simp [boundary₂, dif]

theorem Compression₂.hasVal {Y : Cx A} {x : A →+* R} {z : End Y} {m : ArtinAllFields.OperatorCalculus.Summand x z} {v ε} (t : m.Top j 𝔯₀ v ε) (𝔟 : Ideal R) (f : End Y) :
    HasVal 𝔟 j (m.act f) (v f) := fun y _ => bdy_le_bdy_of_le bot_le (mem_bdy_bot_iff_mem_range.2 ((t.exact _).1 (by simp [t.val])))

open Compression₂ in
theorem Compression₂.exists_top {Y : Cx A} {x : A →+* R} {z : End Y} (m : ArtinAllFields.OperatorCalculus.Summand x z) (bd : ∀ i > j, Subsingleton (m.P.X i))
    (h : IsTop m.P ⊥ j 𝔯₀) : ∃ v ε, m.Top j 𝔯₀ v ε := by
  obtain ⟨ε, s, k⟩ := (isTop_iff bd).1 h
  obtain ⟨w, -, gen, -⟩ := h.gen
  choose a ha using fun y => gen y (all_cyc bd y)
  refine ⟨fun f => a ((m.act f).f j w), ε, bd, s, fun y => (k y).trans mem_bdy_bot_iff_mem_range, fun f y => ?_⟩
  rw [← sub_eq_zero, ← ε.map_smul, ← ε.map_sub, k]
  ent sub_mem (add_mem (hom_apply_mem_boundaries₃ (m.act f) (ha y)) (Submodule.smul_mem _ (a y) (ha ((m.act f).f j w))))
    (Submodule.smul_mem _ (a ((m.act f).f j w)) (ha y))

theorem Frame.Laws.step {E X : Cx A} {Φ : Frame r E X} {u : Fin (r + 1) → A} {g : ℤ} {Z dZ} {z : Φ.FrameOperator} {b} {x : A →+* R} {v : End E → R}
    {𝔯 : Ideal R} {L' : R} (h : Φ.Laws p u g Z dZ) (sp : IsSplit (Φ.incl false) Φ.proj) (hz : z.IsZeta p u g) (pol : z.IsPolar p u g b)
    (et : PEtale p x) (hu : IsUnits p q (x ∘ u) σ) (one : ArtinAllFields.OperatorCalculus.OneModule x (End.of z.onE) j)
    (df : ArtinAllFields.OperatorCalculus.Defines x (maximalIdeal R) (End.of z.onE) j 𝔯₀ v) [IsLocalRing (R ⧸ 𝔯₀)]
    (hu' : IsUnits p q (Ideal.Quotient.mk 𝔯₀ ∘ x ∘ u) σ) (h𝔯 : 𝔯 = 𝔯₀ ⊔ ParameterIdeal (x ∘ u))
    (d : IsSimple p σ 𝔯 (v (Z false)) L' fun a => v (dZ a)) (hq : v (Z true) - v (Z false) - q * L' ∈ 𝔯) :
    ∃ 𝔞 v', ArtinAllFields.OperatorCalculus.Defines x (maximalIdeal R) (End.of z.onX) (j - g) 𝔞 v' ∧ IsFirst p (x ∘ u) 𝔯 𝔞 (v (Z false)) (fun a => v (dZ a)) ∧
      (∀ f : Φ.FrameOperator, f.IsBdry u g → v' f.onX - v f.onE ∈ 𝔯 ⊔ span {v (Z false)}) ∧
      (IsThin p 𝔯 𝔞 (v (Z false)) ∨ Reg (𝔯 ⊔ span {(p : R), v (Z false)}) L' →
        ArtinAllFields.OperatorCalculus.OneModule x (End.of z.onX) (j - g) ∧ IsStep p q (x ∘ u) σ 𝔯 𝔞 (v (Z false)) L' fun a => v (dZ a)) := by
  have le : spanPSupIU p (x ∘ u) ≤ maximalIdeal R := sup_le ((span_singleton_le_iff_mem _).2 hu.p_mem) (span_le.2 (Set.range_subset_iff.2 hu.u_mem))
  have mem := (map_span_prime_sup_parameterIdeal x p u).le.trans le
  have hE := one.cuts.riesz
  have hX := (h.riesz sp hz pol (fun a ha => ⟨1, by simpa using mem (mem_map_of_mem x ha)⟩) hE).1
  obtain ⟨m', min'⟩ := ArtinAllFields.OperatorCalculus.exists_summand hE
  obtain ⟨m, min⟩ := ArtinAllFields.OperatorCalculus.exists_summand hX
  obtain ⟨Ψ, cut, laws, ops⟩ := h.compress et sp hz pol mem hE m' m
  obtain ⟨ε', t'⟩ := df.top m' min'
  have line : IsLine m'.P ⊥ j 𝔯₀ := ⟨(Compression₂.isTop_iff t'.above).2 ⟨ε', t'.surj, fun y => (t'.exact y).trans Compression₂.mem_bdy_bot_iff_mem_range.symm⟩,
    fun i l => (Compression₂.exactAt_iff i).1 (one.exact m' i l.ne)⟩
  have O : Ψ.Over p q (x ∘ u) σ g j 𝔯 (fun s => v (Z s)) fun a => v (dZ a) :=
    ⟨hu, cut, h𝔯 ▸ line.reduce cut.ffE t'.above hu hu', _, _, laws, fun _ => Compression₂.hasVal t' _ _, fun _ => Compression₂.hasVal t' _ _⟩
  obtain ⟨𝔞, top, first, rest⟩ := O.theoremA d hq
  obtain ⟨v', ε, t⟩ := Compression₂.exists_top m (Compression₂.bounded t'.above laws.pre cut le min (O.exterior d hq).top.above) top
  refine ⟨𝔞, v', t.defines hX, first, fun f hf => ?_, fun c => (rest c).imp_left fun l => ?_⟩
  · obtain ⟨f', b, e₁, e₂⟩ := ops f hf
    exact O.value d hq b (e₁ ▸ Compression₂.hasVal t' _ _) (e₂ ▸ Compression₂.hasVal t _ _)
  · exact m.oneModule (t.defines hX _ (residue R) ⟨1, (pow_one _).trans (map_quotient_self _)⟩).1 fun i k => (Compression₂.exactAt_iff i).2 (l.below i k)

end ArtinAllFields.CyclicPatchedModules
