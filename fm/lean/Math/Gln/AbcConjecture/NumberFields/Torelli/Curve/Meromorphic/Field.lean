import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Filter Set
open scoped Topology

namespace MeromorphicFieldConstruction

variable (S : Surf)

private abbrev CofGerm : Type := (cofinite : Filter S.C).Germ ℂ

private theorem infinite_points : Infinite S.C := by
  obtain ⟨P⟩ := (inferInstance : Nonempty S.C)
  have hT : (chartAt ℂ P).target ∈ 𝓝 (chartAt ℂ P P) :=
    (chartAt ℂ P).open_target.mem_nhds ((chartAt ℂ P).map_source (mem_chart_source ℂ P))
  have hinf : ((chartAt ℂ P).symm '' (chartAt ℂ P).target).Infinite :=
    (infinite_of_mem_nhds _ hT).image (chartAt ℂ P).symm.injOn
  have := hinf.to_subtype
  exact Infinite.of_injective (β := (chartAt ℂ P).symm '' (chartAt ℂ P).target) Subtype.val
    Subtype.val_injective

private def meromorphicGermSubring : Subring (CofGerm S) where
  carrier := {g | ∃ a, S.IsMeromorphicTensor 0 a ∧ (a : CofGerm S) = g}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨fun Q => a Q * b Q, fun P => by simpa using (ha P).mul (hb P), rfl⟩
  one_mem' := ⟨fun _ => 1, fun _ => Surf.IsMeromorphicTensorAt.const 1, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨fun Q => a Q + b Q, fun P => (ha P).add (hb P), rfl⟩
  zero_mem' := ⟨fun _ => 0, fun _ => Surf.IsMeromorphicTensorAt.zero, rfl⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨fun Q => 0 - a Q, fun P => Surf.IsMeromorphicTensorAt.zero.sub (ha P), by
      rw [← zero_sub]; rfl⟩

private theorem isField_meromorphicGermSubring : IsField (meromorphicGermSubring S) where
  exists_pair_ne := ⟨0, 1, fun h => by
    have := infinite_points S
    have h' : ((0 : ℂ) : CofGerm S) = ((1 : ℂ) : CofGerm S) := congrArg Subtype.val h
    exact zero_ne_one (Germ.const_inj.mp h')⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    rintro ⟨_, a, ha, rfl⟩ h0
    rcases ha.zero_or_div with hz | ⟨D, hD⟩
    · exact absurd (Subtype.ext (Germ.coe_eq.mpr hz)) h0
    · refine ⟨⟨_, fun Q => (a Q)⁻¹, by simpa using hD.inv.1, rfl⟩, Subtype.ext ?_⟩
      change ((a : CofGerm S) * ((fun Q => (a Q)⁻¹ : S.C → ℂ) : CofGerm S)) = 1
      rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
      filter_upwards [hD.eventually_ne] with Q hQ
      simp [hQ]

private def Mero : Type := meromorphicGermSubring S

local instance : Field (Mero S) := (isField_meromorphicGermSubring S).toField

private def germOf (f : Mero S) : CofGerm S := Subtype.val (p := fun g => g ∈ meromorphicGermSubring S) f

private theorem germOf_add (f g : Mero S) : germOf S (f + g) = germOf S f + germOf S g := rfl

private theorem germOf_mul (f g : Mero S) : germOf S (f * g) = germOf S f * germOf S g := rfl

private theorem germOf_sub (f g : Mero S) : germOf S (f - g) = germOf S f - germOf S g := rfl

private theorem germOf_zero : germOf S 0 = 0 := rfl

private theorem germOf_injective : Function.Injective (germOf S) := Subtype.val_injective

private def constHom : ℂ →+* Mero S where
  toFun c := ⟨((fun _ => c : S.C → ℂ) : CofGerm S), fun _ => c, fun _ => Surf.IsMeromorphicTensorAt.const c, rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

local instance : Algebra ℂ (Mero S) := (constHom S).toAlgebra

private theorem germOf_constHom (c : ℂ) : germOf S (constHom S c) = ((fun _ => c : S.C → ℂ) : CofGerm S) :=
  rfl

private theorem exists_nice (f : Mero S) : ∃ a, S.Nice 0 a ∧ (a : CofGerm S) = germOf S f := by
  obtain ⟨a, ha, e⟩ := f.2
  obtain ⟨b, hb, hba, -⟩ := ha.exists_nice
  exact ⟨b, hb, (Germ.coe_eq.mpr hba).trans e⟩

private def niceRep (f : Mero S) : S.C → ℂ :=
  open Classical in
  if h : ∃ c : ℂ, germOf S f = ((fun _ => c : S.C → ℂ) : CofGerm S) then fun _ => h.choose
  else (exists_nice S f).choose

private theorem niceRep_spec (f : Mero S) :
    S.Nice 0 (niceRep S f) ∧ (niceRep S f : CofGerm S) = germOf S f := by
  unfold niceRep
  split_ifs with h
  · exact ⟨⟨fun P => (Surf.HolAt.const _).merAt, fun P _ => Surf.HolAt.const _⟩, h.choose_spec.symm⟩
  · exact (exists_nice S f).choose_spec

private theorem niceRep_eventuallyEq {f : Mero S} {a : S.C → ℂ} (h : (a : CofGerm S) = germOf S f) :
    niceRep S f =ᶠ[cofinite] a :=
  Germ.coe_eq.mp ((niceRep_spec S f).2.trans h.symm)

private theorem niceRep_constHom (c : ℂ) : niceRep S (constHom S c) = fun _ => c := by
  have := infinite_points S
  have h : ∃ d : ℂ, germOf S (constHom S c) = ((fun _ => d : S.C → ℂ) : CofGerm S) := ⟨c, rfl⟩
  unfold niceRep
  split_ifs
  funext
  have e : ((h.choose : ℂ) : CofGerm S) = ((c : ℂ) : CofGerm S) := h.choose_spec.symm
  exact Germ.const_inj.mp e


private def divisor (f : Mero S) : S.C →₀ ℤ :=
  open Classical in
  if h : ∃ D, S.IsDiv 0 (niceRep S f) D then h.choose else 0

private theorem isDiv_eq {a : S.C → ℂ} {D E : S.C →₀ ℤ} (hD : S.IsDiv 0 a D) (hE : S.IsDiv 0 a E) :
    D = E :=
  Finsupp.ext fun P => WithTop.coe_injective ((hD.2 P).symm.trans (hE.2 P))

private theorem isDiv_divisor {f : Mero S} (hf : f ≠ 0) : S.IsDiv 0 (niceRep S f) (divisor S f) := by
  have hd : ∃ D, S.IsDiv 0 (niceRep S f) D := by
    rcases (niceRep_spec S f).1.1.zero_or_div with hz | h
    · refine absurd (germOf_injective S ?_) hf
      rw [← (niceRep_spec S f).2, germOf_zero, Germ.coe_eq.mpr hz]
      rfl
    · exact h
  unfold divisor
  split_ifs
  exact hd.choose_spec

private theorem divisor_zero : divisor S 0 = 0 := by
  have := infinite_points S
  unfold divisor
  split_ifs with h
  · obtain ⟨D, hD⟩ := h
    have h0 : niceRep S 0 =ᶠ[cofinite] fun _ => 0 := niceRep_eventuallyEq S rfl
    obtain ⟨Q, hQ, hQ'⟩ := (hD.eventually_ne.and h0).exists
    exact absurd hQ' hQ
  · rfl

private theorem divisor_eq {f : Mero S} {a : S.C → ℂ} {D : S.C →₀ ℤ} (ha : (a : CofGerm S) = germOf S f)
    (hD : S.IsDiv 0 a D) : divisor S f = D := by
  have := infinite_points S
  have hf : f ≠ 0 := by
    rintro rfl
    have h0 : a =ᶠ[cofinite] fun _ => 0 := Germ.coe_eq.mp ha
    obtain ⟨Q, hQ, hQ'⟩ := (hD.eventually_ne.and h0).exists
    exact hQ hQ'
  exact isDiv_eq S ((isDiv_divisor S hf).congr (niceRep_eventuallyEq S ha)) hD

private theorem ord_niceRep {f : Mero S} (hf : f ≠ 0) (P : S.C) :
    S.ord 0 (niceRep S f) P = (divisor S f P : ℤ) :=
  (isDiv_divisor S hf).2 P

private theorem ord_congr_germ {a b : S.C → ℂ} (h : (a : CofGerm S) = (b : CofGerm S)) (P : S.C) :
    S.ord 0 a P = S.ord 0 b P :=
  Surf.ord_congr ((Germ.coe_eq.mp h).filter_mono (nhdsNE_le_cofinite P))

private def places [IntegrationByPartsLemmas] : Places (Mero S) S.C where
  dv := divisor S
  mul f g hf hg := by
    refine divisor_eq S (a := fun Q => niceRep S f Q * niceRep S g Q) ?_ ?_
    · rw [germOf_mul, ← (niceRep_spec S f).2, ← (niceRep_spec S g).2]; rfl
    · simpa using (isDiv_divisor S hf).mul (isDiv_divisor S hg)
  add f g P hf hg hfg := by
    have h := Surf.min_le_ord_add ((niceRep_spec S f).1.1 P) ((niceRep_spec S g).1.1 P)
    have e : S.ord 0 (fun Q => niceRep S f Q + niceRep S g Q) P = S.ord 0 (niceRep S (f + g)) P := by
      refine ord_congr_germ S ?_ P
      rw [(niceRep_spec S (f + g)).2, germOf_add, ← (niceRep_spec S f).2, ← (niceRep_spec S g).2]
      rfl
    rw [e, ord_niceRep S hf, ord_niceRep S hg, ord_niceRep S hfg, ← WithTop.coe_min] at h
    exact WithTop.coe_le_coe.mp h
  const r := by
    change divisor S (constHom S r) = 0
    by_cases hr : r = 0
    · rw [hr, map_zero, divisor_zero]
    · refine divisor_eq S (a := fun _ => r) rfl ⟨fun P => Surf.IsMeromorphicTensorAt.const r, fun P => ?_⟩
      have h1 := (Surf.HolAt.const (P := P) r).ord_nonneg
      have h2 : ¬ 0 < S.ord 0 (fun _ => r) P := fun h => hr ((Surf.HolAt.const r).ord_pos_iff.mp h)
      simpa using le_antisymm (not_lt.mp h2) h1
  val f P h0 := by
    by_cases hf : f = 0
    · exact ⟨0, Or.inl (by rw [hf, map_zero])⟩
    have hP : S.HolAt 0 (niceRep S f) P :=
      (niceRep_spec S f).1.2 P (by rw [ord_niceRep S hf, h0]; exact le_rfl)
    refine ⟨niceRep S f P, ?_⟩
    change f = constHom S _ ∨ 0 < divisor S (f - constHom S _) P
    by_cases hz : f - constHom S (niceRep S f P) = 0
    · exact Or.inl (sub_eq_zero.mp hz)
    refine Or.inr ?_
    have hh : S.HolAt 0 (fun Q => niceRep S f Q - niceRep S f P) P := hP.sub (Surf.HolAt.const _)
    have hpos := hh.ord_pos_iff.mpr (sub_self _)
    have e : S.ord 0 (fun Q => niceRep S f Q - niceRep S f P) P =
        S.ord 0 (niceRep S (f - constHom S (niceRep S f P))) P := by
      refine ord_congr_germ S ?_ P
      rw [(niceRep_spec S _).2, germOf_sub, ← (niceRep_spec S f).2, germOf_constHom]
      rfl
    rw [e, ord_niceRep S hz] at hpos
    exact_mod_cast hpos
  deg f := by
    by_cases hf : f = 0
    · rw [hf, divisor_zero, map_zero]
    · exact (isDiv_divisor S hf).degree_zero

private def meromorphicFunctionField [IntegrationByPartsLemmas] : S.MeromorphicFunctionField₃ where
  F := Mero S
  V := places S
  r := niceRep S
  nice f := (niceRep_spec S f).1
  div f hf := isDiv_divisor S hf
  add f g := niceRep_eventuallyEq S (by
    rw [germOf_add, ← (niceRep_spec S f).2, ← (niceRep_spec S g).2]; rfl)
  mul f g := niceRep_eventuallyEq S (by
    rw [germOf_mul, ← (niceRep_spec S f).2, ← (niceRep_spec S g).2]; rfl)
  const a := niceRep_constHom S a
  onto a ha := ⟨⟨(a : CofGerm S), a, ha, rfl⟩, niceRep_eventuallyEq S rfl⟩

end MeromorphicFieldConstruction

theorem functionFieldExistenceLemmas_holds : FunctionFieldExistenceLemmasOf := fun {_} => ⟨fun S => ⟨MeromorphicFieldConstruction.meromorphicFunctionField S⟩⟩

end AbcNumberFields.Torelli
