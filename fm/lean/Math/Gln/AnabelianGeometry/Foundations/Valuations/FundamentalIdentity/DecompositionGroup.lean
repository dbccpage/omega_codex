import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.FrobeniusDensity

noncomputable section

namespace PadicSections.G.DecompositionInertiaConj

open HE PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory PadicSections.G.FrobeniusCongruenceExponent PadicSections.G.InertiaSubgroupAtPlace PadicSections.G.ValuationActionOrbits

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] [CharP (Cl K) p]

theorem stab_inv {g : GK K} {s : ClosureValuationSubring K} (hg : ∀ a, g a ∈ s ↔ a ∈ s) : ∀ a, g⁻¹ a ∈ s ↔ a ∈ s :=
  fun a => by rw [← hg (g⁻¹ a), AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

omit [Fact p.Prime] [CharP K p] [CharP (Cl K) p] in
def DecompositionSubgroupIn₂ (X : Subgroup (GK K)) (s : ClosureValuationSubring K) : Subgroup (GK K) where
  carrier := {g | g ∈ X ∧ ∀ a, g a ∈ s ↔ a ∈ s}
  mul_mem' {a b} ha hb := ⟨X.mul_mem ha.1 hb.1, fun x => by rw [AlgEquiv.mul_apply, ha.2, hb.2]⟩
  one_mem' := ⟨X.one_mem, fun x => by simp⟩
  inv_mem' {a} ha := ⟨X.inv_mem ha.1, stab_inv ha.2⟩

omit [Fact p.Prime] [CharP K p] [CharP (Cl K) p] in
def InertiaSubgroupIn₂ (X : Subgroup (GK K)) (s : ClosureValuationSubring K) : Subgroup (GK K) := X ⊓ InertiaGroupAt s

include p in
theorem is_le (X : Subgroup (GK K)) (s : ClosureValuationSubring K) : InertiaSubgroupIn₂ X s ≤ DecompositionSubgroupIn₂ X s := fun g hg =>
  ⟨hg.1, ((mem_inertia_iff_inertAt (p := p) s g).1 hg.2).1⟩

theorem conj_inert {g i : GK K} {s : ClosureValuationSubring K} (hg : ∀ a, g a ∈ s ↔ a ∈ s) (hi : InertAt i s) :
    InertAt (g * i * g⁻¹) s := by
  refine ⟨fun a => by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg, hi.1, stab_inv hg], fun a ha => ?_⟩
  have hb : g⁻¹ a ∈ s := (stab_inv hg a).2 ha
  have e : (g * i * g⁻¹) a - a = g (i (g⁻¹ a) - g⁻¹ a) := by
    rw [map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  rw [e, lt_map hg]
  exact hi.2 _ hb

theorem index_mul_frobeniusDegree (X N : Subgroup (GK K)) (hX : IsOpenGaloisSubgroup₂ X) (hN : IsOpenGaloisSubgroup₂ N) [hNn : N.Normal] (hNX : N ≤ X)
    (s : ClosureValuationSubring K) [Finite (IsLocalRing.ResidueField (below s))] :
    ((InertiaSubgroupIn₂ X s ⊔ DecompositionSubgroupIn₂ N s).subgroupOf (DecompositionSubgroupIn₂ X s)).index * dg p X s = dg p N s := by
  classical
  have hexX := ex_fr (p := p) X hX s
  have hexN := ex_fr (p := p) N hN s
  obtain ⟨hd1, hfX, hfF⟩ := frobeniusDegree_spec X s hexX
  obtain ⟨hn1, hfnN, hfnF⟩ := frobeniusDegree_spec N s hexN
  set d := dg p X s
  set dn := dg p N s
  set f := fr p X s
  set fn := fr p N s
  obtain ⟨hdvd, hin⟩ := div_clause X s hexX fn (hNX hfnN) dn hfnF
  set e := dn / d
  have hde : d * e = dn := Nat.mul_div_cancel' hdvd
  have he0 : 0 < e := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hde; omega)
  set D := DecompositionSubgroupIn₂ X s
  have hfD : f ∈ D := ⟨hfX, hfF.2.1⟩
  have hND : DecompositionSubgroupIn₂ N s ≤ D := fun n hn => ⟨hNX hn.1, hn.2⟩
  let I' := (InertiaSubgroupIn₂ X s).subgroupOf D
  let Dn' := (DecompositionSubgroupIn₂ N s).subgroupOf D
  haveI hI'n : I'.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    refine ⟨X.mul_mem (X.mul_mem g.2.1 hn.1) (X.inv_mem g.2.1), ?_⟩
    exact (mem_inertia_iff_inertAt (p := p) s _).2 (conj_inert g.2.2 ((mem_inertia_iff_inertAt (p := p) s _).1 hn.2))⟩
  haveI hDn'n : Dn'.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    refine ⟨hNn.conj_mem _ hn.1 _, ?_⟩
    exact ((DecompositionSubgroupIn₂ X s).mul_mem ((DecompositionSubgroupIn₂ X s).mul_mem g.2 (hND hn)) ((DecompositionSubgroupIn₂ X s).inv_mem g.2)).2⟩
  have hM : (InertiaSubgroupIn₂ X s ⊔ DecompositionSubgroupIn₂ N s).subgroupOf D = I' ⊔ Dn' := Subgroup.subgroupOf_sup (is_le (p := p) X s) hND
  rw [hM]
  set M := I' ⊔ Dn'
  have hmI : ∀ g : D, (g : GK K) ∈ InertiaSubgroupIn₂ X s → g ∈ M := fun g hg =>
    Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.2 hg)
  have hmN : ∀ g : D, (g : GK K) ∈ DecompositionSubgroupIn₂ N s → g ∈ M := fun g hg =>
    Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.2 hg)
  let fD : D := ⟨f, hfD⟩
  let fbar : D ⧸ M := QuotientGroup.mk fD
  have hiX : fn * (f ^ e)⁻¹ ∈ InertiaSubgroupIn₂ X s :=
    ⟨X.mul_mem (hNX hfnN) (X.inv_mem (X.pow_mem hfX e)), (mem_inertia_iff_inertAt (p := p) s _).2 hin⟩
  have hnD : fn ∈ DecompositionSubgroupIn₂ N s := ⟨hfnN, hfnF.2.1⟩
  have h1 : fbar ^ e = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have : fD ^ e = (⟨fn * (f ^ e)⁻¹, is_le (p := p) X s hiX⟩ : D)⁻¹ * ⟨fn, hND hnD⟩ :=
      Subtype.ext (by simp [fD])
    rw [this]
    exact M.mul_mem (M.inv_mem (hmI _ hiX)) (hmN _ hnD)
  have h2 : ∀ k, k < e → 0 < k → fbar ^ k ≠ 1 := by
    intro k hk hk0 h
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
    have h' : (fD ^ k : D) ∈ (M : Set D) := h
    rw [Subgroup.mul_normal] at h'
    obtain ⟨i, hi, n, hn, hin'⟩ := Set.mem_mul.1 h'
    have hi' := (mem_inertia_iff_inertAt (p := p) s _).1 (Subgroup.mem_subgroupOf.1 hi).2
    have hn' := Subgroup.mem_subgroupOf.1 hn
    have e1 : (n : GK K) = (i : GK K)⁻¹ * f ^ k := by
      have := congrArg Subtype.val hin'
      simp only [Subgroup.coe_mul, SubgroupClass.coe_pow] at this
      rw [← this]; group
    have hc : IsFrobeniusCongruence p (n : GK K) s (d * k) := by
      rw [e1]
      have := cg_mul (cg_div (cg_one (p := p) s) (cg_zero_iff.2 hi') le_rfl) (cg_pow (cg_of_fr hfF) k)
      simpa using this
    have h4 := frobeniusDegree_le N s hn'.1 (fr_of_cg hc (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))))
    have h5 : d * k < d * e := Nat.mul_lt_mul_of_pos_left hk (by omega)
    omega
  have hord : orderOf fbar = e := (orderOf_eq_iff he0).2 ⟨h1, fun m hm hm0 => h2 m hm hm0⟩
  have h3 : ∀ q : D ⧸ M, q ∈ Subgroup.zpowers fbar := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨j, u, hu, hus, hcg⟩ := PadicSections.G.FrobeniusDensity.dens (p := p) s N hN (g : GK K) g.2.2
    have huD : u ∈ DecompositionSubgroupIn₂ N s := ⟨hu, hus⟩
    have hyX : u⁻¹ * (g : GK K) ∈ X := X.mul_mem (X.inv_mem (hNX hu)) g.2.1
    by_cases hj : j = 0
    · subst hj
      have hyI : u⁻¹ * (g : GK K) ∈ InertiaSubgroupIn₂ X s := ⟨hyX, (mem_inertia_iff_inertAt (p := p) s _).2 (cg_zero_iff.1 hcg)⟩
      have hgM : g ∈ M := by
        have e2 : g = (⟨u, hND huD⟩ : D) * ⟨u⁻¹ * g, is_le (p := p) X s hyI⟩ := Subtype.ext (by simp)
        rw [e2]; exact M.mul_mem (hmN _ huD) (hmI _ hyI)
      refine Subgroup.mem_zpowers_iff.2 ⟨0, ?_⟩
      rw [zpow_zero, eq_comm, QuotientGroup.eq_one_iff]; exact hgM
    · obtain ⟨-, hiy⟩ := div_clause X s hexX _ hyX j (fr_of_cg hcg (Nat.one_le_iff_ne_zero.2 hj))
      set m := j / d
      have hiI : u⁻¹ * (g : GK K) * (f ^ m)⁻¹ ∈ InertiaSubgroupIn₂ X s :=
        ⟨X.mul_mem hyX (X.inv_mem (X.pow_mem hfX m)), (mem_inertia_iff_inertAt (p := p) s _).2 hiy⟩
      have e2 : g = (⟨u, hND huD⟩ : D) * ⟨_, is_le (p := p) X s hiI⟩ * fD ^ m :=
        Subtype.ext (by simp [fD, mul_assoc])
      refine Subgroup.mem_zpowers_iff.2 ⟨m, ?_⟩
      rw [zpow_natCast, e2, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).2 (hmN _ huD), (QuotientGroup.eq_one_iff _).2 (hmI _ hiI),
        one_mul, one_mul, QuotientGroup.mk_pow]
  have hcard := orderOf_eq_card_of_forall_mem_zpowers h3
  rw [Subgroup.index, ← hcard, hord, mul_comm, hde]

end PadicSections.G.DecompositionInertiaConj
