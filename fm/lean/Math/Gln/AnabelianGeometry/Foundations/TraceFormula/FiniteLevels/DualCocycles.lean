import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.PrimaryModuleCocycles
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.AdicFiltration

noncomputable section

namespace PadicSections
namespace G
namespace DualCocycleUniqueness

open PadicSections.B PadicSections.G.CurveTraceFormula PadicSections.G.AdicTorsionModuleReduction

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  [hl : Fact l.Prime] {S : Set (HPlace k L)} {O : Type} [CommRing O] [Algebra ℤ_[l] O]
  [Module.Finite ℤ_[l] O] {R : Type} [AddCommGroup R] [Module O R] [Module.Free O R]
  [Module.Finite O R]

theorem finN (n : ℕ) : Finite (Module.Dual O R ⧸ DualPowerMultiple O R l n) := by
  let P' : Submodule ℤ_[l] (Module.Dual O R) := (DualPowerMultiple O R l n).restrictScalars ℤ_[l]
  have hs := Submodule.Quotient.mk_surjective P'
  have h' : Finite (Module.Dual O R ⧸ P') := by
    apply finite_of_pow (l := l) n
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.restrictScalars_mem, smul_cast (O := O), memSpan]
    exact ⟨y, rfl⟩
  refine Finite.of_surjective (fun q : Module.Dual O R ⧸ P' =>
    (Submodule.Quotient.mk (Function.surjInv hs q) : Module.Dual O R ⧸ DualPowerMultiple O R l n)) ?_
  intro t
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  refine ⟨Submodule.Quotient.mk a, ?_⟩
  have h2 := Function.surjInv_eq hs (Submodule.Quotient.mk a)
  rw [Submodule.Quotient.eq] at h2
  show Submodule.Quotient.mk _ = _
  rw [Submodule.Quotient.eq]
  exact h2

omit hl [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [Module.Free O R] [Module.Finite O R] in
theorem torsion_pow_smul_dual_quotient_eq_zero (n : ℕ) (q : Module.Dual O R ⧸ DualPowerMultiple O R l n) : l ^ n • q = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Nat.cast_smul_eq_nsmul O, Nat.cast_pow, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, memSpan]
  exact ⟨y, rfl⟩

omit hl [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [Module.Finite O R] in
theorem dualModPowerRep_eq_one (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (n : ℕ) (u : towerGaloisGroup₂ k L A l S)
    (hu : ∀ v, ρ u⁻¹ v - v ∈ (Ideal.span {(l : O) ^ n}) • (⊤ : Submodule O R)) :
    dualModPowerRep ρ n u = 1 := by
  apply Submodule.linearMap_qext
  ext y
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, dualModPowerRep_mk,
    Module.End.one_apply]
  exact (Submodule.Quotient.eq _).mpr (dual_mod ρ n u hu y)

omit [hl : Fact l.Prime] [Module.Finite ℤ_[l] O] [Module.Free O R] [Module.Finite O R] in
theorem Pn_antitone {m n : ℕ} (h : m ≤ n) : DualPowerMultiple O R l n ≤ DualPowerMultiple O R l m := by
  intro a ha
  obtain ⟨y, rfl⟩ := (memSpan _ _).mp ha
  rw [memSpan]
  refine ⟨(l : O) ^ (n - m) • y, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

omit [hl : Fact l.Prime] [Module.Finite ℤ_[l] O] [Module.Free O R] [Module.Finite O R] in
theorem factor_mk_dual {m n : ℕ} (h : m ≤ n) (a : Module.Dual O R) :
    Submodule.factor (Pn_antitone (O := O) (R := R) (l := l) h)
      (Submodule.Quotient.mk a : Module.Dual O R ⧸ DualPowerMultiple O R l n) = Submodule.Quotient.mk a :=
  Submodule.factor_mk _ _

omit [hl : Fact l.Prime] [Module.Finite ℤ_[l] O] [Module.Free O R] [Module.Finite O R] in
theorem factor_rep (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) {m n : ℕ} (h : m ≤ n)
    (g : towerGaloisGroup₂ k L A l S) (q : Module.Dual O R ⧸ DualPowerMultiple O R l n) :
    Submodule.factor (Pn_antitone (O := O) (R := R) (l := l) h) (dualModPowerRep ρ n g q) =
      dualModPowerRep ρ m g (Submodule.factor (Pn_antitone (O := O) (R := R) (l := l) h) q) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [dualModPowerRep_mk, factor_mk_dual h, factor_mk_dual h, dualModPowerRep_mk]

theorem levelN (hProL : PadicSections.G.CgProL l (towerGaloisGroup₂ k L A l S)) {d : ℕ} {x : Fin d → towerGaloisGroup₂ k L A l S}
    (hx : PadicSections.G.CgFreeOn l x) (ρ : Representation O (towerGaloisGroup₂ k L A l S) R)
    (hU : ∀ c : ℕ, ∃ U : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (U : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ U, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O R))
    (n : ℕ) (v : Fin d → Module.Dual O R) :
    ∃ y : towerGaloisGroup₂ k L A l S → Module.Dual O R ⧸ DualPowerMultiple O R l n,
      (∀ g h, y (g * h) = y g + dualModPowerRep ρ n g (y h)) ∧
      (∃ V : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (V : Set (towerGaloisGroup₂ k L A l S)) ∧ ∀ u ∈ V, y u = 0) ∧
      ∀ i, y (x i) = Submodule.Quotient.mk (v i) := by
  obtain ⟨U, hUo, hUρ⟩ := hU n
  have := finN (l := l) (O := O) (R := R) n
  exact CocyclesIntoPrimaryModule.exist hl.out hProL hx (fun q => ⟨n, torsion_pow_smul_dual_quotient_eq_zero n q⟩) (dualModPowerRep ρ n) U hUo
    (fun u hu => dualModPowerRep_eq_one ρ n u (hUρ u⁻¹ (U.inv_mem hu))) _

omit [Module.Finite ℤ_[l] O] [Module.Free O R] [Module.Finite O R] in
theorem mem_Pn_of_mem_maximalIdeal_pow_smul (n : ℕ) (a : Module.Dual O R)
    (h : a ∈ (IsLocalRing.maximalIdeal ℤ_[l]) ^ n • (⊤ : Submodule ℤ_[l] (Module.Dual O R))) :
    a ∈ DualPowerMultiple O R l n := by
  obtain ⟨y, hy⟩ := (memPow n a).mp h
  rw [memSpan]
  exact ⟨y, by rw [hy, smul_cast (O := O)]⟩

omit [Module.Finite ℤ_[l] O] [Module.Free O R] [Module.Finite O R] in
theorem mem_maximalIdeal_pow_smul_top_of_mem_dualPowerMultiple (n : ℕ) (a : Module.Dual O R) (h : a ∈ DualPowerMultiple O R l n) :
    a ∈ (IsLocalRing.maximalIdeal ℤ_[l]) ^ n • (⊤ : Submodule ℤ_[l] (Module.Dual O R)) := by
  obtain ⟨y, hy⟩ := (memSpan _ _).mp h
  rw [memPow]
  exact ⟨y, by rw [hy, smul_cast (O := O)]⟩

theorem lift (hProL : PadicSections.G.CgProL l (towerGaloisGroup₂ k L A l S)) {d : ℕ} {x : Fin d → towerGaloisGroup₂ k L A l S}
    (hx : PadicSections.G.CgFreeOn l x) (ρ : Representation O (towerGaloisGroup₂ k L A l S) R)
    (hU : ∀ c : ℕ, ∃ U : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (U : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ U, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O R))
    (v : Fin d → Module.Dual O R) : ∃ z ∈ Z1 ρ, ∀ i, z (x i) = v i := by
  classical
  choose y hy hV hyx using fun n => levelN hProL hx ρ hU n v
  choose V hVo hVz using hV
  have hcomp : ∀ m n (h : m ≤ n) g,
      Submodule.factor (Pn_antitone (O := O) (R := R) (l := l) h) (y n g) = y m g := by
    intro m n h g
    have := CocyclesIntoPrimaryModule.uniq (dualModPowerRep ρ m) x hx.1
      (fun g => Submodule.factor (Pn_antitone (O := O) (R := R) (l := l) h) (y n g)) (y m)
      (fun g g' => by simp only [hy n g g', map_add, factor_rep ρ h])
      (hy m) (V n ⊓ V m) ((hVo n).inter (hVo m))
      (fun u hu => by simp only [hVz n u hu.1, hVz m u hu.2, map_zero])
      (fun i => by rw [hyx n i, hyx m i, factor_mk_dual h])
    exact congrFun this g
  choose f hf using fun n g => Submodule.Quotient.mk_surjective (DualPowerMultiple O R l n) (y n g)
  have hpre : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[l]) (Module.Dual O R) :=
    isPrecomplete_of_finite₂ _ _
  have hc : ∀ g m n, m ≤ n → f m g ≡ f n g [SMOD (IsLocalRing.maximalIdeal ℤ_[l]) ^ m •
      (⊤ : Submodule ℤ_[l] (Module.Dual O R))] := by
    intro g m n h
    rw [SModEq.sub_mem]
    apply mem_maximalIdeal_pow_smul_top_of_mem_dualPowerMultiple
    rw [← Submodule.Quotient.eq, hf m g, ← hcomp m n h g, ← hf n g, factor_mk_dual h]
  choose Lz hL using fun g => IsPrecomplete.prec hpre (f := fun n => f n g)
    (fun {m n} h => hc g m n h)
  have hz : ∀ n g, (Submodule.Quotient.mk (Lz g) : Module.Dual O R ⧸ DualPowerMultiple O R l n) = y n g := by
    intro n g
    rw [← hf n g, eq_comm, Submodule.Quotient.eq]
    have := (SModEq.sub_mem).mp (hL g n)
    exact mem_Pn_of_mem_maximalIdeal_pow_smul n _ this
  refine ⟨Lz, ⟨?_, ?_⟩, ?_⟩
  · intro g g'
    rw [← sub_eq_zero]
    apply eq_zero_O (O := O) (l := l)
    intro n
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add]
    have e : (Submodule.Quotient.mk (dualRep ρ g (Lz g')) : Module.Dual O R ⧸ DualPowerMultiple O R l n) =
        dualModPowerRep ρ n g (Submodule.Quotient.mk (Lz g')) := (dualModPowerRep_mk ρ n g _).symm
    rw [e, hz, hz, hz, hy n g g', sub_self]
  · intro c
    refine ⟨V c, hVo c, fun u hu => ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero (DualPowerMultiple O R l c), hz c u, hVz c u hu]
  · intro i
    rw [← sub_eq_zero]
    apply eq_zero_O (O := O) (l := l)
    intro n
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hz n, hyx n i, sub_self]

theorem cocycle_eq_zero_of_generators₂ {d : ℕ} {x : Fin d → towerGaloisGroup₂ k L A l S}
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup (towerGaloisGroup₂ k L A l S)) :
      Set (towerGaloisGroup₂ k L A l S)))
    (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (z : towerGaloisGroup₂ k L A l S → Module.Dual O R)
    (hz : z ∈ Z1 ρ) (h0 : ∀ i, z (x i) = 0) : z = 0 := by
  obtain ⟨hc, hcont⟩ := hz
  funext g
  apply eq_zero_O (O := O) (l := l)
  intro n
  obtain ⟨U, hUo, hUz⟩ := hcont n
  have := CocyclesIntoPrimaryModule.uniq (dualModPowerRep ρ n) x hx
    (fun g => (Submodule.Quotient.mk (z g) : Module.Dual O R ⧸ DualPowerMultiple O R l n)) (fun _ => 0)
    (fun g g' => by rw [hc g g', Submodule.Quotient.mk_add, dualModPowerRep_mk])
    (fun g g' => by rw [map_zero, add_zero])
    U hUo (fun u hu => (Submodule.Quotient.mk_eq_zero _).mpr (hUz u hu))
    (fun i => by rw [h0 i, Submodule.Quotient.mk_zero])
  exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun this g)

end DualCocycleUniqueness
end G
end PadicSections
