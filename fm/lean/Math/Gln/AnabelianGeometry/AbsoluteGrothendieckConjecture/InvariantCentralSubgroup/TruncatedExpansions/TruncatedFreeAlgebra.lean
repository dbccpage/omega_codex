import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.WeightedFreeAlgebra

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (l : ℕ) [Fact l.Prime] {Y : Type} (wt : Y → ℕ) (n : ℕ)

abbrev truncatedAlgebraEnd : Type := Module.End (ZMod l) (T l Y ⧸ J l wt n)

theorem truncatedAlgebraEnd_ext {f g : truncatedAlgebraEnd l wt n}
    (h : ∀ t : T l Y, f (Submodule.Quotient.mk t) = g (Submodule.Quotient.mk t)) : f = g :=
  LinearMap.ext fun q => by
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact h t

def truncatedMulLeft (u : T l Y) : truncatedAlgebraEnd l wt n :=
  (J l wt n).mapQ (J l wt n) (LinearMap.mulLeft (ZMod l) u)
    fun _ ht => orderFiltration_mul_mem_left l wt u ht

theorem truncatedMulLeft_mk (u t : T l Y) :
    truncatedMulLeft l wt n u (Submodule.Quotient.mk t) = Submodule.Quotient.mk (u * t) := rfl

def truncatedMulLeftAlgHom : T l Y →ₐ[ZMod l] truncatedAlgebraEnd l wt n where
  toFun := truncatedMulLeft l wt n
  map_one' := truncatedAlgebraEnd_ext l wt n fun t => by rw [truncatedMulLeft_mk, one_mul]; rfl
  map_mul' := fun a b => truncatedAlgebraEnd_ext l wt n fun t => by
    rw [Module.End.mul_apply, truncatedMulLeft_mk, truncatedMulLeft_mk, truncatedMulLeft_mk, mul_assoc]
  map_zero' := truncatedAlgebraEnd_ext l wt n fun t => by rw [truncatedMulLeft_mk, zero_mul]; rfl
  map_add' := fun a b => truncatedAlgebraEnd_ext l wt n fun t => by
    rw [LinearMap.add_apply, truncatedMulLeft_mk, truncatedMulLeft_mk, truncatedMulLeft_mk, add_mul]; rfl
  commutes' := fun r => truncatedAlgebraEnd_ext l wt n fun t => by
    rw [truncatedMulLeft_mk, ← Algebra.smul_def, Module.algebraMap_end_apply]; rfl

theorem truncatedMulLeftAlgHom_mk (u t : T l Y) :
    truncatedMulLeftAlgHom l wt n u (Submodule.Quotient.mk t) = Submodule.Quotient.mk (u * t) := rfl

def orderRaisingOperators (k : ℕ) : Submodule (ZMod l) (truncatedAlgebraEnd l wt n) where
  carrier := {s : truncatedAlgebraEnd l wt n | ∀ j : ℕ, ∀ t ∈ J l wt j,
    s (Submodule.Quotient.mk t) ∈ (J l wt (j + k)).map (J l wt n).mkQ}
  zero_mem' := fun _ _ _ => zero_mem _
  add_mem' := fun ha hb j t ht => add_mem (ha j t ht) (hb j t ht)
  smul_mem' := fun c _ ha j t ht => Submodule.smul_mem _ c (ha j t ht)

theorem filt_orderRaisingOperators : Filt l (orderRaisingOperators l wt n) n := by
  refine ⟨fun j t ht => ⟨t, ht, rfl⟩, fun k s hs j t ht => ?_, fun a b s hs s' hs' j t ht => ?_, ?_⟩
  · exact Submodule.map_mono (orderFiltration_antitone₂ l wt (by omega)) (hs j t ht)
  · obtain ⟨u, hu, e⟩ := hs' j t ht
    have h1 := hs (j + b) u hu
    have e1 : j + b + a = j + (a + b) := by omega
    rw [e1] at h1
    rw [Module.End.mul_apply, ← e]
    exact h1
  · refine eq_bot_iff.2 fun s hs => (Submodule.mem_bot _).2 (truncatedAlgebraEnd_ext l wt n fun t => ?_)
    obtain ⟨u, hu, e⟩ := hs 0 t (mem_orderFiltration_zero l wt t)
    rw [← e]
    rw [zero_add] at hu
    exact (Submodule.Quotient.mk_eq_zero _).2 hu

theorem exists_filtered_algebra_intertwining_endomorphism (hW : IsLocallyFinitePositiveWeight wt) (σ : T l Y →ₐ[ZMod l] T l Y)
    (hσ : ∀ k : ℕ, ∀ t ∈ J l wt k, σ t - t ∈ J l wt (k + 1)) :
    ∃ (S : Type) (_ : Ring S) (_ : Algebra (ZMod l) S) (_ : Finite S)
      (I : ℕ → Submodule (ZMod l) S) (L : T l Y →ₐ[ZMod l] S) (s : S), Filt l I n ∧
      (∀ t : T l Y, L t = 0 ↔ t ∈ J l wt n) ∧ (∀ k : ℕ, ∀ t ∈ J l wt k, L t ∈ I k) ∧
      s - 1 ∈ I 1 ∧ ∀ t : T l Y, s * L t = L (σ t) * s := by
  haveI := finite_quotient_orderFiltration l wt hW n
  have hs : J l wt n ≤ (J l wt n).comap σ.toLinearMap := fun t ht => by
    have h1 := add_mem (orderFiltration_antitone₂ l wt (Nat.le_succ n) (hσ n t ht)) ht
    rw [sub_add_cancel] at h1
    exact h1
  let s : truncatedAlgebraEnd l wt n := (J l wt n).mapQ (J l wt n) σ.toLinearMap hs
  have hs' : ∀ t : T l Y, s (Submodule.Quotient.mk t) = Submodule.Quotient.mk (σ t) :=
    fun _ => rfl
  refine ⟨truncatedAlgebraEnd l wt n, inferInstance, inferInstance,
    Finite.of_injective (fun f : truncatedAlgebraEnd l wt n => ⇑f) DFunLike.coe_injective, orderRaisingOperators l wt n,
    truncatedMulLeftAlgHom l wt n, s, filt_orderRaisingOperators l wt n, fun t => ⟨fun h => ?_, fun h => ?_⟩,
    fun k t ht j u hu => ?_, fun j t ht => ?_, fun t => truncatedAlgebraEnd_ext l wt n fun u => ?_⟩
  · have h1 := truncatedMulLeftAlgHom_mk l wt n t 1
    rw [h, mul_one] at h1
    exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm
  · refine truncatedAlgebraEnd_ext l wt n fun u => ?_
    rw [truncatedMulLeftAlgHom_mk]
    exact (Submodule.Quotient.mk_eq_zero _).2 (orderFiltration_mul_mem_right l wt h u)
  · refine ⟨t * u, ?_, rfl⟩
    rw [add_comm]
    exact mul_mem_orderFiltration₂ l wt ht hu
  · exact ⟨σ t - t, hσ j t ht, rfl⟩
  · rw [Module.End.mul_apply, Module.End.mul_apply, truncatedMulLeftAlgHom_mk, hs', hs', truncatedMulLeftAlgHom_mk, map_mul]

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
