import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.Polydisc
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Defs
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory Filter Function
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Mod.Point V 𝔏 ι) {Q : Finset D.Probe} {T : SliceModulus D}
  (s : (G.Can.BundledLayer.K D.toR).Splits Q)

variable {n : ℕ} {γ : Cl D.K.toSubgroup T.S →ₜ* Multiplicative (Fin n → ℤ_[p])}

theorem IsMax.full (m : IsMax Q γ) : (site P T s).Full fun g => (γ (cl D.K T.S g)).toAdd := by
  have K : P.sys.K = D.K := P.K_eq
  have fr (q : Q) : q.1.w.IsFrob D.K.toSubgroup q.1.φ := by
    have : q.1.w.IsFrob P.sys.K.toSubgroup q.1.φ := ((site P T s).deep q).isFrob
    rwa [K] at this
  have eP : (site P T s).P = ⋃ q : Q, q.1.w.prime D.K.toSubgroup := congrArg (fun L : LimitField p => ⋃ q : Q, q.1.w.prime L.toSubgroup) K
  let f := γ.comp (toCl D.K.toSubgroup T.S)
  constructor <;> simp only [eP, P.K_eq]
  · refine ⟨fun a ha b hb => by rw [cl_mul ha hb, map_mul]; rfl, continuousOn_iff_continuous_restrict.2
      ((continuous_toAdd.comp (map_continuous f)).congr fun g => congrArg (γ · |>.toAdd) (cl_coe g).symm), fun w n g h _ => ?_⟩
    rw [cl_eq_one_of_mem_I n h, map_one]; rfl
  · intro w hw g d k
    obtain ⟨q, a, ha, rfl⟩ := Set.mem_iUnion.1 hw
    have n : a • q.1.w ∉ T.S := fun h => (site P T s).notMem q (by simpa using T.lv.level.stable _ (inv_mem ha) _ h)
    have fr := (fr q).smul ha
    have mem {x} (k : x ∈ D.K.toSubgroup) : x ∈ f.toMonoidHom.ker.map D.K.toSubgroup.subtype ↔ γ (cl D.K T.S x) = 1 := by
      rw [cl_of_mem k]; exact Subgroup.mem_map_iff_mem D.K.toSubgroup.subtype_injective (x := ⟨x, k⟩)
    exact (mem k).1 (fr.D_le ((isClosed_singleton.preimage (map_continuous f)).isCompact.image continuous_subtype_val).isClosed
      (fun x h => (mem h.2).2 (by rw [cl_eq_one_of_mem_I n h.1, map_one])) ((mem fr.1).2 (by rw [System.cl_conj ha, m.one _ q.2])) ⟨d, k⟩)
  · rintro _ ⟨κ, _, y, θ, h, t, rfl⟩
    obtain ⟨π, e⟩ := Mod.exists_cl_hom h
    let c (i : κ) : Multiplicative (κ → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
      ⟨(Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i).toMultiplicative, continuous_apply (A := fun _ => ℤ_[p]) i⟩
    choose l hl using fun i => m.max ((c i).comp π) fun q hq => by
      have fr := fr ⟨q, hq⟩
      rw [cl_of_mem fr.1, ContinuousMonoidHom.comp_toFun, ← e, t _ (Set.mem_iUnion.2 ⟨⟨q, hq⟩, Place.mem_prime_self ..⟩) _ fr.mem_D fr.1]; rfl
    exact ⟨θ.comp ⟨.mk' (fun x => .ofAdd fun i => (l i x).toAdd) fun a b => funext fun i => map_mul (l i) a b,
      continuous_ofAdd.comp (continuous_pi fun i => continuous_toAdd.comp (map_continuous (l i)))⟩,
      fun g k => congrArg θ (.trans (funext fun i => congr($(hl i) $(cl_of_mem (S := T.S) k))) (e ⟨g, k⟩).symm)⟩

end ArtinSoluble.L.Purity₂.Tr
