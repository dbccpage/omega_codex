import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.BranchConstants
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Charts Function
open Rep (Chain Indep GModel LModel)
open ArtinSoluble.R.Red (marksK baseFieldRows)

namespace ResidualPrimitiveTensor
open Matrix
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {ι ρ k O : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Field k] [CommRing O] [IsLocalRing O]

theorem eq_vec {v} (pl : IsPluckerVector v) {M : Matrix (ι ⊕ ι) (ι ⊕ ρ) k} {N a} {l : k} (n : v a ≠ 0) (e : v a = l * AlternatingShuffle.vec M N a)
    (le : (LinearMap.ker N.mulVecLin).map M.mulVecLin ≤ space v) : v = l • AlternatingShuffle.vec M N := by
  obtain ⟨c, h⟩ := IsVec.eq_smul ⟨pl, fun z => n (congrFun z a)⟩ ⟨(AlternatingShuffle.vec_spec M N).1, fun z => n (by simp [e, z])⟩ ((AlternatingShuffle.vec_spec M N).2.trans le)
  rw [h, Pi.smul_apply, smul_eq_mul, ← mul_assoc, right_eq_mul₀ n] at e
  rw [h, smul_smul, e, one_smul]

theorem map_ker_le (g : O →+* k) {σ : Type} (c : σ → Chain K k (ZMod p)) {z : ρ → K.toSubgroup → ZMod p → O} {C : Submodule k (K.toSubgroup → ZMod p → k)} {Q : ι → Marked p} {ℓ}
    (m : ∀ j, (fun x => g ∘ z j x) ∈ C) : (LinearMap.ker (mat c fun j x => g ∘ z j x).mulVecLin).map ((mat (inertiaFrobeniusChains K Q ℓ) z).map g).mulVecLin ≤
      (C ⊓ ⨅ i, LinearMap.ker (Rep.Point.ev (c i))).map (Lines.sf K.toSubgroup Q fun i => g ∘ ℓ i) := by
  rintro _ ⟨x, h, rfl⟩
  have e (j a) : Lines.sf K.toSubgroup Q (fun i => g ∘ ℓ i) (fun x => g ∘ z j x) a = g (Lines.sf K.toSubgroup Q ℓ (z j) a) := by cases a <;> exact (g.map_dotProduct ..).symm
  refine ⟨∑ j, x j • fun w => g ∘ z j w, ⟨sum_mem fun j _ => C.smul_mem _ (m j), (Submodule.mem_iInf _).2 fun i => Eq.trans ?_ (congrFun h i)⟩, funext fun a => ?_⟩ <;>
    simp [mat, mulVec, dotProduct, mul_comm, ev_crd_eq_sf, e]

theorem tensor_volume {M : Matrix (ι ⊕ ι) (ι ⊕ ρ) O} {N : Matrix (Bool × ρ) (ι ⊕ ρ) O} (i : ∃ D : Matrix (ι ⊕ ρ) (ι ⊕ ι) O, D * M = 1)
    (s : ∃ E : Matrix (ι ⊕ ρ) (Bool × ρ) O, N * E = 1) (f : O →+* k) {c : Matrix (Bool × ρ) (Bool × ρ) k} (c1 : c.det = 1) {C : Matrix (Bool × ρ) (ι ⊕ ρ) k} (c2 : C = c * N.map f) :
    ∃ (X : _) (Ω : _ → O), Fits (Fintype.card ρ) X ∧ (∃ a, IsUnit (Ω a)) ∧ tensor (fun t => AlternatingShuffle.vec (M.map f) (C.submatrix (t, ·) id)) X = f ∘ Ω := by
  let σ : ρ ⊕ ρ ≃ Bool × ρ := (Equiv.sumComm ..).trans (Equiv.boolProdEquivSum ρ).symm
  obtain ⟨X, Ω, x, u, e⟩ := tensor_unit (N := N.submatrix σ id) i (s.elim fun E e => ⟨E.submatrix id σ, (congrArg (submatrix · σ σ) e).trans (submatrix_one_equiv σ)⟩) f
  have := AlternatingShuffle.tensor_mul (M.map f) (c.submatrix σ σ) ((N.submatrix σ id).map f) x
  rw [e, det_submatrix_equiv_self, c1, one_smul, ← submatrix_map, submatrix_mul_equiv, ← c2] at this
  exact ⟨X, Ω, x, u, (congrArg (tensor · X) (funext fun t => by cases t <;> rfl)).trans this⟩
end ResidualPrimitiveTensor

attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} [X.Principal] {B : D.Layer} {Q : Finset D.Probe} {M : SliceTheory.Meas X} {b : Bool}
  {κ A : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] {x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar κ} {y : D.Pt X.toSliceRing}

theorem prim_branch (hM : M.Layers) (G : Gal M b) (hx : IsGauss x) (a : Adm B x.T.S) (s : B.Sufficient y Q) {v : Pair Q κ}
    (pl : ∀ t, IsPluckerVector (v t)) (ne : ∀ t, ∃ J, v t (sel J) ≠ 0)
    (hv : ∀ t, space (v t) = sp X.toSliceRing Q x.T.S (LagrangianSigns.br κ B b) fun i => cyc G x (t, i))
    (eq : ∀ t J, eul (rep X.toSliceRing (LagrangianSigns.br κ B b)) (x.T.S \ pPlaces p) * v t (sel J) = (M.sys t b .K).lead (up x) (marksK Q) J) :
    Prim y (rK D.toR) v := by
  have u (r) (h : r ≠ 0) := SelmerSummand.gauss hx.inj r h
  obtain ⟨O, _, _, _, _, ⟨g⟩⟩ : ∃ (O : Type) (_ : CommRing O) (_ : Algebra (Iwasawa X.Λbar D.Γ) O), IsLocalization.AtPrime O y.asIdeal ∧ IsLocalRing O ∧
      Nonempty (O →ₐ[Iwasawa X.Λbar D.Γ] κ) := ⟨Localization.AtPrime y.asIdeal, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨_, IsLocalization.lift_eq fun r : y.asIdeal.primeCompl => u r fun e => r.2 (e ▸ zero_mem _)⟩⟩
  obtain ⟨z, h⟩ := ResidualPrimitiveTensor.exists_basis (ResidualPrimitiveTensor.lined b O s) (ResidualPrimitiveTensor.point b O s) (by simpa using D.K_le_E)
  have E : eul (ResidualPrimitiveTensor.BranchTwistedRep X b κ) (x.T.S \ pPlaces p) ≠ 0 := (ResidualPrimitiveTensor.eul_unit fun w m => ResidualPrimitiveTensor.det_unit (y := ⊥) b u (R.Setting.harmless_bot.2 (a.good w m))).ne_zero
  rw [ResidualPrimitiveTensor.rep_eq] at eq
  obtain ⟨l, w, l1, l2⟩ := ResidualPrimitiveTensor.lead_eq hx a G s h g hM fun t => (ne t).imp fun J n => (eq t J).symm.trans_ne (mul_ne_zero E n)
  obtain rfl : v = fun t => l t • ResidualPrimitiveTensor.pv z g.toRingHom fun i => cyc G x (t, i) := funext fun t => by
    obtain ⟨J, n⟩ := ne t
    refine ResidualPrimitiveTensor.eq_vec (pl t) n (mul_left_cancel₀ E ((eq t J).trans (l2 t J))) ?_
    rw [hv, sp, ResidualPrimitiveTensor.rep_eq, ← ResidualPrimitiveTensor.Vb_map_algHom b g, ← SelmerSummand.rows_map g.toRingHom]
    exact ResidualPrimitiveTensor.map_ker_le g.toRingHom _ fun j => MatRep.cocycles_mono (Set.union_subset_union_left _ a.level.2) (ResidualPrimitiveTensor.cocycle_map g (h.mem j))
  obtain ⟨N, c, sur, c1, c2⟩ := ResidualPrimitiveTensor.exists_volume hx a G s h g
  obtain ⟨Y, Ω, f, ⟨k, un⟩, e⟩ := ResidualPrimitiveTensor.tensor_volume h.inv sur g.toRingHom c1 c2
  have e (k) : tensor (fun t => l t • ResidualPrimitiveTensor.pv z g.toRingHom fun i => cyc G x (t, i)) Y k = g (w * Ω k) := by
    rw [tensor_smul, l1, map_mul]; exact congrArg (g w * ·) (congrFun e k)
  have fr (o : O) : ∃ d ∉ y.asIdeal, ∃ n, (IsUnit o → n ∉ y.asIdeal) ∧ algebraMap _ κ d * g o = algebraMap _ κ n := by
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj y.asIdeal.primeCompl o
    exact ⟨d, d.2, n, fun u => (IsLocalization.AtPrime.isUnit_to_map_iff O y.asIdeal n).1 (e ▸ u.mul (IsLocalization.map_units O d)),
      by rw [← g.commutes, ← g.commutes, mul_comm, ← map_mul, e]⟩
  refine ⟨Y, by simpa using f, fun k => ?_, k, ?_⟩ <;> rw [e] <;> obtain ⟨d, d1, n, n1, n2⟩ := fr (w * Ω k)
  exacts [⟨d, d1, n, n2⟩, ⟨d, d1, n, n1 (w.isUnit.mul un), n2⟩]

end ArtinSoluble.L.LagrangianBundles.Tr
