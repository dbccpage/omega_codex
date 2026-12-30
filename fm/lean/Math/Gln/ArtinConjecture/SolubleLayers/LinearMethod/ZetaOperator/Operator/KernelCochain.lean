import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartz
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Dual
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open Matrix Filter Topology
namespace ArtinSoluble.L.Op.ZetaOperatorConstruction
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {k J I R R' δ δ' : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} [Fintype J] [DecidableEq J]
  [CommRing R] [Algebra (Witt p) R] [CommRing R'] [Algebra (Witt p) R'] {𝔠 : Cut p} {A B : Matrix J J (Q2 p)} {μ ν : Pole p J → ℂ_[p]}
  {κ : List (FramedVertex k J) → ((J → k) → ℤ) → Pole p J → ℂ_[p]} {d : ℕ} {τ : List (FramedVertex k J)} {ϕ : (J → k) → R}

def toW (x : Z2 p) : Witt p := ⟨(x : PadicAlgCl p), Ker.W2_le_witt ⟨x, x.2, rfl⟩⟩

variable (𝔈 μ B) in
def wt (α : Pole p J) : Witt p := Function.invFun Subtype.val (M.pair μ (𝔈.pull B (.single α)))

theorem coe_wt (h : ∀ a, μ a ∈ Witt p) (hB : IsUnit B) (α) : wt 𝔈 B μ α = M.pair μ (𝔈.pull B (.single α)) :=
  Function.invFun_eq (α := Witt p) (f := Subtype.val)
    ⟨⟨_, tsum_mem (s := Witt p) isClosed_closure fun b => mul_mem (h b) (Set.mem_of_eq_of_mem (𝔈.coe_mat hB α b).symm (toW (𝔈.mat B α b)).2)⟩, rfl⟩

variable (Q) in
def wtHom (hB : IsUnit B) (α : Pole p J) : Ker.Dual Q J →+ Witt p := .mk' (fun L => wt 𝔈 B (Ker.Dual.val L) α) fun L L' => Subtype.ext <| by
  simp only [Subring.coe_add, coe_wt (Ker.Dual.mem _) hB]
  exact (Ker.Dual.ev _).map_add L L'

theorem hasSum_wt (h : ∀ a, μ a ∈ Witt p) (hA : IsUnit A) (hB : IsUnit B) (a) :
    HasSum (fun b => (wt 𝔈 B μ b * toW (𝔈.mat A a b) : ℂ_[p])) (wt 𝔈 (A * B) μ a) := by
  obtain ⟨L, e⟩ := Ker.exists_pair h
  simp only [coe_wt h hB, coe_wt h (hA.mul hB), toW, 𝔈.coe_mat hA, 𝔈.pull_mul hA hB, e]
  simpa [mul_comm] using ((𝔈.pull A (.single a)).hasSum_single.mapL (𝔈.pull B)).mapL L

variable (𝔈 𝔠 κ τ B ϕ) in
def ex (α : Pole p J) : R := extend 𝔠 (subs FramedVertex.U τ) (fun ψ => algebraMap _ R (wt 𝔈 B (κ τ ψ) α)) ϕ

theorem exists_rep {𝒰 : Set (Submodule k (J → k))} (h : Good 𝔠 𝒰 ϕ) :
    ∃ (n : ℕ) (ψ : Fin n → (J → k) → ℤ) (r : Fin n → R), (∀ i, Good 𝔠 𝒰 (ψ i)) ∧ ϕ = fun x => ∑ i, ψ i x * r i := by
  have := IsUnit.isUnit_iff_mulLeft_bijective.1 ((Ker.isUnit_witt fun d => 𝔠.coprime (d.trans 𝔠.dvd)).map (algebraMap _ R))
  simpa [funext_iff] using h.exists_sum (by simpa using this)

theorem ex_eq (h : Q.IsCochain 𝔠 d κ) (hB : IsUnit B) [Fintype I] {ψ : I → (J → k) → ℤ} (g : ∀ i, Good 𝔠 (subs FramedVertex.U τ) (ψ i)) (r : I → R) (α) :
    ex 𝔈 𝔠 B κ τ (fun x => ∑ i, ψ i x * r i) α = ∑ i, algebraMap _ R (wt 𝔈 B (κ τ (ψ i)) α) * r i :=
  extend_eq (fun φ ψ a b => by
    rw [h.add τ φ ψ a b, ← map_add]
    exact congrArg _ ((wtHom Q hB α).map_add (.mk _ (h.witt τ φ)) (.mk _ (h.witt τ ψ)))) g r

theorem ex_comb (h : Q.IsCochain 𝔠 d κ) (hB : IsUnit B) [Fintype I] {ϕ : I → (J → k) → R} (g : ∀ i, Good 𝔠 (subs FramedVertex.U τ) (ϕ i))
    (j : R →ₐ[Witt p] R') (c : I → R') (α) : ex 𝔈 𝔠 B κ τ (fun x => ∑ i, c i * j (ϕ i x)) α = ∑ i, c i * j (ex 𝔈 𝔠 B κ τ (ϕ i) α) := by
  choose n ψ r g e using fun i => exists_rep (g i)
  simpa [e, ex_eq h hB (g _), Fintype.sum_sigma, Finset.mul_sum, mul_left_comm] using
    ex_eq h hB (fun i : Σ i, Fin (n i) => g i.1 i.2) (fun i => c i.1 * j (r i.1 i.2)) α

theorem ex_zero (h : Q.IsCochain 𝔠 d κ) (hB : IsUnit B) (g : Good 𝔠 (subs FramedVertex.U τ) ϕ) (e : κ τ = 0) (α) : ex 𝔈 𝔠 B κ τ ϕ α = 0 := by
  obtain ⟨n, ψ, r, m, rfl⟩ := exists_rep g
  simp [ex_eq h hB m, e, show wt 𝔈 B 0 α = 0 from (wtHom Q hB α).map_zero]

theorem ex_smul (h : Q.IsCochain 𝔠 d κ) (hB : IsUnit B) (γ : GL J k) (g : Good 𝔠 (subs FramedVertex.U (τ.map (γ • ·))) ϕ) (α) :
    ex 𝔈 𝔠 B κ (τ.map (γ • ·)) ϕ α = ex 𝔈 𝔠 (B * γ.val.map Q.e) κ τ (fun x => ϕ (γ.val *ᵥ x)) α := by
  obtain ⟨n, ψ, r, m, rfl⟩ := exists_rep g
  have u := Ker.isUnit_map Q.e γ
  rw [ex_eq h hB m]
  refine .trans ?_ (ex_eq h (hB.mul u) (ψ := fun i => ψ i ∘ γ.val.mulVec) (fun i => ((m i).comp γ.toLin.toLinearEquiv).mono le_rfl ?_) r α).symm
  · simp only [wt, h.smul γ τ _ (m _), 𝔈.pull_mul hB u, ContinuousLinearMap.mul_apply]
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, ⟨_, List.mem_map_of_mem hv, rfl⟩, Submodule.comap_map_eq_of_injective γ.toLin.toLinearEquiv.injective _⟩

open Z.K (cob cob_congr cob_sum map_cob) in
theorem cob_ex {μ} (h : Q.IsKernel 𝔠 μ κ) (hB : IsUnit B) (g : Good 𝔠 (subs FramedVertex.U τ) ϕ) (α) : cob (ex 𝔈 𝔠 B κ · ϕ α) τ = 0 := by
  obtain ⟨n, ψ, r, m, rfl⟩ := exists_rep g
  rw [cob_congr fun t s _ => ex_eq (τ := t) h.toIsCochain hB (fun i => (m i).mono le_rfl (Set.image_mono fun _ h => s h)) r α, cob_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : cob (fun t => Ker.Dual.mk (Q := Q) _ (h.witt t (ψ i))) τ = 0 := Ker.Dual.inj (by rw [map_cob, map_zero]; exact h.closed τ _ (m i))
  have := congrArg ((AddMonoidHom.mulRight (r i)).comp ((algebraMap (Witt p) R).toAddMonoidHom.comp (wtHom Q hB α))) this
  rwa [map_cob, map_zero] at this

variable [Algebra (Z2 p) R] [TopologicalSpace R] [hR : IsRing p R] {t : Pole p J → R}

theorem toW_smul (c : Z2 p) (v : R) : toW c • v = c • v := by rw [Algebra.smul_def, Algebra.smul_def, hR.agree c (toW c) rfl]

theorem hasSum_smul {w : I → Witt p} {c : I → Z2 p} {s : Witt p} (n : Tendsto c cofinite (𝓝 0))
    (h : HasSum (fun i => (w i * toW (c i) : ℂ_[p])) s) (v : R) : HasSum (fun i => w i • c i • v) (s • v) := by
  have := hR.ring; have := hR.linear
  refine tendsto_sub_nhds_zero_iff.1 ((IsLinearTopology.hasBasis_submodule (Witt p)).tendsto_right_iff.2 fun U hU => ?_)
  obtain ⟨q, q0, hq⟩ : ∃ q : ℕ, (q : ℂ_[p]) ≠ 0 ∧ q • v ∈ U :=
    let ⟨r, h⟩ := ((hR.coeff.nil v).eventually_mem hU).exists; ⟨_, by simp [hp.out.ne_zero], h⟩
  have n : Tendsto (fun i => ‖(toW (c i)).1‖) cofinite (𝓝 0) := by simpa [toW] using (tendsto_subtype_rng.1 n).norm
  refine (eventually_ge_atTop (eventually_cofinite.1 (n.eventually_le_const (norm_pos_iff.2 q0))).toFinset).mono fun T hT => ?_
  have m := ((T.hasSum_iff_compl.1 h).div_const (q : ℂ_[p])).tsum_eq ▸ tsum_mem (s := Witt p) isClosed_closure fun i : {i // i ∉ T} =>
    show (w i * toW (c i) / q : ℂ_[p]) ∈ _ by
      rw [mul_div_assoc]
      exact mul_mem (w i).2 (Ker.W2_le_witt (C.Rec.IsRingOfIntegersOfClosed.div (R := W2 p) _ ⟨c i, (c i).2, rfl⟩ _ (natCast_mem _ q)
        (not_not.1 fun e => i.2 (hT ((Set.Finite.mem_toFinset _).2 e)))))
  obtain ⟨z, e⟩ : ∃ z : Witt p, z * q = s - ∑ i ∈ T, w i * toW (c i) := ⟨⟨_, m⟩, Subtype.ext (by push_cast; exact div_mul_cancel₀ _ q0)⟩
  have := U.smul_mem z hq
  rw [← Nat.cast_smul_eq_nsmul (Witt p), smul_smul, e, sub_smul, Finset.sum_smul, sub_mem_comm_iff] at this
  simpa only [mul_smul, toW_smul, SetLike.mem_coe] using this

theorem fubini (h : ∀ a, μ a ∈ Witt p) (hA : IsUnit A) (hB : IsUnit B) (ht : Null t) :
    ∃ s, HasSum (fun a => wt 𝔈 (A * B) μ a • t a) s ∧ HasSum (fun b => wt 𝔈 B μ b • 𝔈.op A t b) s := by
  have := hR.ring; have := hR.linear; have := hR.coeff
  have n : Tendsto (fun x : Pole p J × Pole p J => 𝔈.mat A x.1 x.2 • t x.1) cofinite (𝓝 0) := fun U hU => by
    obtain ⟨V, hV, -, le⟩ := hR.coeff.exists_submodule hU
    rw [mem_map, ← coprod_cofinite]
    exact ⟨⟨_, ht hV, fun x h => le (V.smul_mem _ h)⟩, _, hR.coeff.eventually_smul (𝔈.null_mat hA) ht hU, fun x h => h x.1⟩
  obtain ⟨s, hs⟩ := hR.coeff.summable _ (IsLinearTopology.tendsto_smul_zero (Witt p) (fun x : _ × Pole p J => wt 𝔈 B μ x.2) _ n)
  refine ⟨s, hs.prod_fiberwise fun a => hasSum_smul (𝔈.null_mat hA a) (hasSum_wt h hA hB a) (t a),
    ((Equiv.prodComm _ _).hasSum_iff.2 hs).prod_fiberwise fun b => ?_⟩
  simpa [← Algebra.smul_def, smul_comm (wt 𝔈 B μ b)] using (𝔈.hasSum_op ht A b).mul_left (algebraMap _ R (wt 𝔈 B μ b))

theorem fubini_ex (h : Q.IsCochain 𝔠 d κ) (hA : IsUnit A) (hB : IsUnit B) (g : Good 𝔠 (subs FramedVertex.U τ) ϕ) {t : Pole p J → Matrix δ' δ R} (ht : Null t) :
    ∃ s, HasSum (fun a => ex 𝔈 𝔠 (A * B) κ τ ϕ a • t a) s ∧ HasSum (fun b => ex 𝔈 𝔠 B κ τ ϕ b • 𝔈.op A t b) s := by
  have := hR.ring; have := hR.coeff; have := hR.coeff.t2
  obtain ⟨n, ψ, r, m, rfl⟩ := exists_rep g
  choose s a b using fun i x y => fubini (𝔈 := 𝔈) (t := (t · x y)) (h.witt τ (ψ i)) hA hB (((continuous_id.matrix_elem x y).tendsto 0).comp ht)
  have e (b x y) : 𝔈.op A t b x y = 𝔈.op A (t · x y) b := 𝔈.map_op (entryLinearMap (Z2 p) R x y) (continuous_id.matrix_elem x y) ht A b
  refine ⟨.of fun x y => ∑ i, r i * s i x y, ?_, ?_⟩ <;> refine Pi.hasSum.2 fun x => Pi.hasSum.2 fun y => ?_
  · simpa [ex_eq h (hA.mul hB) m, Finset.sum_mul, ← Algebra.smul_def] using hasSum_sum (s := .univ) fun i _ => (a i x y).mul_left (r i)
  · simpa [ex_eq h hB m, e, Finset.sum_mul, ← Algebra.smul_def] using hasSum_sum (s := .univ) fun i _ => (b i x y).mul_left (r i)

end ArtinSoluble.L.Op.ZetaOperatorConstruction
