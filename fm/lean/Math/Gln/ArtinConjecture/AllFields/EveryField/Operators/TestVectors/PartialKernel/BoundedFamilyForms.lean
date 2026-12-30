import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.TensorAction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectorDefs
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Topology Function Filter
namespace ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
open Ch ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {A A' : Type} [CommRing A] [Algebra Λ A] [CommRing A'] [Algebra Λ A']
  {𝔰 : Stage Q K F} {u : P} {R B ι : Type} [CommRing R] [Ring B] [Algebra R B] [TopologicalSpace B] [DiscreteTopology B]

def Gives (t : A → ι → B) (φ : bdd Λ A ι →+ B) : Prop := ∀ D : bdd Λ A ι, HasSum (fun α => t (D.1 α) α) (φ D)

variable (Λ) in
def form (t : A → ι → B) : bdd Λ A ι →+ B := Classical.epsilon (Gives t)

theorem form_eq {t : A → ι → B} (φ : bdd Λ A ι →+ B) (h : Gives t φ) : form Λ t = φ :=
  AddMonoidHom.ext fun D => (Classical.epsilon_spec (p := Gives t) ⟨φ, h⟩ D).unique (h D)

theorem hasSum_map_of_fsum {x : ι → A} {y} (h : FSum Λ x y) (ℓ : A →+ B) (c : ContinuousOnFG Λ ℓ) : HasSum (fun i => ℓ (x i)) (ℓ y) := by
  obtain ⟨C, fg, h⟩ := h
  obtain ⟨n, z⟩ := c C fg
  exact tendsto_const_nhds.congr' ((h n).mono fun s m => by simpa [sub_eq_zero] using z _ m)

theorem form_integ [Algebra A A'] {G : Type} [TopologicalSpace G] {f : G → B} (hf : IsSch .univ f) {μ : Set G → ι → A'} {m : Set G → bdd Λ A ι →ₗ[A] A'}
    (μ0 : ∀ α, μ ∅ α = 0) (m0 : m ∅ = 0) (h : ∀ U (D : bdd Λ A ι), Kron.IsTest .univ U → FSum Λ (fun α => D.1 α • μ U α) (m U D)) (ℓ : A' →+ R) (c : ContinuousOnFG Λ ℓ) (D) :
    form Λ (fun (a : A) α => integ (fun U => ℓ (a • μ U α)) f) D = integ (fun U => ℓ (m U D)) f := by
  let l (w : B) := ((smulAddHom R B).flip w).comp ℓ
  have e (a : A) (α) := hf.integ_eq (μ := fun U => ℓ (a • μ U α)) (by simp [μ0])
  rw [form_eq (∑ w ∈ hf.finite.toFinset, (l w).comp (m (f ⁻¹' {w})).toAddMonoidHom), hf.integ_eq (by simp [m0]), AddMonoidHom.finset_sum_apply]; rfl
  intro D
  simp only [e, AddMonoidHom.finset_sum_apply]
  refine hasSum_sum fun w _ => ?_
  by_cases z : w = 0; simp [z, l]
  exact hasSum_map_of_fsum (h _ D (hf.fibre z)) (l w) fun C fg => (c C fg).imp fun n k a m => by simp [l, k a m]

variable {τ₀ : Off Λ 𝔰 A u} {j : Z2 p →+* R} {J : Subgroup (GL (Fin N) (𝒦 u))} {σ : GL (Fin N) (𝒦 u) → B} {t : A → Pole p ((F u).Idx N) → B} (ht : τ₀.IsVec j J σ t)
include ht

theorem gives : Gives t (form Λ t) := by
  have (D : bdd Λ A (Pole p ((F u).Idx N))) : ∃ y, HasSum (fun α => t (D.1 α) α) y := by
    obtain ⟨C, fg, m⟩ := D.2
    exact summable_of_hasFiniteSupport (eventually_cofinite.1 ((ht.null C fg).mono fun α h => h _ (m α)))
  choose y h using this
  rwa [form_eq (.mk' y fun D D' => (h _).unique (by simpa [ht.add] using (h D).add (h D'))) h]

variable (sep : ∀ b : B, (∀ e : ℕ, (p : B) ^ e ∣ b) → b = 0)
include sep

theorem gives_mv (g h) : Gives (An.mv (F u) ((algebraMap R B).comp j) (fun x => (τ₀.ψ (𝔰.X.inc u x)).val) t g h)
    ((form Λ t).comp (rep N Λ (F u) (τ₀.ψ.comp (𝔰.X.inc u).toMonoidHom) (h, g⁻¹)).toAddMonoidHom) := fun D => by
  obtain ⟨E, e, e'⟩ : ∃ E, rep N Λ (F u) (τ₀.ψ.comp (𝔰.X.inc u).toMonoidHom) (h, g⁻¹) D = operatorDatum Λ A (F u) g⁻¹ h⁻¹ E ∧ ∀ β, D.1 β * τ₀.ψ (𝔰.X.inc u (g * h).det⁻¹) = E.1 β :=
    ⟨_, (rep_apply ..).trans (map_smul ..).symm, fun β => (mul_comm _ _).trans (congrArg (fun x => (τ₀.ψ (𝔰.X.inc u x)).val * D.1 β)
      (show (g * h).det⁻¹ = (g⁻¹ * h⁻¹).det by simp only [map_mul, map_inv, mul_inv]))⟩
  obtain ⟨C, fg, m⟩ := E.2
  obtain ⟨s, hs⟩ := (eventually_cofinite.1 (ht.null C fg)).exists_finset
  have z (α) (n : α ∉ s) := not_not.1 (mt (hs α).2 n)
  have ps {x : _ → B} (k : ∀ α ∉ s, x α = 0) : An.psum p x = ∑ α ∈ s, x α := by
    have ev := (eventually_ge_atTop s).mono fun _ le => Finset.sum_subset le fun α _ => k α
    have := Classical.epsilon_spec (p := fun y : B => ∀ e : ℕ, ∀ᶠ s in atTop, (p : B) ^ e ∣ y - ∑ i ∈ s, x i) ⟨∑ α ∈ s, x α, fun e => ev.mono fun _ h => by simp [h]⟩
    exact sub_eq_zero.1 (sep _ fun e => (ev.and (this e)).exists.elim fun _ h => h.1 ▸ h.2)
  simp only [An.mv, e', AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, e]
  rw [(gives ht (operatorDatum Λ A (F u) g⁻¹ h⁻¹ E)).unique (hasSum_sum_of_ne_finset_zero (s := s) fun α n => z α n _ (fs_smul_mem (nul_cofinite_mx ..) fg m))]
  refine (hasSum_sum fun α _ => hasSum_map_of_fsum ((nul_cofinite_mx (F u) g⁻¹ h⁻¹ α).smul_bdd E.2).fsum (.mk' (t · α) fun a b => congrFun (ht.add a b) α)
    fun C fg => (ht.cts C fg).imp fun n k a m => congrFun (k a m) α).congr_fun fun β => ?_
  refine (ps fun α n => by rw [z α n _ (m β), mul_zero]).trans (Finset.sum_congr rfl fun α _ => ?_)
  have := ht.smul
  simp only [← WittRing.coe_alg, toWitt_coe₂] at this
  rw [AddMonoidHom.mk'_apply, mx, this, Pi.smul_apply, Algebra.smul_def]; rfl

theorem isForm : IsForm (rep N Λ (F u) (τ₀.ψ.comp (𝔰.X.inc u).toMonoidHom)) J σ (form Λ t) := fun g a h b D =>
  (((gives_mv ht sep g h D).mul_left _).mul_right _).unique ((gives ht D).congr_fun fun _ => ht.vec.act g a h b _ _)

theorem form_conv (o : IsOpen (J : Set (GL (Fin N) (𝒦 u)))) (H) (c : HasCompactSupport H) (D) :
    form Λ (τ₀.conv j J t H) D = ∑ᶠ q : _ ⧸ J, H q.out⁻¹ * form Λ t (rep N Λ (F u) (τ₀.ψ.comp (𝔰.X.inc u).toMonoidHom) (q.out⁻¹, 1) D) := by
  have := QuotientGroup.discreteTopology o
  obtain ⟨s, hs⟩ := ((IsCompact.inv c).image (QuotientGroup.continuous_mk (N := J))).finite_of_discrete.exists_finset
  have e (f : _ ⧸ J → B) : ∑ᶠ q : _ ⧸ J, H q.out⁻¹ * f q = ∑ q ∈ s, H q.out⁻¹ * f q :=
    finsum_eq_sum_of_support_subset _ fun q n => (hs q).2 ⟨q.out, subset_tsupport H (left_ne_zero_of_mul n), q.out_eq⟩
  rw [e, form_eq (t := τ₀.conv j J t H) (∑ q ∈ s, (AddMonoidHom.mulLeft (H q.out⁻¹)).comp
    ((form Λ t).comp (rep N Λ (F u) (τ₀.ψ.comp (𝔰.X.inc u).toMonoidHom) (q.out⁻¹, 1⁻¹)).toAddMonoidHom)), AddMonoidHom.finset_sum_apply, inv_one]; rfl
  intro D
  simp only [Off.conv, An.conv, e, AddMonoidHom.finset_sum_apply]
  exact hasSum_sum fun q _ => (gives_mv ht sep _ _ D).mul_left _

end ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
