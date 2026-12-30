import Gln.GaussianModel.AllRanks.Values.Profiles
import Gln.GaussianModel.AllRanks.Values.Analysis.RandomDistribution
import Gln.GaussianModel.AllRanks.ModeratePlaces.UnitOrders

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {β J : Type} {n : ℕ}

structure AreUnits (h : β → Height k F) (ρ : ∀ b, Scalars n (h b).L) (𝒰 : Ultrafilter J) (u : Exponent n → J → InvertibleMatrixClass Ω) : Prop where
  mem (σ j) : (u σ j).Over F
  tendsto (b) (σ : Exponent n) : Tendsto (fun j => disc ((u σ j).map (h b).emb) (ρ b σ)) 𝒰 (𝓝 0)

namespace AreUnits
variable {h : β → Height k F} {ρ : ∀ b, Scalars n (h b).L} {𝒰 : Ultrafilter J} {u : Exponent n → J → InvertibleMatrixClass Ω} (a : AreUnits h ρ 𝒰 u) {σ : Exponent n}
include a

theorem within {b s} (z : (ρ b σ).Size s 0) : (h b).matrixSizes.Within 𝒰 (u σ) s := fun ε p =>
  ((a.tendsto b σ).eventually_le_const p).mono fun j d => ⟨a.mem σ j, by simpa using z.of_disc d⟩

theorem agree {b} {X : J → InvertibleMatrixClass Ω} {f : J → ℝ} (x : ∀ j, (X j).Over F) (t : Tendsto f 𝒰 (𝓝 0)) (l : ∀ j, disc ((X j).map (h b).emb) (ρ b σ) ≤ f j) :
    (h b).matrixSizes.Agree 𝒰 X (u σ) := (Height.agree_matrixSizes x (a.mem σ)).2 <|
  squeeze_zero (by simp) (fun j => (disc_triangle ..).trans (add_le_add (l j) (disc_comm ..).le)) (by simpa using t.add (a.tendsto b σ))

variable [Finite β]

theorem exists_within : ∃ j C, ∀ σ b, (h b).matrixSizes.Within 𝒰 (u σ) (C * σ.gauge j) := by
  choose j C p z using fun b => (ρ b).size_of_gauge
  obtain ⟨i, l⟩ := Finite.exists_le j
  obtain ⟨D, l'⟩ := Finite.exists_le C
  exact ⟨i, D, fun σ b => a.within ((z b σ).mono (mul_le_mul (l' b) (σ.val.gauge_mono (l b)) (σ.val.gauge_nonneg _) ((p b).trans (l' b))) le_rfl)⟩

theorem scalarlike (σ) : IsBoundedSelfAgreeing h 𝒰 (u σ) :=
  have ⟨_, _, w⟩ := a.exists_within; ⟨a.mem σ, ⟨_, w σ⟩, fun b => a.agree (a.mem σ) (a.tendsto b σ) fun _ => le_rfl⟩

theorem continuous (d : Linked n) (p) {ε : ℝ} (e : 0 < ε) : ∀ᶠ q in 𝓝 p, ∀ᶠ j in 𝒰, ∀ b, (h b).matrixSizes (u (d.exponent p) j / u (d.exponent q) j) ε ε := by
  have e : 0 < ε / 4 := by positivity
  have t (x : ↥d.polesᶜ) := eventually_all.2 fun b =>
    (((ρ b).tendsto_disc d.div (shift x.1)).comp ((shift.continuous.comp continuous_subtype_val).tendsto x)).eventually_le_const e
  have s (σ) := eventually_all.2 fun b => (a.tendsto b σ).eventually_le_const e
  filter_upwards [(t p.1).prod_nhds (t p.2)] with q ⟨x, y⟩
  filter_upwards [s (d.exponent p), s (d.exponent q)] with j z w b
  have : disc (ρ b (d.exponent q)) (ρ b (d.exponent p)) ≤ ε / 4 + ε / 4 := by
    simp only [Linked.exponent, Scalars.sub]; exact (disc_div ..).trans (add_le_add (x b) (y b))
  refine ⟨(a.mem ..).div (a.mem ..), InvertibleMatrixClass.map_div (h b).emb (a.mem ..) (a.mem ..) ▸ size_of_disc ?_⟩
  grw [disc_triangle _ (ρ b (d.exponent p)), z, disc_comm, disc_triangle _ (ρ b (d.exponent q)), w, this]; linarith

theorem exists_isOrder [Countable J] (S : ModeratePlaces h 𝒰) (inv : ∀ b (σ : Exponent n), disc (ρ b (Chain.shrink 2 σ.val)) (ρ b σ) = 0) :
    ∃ G : S.Index → Test (Fin n) ℝ →ₗ[ℝ] ℝ, (∀ φ, Measurable (G · φ)) ∧ (∀ x, IsOrder (G x)) ∧ ∀ σ, ∀ᵐ x ∂S.μ, G x σ.val = S.order (u σ) x := by
  obtain ⟨j, C, w⟩ := a.exists_within
  obtain ⟨D, -, l⟩ := S.lintegral_order
  refine Value.exists_isOrder (fun _ => S.measurable_order _) (fun σ τ => ?_) ⟨j, D * C, fun σ => mul_assoc D C _ ▸ l _ _ (a.scalarlike σ) (w σ)⟩ fun σ τ e =>
    S.order_congr (a.scalarlike σ) (a.mem τ) fun b => a.agree (a.mem τ) (a.tendsto b τ) fun j => (disc_triangle _ (ρ b τ) _).trans (by simp [e, inv])
  have o (j) := (a.mem σ j).mul (a.mem τ j)
  filter_upwards [S.order_mul (a.scalarlike σ) (a.scalarlike τ), S.order_congr (a.scalarlike (σ + τ)) o fun b =>
    a.agree o (add_zero (0 : ℝ) ▸ (a.tendsto b σ).add (a.tendsto b τ)) fun j => by
      rw [InvertibleMatrixClass.map_mul _ (a.mem σ j) (a.mem τ j), Exponent.val_add, Scalars.add]; exact disc_mul ..] with x p q using q.symm.trans p

end AreUnits
end Grand.Value
