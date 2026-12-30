import Gln.GaussianModel.AllRanks.Values.SecondStage
import Gln.GaussianModel.AllRanks.Values.UnitOrders
import Gln.GaussianModel.AllRanks.Values.OnePlace

namespace Grand.Value.Rational
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {n : ℕ} [NeZero n] {P β J : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P]
  {C : Curve Ω (FarGroup n) P} [C.IsLine] {v : C.Var} {φ : Base.Flow v} {l : Filter (Frame Ω (FarGroup n) P)} [Finite β] {h : β → Lens φ} {c : β → ℝ}
  [Countable J] {𝒰 : Ultrafilter J} [Unbounded (𝒰 : Filter J)] {u : Exponent n → J → InvertibleMatrixClass Ω} (r : Rational φ l) (b : ∀ i, (h i).IsBase (c i) l id)
  (scales : ∀ i, (h i).Scales) (a : AreUnits (fun i => (h i).toHeight) (fun i => (h i).ρ) 𝒰 u) (S : ModeratePlaces (fun i => (h i).toHeight) 𝒰)
include r b scales a

theorem ae_holdsOn {G : S.Index → Test (Fin n) ℝ →ₗ[ℝ] ℝ} (m : ∀ φ, Measurable (G · φ)) (g : ∀ x, IsOrder (G x))
    (ord : ∀ σ, ∀ᵐ x ∂S.μ, G x σ.val = S.order (u σ) x) (d : Linked n) : ∀ᵐ x ∂S.μ, ∀ A, IsLineAt C v.base (S.place x) A → d.HoldsOn A (G x) := by
  obtain ⟨L, _, le, links⟩ := r.exists_links b d scales a.mem a.tendsto
  have B := r.bases b
  have : SigmaFinite (volume.comap (Subtype.val : ↥d.polesᶜ → _)) :=
    .of_map _ measurable_subtype_coe.aemeasurable (by rw [map_comap_subtype_coe d.isCompact_poles.measurableSet.compl]; infer_instance)
  have values := links.late S (volume.comap Subtype.val) (fun _ => a.scalarlike _) (fun p _ => a.continuous d p) (g := fun x y => G x (Test.translate (-y.1) d.div))
    (fun x => ((g x).continuous _).comp continuous_subtype_val.neg) (fun _ => m _) fun p => (ord _).mono fun x e => e.symm.trans (map_sub ..)
  have bridged {ψ} (p : IsBump ψ) := B.eventually_integrablyTransversal_of_isRun S two_pos p.smooth d.hβ.smooth (by norm_num)
  obtain ⟨f, -, values, run, z, z'⟩ := ((frequently_forall_comp_of_eventually (eventually_true L)).and_eventually
    (values.and ((tendsto_comp_sequenceFilter le).eventually ((B.eventually_isRun_of_full two_pos).and ((bridged d.hψ).and (bridged d.hψ')))))).exists
  replace run := run fun j => (f j).full
  filter_upwards [values, z, z', run.ae_value S] with x ⟨κ, values⟩ z z' ⟨U, k⟩ A line
  refine ⟨U, line.mem run k, k.width, k.unit, List.forall_mem_cons.2 ⟨fun g o => z g o run A U line k, List.forall_mem_singleton.2 fun g o => z' g o run A U line k⟩, κ, ?_⟩
  simp only [k.K]
  exact ae_imp_of_ae_restrict ((ae_restrict_iff_subtype d.isCompact_poles.measurableSet.compl).2 values)

theorem ae_chain (inv : ∀ i (σ : Exponent n), disc ((h i).ρ (Chain.shrink 2 σ.val)) ((h i).ρ σ) = 0) {s : Set (Exponent n)} (count : s.Countable) :
    ∀ᵐ x ∂S.μ, ∃ c : Chain n, ∀ σ ∈ s, c.val σ = S.order (u σ) x := by
  obtain ⟨G, m, g, ord⟩ := a.exists_isOrder S inv
  obtain ⟨t, ct, k⟩ := exists_linked n
  filter_upwards [ae_line S fun N => ((r.bases b).frequently_run N.cast_add_one_pos Set.countable_empty).exists.imp fun _ => And.left,
    (ae_ball_iff ct).2 fun d _ => r.ae_holdsOn b scales a S m g ord d, (ae_ball_iff count).2 fun σ _ => ord σ] with x ⟨A, line⟩ holds ord
  have := line.line
  exact (k A (g x) fun d m => holds d m A line).imp fun c e σ m => (e σ).trans (ord σ m)

end Grand.Value.Rational
