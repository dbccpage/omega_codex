import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Scalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Crosses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BlockSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LinkedModels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.MonomialPencils

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Grand.Limit Filter
open FormsAsCovers.Graph (Meets cl)
open Wild.Base (Fn ConstantUltraPower surface IsMonomial Pencils dot dot_eq dot_comm)

theorem Blocks.tendsto_boxed {K F P J : Type} [OpField K] [OpField F] [Consts K F] [Fintype J] [Nonempty J] {S : Surface K F P} {r D₀ f} {X : Cross S f} {I : Type*} {l : Filter I}
    {V : I → Bound.Flat.Values} {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (V i).R (N i)] {φ : ∀ i, F →+* Module.End (V i).R (N i)} (B : ∀ i, Blocks J r D₀ X (φ i)) {a : ℝ}
    (deep : Tendsto (B · |>.m) l atTop) (bounded : ∀ᶠ i in l, (B i).m * ((B i).m * ∑ j, ((B i).rows j).u) ≤ a) : Tendsto (B · |>.lat) l (X.boxed r D₀ a) := fun _ e =>
  let ⟨n, h⟩ := Cross.eventually_boxed.1 e
  ((deep.eventually_ge_atTop n).and bounded).mono fun i k => @h (B i).lat (B i).sum (B i).G _ _ k.1 k.2 ⟨(B i).flat, le_rfl, Gauge.eq_zero _ (B i).boxed.2, Gauge.eq_zero _ (B i).boxed.1⟩

variable {P : Type} [Meets 1 P] {M : Model P 2} {Y : M.Over} {u v w e f : P → ℝ} {x ξ γ : (Fn Y)ˣ}

theorem isPencil (m : v ∈ units P) : IsPencil (surface Y ⊤) v⁺ v⁻ := by
  refine ⟨⟨Fibres.Finer.convex_pos m, Fibres.Finer.convex_pos (neg_mem m), (posPart_sub_negPart v).symm ▸ Divisors.unit_mem m⟩, ⟨posPart_nonneg v, negPart_nonneg v⟩,
    LinearMap.ext fun D => ?_, ?_⟩ <;> change dot _ _ = _ <;> rw [dot_eq]
  · exact congrArg (Graph.deg <| · * cl D) (sub_eq_zero.1 (by rw [← map_sub, posPart_sub_negPart]; exact Graph.cl_unit m)).symm
  · rw [Tests.Stage.cl_poles_mul m (f := v ⊔ 0) ((Graph.IsDivisor.of_unit m).max .zero) (by simp) |> (show _ → cl v⁺ * cl v⁺ = 0 from id), map_zero]

theorem parts_eq (a : 0 ≤ e) (b : 0 ≤ f) (apart : e ⊓ f = 0) : (f - e)⁺ = f ∧ (f - e)⁻ = e := by
  constructor <;> ext p <;> have := congrFun apart p <;> have := a p <;> have := b p <;> simp [posPart_def, negPart_def] at * <;> grind

structure Cross.Framed (X : Cross (surface Y ⊤) f) (u v : P → ℝ) (ξ : (Fn Y)ˣ) : Prop where
  fast : IsMonomial Y v ξ
  poles : v⁺ = f
  zeros : v⁻ = X.z
  slow : u⁺ ≤ X.A

theorem scalar_of {X : Cross (surface Y ⊤) f} (h : IsMonomial Y v ξ) (regular : ∃ c : ℕ, v ≤ c • X.A) : X.Scalar (-v) ξ :=
  ⟨h.central, (neg_neg v).symm ▸ ⟨h.convex, h.mem⟩, ⟨h.inv.convex, h.inv_mem⟩, (neg_neg v).symm ▸ regular⟩

namespace Cross.Framed

variable {R : Cross (surface Y ⊤) f} {X : Cross (surface Y ⊤) e} (h : R.Framed u v ξ) (vol : M.vol = Tests.volume) (slow : IsMonomial Y u x) (meet : 0 < Graph.deg (cl u⁺ * cl v⁺))

include h in
theorem eq : v = f - R.z := (posPart_sub_negPart v).symm.trans (congrArg₂ _ h.poles h.zeros)

include h in
theorem equation : R.Equation ξ := ⟨h.fast.central, h.eq ▸ h.fast.mem, by rw [← neg_sub, ← h.eq]; exact ⟨h.fast.inv.convex, h.fast.inv_mem⟩⟩

abbrev reference : Reference (surface Y ⊤) 2 0 := (Pencils.of vol slow h.fast meet).reference vol R
  ⟨2, by simpa only [Pencils.deg, one_smul, two_smul] using add_le_add h.slow (h.poles.trans_le R.fast.2.2.2)⟩ (h.zeros ▸ Fibres.Finer.convex_pos (neg_mem h.fast.unit)) h.eq

theorem reaches (k : X.Framed u w γ) (s : R.Shares X) :
    ∃ s Γ γ, (h.reference vol slow meet).Reaches X Γ ((surface Y ⊤).dot s e) 1 ∧ X.Carries Γ s ∧ X.Equation γ := by
  have same (D) : dot D f = dot D e := (dot_comm ..).trans ((LinearMap.congr_fun s.same D).trans (dot_comm ..))
  have area : Graph.deg (cl u⁺ * cl v⁺) = dot u⁺ e := by rw [← dot_eq, h.poles, same]
  refine ⟨u⁺, (Pencils.of vol slow k.fast (by rwa [← dot_eq, k.poles, ← area])).grid, γ, ⟨one_pos, area.trans (mul_one _).symm, congrArg (· * 1) ((same _).trans (congrArg (dot · e) s.band)),
    s.le.imp fun c l => sup_le l ((sub_eq_zero.2 s.band.symm).trans_le (R.nonneg.trans l)), γ, Wild.Base.sec_mono (sub_le_sub_right X.fast.2.2.2 _) k.equation.mem, γ.isUnit,
    k.fast.central, fun n => (eventually_ge_atTop n).mono fun p l => ⟨p + n, fun t a m => Wild.Base.sec_mono ?_ (Wild.Base.sec_mul (k.fast.pow p).mem m)⟩⟩,
    ⟨Fibres.Finer.convex_pos slow.unit, posPart_nonneg u, k.slow, fun t n => Wild.Base.sec_mono (Y := Y) (congrArg (t • u⁺ + n • ·) k.poles).le⟩, k.equation⟩
  change p • w + (t • u⁺ + n • v⁺) ≤ t • u⁺ + (p + n) • w⁺
  rw [h.poles, k.poles, k.eq, smul_sub]
  grw [← nsmul_le_nsmul_left X.z_nonneg l, nsmul_le_nsmul_right s.fast n]
  exact le_of_eq (by module)

theorem reaches_self : ∃ s Γ γ, (h.reference vol slow meet).Reaches R Γ ((surface Y ⊤).dot s f) 1 ∧ R.Carries Γ s ∧ R.Equation γ :=
  h.reaches vol slow meet h ⟨rfl, rfl, le_add_of_nonneg_left R.z_nonneg, 1, by simpa using R.z_nonneg⟩

end Cross.Framed

end FormsAsCovers.Summit.Far.Boxes
