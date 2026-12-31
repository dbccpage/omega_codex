import Gln.GaussianModel.FormsAsCovers.Cover.Model.Defs

namespace FormsAsCovers.Graph.Covered
open Grand Grand.𝔸 Grand.Chain Real Set NumberField GraphBandOrders FormsAsCovers.Tube MeasureTheory Filter Topology
open Grand.Limit (Divisors units)
open FormsAsCovers.Tests
open scoped Matrix
variable {n : ℕ} {P : Type} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
attribute [local instance] HasField.neZero

theorem isAffine_near [CoverPlaces n P] (h : GL (Fin n) 𝔸) : ∀ᶠ ε in 𝓝[>] 0, ∀ Z g, Flat.Near (fun p : P => view (pair p).chain h) ε Z g → IsAffine Z := by
  have U : Flat.IsUnits fun p : P => view (pair p).chain h := (Flat.IsUnits.mk (CoverPlaces.chains P).unit (CoverPlaces.chains P).bound).smul _
  obtain ⟨δ, flat', pos⟩ := ((U.mirror.flat_arrive (t := 1) one_ne_zero).and eventually_mem_nhdsWithin).exists
  have near : ∀ᶠ g in 𝓝 Flat.std, (Flat.frame g).1 = (Matrix.of g : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
    ((continuous_id.matrix_transpose.matrix_det.continuousAt (x := Matrix.of Flat.std)).eventually_ne (y := 0) (by
      simp [show Matrix.of Flat.std = (1 : Matrix (Fin n) (Fin n) ℝ) by ext; simp [Flat.std, Matrix.one_eq_pi_single]])).mono fun g z => by
        exact congrArg Units.val (dite_eq_left ((Matrix.isUnit_iff_isUnit_det _).2 z.isUnit))
  filter_upwards [U.flat_arrive (t := 1) one_ne_zero, nhdsWithin_le_nhds (eventually_closedBall_subset
    (near.and (Flat.tendsto_dual.eventually (near.and (Metric.closedBall_mem_nhds _ pos)))))] with ε flat small Z g N u m
  have dual {p} (m : p ∈ Z) : Flat.frame (Flat.dual (g p)) = Horoball.dual (Flat.frame (g p)) := by
    obtain ⟨a, b, -⟩ := small (N.dist_le m)
    ext1; rw [b]; simp [Horoball.dual, Flat.dual, a]
  have fin {p} (m : p ∈ Z) : IsFinite (pair p).chain := 
    Stays.sharp_view (h := h * Flat.frameOf (g p)) (by rw [Flat.view_frameOf]; exact N.stays m)
  obtain ⟨φ, C, c, e⟩ := CoverPlaces.exists_flat m
  obtain ⟨ψ, eq⟩ := exists_G_eq (h * ratGL (coords n).mat) φ.1.val
  obtain ⟨A, a, l⟩ := exists_flat_bound U.unit (flatOn_of (flat Z g N))
    (flatOn_of (flat' Z (fun p => Flat.dual (g p)) ⟨fun m => (small (N.dist_le m)).2.2, fun m => by rw [Flat.seen, dual m]; exact Horoball.stays_dual (N.stays m)⟩))
    (fun p m => ⟨by simp [IsFinite, view_mirror_z, (fin m).1, (fin m).2], by
      obtain ⟨a, b, -⟩ := small (N.dist_le m)
      obtain ⟨r, i, j⟩ := exists_radius (N.stays m)
      intro t l t' l'
      have p := before_arrive i a l
      have q := before_arrive j (dual m ▸ b) l'
      exact ⟨p.1, q.1, by linarith⟩⟩) ψ
  obtain ⟨B, b, l'⟩ := (CoverPlaces.dets P).exists_flat_le φ.2.val
  have det {p} (m : p ∈ Z) : IsFinite (pair p).det := (pair p).isFinite_det.2 (fin m)
  refine ⟨_, (c.mono fun _ => det).add (a.add (b.mono fun _ => det)), fun p m => ?_⟩
  rw [← sub_add_cancel (u p) ((pair p).val φ)]
  exact (abs_add_le ..).trans (add_le_add (e p (det m)) ((abs_add_le ..).trans (add_le_add ((congrArg abs (eq _)).trans_le (l p m)) (l' p (det m)))))

end FormsAsCovers.Graph.Covered
