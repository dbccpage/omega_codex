import Gln.GaussianModel.FormsAsCovers.Cover.Model.LocalAffineness

namespace FormsAsCovers.Graph.Covered
open Grand NumberField Tube Real Filter Topology Tests Horoball

variable {n : ℕ}

variable [HasField n]

variable [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [CoverPlaces n P]

theorem corner_le (two : 2 ≤ frank n)
    (tube : ∀ᶠ p in almost P, ∀ h ∈ linearGL n, Stays (view (pair p).chain h) → duration (view (pair p).chain h) ≤ graph (pair p).det (position h))
    (prime : ∀ᶠ p in almost P, ∀ v, 0 < (pair p).chain.zFin v → ∀ h ∈ linearGL n, Stays (view (pair p).chain h) → ∀ i,
      (∀ j ≠ i, 0 < left (view (pair p).chain h) j) → (∀ j ≠ i, 0 < right (view (pair p).chain h) j) →
      graph (pair p).det (position h) ≤ duration (view (pair p).chain h)) :
    ∀ᶠ p in almost P, ∀ h ∈ linearGL n, Stays (view (pair p).chain h) → ∀ i,
      (∀ j ≠ i, 0 < left (view (pair p).chain h) j) → (∀ j ≠ i, 0 < right (view (pair p).chain h) j) →
      graph (pair p).det (position h) ≤ duration (view (pair p).chain h) := by
  obtain ⟨B, F⟩ := exists_fits n
  refine (eventually_of_nhds (s := linearGL n) (Q := fun (p : P) h => h ∈ linearGL n → Stays (view (pair p).chain h) → ∀ i, (∀ j ≠ i, 0 < left (view (pair p).chain h) j) →
    (∀ j ≠ i, 0 < right (view (pair p).chain h) j) → graph (pair p).det (position h) ≤ duration (view (pair p).chain h)) fun h m => ?_).mono fun _ k h m => k h m m
  obtain ⟨N, div, le, mixed⟩ := (CoverPlaces.dets P).exists_cover (narrow (position h)).continuous (narrow _).hasCompactSupport
  have := Fin.nontrivial_iff_two_le.2 two
  have fin {p : P} : IsFinite (view (pair p).chain h) ↔ IsFinite (pair p).det := (and_congr (by simp) (mirror_sharp _)).trans (pair p).isFinite_det.symm
  have z (p : P) : (pair p).det.z = (pair p).chain.z := z_eq_of_fieldAnomaly (pair p).first
  have z' (p : P) : (pair p).det.mirror.z = (pair p).chain.mirror.z := by simpa using z_eq_of_fieldAnomaly (pair p).second
  choose V nhd main using fun i => Horoball.eventually_le (B := B) (c := fun p : P => view (pair p).chain h) (b := fun p => band (pair p).det (narrow (position h)))
    (Flat.IsUnits.smul ⟨(CoverPlaces.chains P).unit, (CoverPlaces.chains P).bound⟩ _) (exists_ne i) le_rfl
    (((CoverPlaces.dets P).flatOn_finite_band (narrow _).contDiff (narrow _).hasCompactSupport).mono fun _ => fin.1) (.of_unit div) (fun p f => le p (fin.1 f))
    (fun p o l => fin.2 (mixed p (o.imp (by simp [z]) fun e => (z' p).trans ((mirror_sharp _).1 e)) l))
    (fun p f => F.modular m (pair p).fixed ((pair p).isFinite_det.1 (fin.1 f))) ((tube.and prime).mono fun _ k _ => F.onBand m k.1 k.2) (isAffine_near h)
  obtain ⟨ε, pos, small⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((eventually_all.2 nhd).and (Flat.eventually_linear (n := n)))
  have cont : Continuous (position (n := n)) := (𝔸.continuous_absDet.log fun _ => (𝔸.absDet_pos _).ne').neg
  refine ⟨_, (Flat.eventually_label h pos).and (Metric.tendsto_nhds.1 (cont.tendsto h) 32⁻¹ (by simp)), ?_⟩
  filter_upwards [tube, prime, eventually_all.2 main] with p tube prime main k ⟨⟨g, u, d, e⟩, near⟩ mk t i left right
  have z := (t.duration_pos.trans_le (tube k mk t)).ne'
  obtain ⟨v, a, -⟩ | ⟨I, I', -⟩ := legs_cases z
  · exact prime v a k mk t i left right
  have f := t.sharp_view
  obtain ⟨stays, -, -, -, -, e₁, e₂, e₃⟩ := unit_data (c := Flat.seen (view (pair p).chain h) g) u
  simp only [e, Tube.left, Tube.right, stays, e₁, e₂, e₃] at t left right ⊢
  have M := F.modular (mul_mem m ((small d).2 _ (pair p).fixed h m t)) (pair p).fixed f
  rw [Flat.view_frameOf] at M
  have on (j) := F.on (i := j) (v := Pi.single j 1) (by simp +contextual)
  have := main i g ((small d).1 i) ((HoroballChainCondition.move (by simpa [HoroballChainCondition] using I)).plain t M.1 fun j z => ⟨_, (on j).1, left j z⟩)
    ((HoroballChainCondition.move_mirror fun N z => (mirror_fibreWeight _ z).2 (I' N z)).plain t.mirror M.2 fun j z => ⟨_, (on j).2, right j z⟩)
  rwa [bandOrder_det_eq z (by linarith), (narrow _).one_of_mem_closedBall near.le, mul_one] at this

end FormsAsCovers.Graph.Covered
