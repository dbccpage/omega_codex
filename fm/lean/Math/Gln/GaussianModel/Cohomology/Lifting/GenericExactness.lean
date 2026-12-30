import Gln.GaussianModel.Cohomology.Lifting.Span
import Gln.GaussianModel.Cohomology.Lifting.Formal.Exact
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Ordinary

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety TensorProduct Function CategoryTheory Filter ClassSpace
open scoped PowerSeries
variable {k K σ ι κ R F : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Ring R] [Algebra k R] {X : Variety k}

variable [Norm R] [Neumann R] [Ring F] [Norm F] [Neumann F] [Algebra K F] [Algebra k F] [IsScalarTower k K F] [Unique σ] {t : σ → K} (𝒳 : Family k t)

theorem Family.short {n g} (M : Formal 𝒳.x.line R n g) {φ : R⟦X⟧ →ₐ[k] F} (var : φ .X = algebraMap K F (t default)) (sheaf : ∀ j, (M.special j).rep.IsSheaf)
    (sum : ∀ j (a : 𝒳.X.G), (M.special j).rep.chi a + (M.special (j + 1)).rep.chi a = n j * chi (twist (X := 𝒳.P) (a + g j) (1 : ClassSpace 𝒳.P R))) (j) :
    ((M.pres (j + 1)).map (𝒳.toGeneric φ)).rep.Short (frees 𝒳.Y F (Fin (n j)) (𝒳.j.deg (g j))) ((M.pres j).map (𝒳.toGeneric φ)).rep := by
  let L (j) := frees 𝒳.Y F (Fin (n j)) (𝒳.j.deg (g j))
  let p (j) := (M.pres j).map (𝒳.toGeneric φ)
  let row (j i) : L j := fun i' => (𝒳.toGeneric φ).ring (M.d j i i')
  have mem (j i) : row j i ∈ (L j).deg (-𝒳.j.deg (g (j + 1))) := mem_frees.2 fun i' => by simpa [neg_add_eq_sub] using (𝒳.toGeneric φ).ring_mem (M.mem j i i')
  have holds {j} {G : 𝒳.Y.Rep F} {y} : (p j).Holds G y ↔ ∀ i, ev G y (row j i) = 0 := Set.forall_mem_image.trans Set.forall_mem_range
  have dd (j) : (p (j + 1)).Holds (L j) (row j) := holds.2 fun i => (ev_frees ..).trans <| funext fun i' => by
    refine .trans (b := 0) ?_ rfl; simpa [row, 𝒳.generic_eqn var, Matrix.mul_apply] using map_dvd (𝒳.toGeneric φ).ring (M.dvd j i i')
  let d (j) : L (j + 1) ⟶ L j := evHom (mem j)
  have zero {j} {G : 𝒳.Y.Rep F} (u : L j ⟶ G) (z : ∀ i, u (row j i) = 0) (c) : Rep.mapH u 0 (Rep.mapH (d j) 0 c) = 0 := by
    have : u.mod.hom ∘ₗ (d j).mod.hom = 0 := LinearMap.ext fun r => (hom_ev u r).trans (by simp only [ev_apply, z, map_zero, Finset.sum_const_zero]; rfl)
    exact congr($((mapH_comp ..).symm.trans ((congrArg (𝒳.Y.mapH 0) this).trans (mapH_zero ..))) c)
  have fin (j a) := (isSheaf_frees 𝒳.Y F (Fin (n j)) (𝒳.j.deg (g j))).finite 0 a
  have proj (j a) := (isSheaf_frees 𝒳.Y F (Fin (n j)) (𝒳.j.deg (g j))).projective 0 a
  have dim (a j) : ∀ᶠ m : ℕ in atTop, rdim F (((L j).H 0).Part (𝒳.j.deg (a + m • 𝒳.X.pol))) =
      (M.special j).rep.chi (a + m • 𝒳.X.pol) + (M.special (j + 1)).rep.chi (a + m • 𝒳.X.pol) := by
    filter_upwards [(isSheaf_frees 𝒳.Y F (Fin (n j)) (𝒳.j.deg (g j))).eventually 𝒳.ample (𝒳.j.deg a)] with m r
    rw [← map_nsmul, ← map_add] at r
    refine r.fine.chi.symm.trans ?_
    rw [← chi_twist_cl (isSheaf_frees ..), cl_frees, sum, ← pull_one 𝒳.fromSpecial, ← 𝒳.chi_fibres (φ.comp (constant k R)), generic_one]; simp
  have rank (a j) : ∀ᶠ m : ℕ in atTop, (M.special (j + 1)).rep.chi (a + m • 𝒳.X.pol) ≤ linearMapRealRank ((Rep.mapH (d j) 0).part (𝒳.j.deg (a + m • 𝒳.X.pol))) := by
    let q := Rep.toCoker (Rep.mapH (d j) 0)
    filter_upwards [dim a j, 𝒳.eventually_spanned (isSheaf_frees 𝒳.Y F (Fin (n j)) (𝒳.j.deg (g j))) (basis_mem _) (fun r => ⟨r, ev_basis r⟩) a,
      𝒳.eventually_realModuleDim_le_chi_special var (sheaf j) (fun i => ((L j).toH ≫ q).mod.map_mem (basis_mem _ i)) (holds.2 fun i => (hom_ev ((L j).toH ≫ q) _).symm.trans <|
        (Submodule.Quotient.mk_eq_zero _).2 ⟨(L (j + 1)).toH (Pi.single i 1 : _ → 𝒳.Y.A ⊗[K] F), congrArg (L j).toH
          (((ev_single i 1).trans (by rw [map_one]; rfl)).trans (ev_basis _).symm)⟩) a] with m e span le
    have onto := Rep.part_surjective (u := q) (Submodule.mkQ_surjective _) (𝒳.j.deg (a + m • 𝒳.X.pol))
    have := linearMapRealRank_add_of_exact (Rep.part_exact (u := Rep.mapH (d j) 0) (v := q) (LinearMap.exact_map_mkQ_range _) (𝒳.j.deg (a + m • 𝒳.X.pol)))
    linarith [le fun _ ⟨c, m, e⟩ => e ▸ map_spanned q (span c m), show linearMapRealRank (q.part _) = _ from realModuleDim_congr (.ofTop _ (LinearMap.range_eq_top.2 onto))]
  obtain ⟨u, eq⟩ := (p (j + 1)).presents.exists_hom (mem j) (dd j)
  let v (j) : L j ⟶ (p j).rep := evHom (p j).presents.mem
  refine .of_shortExact u (v j) ⟨fun x z => ?_, (p (j + 1)).presents.onto.forall.2 fun r => ?_, fun r z _ _ => ⟨0, ?_⟩, fun _ _ _ => ⟨0, (p j).presents.onto _⟩⟩
  · rw [← (p (j + 1)).rep.sum_proj x]
    refine sum_mem (𝒳.generic.deg_surjective.forall.2 fun a _ => ?_)
    obtain ⟨r, hr, q⟩ := Mod.exists_preimage (v (j + 1)).mod ((p (j + 1)).rep.proj_mem (𝒳.j.deg a) x) ((p _).presents.onto _)
    replace z : d j r = 0 := (eq r).symm.trans ((congrArg u q).trans ((p _).rep.proj_mem_of_mem (S := u.mod.hom.ker) z _))
    obtain ⟨m, e, l, l'⟩ := ((dim a (j + 1)).and ((rank a j).and (rank a (j + 1)))).exists
    have ex := eq_of_le_of_realDim_le (A := ((Rep.mapH (d (j + 1)) 0).part (𝒳.j.deg (a + m • 𝒳.X.pol))).range) (B := ((Rep.mapH (d j) 0).part _).ker)
      (fun _ ⟨c, e⟩ => e ▸ Rep.Part.ext (zero (d j) (holds.1 (dd j)) c.1)) (by unfold linearMapRealRank at l'; linarith [realDim_ker_add_lrank ((Rep.mapH (d j) 0).part (𝒳.j.deg (a + m • 𝒳.X.pol)))])
    rw [← q]
    refine show 𝒳.Y.irr ≤ (Ideal.torsionOf _ _ (v (j + 1) r)).radical from
      (pullSystem 𝒳.X.coordinates 𝒳.j).irr_le.trans (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)))
    obtain ⟨c, e⟩ := ex.ge (x := (L (j + 1)).toH.part _ ⟨_, (L _).smul_mem' (𝒳.Y.pow_mem (𝒳.j.map_mem (𝒳.X.coordinates.mem i)) m) hr (by simp [add_comm])⟩)
      (Rep.Part.ext (show (L j).toH (d j (_ • r)) = 0 by rw [map_smul, z, smul_zero, map_zero]))
    obtain ⟨b, irr⟩ := 𝒳.coordinate_mem i
    obtain ⟨w, z⟩ := toH_eq_zero.1 (congr(Rep.mapH (v (j + 1)) 0 ($e).1).symm.trans (zero _ (holds.1 (p _).presents.holds) c.1)) _ irr
    exact ⟨b * w + m, (Ideal.mem_torsionOf_iff ..).2 (by rw [pow_add, pow_mul, mul_smul, ← map_smul]; exact z)⟩
  · rw [eq, hom_ev]
    simp only [ev_apply, show ∀ i, v j (row j i) = 0 from holds.1 (p j).presents.holds, map_zero, Finset.sum_const_zero, zero_mem]
  · rw [pow_zero, one_smul]
    have := (p j).presents.ker r z
    rw [show (p j).rels = .range (row j) from (Set.range_comp ..).symm, Submodule.mem_span_range_iff_exists_fun] at this
    exact this.elim fun c e => ⟨_, (eq c).trans ((ev_frees ..).trans e)⟩

variable (X) in
theorem exists_norm_line_le [X.Projective] (g : X.G) : ∃ C : ℝ, ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R], ‖twist g (1 : ClassSpace X R)‖ ≤ C :=
  let ⟨C, _, a⟩ := exists_norm_twist_le g; let ⟨D, _, b⟩ := exists_norm_ord_le (M := X.O) .of_finite
  ⟨C * D, fun R _ _ _ _ => (a R _).trans (by gcongr; exact b R)⟩

end GaussianCohomology.Lift
