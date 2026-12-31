import Gln.GaussianModel.Cohomology.Lifting.FibreComparison

noncomputable section
namespace GaussianCohomology.Lift.Family
open RamanujanBound Variety TensorProduct Function CategoryTheory Filter ClassSpace
open scoped PowerSeries
variable {k K σ ι R F : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring F] [Norm F] [Neumann F]
  [Algebra K F] [Unique σ] {t : σ → K} (𝒳 : Family k t)

theorem ample : 𝒳.Y.Ample (𝒳.j.deg 𝒳.X.pol) := fun y => 𝒳.generic.deg_surjective.forall.2 fun g =>
  (𝒳.X.ample_pol (𝒳.j.pt y) g).mono fun _ ⟨_, m, n⟩ => ⟨_, by simpa using 𝒳.j.map_mem m, mt (𝒳.j.mem_pt m).2 n⟩

theorem regular : 𝒳.X.RegularSeq 𝒳.X.A [𝒳.x.line.val 1] := regularSeq_singleton.2 𝒳.flat

theorem coordinate_mem (i) : 𝒳.j.ring (𝒳.X.coordinates.val i) ∈ 𝒳.Y.irr.radical :=
  Ideal.radical_le_radical_iff.2 𝒳.generic.irr_le (Ideal.map_radical_le _ (Ideal.mem_map_of_mem 𝒳.j.ring (pol_mem 𝒳.X.polarises_pol i)))

instance : 𝒳.fromSpecial.FiniteTor := (Map.cuts_cutMap _).finiteTor_divisor (s := 𝒳.x.line.form 1) 𝒳.regular

instance : 𝒳.j.toExtend.FiniteTor := 𝒳.generic.finiteTor

theorem chi_fibres [Algebra k F] [IsScalarTower k K F] (φ : R →ₐ[k] F) (g : 𝒳.X.G) (a : ClassSpace 𝒳.X R) :
    chi (twist (𝒳.j.deg g) (ClassSpace.generic 𝒳.j φ a)) = chi (twist (X := 𝒳.P) g (pull 𝒳.fromSpecial a)) := by
  rw [← generic_twist, 𝒳.generic.chi_generic]
  exact (congrArg chi (push_pull_divisor (s := 𝒳.x.line.form 1) (Map.cuts_cutMap _) 𝒳.regular _)).symm.trans ((chi_push ..).trans (congrArg chi (pull_twist 𝒳.fromSpecial ..)))

theorem exists_pow_mem {s : 𝒳.X.Form} (irr : s.val ∈ 𝒳.X.irr.radical) {g b} (m : b ∈ 𝒳.Y.deg (𝒳.j.deg g)) :
    ∀ᶠ l : ℕ in atTop, 𝒳.j.ring s.val ^ l * b ∈ Submodule.span K (𝒳.j.ring '' 𝒳.X.deg (g + l • s.deg)) := by
  let V (d : 𝒳.X.G) := Submodule.span K (𝒳.j.ring '' 𝒳.X.deg d)
  have mul {d e f a b} (p : a ∈ V d) (q : b ∈ V e) (h : d + e = f) : a * b ∈ V f := by
    refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul p q))
    rintro _ ⟨_, ⟨a, p, rfl⟩, _, ⟨b, q, rfl⟩, rfl⟩
    exact ⟨_, 𝒳.X.mul_mem p q h, map_mul ..⟩
  have of {d a} (m : a ∈ 𝒳.X.deg d) : 𝒳.j.ring a ∈ V d := Submodule.subset_span ⟨a, m, rfl⟩
  obtain ⟨N, hN⟩ := Ideal.radical_le_radical_iff.2 𝒳.x.irr_le irr
  have down : 𝒳.j.ring s.val ^ N ∈ V (N • s.deg - 𝒳.x.deg) := by
    obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 hN
    rw [← map_pow, ← 𝒳.X.O.proj_of_mem (𝒳.X.pow_mem s.mem N), ← e, map_sum, map_sum]
    refine sum_mem fun a _ => ?_
    have := 𝒳.X.O.proj_smul (𝒳.x.mem a) (N • s.deg) (c a)
    rw [mul_comm, ← smul_eq_mul, this, smul_eq_mul, map_mul, 𝒳.generic.ring_val, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (of (𝒳.X.O.proj_mem ..))
  let P (b) (d : 𝒳.X.G) := ∀ᶠ l : ℕ in atTop, 𝒳.j.ring s.val ^ l * b ∈ V (d + l • s.deg)
  have per (b) : Periodic (P b) 𝒳.x.deg := fun d => propext ⟨fun h => show ∀ᶠ _ in _, _ from map_add_atTop_eq_nat N ▸ eventually_map.2 (h.mono fun l h => by
    rw [pow_add, mul_right_comm]; exact mul h down (by module)), fun h => h.mono fun l h => by simpa [𝒳.generic.ring_val] using mul h (of (𝒳.x.mem none)) (add_right_comm ..)⟩
  have : b ∈ Submodule.span K (.range 𝒳.j.ring) :=
    (Algebra.adjoin_eq_span_of_subset K ((Submonoid.closure_eq (MonoidHom.mrange 𝒳.j.ring)).le.trans' le_rfl |> fun h => Set.Subset.trans h Submodule.subset_span)).le (𝒳.generic.adjoin.ge (x := b) trivial)
  rw [← 𝒳.Y.O.proj_of_mem m]
  refine Submodule.span_induction (p := fun b _ => P (𝒳.Y.O.proj (𝒳.j.deg g) b) g) (Set.forall_mem_range.2 (𝒳.X.O.induction (fun d a m => ?_) fun _ _ p q =>
    (p.and q).mono fun _ h => by simpa only [map_add, mul_add] using add_mem h.1 h.2)) (by simp [P])
    (fun _ _ _ _ p q => (p.and q).mono fun _ h => by simpa only [map_add, mul_add] using add_mem h.1 h.2)
    (fun c _ _ p => p.mono fun _ h => by simpa only [map_smul, mul_smul_comm] using Submodule.smul_mem _ c h) this
  obtain e | n := eq_or_ne (𝒳.j.deg d) (𝒳.j.deg g)
  swap; · rw [𝒳.Y.O.proj_of_ne (𝒳.j.map_mem m) n]; simp [P]
  obtain ⟨z, q⟩ := (𝒳.generic.deg_eq_zero (g := g - d)).1 (by simp [e])
  rw [← e, 𝒳.Y.O.proj_of_mem (𝒳.j.map_mem m), ← add_sub_cancel d g, ← q, (per _).zsmul z]
  exact .of_forall fun l => by simpa using of (𝒳.X.mul_mem (𝒳.X.pow_mem s.mem l) m (add_comm ..))

theorem eventually_spanned {G : 𝒳.Y.Rep F} (e : G.IsSheaf) {y : ι → G} {d : 𝒳.X.G} (mem : ∀ i, y i ∈ G.deg (-𝒳.j.deg d)) (onto : Surjective (ev G y)) (a : 𝒳.X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ c ∈ (G.H 0).deg (𝒳.j.deg (a + n • 𝒳.X.pol)), c ∈ spanned 𝒳.j (G.H 0) (G.toH <| y ·) (a + n • 𝒳.X.pol + d) := by
  simp only [map_add, map_nsmul]
  have irr (i) := pol_mem 𝒳.X.polarises_pol i
  refine eventually_of_charts e (pullSystem 𝒳.X.coordinates 𝒳.j) 𝒳.ample _ (fun n => spanned 𝒳.j (G.H 0) (G.toH <| y ·) (a + n • 𝒳.X.pol + d))
    (fun n r c m => AddSubmonoid.closure_induction ?_ (by rw [map_zero]; exact zero_mem _) (fun _ _ _ _ => by rw [map_add]; exact add_mem) m)
    (fun n s c m => AddSubmonoid.closure_induction ?_ (by rw [smul_zero]; exact zero_mem _) (fun _ _ _ _ => by rw [smul_add]; exact add_mem) m) fun n c m s => ?_
  rotate_left
  · rintro _ ⟨f, m, l, i, rfl⟩
    exact AddSubmonoid.subset_closure ⟨f, m, r * l, i, by rw [map_smul, map_mul]; rfl⟩
  · rintro _ ⟨f, m, l, i, rfl⟩
    exact AddSubmonoid.subset_closure ⟨_, 𝒳.X.mul_mem (𝒳.X.coordinates.mem s) m (by module), l, i, by rw [map_mul, mul_smul]⟩
  obtain ⟨b, v, m, q⟩ := Mod.exists_mem_deg_toH_eq_pow_smul (M := G.toMod) (s := 𝒳.j.form (𝒳.X.coordinates.form s)) (𝒳.coordinate_mem s) m
  let P (v : G) := ∀ᶠ l : ℕ in atTop, 𝒳.j.ring (𝒳.X.coordinates.val s) ^ l • v ∈ spanned 𝒳.j G y (a + (n + b) • 𝒳.X.pol + d + l • 𝒳.X.pol)
  suffices P v by
    obtain ⟨l, h⟩ := this.exists
    refine ⟨l + b, ?_⟩
    rw [(by module : a + (n + (l + b)) • 𝒳.X.pol + d = a + (n + b) • 𝒳.X.pol + d + l • 𝒳.X.pol)]
    convert map_spanned G.toH h using 1
    rw [map_smul, pow_add, mul_smul]; exact congrArg _ q.symm
  have add (u v) (p : P u) (q : P v) : P (u + v) := (p.and q).mono fun _ h => by rw [smul_add]; exact add_mem h.1 h.2
  obtain ⟨r, hr, rfl⟩ := Mod.exists_preimage (evHom mem).mod m (onto v)
  refine Finset.sum_induction _ P add (by simp [P]) fun i _ => Mod.times_induction (M := 𝒳.Y.O) (mem_frees.1 hr i) (fun f m c => ?_) fun _ _ p q => by rw [map_add]; exact add _ _ p q
  refine (𝒳.exists_pow_mem (s := 𝒳.X.coordinates.form s) (irr s) (g := a + (n + b) • 𝒳.X.pol + d) (b := f) (by simpa [add_smul, add_assoc] using m)).mono fun l h => ?_
  rw [scal_tmul, smul_smul]
  refine Submodule.closure_induction (p := fun f _ => f • G.act c (y i) ∈ spanned 𝒳.j G y (a + (n + b) • 𝒳.X.pol + d + l • 𝒳.X.pol)) (by simp)
    (fun u v _ _ p q => by rw [add_smul u v]; exact add_mem p q) ?_ h
  rintro u _ ⟨f, m, rfl⟩
  exact AddSubmonoid.subset_closure ⟨f, m, u • c, i, by rw [map_smul, smul_assoc, smul_comm u]; rfl⟩

theorem eventually_chi_le [Algebra k F] [IsScalarTower k K F] {φ : R⟦X⟧ →ₐ[k] F} (var : φ .X = algebraMap K F (t default)) {p : Pres 𝒳.X R⟦X⟧ ι}
    (s : (p.map (𝒳.toSpecial R)).rep.IsSheaf) (e : (p.map (𝒳.toGeneric φ)).rep.IsSheaf) (a : 𝒳.X.G) : ∀ᶠ n : ℕ in atTop,
      chi (twist (𝒳.j.deg (a + n • 𝒳.X.pol)) (p.map (𝒳.toGeneric φ)).rep.cl) ≤ chi (twist (X := 𝒳.P) (a + n • 𝒳.X.pol) (p.map (𝒳.toSpecial R)).rep.cl) := by
  have h := (p.map (𝒳.toGeneric φ)).presents
  filter_upwards [𝒳.eventually_spanned e h.mem h.onto a, e.eventually 𝒳.ample (𝒳.j.deg a),
    𝒳.eventually_realModuleDim_le_chi_special var s (fun i => (Rep.toH _).mod.map_mem (h.mem i)) (h.holds.hom (Rep.toH _)) a] with n sp r le
  rw [← map_nsmul, ← map_add] at r
  rw [chi_twist_cl e, chi_twist_cl s, r.fine.chi]
  exact le sp

end GaussianCohomology.Lift.Family
