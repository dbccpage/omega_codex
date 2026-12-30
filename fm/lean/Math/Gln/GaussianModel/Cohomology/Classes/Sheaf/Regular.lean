import Gln.GaussianModel.Cohomology.Classes.Sheaf.CohomologyInDegree

namespace RamanujanBound.Variety.Rep
open CategoryTheory Function GaussianCohomology Filter

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {R : Type} [Ring R] [Algebra k R] {E F G : X.Rep R} {g h : X.G} {n : ℕ}

section
variable (V : Type) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]

theorem space_free (s : Space R V) (a : X.G) (i : ℕ) (g : X.G) : Space R (((X.freeOn R V a).H i).Part g) :=
  (space_times R V s (M := X.O) .of_finite i _).congr (twistH _ a i g).symm

omit [X.Projective] in
theorem degreeCohomology_freeOn_eq_bot {a : X.G} {i : ℕ} (z : X.O.cohomologyDegreePart i (g + a) = ⊥) : (X.freeOn R V a).cohomologyDegreePart i g = ⊥ :=
  ((X.O.times R V).degreeCohomology_twist_eq_bot_iff a).2 (degreeCohomology_times_eq_bot R V z)

theorem fine_free (s : Space R V) {a : X.G} (z : ∀ i, X.O.cohomologyDegreePart (i + 1) (g + a) = ⊥) : (X.freeOn R V a).Fine g :=
  .of (fun i => degreeCohomology_freeOn_eq_bot V (z i)) (space_free V s ..)

omit [X.Projective] in
theorem isFree_free (s : Space R V) (g : X.G) : (X.freeOn R V g).IsFree := ⟨V, _, _, _, ‹_›, s.1, s.2, g, .refl _⟩

variable [Module.Finite R V] [Module.Projective R V] {M : X.Mod}

theorem fine_times (c : X.Coherent M) (z : ∀ i, M.cohomologyDegreePart (i + 1) g = ⊥) : (M.times R V).Fine g :=
  .of (fun i => degreeCohomology_times_eq_bot R V (z i)) (space_times R V ⟨‹_›, ‹_›⟩ c 0 g)

theorem isSheaf_times (c : X.Coherent M) : (M.times R V).IsSheaf := by
  obtain ⟨n, h⟩ := eventually_atTop.1 (X.ample_pol.eventually_H_eq_bot c 0)
  exact ⟨_, n • X.pol, X.ample_pol, fun m => (fine_times V c (h (n + m) (by omega))).cast (by module)⟩

end

theorem IsFree.isSheaf (s : E.IsFree) : E.IsSheaf :=
  let ⟨V, _, _, _, _, _, _, g, e⟩ := s; e.symm.isSheaf ((isSheaf_times V (M := X.O) .of_finite).twist g)

theorem syzygy_of_null (z : X.Null E) (n : ℕ) : E.Syzygy n := by
  induction n with
  | zero => exact isSheaf_of_null z
  | succ n ih =>
    exact ⟨E, E, (Like.refl _).short z, ⟨Fin 0 → R, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 0,
      like_of_nulls z .of_subsingleton⟩, ih⟩

theorem IsFree.syzygy (s : E.IsFree) (n : ℕ) : E.Syzygy n := by
  cases n with
  | zero => exact s.isSheaf
  | succ n =>
    exact ⟨E, _, short_coker (𝟙 E) (.of_injective injective_id), s,
      syzygy_of_null ((Mod.surjOn_univ (𝟙 E.toMod)).1 (.of_surjective surjective_id)) n⟩

omit [X.Projective] in
theorem _root_.RamanujanBound.Variety.Ample.exists_system' (hh : X.Ample h) : ∃ (m w : ℕ) (S : X.System (Fin w)), m ≠ 0 ∧ S.deg = m • h := by
  obtain ⟨m, g, n⟩ := (hh.generated.and (eventually_ne_atTop 0)).exists
  obtain ⟨w, S, e⟩ := g.exists_fin
  exact ⟨m, w, S, n, e⟩

theorem _root_.RamanujanBound.Variety.Ample.eventually_ray {e : X.G} {M : X.Mod} (hh : X.Ample h) (he : X.Generated e ∨ X.Ample e) (c : X.Coherent M) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ m i : ℕ, M.cohomologyDegreePart (i + 1) (g + n • h + m • e) = ⊥ := by
  obtain ⟨N, gen, pos⟩ : ∃ N : ℕ, X.Generated (N • e) ∧ 0 < N :=
    he.elim (fun h => ⟨1, h.nsmul 1, one_pos⟩) fun h => (h.generated.and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_all.2 fun r : Fin N => hh.eventually_H_eq_bot_uniform c (g + r.1 • e) {N • e} (by simpa)] with n H m i
  convert H ⟨m % N, Nat.mod_lt _ pos⟩ ((m / N) • N • e) (nsmul_mem (AddSubmonoid.subset_closure (by simp)) _) i using 2
  conv_lhs => rw [← Nat.mod_add_div m N]
  module

noncomputable abbrev cover (E : X.Rep R) (d : X.G) : X.Rep R := X.freeOn R ((E.H 0).Part d) (-d)

theorem exists_cover {w : ℕ} (S : X.System (Fin w)) (hS : X.Ample S.deg) : ∃ m : ℕ, ∀ (R : Type) [Ring R] [Algebra k R] [RegularRing R] (E : X.Rep R) g,
    E.RegularFrom S.deg g → ∃ K : X.Rep R, K.Short (E.cover (g + w • S.deg)) E ∧ K.RegularFrom S.deg (g + m • S.deg) := by
  obtain ⟨m, H⟩ := (hS.eventually_ray (M := X.O) (.inr hS) .of_finite 0).exists
  refine ⟨w + m, fun R _ _ _ E g r => ?_⟩
  let v : E.cover (g + w • S.deg) ⟶ E.H 0 := (E.H 0).fromFree .id
  have reg : (E.toMod.H 0).Regular S.deg g := fun n => (r n).good
  have onto (n : ℕ) (l : w ≤ n) : Surjective (v.part (g + n • S.deg)) := fun x => mem_range_part.2 <|
    (Mod.spanDeg_le (M := E.toMod.H 0) (S := v.hom.range)).2 (by rintro _ rfl y hy; exact ⟨1 ⊗ₜ ⟨y, hy⟩, one_smul X.A y⟩) (reg.mem_spanDeg (r := w) (by simp) l x.2)
  have null := null_coker_of_ray (g := g + w • S.deg) v hS fun n => by rw [add_assoc, ← add_smul]; exact onto _ (by omega)
  refine ⟨ker v, (short_ker v (.of_null null)).congr (.refl _) (.refl _) E.like_H.symm, fun n => ?_⟩
  refine (fine_ker (u := fromKer v) (v := v) (g := g + (w + m + n) • S.deg) (.ker null) (fine_free _ ((r w).space 0) fun i => ?_)
    (E.like_H.fine (r _)) fun c => ?_).cast (by module)
  · convert H n i using 2; module
  · obtain ⟨x, rfl⟩ := ((bijective_toCohomology_part (r _).good).2.comp (onto _ (by omega))) c
    exact ⟨(toH _).part _ x, rfl⟩

theorem exists_syzygies {w : ℕ} (S : X.System (Fin w)) (hS : X.Ample S.deg) (g : X.G) : ∃ d : ℕ → X.G,
    ∀ (R : Type) [Ring R] [Algebra k R] [RegularRing R] (E : X.Rep R), E.RegularFrom S.deg g →
      ∃ K : ℕ → X.Rep R, K 0 = E ∧ (∀ j, (K (j + 1)).Short ((K j).cover (d j)) (K j)) ∧ ∀ j, (K j).RegularFrom S.deg (d j) := by
  obtain ⟨m, H⟩ := exists_cover S hS
  refine ⟨fun j => g + (j * m) • S.deg + w • S.deg, fun R _ _ _ E r => ?_⟩
  have : Nonempty (X.Rep R) := ⟨E⟩
  choose! T s t using H R
  let K (j : ℕ) : X.Rep R := j.rec E fun j K => T K (g + (j * m) • S.deg)
  have reg (j : ℕ) : (K j).RegularFrom S.deg (g + (j * m) • S.deg) := by
    induction j with
    | zero => exact r.cast (by simp)
    | succ j ih => exact (t _ _ ih).cast (by module)
  exact ⟨K, rfl, fun j => s _ _ (reg j), fun j => (reg j).add w⟩

variable [RegularRing R]

theorem IsSheaf.space (s : E.IsSheaf) (i : ℕ) (g : X.G) : Space R ((E.H i).Part g) := by
  obtain ⟨h, a, hh, r⟩ := s
  obtain ⟨m, w, S, n, e⟩ := hh.exists_system'
  obtain ⟨d, H⟩ := exists_syzygies S (e ▸ hh.nsmul n) a
  obtain ⟨K, rfl, s, r⟩ := H R E (e ▸ r.nsmul m)
  exact space_of_resolution s (fun j i => space_free _ ((r j).fine.space 0) _ i g) 0 i

theorem IsSheaf.finite (s : E.IsSheaf) (i : ℕ) (g : X.G) : Module.Finite R ((E.H i).Part g) := (s.space i g).1
theorem IsSheaf.projective (s : E.IsSheaf) (i : ℕ) (g : X.G) : Module.Projective R ((E.H i).Part g) := (s.space i g).2
theorem IsSheaf.fine (s : E.IsSheaf) (z : ∀ i, E.cohomologyDegreePart (i + 1) g = ⊥) : E.Fine g := .of z (s.space 0 g)

theorem eventually_regularFrom' {h' e : X.G} (hh : X.Ample h) (hh' : X.Ample h') (he : X.Generated e ∨ X.Ample e) (g a : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : Type) [Ring R] [Algebra k R] [RegularRing R] (E : X.Rep R), E.RegularFrom h g → E.RegularFrom e (a + n • h') := by
  obtain ⟨m, w, S, n, q⟩ := hh.exists_system'
  obtain ⟨d, H⟩ := exists_syzygies S (q ▸ hh.nsmul n) g
  filter_upwards [eventually_all.2 fun j : Fin X.width => hh'.eventually_ray (M := X.O) he .of_finite (a - d j)] with n z R _ _ _ E r l
  obtain ⟨K, rfl, s, -⟩ := H R E (q ▸ r.nsmul m)
  refine (r.isSheaf hh).fine (degreeCohomology_eq_bot_of_resolution s fun j hj i => degreeCohomology_freeOn_eq_bot _ ?_)
  convert z ⟨j, hj⟩ l i using 2; module

theorem eventually_regularFrom {h' e : X.G} (hh : X.Ample h) (hh' : X.Ample h') (he : X.Generated e ∨ X.Ample e) (g a : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R), E.RegularFrom h g → E.RegularFrom e (a + n • h') :=
  (eventually_regularFrom' hh hh' he g a).mono fun _ H R _ _ _ _ => H R

theorem IsSheaf.eventually_ray {e : X.G} (s : E.IsSheaf) (hh : X.Ample h) (he : X.Generated e ∨ X.Ample e) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, E.RegularFrom e (g + n • h) :=
  let ⟨_, a, ha, r⟩ := s; (eventually_regularFrom' ha hh he a g).mono fun _ H => H R E r

theorem IsSheaf.eventually (s : E.IsSheaf) (hh : X.Ample h) (g : X.G) : ∀ᶠ n : ℕ in atTop, E.RegularFrom h (g + n • h) :=
  s.eventually_ray hh (.inr hh) g

theorem IsSheaf.eventually_fine (s : E.IsSheaf) : ∀ᶠ n : ℕ in atTop, E.Fine (n • X.pol) :=
  (s.eventually X.ample_pol 0).mono fun _ r => r.fine.cast (by simp)

omit [RegularRing R] [X.Projective] in
theorem isSheaf_of_eventually (hh : X.Ample h) (H : ∀ᶠ n : ℕ in atTop, E.Fine (n • h)) : E.IsSheaf :=
  let ⟨n, H⟩ := eventually_atTop.1 H; ⟨h, n • h, hh, fun m => (H (n + m) (by omega)).cast (by module)⟩

theorem Short.isSheaf₂ (s : E.Short F G) (a : E.IsSheaf) (b : G.IsSheaf) : F.IsSheaf :=
  isSheaf_of_eventually X.ample_pol ((a.eventually_fine.and b.eventually_fine).mono fun _ h => s.fine₂ h.1 h.2)

theorem Short.isSheaf₃ (s : E.Short F G) (a : E.IsSheaf) (b : F.IsSheaf) : G.IsSheaf :=
  isSheaf_of_eventually X.ample_pol ((a.eventually_fine.and b.eventually_fine).mono fun _ h => s.fine₃ h.1 h.2)

theorem IsSheaf.eventually_eq_zero (s : G.IsSheaf) (u : G.H 0 ⟶ F) (z : X.Null F) : ∀ᶠ n : ℕ in atTop, ∀ c ∈ G.cohomologyDegreePart 0 (n • X.pol), u c = 0 := by
  obtain ⟨m, r⟩ := (s.eventually X.ample_pol 0).exists
  obtain ⟨w, x, span⟩ := (r X.width).finite.exists_fin
  choose p hp using fun j => mem_torsion_iff_pow.1 (z (u (x j).val))
  obtain ⟨N, H⟩ := eventually_atTop.1 (eventually_all.2 fun j => X.polarises_pol.eventually_mem_pow 0 (p j))
  refine eventually_atTop.2 ⟨m + X.width + N, fun n l c hc => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  have hc : c ∈ (G.toMod.H 0).deg (0 + m • X.pol + (X.width + N + n) • X.pol) := Mod.mem_of_eq (G.toMod.H 0) hc (by module)
  refine Mod.mem_span_deg (G.toMod.H 0) (V := u.hom.ker.restrictScalars k) (fun y : (G.H 0).Part (0 + m • X.pol + X.width • X.pol) => y.2) hc
    (Submodule.span_mono ?_ (Mod.Regular.mem_spanDeg (S := X.coordinates) (r := X.width) (fun n => (r n).good) (by simp) (by omega) hc)) fun y a ha => ?_
  · rintro y ⟨_, rfl, hy⟩; exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (span.ge (Submodule.mem_top (x := y)))
  have (j : Fin w) : a • u (x j).val = 0 := hp j a (H (N + n) (by omega) j a (X.O.mem_of_eq ha (by module)))
  change u _ = 0
  simp only [Part.val_sum, map_smul, map_sum, Part.val_smul, Finset.smul_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [u.comm, ← map_smul, this, map_zero]

theorem Short.isSheaf₁ (s : E.Short F G) (a : F.IsSheaf) (b : G.IsSheaf) : E.IsSheaf := by
  obtain ⟨E, F, G, u, v, s, x, y, z⟩ := s
  have t := ShortExact.of_exact (X := X) s.inj s.exact s.surj
  refine x.symm.isSheaf (isSheaf_of_eventually X.ample_pol ?_)
  filter_upwards [(y.isSheaf a).eventually_fine, (z.isSheaf b).eventually_fine, (z.isSheaf b).eventually_eq_zero (delta t 0) (X.null_H E 0)]
    with n a b z
  exact fine_ker t a b fun c => ((Rep.long t _).bδ 0 c).1 (Part.ext (z _ c.2))

theorem IsSheaf.pi {ι : Type} [Finite ι] {L : ι → X.Rep R} (s : ∀ i, (L i).IsSheaf) : (pi L).IsSheaf := by
  classical
  have := Fintype.ofFinite ι
  exact pi_induction L (fun _ => IsSheaf) (fun _ => isSheaf_of_null) fun _ i _ _ _ t a => t.isSheaf₂ a (s i)

theorem Syzygy.isSheaf (s : E.Syzygy n) : E.IsSheaf := by
  induction n generalizing E with
  | zero => exact s
  | succ n ih => exact let ⟨_, _, s, l, q⟩ := s; s.isSheaf₁ l.isSheaf (ih q)

theorem Syzygy.mono {m : ℕ} (s : E.Syzygy n) (l : m ≤ n) : E.Syzygy m := by
  induction m generalizing E n with
  | zero => exact s.isSheaf
  | succ m ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact let ⟨_, _, s, f, q⟩ := s; ⟨_, _, s, f, ih q (by omega)⟩

variable {K L : ℕ → X.Rep R}

theorem fine_of_resolution (s : ∀ j, (K (j + 1)).Short (L j) (K j)) (l : ∀ j, (L j).IsSheaf) (f : ∀ j < X.width, (L j).Fine g) : (K 0).Fine g :=
  .of (degreeCohomology_eq_bot_of_resolution s fun j h => (f j h).higher) (space_of_resolution s (fun j i => (l j).space i g) 0 0)

theorem isSheaf_of_resolution (s : ∀ j, (K (j + 1)).Short (L j) (K j)) (l : ∀ j, (L j).IsSheaf) (j : ℕ) : (K j).IsSheaf :=
  isSheaf_of_eventually X.ample_pol <| (eventually_all.2 fun i : Fin X.width => (l (j + i)).eventually_fine).mono fun _ H =>
    fine_of_resolution (K := fun i => K (j + i)) (fun i => s (j + i)) (fun _ => l _) fun i h => H ⟨i, h⟩

end RamanujanBound.Variety.Rep
