import Gln.GaussianModel.Cohomology.Window.Ordinary
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Ordinary
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function CategoryTheory Filter
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {h : X.G}

abbrev lines (X : Variety k) (r : ℕ) (g : X.G) : X.Mod := .pi fun _ : Fin r => X.O.twist g

theorem exists_step (hh : X.Polarises h) (hg : X.Generated h) {M N : X.Mod} [Module.Finite X.A M] (u : M ⟶ N) (a : ℕ) :
    ∃ (b r : ℕ) (v : lines X r (-(b • h)) ⟶ M), a < b ∧ (∀ m, u (v m) = 0) ∧ X.ExactOn .univ v.hom u.hom := by
  obtain ⟨c, reg⟩ := (hh.eventually_regular (Mod.ker u) 0).exists
  obtain ⟨b, l, _, e⟩ := ((eventually_gt_atTop a).and (Mod.eventually_cover hh hg (0 + c • h))).exists
  obtain ⟨r, v, s⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 ((Mod.ker u).finite_deg (0 + c • h + b • h)))
  have z (m : Fin r → X.A) : u (Fintype.linearCombination X.A (fun i => (v i).1) m) = 0 := by simp [Fintype.linearCombination_apply]
  refine ⟨c + b, r, ⟨Fintype.linearCombination X.A fun i => (v i).1, fun m => ?_⟩, by omega, z, (exactOn_iff z).2 fun x _ m o => ?_⟩
  · rw [Fintype.linearCombination_apply]; exact sum_mem fun i _ => M.smul_mem' (Mod.mem_pi.1 m i) (s.le (Submodule.subset_span ⟨i, rfl⟩)) (by module)
  obtain ⟨t, n, q⟩ := notMem_supp_quot.1 ((e _ reg).1.supp_eq ▸ Set.notMem_empty x) (⟨m, o⟩ : Mod.ker u)
  obtain ⟨w, q⟩ := (Submodule.mem_span_range_iff_exists_fun X.A).1 <|
    (Mod.spanDeg_le (S := .span X.A (.range v))).2 (by rintro _ rfl m hm; exact Submodule.span_le_restrictScalars k X.A _ (s.ge hm)) q
  exact ⟨t, n, w, by simpa [Fintype.linearCombination_apply] using congr(($q).1)⟩

theorem exists_local_section {F Q : Type} [AddCommGroup F] [Module X.A F] [AddCommGroup Q] [Module X.A Q] [Module.Finite X.A Q] (f : X.FlatOn .univ Q)
    {π : F →ₗ[X.A] Q} (s : Surjective π) (x : X.Point) : ∃ z ∉ x.ideal, ∃ σ : Q →ₗ[X.A] F, ∀ q, π (σ q) = z • q := by
  have := f.free (Set.mem_univ x)
  have := Module.finitePresentation_of_finite X.A Q
  obtain ⟨g, e⟩ := Module.projective_lifting_property (x.stalkMap π) .id (SurjOn.of_surjective (S := .univ) s x trivial)
  obtain ⟨σ, a, q⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule x.ideal.primeCompl (LocalizedModule.mkLinearMap x.ideal.primeCompl F)
    (g.restrictScalars X.A ∘ₗ LocalizedModule.mkLinearMap _ Q)
  obtain ⟨b, q⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule x.ideal.primeCompl (LocalizedModule.mkLinearMap x.ideal.primeCompl Q) (π ∘ₗ σ) (a • .id) <| by
    ext m
    have e (m) : x.stalkMap π (g m) = m := congr($e m)
    simpa [Submonoid.smul_def, e, LocalizedModule.smul'_mk] using congr(x.stalkMap π ($q m))
  exact ⟨_, (b * a).2, b • σ, fun m => by simpa [Submonoid.smul_def, mul_smul] using congr($q m)⟩

omit [X.Projective] in
theorem exists_local_lift {l m n : ℕ} {b : (Fin l → X.A) →ₗ[X.A] Fin m → X.A} {a : (Fin m → X.A) →ₗ[X.A] Fin n → X.A} (e : X.ExactOn .univ b a) {p : ℕ}
    (t : (Fin p → X.A) →ₗ[X.A] Fin m → X.A) (z : ∀ v, a (t v) = 0) (x : X.Point) : ∃ z ∉ x.ideal, ∃ s : _ →ₗ[X.A] _, ∀ v, b (s v) = z • t v := by
  choose c n w q using fun i => (Point.exact_iff.1 (e x trivial)).2 _ (z (Pi.single i 1))
  refine ⟨∏ i, c i, x.ideal.primeCompl.prod_mem fun i _ => n i, Fintype.linearCombination X.A fun i => (∏ j ∈ .erase .univ i, c j) • w i,
    LinearMap.congr_fun (f := b ∘ₗ _) (g := (∏ i, c i) • t) ?_⟩
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  simp [q, smul_smul, Finset.prod_erase_mul]

variable (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R]

theorem ord_add {U V W : X.Mod} [Module.Finite X.A V] {f : U ⟶ V} {g : V ⟶ W} (z : ∀ m, g (f m) = 0) (e : X.ExactOn .univ f.hom g.hom) :
    ClassSpace.ord R V = ClassSpace.ord R (Mod.image f) + ClassSpace.ord R (Mod.image g) := by
  rw [ClassSpace.ord_of_isoOn (M := .image f) (Mod.lift (Mod.incl ..) g.hom.ker (by rintro ⟨_, m, rfl⟩; exact z m))]
  · exact (ClassSpace.isAdditive_ord R).exact (Mod.incl _ g.hom.ker) (Mod.lift g g.hom.range fun v => ⟨v, rfl⟩) ⟨.of_finite, by simp⟩ Subtype.val_injective
      (fun v => Subtype.ext_iff.trans ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨w, e⟩ => e ▸ w.2⟩) g.hom.surjective_rangeRestrict
  · exact .mk (.of_injective fun _ _ q => Subtype.ext congr(($q).1)) <| surjOn_iff.2 fun x _ v =>
      let ⟨a, n, m, q⟩ := (exactOn_iff z).1 e x trivial v.1 v.2; ⟨a, n, ⟨_, m, rfl⟩, Subtype.ext q⟩

theorem ord_lines (r : ℕ) (g : X.G) : ClassSpace.ord R (lines X r g) = r • ClassSpace.twist g 1 := by
  induction r with
  | zero => exact ((ClassSpace.isAdditive_ord R).null (V := lines X 0 g) fun (m : Fin 0 → X.A) => Subsingleton.elim 0 m ▸ zero_mem _).trans (zero_smul ..).symm
  | succ r ih =>
    rw [succ_nsmul', ← ih, ← ClassSpace.ord_O, ClassSpace.twist_ord]
    refine (ClassSpace.isAdditive_ord R).exact (V := lines X (r + 1) g) ⟨.single X.A (fun _ => X.A) 0, fun h => Mod.mem_pi.2 (Fin.cases h fun _ => zero_mem _)⟩
      ⟨.funLeft X.A X.A Fin.succ, fun h => Mod.mem_pi.2 fun _ => Mod.mem_pi.1 h _⟩ ⟨.of_finite, by simp⟩ (Pi.single_injective (M := fun _ => X.A) 0)
      (fun v => ⟨fun z => ⟨v 0, funext (Fin.cases rfl fun i => (congrFun z i).symm)⟩, by rintro ⟨a, rfl⟩; rfl⟩) (Fin.succ_injective r).surjective_comp_right

theorem exists_cplx [X.IsSmooth] (hh : X.Polarises h) (hg : X.Generated h) (N : X.Mod) [Module.Finite X.A N] (s : ℕ) : ∃ (C : Cplx X) (a : ℕ → ℕ), StrictMono a ∧
    (∀ j, C.deg j = -(a j • h)) ∧ (-1) ^ s • ClassSpace.ord R N - ClassSpace.ord R ((C.d 0 0).image X.O) ∈ Submodule.span ℤ (.range fun n : ℕ => ClassSpace.twist (-(n • h)) 1) := by
  choose b r v l z e using fun x : Σ (N : X.Mod) (a r : ℕ), lines X r (-(a • h)) ⟶ N => exists_step hh hg x.2.2.2 x.2.1
  obtain ⟨a, n, u, -, z₀, e₀⟩ := exists_step hh hg (0 : N ⟶ N) 0
  obtain ⟨a, n, u, d, mono, ⟨z₀, e₀⟩, ⟨z₁, e₁⟩, z, e⟩ : ∃ (a n : ℕ → ℕ) (u : lines X (n 0) (-(a 0 • h)) ⟶ N) (d : ∀ j, lines X (n (j + 1)) (-(a (j + 1) • h)) ⟶ lines X (n j) (-(a j • h))),
      StrictMono a ∧ ((∀ m, (0 : N ⟶ N) (u m) = 0) ∧ X.ExactOn .univ u.hom (0 : N ⟶ N).hom) ∧ ((∀ m, u (d 0 m) = 0) ∧ X.ExactOn .univ (d 0).hom u.hom) ∧
      (∀ j m, d j (d (j + 1) m) = 0) ∧ ∀ j, X.ExactOn .univ (d (j + 1)).hom (d j).hom :=
    let x (j : ℕ) : Σ (N : X.Mod) (a r : ℕ), lines X r (-(a • h)) ⟶ N := j.rec ⟨N, a, n, u⟩ fun _ x => ⟨_, _, _, v x⟩
    ⟨fun j => (x j).2.1, fun j => (x j).2.2.1, u, fun j => v (x j), strictMono_nat_of_lt_succ fun j => l (x j), ⟨z₀, e₀⟩, ⟨z (x 0), e (x 0)⟩,
      fun j => z (x (j + 1)), fun j => e (x (j + 1))⟩
  obtain ⟨p, dim⟩ := ((IsSmooth.out (X := X)).regular.perfect (M := N) (by simp)).bounded
  have flat (j) (l : p ≤ j) : X.FlatOn .univ (d j).hom.range := (dim.mono le_rfl p.le_succ).flatOn_range (F := fun j => Fin (n j) → X.A) (d := fun j => (d j).hom)
    (fun _ => flatOn_of_flat) (surjOn_iff.2 fun x _ m => (exactOn_iff z₀).1 e₀ x trivial m rfl) e₁ e l
  let M {l m : ℕ} (f : (Fin l → X.A) →ₗ[X.A] Fin m → X.A) := LinearMap.toMatrixRight' f
  have mul {l m n : ℕ} (f : (Fin l → X.A) →ₗ[X.A] Fin m → X.A) (g : _ →ₗ[X.A] Fin n → X.A) : M f * M g = M (g ∘ₗ f) := (LinearMap.toMatrixRight'_comp ..).symm
  have val {l m : ℕ} (f : (Fin l → X.A) →ₗ[X.A] Fin m → X.A) (i j) : M f i j = f (Pi.single i 1) j := rfl
  have mem (j p q) : M (d j).hom p q ∈ X.deg (-(a j • h) - -(a (j + 1) • h)) := X.O.mem_of_eq (Mod.mem_pi.1 ((d j).map_mem (g := a (j + 1) • h) (m := Pi.single p (1 : X.A))
    (Mod.mem_pi.2 fun i => by obtain rfl | n := eq_or_ne i p <;> simp [*, X.one_mem])) q) (by abel)
  have null (j) (l : p ≤ j) : X.irr ≤ (homotopic (M (d (j + 1 + 1)).hom) (M (d (j + 1)).hom)).radical := by
    have : X.Homog (homotopic (M (d (j + 1 + 1)).hom) (M (d (j + 1)).hom)) := .of_mod <| X.O.homog_of_proj fun g _ h =>
      let ⟨s, t, e, _⟩ := exists_homotopy (mem _) (mem _) h g; ⟨s, t, e⟩
    refine Ideal.top_mul X.irr ▸ zeros_subset_iff.1 fun x hx => False.elim ?_
    obtain ⟨c, hc, σ, q⟩ := exists_local_section (flat j l) (d j).hom.surjective_rangeRestrict x
    obtain ⟨c', hc', s, hs⟩ := exists_local_lift (e j) (c • .id - σ ∘ₗ (d j).hom.rangeRestrict)
      (fun v => (map_sub (d j).hom _ _).trans (sub_eq_zero.2 ((map_smul (d j).hom c v).trans congr(($(q ⟨_, v, rfl⟩)).1).symm))) x
    obtain ⟨c'', hc'', t, ht⟩ := exists_local_lift (e (j + 1)) ((c' * c) • .id - s ∘ₗ (d (j + 1)).hom) (fun v => by
      have : (d j).hom.rangeRestrict (d (j + 1) v) = 0 := Subtype.ext (z j v)
      simp [hs, this, mul_smul]) x
    refine x.isPrime.mul_notMem hc'' (x.isPrime.mul_notMem hc' hc) (hx ⟨M (c'' • s), M t, ?_⟩)
    rw [mul, mul]
    ext i j; simp [val, ht, Matrix.one_apply, Pi.single_apply, eq_comm, mul_sub]
  let L := Submodule.span ℤ (.range fun n : ℕ => ClassSpace.twist (-(n • h)) (1 : ClassSpace X R))
  have hL (r n : ℕ) : ClassSpace.ord R (lines X r (-(n • h))) ∈ L := by rw [ord_lines]; exact nsmul_mem (Submodule.subset_span (Set.mem_range_self n)) r
  have cls (j) : (-1) ^ (j + 1) • ClassSpace.ord R N - ClassSpace.ord R (Mod.image (d j)) ∈ L := by
    induction j with
    | zero =>
      convert neg_mem (hL (n 0) (a 0)) using 1
      rw [ord_add R z₀ e₀, ord_add R z₁ e₁, (ClassSpace.isAdditive_ord R).null (V := .image (0 : N ⟶ N)) (by rintro ⟨_, m, rfl⟩; exact zero_mem _)]; module
    | succ j ih => convert neg_mem (add_mem ih (hL (n (j + 1)) (a (j + 1)))) using 1; rw [ord_add R (z j) (e j)]; module
  let o := 2 * p + s + 1
  refine ⟨⟨fun j => n (o + j), fun j => -(a (o + j) • h), fun j => M (d (o + j)).hom, fun j => mem (o + j),
    fun j => (mul ..).trans ((congrArg M (LinearMap.ext (z (o + j)))).trans (map_zero _)), fun j => ?_⟩, fun j => a (o + j), fun _ _ l => mono (by omega), fun _ => rfl, ?_⟩
  · have := null (2 * p + s + j) (by omega)
    rwa [show 2 * p + s + j + 1 = o + j by omega] at this
  · convert cls o using 2
    · simp [o, pow_add]
    have r : rows X.A (M (d o).hom) = (d o).hom := LinearMap.pi_ext' fun i => LinearMap.ext_ring (by ext; simp [rows_apply, val, Pi.single_apply])
    exact ClassSpace.ord_congr (Mod.isoOf _ _ (.ofEq _ _ (congrArg LinearMap.range r)) fun g m hm => Mod.mem_pi.2 fun i => X.O.mem_of_eq (Mod.mem_pi.1 hm i) (by simp))

end GaussianCohomology.Window
