import Gln.GaussianModel.ArthurParameters.Tower.Matching.FormalSections
import Gln.GaussianModel.ArthurParameters.Tower.Matching.LocalEquations
import Gln.GaussianModel.ArthurParameters.Tower.Matching.Density

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety Average GrMod Spectator Filter Function

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {r b j j₀ l m : ℕ} {𝔏 ℜ : (base k r).Alg}

theorem size_twist_le {N : Spectator.Sheaf 𝔏} {s : ℝ} (h : ∀ i ≤ b + j₀, Module.finrank k (N.mod.deg (i : ℤ)) ≤ s) (le : j ≤ j₀) :
    (N.twist j).size b ≤ (b + 1) * s :=
  (Finset.sum_le_sum fun i m => h (i + j) (add_le_add (Finset.mem_range_succ_iff.1 m) le)).trans (by simp)

theorem Solves.elements {R ι κ α : Type} [Ring R] [Fintype α] {X : ModuleCat.{0} R} {Y : ι → ModuleCat R} {Z : κ → ModuleCat R} {σ : α → κ → ι} {u : ∀ i, X ⟶ Y i}
    {v : ∀ a k, Y (σ a k) ⟶ Z k} (S : Solves σ u v) (y : ∀ i, Y i) : (∀ k, ∑ a, (v a k).hom (y _) = 0) ↔ ∃ x, ∀ i, (u i).hom x = y i := by
  refine ⟨fun z => ?_, fun ⟨x, q⟩ g => by simpa [← q] using congr($(S.zero g).hom x)⟩
  obtain ⟨x, q⟩ := S.lift (fun g => ModuleCat.ofHom (.toSpanSingleton R _ (y g))) fun g => by ext; simpa using z g
  exact ⟨x.hom 1, fun g => by simpa using congr($(q g).hom 1)⟩

section

variable {N : BimoduleSheaf 𝔏 ℜ} {s : ℝ} (W : Network N (b + j₀) l m s)

@[reducible] def net : Net l := ⟨W.G, W.σ⟩

variable (j) in
@[reducible] def jetHom (μ : Fin m) (g) : N.twist j ⟶ (W.J g).twist 0 := (W.jet j μ g).twist j 0

variable (le : j ≤ j₀)
include le

theorem short : Sheaf.Short (.Iic b) (W.ker.twist j j) (W.quot.twist j j) :=
  have h (i) (m : i ≤ b) := W.short (i + j) (add_le_add m le)
  ⟨⟨Sheaf.hom_ext W.quot_ker, fun i m _ d z => (h i m).1.injOn d (zero_mem _) (z.trans (map_zero W.ker.hom).symm), fun i m _ d z => (h i m).1.surjOn ⟨d, z⟩⟩,
    fun i m _ d => (h i m).2 d⟩

variable {P : Variety k} [P.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ]
  {B : P.Params} [B.Good π.I] {R : Roots B} {β : B.generic.CMBound} {d : P.Point → P.Mod → ℝ} {w : ℝ} {C : LenCat K} (L : Lifts π 𝒞 R 𝔏 β b d w C)

theorem solves_formal (e) (y : ∀ g, (FreydMitchellEmbedding C).obj (((formal L).obj ((W.U g).twist j)).obj e)) : (∀ g, ∑ a, ap (((formal L).map ((W.glue a g).twist j j)).app e) (y _) = 0) ↔
    ∃ x, ∀ g, ap (((formal L).map ((W.res g).twist j j)).app e) x = y g := by
  have h (i) (m : i ≤ b) := W.exact (i + j) (add_le_add m le)
  have exact {X M N} {u : X ⟶ M} {v : M ⟶ N} := leftExact_formal L (u := u) (v := v)
  have : (formal L).Additive := inferInstance
  generalize formal L = Φ at *
  have S := solves_map (Φ ⋙ eval _ _ e ⋙ FreydMitchellEmbedding C) (fun h => leftExact_map (leftExact_iff.1 (exact h) e) (FreydMitchellEmbedding C)) (Y := fun g => (W.U g).twist j)
    (W.σ ·) (fun g => (W.res g).twist j j) (fun a g => (W.glue a g).twist j j) W.glue_res
    (fun i m x d z => (h i m).injOn d (zero_mem _) (funext fun g => (z g).trans (map_zero (W.res g).hom).symm))
    (fun i m y d z => ((h i m).surjOn (a := y) fun g => ⟨d g, z g⟩).imp fun _ => .imp_right congrFun)
  exact S.elements y

theorem detects_formal (e x) (z : ∀ μ g, ap (((formal L).map (jetHom j W μ g)).app e) x = 0) : x = 0 := by
  let f := Sheaf.lift fun i : Fin m × W.G => jetHom j W i.1 i.2
  have := mono_sat (horizontal B π.I) <| (mono_iff _).2 <| L.mono (f := f) fun i m x d z => W.detects j i (add_le_add m le) x d fun μ g => congrFun z (μ, g)
  refine (map_eq_zero_iff (ap (((formal L).map f).app e)) ((ModuleCat.mono_iff_injective _).1 inferInstance)).1 ?_
  have : f = ∑ i : Fin m × W.G, jetHom j W i.1 i.2 ≫ Sheaf.single (fun i : Fin m × W.G => (W.J i.2).twist 0) i :=
    (f ≫= Sheaf.total _).symm.trans (Preadditive.comp_sum ..)
  rw [this, Functor.map_sum, sum_app, ap_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [Functor.map_comp, comp_app, ap_comp, z, map_zero]

end

variable {P : Variety k} [P.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} (𝒞 : Colours Ω) [𝒞.Invariant Γ]
  {B : P.Params} [B.Good π.I] (R : Roots B) (β : B.generic.CMBound) (d : P.Point → P.Mod → ℝ) {z : P.Point} (hz : Maximal (· ∈ horizontal B π.I) z)

@[reducible] def patch (e : ℕ) : π.Patch := ⟨π.closure z hz.1.1 1, z.ideal ^ (e + 1), (zeros_pow e.succ_ne_zero).trans_le Covering.base_closure.ge⟩

variable (𝔏 ℜ b j₀ l m) in
theorem exists_gives (S : Finset P.G) (s : ℝ) : ∃ (e : ℕ) (Δ : Finset Γ) (c : ℝ), ∀ {K : Type} [Field K] [Algebra k K] {C : LenCat K} {w} {N : BimoduleSheaf 𝔏 ℜ}
    (W : Network N (b + j₀) l m (s * w)) (L : Lifts π 𝒞 R 𝔏 β b d w C), 0 < w → ∀ a ∈ S, (∀ N, Injective (ap ((toJets L (patch hz e) N).app a))) ∧
      (∀ g, (((jets L (patch hz e)).obj ((W.J g).twist 0)).obj a).density ≤ c / Fintype.card W.G) ∧
      ∀ j ≤ j₀, (net W).Gives Δ (c / Fintype.card W.G) (fun g => ((jets L (patch hz e)).obj ((W.J g).twist 0)).obj a)
        fun μ g => ((formal L).map (jetHom j W μ g)).app a ≫ (toJets L (patch hz e) _).app a := by
  classical
  choose σ out split using fun x : horizontal B π.I => exists_section β π.I x.2
  obtain ⟨T, av⟩ := Avoids.exists_finset (s := σ) fun x h => ⟨_, out ⟨x, h⟩⟩
  obtain ⟨w₀, unit⟩ := av z hz.1
  obtain ⟨D, mem⟩ : ∃ D : Finset P.G, ∀ a ∈ S, a ∈ D ∧ ∀ w : T, (σ w).deg + a ∈ D ∧ ∀ v : T, (σ v).deg + ((σ w).deg + a) ∈ D :=
    have big (a : P.G) : ∀ᶠ D : Finset P.G in atTop, a ∈ D := by simpa using eventually_ge_atTop ({a} : Finset _)
    (S.eventually_all.2 fun a _ => (big _).and (eventually_all.2 fun _ => (big _).and (eventually_all.2 fun _ => big _))).exists
  obtain ⟨e, mono⟩ := ((tendsto_add_atTop_nat 1).eventually (D.eventually_all.2 fun a _ => B.eventually_mono_jet β π.I a hz.1)).exists
  choose Δ κ _ V defined using fun a => B.exists_defined β a (onPatch (patch hz e)) (P.O.toQuot (patch hz e).J) (n := e + 1)
    ((Ideal.pow_right_mono hz.1.1 _).trans (Submodule.ker_mkQ _).ge)
  choose M dens using exists_density_le β (π := π) fun x V => |d x V|
  obtain ⟨c, pos, all⟩ := ((eventually_ge_atTop 0).and
    (D.eventually_all.2 fun a _ => (eventually_ge_atTop (M (onPatch (patch hz e)) a)).and (eventually_ge_atTop (∑ i, M (V a i) a)))).exists
  refine ⟨e, insert 1 (D.biUnion Δ), (Fintype.card T + Fintype.card (Fin m × T × T) + 1) * ((b + 1) * |s| * c), fun {K _ _ C w N} W L hw a ha => ?_⟩
  obtain ⟨t, nonneg, eq⟩ : ∃ t, 0 ≤ t ∧ (b + 1) * |s| / Fintype.card W.G = t := ⟨_, by positivity, rfl⟩
  rw [mul_div_assoc, mul_div_right_comm, eq, add_one_mul]
  have small {g F} (i : F ∈ [W.U g, W.V g, W.J g]) {j} (le : j ≤ j₀) (V a) : ((L.col (F.twist j)).space V a).density ≤ t * M V a := by
    have size : (F.twist j).size b / w ≤ t := by
      grw [size_twist_le (W.small g F i) le, le_abs_self s, ← eq]; exact le_of_eq (by field_simp)
    refine dens V a _ (L.generic _) fun x z V o A => (L.dense _ x z V o A).trans (mul_le_mul_of_nonneg_right ?_ (by simp))
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by unfold Sheaf.size; positivity)).trans (by gcongr)
  have inj {a} (i : a ∈ D) (N) : Injective (ap ((toJets L (patch hz e) N).app a)) :=
    have : Mono ((toJets L (patch hz e) N).app a) :=
      mono a i (L.generic N) (z.ideal ^ (e + 1)) (supp_quot_ring.ge.trans (onPatch (patch hz e)).supp_subset) Point.le_near
    (ModuleCat.mono_iff_injective _).1 ((FreydMitchellEmbedding C).map_mono _)
  have thin {g F} (i : F ∈ [W.U g, W.V g, W.J g]) {j} (le : j ≤ j₀) {a} (h : a ∈ D) : (((jets L (patch hz e)).obj (F.twist j)).obj a).density ≤ t * c :=
    (small i le (onPatch (patch hz e)) a).trans (mul_le_mul_of_nonneg_left (all a h).1 nonneg)
  obtain ⟨first, mem⟩ := mem a ha
  refine ⟨inj first, fun g => le_add_of_nonneg_of_le (by positivity) (thin (g := g) (by simp) j₀.zero_le first),
    fun j le => .mono ?_ le_rfl (le_add_of_nonneg_right (by positivity))⟩
  refine (net W).gives (Φ := formal L) (Ψ := jets L (patch hz e)) (U := fun g => (W.U g).twist j) (toJets L _) (toJets_natural L _) (W.quot.twist j j)
    (fun g => (W.res g).twist j j) (fun a g => (W.glue a g).twist j j) (jetHom j W)
    (fun μ g => let ⟨f, q⟩ := W.jet_quot j μ g; ⟨f.twist j 0, Sheaf.hom_ext q⟩) (saturated ..) av (Finset.mem_insert_self ..) (by positivity) (fun v x => ?_)
    (solves_formal W le L) (detects_formal W le L) w₀ (fun g => ?_) (fun g v => ⟨inj (mem v).1 _, thin (g := g) (by simp) le (mem v).1⟩)
    (fun g u v => ⟨inj ((mem v).2 u) _, thin (g := g) (by simp) j₀.zero_le ((mem v).2 u)⟩) fun g v => ?_
  · obtain ⟨s, q⟩ := split v (onto L (short W le)) (FreydMitchellEmbedding C)
    have := congrArg (part _ (FreydMitchellEmbedding C) ((σ v).deg + a)) ((q (GrMod.of _ _ a x)).trans (smul_of _ _ (σ v).mem rfl x))
    exact ⟨_, (part_modMap ..).symm.trans (this.trans (part_of ..))⟩
  · refine (isIso_iff_of_reflects_iso _ (Coloured.forget 𝒞 C)).1 <| Stage.isIso_act (by simpa using (σ w₀).mem) <|
      Stage.bijective_smul ((lifted L _).saturated (onPatch (patch hz e))) (σ w₀) fun y h i => ?_
    obtain ⟨s, m, n⟩ := exists_form (I := z.ideal) (J := y.ideal) fun l => unit (hz.2 h l i)
    have : s.val ^ (e + 1) • (.id : P.O.quot (patch hz e).J →ₗ[P.A] _) = 0 := Submodule.linearMap_qext _ (LinearMap.ext_ring
      ((Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_right 1 _ (Ideal.pow_mem_pow m _))))
    have _ : ((L.E.obj ((W.J g).twist 0)).tensor (P.O.quot (patch hz e).J)).IsRegular := (L.col _).regular.out _ (onPatch (patch hz e)).supp_subset
    have := congrArg (L.E.obj ((W.J g).twist 0)).secLin this
    rw [secLin_smul, secLin_id, secLin_zero] at this
    exact ⟨s ^ (e + 1), mt (y.isPrime.mem_of_pow_mem _) n, LinearMap.congr_fun this⟩
  obtain ⟨U, U', f, q, sum, loc, _, u, fac⟩ := defined ((σ v).deg + a) (L.col ((W.U g).twist j)) (L.generic _)
  replace sum := sum.trans <| (Finset.sum_le_sum fun i _ => small (g := g) (by simp) le _ _).trans <|
    (Finset.mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left (all _ (mem v).1).2 nonneg)
  refine ⟨U, (ap f · = 0), u, by linarith [U'.density_nonneg], .mono ⟨U', f, le_rfl, loc, fun _ => .rfl⟩
    ((D.subset_biUnion_of_mem Δ (mem v).1).trans (Finset.subset_insert ..)) (by linarith [U.density_nonneg]) fun _ => .rfl, fun y => ?_⟩
  have ex (x) : ap f x = 0 ↔ ∃ k, ap (kernel.ι f) k = x := (exact_iff_elements (FreydMitchellEmbedding C) _).1 (ShortComplex.exact_kernel f) x
  simp only [ex, exists_exists_eq_and]
  exact ((ModuleCat.epi_iff_surjective ((FreydMitchellEmbedding C).map q)).1 inferInstance).exists.trans
    (exists_congr fun x => ((ap_comp ..).symm.trans ((congrArg (ap · x) fac).trans (ap_comp ..))).congr_left)

end

end ArthurParameters.Tower.Match
