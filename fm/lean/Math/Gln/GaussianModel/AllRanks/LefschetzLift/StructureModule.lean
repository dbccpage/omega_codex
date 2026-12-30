import Gln.GaussianModel.AllRanks.Families.FilteredAlgebra
import Gln.GaussianModel.AllRanks.LefschetzLift.ThickAmbientSpaces
import Gln.GaussianModel.AllRanks.LefschetzLift.GenericPoints
import Gln.GaussianModel.AllRanks.LefschetzLift.AmbientSpaces

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Variety TensorProduct Toric
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} {X : Variety K E d} (m : Model X.toPads) (V : Blocks)

theorem exists_corankSubsystemsCover {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0, ∀ {A ι : Type} [Ring A] {ρ : ι → A →+* m.K'} {σ S} {f : X.F → A},
    (∀ i v, ρ i (f v) = m.ρ (UltraPower.diag late v)) → S.Countable ∧ m.S ⊆ S ∧ S ⊆ range odd ∧ IsSum S ρ σ →
    ∃ T : Set Site, T.Countable ∧ S ⊆ T ∧ T ⊆ range odd ∧
      ∀ (N : Finset X.F) μ, 1 ∈ N → 0 < μ → 1 - δ ≤ excess K μ (N : Set X.F) ∅ → Rich T (fun v : N => σ (f v)) ⊤ (δ * μ) ε := by
  classical
  obtain ⟨η, p, one, small⟩ : ∃ η > 0, η ≤ 1 ∧ 4 * η ≤ ε := ⟨min 1 (ε / 4), by positivity, by grind⟩
  refine ⟨η * η, by positivity, fun {A ι _ ρ σ S f} val ⟨c, l, sub, sum⟩ => ?_⟩
  obtain ⟨T, g, cT, le, sub, fix, apart⟩ := exists_copies c sub
  have off : range even ⊆ Tᶜ := (disjoint_halves.mono_right sub).subset_compl_right
  refine ⟨T, cT, le, sub, fun N μ mem pμ large => ?_⟩
  obtain few | many := le_total (η * μ) 1
  · intro w _ I h
    let e := LinearMap.single m.K'ᵐᵒᵖ (fun _ : N => m.K') ⟨1, mem⟩
    refine le_trans (le_trans ?_ ((Rk.real_map_left e ⊤ I).ge.trans (Rk.real_mono' le_top le_rfl))) (h.trans (by nlinarith))
    rw [Gauge.real, Gauge.real, ← Rk_push (φ := w) (by simp) ⊤ (I.comap e)]
    refine ENNReal.toReal_mono (Rk.ne_top _ _) (Rk.mono (by simp) (RIdeal.push_le _ |>.2 fun a n => ?_))
    obtain ⟨s, u, v, -, total, -, -, comm⟩ := sum
    have : σ (f 1) = 1 := by rw [← mul_one (σ _), ← total, Finset.mul_sum]; simp [← mul_assoc, ← (comm _ _).1, val]
    simpa [e, Pi.single_apply, apply_ite w, -Finset.univ_eq_attach, this] using mem_times (f := form (fun v : N => σ (f v)) w) (X := ⊤) (v := 1) (c := e a) n trivial
  have pn : 0 < ⌈η * μ⌉₊ := by positivity
  obtain ⟨q, low, inj⟩ := m.interpolates (Subtype.val : N → _) pn
  refine sum.rich le fun i e _ o comm => ?_
  simp only [val]
  refine (rich_img_of_injective (g := (g ·.1)) (c := fun a => m.ρ (UltraPower.diag late (emb K X.F (q a)))) pn le (fun _ => fix _) (apart.comp_of_injective Fin.val_injective)
    (fun _ => (m.ambient.lies (Nominal.lies _)).mono (union_subset_union l (by simpa))) (fun a => ?_) (by
      simpa only [map_mul] using inj (g ·.1) (fun _ t => fix _ _ (off ⟨t, rfl⟩)) fun _ _ n => (apart (Fin.val_injective.ne n)).mono (image_mono l) (image_mono l))
    o (fun v => val i v ▸ comm _) _).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  · convert (lies_ev (m.j (UltraPower.diag late (q a)))).mono off; rw [← m.ambient.const]; simp [emb, Consts.hom]
  specialize low μ pμ
  rw [Subtype.range_val_subtype] at low
  simp only [norm_hom, OpHom.rank_map]
  have a := Nat.le_ceil (η * μ)
  have b := Nat.ceil_lt_add_one (a := η * μ) (by positivity)
  have c := large.trans low
  generalize (⌈η * μ⌉₊ : ℝ) = n, ∑ a, ‖q a‖ = r at a b c
  have pn : 0 < n := by linarith
  have : η * η * μ / n ≤ η := by rw [div_le_iff₀ pn]; nlinarith
  rw [sub_div]
  obtain h | h := le_total n r; linarith [(one_le_div pn).2 h]
  rw [add_mul, inv_mul_eq_div, inv_mul_eq_div] at c
  nlinarith [(div_le_iff₀ pμ (a := 2 * η)).2 (h.trans (by linarith))]

variable [Algebra ℚ K]

scoped instance : Algebra ℚ m.K' := algebraAlong ℚ m.j

def atPoint (y : V.K →+* Scalar m.K') : (V.alg X.alg).A →+* m.K' :=
  (Algebra.TensorProduct.lift m.ρ.toRatAlgHom ((algebraMap _ m.K').comp y).toRatAlgHom fun _ _ => (Algebra.commutes ..).symm).toRingHom

@[simp] theorem atPoint_tmul (y a r) : atPoint m V y (a ⊗ₜ r) = m.ρ a * algebraMap _ _ (y r) := rfl

theorem isSpace_atPoint (y) : IsSpace (fun a => UltraPower.diag late (emb K X.F a)) (m.j.comp (UltraPower.diag late)) (atPoint m V y) m.S where
  const a := by rw [OpHom.comp_apply, ← m.ambient.const, atPoint_tmul]; simp [emb, Consts.hom]
  smul p q s r := by rw [atPoint_tmul, atPoint_tmul]; simp [m.ambient.smul p q]
  lies r o := lies_mul (m.ambient.lies o) (.of_fixed (smul_scalar · (y r)))

theorem hasPivots : HasPivots fun i : ℕ × _ => atPoint m V i.2 := fun z o =>
  let ⟨e, a, b, c, d, h⟩ := m.pivots z o
  ⟨e, a, b, c, d, fun i x => x.inductionOn (fun s r => (h s).mul_right (Algebra.commute_algebraMap_right (i.2 r) e))
    fun _ _ a b => by simpa only [map_add] using a.add_right b⟩

theorem mono_Γ : Monotone m.Γ := fun D D' l ξ n => by simpa using m.smul_mem (X.unit_mem (φ := 0) (D := D' - D) fun G => by simpa using l G) n

theorem exists_source : ∃ N : Source m.S fun i : ℕ × _ => atPoint m V i.2, N.chi = V.chi X.numbers.num ∘ₗ .mulLeft ℝ (Chow.ch (V.start 0)) := by
  classical
  have base : ExactFrom m.Γ 0 := .of_segments .zero (fun _ _ l => mono_Γ m l) fun D p => m.exact (by simpa using p)
  have e := V.exact_times base
  have c := V.counts_times (𝔤 := Rk) (χ := X.numbers.num) base fun P p => by simpa only [m.rank, X.Rk_Γ] using X.counts_Γ P p
  obtain ⟨Φ, val⟩ : ∃ Φ : (ℕ → m.K') ⊗[ℚ] V.K →ₗ[m.K'ᵐᵒᵖ] ℕ × (V.K →+* Scalar m.K') → m.K', ∀ x r i, Φ (x ⊗ₜ r) i = i.2 r • x i.1 :=
    ⟨AlgebraTensorModule.lift ⟨⟨fun x => AddMonoidHom.toRatLinearMap (.mk' (fun r i => i.2 r • x i.1) fun _ _ => by ext; simp [add_smul]),
      fun _ _ => by ext; exact smul_add ..⟩, fun _ _ => by ext; exact (smul_mul_assoc ..).symm⟩, fun _ _ _ => rfl⟩
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun z h =>
    let ⟨f, i⟩ := exists_point V K
    exists_points V (f := m.j.scalar.comp f) (m.j.scalar.injective.comp i) (fun y => .mk' (fun z k => Φ z (k, y)) fun _ _ => by simp [Pi.add_def])
      (fun _ _ _ => funext fun _ => val ..) fun _ => funext fun _ => congrFun h _
  refine ⟨⟨fun P => (V.times m.Γ (V.start 0 + P)).map Φ, ?_, ⟨.zero, fun p q l => Submodule.map_mono (e.le p q l), fun p q r => ?_, fun p q r => ?_⟩, _,
    fun {P} p => ?_, fun p => ?_, fun {P} p => ?_⟩, rfl⟩
  · rintro P Q a _ - - h ⟨z, k, rfl⟩
    refine ⟨_, add_left_comm P _ Q ▸ V.act_mem (𝒜 := X.alg) ((Module.toModuleEnd m.K'ᵐᵒᵖ (ℕ → m.K')).comp m.ρ) (fun _ _ => m.smul_mem) h k, funext fun i => ?_⟩
    refine a.inductionOn (fun a r => z.inductionOn (fun x s => ?_) (by simp +contextual only [map_add, Pi.add_apply, mul_add, implies_true]))
      (by simp +contextual only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul, implies_true])
    rw [V.act_tmul, val, val, atPoint_tmul, mul_assoc, ← Algebra.smul_def, smul_smul, mul_smul_comm, map_mul]; rfl
  · simp only [zero_add, e.sup_eq p q r, Submodule.map_sup, le_rfl]
  · simp only [zero_add, e.inf_eq p q r, Submodule.map_inf _ inj, le_rfl]
  · replace p := e.polytope.add p
    choose s gen o using m.generators
    refine ⟨(finite_shadow (V.start 0 + P)).toFinset.biUnion fun n => (s (slice (V.start 0 + P) n)).image fun x => Φ (x ⊗ₜ V.unit n), ?_, ?_⟩
    swap; · simp only [Finset.mem_biUnion, Finset.mem_image]; rintro _ ⟨n, -, x, k, rfl⟩ i; exact val .. ▸ ((o _ x k).apply i.1).of fun g e => by rw [smul_comm, e]
    refine le_antisymm (Submodule.span_le.2 fun _ h => ?_) (Submodule.map_le_iff_le_comap.2 fun z h => Blocks.times_induction h (zero_mem _) (fun _ _ => add_mem) fun n D _ l x k => ?_)
    · obtain ⟨n, a, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨x, k, rfl⟩ := Finset.mem_image.1 h
      rw [Finite.mem_toFinset] at a
      exact Submodule.mem_map_of_mem (Blocks.tmul_mem (isPolytope_slice p a) (slice_add_le p a) ((gen _).le (Submodule.subset_span k)))
    obtain ⟨a, l⟩ := (le_slice_iff p).2 l
    exact (Submodule.span_le (p := .comap (Φ ∘ₗ ⟨⟨(· ⊗ₜ V.unit n), fun _ _ => add_tmul ..⟩, fun _ _ => rfl⟩) (span _ _))).2 (fun x k =>
      Submodule.subset_span (Finset.mem_biUnion.2 ⟨n, (Finite.mem_toFinset _).2 a, Finset.mem_image_of_mem _ k⟩)) ((gen _).ge (mono_Γ m l k))
  · rw [← Submodule.map_bot Φ, Rk.map_eq inj, (c _ p).2, Chow.chernCharacter_add e.polytope.toric p.toric]; rfl
  replace p := e.polytope.add p
  have fin := finite_shadow (V.start 0 + P)
  have := fin.to_subtype
  obtain ⟨D, big⟩ := (fin.image (slice (V.start 0 + P))).bddAbove
  obtain ⟨n, seen⟩ := m.injective D
  let v (y : V.K →+* Scalar m.K') (a : shadow (V.start 0 + P)) := y (V.unit a)
  obtain ⟨_, sub, all⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Scalar m.K') (v '' univ)).1 (IsNoetherian.noetherian _)
  obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 sub
  refine ⟨.range n ×ˢ t, ?_⟩
  rintro _ ⟨z, h, rfl⟩ zero
  replace zero (y) (k : y ∈ t) : (fun k => Φ z (k, y)) = 0 := by
    refine seen _ (Blocks.times_induction h (by simp [← Pi.zero_def]) (fun _ _ a b => by simpa only [map_add] using! add_mem a b) fun a Δ _ l x k => ?_) fun i l => zero _ (by simp [l, k])
    obtain ⟨b, l⟩ := (le_slice_iff p).2 l
    convert Submodule.smul_mem _ (.op (algebraMap _ m.K' (y (V.unit a)))) (mono_Γ m (l.trans (big ⟨a, b, rfl⟩)) k)
    simp [val, Algebra.smul_def, Algebra.commutes]
  ext ⟨k, y⟩
  obtain ⟨c, sum⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 (Finset.coe_image (f := v) ▸ all.le (Submodule.subset_span ⟨y, trivial, rfl⟩))
  trans ∑ i ∈ t, c i • Φ z (k, i); swap; exact Finset.sum_eq_zero fun i n => smul_eq_zero_of_right _ (congrFun (zero i n) k)
  refine Blocks.times_induction h (by simp) (by simp +contextual [Finset.sum_add_distrib]) fun a Δ _ l x _ => ?_
  simpa [val, v, Finset.sum_smul, mul_smul] using congr($sum ⟨a, ((le_slice_iff p).2 l).1⟩ • x k).symm

end Grand.Lift
