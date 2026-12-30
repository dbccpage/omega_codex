import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.ApproximateConjugacy
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.LatticeCoordinateChange

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound RamanujanBound.Axes Filter Topology Finset Seeds PartialClassEmbedding Tests.Filtration Robustness.Hodge
open Model.Over (hasBasis_nearby eventually_mem_nearby)
open scoped ENNReal NNReal

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {D : P → ℝ} {H : (convex P).Convex}

local notation "𝔽" => X.self.Fn
local notation "𝐡" => Tests.Space.polar H

theorem terms_nearby (c : IsConvex D) : Tendsto (fun p => X.self.embed (p.1 p.2)) ((comap mk₂ (X.self.nearby D)).curry iteratedPairUltrafilter) (X.self.nearby D) := by
  refine Model.Over.nearby_of_fractions c fun U u V v ε pos => ?_
  obtain ⟨t, u, v, z, small⟩ := ((eventually_mem_nearby convex_zero X.isConvex_first u).and ((eventually_mem_nearby c X.isConvex_first v).and
    (Ioo_mem_nhdsGT (half_pos pos)))).exists
  have cv := convex_first X z.le
  refine eventually_curry_iff.2 ((tendsto_comap.eventually ((hasBasis_nearby D).mem_of_mem z)).mono fun w ⟨τ, a, β, b, large, near⟩ => ?_)
  obtain ⟨⟨σ, e⟩, γ, f⟩ := And.intro (mk₂_surjective (X.self.fn τ)) (mk₂_surjective (X.self.fn β))
  rw [← e, ← f, ← map_mul, ← map_sub] at near
  filter_upwards [(mk_mem_secs' cv).1 (mem_secs_of_mem_self_secs cv ⟨_, a, e.symm⟩) (zero_add (t • X.first) ▸ u),
    (mk_mem_secs' (Divisors.add_mem c cv)).1 (mem_secs_of_mem_self_secs (Divisors.add_mem c cv) ⟨_, b, f.symm⟩) v, (tendsto_mk₂ _).eventually_le_const (near.trans_lt small),
    (tendsto_mk₂ σ).eventually_const_le (u := 1 - ε / 2) (by rw [e]; linarith)] with i u v near large
  obtain ⟨r, h⟩ := OpField.regular (σ i)
  have inv : ‖1 - σ i * r‖ ≤ ε / 2 := by rw [rank_one_sub (by rw [← mul_assoc, h]), rank_mul_quasi h]; linarith
  refine ⟨_, u, _, v, X.self.embed r, ?_, .inl ?_⟩
  · rw [← map_mul, ← map_one X.self.embed, ← map_sub, OpHom.rank_map, norm_sub_rev]; linarith
  · rw [← map_mul, ← map_sub, OpHom.rank_map, show w i - γ i * r = w i * (1 - σ i * r) + (w * σ - γ) i * r by simp [mul_sub, sub_mul, mul_assoc]]
    exact (norm_add_le ..).trans ((add_le_add ((rank_mul_le_right ..).trans inv) ((rank_mul_le_left ..).trans near)).trans (add_halves ε).le)

theorem exists_solution [Fintype ι] (c : IsConvex D) {w : 𝔽} {z : ι → 𝔽} {s : ι → _} (m : ∀ j, s j ∈ X.self.wideSec D) (e : ∑ j, s j * termwise X (z j) = termwise X w) :
    ∃ s : ι → 𝔽, (∀ j, s j ∈ secs X D) ∧ ∑ j, s j * z j = w := by
  obtain ⟨⟨w, rfl⟩, z, rfl⟩ := And.intro (mk₂_surjective w) (mk₂_surjective.comp_left z)
  choose a eq lim using fun j => (Model.Over.mem_wideSec c).1 (m j)
  have term (z) : termwise X (mk₂ z) = mk₃ (X.self.embed <| z <| outer ·) := by simp [termwise, mk₃_apply, mk₂_apply, outer]
  simp only [← eq, Function.comp_apply, term, ← map_mul, ← map_sum] at e
  have : (X.self.nearby D).IsCountablyGenerated := ((hasBasis_nearby D).to_hasBasis (p' := fun _ : ℕ => True)
    (fun _ p => (exists_nat_one_div_lt p).imp fun n l => ⟨trivial, fun _ => Model.Over.IsNearly.mono l.le le_rfl⟩)
    (s' := fun n => {a | X.self.IsNearly (1 / (n + 1)) D a}) fun _ _ => ⟨_, by positivity, le_rfl⟩).isCountablyGenerated
  obtain ⟨s, t⟩ := Free.exists_tendsto (l := iteratedPairUltrafilter) (ℓ := (.pi fun _ : ι => X.self.nearby D) ×ˢ 𝓝 0)
    (fun q (s : ι → X.F) => ((X.self.embed <| s ·), ‖∑ j, s j * z j q - w q‖)) fun V v => by
      obtain ⟨⟨A, ε⟩, ⟨all, pos⟩, sub⟩ := ((basis_sets _).prod Metric.nhds_basis_ball).mem_iff.1 v
      obtain ⟨_, -, U, u, into⟩ := Filter.mem_pi.1 all
      filter_upwards [eventually_outer.1 (((mk₃_eq_iff.1 e).eventually_lt_const pos).and (eventually_all.2 fun j =>
        (lim j).eventually (eventually_comap.1 (eventually_curry_iff.1 ((terms_nearby c).eventually (u j))))))] with q h
      obtain ⟨k, near, mem⟩ := h.exists
      choose b e using fun j => mk₂_surjective (a j (q.1, q.2, k))
      obtain ⟨i, x, y⟩ := ((eventually_all.2 fun j => mem j _ (e j)).and ((tendsto_mk₂ (∑ j, b j * (fun _ => z j q) - fun _ => w q)).eventually_lt_const (u := ε) (by
        simpa only [map_sub, map_sum, map_mul, e, Finset.sum_apply] using! near))).exists
      exact ⟨(b · i), sub ⟨into fun j _ => x j, by simpa using y⟩⟩
  refine ⟨fun j => mk₂ (s · j), fun j => (mk_mem_secs' c).2 (tendsto_pi.1 t.fst j), ?_⟩
  simpa only [map_sum, map_mul] using! (mk₂_eq_iff (a := ∑ j, (s · j) * z j) (b := w)).2 (by simpa using t.snd)

variable (X H) in
abbrev axis (i : Fin (d + 1)) : 𝔽 := X.self.fn (X.self.all.value ((X.self.all.axes H).x i))

theorem axis_commute (i) (s : 𝔽) : Commute (axis X H i) s := by
  obtain ⟨⟨x, m, e⟩, s, rfl⟩ := And.intro (exists_axis (X := X) (H := H) i) (UltraPower.mk_surjective late s)
  rw [axis, e, value_of m]; exact Commute.map (Subring.mem_center_iff.1 x.2 s).symm X.self.fn

theorem exists_axes [NeZero d] {w} (m : w ∈ secs X ↑((d + 1) • 𝐡)) : ∃ s : _ → 𝔽, (∀ j, s j ∈ secs X ↑(d • 𝐡)) ∧ ∑ j, s j * axis X H j = w := by
  have p := proper_term (X := X) (H := H)
  obtain ⟨u, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Transport.mem_span (A := X.self.wide.rich H) (𝔸' := p.axes (X.self.wide.rich H)) H.2
    (by convert zero_mem (X.self.wide.rich H).nef; exact sub_self _) (of_mem (F := X.self.wide) ((d + 1) • 𝐡) (termwise X w)))
  refine exists_solution (nsmul_mem H.2 d) (fun j => value_mem (DirectSum.decompose (X.self.wide.deg H) (u j) (d • 𝐡)).2) (.trans ?_ (value_of (F := X.self.wide) m))
  rw [← DirectSum.decompose_of_mem_same (X.self.wide.deg H) (of_mem ((d + 1) • 𝐡) _)]
  erw [← e]
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, map_sum, succ_nsmul]
  refine sum_congr rfl fun j _ => .trans ?_ (congrArg _ (DirectSum.coe_decompose_mul_add_of_right_mem _ ((p.axes (X.self.wide.rich H)).mem j)).symm)
  obtain ⟨x, k, e⟩ := exists_axis (X := X) (H := H) j
  simp only [map_mul, axis, show (p.axes (X.self.wide.rich H)).x j = (termMap X H).alg ((X.self.all.axes H).x j) from rfl, e,
    (termMap X H).alg_of k, value_of k, value_of ((termMap X H).mem k)]; rfl

variable {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] {u : X.self.Fn → Module.End R V} {N : Deg H → Submodule R V} {b : ℕ} {η : ℝ≥0}

omit [BigLength R] in
theorem PartialClassEmbedding.IsAction.exists_poly (h : IsAction (secs X) u) {r} {z : Fin (r + 1) → 𝔽} (m : ∀ i, z i ∈ secs X H) (c : ∀ i j, Commute (z i) (z j)) :
    ∃ ρ : _ →+* Module.End R V, (∀ i, ρ (MvPolynomial.X i) = u (z i)) ∧ ∀ n, ∀ x ∈ spaceDeg r n, ∃ s ∈ secs X ↑(n • 𝐡), u s = ρ x := by
  let K := Subring.centralizer (Set.range (u <| z ·))
  let ρ := (K.subtype.comp (Subring.center K).subtype).comp (MvPolynomial.eval₂Hom (Int.castRingHom _) fun i =>
    ⟨⟨u (z i), Set.forall_mem_range.2 fun j => by rw [← h.mul (m j) (m i), ← h.mul (m i) (m j), (c i j).eq]⟩,
      Subring.mem_center_iff.2 fun a => Subtype.ext (a.2 _ ⟨i, rfl⟩).symm⟩)
  have e (i) : ρ (.X i) = u (z i) := by simp [ρ]
  refine ⟨ρ, e, fun n x k => DirectSum.decompose_of_mem_same _ k ▸ ?_⟩
  clear k
  induction x using MvPolynomial.induction_on generalizing n with
  | C a =>
    let f : secs X 0 →+ Module.End R V := .mk' (u ·) fun a b => h.add a.2 b.2
    have k : .C a ∈ spaceDeg r 0 := MvPolynomial.isWeightedHomogeneous_C ..
    obtain rfl | no := eq_or_ne 0 n
    · exact ⟨a • 1, zsmul_mem (one_mem_secs_of_nonneg (by simp)) _, (f.map_zsmul a ⟨1, one_mem_secs_of_nonneg le_rfl⟩).trans (by rw [DirectSum.decompose_of_mem_same _ k]; simp [f, h.one])⟩
    · exact ⟨0, zero_mem _, f.map_zero.trans (by rw [DirectSum.decompose_of_mem_ne _ k no, map_zero])⟩
  | add p q x y => exact let ⟨s, a, e⟩ := x n; let ⟨t, b, f⟩ := y n; ⟨_, add_mem a b, by simp [h.add a b, e, f]⟩
  | mul_X p i x =>
    obtain ⟨n, rfl⟩ := add_right_surjective 1 n
    obtain ⟨s, a, f⟩ := x n
    exact ⟨_, by simpa [add_smul] using! mul_mem_sections₂ a (m i), by
      rw [h.mul a (m i), f, ← e, ← map_mul]; exact congrArg ρ (DirectSum.coe_decompose_mul_add_of_right_mem _ ((space r).mem i)).symm⟩

set_option maxHeartbeats 400000 in
theorem PartialClassEmbedding.IsNearlyRegularLattice.untwist [NeZero d] {h : IsAction (secs X) u} {θ} (fair : IsNearlyRegularLattice (X.self.all.axes H) (h.exact H θ).hom (b + (d + 2) * (d + 5)) N η) (lattice : IsLattice u N) :
    IsNearlyRegularLattice (X.self.all.axes H) (h.exact H 1).hom b N (flawCostConstant d (d + 1) * η) := by
  have mem (θ : Twist X) (i) : θ.1 (axis X H i) ∈ secs X H := θ.2 (value_mem ((X.self.all.axes H).mem i))
  obtain ⟨ρ, vars, deg⟩ := h.exists_poly (H := H) (r := d + 1 + d) (z := Fin.append (m := d + 1) (n := d + 1) (θ.1 <| axis X H ·) (axis X H))
    ((Fin.forall_fin_add (m := d + 1) (n := d + 1) _).2 ⟨by simp [mem], by simpa only [Fin.append_right] using! mem 1⟩)
    (show ∀ i j : Fin (d + 1 + (d + 1)), _ by simp [Fin.forall_fin_add (m := d + 1) (n := d + 1), axis_commute, (axis_commute _ _).symm, Commute.map, -Fin.natAdd_eq_addNat])
  have keeps : Keeps (spaceDeg _) ρ fun n => N (n • 𝐡) := fun a b x m => let ⟨s, k, e⟩ := deg _ x m; e ▸ lattice s (sub_smul b a 𝐡 ▸ k)
  have act {a b x} (m : x ∈ spaceDeg _ (b - a)) (v) : ((keeps.mod.act a b x).hom v).1 = ρ x v.1 := congrArg (ρ · v.1) (DirectSum.decompose_of_mem_same _ m)
  let 𝔸 (e : Fin (d + 1) → Fin (d + 1 + (d + 1))) : Axes (spaceDeg (d + 1 + d)) d := ⟨1, (.X <| e ·), fun _ => (space _).mem _, fun _ _ => .all .., fun g _ => (space _).strong g _⟩
  have sum {e} (θ : Twist X) (eq : ∀ i, ρ (.X (e i)) = u (θ.1 (axis X H i))) (n : ℕ) :
      PartialClassEmbedding.koszulIrregularity ((h.exact H θ).hom.comp (X.self.all.axes H).toSpace.ring) (N ∘ (X.self.all.axes H).toSpace.deg) (n + (d + 1)) = ∑ p ∈ range (d + 2), homol (𝔸 e) keeps.mod p (n + p) := by
    convert LatticeTranslates.regularityDefect_eq_sum_homology (𝔸 := 𝔸 e) keeps n using 2
    · exact MvPolynomial.ringHom_ext (by simp) fun i => by simpa [toSpace, 𝔸, eq] using (h.exact H θ).hom_eq ((X.self.all.axes H).mem i)
    · ext1; simp [toSpace, 𝔸]; rfl
    · simp [𝔸]
  refine ⟨fun n l => fair.finite (le_add_right l), fun a p q => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n + (d + 1) := ⟨(a - (d + 1)).toNat, by omega⟩
  rw [sum (e := Fin.natAdd _) 1 fun i => (vars _).trans (congrArg u (Fin.append_right ..)), flawCostConstant_def]
  refine (sum_le_card_nsmul _ _ ((d + 2) ^ (d + 1) * (axesCostRecursionConstant d (d + 1) (d + 2) * η) : ℝ≥0∞) fun p l => ?_).trans_eq (by simp [mul_assoc])
  rw [mem_range] at l
  grw [← axesCostRecursionConstant_mono d (d + 1) (show p + 1 ≤ d + 2 from l)]
  refine le_of_eq_of_le (by simp [𝔸]) (homol_le (𝔸 := 𝔸 (Fin.castAdd _)) (𝔸' := 𝔸 (Fin.natAdd _)) (M := keeps.mod) (c := n) (p := p) (fun k q j x y => ?_)
    fun k _ j _ => (Gauge.eq_zero _ (iSup₂_le fun w m => Submodule.map_le_iff_le_comap.2 fun v cycle => ?_)).trans_le bot_le)
  · have := Nat.mul_le_mul_right (d + 1 + 2) (show p + 1 ≤ d + 2 from l)
    have bound := fair.flaw ((n + k + j : ℕ) + (d + 1)) (by omega) (by norm_cast at *; nlinarith)
    rw [sum (e := Fin.castAdd _) θ fun i => (vars _).trans (congrArg u (Fin.append_left ..))] at bound
    obtain small | large := lt_or_ge q (d + 2)
    · simpa [𝔸] using (single_le_sum_of_canonicallyOrdered (mem_range.2 small)).trans bound
    have : IsEmpty (Idx d q) := ⟨fun T => by have := T.1.card_le_univ; have := T.2; simp at *; omega⟩
    exact (Gauge.eq_zero _ (Subsingleton.elim _ _).le).trans_le bot_le
  generalize (n : ℤ) + k • (𝔸 (Fin.castAdd _)).h + j • (𝔸 (Fin.natAdd _)).h + (d + 1) • (𝔸 (Fin.castAdd _)).h = c at v cycle ⊢
  obtain ⟨_, x, e⟩ := deg _ w m
  obtain ⟨s, k, rfl⟩ := exists_axes (H := H) (by simpa [𝔸, add_smul] using x)
  let f (i) {a b : ℤ} (e : b - a = d) : keeps.mod.obj a →ₗ[R] keeps.mod.obj b := (u (s i)).restrict (lattice _ (by simpa only [← sub_smul, e, natCast_zsmul] using k i))
  choose t eq using fun i => times_mem_of_span (b := c - d) cycle (Ideal.subset_span ⟨i, rfl⟩)
  have comm (i) : delta (𝔸 (Fin.natAdd _)) keeps.mod (j - 1) j (c - 1) c ((f i (by simp [𝔸])).compLeft _ (t i)) = (f i (sub_sub_cancel c d)).compLeft _ (delta (𝔸 (Fin.natAdd _)) _ _ j _ _ (t i)) := by
    obtain ⟨w, e⟩ := part_surjective _ _ (t i)
    rw [← e, delta_part (sub_add_cancel ..) (sub_add_cancel ..)]
    refine (delta_part (𝔸 := 𝔸 (Fin.natAdd _)) (sub_add_cancel ..) (sub_add_cancel ..) (f i (by simp [𝔸]) <| w ·)).trans (funext fun T => ?_)
    simp only [LinearMap.funLeft_apply, LinearMap.compLeft_apply, Function.comp_apply, Sheaf.kos_apply, map_sum, map_zsmul]
    refine sum_congr rfl fun l _ => congrArg _ (Subtype.ext ?_)
    have one (a) : .X (Fin.natAdd (d + 1) l) ∈ spaceDeg (d + 1 + d) (a - (a - 1)) := (sub_sub_cancel a 1).symm ▸ (space _).mem _
    refine (act (one _) _).trans (.trans ?_ (congrArg (u (s i)) (act (one _) _).symm))
    change (ρ (.X _) * u (s i)) _ = (u (s i) * ρ (.X _)) _
    rw [vars, Fin.append_right, ← h.mul (s := axis X H l) (mem 1 l) (k i), ← h.mul (t := axis X H l) (k i) (mem 1 l), (axis_commute ..).eq]; rfl
  refine ⟨∑ i, (f i (by simp [𝔸])).compLeft _ (t i), (map_sum ..).trans ((sum_congr rfl fun i _ => (comm i).trans (congrArg _ (eq i))).trans (funext fun T => Subtype.ext ?_))⟩
  simp only [Finset.sum_apply, LinearMap.compLeft_apply, Function.comp_apply]
  refine .trans ?_ (act (by rwa [sub_sub_cancel]) _).symm
  change (N _).subtype _ = ρ w _
  let g : secs X (↑(d • 𝐡) + H) →+ Module.End R V := .mk' (u ·) fun a b => h.add a.2 b.2
  rw [map_sum, ← e, show u (∑ i, s i * axis X H i) = ∑ i, u (s i * axis X H i) by simpa [g, -map_sum] using! map_sum g (fun i => ⟨_, mul_mem_sections₂ (k i) (mem 1 i)⟩) univ, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [h.mul (t := axis X H i) (k i) (mem 1 i)]
  exact congrArg (u (s i)) ((act (by simpa [𝔸] using (𝔸 (Fin.natAdd _)).mem i) _).trans (LinearMap.congr_fun ((vars _).trans (congrArg u (Fin.append_right _ _ i))) _))

variable (d b) in
theorem exists_untwist [NeZero d] : ∃ C : ℕ, ∀ {P R V : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] {X : Model P d} {H}
    {T : Test (X.self.all.axes H)} {u : X.self.Fn → Module.End R V} {h : IsAction (secs X) u} {θ : Twist X} {N η x}, T.IsPlain → θ.IsUnipotent → IsLattice u N →
      T.Has (h.exact H θ).hom C N η x → T.Has (h.exact H 1).hom b N (C * η) x := by
  obtain ⟨K, twist⟩ := Triangular.exists_has d ((d + 2) * width d)
  obtain ⟨L, eq⟩ : ∃ L : ℝ≥0, ∀ η, more d (b + K) * (flawCostConstant d (d + 1) * (2 ^ (d + 1) * (3 * d + 5) * η)) = L * η := by simp only [← mul_assoc]; exact ⟨_, fun _ => rfl⟩
  obtain ⟨C, far, cost⟩ := ((eventually_ge_atTop (more d (b + K) + (d + 2) * (d + 5) + width d)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (L + (sumCost d + 1) * (1 + K * L)))).exists
  refine ⟨C, fun {P R V _ _ _ _ _ _ X H T u h θ N η x} plain unipotent lattice has => ?_⟩
  obtain ⟨n, p, zero, last, mul, mem, comm, tri⟩ := unipotent
  have keeps (θ : Twist X) : Keeps _ (h.exact H θ).hom N := (IsAction.keeps _).2 fun _ _ _ m => lattice _ (θ.2 m)
  obtain ⟨y, test⟩ := (plain.acts _).exists_has (keeps 1) (((has.isNearlyRegularLattice_of_has (keeps θ)).mono (le_self_add.trans far) le_rfl).untwist (h := h) lattice)
  rw [eq] at test
  let e : Twist X := ⟨ev, fun _ _ m => smul_mem_sections₃ _ (fn_mem m)⟩
  let f : allDegreeSections X →+* Module.End R V := .mk' ⟨⟨(u ·), h.one⟩, fun a b => h.mul a.2.choose_spec.2 b.2.choose_spec.2⟩ fun a b =>
    h.add (sections_mono₂ (le_sup_left (b := b.2.choose)) a.2.choose_spec.2) (sections_mono₂ le_sup_right b.2.choose_spec.2)
  have near := (has.mono (le_add_self.trans far) le_rfl).unique (twist (n := n) (p := (u <| p ·)) (f := (h.exact H θ).hom) (g := (h.exact H e).hom) plain
    ⟨(congrArg u zero).trans f.map_zero, (congrArg u last).trans h.one, fun i j v => by simp [← mul, h.mul (mem i) (mem j)],
      fun i s v => (IsAction.commutes (h.exact H e) (h.exact H e) (φ := u (p i))
        (fun _ _ m => (h.mul (mem i) (e.2 m)).symm.trans ((congrArg u (comm i _).eq.symm).trans (h.mul (e.2 m) (mem i)))) s v).symm,
      fun {i v} s z => s |> DirectSum.Decomposition.inductionOn (X.self.all.deg H) (by simp) (fun s => by
        have m := value_mem s.2
        have := congr(f $(show (⟨_, mem_allDegreeSections (mem (i + 1))⟩ * (⟨_, mem_allDegreeSections (θ.2 m)⟩ - ⟨_, mem_allDegreeSections (e.2 m)⟩) * (1 - ⟨_, mem_allDegreeSections (mem i)⟩) : allDegreeSections X) = 0 from
          Subtype.ext (tri i _)) v)
        simp only [map_mul, map_sub, map_one, map_zero] at this
        rw [IsAction.hom_eq _ s.2, IsAction.hom_eq _ s.2]; simpa [show ∀ s, f s = u s from fun _ => rfl, z, sub_eq_zero] using this) (by simp +contextual)
          (motive := fun s => u (p (i + 1)) ((h.exact H θ).hom s v) = u (p (i + 1)) ((h.exact H e).hom s v)),
      fun i a => lattice _ (by simpa using mem i), keeps θ, keeps e, fun y k => by simp [IsAction.hom_eq _ y.mem, k, h.one]⟩
    ((test.mono le_add_self le_rfl).move (k := h) plain GaussianFoundations.TestsBoundedBy.even (h.exact H e)))
  refine (test.congr (δ := ‖y - x‖₊) le_rfl).mono le_self_add (NNReal.coe_le_coe.1 ?_)
  push_cast at near ⊢
  grw [Real.norm_eq_abs, abs_sub_comm, near, ← cost]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Diagonal
