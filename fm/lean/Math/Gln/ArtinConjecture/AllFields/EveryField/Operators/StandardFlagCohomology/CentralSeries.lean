import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.StandardSites
noncomputable section
open scoped Classical
open Matrix Module NumberField Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Ch ArtinAllFields.Cx EndAndLeviPositions
open Kron (IsTest)
variable {p j N a a₀ : ℕ} [Fact p.Prime] [Fact j.Prime] [NeZero N] {k K D : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {ℬ : Set ℕ}

theorem exists_choice {X U : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [SecondCountableTopology X] [Nonempty U]
    (W : U → Set X) (o : ∀ u, IsOpen (W u)) : ∃ f : X → U, ∀ u, ∀ z ∈ W u, z ∈ W (f z) ∧ ∀ᶠ z' in 𝓝 z, f z' = f z := by
  obtain ⟨C, e⟩ := ((Bd.Loc.countable_test (X := X)).mono (s₁ := {C | IsTest .univ C ∧ ∃ u, C ⊆ W u}) fun _ h => h.1).exists_eq_range
    ⟨∅, ⟨isCompact_empty, isOpen_empty, by simp⟩, by simp⟩
  choose t u sub using fun n => e.superset ⟨n, rfl⟩
  refine ⟨fun z => u (sInf {n | z ∈ C n}), fun w z m => ?_⟩
  obtain ⟨B, c, i, s⟩ := exists_compact_subset (o w) m
  obtain ⟨V, v, hz, l⟩ := loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open i isOpen_interior
  obtain ⟨n, rfl⟩ := (Set.ext_iff.1 e V).1 ⟨⟨c.of_isClosed_subset v.1 (l.trans interior_subset), v.2, by simp⟩, w, l.trans (interior_subset.trans s)⟩
  have h := isLeast_csInf (s := {n | z ∈ C n}) ⟨n, hz⟩
  refine ⟨sub _ h.1, ?_⟩
  filter_upwards [(t _).2.mem_nhds h.1, (Set.finite_Iio _).eventually_all.2 fun i l => (t i).1.isClosed.isOpen_compl.eventually_mem fun m => (h.2 m).not_gt l] with z' a b
  exact congrArg u (IsLeast.csInf_eq ⟨a, fun i m => not_lt.1 fun l => b i l m⟩)

variable (p j K) in
theorem exists_dual (r : Fin N) : ∃ w : Mat K N N → Mat K N N, (∀ y y', (∀ i > r, ∀ c, y i c = y' i c) → w y = w y') ∧
    ∀ y ∈ dom p j K N, ContinuousAt w y ∧ ∀ i > r, ∀ c, (y * w y) i c = if i = c then idem (wild p K) else 0 := by
  obtain ⟨v, hv⟩ : ∃ v : Mat K N N → Mat K N N, ∀ y ∈ dom p j K N, ContinuousAt v y ∧ y * v y = idem (wild p K) • 1 := by
    rw [show dom p j K N = dom j p K N by simp only [dom, mul_comm]]
    refine ⟨fun y => idem (wild p K) • (idem (wild p K) • (y - 1) + 1)⁻¹, fun y d => ⟨(MayerVietoris₅.continuousOn_xi.continuousAt (MayerVietoris₅.isOpen_dom.mem_nhds d)).fun_const_smul _, ?_⟩⟩
    have u : IsUnit (idem (wild p K) • (y - 1) + 1).det := not_not.1 fun n => (xi_det d).elim fun v h => h.2 (by rw [nonsing_inv_apply_not_isUnit _ n]; simp)
    conv_rhs => rw [← mul_nonsing_inv _ u, ← smul_mul_assoc, smul_add, smul_smul, Lc.idem_sq, ← smul_add, sub_add_cancel, smul_mul_assoc, ← mul_smul_comm]
  obtain ⟨g, co, hg⟩ : ∃ g : Mat K N N → Mat K N N → Mat K N N, (∀ u, Continuous (g u)) ∧ ∀ u y i c, g u y i c = if r < i then y i c else u i c :=
    ⟨fun u y i c => if r < i then y i c else u i c, fun u => continuous_matrix fun i c => .if_const _ (continuous_id.matrix_elem i c) continuous_const, fun _ _ _ _ => rfl⟩
  obtain ⟨f, hf⟩ := exists_choice _ fun u => (MayerVietoris₅.isOpen_dom (p := p) (j := j)).preimage (co u)
  refine ⟨fun y => v (g (f (g 0 y)) (g 0 y)), fun y y' e => ?_, fun y d => ?_⟩
  · simp only [show g 0 y = g 0 y' from Matrix.ext (by simp +contextual [hg, e])]
  obtain ⟨m, e⟩ := hf y (g 0 y) (by rwa [Set.mem_preimage, show g y (g 0 y) = y from Matrix.ext (by simp +contextual [hg])])
  refine ⟨(Tendsto.comp (hv _ m).1 (((co _).comp (co 0)).tendsto y)).congr' ((((co 0).tendsto y).eventually e).mono fun z e => by simp [e]), fun i l c => ?_⟩
  simpa [Matrix.mul_apply, hg, l, one_apply] using congrFun₂ (hv _ m).2 i c

variable (p) in
theorem exists_form (f : K →ₗ[ℚ] ℚ) : ∃ F : Af K →+ ℚ_[p], Continuous F ∧ ∀ x, F (algebraMap K _ x * idem (wild p K)) = f x := by
  obtain ⟨q, i, c, -, a, b⟩ := Adic.exists_padic_retraction (p := p)
  refine ⟨q.toAddMonoidHom.comp (Kron.RestrictionOfScalars.adelicExtension f), c.comp (Kron.RestrictionOfScalars.continuous_adelicExtension f), fun x => ?_⟩
  change q (Kron.RestrictionOfScalars.adelicExtension f _) = _
  rw [mul_comm, ← up_wild, Kron.RestrictionOfScalars.adelicExtension_mul, ← b, a, Kron.RestrictionOfScalars.adelicExtension_algebraMap]
  exact eq_ratCast (q.comp _) _

theorem smul_left {γ : GG N K} (h : γ.1 = 1) (y : Mat K N N) : γ • y = γ.2.val.map (algebraMap K (Af K)) * y := by
  change move _ _ _ = _
  rw [move, h, inv_one, map_one, map_one, Units.val_one, mul_one, Lc.part_univ]; rfl

theorem nil_mul {l l' : SquareMatrix₁₃ N K} (h : l ∈ nilrad (st N K a)) (h' : l' ∈ nilrad (st N K a)) : l * l' = 0 :=
  ext_iff_mulVec.2 fun x => by simpa using h.1 _ (h'.2 x trivial)

theorem Btw.fix {γ : GG N K} {l} {U : Submodule k (SquareMatrix₁₃ N K)} (b : Btw (st N K a) U) (n : l ∈ nilrad (st N K a)) (h : γ.1 = 1) (e : γ.2.val = 1 + l) : γ • U = U := by
  have m {u} (m : u ∈ U) : l * u ∈ U := b.1 ⟨fun x h => by simpa using n.1 _ (b.2 m x h), fun x _ => by simpa using n.2 (u *ᵥ x) trivial⟩
  refine le_antisymm ?_ fun u k => ⟨_, U.sub_mem k (m k), ?_⟩
  · rintro _ ⟨u, k, rfl⟩; simpa [h, e, add_mul] using U.add_mem k (m k)
  · simp [h, e, add_mul, mul_sub, ← mul_assoc, nil_mul n n]

theorem mem_of_basis {m n : ℕ} (Q : AddSubgroup (Matrix (Fin m) (Fin n) K)) {l : Matrix (Fin m) (Fin n) K} (int : ∀ r c, IsIntegral ℤ (l r c))
    (h : ∀ r c, l r c ≠ 0 → ∀ i, single r c (integralBasis K i) ∈ Q) : l ∈ Q := by
  rw [matrix_eq_sum_single l]
  refine sum_mem fun r _ => sum_mem fun c _ => ?_
  by_cases z : l r c = 0
  · simp [z]
  exact (Submodule.span_le (p := (Q.comap (singleAddMonoidHom r c)).toIntSubmodule)).2 (Set.range_subset_iff.2 (h r c z)) ((mem_span_integralBasis K).2 ⟨⟨_, int r c⟩, rfl⟩)

structure Elem (𝒜 : Set ℕ) (τ : D → GG N K) (r c : D → Fin N) (i : D → Free.ChooseBasisIndex ℤ (𝓞 K)) : Prop where
  root : ∀ d, Root 𝒜 (r d) (c d)
  inj : ∀ d t, r d = r t → c d = c t → i d = i t → d = t
  onto : ∀ x y z, Root 𝒜 x y → ∃ d, r d = x ∧ c d = y ∧ i d = z
  fst : ∀ d, (τ d).1 = 1
  snd : ∀ d, (τ d).2.val = 1 + single (r d) (c d) (integralBasis K (i d))

variable {r c : D → Fin N} {i : D → Free.ChooseBasisIndex ℤ (𝓞 K)}

theorem Elem.lt {𝒜} {τ : D → GG N K} (h : Elem 𝒜 τ r c i) (d) : r d < c d := by obtain ⟨a, -, _⟩ := h.root d; omega

theorem Elem.mem {𝒜} {H : Subgroup (GG N K)} {τ : D → H} (h : Elem 𝒜 (fun d => (τ d).1) r c i) {T : List D} {l} (m : a ∈ 𝒜) (n : l ∈ nilrad (st N K a))
    (int : ∀ r c, IsIntegral ℤ (l r c)) (su : ∀ d, l (r d) (c d) ≠ 0 → d ∈ T) {γ : H} (e1 : γ.1.1 = 1) (e2 : γ.1.2.val = 1 + l) : γ ∈ gp (T.map τ) := by
  let Q : AddSubgroup (SquareMatrix₁₃ N K) :=
    { carrier := {l ∈ nilrad (st N K a) | ∃ γ ∈ gp (T.map τ), γ.1.1 = 1 ∧ γ.1.2.val = 1 + l}
      zero_mem' := ⟨(parabolicSubmodule K _ ⊓ parabolicSubmodule K _).zero_mem, 1, by simp⟩
      add_mem' := fun ⟨n, γ, m, e⟩ ⟨n', δ, m', f⟩ => ⟨(parabolicSubmodule K _ ⊓ parabolicSubmodule K _).add_mem n n', _, mul_mem m m', by simp [e, f, mul_add, add_mul, nil_mul n n', add_assoc]⟩
      neg_mem' := fun ⟨n, γ, m, e⟩ => ⟨by simpa [mem_nilrad] using n, _, inv_mem m, by simp [e],
        Units.inv_eq_of_mul_eq_one_right (by simp [e, mul_add, add_mul, nil_mul n n])⟩ }
  obtain ⟨-, δ, m, f⟩ := mem_of_basis Q int fun x y ne z => by
    have := mem_nilrad.1 n x y ne
    obtain ⟨d, rfl, rfl, rfl⟩ := h.onto x y z ⟨a, m, this⟩
    exact ⟨single_nilrad this _, τ d, mem_generatedSubgroup_of_mem (List.mem_map_of_mem (su d ne)), h.fst d, h.snd d⟩
  rwa [show γ = δ from Subtype.ext (Prod.ext (e1.trans f.1.symm) (Units.ext (e2.trans f.2.symm)))]

theorem Elem.contract {𝒜} {τ : D → par (N := N) (K := K) 𝒜} (h : Elem 𝒜 (fun d => (τ d).1) r c i) {T : List D} (all : ∀ d, d ∈ T) :
    ∃ g : ℕ → par (N := N) (K := K) 𝒜, ∀ d δ, ∀ᶠ n in atTop, g n * (δ * τ d * δ⁻¹) * (g n)⁻¹ ∈ gp (T.map τ) := by
  let u (n : ℕ) : GeneralLinearOver K N := ⟨diagonal fun i => ((n.factorial : K) ^ i.1)⁻¹, diagonal fun i => (n.factorial : K) ^ i.1,
    by simp [Nat.factorial_ne_zero], by simp [Nat.factorial_ne_zero]⟩
  refine ⟨fun n => ⟨(1, u n), left_mem (k := K) fun x y ⟨a, _, _⟩ => diagonal_apply_ne _ (by omega)⟩, fun d δ => ?_⟩
  obtain ⟨a, m, b⟩ := h.root d
  obtain ⟨l, nl, e⟩ : ∃ l ∈ nilrad (st N K a), (δ * τ d * δ⁻¹).1.1 = 1 ∧ (δ * τ d * δ⁻¹).1.2.val = 1 + l := by
    have := (smul_st.1 (mem_par.1 δ.2 a m)).2
    exact ⟨_, (smul_st (γ := (δ.1.2, δ.1.2))).2 ⟨this, this⟩ ▸ mv_nilrad (δ.1.2, δ.1.2) (single_nilrad b (integralBasis K (i d))),
      by simp [h.fst, h.snd, mv, mul_add, add_mul, -coe_units_inv]⟩
  generalize δ * τ d * δ⁻¹ = γ at e
  have (x : K) : ∀ᶠ n : ℕ in atTop, IsIntegral ℤ (n.factorial * x) := by
    obtain ⟨z, ne, h⟩ := exists_integral_multiples ℤ ℚ {x}
    filter_upwards [eventually_ge_atTop z.natAbs] with n l
    obtain ⟨w, e⟩ := Int.dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 ne) l)
    simpa only [smul_smul, mul_comm w, ← e, natCast_zsmul, nsmul_eq_mul] using (h x (by simp)).zsmul w
  filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => this (l x y)] with n int
  have en (x y) : ((u n).val * l * (u n)⁻¹.val) x y = ((n.factorial : K) ^ x.1)⁻¹ * l x y * n.factorial ^ y.1 := by simp [u, -coe_units_inv]
  refine h.mem (l := (u n).val * l * (u n)⁻¹.val) m (mem_nilrad.2 fun x y ne => mem_nilrad.1 nl x y fun z => ne (by rw [en, z]; simp)) (fun x y => ?_)
    (fun d _ => all d) (by simp [e]) (by simp [e, mul_add, add_mul, -coe_units_inv])
  rw [en]
  by_cases z : l x y = 0
  · simp [z, isIntegral_zero]
  obtain ⟨w, e⟩ := Nat.exists_eq_add_of_lt ((mem_nilrad.1 nl x y z).elim lt_of_lt_of_le)
  have ne : (n.factorial : K) ≠ 0 := mod_cast n.factorial_ne_zero
  convert (int x y).nsmul (n.factorial ^ w) using 1
  simp [e, pow_add]; field_simp

theorem Elem.central {𝒜} {H : Subgroup (GG N K)} {τ : D → H} (h : Elem 𝒜 (fun d => (τ d).1) r c i) {T : List D} {d}
    (su : ∀ t, r t < r d ∨ r t = r d ∧ c d < c t → t ∈ T) (t) : τ t * τ d * (τ d * τ t)⁻¹ ∈ gp (T.map τ) := by
  obtain ⟨a, m, _, _⟩ := h.root d
  have := h.lt t
  have key (x y : Fin N) (z : K) (int : IsIntegral ℤ z) (b : x.1 < a ∧ a ≤ y.1) (o : z ≠ 0 → x < r d ∨ x = r d ∧ c d < y)
      (e : (τ t).1.2.val * (τ d).1.2.val = (1 + single x y z) * ((τ d).1.2.val * (τ t).1.2.val)) : τ t * τ d * (τ d * τ t)⁻¹ ∈ gp (T.map τ) :=
    h.mem m (single_nilrad b z) (fun _ _ => by rw [single_apply]; split_ifs; exacts [int, isIntegral_zero])
      (fun s ne => su s (by simp [single_apply] at ne; grind)) (by simp [h.fst]) ((Units.mul_inv_eq_iff_eq_mul _).2 e)
  have int : IsIntegral ℤ (integralBasis K (i t) * integralBasis K (i d)) := by
    simp only [integralBasis_apply, ← map_mul]; exact RingOfIntegers.isIntegral_coe _
  simp only [h.snd] at key
  generalize integralBasis K (i t) = α, integralBasis K (i d) = β at *
  by_cases e : c t = r d
  · refine key (r t) (c d) _ int (by omega) (by omega) ?_
    simp (disch := omega) [e, mul_add, add_mul]; abel
  by_cases f : c d = r t
  · refine key (r d) (c t) _ int.neg (by omega) (by omega) ?_
    simp (disch := omega) [f, mul_add, add_mul, ← single_neg, mul_comm β]; abel
  refine key (r d) (c d) 0 isIntegral_zero (by omega) (by simp) ?_
  simp (disch := omega) [mul_add, add_mul]; abel

theorem Elem.series [Fintype D] (fin : ℬ.Finite) {τ : D → (area p j N k K a₀ ℬ).H} (h : Elem (insert a₀ ℬ) (fun d => (τ d).1) r c i) :
    ∃ l : List D, l.Nodup ∧ (∀ d, d ∈ l) ∧ (ok p j N a₀ k K ∅ fin).supp.Series p (l.map τ) := by
  obtain ⟨l, nd, all, pw⟩ : ∃ l : List D, l.Nodup ∧ (∀ d, d ∈ l) ∧ l.Pairwise fun d t => decide (r t < r d ∨ r t = r d ∧ c d ≤ c t) :=
    ⟨_, (List.mergeSort_perm _ _).nodup_iff.2 Finset.univ.nodup_toList, by simp, List.pairwise_mergeSort (fun _ _ _ => by simp; omega) (fun _ _ => by simp; omega) _⟩
  have suf {σ S} (s : σ :: S <:+ l.map τ) : ∃ (d : D) (T : List D), σ = τ d ∧ S = T.map τ ∧ (∀ t ∈ T, t ≠ d ∧ r t ≤ r d) ∧ ∀ t, r t < r d ∨ r t = r d ∧ c d < c t → t ∈ T := by
    obtain ⟨_ | ⟨d, T⟩, ⟨u, rfl⟩, ⟨⟩⟩ := List.suffix_map_iff.1 s
    simp [List.pairwise_append, List.nodup_append] at nd pw all
    clear s h
    exact ⟨d, T, rfl, rfl, by grind, fun t _ => by have := all t; grind⟩
  have act (d) (y : (area p j N k K a₀ ℬ).O) : (τ d • y).1 = y.1 + single (r d) (c d) (algebraMap K (Af K) (integralBasis K (i d))) * y.1 :=
    (smul_left (h.fst d) y.1).trans (by rw [h.snd]; simp [Matrix.map_add, add_mul])
  refine ⟨l, nd, all, fun σ S s => ?_, fun σ m s u sub y z => ?_, List.forall_mem_map.2 fun d _ U u => ?_, fun σ S s => ?_,
    (h.contract (𝒜 := insert a₀ ℬ) all).elim fun g k => ⟨.map g atTop, map_neBot, List.forall_mem_map.2 fun d _ => k d⟩⟩
  · obtain ⟨d, T, rfl, rfl, -, su⟩ := suf s
    exact List.forall_mem_map.2 fun t _ => h.central su t
  · have fix (v : (area p j N k K a₀ ℬ).vx) : σ • v.1.2 = v.1.2 := (Subgroup.closure_le (k := {t | t ∈ l.map τ}) (MulAction.stabilizer (area p j N k K a₀ ℬ).H v.1.2)).2
      (List.forall_mem_map.2 fun d _ => (h.root d).elim fun a m => (v.2.2.1 a m.1).fix (single_nilrad m.2 _) (h.fst d) (h.snd d)) m
    have k : ∀ v ∈ u.map Subtype.val, ∃ w ∈ s.map Subtype.val, v.2 = w.2 := List.forall_mem_map.2 fun v m => by
      obtain ⟨w, m', e⟩ := sub v m
      exact ⟨w.1, List.mem_map_of_mem m', by obtain rfl | rfl := e; exacts [rfl, fix w]⟩
    exact ⟨MayerVietoris₅.near_mono (SetLike.coe_mono (iSup₂_mono' fun v m => (k v m).imp fun _ h => ⟨h.1, h.2.le⟩)) z.1,
      MayerVietoris₅.kills_anti (iInf₂_mono' fun v m => (k v m).imp fun _ h => ⟨h.1, h.2.ge⟩) z.2.1, nofun⟩
  · obtain ⟨E, z, act⟩ : ∃ E : Mat K N N, E * E = 0 ∧ ∀ y : (area p j N k K a₀ ℬ).O, (τ d • y).1 = y.1 + E * y.1 := ⟨_, by simp [(h.lt d).ne'], act d⟩
    have pow (n : ℕ) (y : (area p j N k K a₀ ℬ).O) : (τ d ^ n • y).1 = y.1 + (n : Af K) • (E * y.1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_smul, act, ih]; simp [mul_add, ← mul_assoc, z, add_smul, add_assoc]
    have co : Continuous fun x : Af K × Mat K N N => x.2 + x.1 • (E * x.2) := continuous_snd.add (continuous_fst.smul (continuous_const.matrix_mul continuous_snd))
    have ev : ∀ᶠ t in 𝓝 (0 : Af K), ∀ y ∈ Subtype.val '' U, y + t • (E * y) ∈ Subtype.val '' U :=
      (u.1.image continuous_subtype_val).eventually_forall_of_forall_eventually fun y m =>
        co.tendsto' (0, y) y (by simp) (((ok p j N a₀ k K ∅ fin).isOpen.isOpenMap_subtype_val _ u.2).mem_nhds m)
    filter_upwards [ArtinSoluble.Z.K.Ad.tendsto_factorial.eventually (ev.and ((continuous_neg.tendsto' 0 0 neg_zero).eventually ev))] with n ⟨a, b⟩ y
    rw [← Subtype.val_injective.mem_set_image, ← Subtype.val_injective.mem_set_image (a := y), pow]
    exact ⟨fun m => by convert b _ m using 1; simp [mul_add, ← mul_assoc, z], a _⟩
  obtain ⟨d, T, rfl, rfl, su, -⟩ := suf s
  obtain ⟨w, inv, hw⟩ := exists_dual p j K (r d)
  obtain ⟨F, co, hF⟩ := exists_form p ((integralBasis K).coord (i d))
  have key (t) (le : r t ≤ r d) (y : (area p j N k K a₀ ℬ).O) :
      F (((τ t • y).1 * w (τ t • y).1) (r d) (c d)) = F ((y.1 * w y.1) (r d) (c d)) + if r t = r d ∧ c t = c d ∧ i t = i d then 1 else 0 := by
    rw [act, inv (_ + _) y.1 fun x l _ => by simp [(le.trans_lt l).ne'], add_mul, Matrix.add_apply, map_add, mul_assoc, add_right_inj]
    by_cases e : r t = r d
    swap; · simp [e, Ne.symm e]
    rw [e, single_mul_apply_same, (hw _ y.2.1).2 _ (e ▸ h.lt t)]
    by_cases f : c t = c d <;> by_cases g : i t = i d <;> simp [f, g, hF, -integralBasis_apply]
  refine ⟨fun y => F ((y.1 * w y.1) (r d) (c d)), co.comp' ((continuous_subtype_val.matrix_mul (continuous_iff_continuousAt.2 fun y : (area p j N k K a₀ ℬ).O =>
    (hw _ y.2.1).1.comp continuousAt_subtype_val)).matrix_elem _ _), List.forall_mem_map.2 fun t m y => (key t (su t m).2 y).trans ?_, fun y => (key d le_rfl y).trans (by simp)⟩
  rw [if_neg fun e => (su t m).1 (h.inj _ _ e.1 e.2.1 e.2.2), add_zero]

end ArtinAllFields.EF.Op.StandardFlagCohomology
