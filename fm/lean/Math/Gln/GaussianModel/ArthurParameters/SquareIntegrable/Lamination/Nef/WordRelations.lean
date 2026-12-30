import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.TensorAlgebra
import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.FormalNeighbourhood.LocalCohomology

noncomputable section

namespace ArthurParameters.Nef

open RamanujanBound Variety LeafTransversalData Filter Function Finset

variable {k : Type} [Field k] {X : Variety k}

theorem eventually_sum_proj {M : X.Mod} (m : M) (s : X.G) : ∀ᶠ S : Finset X.G in atTop, ∑ h : S, M.proj (h - s) m = m := by
  induction m using M.induction with
  | add _ _ a b => filter_upwards [a, b] with S a b; simp only [map_add, sum_add_distrib, a, b]
  | mem g m h =>
    filter_upwards [eventually_ge_atTop {g + s}] with S l
    rw [sum_coe_sort S fun h => M.proj (h - s) m]
    simp only [M.proj_eq_ite h, eq_sub_iff_add_eq, sum_ite_eq, singleton_subset_iff.1 l, ite_true]

theorem exists_quot (𝒜 : X.Alg) (P : X.G → AddSubmonoid 𝒜.B) (le : ∀ g, ∀ x ∈ P g, x ∈ 𝒜.deg g)
    (mul : ∀ g h, ∀ x ∈ 𝒜.deg g, ∀ y ∈ P h, x * y ∈ P (g + h) ∧ y * x ∈ P (h + g)) : ∃ (ℬ : X.Alg) (q : 𝒜.B →ₐ[X.A] ℬ.B), Surjective q ∧
      (∀ g y, y ∈ ℬ.deg g ↔ ∃ x ∈ 𝒜.deg g, q x = y) ∧ ∀ g, ∀ x ∈ 𝒜.deg g, q x = 0 ↔ x ∈ P g := by
  have both (x) {y} (h : y ∈ ⨆ g, P g) : x * y ∈ ⨆ g, P g ∧ y * x ∈ ⨆ g, P g := by
    induction x using 𝒜.mod.induction with
    | add _ _ a b => rw [add_mul, mul_add]; exact ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
    | mem g x m =>
      induction h using AddSubmonoid.iSup_induction' with
      | mem h y i => exact (mul g h x m y i).imp (AddSubmonoid.mem_iSup_of_mem _) (AddSubmonoid.mem_iSup_of_mem _)
      | zero => simp
      | add _ _ _ _ a b => rw [add_mul, mul_add]; exact ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
  obtain ⟨I, _, sub, proj⟩ : ∃ I : Ideal 𝒜.B, I.IsTwoSided ∧ (∀ g, ∀ x ∈ P g, x ∈ I) ∧ ∀ g, ∀ x ∈ I, 𝒜.mod.proj g x ∈ P g := by
    refine ⟨⟨⨆ g, P g, fun x _ h => (both x h).1⟩, ⟨fun x h => (both x h).2⟩, fun g _ => AddSubmonoid.mem_iSup_of_mem g, fun g x (h : x ∈ ⨆ g, P g) => ?_⟩
    induction h using AddSubmonoid.iSup_induction' with
    | mem h y i => rw [𝒜.mod.proj_eq_ite (le h y i)]; split_ifs with e; exacts [e ▸ i, zero_mem _]
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  have : 𝒜.mod.Homog (I.restrictScalars X.A) := 𝒜.mod.homog_of_proj fun g x h => sub g _ (proj g x h)
  let deg (g) : Submodule k (𝒜.B ⧸ I) := (𝒜.deg g).map (Ideal.Quotient.mkₐ k I).toLinearMap
  have int : DirectSum.IsInternal deg := (𝒜.mod.quot (I.restrictScalars X.A)).internal
  have mon : SetLike.GradedMonoid deg :=
    { one_mem := ⟨1, SetLike.one_mem_graded _, rfl⟩
      mul_mem := by rintro g h _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩; exact ⟨x * y, SetLike.mul_mem_graded (A := 𝒜.deg) a b, rfl⟩ }
  let _ : GradedAlgebra deg := { mon, int.chooseDecomposition with }
  exact ⟨⟨_, deg, fun h => ⟨_, 𝒜.algebraMap_mem h, rfl⟩⟩, Ideal.Quotient.mkₐ X.A I, Ideal.Quotient.mk_surjective, fun _ _ => .rfl, fun g x m =>
    Ideal.Quotient.eq_zero_iff_mem.trans ⟨fun h => 𝒜.mod.proj_of_mem m ▸ proj g x h, sub g x⟩⟩

variable [X.Integral] {N : X.Mod} (E : Letters N) (δ : X.G) (p : ℕ) [Fact p.Prime] [CharP k p]

structure Ops extends X.Alg where
  q : (words E.U δ p).B →ₐ[X.A] B
  onto : Surjective q
  mem_deg {g y} : y ∈ deg g ↔ ∃ x ∈ (words E.U δ p).deg g, q x = y
  eq_zero {x a c F} : (words E.U δ p).IsFrac x a c F → (q x = 0 ↔ ∃ t : X.Form, t.val ∉ X.torsion X.A ∧ ∀ᶠ e in atTop, t.val • F e ∈ E.rel)

instance : Nonempty (Ops E δ p) := by
  let P (g) : AddSubmonoid (words E.U δ p).B :=
    { carrier := {x | ∃ c F, (words E.U δ p).IsFrac x g c F ∧ ∀ᶠ e in atTop, F e ∈ E.rel}
      zero_mem' := ⟨1, 0, .zero one_ne, .of_forall fun _ => zero_mem _⟩
      add_mem' := fun ⟨c, _, h, a⟩ ⟨d, _, h', b⟩ => have u := mul_comm c d ▸ h'.expand h.ne; ⟨_, _, (h.expand h'.ne).add u,
        (a.and b).mono fun _ m => add_mem (E.rel.smul_of_tower_mem d.val m.1) (E.rel.smul_of_tower_mem c.val m.2)⟩ }
  obtain ⟨ℬ, q, onto, deg, zero⟩ := exists_quot (words E.U δ p).toAlg P (fun _ _ ⟨_, _, h, _⟩ => h.mem) fun _ _ _ m _ ⟨_, _, h, a⟩ =>
    let ⟨_, _, h'⟩ := Words.exists_isFrac m
    ⟨⟨_, _, h'.mul h, a.mono fun _ => E.rel.mul_mem_left _⟩, _, _, h.mul h', a.mono fun _ => E.rel.mul_mem_right _⟩
  refine ⟨ℬ, q, onto, deg _ _, fun {x a c F} h => (zero _ _ h.mem).trans ⟨fun ⟨d, G, h', m⟩ => ?_, fun ⟨t, n, m⟩ => ⟨_, _, h.expand n, m⟩⟩⟩
  obtain ⟨t, n, H⟩ := ((h.expand h'.ne).eq_iff (mul_comm c d ▸ h'.expand h.ne)).1 rfl
  exact ⟨t * d, mul_ne n h'.ne, (H.and m).mono fun e h =>
    Set.mem_of_eq_of_mem ((mul_smul ..).trans h.1) (E.rel.smul_of_tower_mem t.val (E.rel.smul_of_tower_mem c.val h.2))⟩

@[irreducible] def ops : Ops E δ p := Classical.arbitrary _

namespace Ops

variable {E δ p} (O : Ops E δ p)

theorem q_mem {g x} (h : x ∈ (words E.U δ p).deg g) : O.q x ∈ O.deg g := O.mem_deg.2 ⟨x, h, rfl⟩

open CategoryTheory GrMod in
theorem exists_action {Y : Variety k} {f : Variety.Map Y X} {D : ℕ → Type} [∀ e, SmallCategory (D e)] [∀ e, Abelian (D e)] [∀ e, SemiLength (D e)]
    (L : Levels f E.U δ p D) {t : X.Form} (ht : t.val ∉ X.torsion X.A) (h : ∀ e, ∀ F ∈ E.rel, (L.level e).poly (t.val • F) = 0) :
    ∃ α : O.Action f (L.sheaf 0), ∀ x, α.ρ (O.q x) = L.action.ρ x := by
  classical
  have key {g x} (m : x ∈ (words E.U δ p).deg g) (z : O.q x = 0) : L.action.ρ x = 0 := by
    obtain ⟨c, F, fr⟩ := Words.exists_isFrac m
    obtain ⟨s, hs, rel⟩ := (O.eq_zero fr).1 z
    replace fr := (fr.expand hs).expand ht
    refine linear_ext fun b w => ?_
    have := L.isIso_root fr.ne (f.deg g + b)
    have := Levels.Gives.eventually (T := 0) (m' := 0) (Levels.divides (L := L) (b := b) fr rfl)
      ⟨0, fun _ _ => by simp, (NullSerreQuotient.Q _).map_zero ..⟩ (rel.mono fun e => h e _)
    rw [← L.action.of_act m rfl, Limits.zero_of_comp_mono _ this]; simp
  have ker : RingHom.ker O.q.toRingHom ≤ RingHom.ker L.action.ρ := fun x z => by
    obtain ⟨S, e⟩ := (eventually_sum_proj (M := (words E.U δ p).mod) x 0).exists
    simp only [sub_zero] at e
    rw [← e]
    exact sum_mem fun g _ => key ((words E.U δ p).mod.proj_mem g x) <|
      (Mod.proj_hom (M := (words E.U δ p).mod) (N := O.mod) ⟨O.q.toLinearMap, O.q_mem⟩ g x).symm.trans ((congrArg _ z).trans (map_zero _))
  obtain ⟨ρ, e⟩ : ∃ ρ : O.B →+* _, ∀ x, ρ (O.q x) = L.action.ρ x :=
    ⟨_, O.q.toRingHom.liftOfRightInverse_comp_apply _ (rightInverse_surjInv O.onto) ⟨_, ker⟩⟩
  refine ⟨⟨ρ, fun a m => ?_, fun h => ?_, O.onto.forall.2 fun x => e x ▸ L.action.ρ_op x⟩, e⟩
  · rw [← O.q.commutes, e, L.action.ρ_algebraMap]
  · obtain ⟨x, m, rfl⟩ := O.mem_deg.1 h
    exact e x ▸ L.action.ρ_mem m

variable {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {d : ι → X.G} {q : κ → X.G} {r : μ → X.G} {c : X.Form}

theorem exists_solution {n M π} (P : E.Presents δ n M π) {q : κ' → X.G} {f : ι → κ' → X.A} (hf : ∀ i j, f i j ∈ X.deg (q j - d i)) (ne : c.val ∉ X.torsion X.A)
    {z F : κ' → _} (h : ∀ j, (words E.U δ p).IsFrac (z j) (q j) c (F j)) (B : ∀ j e, F j e ∈ polyDeg E.U δ n (p ^ e • q j + c.deg))
    (H : ∀ᶠ e in atTop, ∃ b : ι → M, ∀ j, ∑ i, f i j ^ p ^ e • b i = π (F j e)) : ∃ y : ι → O.B, ∀ j, ∑ i, f i j • y i = O.q (z j) := by
  have : ∀ᶠ e in atTop, ∃ G : ∀ i, polyDeg E.U δ n (p ^ e • d i + c.deg), ∀ j, ∑ i, f i j ^ p ^ e • (G i).1 - F j e ∈ E.rel := H.mono fun e ⟨b, hb⟩ => by
    choose G m eq using fun i => P.onto (M.proj_mem (p ^ e • d i + c.deg) (b i))
    refine ⟨fun i => ⟨_, m i⟩, fun j => P.mem_rel (sub_mem (sum_mem fun i _ => smul_mem_polyDeg (X.pow_mem (hf i j) _) (m i) (by module)) (B j e)) ?_⟩
    rw [map_sub, sub_eq_zero, ← M.proj_of_mem (P.mem (B j e)), ← hb, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, eq, ← M.proj_add_smul (X.pow_mem (hf i j) _)]; exact congrArg (M.proj · _) (by module)
  obtain ⟨G, rel⟩ := Filter.skolem.1 this
  choose y hy using fun i => (words E.U δ p).exists_div (F := fun e => G e i) ne ⟨n, fun e => (G e i).2⟩
  refine ⟨fun i => O.q (y i), fun j => ?_⟩
  simpa only [map_sub, map_sum, map_smul, sub_eq_zero] using
    (O.eq_zero ((Words.IsFrac.sum ne univ fun i => (hy i).smul (hf i j) (sub_add_cancel ..)).sub (h j))).2
      ⟨1, one_ne, rel.mono fun e h => by simpa only [Form.val_one, one_smul, Pi.sub_apply, Finset.sum_apply] using h j⟩

variable [X.Projective]

theorem solves {S : X.Form → Prop} (v : κ' → κ) {f : ι → κ' → X.A} {g : κ → μ → X.A} (hf : ∀ i j, f i j ∈ X.deg (q (v j) - d i))
    (hg : ∀ j l, g j l ∈ X.deg (r l - q j)) (H : ∀ M : X.Mod, X.FlatOn .univ M → M.IsRegular → ∀ a, ∃ t, S t ∧ ∀ᶠ e in atTop, ∀ m : κ → M,
      (∀ j, m j ∈ M.deg (p ^ e • q j + a)) → (∀ l, ∑ j, g j l ^ p ^ e • m j = 0) → ∃ b : ι → M, ∀ j, ∑ i, f i j ^ p ^ e • b i = t.val ^ p ^ e • m (v j))
    {z : κ → O.B} (hz : ∀ j, z j ∈ O.deg (q j)) (eq : ∀ l, ∑ j, g j l • z j = 0) : ∃ t, S t ∧ ∃ y : ι → O.B, ∀ j, ∑ i, f i j • y i = t.val • z (v j) := by
  choose x hx e using fun j => O.mem_deg.1 (hz j)
  obtain ⟨c, F, ne, h, rel⟩ : ∃ (c : X.Form) (F : κ → _), c.val ∉ X.torsion X.A ∧ (∀ j, (words E.U δ p).IsFrac (x j) (q j) c (F j)) ∧
      ∀ᶠ e in atTop, ∀ l, ∑ j, g j l ^ p ^ e • F j e ∈ E.rel := by
    obtain ⟨c, F, ne, h⟩ := Words.exists_common hx
    choose t n H using fun l => (O.eq_zero (Words.IsFrac.sum ne univ fun j => (h j).smul (hg j l) (sub_add_cancel ..))).1 (by simp only [map_sum, map_smul, e, eq])
    have n : (∏ l, t l).val ∉ X.torsion X.A := prod_induction t (fun c => c.val ∉ X.torsion X.A) (fun _ _ => mul_ne) one_ne fun l _ => n l
    refine ⟨_, _, mul_ne n ne, fun j => (h j).expand n, (eventually_all.2 H).mono fun e k l => ?_⟩
    obtain ⟨u, hu⟩ : (t l).val ∣ (∏ l, t l).val := by rw [Form.val_prod]; exact dvd_prod_of_mem _ (mem_univ l)
    refine Set.mem_of_eq_of_mem ?_ (E.rel.smul_of_tower_mem u (k l))
    simp only [hu, Finset.sum_apply, smul_sum, Pi.smul_apply, smul_smul]
    exact sum_congr rfl fun j _ => congrArg (· • _) (by ring)
  choose n B using fun j => (h j).bdd
  replace B (j e) := polyDeg_mono (le_sup (f := n) (mem_univ j)) (B j e)
  obtain ⟨M, π, P⟩ := E.presents δ (univ.sup n)
  obtain ⟨t, ht, H⟩ := H M P.flat P.regular c.deg
  refine ⟨t, ht, ?_⟩
  simp only [← e, ← map_smul]
  refine O.exists_solution P (d := (t.deg + d ·)) (by simpa using hf) ne (fun j => (h (v j)).smul t.mem rfl)
    (fun j e => smul_mem_polyDeg (X.pow_mem t.mem _) (B _ e) (by module)) ?_
  filter_upwards [H, rel] with e H rel
  simpa only [map_smul] using H (fun j => π (F j e)) (fun j => P.mem (B j e)) fun l => by simpa only [map_sum, map_smul] using P.zero (rel l)

theorem mem_smul {J : Ideal X.A} [X.Homog J] {z a F} (h : (words E.U δ p).IsFrac z a c F)
    (H : ∀ᶠ e in atTop, Ideal.Quotient.mkₐ X.A E.rel (F e) ∈ (J.map (X.frobenius p e).ring • ⊤ : Submodule X.A _)) : O.q z ∈ (J • ⊤ : Submodule X.A O.B) := by
  obtain ⟨_, s, rfl⟩ := exists_forms (IsNoetherian.noetherian J)
  obtain ⟨n, B⟩ := h.bdd
  obtain ⟨M, π, P⟩ := E.presents δ n
  obtain ⟨σ, eq⟩ := exists_desc (u := (Ideal.Quotient.mkₐ X.A E.rel).toLinearMap) Ideal.Quotient.mk_surjective π fun _ z => P.zero (Ideal.Quotient.eq_zero_iff_mem.1 z)
  refine Near.mem_span_smul.2 ((O.exists_solution (κ' := Unit) P (d := fun i => a - (s i).deg) (f := fun i _ => (s i).val) (fun i _ => by simpa using (s i).mem) h.ne
    (fun _ => h) (fun _ => B) (H.mono fun e m => ?_)).imp fun _ e => e ())
  have := Submodule.smul_top_le_comap_smul_top _ σ m
  rw [Ideal.map_span, ← Set.range_comp, Submodule.mem_comap, Near.mem_span_smul] at this
  exact this.imp fun _ h _ => h.trans (eq _)

end Ops

end ArthurParameters.Nef
