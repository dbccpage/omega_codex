import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.DeepNormComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Statement

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d) (h : (convex P).Convex) (𝒦 : Set (Deg h))

local notation "𝐡" => Tests.Space.polar h

abbrev stage (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] : Robustness.Ranks.Stage d :=
  ⟨⟨X.self.all.rich h, ⟨R⟩⟩, Transport.Frame.moves X.self h, 𝐡, .polar, Robustness.Inner.kind ((X.self.all.cox h).form '' 𝒦)⟩

variable {X h 𝒦} {A : MatrixSequenceModule X} (L : A.SubspaceToLatticeMap h) {T : Test (X.self.all.axes h)} {N K K' : ℕ} {δ : ℝ} {η ζ m : ℝ≥0}

theorem form_x {g : Deg h} (p : 0 ≤ g.1) : ((X.self.all.cox h).form g).x = X.self.all.of g 1 := ite_eq_left p

theorem gauge_sub {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] {U W : Submodule R V} {a : ℝ≥0∞} {x y : ℝ≥0} (le : W ≤ U) (top : 𝔤 U ⊥ ≤ a + x) (bot : a ≤ 𝔤 W ⊥ + y)
    (fin : a ≠ ∞ := by finiteness) : 𝔤 U W ≤ ↑(x + y) := ENNReal.le_of_add_le_add_right fin <| by
  nth_grw 1 [bot]; grw [← add_assoc, Gauge.add_of_le _ le bot_le, top]; exact le_of_eq (by push_cast; ring)

namespace MatrixSequenceModule.SubspaceToLatticeMap

theorem row_mono (M : Robustness.Sub (X.self.all.deg h) (L.action.exact h L.θ).hom) {a b : Deg h} (l : a.1 ≤ b.1) : M.row a ≤ M.row b := by
  have k := M.stable (Tests.Filtration.of_mem (b - a) 1)
  rwa [IsAction.hom_of (g := b - a) _ (X.self.all.one (sub_nonneg.2 l)), (L.action.exact h L.θ).one] at k

variable (δ) in
def whole (Z : A.Sub) : Robustness.Sub (X.self.all.deg h) (L.action.exact h L.θ).hom :=
  ⟨fun D => L.of Z (D + δ • 𝐡), fun _ _ _ m v => (IsAction.keeps (N := fun D => L.of Z (D + δ • 𝐡)) _).2 (fun _ _ _ m => L.lattice _ _ (by simpa using L.θ.2 m)) m v⟩

variable (N δ) in
def sub (Z : A.Sub) := L.whole δ Z ⊓ ⟨gen (X.self.all.deg h) (L.action.exact h L.θ).hom (L.of Z (N • 𝐡 + δ • 𝐡)) 0, fun _ _ _ m v => keeps_gen m v⟩

theorem row_sub (up : 0 ≤ h.1) (Z) {n} (l : n ≤ N) : (L.sub N δ Z).row (n • 𝐡) = L.of Z (n • 𝐡 + δ • 𝐡) := inf_of_le_left fun v m =>
  L.row_mono ⟨_, fun _ _ _ m v => keeps_gen m v⟩ (a := 0) (nsmul_nonneg up n) (by
    simpa using! mem_gen (𝒜 := X.self.all.deg h) (ρ := (L.action.exact h L.θ).hom) (a := 0) (c := 0) (x := 1) (by simpa using SetLike.one_mem_graded _)
      (L.row_mono (L.whole δ Z) (a := n • 𝐡) (b := N • 𝐡) (nsmul_le_nsmul_left up l) m))

theorem map_sub {f : Module.End A.R L.V} {Z Z'} (comm : Commutes (L.action.exact h L.θ).hom (L.action.exact h L.θ).hom f) (le : ∀ D, (L.of Z D).map f ≤ L.of Z' D) (D) :
    ((L.sub N δ Z).row D).map f ≤ (L.sub N δ Z').row D := (Submodule.map_inf_le _).trans <| inf_le_inf (le _) <| Submodule.map_le_iff_le_comap.2 <|
  gen_le fun x m v k => Submodule.mem_comap.2 (comm x v ▸ mem_gen m (le _ ⟨v, k, rfl⟩))

theorem sub_mono {Z Z'} (le : Z ≤ Z') : L.sub N δ Z ≤ L.sub N δ Z' := fun D =>
  (Submodule.map_id _).ge.trans (L.map_sub (fun _ _ => rfl) (fun D => (Submodule.map_id _).trans_le (L.mono le D)) D)

theorem finite_sub (large : IsLarge h.1) {Z} (fin : 𝔤 (L.of Z ((d + N) • 𝐡 + δ • 𝐡)) ⊥ ≠ ∞) : (L.sub N δ Z).IsFinite := fun D => by
  obtain ⟨⟨U, cv, le⟩, up⟩ := And.intro (FormsAsCovers.Summit.Model.exists_convex_ge D) large.nonneg
  obtain ⟨n, le⟩ : ∃ n : ℕ, D.1 ≤ n • h.1 := (tendsto_natCast_atTop_atTop.eventually (large.eventually_le cv)).exists.imp fun n k => le.trans (k.trans_eq (Nat.cast_smul_eq_nsmul ..))
  refine ne_top_of_le_ne_top ?_ (Gauge.mono_left 𝔤 (inf_le_right.trans (L.row_mono _ (b := (d + n) • 𝐡) (le.trans (nsmul_le_nsmul_left up le_add_self)))))
  clear le
  induction n with
  | zero => exact ne_top_of_le_ne_top fin (Gauge.mono_left _ (gen_le fun x m v k => (L.whole δ Z).stable (a := N • 𝐡) (by simpa [add_smul] using m) k))
  | succ n i =>
    have : Transport.Same (X.self.all.axes h) (X.self.all.axes h) := by constructor <;> exact fun i => ⟨1, Ideal.subset_span ⟨i, (pow_one _).symm⟩⟩
    rw [← add_assoc, succ_nsmul]
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ne_top_of_le_ne_top i ((Gauge.map_bot ..).trans_le (Gauge.anti_right _ bot_le)))
      ((Gauge.mono_left _ (gen_spans (X.self.all.rich h) (X.self.all.axes h) h.2 ((sub_zero ((d + n) • 𝐡)).symm ▸ sub_mem_nef _ le_self_add))).trans (Gauge.iSup_le_sum ..))

variable (𝒦 N δ) in
def killed (Γ Z : A.Sub) := L.sub N δ Z ⊔ .sum 𝒦 (L.sub N δ Γ).twist

set_option maxHeartbeats 800000 in
theorem related {Φ : A.Sub} {Γ Z : Bool → A.Sub} {ℓ ℓ' : Bool → ℕ → ℝ≥0} {a a' : Bool → _} (wide : IsLarge h.1) (effective : ∀ g ∈ 𝒦, 0 ≤ g.1) (far : d + N ≤ K) (pos : 0 < η) (le : η ≤ ζ)
    (bound : ∀ k, ℓ k N + η ≤ m) (inside : ∀ k, Z k ≤ Γ k ⊓ Φ)
    (top : ∀ k, L.Keeps T N K K' δ η (Γ k) (ℓ k) (a k)) (bot : ∀ k, L.Keeps T N K K' δ η (Z k) (ℓ' k) (a' k))
    (maps : ∀ k, ∃ π : Module.End A.R A.N, (∀ s, Commute π (A.y s)) ∧ Φ.map π ≤ Γ k ∧ (Z k).map π = Z k ∧ (Z !k).map π = ⊥ ∧ 𝔤 (L.of (Γ k) 0) (L.of (Φ.map π) 0) ≤ ↑(L.μ * ζ))
    (short : ∀ k, ∀ n ≤ K, letI D := n • 𝐡 + δ • 𝐡; 𝔤 (L.of (Γ k) D) ⊥ ≤ L.μ * ℓ k n + ↑(L.μ * η) ∧ 𝔤 (L.of (Z k) D) ⊥ ≤ L.μ * ℓ' k n + ↑(L.μ * η) ∧
      𝔤 (L.of Φ D) ⊥ ≤ L.μ * (ℓ k n + ℓ' (!k) n + ζ))
    (joint : ∀ k, ∀ n ∈ Finset.Icc 1 N, 𝔤 ((L.killed 𝒦 N δ (Γ k) (Z k)).row (n • 𝐡)) ⊥ ≤ L.μ * ℓ' k n + ↑(L.μ * η))
    {G : ∀ (V : ModuleCat.{0} A.R) (ρ : _ →+* Module.End A.R V), Robustness.Sub (X.self.all.deg h) ρ → Prop} (good : ∀ k, G (.of _ L.V) _ (L.sub N δ (Γ k))) :
    Test.Related (l := stage X h 𝒦 A.R) T N (L.μ * m) ((K + K' + 1) * (L.μ * η)) ((5 * K' + 4) * (L.μ * ζ))
      (∑ i ∈ .range L.n, L.weight i * ((a true - a' true) - (a false - a' false)) (L.label i)) G := by
  have z := L.pos
  have whole {Γ ℓ a} (k : L.Keeps T N K K' δ η Γ ℓ a) := k (f := L.μ * η) (L.lattice Γ) (L.mono le_top) (by positivity) le_rfl (by simp)
  have row (Z) {n} := L.row_sub (N := N) (δ := δ) wide.nonneg Z (n := n)
  have low (k) := whole (bot k) (short k · · |>.2.1)
  refine ⟨.of _ L.V, _, L.sub N δ Φ, L.sub N δ (Z true ⊔ Z false), fun k => ∑ i ∈ .range L.n, L.weight i * (a k - a' k) (L.label i),
    L.finite_sub wide (ne_top_of_le_ne_top (by finiteness) (short true _ far).2.2), by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib], fun k => ?_⟩
  obtain ⟨⟨π, comm, into, same, zero, onto⟩, large, test⟩ := And.intro (maps k) (whole (top k) (short k · · |>.1))
  obtain ⟨f, commutes, image⟩ := L.lift π comm
  replace commutes := IsAction.commutes (L.action.exact h L.θ) (L.action.exact h L.θ) fun _ _ m => commutes (L.θ.2 m)
  have both : Z true ⊔ Z false = Z k ⊔ Z !k := by cases k; exacts [sup_comm .., rfl]
  have sub : L.killed 𝒦 N δ (Γ k) (Z k) ≤ L.sub N δ (Γ k) := sup_le (L.sub_mono ((inside k).trans inf_le_left)) fun D => iSup₂_le fun g m =>
    L.row_mono (L.sub N δ (Γ k)) (sub_le_self _ (effective g m))
  have gap (n) (o : n ∈ Finset.Icc 1 N) : 𝔤 ((L.killed 𝒦 N δ (Γ k) (Z k)).row (n • 𝐡)) ((L.sub N δ (Z k)).row (n • 𝐡)) ≤ _ :=
    gauge_sub le_sup_left (joint k n o) (row _ (Finset.mem_Icc.1 o).2 ▸ (low k).1 n (by grind))
  have has {Z x} (t : T.Has (L.action.exact h L.θ).hom N (fun D => L.of Z (D + δ • 𝐡)) (K' * (L.μ * η)) x) :
      T.Has (L.action.exact h L.θ).hom N (L.sub N δ Z).row ((K + K' + 1) * (L.μ * η)) x :=
    (t.near (δ := 0) fun n l => ⟨(Gauge.eq_zero _ (row Z l).ge).le, (Gauge.eq_zero _ (row Z l).le).le⟩).mono le_rfl (by rw [add_zero]; gcongr; exact le_add_right le_add_self)
  refine ⟨L.sub N δ (Γ k), L.killed 𝒦 N δ (Γ k) (Z k), f, _, ⟨L.finite_sub wide (ne_top_of_le_ne_top (by finiteness) (short k _ far).1), sub, ?_, ?_, fun c nef => ?_, ?_,
    L.sub N δ (Z k), le_sup_left, fun n o => (gap n o).trans (ENNReal.coe_le_coe.2 ((le_add_self (b := K * (L.μ * η))).trans_eq (by ring))), has (low k).2⟩,
    ⟨commutes, good k⟩, fun D => ?_, fun n o => ?_⟩
  · rintro _ ⟨g, s, m, u, rfl⟩ D
    rw [IsAction.hom_of _ m]; exact Gauge.eq_zero _ ((inf_le_inf_right _ inf_le_left).trans (L.injective _ _ (L.θ.2 m) (u.map (L.θ.1.comp X.self.fn))).le)
  · rintro _ ⟨g, m, rfl⟩ D
    rw [form_x (effective g m), IsAction.hom_of _ (X.self.all.one (effective g m)), (L.action.exact h L.θ).one, Module.End.one_eq_id, Submodule.map_id]
    exact le_sup_of_le_right (le_iSup₂_of_le g m (congrArg (L.sub N δ (Γ k)).row (add_sub_cancel_right D g)).ge)
  · refine ENNReal.toReal_le_coe_of_le_coe (b := L.μ * m) ((Gauge.mono_left _ (inf_le_left (a := L.of _ _))).trans
      (le_trans ?_ ((short k N (le_of_add_le_right far)).1.trans (by grw [← bound k, mul_add]; rfl))))
    obtain ⟨s, m, u, -⟩ := Free.exists_scalar X.self nef
    rw [← Gauge.map_add_ker _ (L.u (X.self.fn s)), L.injective _ _ (fn_mem m) (u.map _), Gauge.self, add_zero]
    exact Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 (L.lattice _ _ (by rw [add_sub_add_right_eq_sub]; exact fn_mem m)))
  · simpa only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_add_cancel] using has test
  · refine ⟨L.map_sub commutes (fun _ => (image ..).trans_le (L.mono into _)) D, le_sup_of_le_left (L.map_sub commutes (fun _ => ?_) D)⟩
    rw [image, both, Submodule.map_sup, same, zero, sup_bot_eq]
  have l : n ≤ K := by grind
  have fills := gauge_sub (a := L.μ * ℓ k n) (L.mono into _) (short k n l).1 ((top k (L.lattice _) (L.mono le_top) (mul_pos z (pos.trans_le le)) (by gcongr) onto
    fun n l => (Gauge.mono_left _ (L.mono into _)).trans ((short k n l).1.trans (by gcongr))).1 n l)
  have near := gap n o
  change 𝔤 ((L.sub N δ Φ).row (n • 𝐡)) ((L.sub N δ _).row (n • 𝐡)) + 𝔤 ((L.sub N δ _).row (n • 𝐡)) ((L.killed 𝒦 N δ _ _).row (n • 𝐡)) ≤
    2 * 𝔤 (((L.sub N δ Φ).row (n • 𝐡)).map f) ((L.killed 𝒦 N δ _ _).row (n • 𝐡)) + _
  simp only [row _ (Finset.mem_Icc.1 o).2, image, both] at near ⊢
  obtain ⟨⟨-, small, size⟩, x, y⟩ := And.intro (short k n l) (And.intro (large n l) ((low !k).1 n l))
  generalize (L.killed 𝒦 N δ _ _).row _ = W at near; generalize n • 𝐡 + δ • 𝐡 = D at *
  have sum : 𝔤 (L.of (Z k) D) ⊥ + 𝔤 (L.of (Z !k) D) ⊥ ≤ 𝔤 (L.of (Z k ⊔ Z !k) D) ⊥ := by
    rw [← Gauge.map_add_ker _ f (L.of (_ ⊔ _) D), image, Submodule.map_sup, same, zero, sup_bot_eq]
    gcongr; exact le_inf (L.mono le_sup_right D) (by rw [LinearMap.le_ker_iff_map, image, zero, L.bot]; rfl)
  have quot : 𝔤 (L.of Φ D) (L.of (Z k ⊔ Z !k) D) ≤ 𝔤 (L.of (Γ k) D) (L.of (Z k) D) + ↑((2 * K' + 1) * (L.μ * ζ)) := by
    refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (ne_top_of_le_ne_top (by finiteness) size)
      (Gauge.mono_left _ (L.mono (sup_le ((inside k).trans inf_le_right) ((inside !k).trans inf_le_right)) D))) ?_
    grw [Gauge.add_of_le _ (L.mono (sup_le ((inside k).trans inf_le_right) ((inside !k).trans inf_le_right)) D) bot_le, size, mul_add, mul_add, x, y, ← sum,
      Gauge.triangle _ (L.of (Γ k) D) (L.of (Z k) D) ⊥, le]
    exact le_of_eq (by push_cast; ring)
  grw [quot, Gauge.triangle _ _ W (L.of (Z k) D), near, Gauge.triangle _ (L.of (Γ k) D) (L.of (Φ.map π) D) W, fills, le]
  exact le_of_eq (by push_cast; ring)

end MatrixSequenceModule.SubspaceToLatticeMap

end FormsAsCovers.Summit.Diagonal
