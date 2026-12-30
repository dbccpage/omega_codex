import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.TateMethod
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Sen.Fib
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {R G Q : Type} [NormedCommRing R] [NormedAlgebra (Qp p) R] [Group G] [TopologicalSpace G]
  [NormedCommRing Q] [Algebra R Q] (F : Fib p R G Q) (δ : G →ₜ* R) [IsBoundedSMul R Q]

def d : Q →ₗ[R] G → Q := .pi fun g => δ g • (F.ρ g).toLinearMap - .id
theorem d_apply (x g) : F.d δ x g = δ g • F.ρ g x - x := rfl

def Z : Submodule R (G → Q) where
  carrier := {c | Continuous c ∧ ∀ g h, c (g * h) = c g + δ g • F.ρ g (c h)}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun g h => by simp only [Pi.add_apply, a.2, b.2, map_add]; module⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun g h => by simp only [Pi.smul_apply, a.2, map_smul]; module⟩

theorem d_mem (x) : F.d δ x ∈ F.Z δ :=
  ⟨((map_continuous δ).smul (F.cont x)).sub continuous_const, fun g h => by simp only [d_apply, map_mul, F.mul, map_sub, map_smul]; module⟩

structure IsWt (w : R) : Prop where
  h0 : ∀ r, (∃ x, F.d δ x = 0 ∧ F.ev x = r) ↔ w * r = 0
  inj : ∀ x, F.d δ x = 0 → F.ev x = 0 → x = 0
  h1 : ∃ e : F.Z δ →ₗ[R] R ⧸ Ideal.span {w}, ∀ c, (∀ x, F.d δ x = c.1 → e c = 0) ∧ (∃ s, F.d δ s = w • c.1 ∧ e c = Ideal.Quotient.mk _ (F.ev s)) ∧
    ∀ r, e c = Ideal.Quotient.mk _ r → ∃ y, ∀ g, c.1 g - F.d δ y g ∈ (Ideal.span {algebraMap R Q r}).closure

variable [IsTopologicalGroup G] [CompactSpace G]

theorem shapiro {s : Set G} (o : IsOpen ((Subgroup.closure s).topologicalClosure : Set G)) : ∃ e : Q, (∀ g ∈ s, F.ρ g e = e) ∧ F.ev e = 1 ∧
    (∀ x ∈ F.sm s, e * x = F.ev x • e) ∧ (∀ x, F.d δ x = 0 → e * x = 0 → x = 0) ∧
    ∀ I : Ideal Q, IsClosed (I : Set Q) → (∀ g, ∀ x ∈ I, F.ρ g x ∈ I) → ∀ c ∈ F.Z δ, (∀ g ∈ s, e * c g ∈ I) →
      ∃ y, (∀ g, c g - F.d δ y g ∈ I) ∧ ∃ z ∈ I, F.ev y = F.ev z := by
  have le : s ⊆ (Subgroup.closure s).topologicalClosure := Subgroup.subset_closure.trans subset_closure
  have min := fun (T : Subgroup G) (h : s ⊆ T) => Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le T).2 h)
  generalize (Subgroup.closure s).topologicalClosure = U at *
  have := @Fintype.ofFinite _ (U.quotient_finite_of_isOpen o)
  obtain ⟨e, f, t, v, k⟩ := F.exists_idem (U.isClosed_of_isOpen o)
  have v1 : F.ev e = 1 := by simpa [F.one] using v 1
  refine ⟨e, fun g h => f g (le h), v1, fun x m => F.map_eq_of_eq_on_fixed m (e • .id R Q) (F.ev.toContinuousLinearMap.smulRight e) fun a h => k a <|
    min ((MulAction.stabilizer (Γ p) a).comap (gal.comp F.κ).toMonoidHom) h (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_of_mem_nhds _ (F.ev_fix a))),
    fun x h z => ?_, fun I cl st c hc h => ?_⟩
  · rw [← one_mul x, ← t, Finset.sum_mul]
    exact Finset.sum_eq_zero fun q _ => by rw [← show δ q.out • F.ρ q.out x = x from sub_eq_zero.1 (congrFun h _), mul_smul_comm, ← map_mul, z]; simp
  have E : ∀ g u, e * c u ∈ I → F.ρ g e * c (g * u) - F.ρ g e * c g ∈ I := fun g u m => by
    simpa [hc.2, mul_add] using I.smul_of_tower_mem (δ g) (st g _ m)
  have c1 : c 1 = 0 := by simpa [F.one] using hc.2 1 1
  have A : ∀ u ∈ U, e * c u ∈ I := fun u m => (min
    { carrier := {u | u ∈ U ∧ e * c u ∈ I}
      one_mem' := by simp [c1]
      mul_mem' := fun {a b} h k => ⟨mul_mem h.1 k.1, by simpa [f a h.1] using add_mem (E a b k.2) h.2⟩
      inv_mem' := fun {a} h => ⟨inv_mem h.1, by simpa [f _ (inv_mem h.1), c1] using E a⁻¹ a h.2⟩ }
    (fun g m => ⟨le m, h g m⟩) ((U.isClosed_of_isOpen o).inter (cl.preimage (continuous_const.mul hc.1))) m).2
  refine ⟨-∑ q : G ⧸ U, F.ρ q.out e * c q.out, fun g => ?_, ?_⟩
  · have := sum_out (U := U) (fun g => Ideal.Quotient.mk I (F.ρ g e * c g)) (fun g u m => Ideal.Quotient.eq.2 (by
      rw [F.mul, f u m]; exact E g u (A u m))) g
    rw [← map_sum, ← map_sum, Ideal.Quotient.eq] at this
    simp only [F.mul, hc.2, mul_add, Finset.sum_add_distrib, mul_smul_comm, ← map_mul, ← Finset.smul_sum, ← Finset.sum_mul, ← map_sum, t, map_one, one_mul] at this
    rwa [map_neg, Pi.neg_apply, sub_neg_eq_add, d_apply, add_sub]
  · obtain ⟨u, m, h⟩ := sum_ite_out U fun g => F.ev (c g)
    exact ⟨_, neg_mem (A u m), by simp only [map_neg, map_sum, map_mul, v, ite_mul, one_mul, zero_mul, h, v1]⟩

variable [IsUltrametricDist Q] [CompleteSpace Q]

theorem isWt_of_period {V : Subgroup G} (o : IsOpen (V : Set G)) {γ : G} (hγ : γ ∈ V)
    (gen : IsOpen ((Subgroup.closure (insert γ (F.N V))).topologicalClosure : Set G)) (Ω : Qˣ) (v1 : F.ev Ω = 1) {w a : R} (v : Rˣ) (ha : a = 1 + w * v)
    (pn : ∀ n ∈ F.N V, δ n • F.ρ n Ω = Ω) (pγ : δ γ • F.ρ γ Ω = a • Ω.1)
    (dec : ∀ x, (∀ n ∈ F.N V, F.ρ n x = x) → (F.ρ γ (a • F.ρ γ x - x) = a • F.ρ γ x - x → x ∈ F.sm (insert γ (F.N V))) ∧
      ∃ y ∈ F.sm (F.N V), x - (a • F.ρ γ y - y) ∈ F.sm (insert γ (F.N V))) : F.IsWt δ w := by
  obtain ⟨e, f, e1, sm, tr, cor⟩ := F.shapiro δ gen
  simp only [Set.forall_mem_insert] at f cor
  have tn : ∀ n ∈ F.N V, ∀ x, δ n • F.ρ n (x * Ω) = F.ρ n x * Ω := fun n h x => by rw [map_mul, ← mul_smul_comm, pn n h]
  have dn : ∀ n ∈ F.N V, ∀ x, F.d δ (x * Ω) n = (F.ρ n x - x) * Ω := fun n h x => by rw [d_apply, tn n h, sub_mul]
  have dγ : ∀ x, F.d δ (x * Ω) γ = (a • F.ρ γ x - x) * Ω := fun x => by rw [d_apply, map_mul, ← mul_smul_comm, pγ]; simp [sub_mul]
  have sur : ∀ x : Q, ∃ y : Q, x = y * Ω := fun x => ⟨x * ↑Ω⁻¹, by simp⟩
  obtain ⟨S, hS⟩ : ∃ S : Submodule R ((G → Q) × R), ∀ {c r}, (c, r) ∈ S ↔ (∀ n ∈ F.N V, c n = 0) ∧ e * c γ = (r * v) • e * Ω :=
    ⟨{ carrier := {x | (∀ n ∈ F.N V, x.1 n = 0) ∧ e * x.1 γ = (x.2 * v) • e * Ω}
       zero_mem' := by simp
       add_mem' := fun a b => ⟨fun n h => by simp [a.1 n h, b.1 n h], by simp [mul_add, a.2, b.2, add_mul, add_smul]⟩
       smul_mem' := fun r _ a => ⟨fun n h => by simp [a.1 n h], by simp [a.2, mul_smul]⟩ }, .rfl⟩
  have A : ∀ x r, (F.d δ x, r) ∈ S → w * F.ev x = r ∧ (F.ev x = 0 → e * x = 0) := fun x r h => by
    obtain ⟨x, rfl⟩ := sur x
    obtain ⟨h, k⟩ := hS.1 h
    rw [dγ, ← mul_assoc, Units.mul_left_inj] at k
    replace k : a • F.ρ γ (e * x) - e * x = (r * v) • e := by rw [← k]; simp [f.1, mul_sub]
    have := sm _ ((dec (e * x) fun n m => by
      rw [map_mul, f.2 n m, show F.ρ n x = x by simpa [dn n m, sub_eq_zero] using h n m]).1 (by rw [k, map_smul, f.1]))
    rw [← mul_assoc, sm e ((dec e f.2).1 (by simp [f.1])), map_mul, e1, one_smul, one_mul] at this
    have k := congrArg F.ev k
    simp only [this, map_sub, map_smul, f.1, e1, smul_eq_mul, ha] at k
    rw [map_mul, v1, mul_one]
    exact ⟨v.mul_left_inj.1 (by linear_combination k), fun z => by simp [← mul_assoc, this, z]⟩
  have B : ∀ c : F.Z δ, ∃ y r, (c.1 - F.d δ y, r) ∈ S := fun c => by
    choose b hb using fun g => sur (c.1 g)
    obtain ⟨y, hy⟩ := (F.descent o).1 b ((c.2.1.mul_const ↑Ω⁻¹).congr (by simp [hb])) fun n m g => Ω.mul_left_inj.1 (by
      simpa only [hb, tn n m, add_mul] using c.2.2 n g)
    have z : ∀ n ∈ F.N V, (c.1 - F.d δ (y * Ω)) n = 0 := fun n m => by simp [hb, dn n m, hy n m]
    have k := (sub_mem c.2 (F.d_mem δ (y * Ω))).2
    generalize hc : c.1 - F.d δ (y * Ω) = c' at z k
    obtain ⟨x, hx⟩ := sur (c' γ)
    obtain ⟨u, hu, m⟩ := (dec x fun n m => by
      obtain ⟨n', m', e⟩ := F.normal hγ m
      have := congrArg c' e
      rw [k, k, hx, tn n m] at this
      simpa [z n m, z n' m'] using this).2
    refine ⟨y * Ω + u * Ω, F.ev (x - (a • F.ρ γ u - u)) * ↑v⁻¹, ?_⟩
    rw [map_add, ← sub_sub, hc, hS, Units.inv_mul_cancel_right, ← sm _ m]
    exact ⟨fun n m => by simp [z n m, dn n m, F.rep_apply_eq_self_of_mem hu m], by rw [Pi.sub_apply, hx, dγ]; ring⟩
  have C : (F.d δ Ω, w) ∈ S := hS.2 ⟨fun n m => sub_eq_zero.2 (pn n m), by simp [d_apply, pγ, ha, add_smul]⟩
  have D : ∀ c ∈ F.Z δ, ∀ r, (c, w * r) ∈ S → ∃ x, F.d δ x = c ∧ F.ev x = r := fun c hc r m => by
    obtain ⟨h, k⟩ := hS.1 (show (c - F.d δ (r • Ω.1), 0) ∈ S by simpa [mul_comm] using sub_mem m (S.smul_mem r C))
    obtain ⟨y, h, z, z0, k⟩ := cor ⊥ isClosed_singleton (by simp) _ (sub_mem hc (F.d_mem δ (r • Ω.1))) ⟨by rw [k]; simp, fun n m => by rw [h n m]; simp⟩
    exact ⟨y + r • Ω.1, funext fun g => by simp [← sub_eq_zero.1 (h g)], by simp [k, show z = 0 from z0, v1]⟩
  refine ⟨fun r => ⟨fun ⟨x, h, k⟩ => k ▸ (A x 0 (h ▸ zero_mem S)).1, fun h => D 0 (zero_mem _) r (h ▸ zero_mem S)⟩,
    fun x h z => tr x h ((A x 0 (h ▸ zero_mem S)).2 z), ?_⟩
  choose y r B using B
  have U : ∀ c x t, (c.1 - F.d δ x, t) ∈ S → Ideal.Quotient.mk (.span {w}) (r c) = Ideal.Quotient.mk _ t := fun c x t m =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (Dvd.intro _ (A (x - y c) _ (by simpa using sub_mem (B c) m)).1))
  refine ⟨⟨⟨fun c => Ideal.Quotient.mk _ (r c), fun b c => U _ (y b + y c) (r b + r c) (by simpa [add_sub_add_comm] using add_mem (B b) (B c))⟩,
    fun t c => U _ (t • y c) (t * r c) (by simpa [smul_sub] using S.smul_mem t (B c))⟩,
    fun c => ⟨fun x h => U c x 0 (by rw [h, sub_self]; exact zero_mem S), ?_, fun t h => ?_⟩⟩
  · obtain ⟨x, h, k⟩ := D _ (Submodule.smul_mem _ w (sub_mem c.2 (F.d_mem δ _))) _ (S.smul_mem w (B c))
    exact ⟨x + w • y c, by simp [h, smul_sub], by simp [k]; rfl⟩
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  obtain ⟨x, m⟩ : ∃ x, (c.1 - F.d δ x, t) ∈ S := ⟨y c + u • Ω.1, by simpa [hu, sub_sub] using sub_mem (B c) (S.smul_mem u C)⟩
  obtain ⟨z, h, -⟩ := cor (Ideal.span {algebraMap R Q t}).closure isClosed_closure (fun g x m => map_mem_closure (map_continuous _) m fun x m =>
      Ideal.mem_span_singleton.2 (AlgHomClass.commutes (F.ρ g) t ▸ map_dvd _ (Ideal.mem_span_singleton.1 m))) _ (sub_mem c.2 (F.d_mem δ x))
    ⟨subset_closure (Ideal.mem_span_singleton.2 (by rw [(hS.1 m).2, Algebra.smul_def]; simp [mul_assoc])), fun n k => by rw [(hS.1 m).1 n k]; simp⟩
  exact ⟨x + z, by simpa [sub_sub] using h⟩

end ArtinSoluble.L.Blk.Sen.Fib
