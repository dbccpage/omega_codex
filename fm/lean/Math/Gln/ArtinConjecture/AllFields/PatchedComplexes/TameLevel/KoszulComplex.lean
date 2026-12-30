import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.DifferentialModule
import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.AlmostRegularSequence
noncomputable section
namespace ArtinAllFields.Tm
open CategoryTheory CyclicPatchedModules
variable {R P ι M M₀ Q V : Type} [CommRing R] [CommRing P] [Algebra R P] [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]
  [AddCommGroup M₀] [Module R M₀] [Module P M₀] [IsScalarTower R P M₀] [AddCommGroup Q] [Module R Q] [AddCommGroup V] [Module R V] {𝔟 𝔡 : Ideal R}

variable (𝔟) in
def Acyc (d : M → M) (N : Submodule P M) (δ : P) : Prop := ∀ (Y : Type) [AddCommGroup Y] [Module R Y] [Module.Projective R Y] (e : Y →ₗ[R] Y)
  (f : Y →ₗ[R] M), (∀ y, e (e y) = 0) → (∀ y, f y ∈ N) → (∀ y, d (f y) - f (e y) ∈ Sm 𝔟 M) →
    ∃ h : Y →ₗ[R] M, (∀ y, h y ∈ N) ∧ ∀ y, δ • f y - (d (h y) + h (e y)) ∈ Sm 𝔟 M

theorem mem_of_eq {N : Submodule P M} {a b : M} (h : a ∈ N) (e : b = a) : b ∈ N := e ▸ h

theorem mem_idealSmulTop_prod_iff {m : M × M} : m ∈ Sm 𝔟 _ ↔ m.1 ∈ Sm 𝔟 _ ∧ m.2 ∈ Sm 𝔟 _ :=
  ⟨fun h => ⟨linearMap_apply_mem_idealSmulTop (.fst R M M) h, linearMap_apply_mem_idealSmulTop (.snd R M M) h⟩, fun h => by simpa using add_mem (linearMap_apply_mem_idealSmulTop (.inl R M M) h.1) (linearMap_apply_mem_idealSmulTop (.inr R M M) h.2)⟩

theorem Acyc.cone {d : M →ₗ[P] M} {N : Submodule P M} {δ t D : P} (H : Acyc 𝔟 d N δ) (dd : ∀ m, d (d m) = 0) (dN : ∀ m ∈ N, d m ∈ N)
    (le : ∀ m ∈ Sm 𝔟 M, m ∈ N) (reg : ∀ m, t • m ∈ N → D • m ∈ N) {N' : Submodule P (M × M)} (hN : ∀ m, m ∈ N' ↔ ∃ w, m.2 - t • w ∈ N) :
    Acyc 𝔟 (coneDifferential d t) N' (δ * δ * D) := fun Y _ _ _ e f ee mem ch => by
  have sm (a : P) {m} (h : m ∈ Sm 𝔟 M) : a • m ∈ Sm 𝔟 M := linearMap_apply_mem_idealSmulTop (a • .id) h
  simp only [mem_idealSmulTop_prod_iff, hN] at mem ch ⊢
  obtain ⟨w, hw⟩ := lift_range (t • N.mkQ.restrictScalars R) (N.mkQ.restrictScalars R ∘ₗ .snd R M M ∘ₗ f)
    fun y => (mem y).imp fun _ h => ((Submodule.Quotient.eq N).2 h).symm
  replace hw (y) : (f y).2 - t • w y ∈ N := (Submodule.Quotient.eq N).1 (hw y).symm
  obtain ⟨h, mh, k₁⟩ := H Y (-e) (D • (.fst R M M ∘ₗ f + d.restrictScalars R ∘ₗ w - w ∘ₗ e)) (by simpa)
    (fun y => reg _ (mem_of_eq (add_mem (sub_mem (le _ (ch y).2) (dN _ (hw y))) (hw (e y))) (by simp; module)))
    fun y => mem_of_eq (sm (-D) (ch y).1) (by simp [dd, ee]; module)
  obtain ⟨g, mg, k₂⟩ := H Y e ((δ * D) • (.snd R M M ∘ₗ f - t • w) + t • h) ee (fun y => add_mem (N.smul_mem _ (hw y)) (N.smul_mem _ (mh y)))
    fun y => mem_of_eq (sub_mem (sm (δ * D) (ch y).2) (sm t (k₁ y))) (by simp; module)
  exact ⟨((δ * δ * D) • w - δ • h).prod g, fun y => ⟨0, by simpa using mg y⟩, fun y =>
    ⟨mem_of_eq (sm δ (k₁ y)) (by simp; module), mem_of_eq (k₂ y) (by simp; module)⟩⟩

theorem Acyc.inverse [Module.Projective R M] [Module.Projective R Q] {d : M →ₗ[R] M} {e : Q →ₗ[R] Q} {α : M →ₗ[R] Q} {c Δ : R}
    (H : Acyc 𝔟 d ((Sm 𝔟 Q).comap α) c) (dd : ∀ m, d (d m) = 0) (ee : ∀ q, e (e q) = 0) (ch : ∀ m, α (d m) - e (α m) ∈ Sm 𝔟 Q)
    (onto : ∀ q, ∃ m, α m - Δ • q ∈ Sm 𝔟 Q) : ∃ (β : Q →ₗ[R] M) (h : M →ₗ[R] M), (∀ q, β (e q) - d (β q) ∈ Sm 𝔟 M) ∧
      (∀ q, α (β q) - (c * c * Δ) • q ∈ Sm 𝔟 Q) ∧ ∀ m, β (α m) - (c * c * Δ) • m - (d (h m) + h (d m)) ∈ Sm 𝔟 M := by
  obtain ⟨s, hs⟩ := lift_range ((Sm 𝔟 Q).mkQ ∘ₗ α) (Δ • (Sm 𝔟 Q).mkQ) fun q => (onto q).imp fun _ => (Submodule.Quotient.eq _).2
  replace hs (q) : α (s q) - Δ • q ∈ Sm 𝔟 Q := (Submodule.Quotient.eq _).1 (hs q)
  obtain ⟨h, mh, k⟩ := H Q (-e) (d ∘ₗ s - s ∘ₗ e) (by simpa)
    (fun q => by simpa using sub_mem (add_mem (ch (s q)) (linearMap_apply_mem_idealSmulTop e (hs q))) (hs (e q))) (by simp [dd, ee])
  obtain ⟨β, b₁, b₂⟩ : ∃ β : Q →ₗ[R] M, (∀ q, β (e q) - d (β q) ∈ Sm 𝔟 M) ∧ ∀ q, α (β q) - (c * Δ) • q ∈ Sm 𝔟 Q :=
    ⟨c • s - h, fun q => mem_of_eq (neg_mem (k q)) (by simp; module),
      fun q => mem_of_eq (sub_mem ((Sm 𝔟 Q).smul_mem c (hs q)) (Submodule.mem_comap.1 (mh q))) (by simp; module)⟩
  obtain ⟨g, -, k⟩ := H M d (β ∘ₗ α - (c * Δ) • .id) dd (fun m => by simpa using b₂ (α m))
    fun m => by simpa using neg_mem (add_mem (linearMap_apply_mem_idealSmulTop β (ch m)) (b₁ (α m)))
  exact ⟨c • β, g, fun q => mem_of_eq (Submodule.smul_mem _ c (b₁ q)) (by simp; module),
    fun q => mem_of_eq (Submodule.smul_mem _ c (b₂ q)) (by simp; module), fun m => mem_of_eq (k m) (by simp; module)⟩

variable {C K C' : OperatorComplex R ι} {T₀ : Tot P C M₀} {J : Ideal P}

variable (𝔟 M₀) in
def sub (J : Ideal P) : Submodule P M₀ := 𝔟.map (algebraMap R P) • ⊤ ⊔ J • ⊤

theorem mem_sub {m} : m ∈ sub M₀ 𝔟 J ↔ ∃ n ∈ Sm J M₀, m - n ∈ Sm 𝔟 M₀ := by
  have e (m : M₀) : m ∈ 𝔟.map (algebraMap R P) • (⊤ : Submodule P M₀) ↔ m ∈ Sm 𝔟 M₀ := SetLike.ext_iff.1 (Ideal.smul_restrictScalars 𝔟 (⊤ : Submodule P M₀)) m
  simp only [sub, Submodule.mem_sup, e]
  exact ⟨fun ⟨_, a, n, b, e⟩ => ⟨n, b, by rwa [← e, add_sub_cancel_right]⟩, fun ⟨n, a, b⟩ => ⟨_, b, n, a, sub_add_cancel ..⟩⟩

variable (𝔟 T₀ K) in
structure Kos (J : Ideal P) (δ : P) where
  M : Type
  [a : AddCommGroup M] [b : Module R M] [c : Module P M] [e : IsScalarTower R P M] [f : Module.Projective R M]
  T : Tot P K M
  ε : M →ₗ[P] M₀
  onto : Function.Surjective ε
  ch : ∀ m, ε (T.d m) - T₀.d (ε m) ∈ Sm J M₀
  op : ∀ a m, ε (T.op a m) = T₀.op a (ε m)
  deg : ∀ i m, ε (T.inc i (T.pr i m)) = T₀.inc i (T₀.pr i (ε m))
  scalar : ∀ a (t : P), (∀ m, T₀.op a m = t • m) → ∀ m, T.op a m = t • m
  null : ∀ t ∈ J, ∃ h : M →ₗ[P] M, (∀ m, ε (h m) = 0) ∧ ∀ m, t • m = T.d (h m) + h (T.d m)
  acyc : Acyc 𝔟 T.d ((sub M₀ 𝔟 J).comap ε) δ
attribute [instance] Kos.a Kos.b Kos.c Kos.e Kos.f

def Kos.base [Module.Projective R M₀] : Kos 𝔟 C T₀ ⊥ 1 :=
  ⟨M₀, T₀, .id, Function.surjective_id, by simp, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id, fun t h => ⟨0, by simp_all⟩,
    fun Y _ _ _ e f _ m _ => ⟨0, by simp, by simpa [mem_sub] using m⟩⟩

theorem Kos.step {δ t D : P} (k : Kos 𝔟 K T₀ J δ) {a : ι} {c : R} (h : ∀ m, T₀.op a m = (t + algebraMap R P c) • m)
    (reg : ∀ m, t • m ∈ sub M₀ 𝔟 J → D • m ∈ sub M₀ 𝔟 J) : ∃ L, OperatorComplex.IsCone a c K L ∧ Nonempty (Kos 𝔟 L T₀ (.span {t} ⊔ J) (δ * δ * D)) := by
  obtain ⟨L, T, cone, d, op, deg⟩ := k.T.exists_cone (k.scalar a _ h)
  refine ⟨L, cone, ⟨⟨_, T, k.ε ∘ₗ .snd P _ _, k.onto.comp Prod.snd_surjective, fun m => ?_, by simp [op, k.op], by simp [deg, k.deg],
    fun a t h => by simp [op, k.scalar a t h], fun u m => ?_, ?_⟩⟩⟩ <;> rw [d]
  · simp only [LinearMap.comp_apply, coneDifferential_apply, LinearMap.snd_apply, map_add, map_smul, add_sub_assoc, Submodule.sup_smul]
    exact Submodule.add_mem_sup (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t) trivial) (k.ch _)
  · obtain ⟨r, u, hu, rfl⟩ := Ideal.mem_span_singleton_sup.1 m
    obtain ⟨h, z, e⟩ := k.null u hu
    exact ⟨(-h).prodMap h + r • (LinearMap.inl P _ _ ∘ₗ .snd P _ _), by simp [z], fun m => by ext <;> simp [add_smul, e] <;> module⟩
  refine k.acyc.cone k.T.dd (fun m h => ?_) (fun m h => mem_sub.2 ⟨0, zero_mem _, by simpa using linearMap_apply_mem_idealSmulTop (k.ε.restrictScalars R) h⟩)
    (fun m => by simpa using reg (k.ε m)) fun m => ?_
  · obtain ⟨n, a, b⟩ := mem_sub.1 h
    exact mem_sub.2 ⟨_, add_mem (k.ch m) (linearMap_apply_mem_idealSmulTop T₀.d a), mem_of_eq (linearMap_apply_mem_idealSmulTop (T₀.d.restrictScalars R) b) (by simp; abel)⟩
  · rw [Submodule.mem_comap, sub, Submodule.sup_smul, sup_left_comm, Submodule.mem_sup, Submodule.ideal_span_singleton_smul]
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and, exists_exists_eq_and]
    rw [k.onto.exists]
    simp only [← eq_sub_iff_add_eq', exists_eq_right]; simp [sub]

variable (𝔡 𝔟) in
def IsClose (good : ι → Prop) (c : R) (L C' : OperatorComplex R ι) : Prop := ∃ (α : Mat L.X C'.X) (β : Mat C'.X L.X), IsChainMapMod 𝔡 0 α ∧
  (∀ a, good a → Inter 𝔡 0 α (L.op a) (C'.op a)) ∧ IsChainMapMod 𝔟 0 β ∧ Null 𝔟 0 (β ∘[0] α - c • mat (𝟙 L.X)) ∧ Null 𝔟 0 (α ∘[0] β - c • mat (𝟙 C'.X))

variable [Fact 𝔟.FG] [Fact 𝔡.FG] [Module.Projective R Q] {T' : Tot R C' Q} {good : ι → Prop} {α : M₀ →ₗ[R] Q} {Δ : R}

variable (𝔡 T₀ T' good α) in
structure IsMor : Prop where
  ch : ∀ m, α (T₀.d m) - T'.d (α m) ∈ Sm 𝔡 Q
  op : ∀ a, good a → ∀ m, α (T₀.op a m) - T'.op a (α m) ∈ Sm 𝔡 Q
  deg : ∀ i m, α (T₀.inc i (T₀.pr i m)) - T'.inc i (T'.pr i (α m)) ∈ Sm 𝔡 Q

theorem Kos.close {δ : P} {c : R} (k : Kos 𝔟 K T₀ J δ) (hc : δ - algebraMap R P c ∈ J) (le : 𝔡 ≤ 𝔟) (mor : IsMor 𝔡 T₀ T' good α)
    (kill : ∀ m ∈ Sm J M₀, α m ∈ Sm 𝔡 Q) (inj : ∀ m, α m ∈ Sm 𝔟 Q → Δ • m ∈ sub M₀ 𝔟 J) (onto : ∀ q, ∃ m, α m - Δ • q ∈ Sm 𝔟 Q) :
    IsClose 𝔟 𝔡 good (c * Δ * (c * Δ) * Δ) K C' := by
  replace le : Sm 𝔡 Q ≤ Sm 𝔟 Q := Submodule.smul_mono_left le
  obtain ⟨a, ha⟩ : ∃ a : k.M →ₗ[R] Q, ∀ m, a m = α (k.ε m) := ⟨α ∘ₗ k.ε.restrictScalars R, fun _ => rfl⟩
  have ch (m) : a (k.T.d m) - T'.d (a m) ∈ Sm 𝔡 Q := by simpa [ha] using add_mem (kill _ (k.ch m)) (mor.ch (k.ε m))
  have ac : Acyc 𝔟 (k.T.d.restrictScalars R) ((Sm 𝔟 Q).comap a) (c * Δ) := fun Y _ _ _ e f ee m cy => by
    obtain ⟨g, z, eq⟩ := k.null _ hc
    obtain ⟨h, mh, r⟩ := k.acyc Y e (Δ • f) ee (fun y => by simpa using inj (k.ε (f y)) (ha _ ▸ m y))
      fun y => by simpa [smul_sub] using Submodule.smul_mem _ Δ (cy y)
    refine ⟨h - g.restrictScalars R ∘ₗ (Δ • f), fun y => ?_, fun y => mem_of_eq (sub_mem (r y) (linearMap_apply_mem_idealSmulTop (Δ • g.restrictScalars R) (cy y))) ?_⟩
    · obtain ⟨n, u, v⟩ := mem_sub.1 (mh y)
      simpa [ha, z] using add_mem (linearMap_apply_mem_idealSmulTop α v) (le (kill n u))
    · simp only [sub_smul, algebraMap_smul, sub_eq_iff_eq_add] at eq
      simp [eq]; module
  obtain ⟨β, h, b₁, b₂, b₃⟩ := ac.inverse (Δ := Δ) k.T.dd T'.dd (le <| ch ·) fun q => by simpa only [ha] using k.onto.exists.1 (onto q)
  have deg (i m) := le (mor.deg i (k.ε m))
  simp only [← k.deg, ← ha] at deg
  refine ⟨k.T.ent T' a, T'.ent k.T β, Tot.isChainMapMod_entry ch, fun b g => k.T.null T' 0 fun i z => ?_, Tot.isChainMapMod_entry b₁, k.T.null k.T h fun i z => ?_, T'.null T' 0 fun i z => ?_⟩
  · simpa [LevelRaising.comp_zero_apply, Tot.ent, ha, ← k.op, k.T.op_inc, T'.aux_operator_identity] using linearMap_apply_mem_idealSmulTop (T'.pr i) (mor.op b g (k.ε (k.T.inc i z)))
  · refine mem_of_eq (linearMap_apply_mem_idealSmulTop (k.T.pr i) (sub_mem (b₃ (k.T.inc i z)) (linearMap_apply_mem_idealSmulTop β (deg i (k.T.inc i z))))) ?_
    simp [LevelRaising.comp_zero_apply, Tot.ent, Tot.projIncl]; abel
  · simpa [LevelRaising.comp_zero_apply, Tot.ent, Tot.projIncl] using linearMap_apply_mem_idealSmulTop (T'.pr i) (add_mem (deg i (β (T'.inc i z))) (b₂ (T'.inc i z)))

def expo : ℕ → ℕ
  | 0 => 0
  | n + 1 => expo n + expo n + 1

theorem koszul_snoc {l : List (ι × R)} {a c L} (h : OperatorComplex.IsKoszul l C K) (k : OperatorComplex.IsCone a c K L) : OperatorComplex.IsKoszul (l ++ [(a, c)]) C L := by
  induction l generalizing C with
  | nil => cases h; exact ⟨L, k, rfl⟩
  | cons _ _ ih => exact h.imp fun _ h => ⟨h.1, ih h.2⟩

variable [Module.Projective R M₀] {N : ℕ} (nm : Fin N → ι) (c : Fin N → R)

theorem exists_kos {t : Fin N → P} {D : P} (h : ∀ i m, T₀.op (nm i) m = (t i + algebraMap R P (c i)) • m)
    (reg : ∀ s : Finset _, ∀ i ∉ s, ∀ m, t i • m ∈ sub M₀ 𝔟 (.span (t '' s)) → D • m ∈ sub M₀ 𝔟 (.span (t '' s))) {l : List (Fin N)} (nd : l.Nodup) :
    ∃ L, OperatorComplex.IsKoszul (l.map fun i => (nm i, c i)) C L ∧ Nonempty (Kos 𝔟 L T₀ (.span (t '' l.toFinset)) (D ^ expo l.length)) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨C, rfl, by simpa [expo] using ⟨.base⟩⟩
  | append_singleton l i ih =>
    obtain ⟨K, a, ⟨k⟩⟩ := ih nd.of_append_left
    obtain ⟨L, b, k⟩ := k.step (h i) (reg _ i (by simpa using nd.disjoint))
    exact ⟨L, by simpa using koszul_snoc a b, by simpa [expo, pow_add, Set.image_insert_eq, Ideal.span_insert] using k⟩

theorem exists_close {T : Tot R C M₀} (le : 𝔡 ≤ 𝔟) (mor : IsMor 𝔡 T T' good α) (cd : ∀ i m, T.d (T.op (nm i) m) = T.op (nm i) (T.d m))
    (co : ∀ a i m, T.op a (T.op (nm i) m) = T.op (nm i) (T.op a m)) (kill : ∀ i m, α (T.op (nm i) m - c i • m) ∈ Sm 𝔡 Q)
    (onto : ∀ q, ∃ m, α m - Δ • q ∈ Sm 𝔟 Q) (r : M₀ →ₗ[R] V) (su : Function.Surjective r) (ker : ∀ m, m ∈ Sm 𝔟 M₀ ↔ r m = 0)
    {t : Fin N → Module.End R V} {Z} (alm : Almost t Δ Z) (rt : ∀ i m, r (T.op (nm i) m - c i • m) = t i (r m)) (hZ : ∀ m, α m ∈ Sm 𝔟 Q → Z (r m)) :
    ∃ L, OperatorComplex.IsKoszul ((List.finRange N).map fun i => (nm i, c i)) C L ∧ IsClose 𝔟 𝔡 good (Δ ^ (2 * expo N + 3)) L C' := by
  obtain ⟨_, _, hX⟩ := exists_module (fun i => T.op (nm i) - c i • 1) fun i j => by ext m; simp [co (nm i) j]; module
  let P := MvPolynomial (Fin N) R
  let up (f : M₀ →ₗ[R] M₀) (h : ∀ i m, f (T.op (nm i) m) = T.op (nm i) (f m)) : M₀ →ₗ[P] M₀ := ⟨f.toAddHom, fun q m => by
    change f (q • m) = q • f m
    induction q using MvPolynomial.induction_on generalizing m with
    | C a => exact (congrArg f (algebraMap_smul P a m)).trans ((f.map_smul ..).trans (algebraMap_smul P ..).symm)
    | add _ _ a b => simp [add_smul, a, b]
    | mul_X _ i a => rw [mul_smul, mul_smul, a, hX, hX]; simp [h]⟩
  let T₀ : Tot P C M₀ := { T with d := up T.d cd, op := fun a => up (T.op a) (co a) }
  replace rt (i m) : r ((.X i : P) • m) = t i (r m) := hX i m ▸ rt i m
  have key (s : Finset (Fin N)) (m) : m ∈ sub M₀ 𝔟 (.span (MvPolynomial.X '' s) : Ideal P) ↔ Ran t s (r m) := by
    rw [Ran, su.comp_left.exists]
    simp only [mem_sub, mem_span_smul, exists_exists_eq_and, ker, map_sub, map_sum, rt, sub_eq_zero, @eq_comm _ (r m), Function.comp_apply]
  obtain ⟨w, w0, reg, inj⟩ := alm
  obtain ⟨L, kos, ⟨k⟩⟩ := exists_kos (𝔟 := 𝔟) (T₀ := T₀) nm c (t := MvPolynomial.X) (D := FreeAlgebra.lift R MvPolynomial.X w)
    (fun i m => by rw [add_smul, hX, algebraMap_smul]; exact (sub_add_cancel ..).symm)
    (fun s i n m => by rw [key, key, rt, word_map r _ t rt]; exact reg s i n _) (List.nodup_finRange N)
  rw [List.toFinset_finRange, List.length_finRange] at k
  refine ⟨L, kos, ?_⟩
  rw [show Δ ^ (2 * expo N + 3) = Δ ^ expo N * Δ * (Δ ^ expo N * Δ) * Δ by ring]
  refine k.close (T' := T') ?_ le ⟨mor.1, mor.2, mor.3⟩ (fun m h => ?_) (fun m h => (key ..).2 (map_smul r .. ▸ inj _ (hZ m h))) onto
  · rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk R, AlgHom.commutes, ← Algebra.ofId_apply, map_pow, map_pow, ← w0, word_hom, word_hom]
    congr 3
    exact funext fun i => (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_univ i))))).trans (map_zero _).symm
  · obtain ⟨y, rfl⟩ := mem_span_smul.1 h
    exact map_sum α .. ▸ sum_mem fun i _ => hX i _ ▸ kill i _

end ArtinAllFields.Tm
