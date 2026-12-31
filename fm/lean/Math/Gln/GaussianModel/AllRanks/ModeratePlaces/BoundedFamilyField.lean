import Gln.GaussianModel.AllRanks.Heights.Defs
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {β I ι κ : Type} [Finite ι] [Finite κ] (h : β → Height k F) (𝒰 : Ultrafilter I)

def USize (X : (FieldUltrapower 𝒰 Ω).Sub ι) (s δ : ℝ) : Prop :=
  ∃ Y : I → Ω.Sub ι, ulim 𝒰 Y = X ∧ (∀ i, F (Y i)) ∧ ∀ b, ∀ ε > 0, ∀ᶠ i in 𝒰, HasSize ((h b).emb (Y i)) (s + ε) (δ + ε)

variable {h 𝒰} {X Y : (FieldUltrapower 𝒰 Ω).Sub ι} {s t δ η : ℝ}

theorem USize.mono (x : USize h 𝒰 X s δ) (l : s ≤ t) (l' : δ ≤ η) : USize h 𝒰 X t η :=
  let ⟨A, e, m, a⟩ := x
  ⟨A, e, m, fun b ε p => (a b ε p).mono fun _ a => a.mono (by linarith) (by linarith)⟩

theorem USize.of_eventually {A : I → Ω.Sub ι} (m : ∀ i, F (A i)) (a : ∀ b, ∀ᶠ i in 𝒰, HasSize ((h b).emb (A i)) s δ) :
    USize h 𝒰 (ulim 𝒰 A) s δ :=
  ⟨A, rfl, m, fun b ε p => (a b).mono fun _ a => a.mono (by linarith) (by linarith)⟩

variable [Countable I]

namespace USize

theorem mem (x : USize h 𝒰 X s δ) : F.upow 𝒰 X := let ⟨A, e, m, _⟩ := x; ⟨A, inferInstance, m, e⟩

theorem eventually_of_dist {B : I → Ω.Sub ι} (x : USize h 𝒰 X s δ) (n : ∀ i, F (B i)) (d : dist X (ulim 𝒰 B) ≤ η) (b) {ε} (p : 0 < ε) :
    ∀ᶠ i in 𝒰, HasSize ((h b).emb (B i)) (s + ε) (δ + η + ε) := by
  obtain ⟨A, rfl, m, a⟩ := x
  filter_upwards [a b _ (half_pos p), (tendsto_dist_ultralimit 𝒰 A B).eventually_le_const (d.trans_lt (lt_add_of_pos_right _ (half_pos p)))] with i a d
  exact (a.move (((h b).emb.dist_eq (m i) (n i)).trans_le d)).mono (by linarith) (by linarith)

theorem eventually {B : I → Ω.Sub ι} (x : USize h 𝒰 (ulim 𝒰 B) s δ) (n : ∀ i, F (B i)) (b) {ε} (p : 0 < ε) :
    ∀ᶠ i in 𝒰, HasSize ((h b).emb (B i)) (s + ε) (δ + ε) := by
  simpa using x.eventually_of_dist n (dist_self _).le b p

theorem move (x : USize h 𝒰 X s δ) (y : F.upow 𝒰 Y) (d : dist X Y ≤ η) : USize h 𝒰 Y s (δ + η) := by
  obtain ⟨B, _, n, rfl⟩ := y
  exact ⟨B, rfl, n, fun b _ => x.eventually_of_dist n d b⟩

theorem const (l : k ≤ F) (x : k.upow 𝒰 X) : USize h 𝒰 X 0 0 := by
  obtain ⟨A, _, m, rfl⟩ := x
  exact of_eventually (fun i => l (m i)) fun b => .of_forall fun i => .of_neutral ((h b).neutral (m i))

protected theorem top : USize h 𝒰 (⊤ : (FieldUltrapower 𝒰 Ω).Sub ι) 0 0 := by
  rw [← ultralimit_top₂]
  exact of_eventually (fun _ => F.top) fun b => .of_forall fun i => .of_neutral ((h b).neutral k.top)

protected theorem inf (x : USize h 𝒰 X s δ) (y : USize h 𝒰 Y t η) : USize h 𝒰 (X ⊓ Y) (s + t) (δ + η) := by
  obtain ⟨A, rfl, m, a⟩ := x
  obtain ⟨B, rfl, n, c⟩ := y
  refine ⟨_, ultralimit_inf A B, fun i => F.inf (m i) (n i), fun b ε p => ?_⟩
  filter_upwards [a b _ (half_pos p), c b _ (half_pos p)] with i a c
  rw [(h b).emb.map_inf (m i) (n i)]
  exact (a.inf c).mono (by linarith) (by linarith)

protected theorem map (x : USize h 𝒰 X s δ) (f : Mat ι κ) : USize h 𝒰 (X.map f) s δ := by
  obtain ⟨A, rfl, m, a⟩ := x
  exact ⟨_, ultralimit_map₂ A f, fun i => F.map (m i), fun b ε p => (a b ε p).mono fun i a => by rw [(h b).emb.map_map f (m i)]; exact a.map f⟩

protected theorem comap (x : USize h 𝒰 X s δ) (f : Mat κ ι) : USize h 𝒰 (X.comap f) s δ := by
  obtain ⟨A, rfl, m, a⟩ := x
  exact ⟨_, ultralimit_comap A f, fun i => F.comap (m i), fun b ε p => (a b ε p).mono fun i a => by rw [(h b).emb.map_comap f (m i)]; exact a.comap f⟩

protected theorem perm (x : USize h 𝒰 X s δ) (g) : USize h 𝒰 (perm g X) s δ := by
  obtain ⟨A, rfl, m, a⟩ := x
  exact ⟨_, ultralimit_perm A g, fun i => F.perm_mem g (m i), fun b ε p => (a b ε p).mono fun i a => by
    rwa [(h b).emb.map_perm g (m i), hasSize_perm]⟩

protected theorem prod {Y : (FieldUltrapower 𝒰 Ω).Sub κ} (x : USize h 𝒰 X s δ) (y : USize h 𝒰 Y t η) : USize h 𝒰 (X.prod Y) (s + t) (δ + η) :=
  (x.comap _).inf (y.comap _)

protected theorem sup (x : USize h 𝒰 X s δ) (y : USize h 𝒰 Y t η) : USize h 𝒰 (X ⊔ Y) (s + t) (δ + η) := by
  rw [Lin.Sub.sup_eq_map]; exact (x.prod y).map _

protected theorem relSymm {R : (FieldUltrapower 𝒰 Ω).Sub (ι ⊕ κ)} (x : USize h 𝒰 R s δ) : USize h 𝒰 R.relSymm s δ := x.comap _

protected theorem relComp {μ : Type} [Finite μ] {S : (FieldUltrapower 𝒰 Ω).Sub (κ ⊕ μ)} {R : (FieldUltrapower 𝒰 Ω).Sub (ι ⊕ κ)} (x : USize h 𝒰 S s δ)
    (y : USize h 𝒰 R t η) : USize h 𝒰 (S.relComp R) (s + t) (δ + η) := by
  obtain ⟨A, rfl, m, a⟩ := x
  obtain ⟨B, rfl, n, c⟩ := y
  refine ⟨_, ultralimit_relComp B A, fun i => Class.relComp _ (m i) (n i), fun b ε p => ?_⟩
  filter_upwards [a b _ (half_pos p), c b _ (half_pos p)] with i a c
  rw [(h b).emb.map_relComp (m i) (n i)]
  exact (a.relComp c).mono (by linarith) (by linarith)

end USize

variable (h 𝒰) in
def bounded : SubField (FieldUltrapower 𝒰 Ω) where
  Mem X := ∀ δ > 0, ∃ s, USize h 𝒰 X s δ
  top _ p := ⟨0, USize.top.mono le_rfl p.le⟩
  inf x y δ p := let ⟨_, a⟩ := x _ (half_pos p); let ⟨_, b⟩ := y _ (half_pos p); ⟨_, (a.inf b).mono le_rfl (by simp)⟩
  map x δ p := (x δ p).imp fun _ a => a.map _
  comap x δ p := (x δ p).imp fun _ a => a.comap _
  perm_mem g _ x δ p := (x δ p).imp fun _ a => a.perm g
  closed ι _ := isClosed_of_closure_subset fun X m δ p => by
    have n : F.upow 𝒰 X := closure_minimal (fun _ x => (x 1 one_pos).choose_spec.mem) ((F.upow 𝒰).closed ι) m
    obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 m _ (half_pos p)
    exact (y _ (half_pos p)).imp fun _ a => (a.move n ((dist_comm ..).trans_le d.le)).mono le_rfl (by simp)

theorem bounded_apply : bounded h 𝒰 X ↔ ∀ δ > 0, ∃ s, USize h 𝒰 X s δ := .rfl

theorem USize.bounded (x : USize h 𝒰 X s 0) : bounded h 𝒰 X := fun _ p => ⟨s, x.mono le_rfl p.le⟩

theorem bounded_le : bounded h 𝒰 ≤ F.upow 𝒰 := fun _ _ _ x => (x 1 one_pos).choose_spec.mem

theorem le_bounded (l : k ≤ F) : k.upow 𝒰 ≤ bounded h 𝒰 := fun _ _ _ x => (USize.const l x).bounded

theorem bounded_udiag [Finite β] {A : Ω.Sub ι} (m : F A) : bounded h 𝒰 (udiag 𝒰 Ω A) := fun δ p => by
  choose s a using fun b => exists_hasSize ((h b).emb A) p
  obtain ⟨t, l⟩ := Finite.exists_le s
  exact ⟨t, ulim_const_eq_ultrapowerDiagonal (𝒰 := 𝒰) A ▸ .of_eventually (fun _ => m) fun b => .of_forall fun _ => (a b).mono (l b) le_rfl⟩

theorem USize.of_within {a : I → Auto Ω} (m : ∀ i, F (a i).1.graph) (w : ∀ b, (h b).matrixSizes.Within 𝒰 (fun i => matrixClass (a i)) s) :
    USize h 𝒰 (ultralimitMap 𝒰 fun i => (a i).1).graph s 0 :=
  ⟨_, ultralimit_graph _, m, fun b ε p => (w b ε p).mono fun i w => by simpa using ((h b).matrixSizes_matrixClass_iff.1 w).2⟩

end Grand
