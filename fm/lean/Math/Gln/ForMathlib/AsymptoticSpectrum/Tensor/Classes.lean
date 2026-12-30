import Gln.ForMathlib.AsymptoticSpectrum.Tensor.Image

open Finset

namespace Tensor

open Partitions

variable {K : Type} [CommRing K] {V V' W A B Ω Θ ι : Type} [Fintype Ω] [Fintype Θ]
  {κ : Partitions V Ω} {κ' : Partitions V Θ} [κ.HasFiniteSupport] [κ'.HasFiniteSupport]
  {μ : Ω → K} {ν : Θ → K}

structure WeightedSamples (K V : Type) [CommRing K] : Type 1 where
  {Ω : Type}
  [fintype : Fintype Ω]
  partitions : Partitions V Ω
  [finite : partitions.HasFiniteSupport]
  weight : Ω → K

attribute [instance] WeightedSamples.fintype WeightedSamples.finite

instance : Preorder (WeightedSamples K V) where
  le S T := IsSimulatedBy S.partitions S.weight T.partitions T.weight
  le_refl _ _ _ _ _ := le_rfl
  le_trans _ _ _ h h' _ _ g τ := (h g τ).trans (h' g τ)

abbrev WeightedSamples.kron (S T : WeightedSamples K V) : WeightedSamples K V :=
  ⟨S.partitions.prod T.partitions, S.weight ⊠ T.weight⟩

theorem WeightedSamples.kron_mono {S S' T T' : WeightedSamples K V} (h : S ≤ S') (h' : T ≤ T') :
    S.kron T ≤ S'.kron T' :=
  have swap (S T : WeightedSamples K V) : S.kron T ≤ T.kron S :=
    .of_equiv (.prodComm ..) (fun _ => mul_comm ..) fun _ _ _ => And.symm
  calc S.kron T ≤ S.kron T' := h'.prod_left ..
    _ ≤ T'.kron S := swap ..
    _ ≤ T'.kron S' := h.prod_left ..
    _ ≤ S'.kron T' := swap ..

variable (K V) in
def Classes : Type 1 := Antisymmetrization (WeightedSamples K V) (· ≤ ·)
deriving PartialOrder

variable (κ μ) in
def classOf : Classes K V := ⟦⟨κ, μ⟩⟧

theorem Classes.exists_classOf_eq (a : Classes K V) :
    ∃ T : WeightedSamples K V, classOf T.partitions T.weight = a := a.exists_rep

theorem IsSimulatedBy.classOf_le (h : IsSimulatedBy κ μ κ' ν) : classOf κ μ ≤ classOf κ' ν := h

theorem classOf_eq_of_injective {f : Ω → Θ} (hf : f.Injective)
    (support : ∀ t, ν t ≠ 0 → t ∈ Set.range f) (eq : ∀ s, μ s = ν (f s))
    (iff : ∀ v s t, μ s ≠ 0 → μ t ≠ 0 → (κ' v (f s) (f t) ↔ κ v s t)) :
    classOf κ μ = classOf κ' ν := by
  classical
  have extended (t) : ν t = ∑ s with f s = t, μ s := by
    obtain ⟨s, rfl⟩ | outside := em (t ∈ Set.range f)
    · simp [hf.eq_iff, sum_filter, eq]
    · rw [not_not.1 (mt (support t) outside), sum_eq_zero (by grind)]
  exact Quotient.sound
    ⟨.of_injective hf eq (fun t ne _ => support t ne) fun v s hs t ht => (iff v s t hs ht).1,
      .of_sum_fiber μ f id extended (by simp [sum_filter]) fun v s hs t ht => (iff v s t hs ht).2⟩

theorem classOf_congr (e : Ω ≃ Θ) (eq : ∀ s, μ s = ν (e s))
    (iff : ∀ v s t, κ' v (e s) (e t) ↔ κ v s t) : classOf κ μ = classOf κ' ν :=
  classOf_eq_of_injective e.injective (by simp) eq fun v s t _ _ => iff v s t

abbrev Classes.scalar (γ : K) : Classes K V := classOf ⊤ fun _ : Unit => γ

instance : Zero (Classes K V) := ⟨.scalar 1⟩

instance : Add (Classes K V) where
  add := Quotient.map₂ .kron fun _ _ h _ _ h' =>
    ⟨WeightedSamples.kron_mono h.1 h'.1, WeightedSamples.kron_mono h.2 h'.2⟩

instance : AddCommMonoid (Classes K V) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ =>
    classOf_congr (.prodAssoc ..) (fun _ => mul_assoc ..) fun _ _ _ => and_assoc.symm
  add_comm := Quotient.ind₂ fun _ _ =>
    classOf_congr (.prodComm ..) (fun _ => mul_comm ..) fun _ _ _ => and_comm
  zero_add := Quotient.ind fun _ => classOf_congr (.punitProd _) (by simp) (by simp)
  add_zero := Quotient.ind fun _ => classOf_congr (.prodPUnit _) (by simp) (by simp)
  nsmul := nsmulRec

instance : IsOrderedAddMonoid (Classes K V) where
  add_le_add_left := by
    rintro ⟨S⟩ ⟨T⟩ h ⟨U⟩
    exact WeightedSamples.kron_mono h (le_refl U)

theorem classOf_prod : classOf (κ.prod κ') (μ ⊠ ν) = classOf κ μ + classOf κ' ν := rfl

theorem classOf_smul (γ : K) : classOf κ (γ • μ) = .scalar γ + classOf κ μ :=
  classOf_congr (Equiv.punitProd _).symm (by simp) (by simp)

@[simp] theorem classOf_one [Unique Ω] : classOf κ (1 : Ω → K) = 0 :=
  classOf_congr (.ofUnique ..) (by simp) fun v s t => by simp [Subsingleton.elim s t]

theorem classOf_pi [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (κ : ∀ i, Partitions V (Ω i)) [∀ i, (κ i).HasFiniteSupport] (μ : ∀ i, Ω i → K) :
    classOf (.pi κ) (fun s => ∏ i, μ i (s i)) = ∑ i, classOf (κ i) (μ i) := by
  induction card_eq : Fintype.card ι generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 card_eq
    simp [← Pi.one_def]
  | succ n ih =>
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, ← ih _ _ (by simp [card_eq]), ← classOf_prod]
    exact classOf_congr (.piSplitAt i Ω) (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
      (by simp [← and_forall_ne (p := fun j => κ j _ _ _) i])

theorem classOf_pow (n : ℕ) :
    classOf (.pi fun _ : Fin n => κ) (fun s => ∏ l, μ (s l)) = n • classOf κ μ := by
  simp [classOf_pi _ fun _ => μ]

namespace Classes

def push (h : V → V') : Classes K V →+ Classes K V' where
  toFun := Quotient.map (fun T => ⟨T.partitions.push h, T.weight⟩)
    fun _ _ => .imp (·.push h) (·.push h)
  map_zero' := classOf_congr (.refl _) (by simp) (by simp)
  map_add' := Quotient.ind₂ fun _ _ => classOf_congr (.refl _) (by simp) (by simp [forall_and])

variable (κ μ) in
theorem push_classOf_eq (h : V → V') : push h (classOf κ μ) = classOf (κ.push h) μ := rfl

@[simp] theorem push_id (a : Classes K V) : push id a = a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [push_classOf_eq]

theorem push_push (f : V → V') (g : V' → W) (a : Classes K V) :
    push g (push f a) = push (g ∘ f) a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  simp [push_classOf_eq]

theorem exists_finset_push_classOf_eq (a : Classes K V) :
    ∃ (Q : Finset V) (T : WeightedSamples K Q), push (↑) (classOf T.partitions T.weight) = a := by
  obtain ⟨T, rfl⟩ := a.exists_classOf_eq
  obtain ⟨Q, eq⟩ := T.partitions.exists_restrict_eq
  exact ⟨Q, ⟨(T.partitions ·), T.weight⟩, by simp [push_classOf_eq, eq]⟩

noncomputable def images (a : Classes K V) (g : V → W) (τ : Partitions W A) : Set (A → K) :=
  a.lift (fun T => Tensor.images T.partitions T.weight g τ) fun _ _ h =>
    (h.1 g τ).antisymm (h.2 g τ)

variable {a b : Classes K V} {g : V → W} {τ : Partitions W A}

theorem images_classOf : (classOf κ μ).images g τ = Tensor.images κ μ g τ := rfl

theorem images_mono : a ≤ b → a.images g τ ⊆ b.images g τ :=
  Quotient.inductionOn₂ a b fun _ _ h => h g τ

theorem images_push (a : Classes K V') (f : V' → V) : (push f a).images g τ = a.images (g ∘ f) τ :=
  Quotient.inductionOn a fun _ => Tensor.images_push ..

theorem images_subset {W' g'} {τ' : Partitions W' A} (h : W → W') (eq : h ∘ g = g')
    (known : ∀ w, τ' (h w) ≤ τ w) : a.images g τ ⊆ a.images g' τ' :=
  Quotient.inductionOn a fun _ => Set.image_mono fun _ box =>
    box.preimage h id fun w _ _ => .imp (known w ·) (by simp +contextual [← eq])

theorem images_add : (a + classOf κ μ).images g τ =
    (fun R x => ∑ u, μ u * R (x, u)) '' a.images g (τ.prod (κ.push g)) := by
  rw [add_comm]
  exact Quotient.inductionOn a fun _ => images_prod

variable [Fintype A] [Fintype B] [Finite V]

open Classical in
variable (A) in
noncomputable def greenbergerHorneZeilinger : Classes K V := if Nonempty V then classOf ⊥ (1 : A → K) else 0

theorem ghz_eq_classOf [Nonempty V] : greenbergerHorneZeilinger A = classOf (V := V) ⊥ (1 : A → K) := if_pos ‹_›

@[simp] theorem greenbergerHorneZeilinger_of_isEmpty [IsEmpty V] : (greenbergerHorneZeilinger A : Classes K V) = 0 := if_neg (by simpa)

theorem nsmul_greenbergerHorneZeilinger (n : ℕ) : (n • greenbergerHorneZeilinger A : Classes K V) = greenbergerHorneZeilinger (Fin n → A) := by
  cases isEmpty_or_nonempty V
  · simp
  rw [ghz_eq_classOf, ghz_eq_classOf, ← classOf_pow]
  exact classOf_congr (.refl _) (by simp) (by simp [funext_iff])

theorem push_ghz_le_of_card_le [Finite V'] [Nonempty V'] (f : V' → V)
    (h : Fintype.card A ≤ Fintype.card B) : push f (greenbergerHorneZeilinger A) ≤ (greenbergerHorneZeilinger B : Classes K V) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  have := Nonempty.map f ‹_›
  have embedded : IsSimulatedBy (.push ⊥ f) (1 : A → K) ⊥ (1 : B → K) :=
    .of_injective e.injective (by simp) (by simp +contextual [eq_comm]) (by simp)
  simpa [ghz_eq_classOf, push_classOf_eq] using embedded.classOf_le

variable (K A) in
noncomputable def edge (p q : W) : Classes K W := push (cond · q p) (greenbergerHorneZeilinger A)

@[simp] theorem push_edge (y : W → V') (p q : W) : push y (edge K A p q) = edge K A (y p) (y q) :=
  (push_push ..).trans (congrArg (push · _) (funext (Bool.rec rfl rfl)))

variable (K) in
noncomputable abbrev boolEdgeWire (p q : W) : Classes K W := edge K Bool p q

variable (K) in
theorem wire_le_wire_add_wire (p q r : W) : boolEdgeWire K p r ≤ boolEdgeWire K p q + boolEdgeWire K q r := by
  simp only [boolEdgeWire, edge, ghz_eq_classOf, push_classOf_eq, ← classOf_prod]
  exact IsSimulatedBy.graph id q (fun _ _ same => push_apply.1 same true rfl)
    (fun _ _ same => push_apply.1 same false rfl) (by simp) (by simp +contextual)

theorem exists_push_le_push_add_sum_boolEdgeWire (a : Classes K V') : ∃ (Q : Finset V') (n : ℕ),
    ∀ {W} (y y' : V' → W), push y' a ≤ push y a + ∑ v : Q, n • boolEdgeWire K (y v) (y' v) := by
  classical
  obtain ⟨Q, T, rfl⟩ := a.exists_finset_push_classOf_eq
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T.Ω
  refine ⟨Q, n, fun {W} y y' => ?_⟩
  let word (s) (v : Q) (i : Fin n) := decide (T.partitions v s (e.symm i))
  have known (v s t) : T.partitions v s t ↔ word s v = word t v := by
    simp only [word, funext_iff, e.surjective.forall, e.symm_apply_apply, decide_eq_decide]
    grind [Setoid.refl', Setoid.symm', Setoid.trans']
  let κ (v : Q) : Partitions W (Fin n → Bool) := .push ⊥ (cond · (y' v) (y v))
  have wires : ∑ v : Q, n • boolEdgeWire K (y v) (y' v) = classOf (.pi κ) 1 := by
    simp only [boolEdgeWire, edge, ← map_nsmul, nsmul_greenbergerHorneZeilinger]
    simp [κ, ghz_eq_classOf, push_classOf_eq, ← classOf_pi, Pi.one_def, -univ_eq_attach, -Bool.cond_eq_ite]
  rw [wires, push_push, push_push]
  refine IsSimulatedBy.of_injective (h := fun s => (s, word s)) (fun _ _ => congrArg Prod.fst)
    (by simp) (fun (t, w) _ near => ⟨t, Prod.ext rfl (funext fun v => ?checked)⟩)
    fun p s _ t _ same => push_apply.2 fun v placed => ?received
  case checked =>
    obtain ⟨s, -, same, sent⟩ := near (y v)
    exact ((known ..).1 (push_apply.1 same v rfl)).trans (push_apply.1 (sent v) false rfl).symm
  case received => exact (known ..).2 (push_apply.1 (same.2 v) true placed)

end Classes

end Tensor
