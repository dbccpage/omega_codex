import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.PrescribedRelations
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
noncomputable section
namespace ArtinSoluble.Demushkin
open Function Filter IsLocalRing Lovasz
variable {G Λ k M N : Type} [Group G] [TopologicalSpace G] [CommRing Λ] [Fintype k]
  [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {χ ε : G → Λ} {n : ℕ}

def Coc (χ : G → Λ) (h : G → M) : Prop := (∀ a b, h (a * b) = h a + χ a • h b) ∧ IsLocallyConstant h

theorem Coc.map {h : G → M} (c : Coc χ h) (f : M →ₗ[Λ] N) : Coc χ (f ∘ h) := ⟨fun a b => by simp [c.1], c.2.comp f⟩
theorem Coc.comap {h : G → M} {f : M →ₗ[Λ] N} (hf : Injective f) (c : Coc χ (f ∘ h)) : Coc χ h :=
  ⟨fun a b => hf (by simpa using c.1 a b), .desc h f c.2 hf⟩

variable (χ M) in
def characterCocycles₂ (S : Type) [Ring S] [Module S M] [SMulCommClass S Λ M] : Submodule S (G → M) where
  carrier := {h | Coc χ h}
  zero_mem' := ⟨by simp, .const 0⟩
  add_mem' c d := ⟨fun a b => by simp [c.1, d.1, add_add_add_comm], c.2.add d.2⟩
  smul_mem' s _ c := ⟨fun a b => by simp [c.1, smul_comm s], c.2.comp (s • ·)⟩

variable (χ ε M) in
def rel : AddSubgroup M := .closure (Set.range fun a : G × M => χ a.1 • a.2 - ε a.1 • a.2)

variable (χ ε n) in
def Euler : Prop := ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M],
  Nat.card {h : G → M // Coc χ h} = Nat.card M ^ (n + 1) * (rel M χ ε).index

variable (χ) in
def Gens (x : k → G) : Prop := ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] (h : G → M),
  Coc χ h → (∀ i, h (x i) = 0) → h = 0

def Sol (x : k → G) (r : k → Λ) (u : G → k → Λ) (h : G → M) : Prop :=
  ∑ i, r i • h (x i) = 0 ∧ ∀ g, h g = ∑ i, u g i • h (x i)

theorem exists_finite [Finite Λ] (E : Euler χ ε n) {x : Fin (n + 2) → G} (hx : Injective x) (D : Gens χ x) :
    ∃ (r : _ → Λ) (u : G → _ → Λ), (∀ i, u (x i) = Pi.single i 1) ∧
      ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] (h : G → M), Coc χ h ↔ Sol x r u h := by
  obtain ⟨B, u, P, hu⟩ := LineModel.exists_relations (Λ := Λ) (l := Unit) (r := Empty) (t := x) (F := fun M _ _ => characterCocycles₂ M χ ℤ)
    ⟨fun f _ c => Coc.map c f, fun _ _ hf c => Coc.comap hf c, fun c e => D _ _ c e⟩ 0
    (fun _ _ _ _ _ _ => Subsingleton.elim _ _) fun M _ _ _ T => by
      have : Finite {h : G → M ⧸ T // Coc χ h} := Nat.finite_of_card_ne_zero <| by
        rw [E]; exact mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') AddSubgroup.index_ne_zero_of_finite
      obtain ⟨s, hs⟩ := T.mkQ_surjective.hasRightInverse
      let f (a : {h : G → M ⧸ T // Coc χ h} × (Fin (n + 2) → T)) (i) := s (a.1.1 (x i)) + a.2 i
      refine ((Nat.card_mono (Set.finite_range f) ?_).trans (Finite.card_range_le f)).trans ?_
      · rintro y ⟨-, b, hb, e⟩
        exact ⟨(⟨b, hb⟩, fun i => ⟨y i - s (b (x i)), (Submodule.Quotient.eq T).1 ((hs _).trans (e i)).symm⟩), by ext; simp [f]⟩
      have h1 : (rel (M ⧸ T) χ ε).index ≤ (rel M χ ε).index := by
        rw [← AddSubgroup.index_comap_of_surjective _ (f := T.mkQ.toAddMonoidHom) T.mkQ_surjective]
        refine AddSubgroup.index_antitone ((AddSubgroup.closure_le _).2 ?_)
        rintro _ ⟨a, rfl⟩
        exact AddSubgroup.subset_closure ⟨(a.1, T.mkQ a.2), by simp⟩
      show _ ≤ Nat.card {h : G → M // Coc χ h} * _
      rw [Nat.card_prod, E, E, Nat.card_fun, T.card_eq_card_quotient_mul_card, Nat.card_fin, Nat.card_unique (α := Unit)]
      grw [h1]; exact le_of_eq (by ring)
  refine ⟨B (), extend x (fun i => Pi.single i 1) u, hx.extend_apply _ _, fun M _ _ _ h => ?_⟩
  have h1 (y : _ → M) : mvec (Matrix.fromRows B (0 : Matrix Empty _ Λ)) y = 0 ↔ ∑ i, B () i • y i = 0 := by
    simp [funext_iff, mvec, Unique.forall_iff]
  have h2 (y : _ → M) (hy : ∑ i, B () i • y i = 0) (g) : ∑ i, extend x (fun i => Pi.single i 1) (fun g i => u g i) g i • y i = mvec u y g := by
    by_cases e : ∃ i, x i = g
    · obtain ⟨i, rfl⟩ := e
      rw [hx.extend_apply, hu M y ((h1 y).2 hy)]; simp [Pi.single_apply]
    · rw [extend_apply' _ _ _ e]; rfl
  constructor
  · intro c
    obtain ⟨y, hy, rfl⟩ := (P M).surjOn c
    simp only [Sol, hu M y hy]
    exact ⟨(h1 y).1 hy, fun g => (h2 y ((h1 y).1 hy) g).symm⟩
  · rintro ⟨a, b⟩
    rw [show h = mvec u fun i => h (x i) from funext fun g => (b g).trans (h2 _ a g)]
    exact (P M).mapsTo ((h1 _).2 a)

omit [Group G] [TopologicalSpace G] in
theorem rel_eq_bot : rel M χ ε = ⊥ ↔ ∀ g, χ g - ε g ∈ Module.annihilator Λ M := by
  rw [rel, AddSubgroup.closure_eq_bot_iff, Set.range_subset_iff]; simp [Module.mem_annihilator, sub_smul]

theorem kills_iff [Finite M] (E : Euler χ ε n) {x : Fin (n + 2) → G} {r : _ → Λ} {u : G → _ → Λ}
    (hu : ∀ i, u (x i) = Pi.single i 1) (H : ∀ h : G → M, Coc χ h ↔ Sol x r u h) :
    (∀ i, r i ∈ Module.annihilator Λ M) ↔ ∀ g, χ g - ε g ∈ Module.annihilator Λ M := by
  let S : Set (Fin (n + 2) → M) := {y | ∑ i, r i • y i = 0}
  have h0 (y : _ → M) (j) : ∑ i, u (x j) i • y i = y j := by simp [hu, Pi.single_apply]
  have h1 : Nat.card {h : G → M // Coc χ h} = S.ncard := Nat.card_congr (β := S)
    ⟨fun h => ⟨h.1 ∘ x, ((H _).1 h.2).1⟩, fun y => ⟨fun g => ∑ i, u g i • y.1 i, by simp only [H, Sol, h0]; exact ⟨y.2, by simp⟩⟩,
      fun h => Subtype.ext (funext fun g => (((H _).1 h.2).2 g).symm), fun y => Subtype.ext (funext (h0 y.1))⟩
  have h2 : (∀ i, r i ∈ Module.annihilator Λ M) ↔ S = .univ := by
    simp only [Module.mem_annihilator, Set.eq_univ_iff_forall]
    exact ⟨fun h y => by simp [S, h], fun h i m => by simpa [S, Pi.single_apply] using h (Pi.single i m)⟩
  rw [h2, Set.eq_univ_iff_ncard, ← h1, E, Nat.card_fun, Nat.card_fin, pow_succ _ (n + 1),
    mul_right_inj' (pow_ne_zero _ Nat.card_pos.ne'), ← rel_eq_bot, ← (rel M χ ε).card_mul_index,
    right_eq_mul₀ AddSubgroup.index_ne_zero_of_finite, AddSubgroup.card_eq_one]

theorem exists_points {F V I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (v : I → Module.Dual F V)
    (hv : ∀ z, (∀ i, v i z = 0) → z = 0) {d : ℕ} (hd : Module.finrank F V = d) :
    ∃ x : Fin d → I, Injective x ∧ ∀ z, (∀ i, v (x i) z = 0) → z = 0 := by
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' F v
  have : Submodule.span F (Set.range v) = ⊤ := Submodule.span_eq_top_of_ne_zero fun z hz => by simpa using mt (hv z) hz
  let b := Module.Basis.mk hl (hs.trans this).ge
  let e := (Module.finBasisOfFinrankEq F V hd).dualBasis.indexEquiv b
  refine ⟨a ∘ e, ha.comp e.injective, fun z hz => (Module.eval_apply_eq_zero_iff F z).1 (b.ext fun i => ?_)⟩
  simpa [b] using hz (e.symm i)

variable [IsLocalRing Λ] [Finite (ResidueField Λ)]

theorem exists_gens (E : Euler χ ε n) (hε : ∀ g, χ g - ε g ∈ maximalIdeal Λ) : ∃ x : Fin (n + 2) → G, Injective x ∧ Gens χ x := by
  let V := characterCocycles₂ (ResidueField Λ) χ (ResidueField Λ)
  have h1 : Nat.card V = Nat.card (ResidueField Λ) ^ (n + 2) := (E (ResidueField Λ)).trans <| by
    rw [show rel (ResidueField Λ) χ ε = ⊥ from rel_eq_bot.2 fun g => (Ideal.annihilator_quotient (I := maximalIdeal Λ)).ge (hε g), AddSubgroup.index_bot, ← pow_succ]
  have : Finite V := Nat.finite_of_card_ne_zero (h1 ▸ pow_ne_zero _ Nat.card_pos.ne')
  rw [Module.natCard_eq_pow_finrank (K := ResidueField Λ) (V := V)] at h1
  obtain ⟨x, hx, H⟩ := exists_points (V := V) (fun g : G => LinearMap.proj g ∘ₗ V.subtype) (fun z hz => Subtype.ext (funext hz))
    (Nat.pow_right_injective Finite.one_lt_card h1)
  refine ⟨x, hx, fun M _ _ _ h c h0 => ?_⟩
  let T := Submodule.span Λ (Set.range h)
  let h' (g) : T := ⟨h g, Submodule.subset_span ⟨g, rfl⟩⟩
  rcases subsingleton_or_nontrivial T with _ | _
  · exact funext fun g => congrArg Subtype.val (Subsingleton.elim (h' g) 0)
  obtain ⟨W, hW⟩ := IsCoatomic.exists_coatom (Submodule Λ T)
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hW)
  obtain rfl := eq_maximalIdeal hI
  let f : T →ₗ[Λ] ResidueField Λ := e.toLinearMap ∘ₗ W.mkQ
  have h2 := H ⟨_, (Coc.comap (h := h') T.injective_subtype c).map f⟩ fun i =>
    (congrArg f (Subtype.ext (h0 i) : h' (x i) = 0)).trans f.map_zero
  refine (hW.1 (top_unique ?_)).elim
  rw [← (Submodule.span_range_subtype_eq_top_iff T fun g => (h' g).2).2 rfl, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero W).1 (e.map_eq_zero_iff.1 (congrFun (congrArg Subtype.val h2) g))

variable [IsNoetherianRing Λ]

scoped instance instFiniteQuotientIdealHPowNatMaximalIdeal (j : ℕ) : Finite (Λ ⧸ maximalIdeal Λ ^ j) := finite_quotient_iff.2 ⟨j, le_rfl⟩

variable (Λ M) in
theorem exists_pow_le [Finite M] : ∃ j, maximalIdeal Λ ^ j ≤ Module.annihilator Λ M :=
  have : Finite (AddMonoid.End M) := DFunLike.finite _
  finite_quotient_iff.1 (.of_injective _ (RingHom.kerLift_injective (Module.toAddMonoidEnd Λ M)))

theorem le_of_finite {I J : Ideal Λ} (h : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M],
    J ≤ Module.annihilator Λ M → I ≤ Module.annihilator Λ M) : I ≤ J := by
  intro a ha
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mem_bot Λ,
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal Λ).ne_top, Submodule.mem_iInf]
  intro j
  have : Finite (Λ ⧸ J ⊔ maximalIdeal Λ ^ j) := finite_quotient_iff.2 ⟨j, le_sup_right⟩
  have := h (Λ ⧸ J ⊔ maximalIdeal Λ ^ j)
  rw [Ideal.annihilator_quotient] at this
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 (this le_sup_left ha)
  rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).2 hb, zero_add, ← mul_one c, ← smul_eq_mul, Submodule.Quotient.mk_smul]
  exact Submodule.smul_mem_smul hc trivial

theorem finite_span (hM : ∀ m : M, ∀ a ∈ maximalIdeal Λ, ∃ j : ℕ, a ^ j • m = 0) {s : Set M} (hs : s.Finite) :
    (Submodule.span Λ s : Set M).Finite := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert m s _ _ ih =>
    have : Finite (Λ ⧸ Ideal.torsionOf Λ M m) := finite_quotient_iff.2
      (Ideal.exists_pow_le_of_le_radical_of_fg (hM m) (IsNoetherian.noetherian _))
    rw [Submodule.span_insert, Submodule.coe_sup]
    exact Set.Finite.add (Finite.of_equiv _ (Ideal.quotTorsionOfEquivSpanSingleton Λ M m).toEquiv) ih

variable [IsAdicComplete (maximalIdeal Λ) Λ]

theorem exists_ultrafilter_adic_limit₂ (U : Ultrafilter ℕ) (a : ℕ → Λ) : ∃ b, ∀ j : ℕ, ∀ᶠ m in U, a m - b ∈ maximalIdeal Λ ^ j := by
  have h1 (j : ℕ) : ∃ b, ∀ᶠ m in U, a m - b ∈ maximalIdeal Λ ^ j := by
    obtain ⟨b, hb⟩ := (U.map fun m => Ideal.Quotient.mk (maximalIdeal Λ ^ j) (a m)).eq_pure_of_finite
    have : {b} ∈ U.map fun m => Ideal.Quotient.mk (maximalIdeal Λ ^ j) (a m) := by rw [hb]; rfl
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨b, mem_of_superset (Ultrafilter.mem_map.1 this) fun m hm => Ideal.Quotient.eq.1 hm⟩
  choose b hb using h1
  obtain ⟨c, hc⟩ := Iwasawa.Adic.exists_lim (maximalIdeal Λ) b fun i j h => by
    obtain ⟨m, h1, h2⟩ := ((hb i).and (hb j)).exists
    simpa using sub_mem (Ideal.pow_le_pow_right h h2) h1
  exact ⟨c, fun j => (hb j).mono fun m hm => by simpa using add_mem hm (hc j)⟩

theorem exists_pres [CompactSpace G] (E : Euler χ ε n) (hε : ∀ g, χ g - ε g ∈ maximalIdeal Λ) :
    ∃ (x : Fin (n + 2) → G) (r : _ → Λ) (u : G → _ → Λ), (∀ i, u (x i) = Pi.single i 1) ∧
      Ideal.span (Set.range r) = Ideal.span (Set.range fun g => χ g - ε g) ∧
      ∀ (M : Type) [AddCommGroup M] [Module Λ M], (∀ m : M, ∀ a ∈ maximalIdeal Λ, ∃ j : ℕ, a ^ j • m = 0) →
        ∀ h : G → M, Coc χ h ↔ Sol x r u h := by
  obtain ⟨x, hx, D⟩ := exists_gens E hε
  have h1 (j : ℕ) : ∃ (r : _ → Λ) (u : G → _ → Λ), (∀ i l, u (x i) l - (Pi.single i 1 : _ → Λ) l ∈ maximalIdeal Λ ^ j) ∧
      ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], maximalIdeal Λ ^ j ≤ Module.annihilator Λ M →
        ∀ h : G → M, Coc χ h ↔ Sol x r u h := by
    let π := Ideal.Quotient.mk (maximalIdeal Λ ^ j)
    have hπ : Surjective π := Ideal.Quotient.mk_surjective
    obtain ⟨r, u, hu, H⟩ := exists_finite (χ := π ∘ χ) (ε := π ∘ ε) (n := n)
      (fun M _ _ _ => letI := Module.compHom M π; E M) hx fun M _ _ _ => letI := Module.compHom M π; D M
    obtain ⟨r, rfl⟩ := hπ.comp_left r
    obtain ⟨u, rfl⟩ := hπ.comp_left.comp_left u
    refine ⟨r, u, fun i l => Ideal.Quotient.eq.1 ((congrFun (hu i) l).trans (by simp [Pi.single_apply])), fun M _ _ _ hM => ?_⟩
    let _ := ((Module.isTorsionBySet_iff_subset_annihilator Λ M).2 hM).module
    exact H M
  choose r u hu H using h1
  choose L hL using exists_ultrafilter_adic_limit₂ (Λ := Λ) (.of atTop)
  have ge (j : ℕ) : ∀ᶠ m in (Ultrafilter.of atTop : Ultrafilter ℕ), maximalIdeal Λ ^ m ≤ maximalIdeal Λ ^ j :=
    Ultrafilter.of_le _ ((eventually_ge_atTop j).mono fun _ => Ideal.pow_le_pow_right)
  have h2 (i) : (fun l => L (u · (x i) l)) = Pi.single i 1 := funext fun l => sub_eq_zero.1 <|
    Iwasawa.Adic.eq_zero (maximalIdeal Λ) fun j => by
      obtain ⟨m, h1, h2⟩ := ((ge j).and (hL (u · (x i) l) j)).exists
      simpa using sub_mem (h1 (hu m i l)) h2
  have h3 (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] (h : G → M) :
      Coc χ h ↔ Sol x (fun i => L (r · i)) (fun g i => L (u · g i)) h := by
    obtain ⟨j, hj⟩ := exists_pow_le Λ M
    have cg {a b : Λ} (h : a - b ∈ maximalIdeal Λ ^ j) (m : M) : a • m = b • m := by
      rw [← sub_eq_zero, ← sub_smul]; exact Module.mem_annihilator.1 (hj h) m
    have ev (a : ℕ → Fin (n + 2) → Λ) : ∃ m, maximalIdeal Λ ^ m ≤ maximalIdeal Λ ^ j ∧ ∀ i (y : M), a m i • y = L (a · i) • y :=
      ((ge j).and (eventually_all.2 fun i => (hL (a · i) j).mono fun _ => cg)).exists
    obtain ⟨m, hm, e⟩ := ev r
    have fw (h : G → M) (c : Coc χ h) : Sol x (fun i => L (r · i)) (fun g i => L (u · g i)) h := by
      refine ⟨by simpa only [e] using ((H m M (hm.trans hj) h).1 c).1, fun g => ?_⟩
      obtain ⟨m, hm, e⟩ := ev (u · g)
      simpa only [e] using ((H m M (hm.trans hj) h).1 c).2 g
    refine ⟨fw h, fun s => ?_⟩
    have h0 (l) : ∑ i, u m (x l) i • h (x i) = h (x l) := by simp [fun i => cg (hm (hu m l i)), Pi.single_apply]
    have c := (H m M (hm.trans hj) fun g => ∑ i, u m g i • h (x i)).2 (by simp only [Sol, h0, e]; exact ⟨s.1, by simp⟩)
    convert c using 1
    exact funext fun g => (s.2 g).trans (by simpa only [h0] using ((fw _ c).2 g).symm)
  refine ⟨x, fun i => L (r · i), fun g i => L (u · g i), h2, ?_, fun M _ _ hM h => ?_⟩
  · apply le_antisymm <;> refine le_of_finite fun M _ _ _ => ?_ <;> simp only [Ideal.span_le, Set.range_subset_iff]
    exacts [(kills_iff E h2 (h3 M)).2, (kills_iff E h2 (h3 M)).1]
  have key (T : Submodule Λ M) (hT : (T : Set M).Finite) (hh : ∀ g, h g ∈ T) :
      Coc χ h ↔ Sol x (fun i => L (r · i)) (fun g i => L (u · g i)) h := by
    have : Finite T := hT
    refine Iff.trans ⟨Coc.comap (h := fun g => (⟨h g, hh g⟩ : T)) T.injective_subtype, (Coc.map · T.subtype)⟩ ((h3 T fun g => ⟨h g, hh g⟩).trans ?_)
    simp [Sol, Subtype.ext_iff]
  refine ⟨fun c => (key _ (finite_span hM c.2.range_finite) fun g => Submodule.subset_span ⟨g, rfl⟩).1 c,
    fun s => (key _ (finite_span hM (Set.finite_range (h ∘ x))) fun g => ?_).2 s⟩
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (s.2 g).symm⟩

theorem exists_pres_field [CompactSpace G] (E : Euler χ ε n) (hε : ∀ g, χ g - ε g ∈ maximalIdeal Λ) :
    ∃ (x : Fin (n + 2) → G) (r : _ → Λ) (u : G → _ → Λ), (∀ i, u (x i) = Pi.single i 1) ∧
      Ideal.span (Set.range r) = Ideal.span (Set.range fun g => χ g - ε g) ∧
      ∀ (F : Type) [NormedField F] [IsUltrametricDist F] (φ : Λ →+* F), (∀ a, ‖φ a‖ ≤ 1) → (∀ a ∈ maximalIdeal Λ, ‖φ a‖ < 1) →
        ∀ h : G → F, ((∀ a b, h (a * b) = h a + φ (χ a) * h b) ∧ Continuous h) ↔
          ∑ i, φ (r i) * h (x i) = 0 ∧ ∀ g, h g = ∑ i, φ (u g i) * h (x i) := by
  obtain ⟨x, r, u, hu, hr, H⟩ := exists_pres E hε
  refine ⟨x, r, u, hu, hr, fun F _ _ φ h1 h2 h => ?_⟩
  let _ : Module Λ F := φ.toModule
  have hs (a : Λ) (y : F) : φ a * y = a • y := rfl
  let T (δ : {δ : ℝ // 0 < δ}) : Submodule Λ F :=
    { carrier := {y | ‖y‖ < δ}
      zero_mem' := by simpa using δ.2
      add_mem' := fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
      smul_mem' := fun a y hy => (norm_mul_le_of_le (h1 a) le_rfl).trans_lt (by simpa using hy) }
  have hT (δ y z) : (T δ).mkQ y = (T δ).mkQ z ↔ dist y z < δ := by rw [dist_eq_norm]; exact Submodule.Quotient.eq _
  have he (y z : F) : y = z ↔ ∀ δ, (T δ).mkQ y = (T δ).mkQ z :=
    ⟨fun e _ => e ▸ rfl, fun e => eq_of_forall_dist_le fun δ hδ => ((hT ⟨δ, hδ⟩ _ _).1 (e _)).le⟩
  have hc : Continuous h ↔ ∀ δ, IsLocallyConstant fun g => (T δ).mkQ (h g) := by
    simp only [IsLocallyConstant.iff_eventually_eq, hT, Metric.continuous_iff']
    exact ⟨fun h δ g => h g δ δ.2, fun h g δ hδ => h ⟨δ, hδ⟩ g⟩
  have K (δ) := H (F ⧸ T δ) (fun m a ha => by
    obtain ⟨y, rfl⟩ := (T δ).mkQ_surjective m
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.1 ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (h2 a ha)).mul_const y) δ δ.2).exists
    exact ⟨j, by rwa [← hT, ← map_pow, hs, map_smul, zero_mul, map_zero] at hj⟩) fun g => (T δ).mkQ (h g)
  simp only [hs, he, hc, map_add, map_sum, map_smul, map_zero]
  exact ⟨fun c => have k δ := (K δ).1 ⟨fun a b => c.1 a b δ, c.2 δ⟩; ⟨fun δ => (k δ).1, fun g δ => (k δ).2 g⟩,
    fun s => have k δ := (K δ).2 ⟨s.1 δ, fun g => s.2 g δ⟩; ⟨fun a b δ => (k δ).1 a b, fun δ => (k δ).2⟩⟩

end ArtinSoluble.Demushkin
