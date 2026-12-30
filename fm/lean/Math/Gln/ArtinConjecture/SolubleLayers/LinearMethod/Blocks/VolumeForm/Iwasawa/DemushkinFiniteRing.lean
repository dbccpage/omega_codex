import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.Demushkin
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.Lovasz
noncomputable section
namespace ArtinSoluble.L.Blk.IwAux
open Function Demushkin Filter Topology
open scoped ArtinSoluble.Lovasz
variable {G Λ k M N : Type} [Group G] [TopologicalSpace G] [CommRing Λ] [Fintype k] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
  {χ ε : G → Λ} {n : ℕ}

def dot (r : k → Λ) (a : k → M) : M := ∑ i, r i • a i
lemma map_dot (f : M →ₗ[Λ] N) (r : k → Λ) (a) : f (dot r a) = dot r fun i => f (a i) := by simp [dot]
lemma card_free : Nat.card ((k → Λ) →ₗ[Λ] M) = Nat.card M ^ Nat.card k :=
  (Nat.card_congr ((Pi.basisFun Λ k).constr ℕ).toEquiv).symm.trans Nat.card_fun
lemma finite_cocycles_of_euler (E : Euler χ ε n) [Finite M] : Finite {h : G → M // Coc χ h} := Nat.finite_of_card_ne_zero <| by
  rw [E]; exact mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') AddSubgroup.index_ne_zero_of_finite

variable (χ) in
structure Gen where
  Y : Type
  [a : AddCommGroup Y]
  [m : Module Λ Y]
  [f : Finite Y]
  U : G → Y
  isCocycleGenerators : Coc χ U
  surj : Surjective (Finsupp.linearCombination Λ U)
attribute [instance] Gen.a Gen.m Gen.f

lemma Gen.inj (Y : Gen χ) : Injective fun f : Y.Y →ₗ[Λ] M => (⟨_, Y.isCocycleGenerators.map f⟩ : {h : G → M // Coc χ h}) := fun f g e =>
  (LinearMap.cancel_right Y.surj).1 (by ext a; simpa using congrArg (·.1 a) e)

variable (χ M) in
structure Par (x : k → G →₀ Λ) (r : k → Λ) (u : G → k → Λ) : Prop where
  fin : Finite {h : G → M // Coc χ h}
  sol : ∀ h : G → M, Coc χ h → ∃ a, dot r a = 0 ∧ h = fun g => dot (u g) a
  cocycleParametrisation : ∀ a : k → M, dot r a = 0 → Coc χ (fun g => dot (u g) a) ∧ ∀ i, Finsupp.linearCombination Λ (fun g => dot (u g) a) (x i) = a i

theorem exists_par [Finite Λ] (E : Euler χ ε n) (hk : Nat.card k = n + 2) : ∃ (x : k → G →₀ Λ) (r u : _),
    (∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Par M χ x r u) ∧ ∀ g, χ g - ε g ∈ Ideal.span (.range r) := by
  classical
  have sur (Y : Gen χ) : ∃ π : (k → Λ) →ₗ[Λ] Y.Y, Surjective π := Lovasz.exists_surjective fun T _ _ _ _ => by
    have := finite_cocycles_of_euler (M := T) E
    refine (Nat.card_le_card_of_injective _ Y.inj).trans ?_
    rw [E, card_free, hk, pow_succ _ (n + 1)]; exact Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos (AddSubgroup.index_dvd_card _))
  have bd : BddAbove (.range fun Y : Gen χ => Nat.card Y.Y) :=
    ⟨Nat.card (k → Λ), Set.forall_mem_range.2 fun Y => (sur Y).elim fun _ => Nat.card_le_card_of_surjective _⟩
  have : Nonempty (Gen χ) := ⟨⟨Unit, 0, ⟨fun _ _ => rfl, .const 0⟩, fun _ => ⟨0, rfl⟩⟩⟩
  obtain ⟨Y, mx⟩ := Nat.sSup_mem (Set.range_nonempty _) bd
  have univ {M : Type} [AddCommGroup M] [Module Λ M] [Finite M] (h : G → M) (c : Coc χ h) : ∃ f : Y.Y →ₗ[Λ] M, f ∘ Y.U = h := by
    let F := (Finsupp.linearCombination Λ Y.U).prod (Finsupp.linearCombination Λ h)
    let U (g) : F.range := ⟨(Y.U g, h g), .single g 1, by simp [F]⟩
    let Z : Gen χ := ⟨F.range, U, .comap F.range.injective_subtype ⟨fun a b => Prod.ext (Y.isCocycleGenerators.1 a b) (c.1 a b), Y.isCocycleGenerators.2.prodMk c.2⟩, by
      rw [show Finsupp.linearCombination Λ U = F.rangeRestrict by ext <;> simp [U, F]]; exact F.surjective_rangeRestrict⟩
    let e := LinearEquiv.ofBijective (.fst Λ _ _ ∘ₗ F.range.subtype) (Surjective.bijective_of_nat_card_le
      (.of_comp (g := F.rangeRestrict) Y.surj) ((le_csSup bd ⟨Z, rfl⟩).trans mx.ge))
    exact ⟨.snd Λ _ _ ∘ₗ F.range.subtype ∘ₗ e.symm.toLinearMap, funext fun g => congrArg (·.1.2) (e.symm_apply_apply (U g))⟩
  have card (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] :=
    (Nat.card_eq_of_bijective _ ⟨Y.inj (M := M), fun h => (univ h.1 h.2).imp fun _ e => Subtype.ext e⟩).trans (E M)
  obtain ⟨π, hπ⟩ := sur Y
  obtain ⟨r, ex⟩ := Lovasz.exists_exact (Q := Λ) π hπ fun M _ _ _ T => by
    have h1 : (rel (M ⧸ T) χ ε).index ≤ (rel M χ ε).index := by
      rw [← AddSubgroup.index_comap_of_surjective _ (f := T.mkQ.toAddMonoidHom) T.mkQ_surjective]
      refine AddSubgroup.index_antitone ((AddSubgroup.closure_le _).2 ?_)
      rintro _ ⟨a, rfl⟩
      exact AddSubgroup.subset_closure ⟨(a.1, T.mkQ a.2), by simp⟩
    rw [card, card, card_free, hk, Nat.card_congr (LinearMap.ringLmapEquivSelf Λ ℕ T).toEquiv, T.card_eq_card_quotient_mul_card]
    grw [h1]; exact le_of_eq (by ring)
  choose u hu using fun g => hπ (Y.U g)
  choose x hx using fun i => Y.surj (π (Pi.single i 1))
  have P (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] : Par M χ x (r 1) u := by
    refine ⟨finite_cocycles_of_euler E, fun h c => ?_, fun a z => ?_⟩
    · obtain ⟨f, rfl⟩ := univ h c
      obtain ⟨a, e⟩ : ∃ a, ∀ v, f (π v) = dot v a := ⟨_, (f ∘ₗ π).pi_apply_eq_sum_univ⟩
      exact ⟨a, by simp [← e, hu, ex.apply_apply_eq_zero, comp_def]⟩
    obtain ⟨f, e⟩ : ∃ f : Y.Y →ₗ[Λ] M, ∀ v, f (π v) = dot v a := ⟨π.ker.liftQ (Fintype.linearCombination Λ a) (by
      rw [LinearMap.exact_iff.1 ex, LinearMap.range_le_ker_iff]; exact LinearMap.ext_ring z) ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap,
      fun v => by simp [dot, Fintype.linearCombination_apply]⟩
    simp only [← e, hu]
    exact ⟨Y.isCocycleGenerators.map f, fun i => (Finsupp.apply_linearCombination Λ f Y.U _).symm.trans (by simp [hx, e, dot, Pi.single_apply])⟩
  refine ⟨x, r 1, u, P, ?_⟩
  rw [← Ideal.annihilator_quotient (I := .span _), ← rel_eq_bot]
  have c (a) := (P (Λ ⧸ Ideal.span (.range (r 1)))).cocycleParametrisation a (Finset.sum_eq_zero fun i _ =>
    Module.mem_annihilator.1 (by rw [Ideal.annihilator_quotient]; exact Ideal.subset_span ⟨i, rfl⟩) (a i))
  have := finite_cocycles_of_euler (M := Λ ⧸ Ideal.span (.range (r 1))) E
  have le := Nat.card_le_card_of_injective (fun a => (⟨_, (c a).1⟩ : {h // Coc χ h})) fun a b e => funext fun i => by
    rw [← (c a).2, Subtype.mk.inj e, (c b).2]
  rw [E, Nat.card_fun, hk, pow_succ, Nat.mul_le_mul_left_iff (pow_pos Nat.card_pos _), ← (rel _ χ ε).card_mul_index,
    mul_le_iff_le_one_left (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)] at le
  exact AddSubgroup.eq_bot_of_card_le _ le

theorem exists_level (I : Ideal Λ) [Finite (Λ ⧸ I)] (E : Euler (Ideal.Quotient.mk I ∘ χ) (Ideal.Quotient.mk I ∘ ε) n) (hk : Nat.card k = n + 2) :
    ∃ (x : k → G →₀ Λ) (r u : _), (∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], I ≤ Module.annihilator Λ M → Par M χ x r u) ∧
      ∀ g, ∃ t, r ⬝ᵥ t - (χ g - ε g) ∈ I := by
  obtain ⟨x, r, u, P, m⟩ := exists_par E hk
  have s := Ideal.Quotient.mk_surjective (I := I)
  obtain ⟨x, rfl⟩ := (Finsupp.mapRange_surjective _ (map_zero _) s).comp_left x
  obtain ⟨r, rfl⟩ := s.comp_left r
  obtain ⟨u, rfl⟩ := s.comp_left.comp_left u
  refine ⟨x, r, u, fun M _ _ _ le => ?_, fun g => ?_⟩
  · let _ := Module.IsTorsionBySet.module (I := I) (M := M) fun m a => Module.mem_annihilator.1 (le a.2) m
    refine ⟨(P M).fin, (P M).sol, fun a z => ⟨((P M).cocycleParametrisation a z).1, fun i => Eq.trans ?_ (((P M).cocycleParametrisation a z).2 i)⟩⟩
    simp only [Finsupp.linearCombination_apply, comp_apply]; rw [Finsupp.sum_mapRange_index (by simp)]; rfl
  obtain ⟨t, e⟩ := s.comp_left.exists.1 (Ideal.mem_span_range_iff_exists_fun.1 (m g))
  exact ⟨t, Ideal.Quotient.eq.1 (by simpa [dotProduct, mul_comm] using e)⟩

variable (χ) in
structure Level (p : Λ) (I : Ideal Λ) : Prop where
  fin : I.toAddSubgroup.FiniteIndex
  nil : ∀ᶠ n : ℕ in atTop, p ^ n ∈ I
  smooth : ∀ᶠ g in 𝓝 1, χ g - 1 ∈ I

variable (χ ε k) in
structure Sys (p : Λ) where
  U : Ultrafilter (Ideal Λ)
  x : Ideal Λ → k → G →₀ Λ
  r : Ideal Λ → k → Λ
  (u t : Ideal Λ → G → k → Λ)
  par : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Level χ p (Module.annihilator Λ M) → ∀ᶠ I in U, Par M χ (x I) (r I) (u I)
  mem : ∀ J, Level χ p J → ∀ g, ∀ᶠ I in U, r I ⬝ᵥ t I g - (χ g - ε g) ∈ J

theorem nonempty_sys {p : Λ} (E : ∀ I, Level χ p I → Euler (Ideal.Quotient.mk I ∘ χ) (Ideal.Quotient.mk I ∘ ε) n) (hk : Nat.card k = n + 2) :
    Nonempty (Sys k χ ε p) := by
  choose! x r u P t ht using fun I (l : Level χ p I) =>
    haveI : Finite (Λ ⧸ I) := AddSubgroup.finiteIndex_iff_finite_quotient.1 l.fin; exists_level I (E I l) hk
  have : Nonempty {I // Level χ p I} := ⟨⊤, inferInstanceAs (⊤ : AddSubgroup Λ).FiniteIndex, by simp, by simp⟩
  have : IsDirected {I // Level χ p I} (· ≥ ·) := ⟨fun ⟨I, _, a, b⟩ ⟨J, _, c, d⟩ =>
    ⟨⟨I ⊓ J, inferInstanceAs (I.toAddSubgroup ⊓ J.toAddSubgroup).FiniteIndex, a.and c, b.and d⟩, inf_le_left (a := I), inf_le_right (a := I)⟩⟩
  obtain ⟨U, h⟩ : ∃ U : Ultrafilter (Ideal Λ), ∀ J, Level χ p J → ∀ᶠ I in U, Level χ p I ∧ I ≤ J :=
    ⟨(Ultrafilter.of (atBot : Filter {I // Level χ p I})).map (↑), fun J l =>
      Ultrafilter.of_le _ ((eventually_le_atBot (⟨J, l⟩ : {I // Level χ p I})).mono fun I h => ⟨I.2, h⟩)⟩
  exact ⟨U, x, r, u, t, fun M _ _ _ l => (h _ l).mono fun I h => P I h.1 M h.2, fun J l g => (h J l).mono fun I h => h.2 (ht I h.1 g)⟩
end ArtinSoluble.L.Blk.IwAux
