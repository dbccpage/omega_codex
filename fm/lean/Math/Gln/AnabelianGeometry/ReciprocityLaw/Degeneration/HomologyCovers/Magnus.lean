import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.MagnusMatrices
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration

namespace Magnus
variable {G : Type} [Group G] [TopologicalSpace G] {g ℓ : ℕ} [Fact ℓ.Prime] {a b : Fin g → G}

theorem existsUnique_class (h : IsSurfacePresentation a b Fin.elim0) (l : Fin g ⊕ Fin g → ZMod ℓ) :
    ∃! f : G → ZMod ℓ, Continuous f ∧ (∀ x y, f (x * y) = f x + f y) ∧
      ∀ s, f (Sum.elim a b s) = l s := by
  obtain ⟨f, ⟨hf, hl⟩, unique⟩ : ∃! f : G →* Multiplicative (ZMod ℓ), IsLocallyConstant f ∧
      ∀ s, f (Sum.elim a b s) = .ofAdd (l s) := by
    simpa [funext_iff] using h.2 (Multiplicative (ZMod ℓ)) (fun i => .ofAdd (l (.inl i)))
      (fun i => .ofAdd (l (.inr i))) 1 (by simp [surfaceWord])
  exact ⟨fun x => (f x).toAdd, ⟨(hf.comp _).continuous, by simp, hl⟩, fun f' ⟨hc, hm, hl⟩ =>
    congrArg DFunLike.coe (unique (.mk' (fun x => .ofAdd (f' x)) hm)
      ⟨(IsLocallyConstant.iff_continuous f').2 hc, hl⟩)⟩

def IsHurewiczMap (a b : Fin g → G) (v : G → Fin g ⊕ Fin g → ZMod ℓ) : Prop :=
  ∀ f : G → ZMod ℓ, Continuous f → (∀ x y, f (x * y) = f x + f y) →
    ∀ x, f x = (f ∘ Sum.elim a b) ⬝ᵥ v x

theorem exists_hurewiczMap (h : IsSurfacePresentation a b Fin.elim0) :
    ∃ v, IsHurewiczMap (ℓ := ℓ) a b v := by
  choose v hc hm hv using fun s => (existsUnique_class (ℓ := ℓ) h (Pi.single s 1)).exists
  refine ⟨fun x s => v s x, fun f hf hmul => congrFun <|
    (existsUnique_class h _).unique ⟨hf, hmul, fun _ => rfl⟩ ⟨by fun_prop, fun x y => ?_, fun s => ?_⟩⟩
  · simp only [hm, dotProduct, mul_add, Finset.sum_add_distrib]
  · simp [hv, dotProduct, Pi.single_apply, -Fintype.sum_sum_type]

variable {v : G → Fin g ⊕ Fin g → ZMod ℓ} {l : ℕ → Fin g ⊕ Fin g → ZMod ℓ}

theorem entry_mul {d n : ℕ} {U V : unitriangular (ZMod ℓ) d} {i j : Fin (d + 1)} (e : j.1 = i + n) :
    (∃ f, Differ n f U 1) → (∃ f, Differ n f V 1) →
      ((U * V).1.1 - 1) i j = (U.1.1 - 1) i j + (V.1.1 - 1) i j := by
  rintro ⟨f, hU⟩ ⟨f', hV⟩
  simpa [← (hU i j).2 e, ← (hV i j).2 e] using (hU.mul hV i j).2 e

theorem exists_representation (h : IsSurfacePresentation a b Fin.elim0) (hv : IsHurewiczMap a b v)
    (h0 : ∀ j, l j ≠ 0) (hl : ∀ j, cup (l j) (l (j + 1)) = 0) (d : ℕ) :
    ∃ ρ : G →* unitriangular (ZMod ℓ) d, IsLocallyConstant ρ ∧
      ∀ x, Differ 1 (l · ⬝ᵥ v x) (ρ x) 1 := by
  obtain ⟨A, hA, relation⟩ := exists_solution h0 hl d
  obtain ⟨ρ, ⟨hρ, ha, hb, -⟩, -⟩ := h.2 _ _ _ _ relation
  obtain rfl : ρ ∘ Sum.elim a b = A := by simp [Sum.comp_elim, ha, hb]
  refine ⟨ρ, hρ, fun x i j => ⟨((exists_superdiagonal (ρ x)).choose_spec i j).1, fun e => ?_⟩⟩
  refine (hv (fun x => ((ρ x).1.1 - 1) i j) (hρ.comp fun U => (U.1.1 - 1) i j).continuous
    (fun x y => ?_) x).trans (congrArg (· ⬝ᵥ v x) (funext fun s => (hA s i j).2 e))
  rw [map_mul, entry_mul e (exists_superdiagonal _) (exists_superdiagonal _)]

variable (G ℓ) in
def powerValues (d : ℕ) : AddSubmonoid (G → ZMod ℓ) where
  carrier := {F | ∃ (S : OpenSubgroup G) (η : G → ZMod ℓ), Continuous η ∧
    (∀ x ∈ S, ∀ y ∈ S, η (x * y) = η x + η y) ∧ ∀ x, x ^ d ∈ S ∧ η (x ^ d) = F x}
  zero_mem' := ⟨⊤, 0, continuous_const, by simp, by simp⟩
  add_mem' := fun ⟨S, η, hc, hm, h⟩ ⟨S', η', hc', hm', h'⟩ => ⟨S ⊓ S', η + η', hc.add hc',
    fun x hx y hy => by simp [hm x hx.1 y hy.1, hm' x hx.2 y hy.2, add_add_add_comm],
    fun x => by simp [h x, h' x]⟩

theorem prod_mem_powerValues (h : IsSurfacePresentation a b Fin.elim0) (hv : IsHurewiczMap a b v)
    (h0 : ∀ j, l j ≠ 0) (hl : ∀ j, cup (l j) (l (j + 1)) = 0) (m : ℕ) :
    (fun x => ∏ j ∈ Finset.range (ℓ ^ m), l j ⬝ᵥ v x) ∈ powerValues G ℓ (ℓ ^ m) := by
  obtain ⟨ρ, hρ, symbol⟩ := exists_representation h hv h0 hl (ℓ ^ m)
  let Z : Subgroup (unitriangular (ZMod ℓ) (ℓ ^ m)) :=
    { carrier := {U | ∃ f, Differ (ℓ ^ m) f U 1}
      one_mem' := ⟨0, .refl 1⟩
      mul_mem' := fun ⟨f, h⟩ ⟨f', h'⟩ => ⟨f + f', by simpa using h.mul h'⟩
      inv_mem' := fun ⟨f, h⟩ => ⟨-f, by simpa using h.inv⟩ }
  refine ⟨⟨Z.comap ρ, hρ Z⟩, fun x => ((ρ x).1.1 - 1) 0 (.last _),
    (hρ.comp fun U => (U.1.1 - 1) 0 (.last _)).continuous, fun x hx y hy => ?_, fun x => ?_⟩
  · simpa only [map_mul] using entry_mul (by simp) hx hy
  · have power : Differ _ _ (ρ (x ^ ℓ ^ m)) 1 := ((symbol x).pow (ℓ ^ m)).congr rfl (fun _ => rfl)
      (by simp [sub_pow_char_pow_of_commute])
    exact ⟨⟨_, power⟩, ((power 0 (.last _)).2 (by simp)).trans (by simp)⟩

end Magnus

open Magnus Projectivization in
theorem primitivePowers : PrimitivePowers := by
  intro G _ _ _ _ _ _ g ℓ hℓ a b hg _ h
  obtain ⟨v, hv⟩ := exists_hurewiczMap (ℓ := ℓ) h
  have := Fintype.ofFinite (Projectivization (ZMod ℓ) (Fin g ⊕ Fin g → ZMod ℓ))
  choose l h1 hl support using fun p : Projectivization (ZMod ℓ) (Fin g ⊕ Fin g → ZMod ℓ) =>
    exists_chain hg p.rep_nonzero
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hℓ.out.one_lt).eventually
    (Filter.eventually_all.2 support)).exists
  obtain ⟨S, η, hc, hmul, hη⟩ := sum_mem (t := .univ) fun p _ =>
    prod_mem_powerValues (l := l p) h hv (fun j e => by simpa [e] using h1 p j) (hl p) m
  refine ⟨S, (S : Set G).indicator η, ⟨hc.continuousOn.congr Set.eqOn_indicator,
    fun x (hx : x ∈ S) y (hy : y ∈ S) => by simp [hx, hy, mul_mem hx hy, hmul],
    fun x hx => Set.indicator_of_notMem hx _, by simp⟩, fun x f hf hx => ⟨ℓ ^ m, ?_⟩⟩
  have h0 : v x ≠ 0 := fun e => hx <| by
    rw [hv f (continuousOn_univ.1 hf.1) (fun x y => hf.2.1 x trivial y trivial) x, e, dotProduct_zero]
  rw [Set.indicator_of_mem (hη x).1, (hη x).2, Finset.sum_apply, Fintype.sum_eq_single (mk _ _ h0)]
  · obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep (ZMod ℓ) _ h0
    exact Finset.prod_ne_zero_iff.2 fun j _ e => by simpa [← hc, e] using h1 (mk _ _ h0) j
  · exact fun p => not_imp_comm.1 fun hp =>
      (((mk_eq_mk_iff' _ _ _ h0 p.rep_nonzero).2 (hm p _ hp)).trans p.mk_rep).symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
