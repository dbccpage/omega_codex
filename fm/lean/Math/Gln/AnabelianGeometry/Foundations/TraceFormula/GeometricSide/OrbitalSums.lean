import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.OrbitSums
noncomputable section
open Classical MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {Γ Γ' X X' Om : Type} [Group Γ] [Group Γ'] [MulAction Γ X] [Field Om]

theorem finsum_comp_injective_of_support {Q Q' : Type} (j : Q → Q') (hj : Function.Injective j) (a : Q' → Om) (h : ∀ q, a q ≠ 0 → q ∈ Set.range j) :
    ∑ᶠ q, a (j q) = ∑ᶠ q, a q := by
  rw [← finsum_mem_range hj, ← finsum_mem_inter_support, Set.inter_eq_self_of_subset_right (show Function.support a ⊆ _ from h), finsum_mem_support]

theorem nonempty_stabilizer_equiv (g : Γ) (x : X) : Nonempty (stabilizer Γ (g • x) ≃ stabilizer Γ x) :=
  ⟨(stabilizerEquivStabilizerOfOrbitRel (show orbitRel Γ X (g • x) x from ⟨g, rfl⟩)).toEquiv⟩

theorem exists_smul_eq_orbit_out (x : X) : ∃ g : Γ, g • x = (Quotient.mk (orbitRel Γ X) x).out := Quotient.mk_out (s := orbitRel Γ X) x

theorem orbital_sum_transfer [MulAction Γ' X'] (φ : Γ →* Γ') (hφ : Function.Injective φ) (i : X → X') (hi : Function.Injective i) (he : ∀ g x, i (g • x) = φ g • i x)
    (hf : ∀ g x y, g • i x = i y → g ∈ φ.range) (f : X' → Om) (hv : ∀ (g : Γ') y, f (g • y) = f y) (hs : ∀ y, f y ≠ 0 → ∃ (g : Γ') (x : X), y = g • i x) :
    gs Γ (f ∘ i) = gs Γ' f ∧ (IsInvariantFiniteStabilizers Γ (f ∘ i) ↔ IsInvariantFiniteStabilizers Γ' f) := by
  have st : ∀ x, Nonempty (stabilizer Γ x ≃ stabilizer Γ' (i x)) := fun x =>
    ⟨Equiv.ofBijective (fun g => ⟨φ g.1, (he _ _).symm.trans (congrArg i g.2)⟩) ⟨fun a b h => Subtype.ext (hφ (congrArg Subtype.val h)), fun g => by
      obtain ⟨c, e⟩ := hf _ _ _ g.2
      exact ⟨⟨c, hi (by rw [he, e]; exact g.2)⟩, Subtype.ext e⟩⟩⟩
  have rl : ∀ x y, orbitRel Γ X x y ↔ orbitRel Γ' X' (i x) (i y) := fun x y => ⟨fun ⟨g, e⟩ => ⟨φ g, (he _ _).symm.trans (congrArg i e)⟩, fun ⟨g, e⟩ => by
    obtain ⟨c, rfl⟩ := hf _ _ _ e
    exact ⟨c, hi ((he _ _).trans e)⟩⟩
  refine ⟨?_, fun h => ⟨⟨hv, ?_⟩, fun y hy => ?_⟩, fun h => ⟨⟨fun g x => by simp [he, hv], ?_⟩, fun x hx => ?_⟩⟩
  · let j : orbitRel.Quotient Γ X → orbitRel.Quotient Γ' X' := fun o => Quotient.mk _ (i o.out)
    have hj : Function.Injective j := fun a b h => Quotient.out_equiv_out.1 ((rl _ _).2 (Quotient.exact h))
    rw [gs, gs, ← finsum_comp_injective_of_support j hj]
    · refine finsum_congr fun o => ?_
      obtain ⟨g, e⟩ := exists_smul_eq_orbit_out (Γ := Γ') (i o.out)
      rw [show (j o).out = _ from e.symm, hv, Nat.card_congr (nonempty_stabilizer_equiv g _).some, Nat.card_congr (st _).some]; rfl
    · intro q hq
      obtain ⟨g, x, e⟩ := hs _ fun h => hq (by rw [h, zero_div])
      refine ⟨Quotient.mk _ x, ?_⟩
      rw [← q.out_eq, e]
      exact Quotient.sound ((orbitRel Γ' X').trans' ((rl _ _).1 (Quotient.mk_out (s := orbitRel Γ X) x)) ((orbitRel Γ' X').symm' ⟨g, rfl⟩))
  · obtain ⟨T, hT⟩ := h.1.2
    refine ⟨T.image i, fun y hy => ?_⟩
    obtain ⟨g, x, rfl⟩ := hs y hy
    obtain ⟨c, hc⟩ := hT x (by rwa [hv] at hy)
    exact ⟨φ c * g⁻¹, by rw [mul_smul, inv_smul_smul, ← he]; exact Finset.mem_image_of_mem _ hc⟩
  · obtain ⟨g, x, rfl⟩ := hs y hy
    have := h.2 x (by rwa [hv] at hy)
    exact .of_equiv _ ((nonempty_stabilizer_equiv g _).some.trans (st x).some.symm).symm
  · obtain ⟨T, hT⟩ := h.1.2
    choose g x e using hs
    refine ⟨(T.subtype fun y => f y ≠ 0).image fun y => x y.1 y.2, fun z hz => ?_⟩
    obtain ⟨c, hc⟩ := hT _ hz
    have h' : f (c • i z) ≠ 0 := by rwa [hv]
    obtain ⟨d, hd⟩ := (rl (x _ h') z).2 ⟨(g _ h')⁻¹ * c, by
      show _ • _ = _
      rw [mul_smul, inv_smul_eq_iff]; exact e _ h'⟩
    exact ⟨d, Finset.mem_image.2 ⟨⟨_, h'⟩, Finset.mem_subtype.2 hc, hd.symm⟩⟩
  · have := h.2 _ hx
    exact .of_equiv _ (st x).some.symm

theorem orbit_sum_prod_eq_finsum_div_stabilizer [CharZero Om] (hG : OrbitSumFubini) [MulAction Γ X'] (y₀ : X') (H : Subgroup Γ) (hH : ∀ g, g ∈ H ↔ g • y₀ = y₀) (f : X × X' → Om)
    (hv : ∀ (g : Γ) z, f (g • z) = f z) (hs : ∀ z, f z ≠ 0 → (∃ g : Γ, z.2 = g • y₀) ∧ Finite (stabilizer Γ z.1)) (hF : IsInvariantFiniteStabilizers H fun x => f (x, y₀)) :
    {o : orbitRel.Quotient Γ X | ∃ y, f (o.out, y) ≠ 0}.Finite ∧
      gs H (fun x => f (x, y₀)) = ∑ᶠ o : orbitRel.Quotient Γ X, (∑ᶠ y, f (o.out, y)) / (Nat.card (stabilizer Γ o.out) : Om) := by
  obtain ⟨h1, h2⟩ := orbital_sum_transfer H.subtype Subtype.val_injective (fun x : X => (x, y₀)) (fun a b h => congrArg Prod.fst h)
    (fun g x => Prod.ext rfl ((hH _).1 g.2).symm) (fun g x y h => ⟨⟨g, (hH _).2 (congrArg Prod.snd h)⟩, rfl⟩) f hv
    fun z hz => (hs z hz).1.elim fun g hg => ⟨g, g⁻¹ • z.1, Prod.ext (smul_inv_smul _ _).symm hg⟩
  have h3 := h2.1 hF
  obtain ⟨h4, h5, -⟩ := hG Γ _ X Om Prod.fst f (fun _ _ => rfl) h3
  refine ⟨?_, (h1.trans h5).trans (finsum_congr fun o => ?_)⟩
  · obtain ⟨T, hT⟩ := h3.1.2
    refine (T.finite_toSet.image fun z => Quotient.mk _ z.1).subset fun o ⟨y, hy⟩ => ?_
    obtain ⟨g, hg⟩ := hT _ hy
    exact ⟨_, hg, (Quotient.sound (s := orbitRel Γ X) ⟨g, rfl⟩).trans o.out_eq⟩
  · generalize o.out = x
    by_cases h : ∃ y, f (x, y) ≠ 0
    · obtain ⟨y, hy⟩ := h
      rw [(hG _ _ (X × X') Om id _ (fun _ _ => rfl) (h4 x)).2.2 (hs _ hy).2, ← finsum_comp_injective_of_support (fun y : X' => (x, y)) (fun a b h => congrArg Prod.snd h)]
      · simp
      · intro q hq
        exact ⟨q.2, Prod.ext (Set.mem_of_indicator_ne_zero hq).symm rfl⟩
    · push Not at h
      have : {z : X × X' | z.1 = x}.indicator f = fun _ => 0 := funext fun z => Set.indicator_apply_eq_zero.2 fun e => by
        obtain rfl : z.1 = x := e
        exact h _
      simp [this, h, gs]

theorem orbit_eq_and_os_eq_of_hom [MulAction Γ' X] (φ : Γ → Γ') (hφ : Function.Surjective φ) (he : ∀ g (x : X), g • x = φ g • x) (U : Subgroup Γ) (U' : Subgroup Γ')
    (hU : ∀ g, φ g ∈ U' ↔ g ∈ U) (f : X → Om) : (∀ x : X, orbit Γ x = orbit Γ' x) ∧ os U f = os U' f ∧ (HasFiniteOrbitSupport U' f → HasFiniteOrbitSupport U f) := by
  have h1 : ∀ x : X, orbit Γ x = orbit Γ' x := fun x => Set.ext fun y => ⟨fun ⟨g, e⟩ => ⟨φ g, (he _ _).symm.trans e⟩, fun ⟨g, e⟩ => by
    obtain ⟨g, rfl⟩ := hφ g; exact ⟨g, (he _ _).trans e⟩⟩
  have h2 : ∀ x : X, orbit U x = orbit U' x := fun x => Set.ext fun y => ⟨fun ⟨g, e⟩ => ⟨⟨φ g, (hU _).2 g.2⟩, (he _ _).symm.trans e⟩, fun ⟨⟨g, hg⟩, e⟩ => by
    obtain ⟨g, rfl⟩ := hφ g; exact ⟨⟨g, (hU _).1 hg⟩, (he _ _).trans e⟩⟩
  have h3 : orbitRel Γ X = orbitRel Γ' X := Setoid.ext fun a b => by rw [orbitRel_apply, orbitRel_apply, h1]
  refine ⟨h1, ?_, fun ⟨⟨a, T, hT⟩, b⟩ => ⟨⟨fun g x => by rw [he, a], T, fun x hx => ?_⟩, fun x hx => ⟨fun g hg => (hU _).1 ((b x hx).1 ((he _ _).symm.trans hg)), h2 x ▸ (b x hx).2⟩⟩⟩
  · simp only [os, h2]
    exact congrArg (fun s : Setoid X => ∑ᶠ o : Quotient s, f o.out * ((orbit U' o.out).ncard : Om)) h3
  · obtain ⟨g, e⟩ := hT x hx
    obtain ⟨g, rfl⟩ := hφ g
    exact ⟨g, he g x ▸ e⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
