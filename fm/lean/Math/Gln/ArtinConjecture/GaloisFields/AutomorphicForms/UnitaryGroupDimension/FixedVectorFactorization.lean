import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.GeneralisedEigenspaceDimension
set_option autoImplicit false
open scoped Classical
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryBaseChange.InertHeckeOperators (IsLocalProductDecomposition)

variable {G : Type} [Group G]

structure LocalComponentDatum (R : Rp G) (J : Subgroup G) where
  Γ : Type
  [grp : Group Γ]
  σ : Rp Γ
  i : Γ →* G
  p : G →* Γ
  Jv : Subgroup Γ
  placeCondition₂ : IsLocalProductDecomposition J Jv i p
  sch : IsSchurIrreducible σ
  fd : FiniteDimensional ℂ (fx σ Jv)
  j : σ.Y →ₗ[ℂ] R.Y
  hj : j ∈ IntertwinersAlong σ R i
  j0 : j ≠ 0

attribute [instance] LocalComponentDatum.grp

variable {R : Rp G} {J : Subgroup G}

def LocalComponentDatum.e (L : LocalComponentDatum R J) (g : G) : G := L.i (L.p g)

theorem LocalComponentDatum.top (L : LocalComponentDatum R J) (irr : IsIrreducibleSubrepresentation R ⊤) : up R L.i (⊤ : Submodule ℂ L.σ.Y) = ⊤ :=
  top_le_iff.1 (le_up L.placeCondition₂ irr L.hj L.j0 fun _ => trivial)

theorem LocalComponentDatum.fne (L : LocalComponentDatum R J) (irr : IsIrreducibleSubrepresentation R ⊤) (ne : fx R J ≠ ⊥) : fx L.σ L.Jv ≠ ⊥ := by
  obtain ⟨Λ, Lf⟩ := lift (M := R) (i := L.i) L.sch
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 ne
  intro h
  have := Lf.mem_isotypic_fixed_of_fixed L.placeCondition₂ (by rw [L.top irr]; trivial) hy
  rw [h] at this
  exact y0 ((up_le (X := ⊥) fun _ _ u hu => by simp [(Submodule.mem_bot ℂ).1 hu]) this)

theorem LocalComponentDatum.place (L : LocalComponentDatum R J) (irr : IsIrreducibleSubrepresentation R ⊤) (ne : fx R J ≠ ⊥) (D : Submodule ℂ L.σ.Y)
    (le : D ≤ fx L.σ L.Jv) :
    ∃ (d : ProjectorPlaceData R J L.e) (a : Module.End ℂ R.Y), d.T a (Module.finrank ℂ D) ∧ a * a = a ∧
      (∀ y, a y = y ↔ y ∈ up R L.i D) ∧ (Module.finrank ℂ (fx L.σ L.Jv) = 1 → ∀ y ∈ fx R J, d.ε y = y) := by
  have := L.fd
  have top := L.top irr
  obtain ⟨Λ, Lf⟩ := lift (M := R) (i := L.i) L.sch
  have t : ∀ y, y ∈ up R L.i (⊤ : Submodule ℂ L.σ.Y) := fun y => top ▸ trivial
  obtain ⟨d, -, h2, h3⟩ := exists_placeData L.placeCondition₂ Lf top (L.fne irr ne)
  obtain ⟨f, hf⟩ := D.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype D)
  let δ : Module.End ℂ L.σ.Y := D.subtype ∘ₗ f
  have δm : ∀ u, δ u ∈ D := fun u => (f u).2
  have δi : ∀ u ∈ D, δ u = u := fun u hu => by
    have := LinearMap.congr_fun hf ⟨u, hu⟩
    show (f u).1 = u
    exact congrArg Subtype.val this
  have st : PreservesSubmodule (fx L.σ L.Jv) δ := fun u _ => le (δm u)
  have := Submodule.finiteDimensional_of_le le
  have tr : trOn (fx L.σ L.Jv) δ = Module.finrank ℂ D := by
    have k := trOn_idem (V := fx L.σ L.Jv) (U := D) (P := δ) (B := 1) le (fun y _ => δm y) δi PreservesSubmodule.one
    rw [one_mul] at k
    rw [k, trOn_one]
  refine ⟨d, Λ δ, tr ▸ h2 δ st, ?_, fun y => ⟨fun e => ?_, fun h => ?_⟩, h3⟩
  · rw [← Lf.mul]
    congr 1
    exact LinearMap.ext fun u => δi _ (δm u)
  · rw [← e]
    exact Lf.maps (fun u _ => δm u) y (t y)
  · exact (Lf.congr (B := 1) δi y h).trans (Lf.one y (t y))

theorem count {P : Type} (L : P → LocalComponentDatum R J)
    (ec : ∀ p q, p ≠ q → ∀ g g', Commute ((L p).e g) ((L q).e g'))
    (hR : SymplecticTransfer.Irred R.π) (irr : IsIrreducibleSubrepresentation R ⊤)
    (dec : ∀ g, ∃ S : Finset P, ∀ l : List P, l.Nodup → (∀ p ∈ S, p ∈ l) →
      ∃ j ∈ J, g = (l.map fun p => (L p).e g).prod * j)
    [FiniteDimensional ℂ (fx R J)] (ne : fx R J ≠ ⊥)
    (l : List P) (nd : l.Nodup) (D : ∀ p, Submodule ℂ (L p).σ.Y) (hD : ∀ p ∈ l, D p ≤ fx (L p).σ (L p).Jv)
    (h1 : ∀ p, p ∉ l → fx (L p).σ (L p).Jv ≠ ⊥ → Module.finrank ℂ (fx (L p).σ (L p).Jv) = 1)
    (V : Submodule ℂ R.Y) (hV : ∀ y, y ∈ V ↔ y ∈ fx R J ∧ ∀ p ∈ l, y ∈ up R (L p).i (D p)) :
    Module.finrank ℂ V = (l.map fun p => Module.finrank ℂ (D p)).prod := by
  have H : ∀ p, ∃ (d : ProjectorPlaceData R J (L p).e) (a : Module.End ℂ R.Y),
      (p ∈ l → d.T a (Module.finrank ℂ (D p)) ∧ a * a = a ∧ ∀ y, a y = y ↔ y ∈ up R (L p).i (D p)) ∧
      (p ∉ l → ∀ y ∈ fx R J, d.ε y = y) := fun p => by
    by_cases hp : p ∈ l
    · obtain ⟨d, a, x1, x2, x3, -⟩ := (L p).place irr ne (D p) (hD p hp)
      exact ⟨d, a, fun _ => ⟨x1, x2, x3⟩, fun h => (h hp).elim⟩
    · obtain ⟨d, a, -, -, -, x4⟩ := (L p).place irr ne ⊥ bot_le
      exact ⟨d, a, fun h => (hp h).elim, fun _ => x4 (h1 p hp ((L p).fne irr ne))⟩
  choose d a ha hε using H
  have le : V ≤ fx R J := fun y hy => ((hV y).1 hy).1
  have := Submodule.finiteDimensional_of_le le
  have c : ∀ p ∈ l, ∀ q ∈ l, Commute (a p) (a q) := fun p hp q hq => by
    by_cases e : p = q
    · subst e; exact Commute.refl _
    · exact d_comm d ec e ((ha p hp).1).1 ((ha q hq).1).1
  have sA := (st_prod a l fun p hp => (d p).st _ ((ha p hp).1).1).1
  have t1 := tr_prod d ec (K := 1) PreservesSubmodule.one ∅ l nd (by simp) (fun _ _ _ _ => .inl (Commute.one_left _)) a
    (fun p => (Module.finrank ℂ (D p) : ℂ)) fun p hp => (ha p hp).1
  have t2 := tr_sign d ec hR dec ne (K := 1) PreservesSubmodule.one (one_mul 1) l id (fun w _ => by simp)
    (fun p => if hp : p ∈ l then .inl hp else .inr (.inr (hε p hp)))
  have e1 : trOn (fx R J) (1 * (l.map a).prod) = Module.finrank ℂ V := by
    rw [trOn_idem le (fun y hy => ?_) (fun y hy => ?_) PreservesSubmodule.one, trOn_one]
    · refine (hV _).2 ⟨sA y hy, fun p hp => ((ha p hp).2.2 _).1 ?_⟩
      have := LinearMap.congr_fun (prod_abs' a l hp (c p hp) (ha p hp).2.1) y
      rwa [Module.End.mul_apply] at this
    · exact prod_fix a l fun p hp => ((ha p hp).2.2 y).2 (((hV y).1 hy).2 p hp)
  have leU : idempotentFixedVectors d {p | p ∈ l} ≤ fx R J := inf_le_left
  have := Submodule.finiteDimensional_of_le leU
  have e2 : trOn (fx R J) (1 * (l.map fun p => (d p).ε).prod) = Module.finrank ℂ (idempotentFixedVectors d {p | p ∈ l}) := by
    rw [trOn_idem leU (prod_mem d ec l) (fun y hy => prod_fix _ l ((mem_idempotentFixedVectors d).1 hy).2) PreservesSubmodule.one, trOn_one]
  have e3 : Module.finrank ℂ (idempotentFixedVectors d {p | p ∈ l}) = 1 := by
    rw [e2] at t2
    simpa using t2
  rw [t1, e2, e3] at e1
  apply Nat.cast_injective (R := ℂ)
  rw [← e1]
  push_cast
  simp [Function.comp_def]

end ArtinGaloisProofs.UnitaryFormDimension
