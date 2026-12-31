import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupHomomorphisms.Basic
namespace AbsoluteGrothendieck.DeterminantFactorization.SurfaceGroupHomomorphisms
open AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D]

def isLocallyConstantHomOn₂ {P : Type} [Group P] (U : Subgroup D) (θ : D → P) : Prop :=
  IsLocallyConstant (fun u : U => θ u) ∧ ∀ x ∈ U, ∀ y ∈ U, θ (x * y) = θ x * θ y

theorem exists_nontrivial_zmod_char_trivial_on_pair {U : Subgroup D} {g : ℕ} {a b : Fin g → U} (hS : SurfSys p U g a b) (y y' : U) :
    ∃ (χ : U →* Multiplicative (ZMod p)), IsLocallyConstant χ ∧ χ y = 1 ∧ χ y' = 1 ∧
      ∃ j, χ (a j) ≠ 1 ∨ χ (b j) ≠ 1 := by
  have hp : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  choose χ hχ _ using fun v : (Fin g → Multiplicative (ZMod p)) × (Fin g → Multiplicative (ZMod p)) =>
    hS.2.2 _ hp v.1 v.2 (List.prod_eq_one fun x hx => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      simp [mul_comm])
  obtain ⟨v, w, hvw, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun v => (χ v y, χ v y')) (by
    have h2 := (Fact.out : p.Prime).two_le
    have : p ^ 2 ≤ p ^ g := Nat.pow_le_pow_right (by omega) hS.1
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card, Fintype.card_fin]
    have h3 : p * p < p ^ 2 * p ^ 2 := by nlinarith [Nat.mul_le_mul h2 h2]
    exact h3.trans_le (Nat.mul_le_mul this this))
  refine ⟨χ v / χ w, (hχ v).1.div (hχ w).1, div_eq_one.2 (Prod.ext_iff.1 e).1, div_eq_one.2 (Prod.ext_iff.1 e).2, ?_⟩
  by_contra hc
  push Not at hc
  refine hvw (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · simpa [(hχ _).2.1, div_eq_one] using (hc j).1
  · simpa [(hχ _).2.2, div_eq_one] using (hc j).2

theorem exists_open_isLocallyConstantHomOn_lift {U : Subgroup D} (hU : IsOpen (U : Set D)) (hS : Surf p U) {y y' : D} (hy : y ∈ U) (hy' : y' ∈ U)
    {P Q : Type} [Group P] [Finite P] [Group Q] [Finite Q] (hP : IsPGroup p P) (hQ : IsPGroup p Q) (Z : centralZModHom p P)
    (π : P →* Q) (hπ : Function.Surjective π) (hk : ∀ x, π x = 1 ↔ ∃ a, Z.z a = x) (θ : D → Q) (hθ : isLocallyConstantHomOn₂ U θ) :
    ∃ (U' : Subgroup D) (θ' : D → P), IsOpen (U' : Set D) ∧ U' ≤ U ∧ y ∈ U' ∧ y' ∈ U' ∧ isLocallyConstantHomOn₂ U' θ' ∧
      ∀ u ∈ U', π (θ' u) = θ u := by
  classical
  obtain ⟨g, a, b, hS⟩ := hS
  obtain ⟨χ, hχ, χ1, χ2, j, hj⟩ := exists_nontrivial_zmod_char_trivial_on_pair hS ⟨y, hy⟩ ⟨y', hy'⟩
  let θ0 : U →* Q := MonoidHom.mk' (fun u => θ u) fun u v => hθ.2 _ u.2 _ v.2
  choose L hL using hπ
  have hrel : ∀ {A B : Type} [Group A] [Group B] (f : A →* B) (α β : Fin g → A),
      f (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod =
        (List.ofFn fun i => f (α i) * f (β i) * (f (α i))⁻¹ * (f (β i))⁻¹).prod := fun f α β => by
    rw [map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, map_mul, map_inv]
  have hQ1 : (List.ofFn fun i => θ0 (a i) * θ0 (b i) * (θ0 (a i))⁻¹ * (θ0 (b i))⁻¹).prod = 1 := by
    rw [← hrel, hS.2.1, map_one]
  obtain ⟨o, ho⟩ := (hk (List.ofFn fun i => L (θ0 (a i)) * L (θ0 (b i)) * (L (θ0 (a i)))⁻¹ *
    (L (θ0 (b i)))⁻¹).prod).1 (by rw [hrel]; simpa only [hL] using hQ1)
  obtain ⟨ta, tb, ht⟩ : ∃ ta tb : Fin g → ZMod p,
      ∑ i, ((χ (a i)).toAdd * tb i - (χ (b i)).toAdd * ta i) = -o := by
    rcases hj with h | h
    · refine ⟨0, Pi.single j (-o / (χ (a j)).toAdd), ?_⟩
      have : (χ (a j)).toAdd ≠ 0 := h
      rw [Finset.sum_eq_single j] <;> simp +contextual [Pi.single_apply]
      field_simp
    · refine ⟨Pi.single j (o / (χ (b j)).toAdd), 0, ?_⟩
      have : (χ (b j)).toAdd ≠ 0 := h
      rw [Finset.sum_eq_single j] <;> simp +contextual [Pi.single_apply]
      field_simp
  have : Finite (heisenbergCentralProduct Z) := Finite.of_equiv _ (heisenbergCentralProductEquiv Z).symm
  have hG : IsPGroup p (heisenbergCentralProduct Z) := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hP
    refine IsPGroup.of_card (n := n + 2) ?_
    rw [Nat.card_congr (heisenbergCentralProductEquiv Z), Nat.card_prod, Nat.card_prod, hn, Nat.card_zmod]
    ring
  obtain ⟨h, ⟨hl, ha, hb⟩, -⟩ := hS.2.2 (heisenbergCentralProduct Z) hG (fun i => ⟨L (θ0 (a i)), (χ (a i)).toAdd, ta i⟩)
    (fun i => ⟨L (θ0 (b i)), (χ (b i)).toAdd, tb i⟩) (by
      simp only [heisenbergCentralProduct_commutator]
      rw [heisenbergCentralProduct_list_prod, ← ho, ht, ← Z.add, add_neg_cancel, centralZModHom_zero]
      rfl)
  let ps : heisenbergCentralProduct Z →* Multiplicative (ZMod p) := MonoidHom.mk' (fun u => Multiplicative.ofAdd u.s) fun _ _ => rfl
  let px : heisenbergCentralProduct Z →* Q := MonoidHom.mk' (fun u => π u.x) fun u v => by
    rw [extensionGroup_mul_x, map_mul, map_mul, (hk _).2 ⟨_, rfl⟩, mul_one]
  have hp : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  have e1 : ps.comp h = χ := (hS.2.2 _ hp (fun i => χ (a i)) (fun i => χ (b i))
    (by rw [← hrel, hS.2.1, map_one])).unique
    ⟨hl.comp ps, fun i => congrArg ps (ha i), fun i => congrArg ps (hb i)⟩ ⟨hχ, fun _ => rfl, fun _ => rfl⟩
  have e2 : px.comp h = θ0 := (hS.2.2 _ hQ _ _ hQ1).unique
    ⟨hl.comp px, fun i => (congrArg px (ha i)).trans (hL _), fun i => (congrArg px (hb i)).trans (hL _)⟩
    ⟨hθ.1, fun _ => rfl, fun _ => rfl⟩
  have hle : χ.ker.map U.subtype ≤ U := Subgroup.map_subtype_le _
  obtain ⟨θ', hθ'⟩ : ∃ θ' : D → P, ∀ u : U, θ' u = (h u).x :=
    ⟨fun u => if hu : u ∈ U then (h ⟨u, hu⟩).x else 1, fun u => dif_pos u.2⟩
  refine ⟨χ.ker.map U.subtype, θ',
    hU.isOpenMap_subtype_val _ (hχ.isOpen_fiber 1), hle, ⟨⟨y, hy⟩, χ1, rfl⟩, ⟨⟨y', hy'⟩, χ2, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · have := (hl.comp heisenbergCentralProduct.x).comp_continuous (continuous_inclusion hle)
    have e : (fun u : χ.ker.map U.subtype => θ' u) =
        fun u : χ.ker.map U.subtype => (h ⟨u, hle u.2⟩).x := funext fun u => hθ' ⟨u, hle u.2⟩
    exact e ▸ this
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, -, rfl⟩
    have hs : (h u).s = 0 := (DFunLike.congr_fun e1 u).trans hu
    show θ' ((u * v : U) : D) = θ' u * θ' v
    rw [hθ', hθ', hθ', map_mul, extensionGroup_mul_x, hs, zero_mul, centralZModHom_zero, mul_one]
  · rintro _ ⟨u, -, rfl⟩
    exact (congrArg π (hθ' u)).trans (DFunLike.congr_fun e2 u)
end AbsoluteGrothendieck.DeterminantFactorization.SurfaceGroupHomomorphisms
