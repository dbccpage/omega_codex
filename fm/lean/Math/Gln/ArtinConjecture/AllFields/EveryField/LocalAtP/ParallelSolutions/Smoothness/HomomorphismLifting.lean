import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.PoitouTateDuality
namespace ArtinAllFields.EF.Sha
open ArtinSoluble ArtinSoluble.CA Function Filter IsLocalRing
open LocalPair (LG incl)
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ Λ B V W 𝒜 𝒬 : Type} {v : σ → Place p} {Z : Set σ}
  [CommRing Λ] [CommRing B] [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W] {π : Representation B K.toSubgroup V} [Ring 𝒜] [Algebra Λ 𝒜] [Group 𝒬]

theorem section_of_finite [IsCNL B] [Module.Finite B V] (f : V →ₗ[B] W) (o : Surjective f) :
    ∃ s : W → V, (∀ y, f (s y) = y) ∧ ∀ n x y, x - y ∈ Model.fil B W n → s x - s y ∈ Model.fil B V n := by
  have e (n) : (Model.fil B V n).map f = Model.fil B W n := by rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 o]
  have this (n) (y : W ⧸ Model.fil B W (n + 1)) : ∃ x ∈ Model.fil B V n, ∀ z ∈ Model.fil B W n, Submodule.mkQ _ z = y → z - f x ∈ Model.fil B W (n + 1) := by
    by_cases h : ∃ z ∈ Model.fil B W n, Submodule.mkQ _ z = y
    · obtain ⟨z, h, rfl⟩ := h
      obtain ⟨x, m, rfl⟩ := (e n).ge h
      exact ⟨x, m, fun _ _ => (Submodule.Quotient.eq _).1⟩
    · exact ⟨0, zero_mem _, fun z a b => (h ⟨z, a, b⟩).elim⟩
  choose d m hd using this
  obtain ⟨a, a0, a1⟩ : ∃ a : W → ℕ → V, (∀ y, a y 0 = 0) ∧ ∀ y n, a y (n + 1) = a y n + d n (Submodule.mkQ _ (y - f (a y n))) :=
    ⟨fun y n => n.rec 0 fun n x => x + d n (Submodule.mkQ _ (y - f x)), fun _ => rfl, fun _ _ => rfl⟩
  choose s hs using fun y => Model.fil_complete (A := B) (a y) fun k n l => by
    induction n, l using Nat.le_induction with
    | base => simp
    | succ n l ih => rw [a1, ← sub_sub]; exact sub_mem ih (Model.fil_anti l (m _ _))
  have := Module.Finite.of_surjective f o
  refine ⟨s, fun y => (sub_eq_zero.1 (IsCont.krull (A := B) Module.Finite.fg_top fun n => ?_)).symm, fun n x y h => ?_⟩
  · suffices y - f (a y n) ∈ Model.fil B W n by simpa using add_mem this ((e n).le ⟨_, hs y n, rfl⟩)
    induction n with
    | zero => simp [Model.fil]
    | succ n ih => rw [a1, map_add, ← sub_sub]; exact hd _ _ _ ih rfl
  · suffices a x n = a y n by simpa [this] using sub_mem (hs y n) (hs x n)
    induction n with
    | zero => simp [a0]
    | succ n ih =>
      rw [a1, a1, ih (Model.fil_anti n.le_succ h), map_sub, map_sub, show Submodule.mkQ _ x = Submodule.mkQ _ y from (Submodule.Quotient.eq _).2 h]

theorem exists_section [IsCNL B] {T : Type} [TopologicalSpace T] {h : T → W} (c : IsCont B h) (f : V →ₗ[B] W) (o : Surjective f) :
    ∃ s : W → V, (∀ y, f (s y) = y) ∧ IsCont B fun t => s (h t) := by
  classical
  obtain ⟨N, fg, m, -⟩ := id c
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨n, g, og⟩ := Module.Finite.exists_fin' B N
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f (N.subtype ∘ₗ g) o
  obtain ⟨s, e, k⟩ := section_of_finite g og
  refine ⟨fun y => if h : y ∈ N then l (s ⟨y, h⟩) else surjInv o y, fun y => ?_, ?_⟩
  · dsimp only; split_ifs
    exacts [(LinearMap.congr_fun hl _).trans (congrArg Subtype.val (e _)), surjInv_eq o y]
  simp only [m, dite_true]
  exact .map (isCont_iff_of_finite.2 fun n t =>
    ((IsCont.of_injective (h := fun t => (⟨h t, m t⟩ : N)) N.subtype N.injective_subtype c).eventually_mem_top n t).mono fun _ => k n _ _) l

theorem exists_hom (st : IsStable K S) (solv : ∀ c t x y, IsLocallyTrivialisedCocycle S v Z π c t x y → ∃ u m, Solves S v Z π 1 c t u m) (e : V →+ 𝒜) (inj : Injective e) (sq : ∀ a b, e a * e b = 0)
    (ce : ∀ (T : Type) [TopologicalSpace T] (h : T → V), IsCont B h ↔ IsCont Λ fun t => e (h t))
    (q : 𝒜ˣ →* 𝒬) (ker : ∀ x, q x = 1 ↔ ∃ m, x.1 = 1 + e m) (r : K.toSubgroup → 𝒜ˣ) (cr : IsCont Λ fun g => (r g).1)
    (mul : ∀ a b, q (r a * r b) = q (r (a * b))) (unr : ∀ a, ∀ j ∈ inertiaOff K.toSubgroup S, r (a * j) = r a)
    (act : ∀ g m, r g * e m = e (π g m) * r g) (L : ∀ i ∈ Z, LG K (v i) →* 𝒜ˣ) (cL : ∀ i h, IsCont Λ fun g => (L i h g).1)
    (qL : ∀ i h g, q (L i h g) = q (r (incl _ g)))
    (deep : ∀ i ∉ Z, ∃ (τ φ : K.toSubgroup) (x y : 𝒜ˣ), Marked.IsDeep ⟨v i, τ, φ⟩ K ∧ τ * φ = φ * τ ∧ x * y = y * x ∧ q x = q (r τ) ∧ q y = q (r φ)) :
    ∃ s : K.toSubgroup →* 𝒜ˣ, (IsCont Λ fun g => (s g).1) ∧ (∀ j ∈ inertiaOff K.toSubgroup S, s j = 1) ∧ (∀ g, q (s g) = q (r g)) ∧
      ∀ i h, ∃ x, q x = 1 ∧ ∀ g, s (incl _ g) * x = x * L i h g := by
  classical
  obtain ⟨X, vX⟩ : ∃ X : V → 𝒜ˣ, ∀ m, (X m).1 = 1 - e m :=
    ⟨fun m => ⟨1 - e m, 1 + e m, by simp [mul_add, sub_mul, sq], by simp [add_mul, mul_sub, sq]⟩, fun _ => rfl⟩
  have qX (m) : q (X m) = 1 := (ker _).2 ⟨-m, by simp [vX, sub_eq_add_neg]⟩
  have add (a b) : X a * X b = X (a + b) := Units.ext (by simp [vX, mul_sub, sub_mul, sq, sub_sub])
  have rX (g m) : r g * X m = X (π g m) * r g := Units.ext (by simp [vX, mul_sub, sub_mul, act])
  have iX {a b x} (h : X a * x = X b * x) : a = b := inj (by simpa [vX] using congrArg Units.val (mul_right_cancel h))
  have (x y) (h : q x = q y) : ∃ m, x = X m * y := by
    obtain ⟨m, h⟩ := (ker (x * y⁻¹)).1 (by simp [h])
    exact ⟨-m, mul_inv_eq_iff_eq_mul.1 (Units.ext (h.trans (by simp [vX])))⟩
  choose! lg hl using this
  have cont (T : Type) [TopologicalSpace T] (x : T → 𝒜ˣ) (g : T → K.toSubgroup) (cx : IsCont Λ fun t => (x t).1) (cg : Continuous g)
      (h : ∀ t, q (x t) = q (r (g t))) : IsCont B fun t => lg (x t) (r (g t)) := by
    refine (ce _ _).2 ((((cr.comp cg).sub cx).mul (cr.comp (f := fun t => (g t)⁻¹) cg.inv)).congr fun t => ?_)
    obtain ⟨m, hm⟩ := (ker _).1 ((mul (g t) (g t)⁻¹).trans (by simpa using mul 1 1))
    conv_lhs => rw [hl _ _ (h t)]
    rw [Units.val_mul] at hm ⊢
    rw [vX, one_sub_mul, sub_sub_cancel, mul_assoc, hm, mul_add, sq, add_zero, mul_one]
  let c (a b) := lg (r a * r b) (r (a * b))
  have key (a b x y) : X x * r a * (X y * r b) = X (x + π a y + c a b) * r (a * b) := by
    rw [← add, ← add, mul_assoc _ (X (c a b)), ← hl _ _ (mul a b), mul_assoc, ← mul_assoc (r a), rX]; simp only [mul_assoc]
  let t (i g) := if h : i ∈ Z then lg (L i h (LocalPair.toLoc _ g)) (r g) else 0
  have ht (i h g) : L i h g = X (t i (incl _ g)) * r (incl _ g) := by simpa only [t, dif_pos h, LocalPair.toLoc_incl] using hl _ _ (qL i h g)
  choose! τ φ x y dp cm xy qx qy using deep
  obtain ⟨u, m, s⟩ := solv c (fun i g => -t i g) (fun i => -lg (y i) (r (φ i))) (fun i => lg (x i) (r (τ i))) <| by
    refine ⟨cont _ _ _ ((cr.comp continuous_fst).mul (cr.comp continuous_snd)) continuous_mul fun _ => mul _ _, fun a b d => ?_, fun a b j h => ?_,
      fun i => .neg ?_, fun i => (em (i ∈ Z)).imp (fun h a b ha hb => ?_) fun h => ⟨h, _, _, dp i h, ?_⟩⟩
    · have := mul_assoc (X 0 * r a) (X 0 * r b) (X 0 * r d)
      rw [key, key, key, key, mul_assoc a] at this
      simpa [add_comm] using iX this
    · have : b⁻¹ * j * b⁻¹⁻¹ ∈ inertiaOff K.toSubgroup S :=
        let ⟨w, n, m⟩ := h; ⟨b⁻¹.1 • w, mt (st.smul_mem_iff b⁻¹.2).1 n, Place.conj_mem_I_smul.2 m⟩
      simp only [c, ← mul_assoc a b j, unr _ j h, show a * j * b = a * b * (b⁻¹ * j * b⁻¹⁻¹) by group, unr _ _ this, and_self]
    · by_cases h : i ∈ Z
      · simpa only [t, dif_pos h, LocalPair.toLoc_incl] using cont _ _ (incl (v i)) (cL i h) (continuous_inclusion (inf_le_right : (v i).D ⊓ K.toSubgroup ≤ _)) (qL i h)
      · simpa only [t, dif_neg h] using IsCont.const 0
    · obtain ⟨a, rfl⟩ := LocalPair.exists_incl ha
      obtain ⟨b, rfl⟩ := LocalPair.exists_incl hb
      have := map_mul (L i h) a b
      rw [ht, ht, ht, key, map_mul] at this
      rw [iX this, map_neg]; abel
    · have := xy i h
      rw [hl _ _ (qx i h), hl _ _ (qy i h), key, key, cm i h] at this
      rw [map_neg]; linear_combination (norm := abel) iX this
  let f : K.toSubgroup →* 𝒜ˣ := .mk' (fun g => X (-u g) * r g) fun a b => by
    rw [key, ← one_smul B (c a b), s.rel, map_neg]; congr 2; abel
  have ef (g) : f g = X (-u g) * r g := rfl
  refine ⟨f, ?_, fun j h => ?_, fun g => by simp [ef, qX], fun i h => ⟨X (-m i), qX _, fun g => ?_⟩⟩
  · simpa only [ef, Units.val_mul, vX] using ((IsCont.const 1).sub ((ce _ _).1 s.cont.neg)).mul cr
  · rw [← one_mul j, ef, s.unr 1 j h, unr 1 j h, ← ef, map_one]
  · have := s.loc i h (incl _ g) g.2.1
    rw [one_smul] at this
    rw [ef, ht, mul_assoc, rX, ← mul_assoc, ← mul_assoc, add, add, map_neg]; congr 2
    linear_combination (norm := abel) this

end ArtinAllFields.EF.Sha
