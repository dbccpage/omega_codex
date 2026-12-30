import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.CapelliTrace
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Main
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwist
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasimirStatements
import Gln.Functoriality.Statements.AutomorphicRepresentations.CapelliCasimir
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.UnitaryReduction
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.AutomorphicForms.Growth.CasimirEstimates
import Gln.Functoriality.Statements.AutomorphicRepresentations.StableModules
import Gln.Functoriality.Statements.AutomorphicRepresentations.LocalComponentSatake
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.Exponents
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.StrongMultiplicityOne
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.Uniqueness
import Gln.Functoriality.Statements.ArchimedeanParameters.Uniqueness
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.ScalarSubquotient
open Submodule
variable {M : Type} [AddCommGroup M] [Module ℂ M] {O : Set (M → M)} {W V W' V' W'' V'' : Submodule ℂ M}
def Stab (O : Set (M → M)) (U : Submodule ℂ M) : Prop := ∀ φ ∈ U, ∀ A ∈ O, A φ ∈ U
def IsIrreducibleSubquotient (O : Set (M → M)) (W V : Submodule ℂ M) : Prop :=
  Stab O W ∧ Stab O V ∧ W < V ∧ ∀ U, Stab O U → W ≤ U → U ≤ V → U = W ∨ U = V
def Isom (O : Set (M → M)) (V₀ V₁ W V : Submodule ℂ M) : Prop := ∃ T : M →ₗ[ℂ] M, V₁.map T ⊔ W = V ∧
  ∀ f ∈ V₁, (T f ∈ W ↔ f ∈ V₀) ∧ ∀ A ∈ O, T (A f) - A (T f) ∈ W
def Line (O : Set (M → M)) (V : Submodule ℂ M) : Prop := ∀ A ∈ O, (∀ φ ∈ V, ∀ ψ ∈ V, A (φ + ψ) = A φ + A ψ) ∧
  ∀ (c : ℂ) φ, A (c • φ) = c • A φ
def IsSubquotientReduction (O : Set (M → M)) (W V W' V' : Submodule ℂ M) : Prop := IsIrreducibleSubquotient O W' V' ∧ V' ≤ V ∧ Isom O W V W' V'
theorem Line.mono (h : Line O V) (l : V' ≤ V) : Line O V' := fun A a =>
  ⟨fun φ p ψ q => (h A a).1 φ (l p) ψ (l q), (h A a).2⟩
theorem isSubquotientReduction_refl (I : IsIrreducibleSubquotient O W V) : IsSubquotientReduction O W V W V :=
  ⟨I, le_rfl, LinearMap.id, by rw [map_id]; exact sup_eq_left.2 I.2.2.1.le, fun f _ => ⟨Iff.rfl, fun A _ => by simp⟩⟩
theorem IsSubquotientReduction.trans (a : IsSubquotientReduction O W V W' V') (b : IsSubquotientReduction O W' V' W'' V'') : IsSubquotientReduction O W V W'' V'' := by
  obtain ⟨I, l, T, e, h⟩ := a
  obtain ⟨I', l', T', e', h'⟩ := b
  have m : ∀ f ∈ V, T f ∈ V' := fun f p => e ▸ mem_sup_left (mem_map_of_mem p)
  have w : ∀ f ∈ W', T' f ∈ W'' := fun f p => (h' f (I.2.2.1.le p)).1.2 p
  refine ⟨I', l'.trans l, T' ∘ₗ T, ?_, fun f p => ⟨(h' _ (m f p)).1.trans (h f p).1, fun A a => ?_⟩⟩
  · rw [← e', ← e, Submodule.map_sup, map_comp, sup_assoc, sup_eq_right.2 (map_le_iff_le_comap.2 w : W'.map T' ≤ W'')]
  · have := W''.add_mem (w _ ((h f p).2 A a)) ((h' _ (m f p)).2 A a)
    rwa [map_sub, sub_add_sub_cancel] at this
theorem stab_sup (L : Line O V) (a : Stab O W') (b : Stab O W'') (l : W' ≤ V) (l' : W'' ≤ V) : Stab O (W' ⊔ W'') := by
  intro φ p A h
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.1 p
  rw [(L A h).1 x (l hx) y (l' hy)]
  exact add_mem_sup (a x hx A h) (b y hy A h)
theorem ex_lift (Q W : Submodule ℂ M) : ∃ T : M →ₗ[ℂ] M, (∀ f, T f ∈ Q) ∧ ∀ f ∈ Q ⊔ W, T f - f ∈ W := by
  let p := W.mkQ ∘ₗ Q.subtype
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective p.rangeRestrict (LinearMap.range_rangeRestrict p)
  obtain ⟨s', hs'⟩ := LinearMap.exists_extend s
  refine ⟨Q.subtype ∘ₗ s' ∘ₗ W.mkQ, fun f => (s' _).2, fun f hf => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.1 hf
  have e : W.mkQ (x + y) = p ⟨x, hx⟩ := by
    rw [map_add, mkQ_apply W y, (Quotient.mk_eq_zero W).2 hy, add_zero]; rfl
  have a := LinearMap.congr_fun hs' ⟨_, LinearMap.mem_range_self p ⟨x, hx⟩⟩
  have b := congrArg Subtype.val (LinearMap.congr_fun hs ⟨_, LinearMap.mem_range_self p ⟨x, hx⟩⟩)
  rw [← Submodule.Quotient.eq, ← mkQ_apply, ← mkQ_apply, e]
  show p (s' (W.mkQ (x + y))) = _
  rw [e]; exact (congrArg p a).trans b
theorem isSubquotientReduction_sub (I : IsIrreducibleSubquotient O W V) (L : Line O V) {Q} (s : Stab O Q) (l : Q ≤ V) (n : ¬Q ≤ W) : IsSubquotientReduction O W V (W ⊓ Q) Q := by
  have wl := I.2.2.1.le
  have e : Q ⊔ W = V := (I.2.2.2 _ (stab_sup L s I.1 l wl) le_sup_right (sup_le l wl)).resolve_left
    fun e => n (e ▸ le_sup_left)
  refine ⟨⟨fun φ p A a => ⟨I.1 φ p.1 A a, s φ p.2 A a⟩, s, inf_lt_right.2 n, fun U u a b => ?_⟩, l, ?_⟩
  · rcases I.2.2.2 _ (stab_sup L u I.1 (b.trans l) wl) le_sup_right (sup_le (b.trans l) wl) with z | z
    · exact .inl (le_antisymm (le_inf (z ▸ le_sup_left) b) a)
    · refine .inr ?_
      have := sup_inf_assoc_of_le W b
      rw [z, inf_eq_right.2 l, sup_eq_left.2 a] at this
      exact this.symm
  obtain ⟨T, t, t'⟩ := ex_lift Q W
  rw [e] at t'
  refine ⟨T, le_antisymm (sup_le (by rintro _ ⟨f, -, rfl⟩; exact t f) inf_le_right) fun q hq => ?_, fun f p => ⟨?_, fun A a => ?_⟩⟩
  · have : q = T q + -(T q - q) := by abel
    rw [this]
    exact add_mem_sup (mem_map_of_mem (l hq)) (neg_mem ⟨t' q (l hq), Q.sub_mem (t q) hq⟩)
  · constructor
    · intro h
      simpa using W.sub_mem h.1 (t' f p)
    · intro h
      exact ⟨by simpa using W.add_mem (t' f p) h, t f⟩
  · refine ⟨?_, Q.sub_mem (t _) (s _ (t f) A a)⟩
    have x := (L A a).1 _ (wl (t' f p)) f p
    rw [sub_add_cancel] at x
    have := W.sub_mem (t' _ (I.2.1 f p A a)) (I.1 _ (t' f p) A a)
    rw [sub_sub, add_comm, ← x] at this
    exact this
theorem isSubquotientReduction_img (I : IsIrreducibleSubquotient O W V) (T : M →ₗ[ℂ] M) (m : ∀ φ ∈ V, T φ ∈ V) (c : ∀ A ∈ O, ∀ φ ∈ V, T (A φ) = A (T φ))
    (k : V ⊓ LinearMap.ker T ≤ W) : IsSubquotientReduction O W V (W.map T) (V.map T) := by
  have wl := I.2.2.1.le
  have i : ∀ f ∈ V, T f ∈ W.map T ↔ f ∈ W := fun f p => ⟨fun ⟨x, hx, e⟩ => by
    simpa using W.add_mem (k ⟨V.sub_mem p (wl hx), by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, e, sub_self]⟩) hx,
    mem_map_of_mem⟩
  have st : ∀ U ≤ V, Stab O U → Stab O (U.map T) := by
    rintro U l u _ ⟨x, hx, rfl⟩ A a
    rw [← c A a x (l hx)]; exact mem_map_of_mem (u x hx A a)
  refine ⟨⟨st W wl I.1, st V le_rfl I.2.1, lt_of_le_not_ge (map_mono wl) fun h => I.2.2.1.not_ge fun f p =>
    (i f p).1 (h (mem_map_of_mem p)), fun U u a b => ?_⟩, map_le_iff_le_comap.2 m, T, sup_eq_left.2 (map_mono wl),
    fun f p => ⟨i f p, fun A a => by rw [c A a f p, sub_self]; exact zero_mem _⟩⟩
  rcases I.2.2.2 (V ⊓ U.comap T) (fun φ p A h => ⟨I.2.1 φ p.1 A h, by
    show T (A φ) ∈ U
    rw [c A h φ p.1]; exact u _ p.2 A h⟩) (le_inf wl (map_le_iff_le_comap.1 a)) inf_le_left with z | z
  · refine .inl (le_antisymm (fun x hx => ?_) a)
    obtain ⟨y, hy, rfl⟩ := b hx
    exact mem_map_of_mem (z ▸ ⟨hy, hx⟩)
  · exact .inr (le_antisymm b (map_le_iff_le_comap.2 (z ▸ inf_le_right)))
structure Comm (O : Set (M → M)) (Z : Set (Module.End ℂ M)) : Prop where
  cO : ∀ z ∈ Z, ∀ A ∈ O, ∀ φ, z (A φ) = A (z φ)
  cZ : ∀ z ∈ Z, ∀ y ∈ Z, ∀ φ, z (y φ) = y (z φ)
def Pres (Z : Set (Module.End ℂ M)) (V : Submodule ℂ M) : Prop := ∀ z ∈ Z, ∀ φ ∈ V, z φ ∈ V
def ActsLocallyFinitely (Z : Set (Module.End ℂ M)) (V : Submodule ℂ M) : Prop :=
  ∀ φ ∈ V, ∃ F : Submodule ℂ M, FiniteDimensional ℂ F ∧ φ ∈ F ∧ Pres Z F
variable {Z : Set (Module.End ℂ M)}
theorem span_comm (C : Comm O (Z)) (L : Line O V) (P : Pres Z V) {B} (b : B ∈ span ℂ (insert 1 Z)) :
    (∀ φ ∈ V, B φ ∈ V) ∧ (∀ A ∈ O, ∀ φ ∈ V, B (A φ) = A (B φ)) ∧ ∀ y ∈ Z, ∀ φ, B (y φ) = y (B φ) := by
  induction b using span_induction with
  | mem x h =>
    rcases h with rfl | h
    · exact ⟨fun _ h => h, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    · exact ⟨P x h, fun A a φ _ => C.cO x h A a φ, C.cZ x h⟩
  | zero => exact ⟨fun _ _ => zero_mem _, fun A a φ _ => by simpa using ((L A a).2 0 0).symm, fun _ _ _ => by simp⟩
  | add x y _ _ p q =>
    refine ⟨fun φ h => V.add_mem (p.1 φ h) (q.1 φ h), fun A a φ h => ?_, fun z h φ => ?_⟩
    · rw [LinearMap.add_apply, LinearMap.add_apply, (L A a).1 _ (p.1 φ h) _ (q.1 φ h), p.2.1 A a φ h, q.2.1 A a φ h]
    · rw [LinearMap.add_apply, LinearMap.add_apply, map_add, p.2.2 z h, q.2.2 z h]
  | smul c x _ p =>
    refine ⟨fun φ h => V.smul_mem c (p.1 φ h), fun A a φ h => ?_, fun z h φ => ?_⟩
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, (L A a).2, p.2.1 A a φ h]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, p.2.2 z h]
theorem isSubquotientReduction_ker (C : Comm O Z) (I : IsIrreducibleSubquotient O W V) (L : Line O V) (P : Pres Z V) (S : Set (Module.End ℂ M))
    (s : S ⊆ span ℂ (insert 1 Z)) {φ} (p : φ ∈ V) (n : φ ∉ W) (k : ∀ B ∈ S, B φ = 0) :
    ∃ W' V', IsSubquotientReduction O W V W' V' ∧ Pres Z V' ∧ ∀ B ∈ S, ∀ ψ ∈ V', B ψ = 0 := by
  let Q := V ⊓ ⨅ B ∈ S, LinearMap.ker B
  have m : ∀ ψ, ψ ∈ Q ↔ ψ ∈ V ∧ ∀ B ∈ S, B ψ = 0 := fun ψ => by simp [Q]
  refine ⟨_, Q, isSubquotientReduction_sub I L (fun ψ h A a => ?_) inf_le_left fun h => n (h ((m φ).2 ⟨p, k⟩)), fun z a ψ h => ?_,
    fun B b ψ h => ((m ψ).1 h).2 B b⟩
  all_goals obtain ⟨x, y⟩ := (m ψ).1 h
  · refine (m _).2 ⟨I.2.1 ψ x A a, fun B b => ?_⟩
    rw [(span_comm C L P (s b)).2.1 A a ψ x, y B b]
    simpa using (L A a).2 0 0
  · exact (m _).2 ⟨P z a ψ x, fun B b => by rw [(span_comm C L P (s b)).2.2 z a, y B b, map_zero]⟩
theorem one_step (C : Comm O Z) {z} (hz : z ∈ Z) (d : ℕ) : ∀ W V F : Submodule ℂ M, IsIrreducibleSubquotient O W V → Line O V → Pres Z V →
    FiniteDimensional ℂ F → Module.finrank ℂ F = d → F ≤ V → ¬F ≤ W → (∀ φ ∈ F, z φ ∈ F) →
    ∃ W' V', IsSubquotientReduction O W V W' V' ∧ Pres Z V' ∧ ∃ c : ℂ, ∀ ψ ∈ V', z ψ = c • ψ := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro W V F I L P fd e l n st
  obtain ⟨x, hx, x0, c, hc⟩ := Cen.eig_fin z F (fun e => n (e ▸ bot_le)) st
  let T : Module.End ℂ M := z - c • 1
  have t : ∀ φ, T φ = z φ - c • φ := fun _ => rfl
  have ts : T ∈ span ℂ (insert 1 Z) := sub_mem (subset_span (.inr hz)) (smul_mem _ _ (subset_span (.inl rfl)))
  by_cases k : V ⊓ LinearMap.ker T ≤ W
  · obtain ⟨a, b, b'⟩ := span_comm C L P ts
    have R := isSubquotientReduction_img I T a b k
    have pm : ∀ y ∈ Z, ∀ U : Submodule ℂ M, (∀ φ ∈ U, y φ ∈ U) → ∀ φ ∈ U.map T, y φ ∈ U.map T := by
      rintro y hy U u _ ⟨φ, h, rfl⟩
      rw [← b' y hy]; exact mem_map_of_mem (u φ h)
    have lt : Module.finrank ℂ (F.map T) < d := by
      have r := LinearMap.finrank_range_add_finrank_ker (T.domRestrict F)
      rw [LinearMap.range_domRestrict, e] at r
      have : Nontrivial (LinearMap.ker (T.domRestrict F)) := nontrivial_iff_ne_bot.2 fun h => x0 (by
        have : (⟨x, hx⟩ : F) ∈ LinearMap.ker (T.domRestrict F) := by
          show T x = 0
          rw [t, hc, sub_self]
        rw [h] at this; exact congrArg Subtype.val this)
      have := Module.finrank_pos (R := ℂ) (M := LinearMap.ker (T.domRestrict F))
      omega
    obtain ⟨W', V', r, q⟩ := ih _ lt (W.map T) (V.map T) (F.map T) R.1 (L.mono R.2.1) (fun y hy => pm y hy V (P y hy))
      inferInstance rfl (map_mono l) (fun h => n fun f hf => by
        obtain ⟨w, hw, e⟩ := h (mem_map_of_mem hf)
        simpa using W.add_mem (k ⟨V.sub_mem (l hf) (I.2.2.1.le hw), by
          rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, e, sub_self]⟩) hw) (pm z hz F st)
    exact ⟨W', V', R.trans r, q⟩
  · obtain ⟨φ, p, q⟩ := SetLike.not_le_iff_exists.1 k
    obtain ⟨W', V', r, a, b⟩ := isSubquotientReduction_ker C I L P {T} (Set.singleton_subset_iff.2 ts) p.1 q (by rintro _ rfl; exact p.2)
    exact ⟨W', V', r, a, c, fun ψ h => sub_eq_zero.1 (b T rfl ψ h)⟩
theorem all_fin {ι : Type} (B : Submodule ℂ M → Submodule ℂ M → Prop) (Q : ι → Submodule ℂ M → Prop)
    (her : ∀ i V V', V' ≤ V → Q i V → Q i V') (s : Set ι) (f : s.Finite)
    (st : ∀ i ∈ s, ∀ W V, IsIrreducibleSubquotient O W V → B W V → ∃ W' V', IsSubquotientReduction O W V W' V' ∧ B W' V' ∧ Q i V') (I : IsIrreducibleSubquotient O W V) (b : B W V) :
    ∃ W' V', IsSubquotientReduction O W V W' V' ∧ B W' V' ∧ ∀ i ∈ s, Q i V' := by
  induction s, f using Set.Finite.induction_on with
  | empty => exact ⟨W, V, isSubquotientReduction_refl I, b, fun _ h => h.elim⟩
  | insert _ _ ih =>
    obtain ⟨W₁, V₁, r, p, q⟩ := ih fun i h => st i (.inr h)
    obtain ⟨W₂, V₂, r', p', q'⟩ := st _ (.inl rfl) W₁ V₁ r.1 p
    refine ⟨W₂, V₂, r.trans r', p', ?_⟩
    rintro i (rfl | h)
    exacts [q', her i _ _ r'.2.1 (q i h)]
theorem family (C : Comm O Z) (I : IsIrreducibleSubquotient O W V) (L : Line O V) (P : Pres Z V) (lf : ActsLocallyFinitely Z V) :
    ∃ W' V', IsSubquotientReduction O W V W' V' ∧ ∀ z ∈ Z, ∃ c : ℂ, ∀ ψ ∈ V', z ψ = c • ψ := by
  obtain ⟨φ, p, n⟩ := SetLike.exists_of_lt I.2.2.1
  obtain ⟨F, fd, hF, st⟩ := lf φ p
  let r : Module.End ℂ M →ₗ[ℂ] (F →ₗ[ℂ] M) := LinearMap.lcomp ℂ M F.subtype
  have fin : (span ℂ (r '' Z)).FG := by
    have : span ℂ (r '' Z) ≤ LinearMap.range (LinearMap.compRight ℂ F.subtype : (F →ₗ[ℂ] F) →ₗ[ℂ] (F →ₗ[ℂ] M)) :=
      span_le.2 (by rintro _ ⟨z, h, rfl⟩; exact ⟨z.restrict (st z h), rfl⟩)
    exact (fg_iff_finiteDimensional _).2 (finiteDimensional_of_le this)
  obtain ⟨s, hs, e⟩ := (fg_span_iff_fg_span_finset_subset _).1 fin
  obtain ⟨t, tz, tf, ht⟩ := Set.Finite.exists_subset_finite_image_eq s.finite_toSet hs
  obtain ⟨W₁, V₁, r₁, P₁, k⟩ := isSubquotientReduction_ker C I L P {B | B ∈ span ℂ (insert 1 Z) ∧ r B = 0} (fun _ h => h.1) p n
    fun B h => LinearMap.congr_fun h.2 ⟨φ, hF⟩
  obtain ⟨W₂, V₂, r₂, -, q⟩ := all_fin (O := O) (fun _ V' => V' ≤ V ∧ Pres Z V') (fun z V => ∃ c : ℂ, ∀ ψ ∈ V, z ψ = c • ψ)
    (fun z V V' l ⟨c, h⟩ => ⟨c, fun ψ a => h ψ (l a)⟩) t tf (fun z hz W' V' I' b => by
      obtain ⟨x, a, a'⟩ := SetLike.exists_of_lt I'.2.2.1
      obtain ⟨G, fg, hG, sg⟩ := lf x (b.1 a)
      have : FiniteDimensional ℂ (G ⊓ V' : Submodule ℂ M) := finiteDimensional_of_le inf_le_left
      obtain ⟨W'', V'', u, v, w⟩ := one_step C (tz hz) _ W' V' (G ⊓ V') I' (L.mono b.1) b.2 this rfl inf_le_right
        (fun h => a' (h ⟨hG, a⟩)) fun y h => ⟨sg z (tz hz) y h.1, b.2 z (tz hz) y h.2⟩
      exact ⟨W'', V'', u, ⟨u.2.1.trans b.1, v⟩, w⟩) r₁.1 ⟨r₁.2.1, P₁⟩
  refine ⟨W₂, V₂, r₁.trans r₂, fun z hz => ?_⟩
  have : r z ∈ (span ℂ t).map r := by
    rw [map_span, ht, ← e]; exact subset_span ⟨z, hz, rfl⟩
  obtain ⟨B, hB, eB⟩ := this
  have sc : ∀ B ∈ span ℂ t, ∃ c : ℂ, ∀ ψ ∈ V₂, B ψ = c • ψ := fun B h => by
    induction h using span_induction with
    | mem x h => exact q x h
    | zero => exact ⟨0, fun _ _ => by simp⟩
    | add x y _ _ p q =>
      obtain ⟨c, p⟩ := p; obtain ⟨d, q⟩ := q
      exact ⟨c + d, fun ψ h => by rw [LinearMap.add_apply, p ψ h, q ψ h, add_smul]⟩
    | smul a x _ p =>
      obtain ⟨c, p⟩ := p
      exact ⟨a * c, fun ψ h => by rw [LinearMap.smul_apply, p ψ h, mul_smul]⟩
  obtain ⟨c, hc⟩ := sc B hB
  refine ⟨c, fun ψ h => ?_⟩
  have := k (z - B) ⟨sub_mem (subset_span (.inr hz)) (span_mono (tz.trans (Set.subset_insert _ _)) hB), by
    rw [map_sub, eB, sub_self]⟩ ψ (r₂.2.1 h)
  rw [← hc ψ h]; exact sub_eq_zero.1 this
end AutomorphicRepComparison.ScalarSubquotient
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.ScalarSubquotient
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (hasDerivAt_lD_of_smoothG expG_add expG_zero expG_val mem_unitaryMaximalCompact lD)
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt cj)
open RamanujanSelberg.CapelliOperatorCalculus (dd)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open Cen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {W V W' V' : Submodule ℂ (Fa K n)}
def Ops (K : Type) [Field K] [NumberField K] (n : ℕ) : Set (Fa K n → Fa K n) :=
  {A | (∃ w X, A = lieDerivativeAlong (jR w) X) ∨ (∃ w X, A = lieDerivativeAlong (jC w) X) ∨ (∃ w X, A = lieDerivativeAlong ((jC w).comp (cj n)) X) ∨
    (∃ k ∈ ArchimedeanMaximalCompactGL K n, A = rt ((k, 1) : GK K n)) ∨ ∃ h, A = rt ((1, h) : GK K n)}
theorem ops_iff (P : (Fa K n → Fa K n) → Prop) : (∀ A ∈ Ops K n, P A) ↔ (AtI fun _ _ j => ∀ X, P (lieDerivativeAlong j X)) ∧
    (∀ k ∈ ArchimedeanMaximalCompactGL K n, P (rt ((k, 1) : GK K n))) ∧ ∀ h, P (rt ((1, h) : GK K n)) := by
  constructor
  · intro h
    exact ⟨⟨fun w X => h _ (.inl ⟨w, X, rfl⟩), fun w => ⟨fun X => h _ (.inr (.inl ⟨w, X, rfl⟩)),
      fun X => h _ (.inr (.inr (.inl ⟨w, X, rfl⟩)))⟩⟩, fun k a => h _ (.inr (.inr (.inr (.inl ⟨k, a, rfl⟩)))),
      fun x => h _ (.inr (.inr (.inr (.inr ⟨x, rfl⟩))))⟩
  · rintro ⟨⟨a, b⟩, c, d⟩ _ (⟨w, X, rfl⟩ | ⟨w, X, rfl⟩ | ⟨w, X, rfl⟩ | ⟨k, h, rfl⟩ | ⟨h, rfl⟩)
    exacts [a w X, (b w).1 X, (b w).2 X, c k h, d h]
theorem isAdelicLieCompactSubmodule_iff_stable : IsAdelicLieCompactSubmodule V ↔ Stab (Ops K n) V := forall₂_congr fun φ _ => (ops_iff fun A => A φ ∈ V).symm
theorem irr_iff : IsIrreducibleAdelicSubquotient W V ↔ IsIrreducibleSubquotient (Ops K n) W V := by simp only [IsIrreducibleAdelicSubquotient, IsIrreducibleSubquotient, isAdelicLieCompactSubmodule_iff_stable]
theorem iso_iff {V₀ V₁ : Submodule ℂ (Fa K n)} : IsAdelicSubquotientIso V₀ V₁ W V ↔ Isom (Ops K n) V₀ V₁ W V :=
  exists_congr fun T => and_congr_right' (forall₂_congr fun f _ => and_congr_right'
    (ops_iff fun A => T (A f) - A (T f) ∈ W).symm)
theorem line_ops (F : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) : Line (Ops K n) V := by
  refine (ops_iff fun A => (∀ φ ∈ V, ∀ ψ ∈ V, A (φ + ψ) = A φ + A ψ) ∧ ∀ (c : ℂ) φ, A (c • φ) = c • A φ).2
    ⟨⟨fun w X => ⟨fun φ a ψ b => lie_add (smoothAt_jR (F φ a) w) (smoothAt_jR (F ψ b) w) X, lie_smul _ X⟩,
    fun w => ⟨fun X => ⟨fun φ a ψ b => lie_add (smoothAt_jC (F φ a) w) (smoothAt_jC (F ψ b) w) X, lie_smul _ X⟩,
      fun X => ⟨fun φ a ψ b => ?_, lie_smul _ X⟩⟩⟩, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩,
      fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩⟩
  have e : ∀ φ : Fa K n, lieDerivativeAlong ((jC w).comp (cj n)) X φ = lieDerivativeAlong (jC w) (X.map (starRingEnd ℂ)) φ := fun φ => funext fun g => by
    simp only [lieDerivativeAlong, MonoidHom.comp_apply, DeterminantTwist₂.conj_expG]
  rw [e, e, e, lie_add (smoothAt_jC (F φ a) w) (smoothAt_jC (F ψ b) w)]
theorem comm_ops {S : Set (GK K n)} (h : ∀ x ∈ S, IsCentralElement x) : Comm (Ops K n) (rtL '' S) := by
  constructor
  · rintro _ ⟨x, a, rfl⟩
    refine (ops_iff fun A => ∀ φ, rtL x (A φ) = A (rtL x φ)).2 ⟨⟨fun w X φ => rt_lieD_of_isCentralElement _ X (h x a) φ, fun w =>
      ⟨fun X φ => rt_lieD_of_isCentralElement _ X (h x a) φ, fun X φ => rt_lieD_of_isCentralElement _ X (h x a) φ⟩⟩, fun k _ φ => rt_comm_of_isCentralElement (h x a) _ φ,
      fun k φ => rt_comm_of_isCentralElement (h x a) _ φ⟩
  · rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩ φ
    exact rt_comm_of_isCentralElement (h x a) y φ
theorem exists_reduction_central_scalar {S : Set (GK K n)} (h : ∀ x ∈ S, IsCentralElement x) (I : IsIrreducibleSubquotient (Ops K n) W V) (F : ∀ φ ∈ V, RankinSelbergTheory.Sm φ)
    (P : ∀ x ∈ S, ∀ φ ∈ V, rt x φ ∈ V)
    (lf : ∀ φ ∈ V, ∃ U : Submodule ℂ (Fa K n), FiniteDimensional ℂ U ∧ φ ∈ U ∧ ∀ x ∈ S, ∀ ψ ∈ U, rt x ψ ∈ U) :
    ∃ W' V', IsSubquotientReduction (Ops K n) W V W' V' ∧ ∀ x ∈ S, Scal V' x := by
  obtain ⟨W', V', r, s⟩ := family (comm_ops h) I (line_ops F) (by rintro _ ⟨x, a, rfl⟩; exact P x a) fun φ p =>
    let ⟨U, a, b, c⟩ := lf φ p; ⟨U, a, b, by rintro _ ⟨x, a, rfl⟩; exact c x a⟩
  exact ⟨W', V', r, fun x a => s _ ⟨x, a, rfl⟩⟩
theorem scal_mono {h : GK K n} (l : V' ≤ V) (s : Scal V h) : Scal V' h := let ⟨c, s⟩ := s; ⟨c, fun φ a => s φ (l a)⟩
def ScK (V : Submodule ℂ (Fa K n)) : Prop := ∀ k ∈ ArchimedeanMaximalCompactGL K n, IsCentralElement ((k, 1) : GK K n) → Scal V (k, 1)
theorem step_K (I : IsIrreducibleSubquotient (Ops K n) W V) (F : ∀ φ ∈ V, Fin' φ) : ∃ W' V', IsSubquotientReduction (Ops K n) W V W' V' ∧ ScK V' := by
  obtain ⟨W', V', r, s⟩ := exists_reduction_central_scalar (S := {x | IsCentralElement x ∧ ∃ k ∈ ArchimedeanMaximalCompactGL K n, x = (k, 1)}) (fun x h => h.1) I (fun φ h => (F φ h).sm)
    (by rintro _ ⟨-, k, a, rfl⟩ φ p; exact (isAdelicLieCompactSubmodule_iff_stable.2 I.2.1 φ p).2.1 k a) fun φ hφ => by
      let N := Submodule.span ℂ ((fun x => rt x φ) '' ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n))
      refine ⟨N, (F φ hφ).kf, Submodule.subset_span ⟨_, ⟨1, one_mem _, rfl⟩, funext fun g => congrArg φ (mul_one g)⟩, ?_⟩
      rintro _ ⟨-, k, hk, rfl⟩
      have st : N ≤ N.comap (rtL (k, 1)) := Submodule.span_le.2 (by
        rintro _ ⟨_, ⟨k', a, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨k * k', mul_mem hk a, rfl⟩, funext fun g => by
          simp only [rtL_apply_adelic, rt, mul_assoc, Prod.mk_mul_mk, mul_one]⟩)
      exact st
  exact ⟨W', V', r, fun k a c => s _ ⟨c, k, a, rfl⟩⟩
theorem eq_exp_smul_apply_of_hasDerivAt_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (L : E →L[ℂ] E) {y : ℝ → E}
    (d : ∀ t, HasDerivAt y (L (y t)) t) (t : ℝ) : y t = NormedSpace.exp (t • L) (y 0) := by
  have x : ∀ s : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • L) (y 0)) (L (NormedSpace.exp (s • L) (y 0))) s := fun s => by
    have a := hasDerivAt_exp_smul_const' (𝕂 := ℝ) L s
    exact ((ContinuousLinearMap.apply ℂ E (y 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s a
  have := ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ) (K := ‖L‖₊) (t₀ := 0)
    (fun _ => L.lipschitz.lipschitzOnWith) (fun t => ⟨d t, trivial⟩) (fun t => ⟨x t, trivial⟩) (by simp)
  exact congrFun this t
section place
variable {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n}
theorem der_t {φ : Fa K n} (s : SmoothAt j φ) (X g) (t : ℝ) :
    HasDerivAt (fun t => φ (g * j (matrixExpGL X t))) (lieDerivativeAlong j X φ (g * j (matrixExpGL X t))) t := by
  have a := hasDerivAt_lieD_zero s X (g * j (matrixExpGL X t))
  have b := HasDerivAt.comp_sub_const (f := fun u => φ (g * j (matrixExpGL X t) * j (matrixExpGL X u))) t t (by rw [sub_self]; exact a)
  refine b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  simp only [mul_assoc, ← map_mul, ← expG_add, add_sub_cancel]
theorem flow_mem (U : Submodule ℂ (Fa K n)) [FiniteDimensional ℂ U] (sm : ∀ φ ∈ U, SmoothAt j φ) (X)
    (st : ∀ φ ∈ U, lieDerivativeAlong j X φ ∈ U) (t : ℝ) : ∀ φ ∈ U, rt (j (matrixExpGL X t)) φ ∈ U := by
  let b := Module.finBasis ℂ U
  let L : (Fin (Module.finrank ℂ U) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ U) → ℂ) := ContinuousLinearMap.pi fun i =>
    ∑ a, b.repr ⟨_, st _ (b i).2⟩ a • ContinuousLinearMap.proj a
  have k : ∀ i, rt (j (matrixExpGL X t)) (b i).1 ∈ U := fun i => by
    have : rt (j (matrixExpGL X t)) (b i).1 = ∑ a, NormedSpace.exp (t • L) (Pi.single a 1) i • (b a).1 := funext fun g => by
      have := eq_exp_smul_apply_of_hasDerivAt_linear L (y := fun t i => (b i).1 (g * j (matrixExpGL X t))) (fun t => hasDerivAt_pi.2 fun i => by
        refine (der_t (sm _ (b i).2) X g t).congr_deriv ?_
        have := congrFun (congrArg Subtype.val (b.sum_repr ⟨_, st _ (b i).2⟩)) (g * j (matrixExpGL X t))
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at this
        rw [← this]
        simp [L]) t
      have e := congrFun this i
      rw [pi_eq_sum_univ' (fun i => (b i).1 (g * j (matrixExpGL X 0))), map_sum] at e
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expG_zero, map_one, mul_one] at e ⊢
      exact e.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
    rw [this]
    exact U.sum_mem fun a _ => U.smul_mem _ (b a).2
  intro φ h
  have := congrArg Subtype.val (b.sum_repr ⟨φ, h⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at this
  rw [← rtL_apply_adelic, ← this, map_sum]
  exact U.sum_mem fun a _ => by rw [map_smul]; exact U.smul_mem _ (k a)
theorem scalar_action_of_norm_one (S : ScK V) (jk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∃ k' ∈ ArchimedeanMaximalCompactGL K n, j k = (k', 1))
    (ct : ∀ (x : GLFin n 𝕜) (s : 𝕜), x.val = s • 1 → IsCentralElement (j x)) (x : GLFin n 𝕜) (s : 𝕜) (hx : x.val = s • 1) (hs : ‖s‖ = 1) :
    Scal V (j x) := by
  obtain ⟨k, a, b⟩ := jk x (mem_unitaryMaximalCompact.2 (by
    rw [hx, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, one_mul, RCLike.star_def, RCLike.conj_mul, hs]; simp))
  have := ct x s hx
  rw [b] at this ⊢
  exact S _ a this
theorem step_place (hn : 0 < n) (I : IsIrreducibleSubquotient (Ops K n) W V) (F : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) (S : ScK V) (sm : ∀ φ ∈ V, SmoothAt j φ)
    (st : ∀ φ ∈ V, ∀ X, lieDerivativeAlong j X φ ∈ V) (jk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∃ k' ∈ ArchimedeanMaximalCompactGL K n, j k = (k', 1))
    (ct : ∀ (x : GLFin n 𝕜) (s : 𝕜), x.val = s • 1 → IsCentralElement (j x))
    (Z : ∀ φ ∈ V, ∃ U : Submodule ℂ (Fa K n), FiniteDimensional ℂ U ∧ φ ∈ U ∧ ∀ u, ∀ ψ ∈ U, capelli j u ψ ∈ U) :
    ∃ W' V', IsSubquotientReduction (Ops K n) W V W' V' ∧ ∀ x : 𝕜ˣ, Scal V' (j (GeneralLinearGroup.scalar (Fin n) x)) := by
  obtain ⟨c, hc⟩ := lie_scal (V := V) (j := j) ((RCLike.I : 𝕜) • 1) fun t => scalar_action_of_norm_one S jk ct _ _ (exp_sc _ t) (by
    have : star ((t : 𝕜) * RCLike.I) = -((t : 𝕜) * RCLike.I) := by simp
    exact CStarRing.norm_of_mem_unitary (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint this))
  have ex : ∀ t : ℝ, (matrixExpGL (1 : SquareMatrix₇ n 𝕜) t).val = ((Real.exp t : ℝ) : 𝕜) • 1 := fun t => by
    have := exp_sc (n := n) (1 : 𝕜) t
    rw [one_smul, mul_one] at this
    rw [this, Real.exp_eq_exp_ℝ]
    congr 1
    exact (NormedSpace.map_exp (algebraMap ℝ 𝕜) RCLike.continuous_ofReal t).symm
  have lf : ∀ φ ∈ V, ∃ U : Submodule ℂ (Fa K n), U ≤ V ∧ FiniteDimensional ℂ U ∧ φ ∈ U ∧
      ∀ x ∈ Set.range fun t => j (matrixExpGL 1 t), ∀ ψ ∈ U, rt x ψ ∈ U := fun φ hφ => by
    obtain ⟨U, fd, hU, cU⟩ := Z φ hφ
    have : FiniteDimensional ℂ (U ⊓ V : Submodule ℂ _) := Submodule.finiteDimensional_of_le inf_le_left
    refine ⟨U ⊓ V, inf_le_right, this, ⟨hU, hφ⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    refine flow_mem (U ⊓ V) (fun ψ a => sm ψ a.2) 1 (fun ψ a => ⟨?_, st ψ a.2 _⟩) t
    have b := Dz_mem_of_capelli_mem hn (sm _ a.2) a.1 fun u => cU u _ a.1
    have d0 : dd 𝕜 ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
    rw [HolomorphicCentralDerivative, U.smul_mem_iff d0, hc _ a.2] at b
    have := U.add_mem b (U.smul_mem Complex.I (U.smul_mem c a.1))
    rw [sub_add_cancel] at this
    exact this
  obtain ⟨W', V', r, q⟩ := exists_reduction_central_scalar (S := Set.range fun t => j (matrixExpGL 1 t)) (by rintro _ ⟨t, rfl⟩; exact ct _ _ (ex t)) I F
    (fun x a φ p => let ⟨U, l, _, m, u⟩ := lf φ p; l (u x a φ m)) fun φ p => let ⟨U, _, u⟩ := lf φ p; ⟨U, u⟩
  refine ⟨W', V', r, fun s => ?_⟩
  have n0 : 0 < ‖s.val‖ := norm_pos_iff.2 s.ne_zero
  have e2 := scal_mono r.2.1 (scalar_action_of_norm_one S jk ct (matrixExpGL 1 (-Real.log ‖s.val‖) * GeneralLinearGroup.scalar (Fin n) s)
    (((‖s.val‖⁻¹ : ℝ) : 𝕜) * s) (by
    rw [Units.val_mul, ex, sc_val, Real.exp_neg, Real.exp_log n0, smul_mul_smul_comm, one_mul]) (by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 n0), inv_mul_cancel₀ n0.ne']))
  have := (q _ ⟨Real.log ‖s.val‖, rfl⟩).mul e2
  rwa [← map_mul, ← mul_assoc, ← expG_add, add_neg_cancel, expG_zero, one_mul] at this
end place
end AutomorphicRepComparison.ScalarSubquotient
end
end
section
open NumberField Matrix Set Topology
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison
namespace ScalarSubquotient
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open Cen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {W V W' V' : Submodule ℂ (Fa K n)}
def ScP (i : RP K ⊕ CP K) (V : Submodule ℂ (Fa K n)) : Prop := match i with
  | .inl w => ∀ x : ℝˣ, Scal V (jR w (GeneralLinearGroup.scalar (Fin n) x))
  | .inr w => ∀ x : ℂˣ, Scal V (jC w (GeneralLinearGroup.scalar (Fin n) x))
theorem step_arch (hn : 0 < n) (I : IsIrreducibleSubquotient (Ops K n) W V) (P : ∀ φ ∈ V, Pre φ ∧ IsCapelliFinite φ) :
    ∃ W' V', IsSubquotientReduction (Ops K n) W V W' V' ∧ ∀ a, Scal V' (scA (a, 1)) := by
  obtain ⟨W₁, V₁, r₁, S⟩ := step_K I fun φ h => (P φ h).1.toFin'
  obtain ⟨W₂, V₂, r₂, -, q⟩ := all_fin (O := Ops K n) (fun _ V' => V' ≤ V₁) (ScP (K := K) (n := n))
    (by rintro (w | w) V V' l h x <;> exact scal_mono l (h x)) univ finite_univ (fun i _ W' V' I' l => by
      have P' : ∀ φ ∈ V', Pre φ ∧ IsCapelliFinite φ := fun φ h => P φ (r₁.2.1 (l h))
      have F : ∀ φ ∈ V', RankinSelbergTheory.Sm φ := fun φ h => (P' φ h).1.sm
      have S' : ScK V' := fun k a c => scal_mono l (S k a c)
      have st := isAdelicLieCompactSubmodule_iff_stable.2 I'.2.1
      rcases i with w | w
      · obtain ⟨A, B, r, s⟩ := step_place (j := jR w) hn I' F S' (fun φ h => smoothAt_jR (F φ h) w) (fun φ h => (st φ h).1.1 w)
          (fun k h => ⟨(Pi.mulSingle w k, 1), ⟨mulSingle_mem_pi_KU w h, one_mem _⟩, rfl⟩)
          (fun x s h g => Prod.ext (Prod.ext (mulSingle_comm_of_scalar w h _) ((one_mul _).trans (mul_one _).symm))
            ((one_mul _).trans (mul_one _).symm))
          (fun φ h => let ⟨U, a, b, c⟩ := (P' φ h).2; ⟨U, a, b, c.1 w⟩)
        exact ⟨A, B, r, r.2.1.trans l, s⟩
      · obtain ⟨A, B, r, s⟩ := step_place (j := jC w) hn I' F S' (fun φ h => smoothAt_jC (F φ h) w) (fun φ h => ((st φ h).1.2 w).1)
          (fun k h => ⟨(1, Pi.mulSingle w k), ⟨one_mem _, mulSingle_mem_pi_KU w h⟩, rfl⟩)
          (fun x s h g => Prod.ext (Prod.ext ((one_mul _).trans (mul_one _).symm) (mulSingle_comm_of_scalar w h _))
            ((one_mul _).trans (mul_one _).symm))
          (fun φ h => let ⟨U, a, b, c⟩ := (P' φ h).2; ⟨U, a, b, (c.2 w).1⟩)
        exact ⟨A, B, r, r.2.1.trans l, s⟩) r₁.1 le_rfl
  refine ⟨W₂, V₂, r₁.trans r₂, fun a => ?_⟩
  have o : Scal V₂ (scA 1) := by rw [adelicScalar_one]; exact scal_one
  have r : Scal V₂ (scA ((a.1, 1), 1)) := by
    induction a.1 using Pi.mulSingle_induction with
    | one => exact o
    | mul f g p q => have := p.mul q; rwa [← adelicScalar_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_one] at this
    | mulSingle w x =>
      have : Scal V₂ _ := q (.inl w) trivial x
      convert this using 1
      exact Prod.ext (Prod.ext (scalar_mulSingle w x) (funext fun _ => map_one _)) (map_one _)
  have c : Scal V₂ (scA ((1, a.2), 1)) := by
    induction a.2 using Pi.mulSingle_induction with
    | one => exact o
    | mul f g p q => have := p.mul q; rwa [← adelicScalar_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_one] at this
    | mulSingle w x =>
      have : Scal V₂ _ := q (.inr w) trivial x
      convert this using 1
      exact Prod.ext (Prod.ext (funext fun _ => map_one _) (scalar_mulSingle w x)) (map_one _)
  have := r.mul c
  rwa [← adelicScalar_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_one, one_mul] at this
theorem fin_quot {φ : Fa K n} (h0 : φ ≠ 0) (P : Pre φ) (ar : ∀ a, ((a, 1) : IdeleGroup₃ K) ∈ centralEigenSubgroup h0) : Finite (IdeleGroup₃ K ⧸ centralEigenSubgroup h0) := by
  obtain ⟨U, o, f⟩ := P.lev
  have op : IsOpen (centralEigenSubgroup h0 : Set (IdeleGroup₃ K)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      ((o.preimage (continuous_snd.comp (continuous_adelicScalar (K := K) (ι := Fin n)))).mem_nhds (by
        show (scA 1 : GK K n).2 ∈ U
        rw [adelicScalar_one]; exact one_mem _)) fun x hx => ?_)
    have : ((1, x.2) : IdeleGroup₃ K) ∈ centralEigenSubgroup h0 := ⟨1, fun g => by rw [adelicScalar_comm, sc_fin, one_mul]; exact f _ hx g⟩
    have := mul_mem (ar x.1) this
    rwa [Prod.mk_mul_mk, mul_one, one_mul] at this
  have : DiscreteTopology (IdeleGroup₃ K ⧸ centralEigenSubgroup h0) := QuotientGroup.discreteTopology op
  obtain ⟨C, hC, h⟩ := idele_cpt (K := K)
  refine Set.finite_univ_iff.1 ((hC.image QuotientGroup.continuous_mk).finite_of_discrete.subset fun q _ => ?_)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, t, e⟩ := h x
  refine ⟨_, e, QuotientGroup.eq.2 ?_⟩
  rw [mul_inv, inv_mul_cancel_right]
  exact inv_mem (mul_mem ⟨1, fun g => by rw [adelicScalar_principalIdele, P.inv, one_mul]⟩ (ar _))
theorem step_all (hn : 0 < n) (I : IsIrreducibleSubquotient (Ops K n) W V) (P : ∀ φ ∈ V, Pre φ ∧ IsCapelliFinite φ) :
    ∃ W' V', IsSubquotientReduction (Ops K n) W V W' V' ∧ ∀ z, Scal V' (scA z) := by
  obtain ⟨W₁, V₁, r₁, S⟩ := step_arch hn I P
  obtain ⟨W₂, V₂, r₂, q⟩ := exists_reduction_central_scalar (S := range fun b => (scA (1, b) : GK K n)) (by rintro _ ⟨b, rfl⟩; exact adelicScalar_comm _) r₁.1
    (fun φ h => (P φ (r₁.2.1 h)).1.sm) (by
      rintro _ ⟨b, rfl⟩ φ h
      simp only [sc_fin]
      exact (isAdelicLieCompactSubmodule_iff_stable.2 r₁.1.2.1 φ h).2.2 _) fun φ hφ => by
      by_cases h0 : φ = 0
      · exact ⟨⊥, inferInstance, h0, fun x _ ψ h => by rw [show ψ = 0 from h]; rfl⟩
      have := fin_quot h0 (P φ (r₁.2.1 hφ)).1 fun a =>
        let ⟨c, h⟩ := S a
        ⟨c, fun g => by rw [adelicScalar_comm]; exact congrFun (h φ hφ) g⟩
      let N := Submodule.span ℂ (range fun q : IdeleGroup₃ K ⧸ centralEigenSubgroup h0 => rt (scA q.out) φ)
      have m : ∀ z, rt (scA z) φ ∈ N := fun z => by
        obtain ⟨⟨y, c, hc⟩, e⟩ := QuotientGroup.mk_out_eq_mul (centralEigenSubgroup h0) z
        obtain ⟨d, hd⟩ := inv_mem (show y ∈ centralEigenSubgroup h0 from ⟨c, hc⟩)
        have : rt (scA z) φ = d • rt (scA (z : IdeleGroup₃ K ⧸ centralEigenSubgroup h0).out) φ := funext fun g => by
          simp only [rt, Pi.smul_apply, smul_eq_mul, e]
          rw [← hd, adelicScalar_comm, mul_assoc, ← adelicScalar_mul, mul_inv_cancel_right]
        rw [this]
        exact N.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      refine ⟨N, FiniteDimensional.span_of_finite ℂ (finite_range _), ?_, ?_⟩
      · have := m 1
        rwa [adelicScalar_one, show rt 1 φ = φ from funext fun g => congrArg φ (mul_one g)] at this
      rintro _ ⟨b, rfl⟩
      have st : N ≤ N.comap (rtL (scA (1, b))) := Submodule.span_le.2 (by
        rintro _ ⟨q, rfl⟩
        have := m ((1, b) * q.out)
        rw [adelicScalar_mul] at this
        convert this using 0
        refine iff_of_eq (congrArg (· ∈ N) (funext fun g => ?_))
        simp only [rtL_apply_adelic, rt, mul_assoc])
      exact st
  refine ⟨W₂, V₂, r₁.trans r₂, fun z => ?_⟩
  have := (scal_mono r₂.2.1 (S z.1)).mul (q _ ⟨z.2, rfl⟩)
  rwa [← adelicScalar_mul, Prod.mk_mul_mk, mul_one, one_mul] at this
theorem cc_of (h : V ≠ ⊥) (P : ∀ φ ∈ V, Pre φ) (S : ∀ z, Scal V (scA z)) : ∃ om, HasHeckeCentralCharacter V om := by
  obtain ⟨φ, hφ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨g, h0⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 h0
  choose c hc' using S
  have hc : ∀ z, ∀ φ ∈ V, ∀ g, φ (scA z * g) = c z * φ g := fun z φ h g => by
    rw [adelicScalar_comm]; exact congrFun (hc' z φ h) g
  refine ⟨Hecke.mk' c ?_ (fun x y => mul_right_cancel₀ h0 ?_) (fun a => mul_right_cancel₀ h0 ?_),
    fun φ h z => hc z φ h⟩
  · rw [show c = fun z => φ (scA z * g) / φ g from funext fun z => by rw [hc z φ hφ, mul_div_cancel_right₀ _ h0]]
    exact ((Cen.fin_cont (P φ hφ).toFin').comp (continuous_adelicScalar.mul continuous_const)).div_const _
  · rw [← hc _ φ hφ, adelicScalar_mul, mul_assoc, hc _ φ hφ, hc _ φ hφ, mul_assoc]
  · rw [← hc _ φ hφ, adelicScalar_principalIdele, (P φ hφ).inv, one_mul]
end ScalarSubquotient
theorem o1a : O1a := fun K _ _ n hn W V R C => by
  obtain ⟨W', V', ⟨I, l, e⟩, S⟩ := ScalarSubquotient.step_all hn (ScalarSubquotient.irr_iff.1 R.1) R.2
  obtain ⟨om, h⟩ := ScalarSubquotient.cc_of I.2.2.1.ne_bot (fun φ h => (R.2 φ (l h)).1) S
  exact ⟨W', V', om, ⟨ScalarSubquotient.irr_iff.2 I, fun φ h => R.2 φ (l h)⟩, fun φ h => C φ (l h), h, ScalarSubquotient.iso_iff.2 e⟩
end AutomorphicRepComparison
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt elementaryLieDerivative cj)
open DeterminantTwist₂ (cx)
namespace CapelliCasimir₂
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n}
theorem key (hx : ∀ z : 𝕜, ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z)) (A : RestrictsAbsDet j) (x : ℝ) {V : Submodule ℂ (Fa K n)}
    (sm : ∀ ψ ∈ V, SmoothAt j ψ) (dV : ∀ ψ ∈ V, ∀ a b, elementaryLieDerivative j a b ψ ∈ V) {ψ : Fa K n} (h : ψ ∈ V) (a b : Fin n) :
    elementaryLieDerivative j a b (elementaryLieDerivative j b a (mulFn (cx x) ψ)) = mulFn (cx x) (elementaryLieDerivative j a b (elementaryLieDerivative j b a ψ) +
      if a = b then (2 * (x : ℂ)) • elementaryLieDerivative j a a ψ + ((x : ℂ) ^ 2) • ψ else 0) := by
  have e1 : elementaryLieDerivative j b a (mulFn (cx x) ψ) = mulFn (cx x) (elementaryLieDerivative j b a ψ + (if b = a then (x : ℂ) else 0) • ψ) := by
    rw [elementaryDeriv_mulFn_twist hx A x b a (sm ψ h), map_add, map_smul]
  have sd := sm _ (dV ψ h b a)
  have sc : SmoothAt j ((if b = a then (x : ℂ) else 0) • ψ) := sm _ (V.smul_mem _ h)
  have sθ := sm _ (V.add_mem (dV ψ h b a) (V.smul_mem (if b = a then (x : ℂ) else 0) h))
  rw [e1, elementaryDeriv_mulFn_twist hx A x a b sθ, elementaryDeriv_add sd sc, dE_map_smul, ← map_smul, ← map_add]
  congr 1
  by_cases q : a = b
  · subst q
    simp only [if_true]
    module
  · simp only [q, Ne.symm q, if_false]
    simp
theorem place (hx : ∀ z : 𝕜, ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z)) (A : RestrictsAbsDet j) (hn : 0 < n) (x : ℝ)
    {U V : Submodule ℂ (Fa K n)} (sm : ∀ ψ ∈ V, SmoothAt j ψ) (st : ∀ ψ ∈ V, ∀ X, lieDerivativeAlong j X ψ ∈ V)
    (cU : ∀ u, ∀ ψ ∈ U, capelli j u ψ ∈ U) : ∀ ψ ∈ (U ⊓ V).map (mulFn (cx x)),
      (∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a ψ)) ∈ (U ⊓ V).map (mulFn (cx x)) := by
  rintro _ ⟨ψ, hψ, rfl⟩
  have dV : ∀ ψ ∈ V, ∀ a b, elementaryLieDerivative j a b ψ ∈ V := fun ψ h a b => by
    rw [dE_eq_finrank_inv_smul_lieD_sub]
    exact V.smul_mem _ (V.sub_mem (st ψ h _) (V.smul_mem _ (st ψ h _)))
  have sN : ∀ ψ ∈ U ⊓ V, SmoothAt j ψ := fun ψ h => sm ψ h.2
  have dN : ∀ ψ ∈ U ⊓ V, ∀ a b, SmoothAt j (elementaryLieDerivative j a b ψ) := fun ψ h a b => sm _ (dV ψ h.2 a b)
  have cN : ∀ u, ∀ ψ ∈ U ⊓ V, capelli j u ψ ∈ U ⊓ V := fun u ψ h => ⟨cU u ψ h.1, cap_mem dV u h.2⟩
  obtain ⟨o, t⟩ := O_mem hn sN dN cN hψ
  have e : ∑ a, ∑ b, elementaryLieDerivative j a b (elementaryLieDerivative j b a (mulFn (cx x) ψ)) =
      mulFn (cx x) (OO j ψ + ((2 * (x : ℂ)) • TT j ψ + ((n : ℂ) * (x : ℂ) ^ 2) • ψ)) := by
    simp only [key hx A x sm dV hψ.2, ← map_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 2
    simp only [TT, Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [e]
  exact ⟨_, (U ⊓ V).add_mem o ((U ⊓ V).add_mem ((U ⊓ V).smul_mem _ t) ((U ⊓ V).smul_mem _ hψ)), rfl⟩
theorem ab_fR (w : RP K) : RestrictsAbsDet (n := n) (jR w : GLFin n ℝ →* GK K n) := fun h => by
  rw [Module.finrank_self]; exact ab_R w h
theorem restrictsAbsDet_complexPlace (w : CP K) : RestrictsAbsDet (n := n) (jC w : GLFin n ℂ →* GK K n) := fun h => by
  rw [Complex.finrank_real_complex]; exact ab_C w h
theorem restrictsAbsDet_conj_complexPlace (w : CP K) : RestrictsAbsDet (n := n) ((jC w).comp (cj n) : GLFin n ℂ →* GK K n) := fun h => by
  rw [Complex.finrank_real_complex]; exact abs_det_complexPlace_conj w h
end CapelliCasimir₂
open CapelliCasimir₂ in
theorem o1z : O1z := by
  intro K _ _ n hn V hV sm φ hφ hz x
  obtain ⟨U, fd, hU, cU⟩ := hz
  show IsCasimirFinite (mulFn (cx x) φ)
  have : FiniteDimensional ℂ (U ⊓ V : Submodule ℂ (Fa K n)) := Submodule.finiteDimensional_inf_left U V
  refine ⟨(U ⊓ V).map (mulFn (cx x)), inferInstance, ⟨φ, ⟨hU, hφ⟩, rfl⟩, ?_, fun w => ?_, fun w => ⟨?_, ?_⟩⟩
  · rintro _ ⟨ψ, h, rfl⟩
    exact DeterminantTwist₂.sm_mulFn_cx x (sm ψ h.2)
  · exact place nrm_R (ab_fR w) hn x (fun ψ h => Cen.smoothAt_jR (sm ψ h) w) (fun ψ h X => (hV ψ h).1.1 w X) (cU.1 w)
  · exact place nrm_C (restrictsAbsDet_complexPlace w) hn x (fun ψ h => Cen.smoothAt_jC (sm ψ h) w) (fun ψ h X => ((hV ψ h).1.2 w).1 X) (cU.2 w).1
  · exact place nrm_C (restrictsAbsDet_conj_complexPlace w) hn x (fun ψ h => RamanujanSelberg.CapelliAlongHomomorphism.smoothAt_comp_conjGL (Cen.smoothAt_jC (sm ψ h) w)) (fun ψ h X => ((hV ψ h).1.2 w).2 X) (cU.2 w).2
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
namespace SubquotientIsomorphism
variable {K : Type} [Field K] [NumberField K]
def iso (K : Type) [Field K] [NumberField K] (n : ℕ) : RamanujanSelberg.G K n ≃ₜ* GK K n := (RamanujanSelberg.exists_adelicModelComparison K n).choose
theorem iso_isE (K : Type) [Field K] [NumberField K] (n : ℕ) : IsAdelicModelComparison (iso K n) := (RamanujanSelberg.exists_adelicModelComparison K n).choose_spec
theorem eqV {n n' : ℕ} (h : n' = n) (ρ : Rep K n) (ρ' : Rep K n') (π : Cusp K (Fin n)) (π' : Cusp K (Fin n'))
    (a : IsFiniteVectorModuleOf (iso K n) ρ π) (b : IsFiniteVectorModuleOf (iso K n') ρ' π') (c : π = h ▸ π') : ρ.V = (h ▸ ρ' : Rep K n).V := by
  subst h
  subst c
  exact a.2.trans b.2.symm
theorem cofinite_places_neBot (K : Type) [Field K] [NumberField K] : (cofinite : Filter (Pl K)).NeBot := by
  have : Infinite (AdelicSymplecticBasics.Pl K) := inferInstance
  exact cofinite_neBot
end SubquotientIsomorphism
open SubquotientIsomorphism
theorem tLu : TLu := by
  intro F _ _ r r' m m' σ σ' hc hc' h
  have pos : ∀ i, 0 < m i := fun i => (hc i).1
  have pos' : ∀ j, 0 < m' j := fun j => (hc' j).1
  choose π hπ using fun i => dnR F (m i) (iso F (m i)) (iso_isE F _) (σ i) (hc i)
  choose π' hπ' using fun j => dnR F (m' j) (iso F (m' j)) (iso_isE F _) (σ' j) (hc' j)
  have S : ∀ i v a, (σ i).HasSatakeParameters v a ↔ ((π i).loc v).Sph ∧ satR (π i) v = a := fun i => by
    obtain ⟨-, -, -, -, -, hS, -⟩ := ofR F (m i) _ (iso_isE F _) (pos i) (σ i) (π i) (hπ i)
    exact hS
  have S' : ∀ j v a, (σ' j).HasSatakeParameters v a ↔ ((π' j).loc v).Sph ∧ satR (π' j) v = a := fun j => by
    obtain ⟨-, -, -, -, -, hS, -⟩ := ofR F (m' j) _ (iso_isE F _) (pos' j) (σ' j) (π' j) (hπ' j)
    exact hS
  have card : ∑ i, m i = ∑ j, m' j := by
    have := cofinite_places_neBot F
    obtain ⟨v, a, a', x, y, s⟩ := h.exists
    have := congrArg Multiset.card s
    simpa [map_sum, fun i => (x i).1, fun j => (y j).1] using this
  obtain ⟨p, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one F r r' m m' π π' pos pos' card (by
    filter_upwards [h] with v ⟨a, a', x, y, s⟩
    have A : ∀ i, ∃ t : Fin (m i) → ℂ, HeckeM ((π i).loc v) t ∧ a i = ms t := fun i => by
      obtain ⟨u, w⟩ := (S i v (a i)).1 (x i)
      obtain ⟨-, -, l, t⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F (m i) (π i) v
      obtain ⟨α, q⟩ := l.1 u
      exact ⟨α, q, by rw [← w, t α q]⟩
    have B : ∀ j, ∃ t : Fin (m' j) → ℂ, HeckeM ((π' j).loc v) t ∧ a' j = ms t := fun j => by
      obtain ⟨u, w⟩ := (S' j v (a' j)).1 (y j)
      obtain ⟨-, -, l, t⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F (m' j) (π' j) v
      obtain ⟨α, q⟩ := l.1 u
      exact ⟨α, q, by rw [← w, t α q]⟩
    choose t t1 t2 using A
    choose t' t1' t2' using B
    exact ⟨t, t', t1, t1', by simpa only [t2, t2'] using s⟩)
  refine ⟨p, fun i => ?_⟩
  obtain ⟨e, u⟩ := k i
  exact ⟨e, eqV e _ _ _ _ (hπ i) (hπ' (p i)) (LocalHarmonicAnalysis.multiplicityOne₄ F (m i) _ _ u)⟩
end AutomorphicRepComparison
end
end
section
open NumberField
namespace AutomorphicRepComparison
open AutomorphicRepresentation
theorem subCusp : SubCusp := o1d o1a o1z o1b o1c
theorem checks2 (k : AutomorphicHypotheses) (u : InducedModule.InfinitePlaceParameterUnique) (c : WeilDeligneDictionary.Checks)
    (j : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : AutomorphicRepresentationsGL.UC k) (v : RamanujanSelberg.Pl k), RamanujanSelberg.CasselmanExponentBound₂ (π.1.2.loc v) → SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v))
    (i : CyclicBaseChange.V.ArchimedeanTemperedConverse) : ParameterConsistency :=
  ⟨subCusp, tRq checks.1 (ArchimedeanWeilGroup.recAtUnique u), tLa c, tLb, tLt k models (cuspidalModelLifting_holds k) ramL j i, tLu⟩
end AutomorphicRepComparison
end
