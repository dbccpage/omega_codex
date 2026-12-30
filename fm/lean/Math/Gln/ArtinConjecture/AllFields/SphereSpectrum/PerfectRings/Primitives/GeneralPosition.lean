import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.AbsoluteClassDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Primitives.AcyclicCarriers
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.SubspaceLattice
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.PerfectRings.PerfectRingPrimitives
open ArtinSoluble.Z.K (Af Pl idem cob prism cob_cons cob_map map_cob cob_congr cob_apply cob_add cob_sub cob_smul cob_comm cob_cob cob_zero cob_mem)
open Kron hiding IsRes
open Matrix Filter Topology
open Ch.Shuffle (cob₂ cob_sign)
variable {p g : ℕ} {E k J : Type} [Field E] [NumberField E] [Field k] [TopologicalSpace k] [DiscreteTopology k] [Fintype J] [DecidableEq J]
  {P : Set (Pl E)} {χ : Eˣ →* k} {y : J → Af E} {S T : Set (J → E)} {U : Set (J → Af E)}

theorem form_halves (ξ : J → E) : form (half P) ξ (halves P y) = FayIdentity.hl P (pair ξ y) := (FayIdentity.halfLine_pair P ξ y).symm
theorem continuous_halves : Continuous (halves (J := J) P) := continuous_pi fun i => (continuous_const.mul (continuous_apply i)).subtype_mk _
theorem halves_l (γ : GL J E) : halves Pᶜ (act P γ y) = mat (half Pᶜ) γ.val (halves Pᶜ y) := funext (FayIdentity.hl_compl_act_eq_sum P γ y)
theorem halves_x (γ : GL J E) : halves P (act P γ y) = mat (half P) γ⁻¹.valᵀ (halves P y) := funext (FayIdentity.hl_act_eq_sum_inv P γ y)
theorem killed_iff {v : J → E} : v ∈ killed P y ↔ form (half P) v (halves P y) = 0 := by rw [form_halves, mem_killed, Subtype.ext_iff]; rfl

variable (P) in
def move (γ : GL J E) : (J → Af E) ≃ₜ (J → Af E) :=
  ⟨⟨act P γ, act P γ⁻¹, fun _ => by simp [← act_mul], fun _ => by simp [← act_mul]⟩, continuous_act P _, continuous_act P _⟩

variable (k P y) in
def blindCharacterTrivialForms : Submodule E (J → E) where
  carrier := {ξ | ∀ η : AddChar (half Pᶜ) k, Continuous η → η (form (half Pᶜ) ξ (halves Pᶜ y)) = 1}
  zero_mem' := by simp [form_apply]
  add_mem' a b η c := by simpa [form_apply, add_smul, Finset.sum_add_distrib, η.map_add_eq_mul] using congrArg₂ (· * ·) (a η c) (b η c)
  smul_mem' r _ a η c := by
    simpa [form_apply, mul_smul, Finset.smul_sum] using a (η.compAddMonoidHom (DistribSMul.toAddMonoidHom _ r)) (c.comp (continuous_const_smul r))

theorem notMem_blind_iff_exists_addChar {ξ} : ξ ∉ blindCharacterTrivialForms k P y ↔ ∃ η : AddChar (half Pᶜ) k, Continuous η ∧ η (form (half Pᶜ) ξ (halves Pᶜ y)) ≠ 1 := 
  not_forall.trans (by simp)
theorem killed_le : killed Pᶜ y ≤ blindCharacterTrivialForms k P y := fun _ h _ _ => by simp [killed_iff.1 h]

theorem eventually_notMem_blind {ξ} (h : ξ ∉ blindCharacterTrivialForms k P y) : ∀ᶠ z in 𝓝 y, ξ ∉ blindCharacterTrivialForms k P z :=
  let ⟨η, c, n⟩ := notMem_blind_iff_exists_addChar.1 h
  ((c.comp ((form (half Pᶜ) ξ).continuous.comp continuous_halves)).continuousAt.eventually_ne n).mono fun _ n => notMem_blind_iff_exists_addChar.2 ⟨η, c, n⟩

theorem near_killed {v} (h : v ∉ killed P y) : ∀ᶠ z in 𝓝 y, v ∉ killed P z := (isClosed_killed P v).isOpen_compl.mem_nhds h

theorem vecMul_inv_notMem_blind_act (γ : GL J E) {ξ} (h : ξ ∉ blindCharacterTrivialForms k P y) : ξ ᵥ* γ⁻¹.val ∉ blindCharacterTrivialForms k P (act P γ y) := by
  rwa [notMem_blind_iff_exists_addChar, halves_l, form_mat, vecMul_vecMul, Units.inv_mul, vecMul_one, ← notMem_blind_iff_exists_addChar]

theorem killed_act (γ : GL J E) {v} (h : v ∉ killed P y) : γ.val *ᵥ v ∉ killed P (act P γ y) := by
  rwa [killed_iff, halves_x, form_mat, vecMul_transpose, mulVec_mulVec, Units.inv_mul, one_mulVec, ← killed_iff]

variable (k J P) in
def GeneralPositionLocus : Set (J → Af E) := {y | (∃ v, v ∉ killed P y) ∧ ∃ ξ, ξ ∉ blindCharacterTrivialForms k P y}

theorem isOpen_generalPositionLocus : IsOpen (GeneralPositionLocus k J P) := isOpen_iff_eventually.2 fun _ ⟨⟨v, a⟩, ξ, b⟩ => ((near_killed a).and (eventually_notMem_blind b)).mono fun _ h => ⟨⟨v, h.1⟩, ξ, h.2⟩
theorem mapsTo_move_Om (γ : GL J E) : Set.MapsTo (move P γ) (GeneralPositionLocus k J P) (GeneralPositionLocus k J P) := fun _ ⟨⟨_, a⟩, _, b⟩ => ⟨⟨_, killed_act γ a⟩, _, vecMul_inv_notMem_blind_act γ b⟩
theorem punct_act (γ : GL J E) : Set.MapsTo (move P γ) (punct P) (punct P) := fun y => (act_mem_punct P γ y).2

theorem Om_subset_punct : GeneralPositionLocus k J P ⊆ punct P := fun y ⟨⟨_, a⟩, _, b⟩ =>
  (mem_punct_iff P y).2 ⟨fun e => a (e ▸ trivial), fun e => b (killed_le (e ▸ trivial))⟩

theorem dom_subset_generalPositionLocus : (absSite J P χ).dom ⊆ GeneralPositionLocus k J P := by
  rintro y ⟨a, η, c, n⟩
  obtain ⟨i, a⟩ := Function.ne_iff.1 a
  refine ⟨⟨Pi.single i 1, by rwa [killed_iff, form_single]⟩, not_forall.1 fun h => n ?_⟩
  rw [← Finset.univ_sum_single (halves Pᶜ y)]
  refine Finset.sum_induction _ (η · = 1) (by simp +contextual [η.map_add_eq_mul]) (by simp) fun i _ => ?_
  simpa using h (Pi.single i 1) (η.compAddMonoidHom (.single (fun _ => half Pᶜ) i)) (c.comp (continuous_single (A := fun _ => half Pᶜ) i))

variable (k P S) in
def gen : Set (J → Af E) := {y | (∀ v ∈ S, v ∉ killed P y) ∧ ∀ T ⊆ S, Submodule.span E T ≠ ⊤ → ∃ ξ ∉ blindCharacterTrivialForms k P y, ∀ v ∈ T, ξ ⬝ᵥ v = 0}

theorem gen_anti (l : T ⊆ S) : gen k P S ⊆ gen k P T := fun _ h => ⟨fun v m => h.1 v (l m), fun R m => h.2 R (m.trans l)⟩

theorem isOpen_gen (f : S.Finite) : IsOpen (gen k P S) := isOpen_iff_eventually.2 fun _ h =>
  (f.eventually_all.2 fun v m => near_killed (h.1 v m)).and <| f.finite_subsets.eventually_all.2 fun T l => eventually_imp_distrib_left.2 fun n =>
    let ⟨ξ, a, b⟩ := h.2 T l n; (eventually_notMem_blind a).mono fun _ a => ⟨ξ, a, b⟩

theorem gen_act (γ : GL J E) (h : y ∈ gen k P S) : act P γ y ∈ gen k P (γ.val.mulVec '' S) := by
  refine ⟨Set.forall_mem_image.2 fun v m => killed_act γ (h.1 v m), Set.forall_subset_image_iff.2 fun T l n => ?_⟩
  obtain ⟨ξ, a, b⟩ := h.2 T l fun e => n ((Submodule.span_image γ.val.mulVecLin).trans (e.symm ▸ (Lin.latIso γ).map_top))
  exact ⟨_, vecMul_inv_notMem_blind_act γ a, Set.forall_mem_image.2 fun v m => by rw [dotProduct_mulVec, vecMul_vecMul, Units.inv_mul, vecMul_one, b v m]⟩

theorem exists_perp {Z : Submodule E (J → E)} {w} (n : w ∉ Z) : ∃ ξ, w ⬝ᵥ ξ ≠ 0 ∧ ∀ v ∈ Z, ξ ⬝ᵥ v = 0 := by
  obtain ⟨f, a, b⟩ := Submodule.exists_le_ker_of_notMem n
  obtain ⟨ξ, rfl⟩ := (dotProductEquiv E J).surjective f
  exact ⟨ξ, by rwa [dotProduct_comm], b⟩

theorem gen_insert {𝓕 : Filter (J → E)} (G : ∀ Z : Submodule E (J → E), Z ≠ ⊤ → ∀ᶠ ξ in 𝓕, ξ ∉ Z) (o : y ∈ GeneralPositionLocus k J P) (f : S.Finite) (h : y ∈ gen k P S) :
    ∀ᶠ v in 𝓕, y ∈ gen k P (insert v S) := by
  have key (T) (l : T ⊆ S) : ∀ᶠ v in 𝓕, Submodule.span E (insert v T) ≠ ⊤ → ∃ ξ ∉ blindCharacterTrivialForms k P y, ∀ u ∈ insert v T, ξ ⬝ᵥ u = 0 := by
    by_cases n : Submodule.span E T = ⊤; simp [Submodule.span_insert, n]
    obtain ⟨ξ, a, b⟩ := h.2 T l n
    obtain ⟨w, c, d⟩ := exists_perp a
    have nw : w ∉ Submodule.span E T := fun m => c (Submodule.span_le (p := Lin.kr ξ).2 b m)
    filter_upwards [eventually_imp_distrib_left.2 (G (.span E (insert w T)))] with v a n
    obtain ⟨ξ, c, e⟩ := exists_perp (w := w) (Z := .span E (insert v T)) fun m => a (ne_top_of_le_ne_top n
      (Submodule.span_le.2 (Set.insert_subset m ((Set.subset_insert ..).trans Submodule.subset_span)))) (mem_span_insert_exchange m nw)
    exact ⟨ξ, mt (d ξ) c, fun u m => e u (Submodule.subset_span m)⟩
  filter_upwards [f.finite_subsets.eventually_all.2 key, G _ ((mem_punct_iff P y).1 (Om_subset_punct o)).1] with v a b
  refine ⟨Set.forall_mem_insert.2 ⟨b, h.1⟩, fun T l => ?_⟩
  by_cases m : v ∈ T
  · rw [show T = insert v (T \ {v}) by simp [m]]; exact a _ (by simpa using l)
  · exact h.2 T ((Set.subset_insert_iff_of_notMem m).1 l)

def cols (s : List (GL J E)) : Set (J → E) := ⋃ γ ∈ s, Set.range γ.val.col

theorem cols_finite (s : List (GL J E)) : (cols s).Finite := s.finite_toSet.biUnion fun _ _ => Set.finite_range _
theorem cols_mono {s t : List (GL J E)} (l : t ⊆ s) : cols t ⊆ cols s := Set.biUnion_subset_biUnion_left l
theorem cols_cons (γ) (s : List (GL J E)) : cols (γ :: s) = Set.range γ.val.col ∪ cols s := by simp [cols]

theorem cols_map (γ : GL J E) (s) : cols (List.map (γ * ·) s) = γ.val.mulVec '' cols s := by
  induction s with
  | nil => simp [cols]
  | cons δ s ih => rw [List.map_cons, cols_cons, cols_cons, ih, Set.image_union, ← Set.range_comp]; rfl

theorem isGen : IsGen (GeneralPositionLocus k J P) fun s => gen k P (cols s) := by
  refine ⟨fun s => isOpen_gen (cols_finite s), fun l => gen_anti (cols_mono l), fun y o T => ?_⟩
  obtain ⟨𝓕, _, G⟩ := Lin.exists_generic (E := E) (J := J)
  have key (n) (l : n ≤ Fintype.card J) : ∃ b : Fin n → J → E, LinearIndependent E b ∧ ∀ s ∈ T, y ∈ gen k P (cols s) → y ∈ gen k P (.range b ∪ cols s) := by
    induction n with
    | zero => exact ⟨![], linearIndependent_empty_type, by simp⟩
    | succ n ih =>
      obtain ⟨b, i, a⟩ := ih (by omega)
      obtain ⟨v, c, d⟩ := ((G (.span E (.range b)) fun e => by have := finrank_le_of_span_eq_top e; simp at this; omega).and
        (T.eventually_all.2 fun s m => eventually_imp_distrib_left.2 fun h => gen_insert G o ((Set.finite_range b).union (cols_finite s)) (a s m h))).exists
      exact ⟨Fin.cons v b, linearIndependent_finCons.2 ⟨i, c⟩, by simpa only [Fin.range_cons, Set.insert_union] using d⟩
  obtain ⟨b, i, a⟩ := key _ le_rfl
  have u : IsUnit (Matrix.of (b ∘ Fintype.equivFin J))ᵀ := linearIndependent_cols_iff_isUnit.1 (i.comp _ (Equiv.injective _))
  exact ⟨u.unit, fun s m h => gen_anti (by rw [cols_cons]; exact Set.union_subset_union_left _ (Set.range_comp_subset_range (Fintype.equivFin J) b)) (a s m h)⟩

end ArtinAllFields.SphereSpectrum.PerfectRings.PerfectRingPrimitives
