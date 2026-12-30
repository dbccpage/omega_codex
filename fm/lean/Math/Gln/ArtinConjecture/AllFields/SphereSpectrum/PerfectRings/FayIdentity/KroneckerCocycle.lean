import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.HalfAdeles
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.DirectSum
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings.FayIdentity
open ArtinSoluble.Z.K (Af Pl idem cob)
open Kron
variable {E k Y Z J : Type} [Field E] [NumberField E] [Field k] [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace Y]
  [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z] [Fintype J] [DecidableEq J] {φ ψ : Z → k}

lemma schwartz_sub (h : IsSch φ) (h' : IsSch ψ) : IsSch (φ - ψ) := ⟨h.1.sub h'.1, h.2.sub h'.2⟩
lemma schwartz_comp_closedEmbedding (h : IsSch φ) {g : Y → Z} (e : Topology.IsClosedEmbedding g) : IsSch fun y => φ (g y) :=
  ⟨h.1.comp e.continuous, h.2.comp_isClosedEmbedding e⟩
lemma schwartz_translate [AddCommGroup Z] [IsTopologicalAddGroup Z] (h : IsSch φ) (t : Z) : IsSch fun y => φ (y + t) :=
  schwartz_comp_closedEmbedding h (Homeomorph.addRight t).isClosedEmbedding
lemma isSchwartz_dif [AddCommGroup Z] [IsTopologicalAddGroup Z] (h : IsSch φ) (t : Z) : IsSch (dif t φ) := schwartz_sub (schwartz_translate h t) h
lemma schwartz_indicator {U : Set Z} (h : IsTest .univ U) : IsSch (U.indicator (1 : Z → k)) :=
  ⟨h.isClopen.continuous_indicator continuous_const, .intro h.compact fun _ m => Set.indicator_of_notMem m _⟩
lemma schwartz_mul_prod [T2Space Y] {ψ : Y → k} (h : IsSch φ) (h' : IsSch ψ) : IsSch fun y : Z × Y => φ y.1 * ψ y.2 :=
  ⟨h.1.fst'.mul h'.1.snd', .of_support_subset_isCompact (IsCompact.prod h.2 h'.2) fun _ m =>
    ⟨subset_tsupport _ (left_ne_zero_of_mul m), subset_tsupport _ (right_ne_zero_of_mul m)⟩⟩

lemma schwartz_linearMap_ext_indicator (a b : (Z → k) →ₗ[k] k) (h : IsSch φ) (e : ∀ U, IsTest (Function.support φ) U → a (U.indicator 1) = b (U.indicator 1)) :
    a φ = b φ := by
  have c : IsClopen (Function.support φ) := (isClopen_discrete {0}ᶜ).preimage h.1
  have t : IsTest (Function.support φ) (Function.support φ) := ⟨IsCompact.of_isClosed_subset h.2 c.1 (subset_tsupport _), c.2, le_rfl⟩
  refine LinearMap.eqOn_span ?_ (mem_schwartzFunctionsOn ((IsLocallyConstant.iff_continuous _).2 h.1) t fun _ m => not_not.1 m)
  rintro _ ⟨U, rfl⟩
  exact e U.1 U.2

lemma schwartz_ext_indicator (a b : (Z → k) →ₗ[k] k) (h : IsSch φ) (e : ∀ U, IsTest .univ U → a (U.indicator 1) = b (U.indicator 1)) : a φ = b φ :=
  schwartz_linearMap_ext_indicator a b h fun U t => e U t.univ

lemma schwartz_linearMap_ext_prod_indicator {φ : Z × Z → k} (a b : (Z × Z → k) →ₗ[k] k) (h : IsSch φ)
    (e : ∀ U U' : Set Z, IsTest .univ U → IsTest .univ U' → a ((U ×ˢ U').indicator 1) = b ((U ×ˢ U').indicator 1)) : a φ = b φ := by
  have d (a : (Z × Z → k) →ₗ[k] k) : IsDist (Set.univ ×ˢ Set.univ) fun U => a (U.indicator 1) := fun U U' _ _ d =>
    (congrArg a (Set.indicator_union_of_disjoint d _)).trans (map_add a _ _)
  exact schwartz_ext_indicator a b h fun W t => (d a).ext_prod (d b) (t.of_sub (by simp)) fun U U' t t' _ => e U U' t t'

lemma test_pre {g : Y → Z} (h : IsHomeomorph g) {U} (t : IsTest .univ U) : IsTest .univ (g ⁻¹' U) :=
  AffineCocycles.test_preimage h (Set.subset_univ _) t

variable {p : ℕ} {P : Set (Pl E)} {χ : Eˣ →* k} (κ : Kron p 1 P χ) (j : (J → Af E) ≃ₜ Z) {s : List (Vx E J)}

lemma exists_I (s) : ∃ I : (Z → k) →ₗ[k] k, (aff J P χ).allowed s → ∀ U, IsTest .univ U → I (U.indicator 1) = κ.c J s (j ⁻¹' U) := by
  by_cases a : (aff J P χ).allowed s
  · have d : IsDist .univ fun U => κ.c J s (j ⁻¹' U) := fun U U' t t' d =>
      (κ.cocycle J).dist s a _ _ (test_pre j.isHomeomorph t) (test_pre j.isHomeomorph t') (d.preimage _)
    obtain ⟨I, hI⟩ := d.exists_linear (R := k)
    obtain ⟨I', rfl⟩ := I.exists_extend
    exact ⟨I', fun _ => hI⟩
  · exact ⟨0, fun h => (a h).elim⟩

def I (s : List (Vx E J)) : (Z → k) →ₗ[k] k := (exists_I κ j s).choose

lemma I_ind (a : (aff J P χ).allowed s) {U} (t : IsTest .univ U) : I κ j s (U.indicator 1) = κ.c J s (j ⁻¹' U) :=
  (exists_I κ j s).choose_spec a U t

lemma homeo_conj {g : (J → Af E) → J → Af E} (hg : IsHomeomorph g) {g' : Z → Z} (e : ∀ y, j (g y) = g' (j y)) : IsHomeomorph g' := by
  rw [show g' = j ∘ g ∘ j.symm from funext fun z => by simp [e]]
  exact j.isHomeomorph.comp (hg.comp j.symm.isHomeomorph)

lemma allowed_sym (a : (aff J P χ).allowed s) {g} (m : g ∈ (aff J P χ).sym) : (aff J P χ).allowed (s.map g.1) := by
  refine List.forall_mem_map.2 fun u hu => List.forall_mem_map.2 fun v hv => ?_
  rcases m with ⟨γ, rfl⟩ | ⟨t, rfl⟩
  · have := (actRat_mem_along γ _ _).2 (a u hu v hv)
    rwa [actRat_sub] at this
  · simpa using a u hu v hv

lemma I_sym (a : (aff J P χ).allowed s) (h : IsSch φ) {g} (m : g ∈ (aff J P χ).sym) (g' : Z → Z) (e : ∀ y, j (g.2.1 y) = g' (j y)) :
    I κ j s (fun z => φ (g' z)) = g.2.2 * I κ j (s.map g.1) φ := by
  have hg := (AffineCocycles.good_aff.sym g m).1
  refine schwartz_ext_indicator (I κ j s ∘ₗ LinearMap.funLeft k k g') (g.2.2 • I κ j (s.map g.1)) h fun U t => ?_
  have t' := test_pre (homeo_conj j hg e) t
  refine (I_ind κ j a t').trans ?_
  rw [LinearMap.smul_apply, I_ind κ j (allowed_sym a m) t, ← (κ.cocycle J).sym g m s _ a (test_pre j.isHomeomorph t'),
    show j ⁻¹' (g' ⁻¹' U) = g.2.1 ⁻¹' (j ⁻¹' U) from Set.ext fun y => by simp [e], Set.image_preimage_eq _ hg.surjective, smul_eq_mul]

lemma I_tr (a : (aff J P χ).allowed s) (h : IsSch φ) (t : Kron.Rat E J) (g' : Z → Z) (e : ∀ y, j (pt P t + y) = g' (j y)) :
    I κ j s (fun z => φ (g' z)) = I κ j (s.map (Prod.map id (t + ·))) φ :=
  (I_sym κ j a h (.inr ⟨t, rfl⟩) g' e).trans (one_mul _)

lemma I_act (a : (aff J P χ).allowed s) (h : IsSch φ) (γ : GL J E) (g' : Z → Z) (e : ∀ y, j (act P γ y) = g' (j y)) :
    I κ j s (fun z => φ (g' z)) = χ γ.det * I κ j (s.map (Prod.map (actVx γ) (actRat γ))) φ := I_sym κ j a h (.inl ⟨γ, rfl⟩) g' e

lemma I_closed (a : (aff J P χ).allowed s) (h : IsSch φ) : cob (I κ j · φ) s = 0 := by
  have e (φ : Z → k) (s : List (Vx E J)) (c : _ → (Z → k) →ₗ[k] k) (c') (h : ∀ t ⊆ s, c t φ = c' t) : cob c s φ = cob c' s := by
    induction s generalizing c c' with
    | nil => rfl
    | cons x s ih => rw [cob, cob, LinearMap.sub_apply, h s (by simp), ih _ _ fun t m => h _ (List.cons_subset_cons x m)]
  rw [← e φ s (I κ j) _ fun _ _ => rfl]
  exact schwartz_ext_indicator _ 0 h fun U t => (e _ s _ _ fun r m => I_ind κ j (AffineCocycles.good_aff.allowed a m) t).trans
    ((κ.cocycle J).closed s _ a (test_pre j.isHomeomorph t))

lemma I_supp (a : (aff J P χ).allowed s) (h : IsSch φ) (h' : IsSch ψ) (e : ∀ y ∈ (aff J P χ).supp s, φ (j y) = ψ (j y)) :
    I κ j s φ = I κ j s ψ := by
  rw [← sub_eq_zero, ← map_sub]
  exact schwartz_linearMap_ext_indicator _ 0 (schwartz_sub h h') fun U t => (I_ind κ j a t.univ).trans <|
    (κ.cocycle J).supp s _ a (test_pre j.isHomeomorph t.univ) (Set.disjoint_left.2 fun y m m' => t.sub m (sub_eq_zero.2 (e y m')))

variable (P)

scoped instance : LocallyCompactSpace (half P) := (isClosed_half P).locallyCompactSpace

def hl : Af E →ₗ[E] half P where
  toFun a := ⟨idem P * a, show _ = _ by rw [← mul_assoc, idem_mul_self]⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' c _ := Subtype.ext (Algebra.mul_smul_comm c _ _)

def sp : Af E ≃ₜ half P × half Pᶜ where
  toFun a := (hl P a, hl Pᶜ a)
  invFun y := y.1.1 + y.2.1
  left_inv a := show idem P * a + idem Pᶜ * a = a by rw [← add_mul, idem_add_compl, one_mul]
  right_inv := by
    rintro ⟨⟨x, hx : _ = _⟩, l, h : _ = _⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show idem P * (x + l) = x
      linear_combination hx - h + l * idem_add_compl P
    · show idem Pᶜ * (x + l) = l
      linear_combination h - hx + x * idem_add_compl P
  continuous_toFun := ((continuous_const.mul continuous_id).subtype_mk _).prodMk ((continuous_const.mul continuous_id).subtype_mk _)
  continuous_invFun := continuous_subtype_val.fst'.add continuous_subtype_val.snd'

lemma hl_pt_eq_fst_smul (t : Kron.Rat E J) (i) : hl P (pt P t i) = t.1 i • 1 :=
  Subtype.ext ((pt_x P t i).trans ((mul_comm _ _).trans (Algebra.smul_def _ _).symm))
lemma hl_compl_pt_eq_snd_smul (t : Kron.Rat E J) (i) : hl Pᶜ (pt P t i) = t.2 i • 1 :=
  Subtype.ext ((pt_l P t i).trans ((mul_comm _ _).trans (Algebra.smul_def _ _).symm))
lemma halfLine_pair (f : J → E) (y) : hl P (pair f y) = ∑ i, f i • hl P (y i) := by
  simp only [pair, map_sum, ← Algebra.smul_def, map_smul]
lemma hl_act_eq_sum_inv (γ : GL J E) (y i) : hl P (act P γ y i) = ∑ n, γ⁻¹.val n i • hl P (y n) :=
  (Subtype.ext (act_x P γ y i)).trans (halfLine_pair P _ y)
lemma hl_compl_act_eq_sum (γ : GL J E) (y i) : hl Pᶜ (act P γ y i) = ∑ n, γ.val i n • hl Pᶜ (y n) :=
  (Subtype.ext (act_l P γ y i)).trans (halfLine_pair Pᶜ _ y)

end ArtinAllFields.SphereSpectrum.PerfectRings.FayIdentity
