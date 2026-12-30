import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.Main
import Gln.AnabelianGeometry.CoveringTowers.Forms.Germs
import Gln.AnabelianGeometry.CoveringTowers.Forms.Matching
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Cover

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms

variable {K : Type} [Field K] [NumberField K] {p g k : ℕ} [Fact p.Prime] {ι : PadicAlgCl p ≃+* ℂ}
  {ρ : FullRepresentation p g (galoisGroup K)} {X : Level p g k (galoisGroup K)}

variable (ρ) in
structure Inputs : Prop where
  genus : 2 ≤ g
  prime : 4 * g - 1 ≤ p
  cyclotomic : ρ.IsCyclotomic
  metabelian : MetabelianTheorem
  lifting : LiftingTheorem
  reciprocity : ReciprocityStep K p
  germ : GermStep K p
  tate : SatisfiesTate p (galoisGroup K)

def IsWeilFamily (V : Family p X.group) : Prop :=
  ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel → HasWeilGerm X (V N)

theorem exists_notMem_derived (h : Standing ρ X) (U : Cover X) :
    ∃ x : U.subgroup, x.1 ∉ derived U.subgroup 1 := by
  obtain ⟨a, ha, -⟩ := h.liesOver
  obtain ⟨x, hx⟩ := ha (.ofAdd 1)
  obtain ⟨n, hn, -, hU⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (U.isOpenIn.relIndex_ne_zero X.isClosed_kernel) x.2
  refine ⟨⟨_, hU.1⟩, fun hd => ?_⟩
  have : a (x ^ n) = 1 := derived_one_le_ker a ⊤ ((QuotientGroup.eq_one_iff (x ^ n)).1
    (Layer.mk_eq_one_iff.2 (derived_mono U.isOpenIn.le 1 hd)))
  simpa [hx, hn.ne'] using congrFun (congrArg Multiplicative.toAdd this)
    (.inl ⟨0, by have := h.genus; omega⟩)

namespace Inputs

variable (I : Inputs ρ)
include I

theorem isIntegralFamily (h : Standing ρ X) (L : Lift X) : IsIntegralFamily ρ X L.family := by
  obtain rfl | hk := h.depth.eq_or_lt
  · exact (I.metabelian p g _ ρ X h.genus h.prime h.liesOver).1 L
  · exact (I.lifting p g k _ ρ X h.genus h.prime hk h.liesOver).1 L

theorem exists_family (h : Standing ρ X) {π : Form X} (hπ : π.IsEigenform ι ρ) :
    ∃ V, IsIntegralFamily ρ X V ∧ π.Matches ι V ∧ IsWeilFamily V ∧
      ∀ (U : Cover X) (χ : U.subgroup →* PadicAlgCl p) (n : ℕ), IsOpen (χ.ker : Set U.subgroup) →
        χ ≠ 1 → IsIrreducibleCharacter (characterStabilizer χ) n (V.member χ) →
          ∀ i, (π.system.type i).Contains χ → (π.component i).length = 1 := by
  choose R hR hw hred using fun i => I.reciprocity.galois ι _ (π.component i)
  have hI := inductionStep h
  refine ⟨_, isIntegralFamily_inducedFamily I.reciprocity I.cyclotomic hI hπ hR,
    matches_inducedFamily hI hR,
    fun N _ hN => (hasWeilGerm_inducedFamily_iff I.germ _ R (hI.finite _ N hN)).2 fun i _ => hw i,
    fun U χ n hχ hne hirr i hi => ?_⟩
  have h₁ := mt (hred i) (hI.irreducible _ R U χ n hχ hirr i hi)
  have h₂ := π.rank i fun ht => hne <| MonoidHom.ext fun u => by
    obtain ⟨e, v, hv, hi⟩ := hi
    obtain ⟨hu, hi⟩ := hi u
    rw [ht _ (Subgroup.Normal.conj_mem' inferInstance _ (U.isOpenIn.le u.2) e)] at hi
    exact smul_left_injective _ hv (by simpa using hi.symm)
  have h₃ := List.length_pos_of_sum_pos _
    (h₂ ▸ Nat.mul_pos (by have := h.genus; omega) (π.system.dim_pos i))
  rw [List.length_map] at h₃
  omega

theorem isUnimodular {X : Level p g 1 (galoisGroup K)} (h : Standing ρ X) {π : Form X}
    (hπ : π.IsEigenform ι ρ) {V} (hV : IsIntegralFamily ρ X V) (hm : π.Matches ι V) :
    IsUnimodular ρ X V := by
  choose R hR _ using fun i => I.reciprocity.galois ι _ (π.component i)
  exact (determinantStep h V hV).2 ⟨_, R, (hπ.central rfl).1, hasDimensions hR,
    (hasDeterminants_iff I.cyclotomic rfl hR).2 (hπ.central rfl).2, agree_of_matches I.reciprocity hV
      (isIntegralFamily_inducedFamily I.reciprocity I.cyclotomic (inductionStep h) hπ hR) hm
      (matches_inducedFamily (inductionStep h) hR)⟩

theorem isWeilFamily (h : Standing ρ X) {π : Form X} (hπ : π.IsEigenform ι ρ) {V}
    (hV : IsIntegralFamily ρ X V) (hm : π.Matches ι V) : IsWeilFamily V := fun N _ hN => by
  obtain ⟨W, hW, hm', hw, -⟩ := I.exists_family h hπ
  exact agree_of_matches I.reciprocity hW hV hm' hm N hN ▸ hw N hN

theorem isWeilGerm_character (h : Standing ρ X) {V} (hw : IsWeilFamily V) {Θ : ArtinSystem p X} {R}
    (ha : Agree X V (inducedFamily Θ R)) (i : Θ.index) : IsWeilGerm (R i).character := by
  obtain ⟨N, _, hN, hi⟩ := (Θ.type i).exists_isTrivialOn
  exact (hasWeilGerm_inducedFamily_iff I.germ Θ R ((inductionStep h).finite Θ N hN)).1
    (ha N hN ▸ hw N hN) i hi

theorem exists_eigenform_one {X : Level p g 1 (galoisGroup K)} (h : Standing ρ X) {V}
    (hV : IsIntegralFamily ρ X V) (hw : IsWeilFamily V) (hu : IsUnimodular ρ X V) :
    ∃ π : Form X, π.IsEigenform ι ρ ∧ π.Matches ι V := by
  obtain ⟨Θ, R, hs, hd, hdet, ha⟩ := (determinantStep h V hV).1 hu
  exact exists_eigenform I.reciprocity I.cyclotomic (inductionStep h) hV hd ha
    (I.isWeilGerm_character h hw ha) fun _ => ⟨hs, hdet⟩

theorem exists_eigenform_of_ne_one (h : Standing ρ X) {V} (hV : IsIntegralFamily ρ X V)
    (hw : IsWeilFamily V) (hk : k ≠ 1) : ∃ π : Form X, π.IsEigenform ι ρ ∧ π.Matches ι V := by
  obtain ⟨Θ⟩ := (decompositionStep h).exists_system I.tate
  obtain ⟨R, hd, ha⟩ := (decompositionStep h).exists_components Θ V hV
  exact exists_eigenform I.reciprocity I.cyclotomic (inductionStep h) hV hd ha
    (I.isWeilGerm_character h hw ha) hk.elim

theorem exists_lift (h : Standing ρ X) {π : Form X} (hπ : π.IsEigenform ι ρ) :
    ∃ L : Lift X, π.MatchesUpToTwist ι ρ L.family ∧
      ∀ L' : Lift X, π.MatchesUpToTwist ι ρ L'.family → L.Isomorphic L' := by
  obtain ⟨V, hV, hm, -⟩ := I.exists_family h hπ
  obtain rfl | hk := h.depth.eq_or_lt
  · obtain ⟨⟨L, hL, hu⟩, -⟩ := (I.metabelian p g _ ρ X h.genus h.prime h.liesOver).2 V hV
      (I.isUnimodular h hπ hV hm)
    exact ⟨L, ⟨⟨_, I.isIntegralFamily h L, matches_congr hm hL, isGenericTwist_refl _⟩,
      fun _ => matches_congr hm hL⟩,
      fun L' h' => hu L' (agree_of_matches I.reciprocity hV (I.isIntegralFamily h L') hm (h'.2 rfl))⟩
  · obtain ⟨⟨L, hL, hu⟩, -⟩ := (I.lifting p g k _ ρ X h.genus h.prime hk h.liesOver).2 V hV
    exact ⟨L, ⟨⟨V, hV, hm, hL⟩, hk.ne'.elim⟩, fun L' ⟨⟨W, hW, hm', ht⟩, _⟩ => hu L'
      (isGenericTwist_congr ht (agree_of_matches I.reciprocity hW hV hm' hm) fun _ _ _ => rfl)⟩

theorem generically_cuspidal (h : Standing ρ X) {π : Form X} (hπ : π.IsEigenform ι ρ) (U : Cover X) :
    Generically U.subgroup fun χ =>
      ∀ i, (π.system.type i).Contains χ → (π.component i).length = 1 := by
  classical
  obtain ⟨V, hV, hm, -, hc⟩ := I.exists_family h hπ
  obtain ⟨x, hx⟩ := exists_notMem_derived h U
  obtain rfl | hk := h.depth.eq_or_lt
  · obtain rfl := U.eq_top le_rfl
    refine ⟨{x}, by simpa using hx, fun χ hχ hS => ?_⟩
    have hne : χ ≠ 1 := fun e => hS x (by simp) (by simp [e])
    exact hc _ χ _ hχ hne (((I.metabelian p g _ ρ X h.genus h.prime h.liesOver).2 V hV
      (I.isUnimodular h hπ hV hm)).2 χ hχ hne)
  · obtain ⟨S, hS, hirr⟩ := ((I.lifting p g k _ ρ X h.genus h.prime hk h.liesOver).2 V hV).2 U
    exact ⟨insert x S, (Finset.forall_mem_insert ..).2 ⟨hx, hS⟩, fun χ hχ hS => hc U χ _ hχ
      (fun e => hS x (by simp) (by simp [e])) (hirr χ hχ fun y hy => hS y (by simp [hy]))⟩

theorem cuspidal (h : Standing ρ X) {π : Form X} (hπ : π.IsEigenform ι ρ) (hk : k = 1) (i)
    (hi : ¬ (π.system.type i).IsTrivialOn X.kernel) : (π.component i).length = 1 := by
  subst hk
  obtain ⟨V, hV, hm, -, hc⟩ := I.exists_family h hπ
  obtain ⟨χ, hχ, hne, hi⟩ := π.system.exists_contains hi
  exact hc (.top X) χ _ hχ hne (((I.metabelian p g _ ρ X h.genus h.prime h.liesOver).2 V hV
    (I.isUnimodular h hπ hV hm)).2 χ hχ hne) i hi

end Inputs

end MainClauses.AnabelianReciprocity.Tower.Forms
