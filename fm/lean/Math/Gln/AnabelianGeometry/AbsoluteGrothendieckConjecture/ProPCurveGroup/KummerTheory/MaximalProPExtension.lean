import Mathlib.Topology.Algebra.ClopenNhdofOne
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Tactic.Group
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

theorem totallyDisconnectedSpace_quotient_of_isClosed₄ {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [TotallyDisconnectedSpace A] (N : Subgroup A) [N.Normal] (hN : IsClosed (N : Set A)) :
    TotallyDisconnectedSpace (A ⧸ N) := by
  have hI := ProfiniteGrp.closedSubgroup_eq_sInf_open (G := A) ⟨N, hN⟩
  have : TotallySeparatedSpace (A ⧸ N) := by
    rw [totallySeparatedSpace_iff_exists_isClopen]
    intro y y' hyy'
    induction y using QuotientGroup.induction_on with | _ a => ?_
    induction y' using QuotientGroup.induction_on with | _ b => ?_
    have hab : a⁻¹ * b ∉ N := fun h => hyy' (QuotientGroup.eq.2 h)
    obtain ⟨W, hWo, hNW, hW⟩ : ∃ W : Subgroup A, IsOpen (W : Set A) ∧ N ≤ W ∧ a⁻¹ * b ∉ W := by
      by_contra hc
      push Not at hc
      refine hab ?_
      have h1 : a⁻¹ * b ∈ ((⟨N, hN⟩ : ClosedSubgroup A) : Subgroup A) := by
        rw [hI]
        exact Subgroup.mem_sInf.2 fun W hW => hc W hW.1 hW.2
      exact h1
    let U : Set (A ⧸ N) := {q | ∃ f : A, (f : A ⧸ N) = q ∧ a⁻¹ * f ∈ W}
    have hpre : ((↑) : A → A ⧸ N) ⁻¹' U = (fun f => a⁻¹ * f) ⁻¹' (W : Set A) := by
      ext f
      constructor
      · rintro ⟨f', hf', hW'⟩
        have h1 := hNW (QuotientGroup.eq.1 hf')
        have h2 := W.mul_mem hW' h1
        rw [mul_assoc, mul_inv_cancel_left] at h2
        exact h2
      · intro hf
        exact ⟨f, rfl, hf⟩
    refine ⟨U, ?_, ⟨a, rfl, by rw [inv_mul_cancel]; exact W.one_mem⟩, ?_⟩
    · rw [← (QuotientGroup.isQuotientMap_mk N).isClopen_preimage]
      have hcl : IsClopen (W : Set A) := ⟨Subgroup.isClosed_of_isOpen _ hWo, hWo⟩
      rw [hpre]
      exact hcl.preimage (continuous_const_mul a⁻¹)
    · intro hb
      have : b ∈ ((↑) : A → A ⧸ N) ⁻¹' U := hb
      rw [hpre] at this
      exact hW this
  infer_instance

variable (p : ℕ) [Fact p.Prime]

theorem exists_compatible_primitiveRoots (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : ∃ ε : ℕ → k, Eps p ε := by
  have hp : p.Prime := Fact.out
  have : NeZero (p : k) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p k)
    (Polynomial.degree_cyclotomic_pos p _ hp.pos).ne'
  have hζ : IsPrimitiveRoot ζ p := Polynomial.isRoot_cyclotomic_iff.1 hz
  choose R hR using fun a : k => IsAlgClosed.exists_pow_nat_eq a hp.pos
  have h1 : ∀ n : ℕ, (R^[n] ζ) ^ p ^ n = ζ := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', pow_succ', pow_mul, hR, ih]
  refine ⟨fun n => Nat.casesOn n 1 fun m => R^[m] ζ, fun e => ?_⟩
  cases e with
  | zero => exact ⟨by simp, hζ.pow_eq_one⟩
  | succ e =>
    refine ⟨?_, ?_⟩
    · show IsPrimitiveRoot (R^[e] ζ) (p ^ (e + 1))
      rw [← orderOf_eq_prime_pow (x := R^[e] ζ) (by rw [h1]; exact hζ.ne_one hp.one_lt)
        (by rw [pow_succ, pow_mul, h1, hζ.pow_eq_one])]
      exact IsPrimitiveRoot.orderOf _
    · show (R^[e + 1] ζ) ^ p = R^[e] ζ
      rw [Function.iterate_succ_apply', hR]

variable {k : Type} [Field k] {M : Type} [Field M] [Algebra k M] {Ω : Type} [Field Ω] [Algebra M Ω]

def maxProPUnramifiedFixingSubgroup (S : Finset (Place k M)) : Subgroup (Ω ≃ₐ[M] Ω) where
  carrier := {γ | FixesMaxProPUnramifiedExtension p S γ}
  one_mem' := fun N _ _ _ _ => N.one_mem
  mul_mem' := fun ha hb N a b c d => N.mul_mem (ha N a b c d) (hb N a b c d)
  inv_mem' := fun ha N a b c d => N.inv_mem (ha N a b c d)

theorem I_normal (S : Finset (Place k M)) : (maxProPUnramifiedFixingSubgroup (Ω := Ω) p S).Normal :=
  ⟨fun _ h g N a b c d => a.conj_mem _ (h N a b c d) g⟩

def isUnramifiedPExtensionSubgroup (S : Finset (Place k M)) (N : Subgroup (Ω ≃ₐ[M] Ω)) : Prop := N.Normal ∧
  IsOpen (N : Set (Ω ≃ₐ[M] Ω)) ∧ (∃ e : ℕ, N.index = p ^ e) ∧
  ∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), V ∉ S → Ine V O δ → δ ∈ N

theorem maxProPUnramifiedFixingSubgroup_eq (S : Finset (Place k M)) : (maxProPUnramifiedFixingSubgroup (Ω := Ω) p S : Set (Ω ≃ₐ[M] Ω)) =
    ⋂ N : {N : Subgroup (Ω ≃ₐ[M] Ω) // isUnramifiedPExtensionSubgroup p S N}, (N.1 : Set (Ω ≃ₐ[M] Ω)) := by
  ext γ
  rw [Set.mem_iInter]
  exact ⟨fun h N => h N.1 N.2.1 N.2.2.1 N.2.2.2.1 N.2.2.2.2, fun h N a b c d => h ⟨N, a, b, c, d⟩⟩

theorem isClosed_maxProPUnramifiedFixingSubgroup (S : Finset (Place k M)) : IsClosed (maxProPUnramifiedFixingSubgroup (Ω := Ω) p S : Set (Ω ≃ₐ[M] Ω)) := by
  rw [maxProPUnramifiedFixingSubgroup_eq]
  exact isClosed_iInter fun N => Subgroup.isClosed_of_isOpen _ N.2.2.1

theorem gd_inf_of_gd {S : Finset (Place k M)} {N N' : Subgroup (Ω ≃ₐ[M] Ω)} (h : isUnramifiedPExtensionSubgroup p S N) (h' : isUnramifiedPExtensionSubgroup p S N') :
    isUnramifiedPExtensionSubgroup p S (N ⊓ N') := by
  obtain ⟨a, b, ⟨e, c⟩, d⟩ := h
  obtain ⟨a', b', ⟨e', c'⟩, d'⟩ := h'
  refine ⟨inferInstance, b.inter b', ?_, fun V O δ h1 h2 => ⟨d V O δ h1 h2, d' V O δ h1 h2⟩⟩
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (c ▸ Subgroup.relIndex_dvd_index_of_normal N N')
  exact ⟨i + e', by rw [← Subgroup.relIndex_mul_index (inf_le_right : N ⊓ N' ≤ N'), Subgroup.inf_relIndex_right,
    hi, c', pow_add]⟩

theorem exists_isUnramifiedPExtensionSubgroup_subset [IsGalois M Ω] (S : Finset (Place k M)) {W : Set (Ω ≃ₐ[M] Ω)} (hW : IsOpen W)
    (h : ∀ γ : Ω ≃ₐ[M] Ω, FixesMaxProPUnramifiedExtension p S γ → γ ∈ W) :
    ∃ N : Subgroup (Ω ≃ₐ[M] Ω), isUnramifiedPExtensionSubgroup p S N ∧ ∀ γ ∈ N, γ ∈ W := by
  have : Nonempty {N : Subgroup (Ω ≃ₐ[M] Ω) // isUnramifiedPExtensionSubgroup p S N} :=
    ⟨⊤, inferInstance, isOpen_univ, ⟨0, by simp⟩, fun _ _ _ _ _ => trivial⟩
  obtain ⟨N, hN⟩ := hW.isClosed_compl.isCompact.elim_directed_family_closed
    (fun N : {N : Subgroup (Ω ≃ₐ[M] Ω) // isUnramifiedPExtensionSubgroup p S N} => (N.1 : Set (Ω ≃ₐ[M] Ω)))
    (fun N => Subgroup.isClosed_of_isOpen _ N.2.2.1)
    (by
      rw [← maxProPUnramifiedFixingSubgroup_eq, Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      exact fun γ hγ => hγ.1 (h γ hγ.2))
    (fun N N' => ⟨⟨N.1 ⊓ N'.1, gd_inf_of_gd p N.2 N'.2⟩, fun _ h => h.1, fun _ h => h.2⟩)
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem] at hN
  exact ⟨N.1, N.2, fun γ hγ => by_contra fun h1 => hN γ ⟨h1, hγ⟩⟩

theorem proP_curveGroup [IsGalois M Ω] {S : Finset (Place k M)} {F : Type} [Group F] [TopologicalSpace F]
    {π : (Ω ≃ₐ[M] Ω) →* F} (hπ : Grp p S π) : ProP p F := by
  intro N hN _
  obtain ⟨N0, ⟨-, -, ⟨e, he⟩, -⟩, h⟩ := exists_isUnramifiedPExtensionSubgroup_subset p S (W := π ⁻¹' N) (hN.preimage hπ.1) fun γ hγ => by
    show π γ ∈ N
    rw [(hπ.2.2 γ).2 hγ]
    exact N.one_mem
  have h1 : (N.comap π).index ∣ N0.index := Subgroup.index_dvd_of_le h
  rw [Subgroup.index_comap_of_surjective _ hπ.2.1, he] at h1
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 h1
  exact ⟨i, hi⟩

theorem exists_factor_curveGroup_of_inertia_trivial [IsGalois M Ω] {S : Finset (Place k M)} {F : Type} [Group F] [TopologicalSpace F] [T2Space F]
    {π : (Ω ≃ₐ[M] Ω) →* F} (hπ : Grp p S π) {P : Type} [Group P] [Finite P] {e : ℕ} (hP : Nat.card P = p ^ e)
    (χ : (Ω ≃ₐ[M] Ω) →* P) (hχ : IsLocallyConstant χ)
    (h : ∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), V ∉ S → Ine V O δ → χ δ = 1) :
    ∃ t : F →* P, IsLocallyConstant t ∧ ∀ γ : Ω ≃ₐ[M] Ω, t (π γ) = χ γ := by
  have hker : π.ker ≤ χ.ker := fun γ hγ => by
    refine (hπ.2.2 γ).1 hγ χ.ker inferInstance (hχ.isOpen_fiber 1) ?_ h
    have h1 : χ.ker.index ∣ p ^ e := by
      rw [Subgroup.index_ker, ← hP]
      exact Subgroup.card_subgroup_dvd_card _
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 h1
    exact ⟨i, hi⟩
  let q : F →* P := π.liftOfSurjective hπ.2.1 ⟨χ, hker⟩
  have hq : ∀ γ, q (π γ) = χ γ := fun γ => π.liftOfRightInverse_comp_apply _ _ _ γ
  refine ⟨q, fun s => ?_, hq⟩
  rw [← (hπ.1.isClosedMap.isQuotientMap hπ.1 hπ.2.1).isOpen_preimage, ← Set.preimage_comp,
    (funext hq : q ∘ π = χ)]
  exact hχ s

end
end AbsoluteGrothendieck.CurveSurfaceGroup
