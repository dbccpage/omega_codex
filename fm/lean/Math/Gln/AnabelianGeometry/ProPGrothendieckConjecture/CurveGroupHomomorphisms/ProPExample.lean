import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ExtensionExample
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Example

noncomputable section
namespace ProPGrothendieck
def ProPExtensionExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ), p ≠ 2 → 2 ≤ g → ∃ (K Ω Q E : Type) (_ : Field K) (_ : CharZero K) (_ : Field Ω)
    (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) (_ : Group Q) (_ : TopologicalSpace Q)
    (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q) (_ : Group E) (_ : TopologicalSpace E)
    (_ : IsTopologicalGroup E) (_ : T2Space E) (a b : Fin g → Q) (j : Q →* E) (φ : (Ω ≃ₐ[L] Ω) →* E),
    ¬ Function.Surjective φ ∧ Cv L C ∧ IsProPSurfaceGroup p a b ∧ (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ Continuous j ∧ Function.Injective j ∧ j.range.Normal ∧
    Continuous φ ∧ j.range ⊔ φ.range = ⊤ ∧ j.range.comap φ = Ge L ∧ IsOpen (φ.range : Set E) ∧ (∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) ∧
    IsSubPadic p K ∧ ∀ (s : Ω ≃ₐ[L] Ω) (c : Q → Q), (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) →
      ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m →
        om p (c ∘ a) (c ∘ b) l m = (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) * om p a b l m
theorem memip_main : ProPExtensionExample := by
  classical
  intro p _ g h2 hg
  obtain ⟨K, Ω, Q, _, _, _, _, _, _, _, L, _, _, _, _, a, b, h, S, hL, hS, hQ, hB⟩ := exists_quotient_stabilizer_actsBy_cyclotomicCharacter p g h2 hg
  obtain ⟨_, _, -, hP, -⟩ := surfaceQuotientIsProfinite_holds p K Ω Q L ∅ g a b h h2 hL hS hQ
  have := hL.2.2.2.1
  obtain ⟨x, y, n⟩ := mvN hS
  obtain ⟨y, rfl⟩ := hQ.2.1 y
  obtain ⟨O, o, v⟩ := (mem_nhds_induced ..).1 (((isOpen_ne_fun (f := fun w => w * h y * w⁻¹) (g := fun _ => x * h y * x⁻¹) (by fun_prop) continuous_const).preimage hQ.1).mem_nhds
    (x := 1) fun e => n (mul_inv_eq_iff_eq_mul.1 (e.symm.trans (by simp))))
  obtain ⟨T, w⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 o
  obtain ⟨K', L', r, hf, hL', rc, ro, hr, hS'⟩ := exists_finite_constantExtension_curve_containing hL (S ∪ T)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois L Ω := inferInstance
  have hr' : ∀ s x, r s x = s x := fun s x => DFunLike.congr_fun (hr s) x
  have hK : ∀ x : Ω, IsAlgebraic K' x ↔ IsAlgebraic K x := fun x => ⟨fun h => h.restrictScalars K, fun h => h.tower_top K'⟩
  have hG : (Ge L).comap r = Ge L' := Subgroup.ext fun s => by
    rw [Subgroup.mem_comap, mem_Ge_iff_fixes_algebraic, mem_Ge_iff_fixes_algebraic]
    simp only [hK, hr']
  obtain ⟨E, _, _, _, _, j, φ, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ :=
    exists_extensionGroup_of_quotient (Ge L) (Ge_normal₃ L) (isClosed_Ge L) h hQ.1 hQ.2.1 hQ.2.2.2 r rc ro
  let r0 : Ge L' →* Ge L := (r.comp (Ge L').subtype).codRestrict _ fun s => hG.ge s.2
  refine ⟨K', Ω, Q, E, _, inferInstance, _, _, ‹_›, L', ∅, _, _, ‹_›, ‹_›, ‹_›, _, _, ‹_›, ‹_›, a, b, j, φ, fun u => ?_, hL', hS,
    exists_index_openSubgroup_eq_pow_of_proP Fact.out hP, k1, k2, k3, k4, k5, k6.trans hG, k7, fun s hs => k8 s.1 (r0 s) (hQ.2.2.1
      (maxProPUnramifiedKernel_le_comap Fact.out hK r0 ((rc.comp continuous_subtype_val).subtype_mk _) (fun t x => hr' t.1 x) hs)) rfl,
    sp_of_finite_padic_tower p K K', fun s c hc => ?_⟩
  · obtain ⟨s, e⟩ := u (j x)
    have m : r s ∈ Ge L := k6.le ⟨x, e.symm⟩
    exact v (a := ⟨_, m⟩) (w _ fun z q => (hr' s z).trans (s.commutes ⟨z, hS' z (Finset.mem_union_right _ q)⟩))
      (.trans (by simp only [map_mul, map_inv]) (k9 s (x * · * x⁻¹) (by simp [e]) y ((⟨r s, m⟩ : Ge L) * y * (⟨r s, m⟩ : Ge L)⁻¹) (by simp only [Subgroup.coe_mul, Subgroup.coe_inv])))
  rw [← hr s]
  exact hB (r s) (fun x hx => (hr' s x).trans (s.commutes ⟨x, hS' x (Finset.mem_union_left _ hx)⟩)) c (k9 s c hc)
end ProPGrothendieck
