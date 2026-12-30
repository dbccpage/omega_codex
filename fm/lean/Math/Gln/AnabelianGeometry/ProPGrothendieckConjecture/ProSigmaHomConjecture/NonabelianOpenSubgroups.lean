import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.CurveOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Example
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck IntermediateField
variable {K K' Ω : Type} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Algebra K' Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L))
def klJ : Set (Ge L) := {s | ∃ V, IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap L Ω) ∉ C ∧ ∀ x ∈ V, V.valuation (s.1 x - x) < 1}
theorem klI {U : Subgroup (Ge L)} : (∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → ∀ s : Ge L, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U) ↔ klJ L C ⊆ U :=
  ⟨fun h s ⟨V, a, b, c⟩ => h V a b s c, fun h V a b _ c => h ⟨V, a, b, c⟩⟩
variable {L C}
theorem klS {t u : Ge L} (s : Ω ≃ₐ[L] Ω) (e : u.1 = s * t.1 * s⁻¹) : t ∈ klJ L C → u ∈ klJ L C := fun ⟨V, a, b, c⟩ => ⟨_, pl_comap_algEquiv L a s⁻¹, by rwa [comap_algEquiv_comap_algebraMap_eq], fun x m => by
  rw [valuation_comap_algEquiv_lt_one_iff, map_sub, e, ← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  exact c _ m⟩
theorem klR {M : IntermediateField K' Ω} [Algebra.IsAlgebraic M Ω] (a : ∀ x : Ω, IsAlgebraic K' x ↔ IsAlgebraic K x) (i : L →+* M) (e : ∀ x, (i x).1 = x) : ∃ ρ : Ge M →* Ge L, Continuous ρ ∧
    Function.Injective ρ ∧ (∀ t x, (ρ t).1 x = t.1 x) ∧ ρ ⁻¹' klJ L C = klJ M {W | W.comap i ∈ C} ∧ ∀ s : Ge L, (∀ x ∈ M, s.1 x = x) → s ∈ ρ.range := by
  let r : (Ω ≃ₐ[M] Ω) →* Ω ≃ₐ[L] Ω := .mk' (fun g => .ofRingEquiv (f := g.toRingEquiv) fun x => show g x.1 = x.1 from e x ▸ g.commutes (i x)) fun _ _ => rfl
  refine ⟨(r.comp (Ge M).subtype).codRestrict _ fun g x => g.2 ⟨x, (a _).2 x.2⟩, ((continuous_galois_monoidHom_of_apply_eq r fun _ _ => rfl).comp continuous_subtype_val).subtype_mk _, fun s t o => Subtype.ext (AlgEquiv.ext
    (AlgEquiv.ext_iff.1 (congrArg Subtype.val o) :)), fun _ _ => rfl, Set.ext fun t => exists_congr fun V => and_congr (and_congr_right fun _ => forall_congr' fun x => imp_congr_left (a x).symm)
      (and_congr_left' (not_congr (iff_of_eq (congrArg (· ∈ C) (ValuationSubring.ext _ _ fun x => iff_of_eq (congrArg (· ∈ V) (e x).symm)))))), fun s o =>
        ⟨⟨.ofRingEquiv (f := s.1.toRingEquiv) fun x => o x x.2, fun x => s.2 ⟨x, (a _).1 x.2⟩⟩, rfl⟩⟩
variable [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω]
theorem klP (p : ℕ) [h : Fact p.Prime] : MaxProPUnramifiedKernel L C p = primeSetResidualKernel {p} (klJ L C) := congrArg sInf (Set.ext fun U => and_congr_right fun _ => and_congr_right fun o => and_congr
  ⟨fun ⟨_, e⟩ q u v => (Nat.prime_dvd_prime_iff_eq u h.1).1 (u.dvd_of_dvd_pow (e ▸ v)), fun a => have := compactSpace_Ge L; have := U.quotient_finite_of_isOpen o
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Subgroup.index_ne_zero_of_finite (a _)⟩⟩ (klI L C))
omit [CharZero K] [IsAlgClosed Ω] in
theorem klO {M : IntermediateField K Ω} (f : M.FG) : ∃ H : Subgroup (Ω ≃ₐ[L] Ω), IsOpen (H : Set (Ω ≃ₐ[L] Ω)) ∧ ∀ s ∈ H, ∀ x ∈ M, s x = x := let ⟨S, m⟩ := f
  ⟨_root_.fixingSubgroup _ (M : Set Ω), Subgroup.isOpen_of_mem_nhds _ ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun s o x => (m.ge.trans (adjoin_le_iff.2 o : _ ≤ (RingHom.eqLocusField s.toRingEquiv.toRingHom
    (.id Ω)).toIntermediateField (s.restrictScalars K).commutes)) x.2⟩), fun s o x u => o ⟨x, u⟩⟩
theorem klF {M : IntermediateField K Ω} (h : L ≤ M) (f : M.FG) (c : C.Finite) : {W : ValuationSubring M | W.comap (inclusion h : L →+* M) ∈ C}.Finite := by
  obtain ⟨H, o, w⟩ := klO (L := L) f
  have := isGalois_of_isAlgClosed_of_charZero L
  have := H.quotient_finite_of_isOpen o
  choose O r using ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (M := L) (KK := Ω)
  refine (c.biUnion fun A _ => Set.finite_range fun g : _ ⧸ H => ((O A).comap (g.out : Ω →+* Ω)).comap (algebraMap M Ω)).subset fun W m => Set.mem_biUnion m ?_
  obtain ⟨V, rfl⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := Ω) W
  obtain ⟨g, e⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ V _ (r _).symm
  obtain ⟨s, u⟩ := QuotientGroup.mk_out_eq_mul H g
  refine ⟨g, ValuationSubring.ext _ _ fun x => .trans (iff_of_eq (congrArg (· ∈ O _) ?_)) (e x)⟩
  exact (DFunLike.congr_fun u x.1).trans (congrArg g (w s s.2 x x.2))
omit [CharZero K] [IsAlgClosed Ω] in
theorem klT : Algebra.trdeg K L = Algebra.trdeg K Ω := by rw [← trdeg_add_eq K L (A := Ω), trdeg_eq_zero (R := L), add_zero]
theorem klG {p : ℕ} [Fact p.Prime] (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (s : IsSubPadic p K) (n : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} (klJ L C)) {U : Subgroup (Ge L)}
    (o : IsOpen (U : Set (Ge L))) : ∃ x ∈ U, ∃ y ∈ U, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} (klJ L C) := by
  obtain ⟨A, le, al, a⟩ : ∃ A ≤ L, Algebra.IsAlgebraic K A ∧ ∀ x ∈ L, IsAlgebraic K x → x ∈ A := ⟨L ⊓ algebraicClosure K Ω, inf_le_left,
    ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩, fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
  obtain ⟨M, m⟩ : ∃ M : IntermediateField A Ω, M.restrictScalars K = L := ⟨extendScalars le, rfl⟩
  subst m
  have : Algebra.IsAlgebraic M Ω := ‹Algebra.IsAlgebraic (M.restrictScalars K) Ω›
  obtain ⟨ρ, r1, r2, -, r3, r4⟩ := klR (L := M.restrictScalars K) (C := C) (M := M) (fun x => ⟨(·.restrictScalars K), (·.tower_top A)⟩) (.id _) fun _ => rfl
  have r5 : Function.Surjective ρ := fun s => r4 s fun x u => s.1.commutes ⟨x, u⟩
  have := compactSpace_Ge M
  have := compactSpace_Ge (M.restrictScalars K)
  have : (primeSetResidualKernel {p} (klJ _ C)).Normal := ⟨fun x u g => Subgroup.mem_sInf.2 fun U v => v.1.1 _ (Subgroup.mem_sInf.1 u U v) g⟩
  obtain ⟨G, _, _, _, _, j, j1, j2, j3⟩ := mvQ this (by rw [primeSetResidualKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  have k : (j.comp ρ).ker = MaxProPUnramifiedKernel M C p := (klP (L := M) (C := C) p).symm ▸ (SetLike.ext fun t => (SetLike.ext_iff.1 j3 (ρ t)).trans ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x)
    (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩ : (j.comp ρ).ker = primeSetResidualKernel {p} (klJ M C))
  have q : IsStableUnramifiedProPQuotient M C p (j.comp ρ) := ⟨j1.comp r1, j2.comp r5, k.ge, k ▸ normal_map_Nu M C p⟩
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt M q
  have e : ∀ x y, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} (klJ _ C) ↔ j x * j y ≠ j y * j x := fun x y => by simp [← j3, mul_inv_eq_iff_eq_mul]
  have nb : ∃ x y : G, x * y ≠ y * x := let ⟨x, y, u⟩ := n; ⟨_, _, (e x y).1 u⟩
  have : Algebra.EssFiniteType K M := essFiniteType_iff.2 f
  obtain ⟨b1, -, b2⟩ := curveProP_openSubgroups_holds p G A Ω M C _ ⟨essFiniteType_iff.1 (.of_comp K A M), by rw [← d, klT, klT, ← trdeg_add_eq K A, trdeg_eq_zero (R := K), zero_add],
    bot_unique fun x u => ⟨⟨x, a _ x.2 ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).restrictScalars K)⟩, rfl⟩, ‹_›, c⟩ q
  have := (algebraicClosure.isAlgClosure A Ω).isAlgClosed
  have := Algebra.IsAlgebraic.trans K A (algebraicClosure A Ω)
  obtain ⟨b3, _⟩ := b2 (emb p _ K s).1 k nb
  obtain ⟨_, ⟨x, u, rfl⟩, _, ⟨y, v, rfl⟩, w⟩ := klC b1 b3 nb (U := U.map j) ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (j1.isClosedMap.isQuotientMap j1 j2)).isOpenMap _ o)
  exact ⟨x, u, y, v, (e x y).2 w⟩
end ProPGrothendieck
