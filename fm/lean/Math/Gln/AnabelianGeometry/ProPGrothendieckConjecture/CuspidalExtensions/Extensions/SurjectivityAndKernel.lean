import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.MovingCusp.TameInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.MovingCusp.ChangeOfMarking
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.QuotientExtension

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.MarkedLine IntermediateField
variable {p : ℕ} [Fact p.Prime] {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] {B F E P E' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Pf F]
  [Group E] [TopologicalSpace E] [Pf E] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] {n : ℕ} {y : Fin n → F} {x : Fin (n + 1) → P} {ξ : ℕ → κ} {b : Fin n → k}
  (S : MarkedPuncturedLine p y ξ b) (inf : ∃ s : S.Ω ≃ₐ[S.M] S.Ω, ¬ IsOfFinOrder (ck p s)) {ζ : ℕ → S.Ω} {a : Fin (n + 1) → S.M} (T : MarkedPuncturedLine p x ζ a) (a1 : ∀ i, a i.castSucc = algebraMap k S.M (b i)) (a2 : a (Fin.last n) = S.z)
  {χ : B →* ℤ_[p]ˣ} {M : Mx χ 0 n F E} {r : (S.Ω ≃ₐ[S.M] S.Ω) →* E} (A : AddedCusp M r P E') (r1 : Continuous r) (hχ : ∀ s, (χ (M.π (r s)) : ℤ_[p]) = ck p s) (mk : ProPGrothendieck.IsProPPuncturedSphereGroup p x) (my : ProPGrothendieck.IsProPPuncturedSphereGroup p y)
  (hx : x (Fin.last n) = A.N.S.c (Fin.last n) (ofAdd 1)) (hy : ∀ i, A.φ (x i.castSucc) = y i) (hT : ∀ e, T.IsGaloisActionOnMarkedLine (A.N.π e) (KernelConj A.N e))
include a1 a2 hχ mk my hx hy hT
omit [IsAlgClosure k κ] in
theorem exists_root_Km_of_extension : (∀ s, PreservesMarks p y (KernelConj M (r s)) (ck p s)) ∧ (∀ s ∈ Ge S.M, ∀ i i' j k, MarkIndicesDistinct i i' j k → ka p y i i' j k (KernelConj M (r s)) = 0) ∧
    ∀ j k' l, IsMarkDifferenceCharacter p y j k' l → ∃ (c : k) (R : ℕ → S.Ω), c ≠ 0 ∧ (∀ m, R m ^ p ^ m = (S.z - algebraMap k _ (b j)) / (S.z - algebraMap k _ (b k')) * algebraMap k _ c) ∧
      ∀ (u : Ge S.M) q, M.j q = r u → Km p ζ (l q).toAdd u.1 R := by
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic S.ag
  have h1 : A.φ (x (Fin.last n)) = 1 := hx ▸ A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
  obtain ⟨Y, hY⟩ := markedLineOuterActionExists_holds p P _ x mk A.N.S.pro _ _ _ _ T
  have kq := (kq_holds p P _ x mk A.N.S.pro _ _ _ _ T).2
  have pp := fun m => pow_pos (Fact.out : p.Prime).pos m
  choose c c1 c2 c3 c4 using fun s => show ∃ c : MulAut P, T.IsGaloisActionOnMarkedLine s c ∧ PreservesMarks p x c (ck p s) ∧ (∀ q, KernelConj M (r s) (A.φ q) = A.φ (c q)) ∧ (s ∈ Ge S.M → c (x (Fin.last n)) = x (Fin.last n)) by
    obtain ⟨e, rfl, e2, e3⟩ := A.pt s
    obtain ⟨f, f1, f2⟩ := (hY _ _).1 (hT e)
    refine ⟨_, hT e, by rw [← DFunLike.coe_injective f2, ← f1]; exact Y.st f, fun q => M.inj ?_, fun m => A.N.inj ?_⟩
    · rw [j_kernelConj, ← A.fj, ← A.fj, j_kernelConj, ← e2, map_mul, map_mul, map_inv]
    · rw [j_kernelConj, hx, e3, hχ, cyclotomic_eq_one_of_mem_geometricGalois p m]
  have K := fun s => exists_toAdd_eq_ka_of_conj A.φ mk A.N.S.pro my M.S.pro hy h1 (continuous_kernelConj_apply M continuous_const continuous_id) (c3 s) (c2 s)
  refine ⟨fun s => (K s).1, fun s m i i' j k' o => ?_, fun j k' l f => ?_⟩
  · have o' : MarkIndicesDistinct i.castSucc i'.castSucc j.castSucc k'.castSucc := by simpa [MarkIndicesDistinct] using o
    obtain ⟨R, R1, R2⟩ := kq _ _ _ _ o'
    rw [(K s).2.1 _ _ _ _ o]
    refine hasKummerValue_unique T.ep (fun m e => crossRatio_ne_zero_of_markIndicesDistinct T.inj o' ((map_eq_zero (algebraMap _ S.Ω)).1 (by rw [← R1 m, e, zero_pow (pp m).ne']))) (R2 s _ (c1 s)) fun i => ?_
    rw [map_zero, ZMod.val_zero, pow_zero, one_mul]
    refine (hs_mem _).1 m _ (.of_pow (pp i) ?_)
    rw [R1, cr, a1, a1, a1, a1, ← map_sub, ← map_sub, ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_div₀]
    exact isAlgebraic_algebraMap (R := k) _
  have h3 := my.1
  obtain ⟨i, i1, i2⟩ : ∃ i, i ≠ j ∧ i ≠ k' := by
    by_contra! o
    have a := o ⟨0, by omega⟩; have b := o ⟨1, by omega⟩; have c := o ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at a b c
    omega
  obtain ⟨R, R1, R2⟩ := kq i.castSucc (Fin.last n) j.castSucc k'.castSucc (by simp [MarkIndicesDistinct, i1, i2, (Fin.castSucc_ne_last _).symm])
  refine ⟨(b i - b k') / (b i - b j), R, div_ne_zero (sub_ne_zero.2 (S.inj.ne i2)) (sub_ne_zero.2 (S.inj.ne i1)), fun m => ?_, fun u q e => ?_⟩
  · rw [R1, cr, a1, a1, a1, a2, mul_div_mul_comm, ← map_sub, ← map_sub, ← map_div₀]; rfl
  · rw [(K u).2.2 (c4 u u.2) (cyclotomic_eq_one_of_mem_geometricGalois p u.2) q (by rw [← e, kernelConj_j_eq_conj]) i j k' l i1 i2 f]
    exact R2 _ _ (c1 u)
include inf r1
omit [IsAlgClosure k κ] in
theorem Io_id_kernelConj : ∀ s ∈ Ge S.M, DifferByInner id (KernelConj M (r s)) :=
  let ⟨h1, h2, _⟩ := exists_root_Km_of_extension S T a1 a2 A hχ mk my hx hy hT
  Io_id_of_ka_eq_zero my M.S.pro S inf ((KernelConj M).comp r) (fun _ => continuous_kernelConj_apply M r1 continuous_const) h1 h2
theorem exists_surjective_lift_ker_eq (h : ∀ s ∈ Ge S.M, M.π (r s) = 1) : ∃ g : Ge S.M →* F, Continuous g ∧ Function.Surjective g ∧ g.ker = S.h.ker ∧ ∀ u, M.j (g u) = r u := by
  obtain ⟨h1, -, h3⟩ := exists_root_Km_of_extension S T a1 a2 A hχ mk my hx hy hT
  obtain ⟨g, g1, g2⟩ := hs_via (r.comp (Ge S.M).subtype) M.j.toMonoidHom (.id F) (r1.comp continuous_subtype_val) M.j.continuous continuous_id (fun s => (M.ex _).1 (h s s.2))
    fun q o => M.inj (o.trans (map_one M.j).symm)
  replace g2 : ∀ u, M.j (g u) = r u := fun u => let ⟨q, e⟩ := (M.ex _).1 (h u u.2); (congrArg M.j (g2 u q e.symm)).trans e
  obtain ⟨g3, g4⟩ := surjective_and_ker_eq_of_Km my M.S.pro S inf T.ep _ h1 g1 (fun s u v e => M.inj (by rw [j_kernelConj, g2, g2, e, map_mul, map_mul, map_inv])) fun j k' l f =>
    let ⟨c, R, c0, R1, R2⟩ := h3 j k' l f; ⟨c, R, c0, R1, fun u => R2 u _ (g2 u)⟩
  exact ⟨g, g1, g3, g4, g2⟩
theorem surjective_and_ker_le (ki : KernelActsThroughProPGroup) [Pf B] [Pf E'] [Pf (S.Ω ≃ₐ[S.M] S.Ω)] (χ1 : Continuous χ) (h : ∀ s, s ∈ Ge S.M ↔ M.π (r s) = 1) (o : ∀ t, ∃ s, M.π (r s) = t) :
    Function.Surjective r ∧ ∀ s, r s = 1 → s ∈ A.Z := by
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_surjective_lift_ker_eq S inf T a1 a2 A r1 hχ mk my hx hy hT fun s => (h s).1
  have h3 := my.1
  obtain ⟨⟨Z, z1, z2, z3, z4⟩, k2⟩ := ki p 0 n B F E _ P E' χ M r A (by omega) χ1 r1
  have : CharZero S.Ω := charZero_of_injective_algebraMap (algebraMap k S.Ω).injective
  have := hs_gal S.M
  have := compactSpace_Ge S.M
  refine ⟨fun e => ?_, fun s e => ?_⟩
  · obtain ⟨s, hs⟩ := o (M.π e)
    obtain ⟨q, hq⟩ := (M.ex (e * (r s)⁻¹)).1 (by simp [hs])
    obtain ⟨u, rfl⟩ := g2 q
    exact ⟨u * s, by rw [map_mul, ← g4, hq, inv_mul_cancel_right]⟩
  lift s to Ge S.M using (h s).2 (by rw [e, map_one])
  have m := S.hk.le (g3.le (M.inj ((g4 s).trans (e.trans (map_one M.j).symm))))
  rw [← z1] at z3 k2 ⊢
  obtain ⟨D, _, _, _, π, p1, p2⟩ := exists_profinite_quotient_ker_eq Z z2 z3
  refine p2.le (by_contra fun ne => ?_)
  obtain ⟨N, i⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := π s)) (Ne.symm ne)
  obtain ⟨V, v1, v2, v3, v4⟩ : ∃ V : Subgroup (S.Ω ≃ₐ[S.M] S.Ω), V.Normal ∧ IsOpen (V : Set (S.Ω ≃ₐ[S.M] S.Ω)) ∧ Z ≤ V ∧ s.1 ∉ V :=
    ⟨N.toSubgroup.comap π.toMonoidHom, inferInstance, N.isOpen.preimage π.continuous, p2.ge.trans (Subgroup.ker_le_comap _ _), fun m => i m rfl⟩
  have uo : IsOpen (V.subgroupOf (Ge S.M) : Set (Ge S.M)) := v2.preimage continuous_subtype_val
  refine v4 (Subgroup.mem_sInf.1 m (V.subgroupOf _) ⟨inferInstance, uo, ?_, fun U u1 u2 t t1 => v3 ?_⟩)
  · have := Subgroup.quotient_finite_of_isOpen _ uo
    obtain ⟨d, hd⟩ := z4 V v2 v3
    have : ((V.subgroupOf (Ge S.M)).map g).Normal := Subgroup.Normal.map inferInstance g g2
    obtain ⟨c, hc⟩ := M.S.pro ⟨(V.subgroupOf (Ge S.M)).map g, (MonoidHom.isOpenQuotientMap_of_isQuotientMap (g1.isClosedMap.isQuotientMap g1 g2)).isOpenMap _ uo⟩
    refine IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun u => ⟨c + d, ?_⟩)
    obtain ⟨v, v5, v6⟩ := ((V.subgroupOf (Ge S.M)).map g).pow_index_mem (g u)
    have e1 : r (v⁻¹ * u ^ p ^ c :) = 1 := by rw [← g4, map_mul g, map_inv, map_pow, v6, ← hc, inv_mul_cancel, map_one]
    have e2 := (V.subgroupOf r.ker).pow_index_mem ⟨_, e1⟩
    rw [show (V.subgroupOf r.ker).index = p ^ d from hd] at e2
    rw [pow_add, pow_mul, ← QuotientGroup.mk_pow, ← mul_inv_cancel_left v (u ^ _), QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff v).2 v5, one_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact e2
  obtain ⟨w, w1, w2, c, al, u3⟩ := exists_generator_valuation_sub_algebraic_lt_one T.ep S.gen S.tr u1
  obtain ⟨-, -, f, -, -, f1, f2, -⟩ := exists_generator_In_Pz_ck inf T.ep w1 w2 al u1 u3
  refine k2 t f (by rw [← g4, show g t = 1 from g3.ge (S.hk.ge (Subgroup.mem_sInf.2 fun Y y => y.2.2.2 U u1 u2 t t1)), map_one]) (fun o => f2 (hχ f ▸ (Units.coeHom _).isOfFinOrder o)) fun W d n1 n2 n3 => ?_
  refine conj_mul_pow_inv_mem_of_rootsOfUnity (fun m m0 => by simpa using (hasValueAtPlace_algebraMap_const (m : k)).one u1 (Nat.cast_ne_zero.2 m0)) ((((ti_holds₂ p k _ _ w _ w1 w2 T.ep).2.1 U u1).2 t).2 t1) t1 f1 n2 (W.isClosed_of_isOpen n1)
    (pow_pos (Fact.out : p.Prime).pos d) n3 fun η e => ?_
  rw [hχ]
  exact cyclotomicCharacter.spec p f.toRingEquiv η e
end ProPGrothendieck.CuspidalExtension
