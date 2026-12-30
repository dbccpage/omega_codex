import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.TameGenerator
import Gln.AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.SecondReduction
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.Part01
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOnCocyclesPart03
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
open FrobeniusOnCocyclesPart06 InertiaInvariants SubspaceTraces TameGenerator MultisetOfRthRoots FrobeniusTraceSecondReduction Polynomial
theorem ppS {ι : Type} (S : Finset ι) (B : ι → Multiset (PadicAlgClosure₃ l)) : pp (∑ i ∈ S, B i) = ∏ i ∈ S, pp (B i) ∧ ∀ n, psm (∑ i ∈ S, B i) n = ∑ i ∈ S, psm (B i) n := by
  induction S using Finset.induction_on with
  | empty => simp [pp, psm]
  | insert a S ha ih => simp [ha, reciprocalPoly_add, psm_add_eq, ih]
theorem f3 (h1 : E1) (h4 : F4) : F3 := by
  intro l p _ ka K _ _ _ hB H Z d f hH hR R Y F r _ T hT hc hY hl hV hTT h0
  obtain ⟨-, -, t3, t4, hZ, -, hF, r1, r2⟩ := id hT
  obtain ⟨r', F', hC⟩ := cs hB hH
  obtain rfl : r = r' := Nat.pow_right_injective hB.1.two_le (hc.symm.trans hC.2.1)
  obtain ⟨m, o, hi, ho', cov, ho⟩ := par h1 hB hH (hZ.subset hl)
  obtain ⟨τ, t1, t2⟩ := h4 l p ka K hB H Z d f hH hR R m _ hZ hl hV ho
  choose k b A b1 b2 b3 b4 using fun i => (hY _ (ho i).1).2
  let e : GeometricCocycles₂ p H Z f →ₗ[PadicAlgClosure₃ l] ∀ i, Fin (k i) → PadicAlgClosure₃ l := LinearMap.pi fun i => (b i)ᵀ.mulVecLin ∘ₗ LinearMap.proj (τ i) ∘ₗ Submodule.subtype _
  have he : Function.Surjective e := fun w => by
    choose L hL using fun i => li (b1 i)
    obtain ⟨z, z1, z2⟩ := t2 fun i => (L i)ᵀ *ᵥ w i
    exact ⟨⟨z, z1⟩, funext fun i => ((tv0 (b2 i)).2 (z2 i)).trans (by rw [mulVec_mulVec, ← transpose_mul, hL, transpose_one, one_mulVec])⟩
  obtain ⟨σ, hσ⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 he)
  have hs : ∀ c, e (σ c) = c := fun c => congrArg (· c) hσ
  have of' : ∀ F n T, IsUnramifiedNormalTower p H H Z f F n → TT p H Z f F T → ∀ i, ∃ j, (j = i → dg p H (o i).out ∣ n) ∧ ∀ z, e z j = 0 → e (T z) i = 0 := fun F n T hT hTT i => by
    obtain ⟨j, u, hu, q⟩ := cov _ (act_ne F⁻¹ (ho i).1) (by rw [below_act]; exact (ho i).2.1)
    refine ⟨j, fun c => ?_, off hB hT hTT (ho j).1 (t1 j) (t1 i) (fun c => ?_) hu q (b2 j) (b2 i)⟩
    · subst c
      have x := kf_fr hB hT (ho j).1 ⟨conj_mem_geometricSubgroup_of_mem (a := F) hu (hT.2.2.1 F hT.2.2.2.2.2.2.1 u hu.1), by
        rw [inv_mul_cancel_right, act_mul, q, ← act_mul, mul_inv_cancel, act_one]⟩
      exact (((h1 l p ka K hB H hH).2 _ (ho j).1).2.2.2.2.1 _ x.1 n x.2).1
    · obtain ⟨w, w1, w2⟩ := t2 fun _ => Pi.single c 1
      exact ⟨w, w1, fun v hv => by simp [w2 j v hv]⟩
  let U := e ∘ₗ T ∘ₗ σ
  have hU : ∀ z, e (T z) = U (e z) := fun z => sub_eq_zero.1 (funext fun i => by
    obtain ⟨j, -, q⟩ := of' F r T hT hTT i
    have := q (z - σ (e z)) (by simp [hs])
    rwa [map_sub, map_sub] at this)
  have hU' : ∀ n z, e ((T ^ n) z) = (U ^ n) (e z) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro z; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hU]
  obtain ⟨D, hD⟩ := cob (p := p) hR
  have tg := fun i => ge_in hB (ho i).1 (mem_inertiaGroupAt_iff.1 (t1 i).2) (t1 i).1
  have dv := cd D e ((injective_iff_map_eq_zero _).2 fun v hv => h0 v fun g hg => by
      have := hD v ⟨g, mem_ge.2 hg⟩⁻¹
      rw [hv, eq_comm] at this
      simpa [du, mulVec_transpose] using sub_eq_zero.1 this) he
    (fun v => funext fun i => ((tv0 (b2 i)).2 fun w hw => by
      show (D v).1 (τ i) ⬝ᵥ w = _
      rw [hD v ⟨_, tg i⟩, sub_dotProduct, dd, hw _ (H.inv_mem (t1 i).1) (in_inv (mem_inertiaGroupAt_iff.1 (t1 i).2)), sub_self, zero_dotProduct]).trans (mulVec_zero _))
    (toLin' (du f F)) T U (fun v => geometricCocycle_ext fun g => by
      have x : F⁻¹ * g * F ∈ GeometricGaloisSubgroup₇ p H := by simpa using conj_mem_geometricSubgroup_of_mem (a := F⁻¹) g.2 (t3 _ (H.inv_mem hF) _ g.2.1)
      rw [hTT, hD v ⟨_, x⟩, hD, toLin'_apply, mulVec_sub, dualRep_mulVec_dualRep_mulVec hR.1 hF x.1, dualRep_mulVec_dualRep_mulVec hR.1 g.2.1 hF]; simp [mul_assoc]) hU
  replace dv := roots.le_of_dvd T.charpoly_monic.ne_zero dv
  rw [roots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero U.charpoly_monic.ne_zero), charpoly_toLin'] at dv
  obtain ⟨X, hX⟩ := Multiset.le_iff_exists_add.1 dv
  have u0 := n0 (nm hB (A := U.charpoly.roots) (fun x hx => FrobeniusOnCocyclesPart01.n2 hH hR hF hTT x (Multiset.mem_of_le dv (Multiset.mem_add.2 (.inr hx)))) r)
  rw [hX, Multiset.map_add, Multiset.map_add, reciprocalPoly_add, reciprocalPoly_add, map_mul, map_mul, mul_comm, ← reciprocalPoly_rootMultiset_eq_expand r1 u0]
  refine Dvd.dvd.mul_right (Eq.dvd (congrArg _ ?_)) _
  have hf : {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ below o.out ∈ R}.Finite := ((hZ.subset hl).biUnion fun V _ => finite_places_above₅ H hH V).subset fun o ho => Set.mem_biUnion ho.2 rfl
  have y : ∀ x ∈ hf.toFinset, 1 ≤ dg p H x.out ∧ 0 ∉ Y x.out ∧ r ∣ dg p H x.out := fun x hx => by
    have q := (hf.mem_toFinset.1 hx).1
    have := (h1 l p ka K hB H hH).2 _ q
    exact ⟨this.2.1.1, fun c => ne_zero_of_isY hR.1 this.1 (hY _ q).2 0 c rfl, (hY _ q).1⟩
  refine (finprod_mem_eq_finite_toFinset_prod _ hf).trans ?_
  rw [Finset.prod_congr rfl fun x hx => (reciprocalPoly_rootMultiset_eq_expand (y x hx).1 (y x hx).2.1).symm, ← (ppS _ _).1]
  refine congrArg pp (inj (fun c => ?_) (zero_not_mem_rt r1 u0) fun n hn => ?_)
  · obtain ⟨x, hx, c⟩ := Multiset.mem_sum.1 c
    exact zero_not_mem_rt (y x hx).1 (y x hx).2.1 c
  rw [(ppS _ _).2, Finset.sum_congr rfl fun x hx => powerSum_rootMultiset (y x hx).1 (y x hx).2.1 n, powerSum_rootMultiset r1 u0]
  by_cases q : r ∣ n
  swap
  · rw [if_neg q]; exact Finset.sum_eq_zero fun x hx => if_neg fun c => q ((y x hx).2.2.trans c)
  rw [if_pos q]
  obtain ⟨j, rfl⟩ := q
  have j1 : 1 ≤ j := Nat.pos_of_mul_pos_left hn
  have d1 : ∀ s, s ≠ ⊤ → dg p H s ∣ r * j → 1 ≤ r * j / dg p H s := fun s a c => Nat.div_pos (Nat.le_of_dvd hn c) ((h1 l p ka K hB H hH).2 _ a).2.1.1
  have fb := (finsum_places_eq_finsum_weighted (A := GeometricGaloisSubgroup₇ p H) (fun s => s ≠ ⊤ ∧ below s ∈ R) (fun s => if dg p H s ∣ r * j then psm (Y s) (r * j / dg p H s) else 0)
    (fun g hg s hs => ⟨⟨act_ne g hs.1, by rw [below_act]; exact hs.2⟩, by
      simp only [frobeniusDegree_act_eq hg]
      exact if_ctx_congr Iff.rfl (fun c => yi h1 hB hH hR.1 hs.1 hg (hY _ hs.1).2 (hY _ (act_ne g hs.1)).2 (d1 s hs.1 c)) fun _ => rfl⟩)
    (fun x => dg p H x.out / r) (fun x hx => (geo h1 hB hH hC x hx.1).2) hf).2
  simp only [← ho'] at fb
  rw [finsum_mem_range hi, finsum_eq_sum_of_fintype] at fb
  replace fb := fb.trans (finsum_mem_eq_finite_toFinset_sum _ hf)
  rw [Nat.mul_div_cancel_left _ r1, psm_map_mul₂, ptr _ j1, trace_pi_eq_sum_trace_blocks, Finset.mul_sum _ _ (_ ^ j), Finset.sum_congr rfl (g := fun i =>
    if dg p H (o i).out ∣ r * j then psm (Y (o i).out) (r * j / dg p H (o i).out) else 0) fun i _ => ?_, fb, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (y x hx).2.2, mul_ite, mul_zero]
  have hT' : IsUnramifiedNormalTower p H H Z f (F ^ j) (r * j) := ⟨hH, le_rfl, t3, t4, hZ, hR, H.pow_mem hF j, hn, actsAsFrobeniusPow_pow_mul r2 j⟩
  have tt := tpw hR.1 hF hTT j
  rw [← pow_mul, ← smul_eq_mul, ← map_smul]
  split_ifs with c
  · rw [b4, TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ _ (d1 _ (ho i).1 c), ← trace_transpose, ← trace_toLin'_eq]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    show (p : PadicAlgClosure₃ l) ^ (r * j) • (U ^ j) (Pi.single i v) i = _ *ᵥ v
    rw [← hs (Pi.single i v), ← hU']
    exact (frobenius_cocycle_at_tame_generator h1 hB hT' tt (ho i).1 (t1 i) c (b2 i) (b3 i) _).trans (congrArg _ ((congrFun (hs _) i).trans (Pi.single_eq_same _ _)))
  · refine (congrArg _ (LinearMap.ext fun v => ?_)).trans (map_zero _)
    show (p : PadicAlgClosure₃ l) ^ (r * j) • (U ^ j) (Pi.single i v) i = 0
    obtain ⟨x, x1, x2⟩ := of' _ _ _ hT' tt i
    rw [← hs (Pi.single i v), ← hU', x2 _ (by rw [hs, Pi.single_eq_of_ne fun q => c (x1 q)]), smul_zero]
theorem _root_.PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.f3Of_holds : CocycleRootsImplication := fun a b _ => f3 a b
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOnCocyclesPart03
