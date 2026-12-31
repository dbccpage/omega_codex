import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateAlgebra
noncomputable section
namespace ArtinSoluble.L.Multivectors.BoundaryHolomorphy
open Filter Topology Chars
open Blk (H twist IsSec Off Frame Fn IsLocal)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {z : Chars G C → ∀ δ : Blocks N A K, Multi δ} {E : Edge p G} {Fr : ∀ v, Frame (K v)}

theorem far_imp {P Q R : ℕ → Chars G ℂ_[p] → Prop} (a : E.Far P) (b : E.Far Q) (h : ∀ n δ, P n δ → Q n δ → R n δ) : E.Far R :=
  fun r r1 => ((a r r1).and (b r r1)).mono fun n k e δ m => h n δ (k.1 e δ m) (k.2 e δ m)

variable (p G) in
theorem exists_torus : ∃ (Q : Type) (_ : CommGroup Q) (_ : TopologicalSpace Q) (_ : IsFiniteZpModule p Q) (_ : IsMulTorsionFree Q) (q : G →ₜ* Q) (s : Q →ₜ* G),
    (∀ x, q (s x) = x) ∧ ∀ g, IsOfFinOrder (g / s (q g)) :=
  let ⟨_, q, s, a, b⟩ := IsFiniteZpModule.exists_torus (p := p) G; ⟨_, _, _, inferInstance, inferInstance, q, s, a, by simp [a, b]⟩

theorem mem_radical [NormedAlgebra ℚ_[p] C] {ϖ : C} (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) {I : Ideal (tateAlg (ball C (.univ : Set G) ‖ϖ‖))}
    {f : tateAlg (ball C (.univ : Set G) ‖ϖ‖)} (h : ∀ χ, (∀ a ∈ I, a.1 χ = 0) → f.1 χ = 0) : f ∈ I.radical := by
  obtain ⟨Q, _, _, _, _, q, s, sec, tor⟩ := exists_torus p G
  let res (χ : ball C (.univ : Set G) ‖ϖ‖) : CommGroup.torsion G →* Cˣ := χ.1.toMonoidHom.comp (Subgroup.subtype _)
  have : ∀ r : Set.range res, ∃ n : ℕ, ∃ a ∈ I, ∀ χ, res χ = r → (f ^ n - a).1 χ = 0 := by
    rintro ⟨_, ξ, rfl⟩
    have aG := affinoid_ball (G := G) (C := C) h1; have aQ := affinoid_ball (G := Q) (C := C) h1
    let j (ψ : ball C (.univ : Set Q) ‖ϖ‖) : ball C (.univ : Set G) ‖ϖ‖ := ⟨ξ * ψ.1.comp q, mul_mem_ball h1 ξ.2 fun _ _ => ψ.2 _ trivial⟩
    let k (χ : ball C (.univ : Set G) ‖ϖ‖) : ball C (.univ : Set Q) ‖ϖ‖ :=
      ⟨ξ.1⁻¹.comp s * χ.1.comp s, fun g _ => mul_mem_ball h1 (inv_mem_ball h1 ξ.2) χ.2 (s g) trivial⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : tateAlg (ball C (.univ : Set G) ‖ϖ‖) →+* tateAlg (ball C (.univ : Set Q) ‖ϖ‖), ∀ a ψ, (ρ a).1 ψ = a.1 (j ψ) :=
      ⟨(RingHom.pi fun ψ => Pi.evalRingHom (fun _ => C) (j ψ)).restrict _ _ fun a m => let ⟨F, h, e⟩ := (mem_tateAlg aG).1 m
        (mem_tateAlg aQ).2 ⟨_, h.affine aQ ξ.1 q fun ψ m => (j ⟨ψ, m⟩).2, fun _ => e _⟩, fun _ _ => rfl⟩
    obtain ⟨n, m⟩ := tateAlg.mem_radical h0 h1 (I := I.map ρ) (f := ρ f) fun ψ z =>
      (hρ ..).trans (h _ fun a m => (hρ ..).symm.trans (z _ (I.mem_map_of_mem ρ m)))
    obtain ⟨a, m, e⟩ := (Ideal.mem_map_iff_of_surjective ρ fun a => by
      obtain ⟨F, h, e⟩ := (mem_tateAlg aQ).1 a.2
      exact ⟨⟨a.1 ∘ k, (mem_tateAlg aG).2 ⟨_, h.affine aG (ξ.1⁻¹.comp s) s fun ψ m => (k ⟨ψ, m⟩).2, fun _ => e _⟩⟩,
        Subtype.ext (funext fun ψ => (hρ ..).trans (congrArg a.1 (by ext; simp [j, k, sec])))⟩).1 m
    refine ⟨n, a, m, fun χ r => ?_⟩
    have : j (k χ) = χ := Subtype.ext (DFunLike.ext _ _ fun g => by
      have : χ.1 (g / s (q g)) = ξ.1 (g / s (q g)) := DFunLike.congr_fun r ⟨_, tor g⟩
      rw [map_div, map_div, div_eq_iff_eq_mul] at this
      rw [this, div_eq_mul_inv, mul_assoc]; rfl)
    rw [← this, ← hρ, map_sub, map_pow, e, sub_self]; rfl
  choose n a m e using this
  have := Fintype.ofFinite (Set.range res)
  have z : ∏ r, (f ^ n r - a r) = 0 := Subtype.ext (funext fun χ => by
    rw [SubmonoidClass.coe_finsetProd, Finset.prod_apply]; exact Finset.prod_eq_zero (Finset.mem_univ _) (e ⟨_, χ, rfl⟩ χ rfl))
  exact ⟨∑ r, n r, Ideal.Quotient.eq_zero_iff_mem.1 (by
    simpa only [map_prod, map_sub, Ideal.Quotient.eq_zero_iff_mem.2 (m _), sub_zero, map_zero, ← Finset.prod_pow_eq_pow_sum] using congrArg (Ideal.Quotient.mk I) z)⟩

theorem laurent {U W : Set (Chars G C)} (b : UnifLim.Bdd (E.laurent C) W) (sub : W ⊆ U) {f : Chars G C → A} (h : UnifLim (monomials G C) U f) :
    UnifLim (E.laurent C) W f := h.comp b id sub (by rintro _ ⟨g, rfl⟩; exact .of_mem ⟨g, 0, by simp⟩)

variable (C) in
theorem block (hp : p ≠ 2) {v} (hE : IsLocal E (loc v)) (B : Blk.Bd₀ (Fr v)) (η : (K v)ˣ →ₜ* Aˣ) :
    ∀ᶠ c in atTop, ∀ U : Set (Chars G C), Affinoid U → U.Nonempty → ∀ R : Fn p A (E.laurent C) (U ∩ E.nearSet C (c + 1)),
      (∀ P : Ideal R.R, P ≠ ⊤ → ∃ r ∉ P, ∃ g : Chars G C → A, UnifLim (monomials G C) U g ∧ (∀ χ ∈ U ∩ E.nearSet C (c + 1), R.ev χ r = g χ) ∧
        ∀ χ ∈ U, IsUnit (g χ) → Off (twist η (loc v) χ)) ∧
      ∀ σ, ∃ (n : ℕ) (a : Fin n → R.R) (s : Fin n → ∀ χ, H (twist η (loc v) χ)), (∀ i, IsSec (monomials G C) U (s i)) ∧
        ∀ χ ∈ U ∩ E.nearSet C (c + 1), ∑ i, R.ev χ (a i) • s i χ = B.h _ σ := by
  filter_upwards [hE.near_fn C η (B.c + 2)] with c near U hU ne R
  obtain ⟨S, ξ, u⟩ := (Blk.isFam_twist hU η (loc v)).exists_fn ne
  obtain ⟨f, cf, ef⟩ := R.exists_hom S.ev (fun s => laurent R.bdd Set.inter_subset_left (S.hol s)) fun ε h =>
    (tendsto_norm_zero.eventually_le_const h).mono fun s l x _ => (S.le_norm x s).trans l
  have lin : Blk.IsLin p f := fun a => R.ext fun x h => by simp [ef _ x h]
  have k := (lin.isHom cf).spec ξ
  have u' : R.IsUniversalCharacter₂ (Blk.push f cf ξ) (twist η (loc v)) := fun x h => ⟨R.isHom x, fun a => (ef _ x h).trans ((u x h.1).eq a)⟩
  have near := near _ Set.inter_subset_right (hU.mono Set.inter_subset_left) R _ u'
  have av := (near.mono le_add_self).avoids
  refine ⟨fun P ne => ?_, fun σ => ?_⟩
  · obtain ⟨n, g, _, _, -, h⟩ := Blk.exists_charts hp ξ
    obtain ⟨i, hi⟩ := not_forall.1 fun m => ne (top_unique (((h _ _ _ k lin).1.1 ⟨fun m _ => (av m).1, fun m _ => (av m).2⟩).ge.trans
      (Ideal.span_le.2 (Set.range_subset_iff.2 m))))
    exact ⟨_, hi, _, S.hol (g i), ef _, fun x m un => (h _ _ _ (u x m) (S.lin x)).1.2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) un)⟩
  obtain ⟨n, a, y, e⟩ := Submodule.mem_span_set'.1 (Submodule.eq_top_iff'.1 (k.span_eq_top hp lin fun m _ => (av m).2) (B.h _ σ))
  choose x hx using fun i => (y i).2
  choose s hs es using fun i => u.exists_sec (x i)
  refine ⟨n, a, s, hs, fun χ m => ?_⟩
  rw [← B.map_h (u' χ m) (near.mono le_self_add), ← e]
  simp only [map_sum, map_smulₛₗ, ← hx, (u' χ m).map_map k (u χ m.1) (ef · χ m), es _ χ m.1]

theorem exists_pow (hp : p ≠ 2) (an : IsAnalytic β loc z) {ϖ : C} (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) {g : Chars G C → C} (hg : Approx (ball C .univ ‖ϖ‖) g)
    (off : ∀ χ ∈ ball C .univ ‖ϖ‖, g χ ≠ 0 → ∀ v i, Off (blk β loc χ v i)) : ∃ n : ℕ, ∀ s : ∀ χ, Position (blk β loc χ),
      (∀ a, IsSec (monomials G C) (ball C .univ ‖ϖ‖) (s · a)) → Approx (ball C .univ ‖ϖ‖) fun χ => g χ ^ n • z χ _ (s χ) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have hU := affinoid_ball (G := G) (C := C) h1
  let I (y : Chars G C → A) : Ideal (tateAlg (ball C (.univ : Set G) ‖ϖ‖)) :=
    { carrier := {a | ∃ F, Approx (ball C .univ ‖ϖ‖) F ∧ ∀ χ, a.1 χ • y χ = F χ.1}
      zero_mem' := ⟨_, .const 0, by simp⟩
      add_mem' := fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, a.add b, fun χ => by simp only [← e, ← f]; exact add_smul ..⟩
      smul_mem' := fun c _ ⟨_, a, e⟩ => let ⟨_, b, f⟩ := (mem_tateAlg hU).1 c.2; ⟨_, b.smul hU a, fun χ => by simp only [← e, ← f]; exact mul_smul ..⟩ }
  have mem := fun {g} h => (mem_tateAlg hU).2 ⟨g, h, fun _ => rfl⟩
  obtain ⟨n, h⟩ := mem_radical (p := p) h0 h1 (f := ⟨_, mem hg⟩)
    (I := ⨅ s : {s : ∀ χ, Position (blk β loc χ) // ∀ a, IsSec (monomials G C) (ball C .univ ‖ϖ‖) (s · a)}, I fun χ => z χ _ (s.1 χ)) fun χ k => by
      by_contra ne
      obtain ⟨f, hf, ne, -, h⟩ := an.coset hp 1 (.id G) (δ := blk β loc) (fun ψ => by rw [one_mul]; rfl) hU χ.2 (off _ χ.2 ne)
      exact ne (k ⟨_, mem hf⟩ (Ideal.mem_iInf.2 fun s => ⟨_, h s.1 s.2, fun _ => by simp only [one_mul]; rfl⟩))
  exact ⟨n, fun s hs => let ⟨F, a, e⟩ := Ideal.mem_iInf.1 h ⟨s, hs⟩; a.congr fun χ m => (e ⟨χ, m⟩).symm⟩

theorem holNear_hPos (hp : p ≠ 2) (an : IsAnalytic β loc z) (hE : ∀ v, IsLocal E (loc v)) (B : ∀ v, Blk.Bd (Fr v)) (t) :
    E.HolNear fun χ => z χ _ (hPos B t (blk β loc χ)) := by
  classical
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  obtain ⟨c, h⟩ := (eventually_all.2 fun b : V × Fin N => block C hp (hE b.1) (B b.1).toBd₀ (β b.1 b.2)).exists
  refine ⟨c, E.holAt_iff.2 fun U hU => ?_⟩
  obtain ⟨r, r0, r1, sub⟩ := hU.subset_ball
  obtain ⟨ϖ, lo, h1⟩ : ∃ ϖ : C, r ≤ ‖ϖ‖ ∧ ‖ϖ‖ < 1 := let ⟨χ, h⟩ := (E.eventually_le_pow C r1 1).exists; ⟨_, h.trans_eq (pow_one _), E.norm_t_lt χ⟩
  refine .mono ?_ (Set.inter_subset_inter_left _ (sub.trans (ball_mono lo)))
  have hU := affinoid_ball (G := G) (C := C) h1
  obtain e | ne := (ball C .univ ‖ϖ‖ ∩ E.nearSet C (c + 1)).eq_empty_or_nonempty; · exact (UnifLim.const 0).congr (by simp [e])
  obtain ⟨R⟩ := Fn.nonempty p A (E.laurent_bdd hU) ne
  have h := fun b => h b _ hU ne.left R
  let J : Ideal R.R :=
    { carrier := {r | UnifLim (E.laurent C) (ball C .univ ‖ϖ‖ ∩ E.nearSet C (c + 1)) fun χ => R.ev χ r * z χ _ (hPos B t (blk β loc χ))}
      zero_mem' := (UnifLim.const 0).congr (by simp)
      add_mem' a b := (UnifLim.add a b).congr (by simp [add_mul])
      smul_mem' r _ a := ((R.hol r).mul R.bdd a).congr (by simp [mul_assoc]) }
  suffices J = ⊤ from UnifLim.congr (J.eq_top_iff_one.1 this) (by simp)
  by_contra ne
  obtain ⟨P, hP, le⟩ := J.exists_le_maximal ne
  choose r hr g hg eg off using fun b => (h b).1 P hP.ne_top
  choose n a s hs es using fun a : Slot N K => (h (a.1, a.2.1)).2 (enum _ t a.2.2)
  obtain ⟨res, k, nil⟩ := AnalyticCoordinates.exists_res C A
  have hq : UnifLim _ _ fun χ => res (∏ b, g b χ) := (UnifLim.prod hU.unif .univ fun b _ => hg b).map res.toLinearMap.toContinuousLinearMap
  obtain ⟨m, hm⟩ := exists_pow hp an (norm_pos_iff.1 (r0.trans_le lo)) h1 (approx_iff.2 hq) fun χ m ne v i => off (v, i) χ m
    ((IsUnit.prod_univ_iff (f := (g · χ))).1 (by
      simpa only [neg_sub, add_sub_cancel] using (IsNilpotent.neg ⟨k, nil (∏ b, g b χ)⟩).isUnit_add_left_of_commute (ne.isUnit.map (algebraMap C A)) (.all ..)) _)
  obtain ⟨q, eq⟩ := R.surj (laurent R.bdd Set.inter_subset_left (hq.map (algebraMapCLM C A)))
  have z1 : (q - ∏ b, r b) ^ k = 0 := R.ext fun χ m => by rw [map_pow, map_sub, map_prod, eq χ m, map_zero]; simp only [eg _ χ m]; exact nil _
  have z2 : q ^ m ∈ J := (UnifLim.sum .univ fun (i : ∀ a, Fin (n a)) _ => (R.hol (∏ b, a b (i b))).mul R.bdd
    (laurent R.bdd Set.inter_subset_left (approx_iff.1 (hm (fun χ b => s b (i b) χ) fun b => hs b _)))).congr fun χ m => by
      rw [show hPos B t (blk β loc χ) = _ from (funext (es · χ m)).symm, MultilinearMap.map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MultilinearMap.map_smul_univ, map_pow, eq χ m, Algebra.smul_def, map_pow, map_prod, mul_left_comm]; rfl
  obtain ⟨b, -, m⟩ := Ideal.IsPrime.prod_mem_iff.1 ((P.sub_mem_iff_right (hP.isPrime.mem_of_pow_mem _ (le z2))).1
    (hP.isPrime.mem_of_pow_mem (r := q - ∏ b, r b) k (z1 ▸ P.zero_mem)))
  exact hr b m

end ArtinSoluble.L.Multivectors.BoundaryHolomorphy
