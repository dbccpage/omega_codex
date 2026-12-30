import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.BoundedSets
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.MeasureScalarRules
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open _root_.ArtinAllFields.EF.Op (IsCont)
section
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {s : Bool} {X A : Type} {c c' : ℝ}
  [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [IsUltrametricDist A]

variable (N K s A) in
def mults : Subring (GL (Fin N) K → ℂ_[p]) where
  carrier := {w | ∀ f : GL (Fin N) K → A, (∃ h c, Under (doms N K s h) c f) → ∃ h c, Under (doms N K s h) c fun x => w x • f x}
  one_mem' f h := by simpa using h
  mul_mem' a b f h := by simpa [mul_smul] using a _ (b f h)
  zero_mem' := fun f ⟨h, c, u⟩ => ⟨h, 0, fun d r _ _ => by simp [Finsupp.linearCombination_apply]⟩
  neg_mem' a f h := by
    obtain ⟨h, c, u⟩ := a f h
    simp only [Pi.neg_apply, neg_smul]
    refine ⟨h, c, fun d r r0 H => ?_⟩
    simpa only [Finsupp.linearCombination_apply, smul_neg, Finsupp.sum_neg, norm_neg] using u d r r0 H
  add_mem' a b f k := by
    obtain ⟨h, c, u⟩ := a f k
    obtain ⟨h', c', u'⟩ := b f k
    simp only [Pi.add_apply, add_smul]
    exact ⟨max h h', max c c', ((u.under_doms_mono le_sup_left).mono le_sup_left).add ((u'.under_doms_mono le_sup_right).mono le_sup_right)⟩

theorem entry_mem {σ} (hσ : σ ∈ cmType K s) (i j) : (fun x => embIn ℂ_[p] σ (x⁻¹ i j)) ∈ mults N K s A := by
  rintro f ⟨h, c, u⟩
  refine ⟨h + 1, c, fun d r r0 H => ?_⟩
  have := u (d.sum fun x a => .single x (a * embIn ℂ_[p] σ (x⁻¹ i j))) r r0
  simp only [map_finsuppSum, Finsupp.linearCombination_single, mul_smul] at this
  refine this ?_
  rintro _ ⟨u, hu, v, ⟨n, hn, hv⟩, rfl⟩
  have m : (fun x => embIn ℂ_[p] σ (x⁻¹ i j) * v x) ∈ rigidMonomials N K s (h + 1) := by
    refine ⟨fun τ a b => (if b = j then if a = i then if τ = σ then 1 else 0 else 0 else 0) + n τ a b, fun τ a b => ?_, fun x => ?_⟩
    · have := hn τ a b
      dsimp only; split_ifs <;> omega
    · simp only [hv, pow_add, Finset.prod_mul_distrib, mul_div_assoc, pow_ite, pow_zero, pow_one, Finset.prod_ite_eq', Finset.mem_univ, if_true, hσ]
  have := ((Under.of_mem hu).movingMonomials_mono h.le_succ).mul (.of_mem m) d r r0 H
  simpa only [one_mul, Finsupp.linearCombination_apply, Pi.mul_apply, smul_eq_mul, mul_left_comm (u _)] using this

theorem det_mem {σ} (hσ : σ ∈ cmType K s) : (fun x => (embIn ℂ_[p] σ x.det)⁻¹) ∈ mults N K s A := by
  let M : Matrix (Fin N) (Fin N) (mults N K s A) := .of fun i j => ⟨_, entry_mem hσ i j⟩
  convert M.det.2 using 1
  ext x
  refine .trans ?_ (((Pi.evalRingHom _ x).comp (mults N K s A).subtype).map_det M).symm
  refine .trans ?_ ((embIn ℂ_[p] σ).map_det x⁻¹.val)
  simp

theorem under_twist {b : ℤ} {f : GL (Fin N) K → A} (le : f.support ⊆ Vec.cpt K N)
    (dom : ∃ h c, Under (doms N K s h) c fun x => (algHom (fun _ => b) x.det : ℂ_[p])⁻¹ • f x) {χ : Kˣ →ₜ* ℂ_[p]ˣ} (hχ : IsAlg χ)
    (hb : ∀ σ ∈ cmType K s, b ≤ integerWeights χ σ) : ∃ h c, Under (doms N K s h) c fun x => (χ x.det : ℂ_[p])⁻¹ • f x := by
  let n σ : ℕ := if σ ∈ cmType K s then (integerWeights χ σ - b).toNat else 0
  have m : ∏ σ, (fun x : GL (Fin N) K => (embIn ℂ_[p] σ x.det)⁻¹) ^ n σ ∈ mults N K s A := prod_mem fun σ _ => by
    by_cases h : σ ∈ cmType K s
    · exact pow_mem (det_mem h) _
    · simp [n, h]
  obtain ⟨h, c, u⟩ := m _ dom
  let ψ : Chars Kˣ ℂ_[p] := algHom (fun σ => n σ + b) / χ
  have af : Chars.Affinoid {ψ} := ⟨fun g => ⟨‖(ψ g : ℂ_[p])‖, by simp⟩, fun ε hε =>
    (Metric.tendsto_nhds.1 ((Units.continuous_val.comp (map_continuous ψ)).tendsto 1) ε hε).mono fun g h => by simpa [dist_eq_norm] using h.le⟩
  obtain ⟨h', l, k⟩ := ((eventually_ge_atTop h).and (under_char (N := N) (s := s) af <| by
    rintro _ rfl σ hσ
    have := hb σ hσ
    rw [wt_div, hχ, (isAlg_algHom _).1, (isAlg_algHom _).2, sub_eq_zero]
    congr 1; simp only [n, if_pos hσ]; omega)).exists
  have := ((k ψ rfl).map (algebraMapCLM ℂ_[p] A)).under_doms_mul (u.under_doms_mono l)
  refine ⟨h', _, (congrArg _ (funext fun x => ?_)).mp this⟩
  by_cases z : f x = 0
  · simp [z]
  have e : (ψ x.det : ℂ_[p]) = algHom (fun σ => n σ + b) x.det / χ x.det := by rw [← Units.val_div_eq_div_val]; rfl
  have e' : (∏ σ, embIn ℂ_[p] σ x.det ^ n σ) * algHom (fun _ => b) x.det = algHom (fun σ => n σ + b) x.det := by
    simp only [algHom_apply, ← Finset.prod_mul_distrib, zpow_add₀ ((map_ne_zero (embIn ℂ_[p] _)).2 x.det.ne_zero), zpow_natCast]
  refine (Algebra.smul_def _ _).symm.trans ?_
  simp only [Set.indicator_of_mem (le z), smul_smul, e, Finset.prod_apply, Pi.pow_apply, inv_pow, Finset.prod_inv_distrib, ← mul_inv, e']
  congr 1
  field_simp
end

section
variable {X B B' : Type} [TopologicalSpace X] [CommRing B] [CommRing B'] {I : Ideal B} {I' : Ideal B'} {f g : X → B}

theorem isSchwartz_quotient_mk_comp (h : IsCont I f) (e : ℕ) : Cx.Lc.IsSch .univ (Ideal.Quotient.mk (I ^ e) ∘ f) := ⟨h.2 e, h.1.comp_left (map_zero _), Set.subset_univ _⟩
theorem cont_add (h : IsCont I f) (k : IsCont I g) : IsCont I (f + g) := ⟨h.1.add k.1, fun e => (h.2 e).add (k.2 e)⟩
theorem cont_smul (h : IsCont I f) (a : B) : IsCont I (a • f) := ⟨h.1.comp_left (smul_zero a), fun e => (h.2 e).comp (a • ·)⟩
theorem pow_le {j : B →+* B'} (le : I ≤ I'.comap j) (e : ℕ) : I ^ e ≤ (I' ^ e).comap j := (Ideal.pow_right_mono le e).trans (Ideal.le_comap_pow j e)
theorem cont_map (h : IsCont I f) (j : B →+* B') (le : I ≤ I'.comap j) : IsCont I' (j ∘ f) :=
  ⟨h.1.comp_left j.map_zero, fun e => (h.2 e).comp (Ideal.quotientMap _ j (pow_le le e))⟩

variable (I) in
theorem ext [IsHausdorff I B] {x y : B} (h : ∀ e : ℕ, Ideal.Quotient.mk (I ^ e) x = Ideal.Quotient.mk _ y) : x = y :=
  sub_eq_zero.1 (Iwasawa.Adic.eq_zero I fun e => Ideal.Quotient.eq.1 (h e))

structure IsInt (I : Ideal B) (μ : Set X → B) (m : (X → B) → B) : Prop where
  dist : Kron.IsDist .univ μ
  eq : ∀ {f}, IsCont I f → ∀ e : ℕ, Ideal.Quotient.mk (I ^ e) (m f) = Cx.integ μ (Ideal.Quotient.mk (I ^ e) ∘ f)

namespace IsInt
variable {μ : Set X → B} {m : (X → B) → B} (H : IsInt I μ m) (h : IsCont I f)
include H h

theorem add [IsHausdorff I B] (k : IsCont I g) : m (f + g) = m f + m g := ext I fun e => by
  rw [map_add, H.eq h, H.eq k, H.eq (cont_add h k)]; exact Cx.Lc.integ_add H.1 (isSchwartz_quotient_mk_comp h e) (isSchwartz_quotient_mk_comp k e)

theorem smul [IsHausdorff I B] (a : B) : m (a • f) = a * m f := ext I fun e =>
  (H.eq (cont_smul h a) e).trans ((Cx.Lc.integ_smul H.1 (isSchwartz_quotient_mk_comp h e) a).trans (by rw [← H.eq h]; rfl))

theorem mem [IsNoetherianRing B] [IsAdicComplete I B] {J : Ideal B} (k : ∀ x, f x ∈ J) : m f ∈ J := by
  refine Ideal.Quotient.eq_zero_iff_mem.1 <| (CA.isAdicComplete_of_finite (M := B ⧸ J) I).haus _ fun e => ?_
  obtain ⟨y, hy, q⟩ := Cx.Lc.integ_mem H.1.empty (isSchwartz_quotient_mk_comp h e) (M := Submodule.map (I ^ e).mkQ J) fun x => ⟨_, k x, rfl⟩
  rw [← H.eq h] at q
  rw [SModEq.zero, (Ideal.Quotient.eq (x := m f) (y := (m f - y) * 1)).2 (by simpa using hy)]
  exact Submodule.smul_mem_smul (n := Ideal.Quotient.mk J 1) (Ideal.Quotient.eq.1 q.symm) Submodule.mem_top

theorem map [IsHausdorff I' B'] {μ' m'} (H' : IsInt I' μ' m') (j : B →+* B') (le : I ≤ I'.comap j) (k : ∀ U ⊆ f.support, j (μ U) = μ' U) :
    j (m f) = m' (j ∘ f) := ext I' fun e => by
  let L : B ⧸ I ^ e →ₛₗ[j] B' ⧸ I' ^ e := ⟨(Ideal.quotientMap _ j (pow_le le e)).toAddMonoidHom.toAddHom, by
    rintro a ⟨x⟩; exact congrArg (Ideal.Quotient.mk _) (map_mul j a x)⟩
  rw [H'.eq (cont_map h j le)]
  refine (congrArg L (H.eq h e)).trans <| (Cx.Lc.integ_mapₛₗ H.1 (isSchwartz_quotient_mk_comp h e) L).symm.trans ?_
  exact Cx.Lc.integ_congr (isSchwartz_quotient_mk_comp (cont_map h j le) e) fun U _ l => k U fun x m z => l m (by simp [z])
end IsInt
end

theorem tendsto_val {κ R C A : Type} [CommRing R] {I : Ideal R} {T : R} [Bdry.Regular I T] [NormedField C] [NormedCommRing A] [NormedAlgebra C A]
    [CompleteSpace A] {e : R → A} {t : C} {c m} (h : Bdry.Conv I T c e t) {L : Filter κ} {y : κ → Bdry I T} {x : Bdry I T} (hx : x.Over c m)
    (hy : ∀ᶠ i in L, (y i).Over c m) (k : ∀ j : ℕ, ∀ᶠ i in L, ∃ a, x - y i - algebraMap R _ (T ^ j * a) ∈ Bdry.ideal I T ^ j) :
    Tendsto (fun i => Bdry.val e t (y i)) L (𝓝 (Bdry.val e t x)) := by
  obtain ⟨M, q, q0, q1, H⟩ := h.norm_tsum
  obtain ⟨M', ρ, -, -, H'⟩ := h.small
  obtain ⟨e, rfl⟩ := h.hom
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one h.pos.le h.norm_lt).mul_const M').add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul (M * (‖t‖ ^ m)⁻¹))).eventually_lt_const (u := ε) (by simpa using hε)).exists
  filter_upwards [hy, k j] with i hy ⟨a, ha⟩
  have o : Bdry.Over c m (algebraMap R (Bdry I T) (T ^ j * a)) := Bdry.over_algebraMap _
  obtain ⟨b, hb⟩ := (hx.sub hy).sub o
  have := H _ _ _ _ hb ha
  rw [(h.hasSum hb).tsum_eq, h.val_sub (hx.sub hy) o, h.val_sub hx hy, h.val_algebraMap] at this
  rw [dist_eq_norm']
  refine ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add ?_ this)).trans_lt hj
  rw [map_mul, map_pow, h.e_T, ← map_pow, ← Algebra.smul_def, norm_smul, norm_pow]
  gcongr
  simpa using H' 0 a (by simp)

end ArtinAllFields.EF.An.MeasureScalarRules
