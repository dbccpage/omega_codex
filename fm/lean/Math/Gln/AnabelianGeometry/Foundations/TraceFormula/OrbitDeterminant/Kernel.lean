import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitDeterminant.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitDeterminant.ConjugateEndomorphism
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitDeterminant.Reduction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def orderGeSubmodule {k F : Type} [Field k] [Field F] [Algebra k F] (Sg : Set (HPlace k F))
    (E : HDiv k F) : Submodule k F where
  carrier := {f | ∀ (V : HPlace k F) (t : F), V ∈ Sg → IsUnif V t →
    V.1.valuation f ≤ V.1.valuation t ^ (E V)}
  zero_mem' := by intro V t _ _; simp
  add_mem' := fun hx hy V t hV ht =>
    (V.1.valuation.map_add _ _).trans (max_le (hx V t hV ht) (hy V t hV ht))
  smul_mem' := fun c x hx V t hV ht => by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul] at hx ⊢
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (hx V t hV ht)

theorem span_grdInOff_eq_orderGeSubmodule {k F : Type} [Field k] [Field F] [Algebra k F]
    (C : Set (HPlace k F)) (E : HDiv k F) :
    Submodule.span k {f | GrdInOff C (-E) f} = orderGeSubmodule Cᶜ E := by
  ext f
  rw [mem_span_boundedOff_iff]
  constructor
  · intro h V t hV ht; simpa using h V t hV ht
  · intro h V t hV ht; simpa using h V t hV ht

theorem span_grdInOn_eq_orderGeSubmodule {k F : Type} [Field k] [Field F] [Algebra k F]
    (C : Set (HPlace k F)) (E : HDiv k F) :
    Submodule.span k {f | GrdInOn C (-E) f} = orderGeSubmodule C E := by
  ext f
  rw [mem_span_boundedOn_iff]
  constructor
  · intro h V t hV ht; simpa using h V t hV ht
  · intro h V t hV ht; simpa using h V t hV ht

theorem push_iterate_eq_finRotate {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (P : HPlace k F) (n : ℕ) (hn : 1 ≤ n) (hper : (HPlace.push s)^[n] P = P) (j : Fin n) :
    HPlace.push s ((HPlace.push s)^[j] P) = (HPlace.push s)^[(finRotate n j : ℕ)] P := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hv : ((finRotate (m + 1) j : Fin (m + 1)) : ℕ) = ((j : ℕ) + 1) % (m + 1) := by
    rw [finRotate_apply, Fin.val_add]
    simp [Nat.add_mod]
  rw [hv, (show Function.IsPeriodicPt (HPlace.push s) (m + 1) P from hper).iterate_mod_apply,
    Function.iterate_succ_apply']

theorem detOrbitKernel_of_cyclicShift (hSh : CyclicWeightedShiftCharpoly) : OrbitKernelInducedMap := by
  intro k F _ _ _ _ p a s C hS S D H hA hD P n horb _ A hAf hW
  classical
  obtain ⟨hp, hch, ha, hF, hs, hfix, hCf, hCn, hCs⟩ := id hS
  obtain ⟨hS1, hS0, hSD, hSs, hDs, hH, hHs⟩ := id hA
  obtain ⟨hn, hper, hmin, hSP⟩ := id horb
  have hu : ∀ V : HPlace k F, ∃ t, IsUnif V t := (PadicSections.V.CBaseT_base k F hF).2.1
  have hYval := grdOrb_apply_eq_ite s P n hmin
  let Sg : Set (HPlace k F) := if P ∈ C then C else Cᶜ
  have hsSg : ∀ V, HPlace.push s V ∈ Sg ↔ V ∈ Sg := by
    intro V; by_cases h : P ∈ C <;> simp [Sg, h, hCs]
  have hiter : ∀ j, (HPlace.push s)^[j] P ∈ Sg := by
    intro j
    induction j with
    | zero => by_cases h : P ∈ C <;> simp [Sg, h]
    | succ j ih => rw [Function.iterate_succ_apply', hsSg]; exact ih
  have hSj : ∀ j, S ((HPlace.push s)^[j] P) = 0 := fun j => by
    rw [divisor_apply_push_iterate_of_invariant s S hSs, hSP]
  have hDj : ∀ j, D ((HPlace.push s)^[j] P) = 0 := fun j => hSD _ (hSj j)
  have hYoff : ∀ V, V ∉ Sg → grdOrb s P n V = 0 := by
    intro V hV
    rw [hYval, if_neg]
    rintro ⟨j, _, rfl⟩
    exact hV (hiter j)
  have hTR : ∀ E : HDiv k F, riemannRochAddLocalSubmodule k C (-E) = orderGeSubmodule Sg E ⊔ orderGeSubmodule Sgᶜ E := by
    intro E
    unfold riemannRochAddLocalSubmodule
    rw [span_grdInOff_eq_orderGeSubmodule, span_grdInOn_eq_orderGeSubmodule]
    by_cases h : P ∈ C
    · simp [Sg, h, sup_comm]
    · simp [Sg, h]
  have hXeq : orderGeSubmodule Sgᶜ (D + grdOrb s P n) = orderGeSubmodule Sgᶜ D := by
    ext f
    constructor
    · intro h V t hV ht
      have := h V t hV ht
      rwa [Finsupp.add_apply, hYoff V hV, add_zero] at this
    · intro h V t hV ht
      rw [Finsupp.add_apply, hYoff V hV, add_zero]
      exact h V t hV ht

  obtain ⟨g, hg⟩ := exists_nat_isGenus (ka := k) (K := F) hF
  obtain ⟨_, hdeg'⟩ := addOrbitAdmissible_holds k F p a s C hS S D H hA P n horb
  have hD' : 0 < (D + grdOrb s P n).deg := by rw [hdeg']; omega
  obtain ⟨fd1, hr1⟩ := dualCohomologyDimension_holds k F hF g hg C hCf hCn D hD
  obtain ⟨_, hr2⟩ := dualCohomologyDimension_holds k F hF g hg C hCf hCn (D + grdOrb s P n) hD'
  have hTRle : riemannRochAddLocalSubmodule k C (-(D + grdOrb s P n)) ≤ riemannRochAddLocalSubmodule k C (-D) :=
    riemannRochAddLocalSubmodule_neg_add_le C D _ (fun V => orb_nonneg s P n V)
  set W := (riemannRochAddLocalSubmodule k C (-D)).map (riemannRochAddLocalSubmodule k C (-(D + grdOrb s P n))).mkQ with hWdef
  have hWdim : Module.finrank k W = n := by
    have h1 := Submodule.finrank_quotient_add_finrank W
    rw [(Submodule.quotientQuotientEquivQuotient _ _ hTRle).finrank_eq] at h1
    have h2 : ((Module.finrank k W : ℕ) : ℤ) = n := by
      have h3 : ((Module.finrank k (DualCohomologyQuotient k C D) + Module.finrank k W : ℕ) : ℤ) =
          (Module.finrank k (DualCohomologyQuotient k C (D + grdOrb s P n)) : ℤ) := by rw [h1]
      push_cast at h3
      rw [hr1, hr2, hdeg'] at h3
      omega
    exact_mod_cast h2
  obtain ⟨hadd, hsmul⟩ := frobeniusOperatorLinear_holds k F p a s C hS H
  let L : F →ₗ[k] F :=
    { toFun := grdFr s (p ^ a) H
      map_add' := hadd
      map_smul' := hsmul }
  set X := orderGeSubmodule Sg D with hXdef
  have hXmem : ∀ x ∈ X, ∀ j, x ∈ ((HPlace.push s)^[j] P).1 := by
    intro x hx j
    obtain ⟨t, ht⟩ := hu ((HPlace.push s)^[j] P)
    have := hx _ t (hiter j) ht
    rw [hDj j, zpow_zero] at this
    exact (ValuationSubring.valuation_le_one_iff _ _).1 this

  have hHj : ∀ j, H ∈ ((HPlace.push s)^[j] P).1 := by
    intro j
    obtain ⟨t, ht⟩ := hu ((HPlace.push s)^[j] P)
    have := (mem_LSp_iff_inL.1 hH) _ t ht
    rw [Finsupp.sub_apply, Finsupp.smul_apply, hDj j, hSj j] at this
    simp only [smul_zero, sub_zero, neg_zero, zpow_zero] at this
    exact (ValuationSubring.valuation_le_one_iff _ _).1 this
  have hLX : ∀ x ∈ X, L x ∈ X := by
    intro x hx V t hV ht
    show V.1.valuation (H * s.σ.symm x ^ (p ^ a)) ≤ _
    have hσ : V.1.valuation (s.σ.symm x) ≤ V.1.valuation t ^ (D V) :=
      valuation_symm_le_unif_pow s V (hu _) (fun t' ht' => by
        rw [← hDs V]; exact hx _ t' ((hsSg V).2 hV) ht') ht
    have hHv := (mem_LSp_iff_inL.1 hH) V t ht
    have hu0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    rw [map_mul, map_pow]
    have hq : ((p ^ a - 1 : ℕ) : ℤ) = ((p ^ a : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    have hSV : 0 ≤ S V := by rcases hS1 V with h | h <;> omega
    calc V.1.valuation H * V.1.valuation (s.σ.symm x) ^ (p ^ a)
        ≤ V.1.valuation t ^ (-((((p ^ a - 1 : ℕ) : ℤ) • D - S) V)) *
            (V.1.valuation t ^ (D V)) ^ (p ^ a) :=
          mul_le_mul' hHv (pow_le_pow_left₀ zero_le hσ _)
      _ = V.1.valuation t ^ (-((((p ^ a - 1 : ℕ) : ℤ) • D - S) V) + D V * ((p ^ a : ℕ) : ℤ)) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hu0]
      _ ≤ V.1.valuation t ^ (D V) := by
          refine zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hu0) ht.1.le ?_
          rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hq]
          have e : -((((p ^ a : ℕ) : ℤ) - 1) * D V - S V) + D V * ((p ^ a : ℕ) : ℤ) = D V + S V := by
            ring
          rw [e]; omega
  let π : X →ₗ[k] W := LinearMap.codRestrict W ((riemannRochAddLocalSubmodule k C (-(D + grdOrb s P n))).mkQ ∘ₗ X.subtype)
    (fun x => ⟨x.1, by rw [hTR D]; exact Submodule.mem_sup_left x.2, rfl⟩)
  let ε : X →ₗ[k] (Fin n → k) :=
    { toFun := fun x j => grdVal ((HPlace.push s)^[(j : ℕ)] P) x.1
      map_add' := fun x y => by
        funext j
        simp only [Submodule.coe_add, Pi.add_apply]
        exact grdVal_add hF _ (hXmem _ x.2 j) (hXmem _ y.2 j)
      map_smul' := fun c x => by
        funext j
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact grdVal_smul hF _ c (hXmem _ x.2 j) }
  let w : Fin n → k := fun j => grdVal ((HPlace.push s)^[(j : ℕ)] P) H
  let SU : (Fin n → k) →ₗ[k] (Fin n → k) :=
    { toFun := fun v j => w j * v (finRotate n j)
      map_add' := fun u v => by funext j; simp [mul_add]
      map_smul' := fun c v => by funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let LX : X →ₗ[k] X := L.restrict hLX

  have hπ : Function.Surjective π := by
    rintro ⟨_, f, hf, rfl⟩
    rw [hTR D] at hf
    obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change Submodule.Quotient.mk x = Submodule.Quotient.mk (x + z)
    rw [Submodule.Quotient.eq]
    have hz' : z ∈ riemannRochAddLocalSubmodule k C (-(D + grdOrb s P n)) := by
      rw [hTR (D + grdOrb s P n), hXeq]; exact Submodule.mem_sup_right hz
    have : x - (x + z) = -z := by ring
    rw [this]
    exact Submodule.neg_mem _ hz'
  have hker : LinearMap.ker ε ≤ LinearMap.ker π := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hx0 : ∀ j : Fin n, grdVal ((HPlace.push s)^[(j : ℕ)] P) x.1 = 0 := fun j => congrFun hx j
    apply Subtype.ext
    change Submodule.Quotient.mk x.1 = 0
    rw [Submodule.Quotient.mk_eq_zero, hTR (D + grdOrb s P n)]
    refine Submodule.mem_sup_left (fun V t hV ht => ?_)
    rw [Finsupp.add_apply, hYval]
    split_ifs with hVY
    · obtain ⟨j, hj, rfl⟩ := hVY
      rw [hDj j, zero_add, zpow_one]
      have hsp := valuation_sub_placeValue_lt_one₂ hF _ (hXmem _ x.2 j)
      rw [hx0 ⟨j, hj⟩, map_zero, sub_zero] at hsp
      exact ht.2 _ hsp
    · rw [add_zero]; exact x.2 V t hV ht
  have h1 : ∀ x, π (LX x) = (A.restrict hW) (π x) := by
    intro x
    apply Subtype.ext
    change Submodule.Quotient.mk (L x.1) = A (Submodule.Quotient.mk x.1)
    rw [hAf]
    rfl
  have h2 : ∀ x, ε (LX x) = SU (ε x) := by
    intro x
    funext j
    have hx1 : x.1 ∈ (HPlace.push s ((HPlace.push s)^[(j : ℕ)] P)).1 := by
      have h := hXmem _ x.2 ((j : ℕ) + 1)
      rwa [Function.iterate_succ_apply'] at h
    have hx2 : s.σ.symm x.1 ∈ ((HPlace.push s)^[(j : ℕ)] P).1 := hx1
    show grdVal ((HPlace.push s)^[(j : ℕ)] P) (H * s.σ.symm x.1 ^ (p ^ a)) =
      w j * grdVal ((HPlace.push s)^[(finRotate n j : ℕ)] P) x.1
    rw [grdVal_mul hF _ (hHj j) (pow_mem hx2 _),
      grdVal_symm_pow_eq_grdVal_push hF p a hp hch s hs _ hx1, push_iterate_eq_finRotate s P n hn hper j]
  have hdim : Module.finrank k W = Module.finrank k (Fin n → k) := by
    rw [hWdim, Module.finrank_fin_fun]
  rw [charpoly_eq_of_common_surjection hdim π hπ ε hker LX (A.restrict hW) SU h1 h2,
    hSh k n hn w SU (fun v j => rfl)]
  congr 2
  unfold grdOrbC
  exact Fin.prod_univ_eq_prod_range (fun j => grdVal ((HPlace.push s)^[j] P) H) n

end G
end PadicSections
