import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.LeviFactors
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftLevi
open Ch ArtinAllFields.Cx
open Box (firstComponents)
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)} {c : Ker n n K R}

theorem cur_mem_sch_sub {s φ} (m : φ ∈ ((lev n X S O).tot (base χ H)).sub s) : cur φ ∈ schwartzOnQuotient O (((sq n X S).tot H.low).sub (s.map firstComponents)) := by
  obtain ⟨m, ⟨ok, -⟩ | rfl⟩ := CorrespondenceFibre₃.mem_sub.1 m
  · exact comp_mem_schwartzOnQuotient (cur_mem_sch_sch m) id rfl fun _ k => CorrespondenceFibre₃.mem_sub.2 ⟨k, .inl (by rwa [List.map_map] at ok ⊢)⟩
  · exact Submodule.zero_mem _

theorem cur_apply_mem_null {s φ} (m : φ ∈ ((lev n X S O).tot (base χ H)).null s) (b) : cur φ b ∈ ((sq n X S).tot H.low).null (s.map firstComponents) := by
  obtain (k | ⟨F, a, b, -⟩) | k := CorrespondenceFibre₃.mem_null.1 m
  · exact CorrespondenceFibre₃.mem_null.2 (.inl (by rwa [List.map_map] at k ⊢))
  · exact (a (by simpa using Submodule.finrank_lt b)).elim
  · exact CorrespondenceFibre₃.mem_null.2 (.inr fun y => by simp only [base_null, List.map_map] at k ⊢; exact k (y, b))

theorem isCross_base : Sys.IsCross H.low (line X S χ) (base χ H) id id (sc R _) :=
  ⟨X.valid_sys, valid_line, valid_base, fun _ _ => rfl, fun γ f r => mul_smul (chr X S χ γ.2) r (H.low.ρ γ.1 f), fun _ _ _ m r _ => Submodule.smul_mem _ r m,
    fun _ _ _ _ r _ z => by rw [List.map_id]; exact z.elim (Submodule.smul_mem _ r) (by simp +contextual)⟩

theorem isStdZ_of_isKernel [NeZero n] (h : H.Ok χ) (hc : X.IsKernel c) : X.IsStdZ S c 1 := Side.isStdZ h.lev h.nil hc ⟨.const 1, fun _ _ => rfl, fun _ _ _ => rfl⟩

variable (sm : IsLastVectorLevel X S χ O)
include sm

theorem capL_eq_rankNCap_av {φ} {𝒮 : Submodule R (GA K n → GA K n → H.W)} (m : cur φ ∈ schwartzOnQuotient O 𝒮) (t) :
    leviCap X S χ O c t φ = fun m => rankNCap X S c (t.map firstComponents) (av X S χ O (cur φ) m.2) m.1 := by
  have this (b g x) : av X S χ O (cur φ) b g x = avg X S χ O fun t => φ (g, b * t) x := (av_comp_linearMap sm m (.proj x ∘ₗ .proj g) b).symm
  simp only [rankNCap, push, rankNKernel_eq_zker, this, List.map_map]
  rfl

variable [NeZero n] (h : H.Ok χ) (hc : X.IsKernel c)
include h hc

omit sm in
theorem cocycleN : ((sq n X S).tot H.low).IsCocycle H.low Prod.fst forget (dimX K n) (rankNCap X S c) :=
  (isCocycle_rankNCap H.π (isStdZ_of_isKernel h hc) (X.isSupp_allow h.lev)).1

theorem rankNCap_tens {t φ} (l : List.length t = dimX K n + 1) (m : φ ∈ ((sq n X S).tot H.low).sub t) {ψ : GA K 1 → R} (k : ψ ∈ schwartzOnQuotient (R := R) O ⊤) (b) :
    rankNCap X S c t (av X S χ O (tens φ ψ) b) = av X S χ O ψ b • rankNCap X S c t φ :=
  (congrArg _ (av_comp_linearMap sm k (.toSpanSingleton R _ φ) b)).trans (((cocycleN h hc).lin t l).smul _ φ m)

theorem cap_externalProduct {t φ} (l : List.length t = dimX K n + 1) (m : φ ∈ ((sq n X S).tot H.low).sub (t.map firstComponents)) {ψ : GA K 1 → R} (k : ψ ∈ schwartzOnQuotient (R := R) O ⊤) :
    leviCap X S χ O c t (bx (sc R _) φ ψ) = End.box R _ _ _ (rankNCap X S c (t.map firstComponents) φ) (av X S χ O ψ) :=
  (capL_eq_rankNCap_av sm (φ := bx (sc R _) φ ψ) (tens_mem m k) t).trans (funext fun x => congrFun (rankNCap_tens sm h hc (by simpa) m k x.2) x.1)

theorem cocycleL : ((lev n X S O).tot (base χ H)).IsCocycle (X.leviSys S H.π χ H.𝓘) Prod.fst forgetL (dimX K n) (leviCap X S χ O c) := by
  have N := cocycleN h hc
  have v : ((sq n X S).tot H.low).Valid := valid_sq.tot X.valid_sys
  refine ⟨⟨fun γ i => Prod.ext (N.act (firstComponents γ) (firstComponents i)) rfl, fun t l => .of_comb fun r φ a ψ b => ?_, fun γ t l φ m => ?_, fun s t u l φ m => ?_,
    fun s t u l φ m z x hx => ?_⟩, fun s t u l φ m x hx => ?_⟩ <;> rw [← List.length_map firstComponents] at l
  · rw [capL_eq_rankNCap_av sm (cur_mem_sch_sub (add_mem (Submodule.smul_mem _ r a) b))]
    replace a := cur_mem_sch_sub a
    replace b := cur_mem_sch_sub b
    rw [capL_eq_rankNCap_av sm a, capL_eq_rankNCap_av sm b, show cur (r • φ + ψ) = r • cur φ + cur ψ from rfl, (linOn_av_schwartzOnQuotient sm).comb r a b]
    exact funext fun x => congrFun ((N.lin _ l).comb r (av_mem_of_forall_mem sm a a.2.1 x.2) (av_mem_of_forall_mem sm b b.2.1 x.2)) x.1
  all_goals
    have a := cur_mem_sch_sub m
    have k := av_mem_of_forall_mem sm a a.2.1
    simp only [capL_eq_rankNCap_av sm a]
  · rw [capL_eq_rankNCap_av sm (cur_mem_sch_sub ((valid_lev.tot valid_base).sub_act γ _ _ m))]
    ext x
    let L := (v.lin (firstComponents γ)).mk' _
    refine Eq.trans (congrArg₂ (rankNCap X S c · · x.1) (by rw [List.map_map, List.map_map]; rfl) ?_)
      (congrFun (N.eqv (firstComponents γ) _ l _ (k ((X.emb γ.1.2)⁻¹ * x.2))) x.1)
    exact (av_chr_smul_translate sm (comp_mem_schwartzOnQuotient (𝒮' := ⊤) a L L.map_zero fun _ _ => trivial) (X.emb γ.1.2)⁻¹ γ.2.2 x.2).trans (av_comp_linearMap sm a L _)
  · have le := v.sub_anti (List.ne_nil_of_length_eq_add_one l) (List.map_subset firstComponents u)
    refine schwartzOnQuotient_induction a (fun f m ψ k => ?_) fun φ a ψ b x y => ?_
    · simp only [rankNCap_tens sm h hc l (le m) k]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, N.sub _ _ (List.map_subset firstComponents u) l f m, _, av_ps_of_mem_sch sm k, rfl⟩)
    · simp only [(linOn_av_schwartzOnQuotient sm).add _ a _ b, Pi.add_apply, fun x => (N.lin _ l).add _ (le (av_mem_of_forall_mem sm a a.2.1 x)) _ (le (av_mem_of_forall_mem sm b b.2.1 x))]
      exact add_mem x y
  · exact N.null _ _ (List.map_subset firstComponents u) l _ (k x.2) (av_mem_of_forall_mem sm a (cur_apply_mem_null z) _) x.1 (by rwa [List.map_map] at hx ⊢)
  · have := N.closed _ _ (List.map_subset firstComponents u) l _ (k x.2) x.1 (by rwa [List.map_map] at hx ⊢)
    simpa only [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_map] using this

end ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftLevi
