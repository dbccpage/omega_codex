import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LevelConjugation.TransportOfClasses
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology NumberField
open scoped Classical
namespace ArtinGaloisProofs.StandardLevelReduction
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open ArtinSoluble.L.Op
open ArtinSoluble.Z.K (cob)

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]

def cup (c : Ker K N ℂ δ δ) (η : AdelicCochain K N ℂ δ) (t : List (GL (Fin N) K)) (x : FiniteAdelicGeneralLinear₂ K N) : AdelicCochain K N ℂ δ :=
  fun s b => if s.length = low K N + 1 then η (t.take (low K N + 1)) x ᵥ* ez c s (t.drop (low K N)) b x else 0

def prim (c : Ker K N ℂ δ δ) (η : AdelicCochain K N ℂ δ) (t : List (GL (Fin N) K)) (x : FiniteAdelicGeneralLinear₂ K N) : AdelicCochain K N ℂ δ :=
  fun s b => if s.length = low K N then -(η (t.take (low K N + 1)) x ᵥ* ez c s (t.drop (low K N)) b x) else 0

theorem shuffle_value_apply (c : Ker K N ℂ δ δ) (s t : List (GL (Fin N) K)) (b x : FiniteAdelicGeneralLinear₂ K N) :
    ez c s t b x = ez (fun r => c r b x) s t :=
  map_shuffle_value ((Pi.evalAddMonoidHom (fun _ : FiniteAdelicGeneralLinear₂ K N => Matrix δ δ ℂ) x).comp
    (Pi.evalAddMonoidHom (fun _ : FiniteAdelicGeneralLinear₂ K N => FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ) b)) c s t

theorem eilenbergZilber_equivariant {V : GL (Fin N) K →* Matrix δ δ ℂ} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {r : ℕ} {c : Ker K N ℂ δ δ}
    (hc : IsAbsoluteCochain V U r c) (γ γ' : GL (Fin N) K) (s t : List (GL (Fin N) K)) (b x : FiniteAdelicGeneralLinear₂ K N) :
    ez c (s.map (γ * ·)) (t.map (γ' * ·)) (iK K N γ * b) (iK K N γ' * x) * V γ = V γ' * ez c s t b x := by
  rw [shuffle_value_apply, shuffle_value_apply, eilenbergZilber_map]
  have h1 := map_shuffle_value (AddMonoidHom.mulRight (V γ))
    (fun q => c (q.map (Prod.map (γ * ·) (γ' * ·))) (iK K N γ * b) (iK K N γ' * x)) s t
  have h2 := map_shuffle_value (AddMonoidHom.mulLeft (V γ')) (fun q => c q b x) s t
  simp only [AddMonoidHom.coe_mulRight, AddMonoidHom.coe_mulLeft] at h1 h2
  rw [h1, h2]
  exact congrArg (fun F => ez F s t) (funext fun q => hc.left γ γ' q b x)

theorem eilenbergZilber_level_invariant {V : GL (Fin N) K →* Matrix δ δ ℂ} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {r : ℕ} {c : Ker K N ℂ δ δ}
    (hc : IsAbsoluteCochain V U r c) {u u' : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ U) (hu' : u' ∈ U) (s t : List (GL (Fin N) K)) (b x : FiniteAdelicGeneralLinear₂ K N) :
    ez c s t (b * u) (x * u') = ez c s t b x := by
  rw [shuffle_value_apply, shuffle_value_apply]
  exact congrArg (fun F => ez F s t) (funext fun q => hc.right u hu u' hu' q b x)

theorem cob_len (F : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → δ → ℂ) (s : List (GL (Fin N) K))
    (h : ∀ t, t.length + 1 = s.length → F t = 0) : cob F s = 0 := by
  rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_congr s F (fun _ => 0) h, ArtinGaloisProofs.EilenbergZilberSlant.cob_zero]

variable {V : GL (Fin N) K →* Matrix δ δ ℂ} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {r : ℕ} {c : Ker K N ℂ δ δ} {η : AdelicCochain K N ℂ δ}

theorem isCochain_primitive (hc : IsAbsoluteCochain V U r c) (t : List (GL (Fin N) K)) (x : FiniteAdelicGeneralLinear₂ K N) :
    IsComplexCochain V U (prim c η t x) := by
  refine ⟨?_, fun γ s b => ?_, fun u hu s b => ?_⟩
  · funext b
    show (if _ then _ else _) = (0 : δ → ℂ)
    rw [eilenbergZilber_nil_left₂]
    split_ifs
    · simp
    · rfl
  · simp only [prim, List.length_map]
    split_ifs
    · rw [neg_vecMul, vecMul_vecMul]
      have h := eilenbergZilber_equivariant hc γ 1 s (t.drop (low K N)) b x
      simp only [one_mul, List.map_id', map_one] at h
      rw [h]
    · rw [zero_vecMul]
  · simp only [prim]
    have h := eilenbergZilber_level_invariant hc hu U.one_mem s (t.drop (low K N)) b x
    rw [mul_one] at h
    rw [h]

theorem cob_cup (hcc : cob c = 0) (hcl : cob η = 0) (hdeg : ∀ s, s.length ≠ low K N + 1 → η s = 0)
    (t : List (GL (Fin N) K)) (x : FiniteAdelicGeneralLinear₂ K N) :
    cob (fun u => cup c η u x) t = if low K N + 2 ≤ t.length then cob (prim c η t x) else 0 := by
  funext s b
  rw [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply]
  split_ifs with ht
  · rw [ArtinSoluble.Z.K.cob_apply]
    by_cases hs : s.length = low K N + 1
    · let p : (δ → ℂ) →+ Matrix δ δ ℂ →+ (δ → ℂ) :=
        AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun M => v ᵥ* M) fun M M' => vecMul_add M M' v)
          fun v v' => by ext M : 1; exact add_vecMul M v v'
      have hl := leib p (low K N) (fun u => η u x) (fun u => ez c s u b x) t ht
      have e1 : cob (fun u => η u x) (t.take (low K N + 2)) = 0 := by
        rw [← ArtinSoluble.Z.K.cob_apply, hcl]; rfl
      have h0 : c [] = 0 := by
        have := congrFun hcc [((1 : GL (Fin N) K), (1 : GL (Fin N) K))]
        simpa [ArtinSoluble.Z.K.cob_cons, ArtinSoluble.Z.K.cob_nil] using this
      have e2 : cob (fun u => ez c s u b x) (t.drop (low K N)) =
          (-1 : ℤ) ^ s.length • cob (fun u => ez c u (t.drop (low K N)) b x) s := by
        have := congrFun (congrFun (coboundary_shuffle_value_of_closed c hcc h0 s (t.drop (low K N))) b) x
        rw [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply] at this
        rw [this]
        simp only [Pi.smul_apply, ArtinSoluble.Z.K.cob_apply]
      rw [e1, e2, map_zero, AddMonoidHom.zero_apply, zero_add, map_zsmul, smul_smul, hs] at hl
      have e3 : (-1 : ℤ) ^ low K N * (-1) ^ (low K N + 1) = -1 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]; simp
      rw [e3, neg_one_smul] at hl
      have hR : cob (fun u => prim c η t x u b) s =
          -(p (η (t.take (low K N + 1)) x)) (cob (fun u => ez c u (t.drop (low K N)) b x) s) := by
        refine Eq.trans ?_ (ArtinSoluble.Z.K.map_cob (-(p (η (t.take (low K N + 1)) x))) _ _).symm
        refine ArtinGaloisProofs.EilenbergZilberSlant.cob_congr (A := δ → ℂ) s _ _ fun u hu => ?_
        simp only [prim, if_pos (show u.length = low K N by omega)]
        rfl
      refine Eq.trans ?_ (hl.trans (Eq.trans ?_ hR.symm))
      · exact ArtinGaloisProofs.EilenbergZilberSlant.cob_congr t _ _ fun u _ => if_pos hs
      · rfl
    · have l : cob (fun u => cup c η u x s b) t = 0 := by
        rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_congr t (fun u => cup c η u x s b) (fun _ => 0) fun u _ => if_neg hs, ArtinGaloisProofs.EilenbergZilberSlant.cob_zero]
      rw [l, ArtinGaloisProofs.EilenbergZilberSlant.cob_congr s (fun u => prim c η t x u b) (fun _ => 0) fun u hu => if_neg (by omega),
        ArtinGaloisProofs.EilenbergZilberSlant.cob_zero]
  · show cob (fun u => cup c η u x s b) t = 0
    rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_congr t _ (fun _ => 0) fun u hu => ?_, ArtinGaloisProofs.EilenbergZilberSlant.cob_zero]
    simp only [cup]
    split_ifs
    · rw [hdeg _ (by simp only [List.length_take]; omega)]; simp
    · rfl

theorem integ_apply (f : Chain K N) (g : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → AdelicCochain K N ℂ δ)
    (s : List (GL (Fin N) K)) (b : FiniteAdelicGeneralLinear₂ K N) : integ f g s b = integ f fun t x => g t x s b := by
  simp [integ, Finsupp.sum, Finset.sum_apply]

theorem cap_eq (f : Chain K N) (hf : ∀ x ∈ f.support, x.1.length = top K N)
    (hdeg : ∀ s, s.length ≠ low K N + 1 → η s = 0) :
    cap f c η = (-1 : ℤ) ^ (low K N + 1) • integ f (cup c η) := by
  funext s b
  rw [Pi.smul_apply, Pi.smul_apply, integ_apply]
  show (-1 : ℤ) ^ s.length • integ f (fun t x => η (t.take s.length) x ᵥ* ez c s (t.drop (s.length - 1)) b x) = _
  by_cases hs : s.length = low K N + 1
  · simp only [cup, if_pos hs]
    rw [hs, Nat.add_sub_cancel]
  · simp only [cup, if_neg hs]
    have z : integ f (fun (_ : List (GL (Fin N) K)) (_ : FiniteAdelicGeneralLinear₂ K N) => (0 : δ → ℂ)) = 0 := by simp [integ]
    rw [z, smul_zero]
    have z' : integ f (fun t x => η (t.take s.length) x ᵥ* ez c s (t.drop (s.length - 1)) b x) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hl := hf q hq
      beta_reduce
      by_cases h2 : (q.1.take s.length).length = low K N + 1
      · rw [List.length_take] at h2
        rw [List.drop_eq_nil_of_le (by omega), eilenbergZilber_nil_right₂]
        simp
      · rw [hdeg _ h2]; simp
    rw [z', smul_zero]

theorem map_integ {A B : Type} [AddCommGroup A] [AddCommGroup B] {F : Type} [FunLike F A B]
    [AddMonoidHomClass F A B] (p : F) (f : Chain K N) (g : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) :
    p (integ f g) = integ f fun t x => p (g t x) := by
  simp only [integ, Finsupp.sum, map_sum, map_zsmul]

theorem cap_shift {𝔣 : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N} (hf : IsFund 𝔣) (a : FiniteAdelicGeneralLinear₂ K N) (hU : IsNeat U)
    (hc : IsAbsoluteCochain V U r c) (hcc : cob c = 0) (hsp : ∀ t, ¬ Spans (t.map Prod.snd) → c t = 0)
    (hη : IsComplexCochain V U η) (hcl : cob η = 0) (hdeg : ∀ s, s.length ≠ low K N + 1 → η s = 0)
    (ξ : AdelicCochain K N ℂ δ →ₗ[ℂ] ℂ) (hξ : ∀ θ, IsComplexCochain V U θ → ξ (cob θ) = 0) :
    ξ (trI a (cap (𝔣 (cj a U)) (fun t b b' => c t (b * a⁻¹) (b' * a⁻¹)) (tr a η))) = ξ (cap (𝔣 U) c η) := by
  have hdeg' : ∀ s, s.length ≠ low K N + 1 → tr a η s = 0 := fun s hs => by
    funext b; show η s (b * a⁻¹) = 0; rw [hdeg s hs]; rfl
  rw [cap_eq _ (hf.deg _) hdeg', cap_eq _ (hf.deg _) hdeg]
  simp only [map_zsmul]
  congr 1
  rw [map_integ (trI a), map_integ ξ, map_integ ξ]
  let g : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → ℂ := fun t x => ξ (cup c η t x)
  have hshift : ∀ t b, trI a (cup (fun t b b' => c t (b * a⁻¹) (b' * a⁻¹)) (tr a η) t b) = cup c η t (b * a⁻¹) := by
    intro t b
    funext s b0
    show (if _ then η (t.take _) (b * a⁻¹) ᵥ* ez (fun t b b' => c t (b * a⁻¹) (b' * a⁻¹)) s _ (b0 * a) b else 0) = _
    rw [shuffle_value_apply]
    simp only [mul_inv_cancel_right]
    rw [← shuffle_value_apply]
    rfl
  simp only [hshift]
  show integ (𝔣 (cj a U)) (fun t b => g t (b * a⁻¹)) = integ (𝔣 U) g
  have g_span : ∀ t, ¬ Spans t → ∀ x, g t x = 0 := by
    intro t ht x
    have z : cup c η t x = 0 := by
      funext s b
      show (if _ then _ else _) = (0 : δ → ℂ)
      split_ifs
      · rw [shuffle_value_eq_zero_of_vanish c s _ fun q hq => hsp q fun h => ht fun v hv => h v fun γ hγ => ?_]
        · simp
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hγ
          exact hv _ (List.mem_of_mem_drop (hq p hp))
      · rfl
    show ξ (cup c η t x) = 0
    rw [z, map_zero]
  have g_inv : ∀ (γ : GL (Fin N) K) t x, ∀ u ∈ U, g (t.map (γ * ·)) (iK K N γ * x * u) = g t x := by
    intro γ t x u hu
    refine congrArg ξ (funext fun s => funext fun b => ?_)
    simp only [cup, ← List.map_take, ← List.map_drop]
    split_ifs
    · rw [hη.right _ hu]
      have h1 := eilenbergZilber_level_invariant hc U.one_mem hu s ((t.drop (low K N)).map (γ * ·)) b (iK K N γ * x)
      rw [mul_one] at h1
      have h2 := eilenbergZilber_equivariant hc 1 γ s (t.drop (low K N)) b x
      simp only [one_mul, List.map_id', map_one, mul_one] at h2
      rw [h1, h2, ← vecMul_vecMul, hη.left]
    · rfl
  have g_cob : ∀ t x, cob (fun u => g u x) t = 0 := by
    intro t x
    show cob (fun u => ξ (cup c η u x)) t = 0
    rw [← ArtinSoluble.Z.K.map_cob, cob_cup hcc hcl hdeg]
    split_ifs
    · exact hξ _ (isCochain_primitive hc t x)
    · exact map_zero ξ
  let c3 : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → ℂ :=
    fun t x x' => if (x * a)⁻¹ * x' ∈ cj a U then g t x else 0
  have h1 : cob c3 = 0 := by
    funext t x x'
    rw [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply]
    by_cases h : (x * a)⁻¹ * x' ∈ cj a U
    · rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_congr t _ (fun u => g u x) fun u _ => if_pos h]; exact g_cob t x
    · rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_congr t _ (fun _ => 0) fun u _ => if_neg h, ArtinGaloisProofs.EilenbergZilberSlant.cob_zero]; rfl
  have h2 : ∀ t, ¬ Spans t → c3 t = 0 := by
    intro t ht; funext x x'
    show (if _ then _ else _) = (0 : ℂ)
    rw [g_span t ht]; simp
  have h3 : ∀ γ t x x', ∀ u ∈ U, ∀ v ∈ cj a U,
      c3 (t.map (γ * ·)) (iK K N γ * x * u) (iK K N γ * x' * v) = c3 t x x' := by
    intro γ t x x' u hu v hv
    show (if _ then _ else _) = (if _ then _ else _)
    have e : (iK K N γ * x * u * a)⁻¹ * (iK K N γ * x' * v) = (a⁻¹ * u⁻¹ * a) * ((x * a)⁻¹ * x') * v := by group
    rw [e, g_inv γ t x u hu]
    have m := (mem_cj' a U).2 (inv_mem hu)
    simp only [Subgroup.mul_mem_cancel_right _ hv, Subgroup.mul_mem_cancel_left _ m]
  have hV : IsNeat (cj a U) := isNeat_conj_level a hU
  have h4 : ∃ C, IsCompact C ∧ ∀ t x x', c3 t x x' ≠ 0 → x⁻¹ * x' ∈ C := by
    refine ⟨(a * ·) '' (cj a U : Set (FiniteAdelicGeneralLinear₂ K N)), hV.compact.image (continuous_const.mul continuous_id), ?_⟩
    intro t x x' h
    by_cases hm : (x * a)⁻¹ * x' ∈ cj a U
    · exact ⟨_, hm, by group⟩
    · exact absurd (if_neg hm) h
  have key := hf.fubini U (cj a U) hU hV ℂ c3 h1 h2 h3 h4
  have eL : (fun t x => ∑ᶠ x' : FiniteAdelicGeneralLinear₂ K N ⧸ cj a U, c3 t x x'.out) = g := by
    funext t x
    rw [finsum_eq_single _ (QuotientGroup.mk (x * a))]
    · exact if_pos (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm)
    · intro q hq
      refine if_neg fun hm => hq ?_
      rw [← QuotientGroup.out_eq' q]
      exact (QuotientGroup.eq.2 hm).symm
  have eR : (fun t x' => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, c3 t x.out x') = fun t b => g t (b * a⁻¹) := by
    funext t x'
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (x' * a⁻¹)
    rw [finsum_eq_single _ (QuotientGroup.mk (x' * a⁻¹))]
    · rw [hu]
      show (if _ then _ else _) = _
      rw [if_pos]
      · simpa using g_inv 1 t (x' * a⁻¹) _ u.2
      · rw [show (x' * a⁻¹ * u.1 * a)⁻¹ * x' = a⁻¹ * u.1⁻¹ * a by group]
        exact (mem_cj' a U).2 (inv_mem u.2)
    · intro q hq
      refine if_neg fun hm => hq ?_
      rw [← QuotientGroup.out_eq' q]
      refine QuotientGroup.eq.2 ?_
      have := (mem_conjLevel_iff a U).1 hm
      rwa [show a * ((q.out * a)⁻¹ * x') * a⁻¹ = q.out⁻¹ * (x' * a⁻¹) by group] at this
  rw [eL, eR] at key
  exact key.symm

end ArtinGaloisProofs.StandardLevelReduction
