import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.GroupRingLinkage.AugmentationNorm
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatRegularElements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.AugmentedRing
open IsLocalRing Ideal ArtinAllFields ArtinAllFields.CyclicPatchedModules

variable {A : Type} [CommRing A] {G : Type} [CommGroup G] [Fintype G] {χ : G →* A} {𝔞 : Ideal A} {p : ℕ}

theorem gr_triv (p : ℕ) : Triv (ofHom G) (span {(p : IntegralGroupRing₃ G)}) := fun r hr => by
  classical
  have key : ∀ r : IntegralGroupRing₃ G, ∃ c : ℤ, r - c ∈ aug (ofHom G) := fun r => by
    induction r using MonoidAlgebra.induction_on with
    | of g => exact ⟨1, by simpa [ofHom, aug] using (subset_span ⟨g, rfl⟩ : ofHom G g - 1 ∈ aug (ofHom G))⟩
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by convert add_mem hc hd using 1; push_cast; ring⟩
    | smul k a ha =>
      obtain ⟨c, hc⟩ := ha
      exact ⟨k * c, by convert (aug (ofHom G)).mul_mem_left (k : IntegralGroupRing₃ G) hc using 1; rw [zsmul_eq_mul]; push_cast; ring⟩
  obtain ⟨c, hc⟩ := key r
  have h0 : (c : IntegralGroupRing₃ G) * nrm (ofHom G) ∈ span {(p : IntegralGroupRing₃ G)} := by
    convert hr using 1
    linear_combination -(nrm_mul_aug hc)
  have := gr_mem_iff.1 h0 1
  obtain ⟨m, hm⟩ : (p : ℤ) ∣ c := by simpa [nrm, ofHom, MonoidAlgebra.intCast_def, Finsupp.single_apply] using this
  refine Submodule.mem_sup.2 ⟨(c : IntegralGroupRing₃ G), ?_, _, hc, by ring⟩
  rw [hm]
  exact mem_span_singleton'.2 ⟨(m : IntegralGroupRing₃ G), by push_cast; ring⟩

theorem triv_of_flatOver (fl : FlatOver 𝔞 χ) : Triv χ (𝔞 ⊔ span {(p : A)}) := fun x hx => by
  letI : Algebra (IntegralGroupRing₃ G) (A ⧸ 𝔞) := ((Ideal.Quotient.mk 𝔞).comp (grHom χ)).toAlgebra
  haveI : Module.Flat (IntegralGroupRing₃ G) (A ⧸ 𝔞) := fl
  have hmap : ∀ r, algebraMap (IntegralGroupRing₃ G) (A ⧸ 𝔞) r = Ideal.Quotient.mk 𝔞 (grHom χ r) := fun r => rfl
  have := ArtinSoluble.FlatRegular.mem_map_of_mul_mem (A := IntegralGroupRing₃ G) (B := A ⧸ 𝔞) (I := span {(p : IntegralGroupRing₃ G)} ⊔ aug (ofHom G))
    (J := span {(p : IntegralGroupRing₃ G)}) (a := nrm (ofHom G)) (fun r => ⟨gr_triv p r, nrm_mul_mem⟩) (b := Ideal.Quotient.mk 𝔞 x) (by
      rw [hmap, grHom_nrm, ← map_mul, Ideal.map_span, Set.image_singleton, hmap, map_natCast,
        ← Set.image_singleton, ← Ideal.map_span]
      exact Ideal.mem_quotient_iff_mem_sup.2 (sup_comm 𝔞 _ ▸ hx))
  have e : (span {(p : IntegralGroupRing₃ G)} ⊔ aug (ofHom G)).map (algebraMap (IntegralGroupRing₃ G) (A ⧸ 𝔞)) =
      (span {(p : A)} ⊔ aug χ).map (Ideal.Quotient.mk 𝔞) := by
    rw [show algebraMap (IntegralGroupRing₃ G) (A ⧸ 𝔞) = (Ideal.Quotient.mk 𝔞).comp (grHom χ) from rfl, ← Ideal.map_map, Ideal.map_sup (f := grHom χ), map_aug]
    simp [Ideal.map_span]
  rw [e, Ideal.mem_quotient_iff_mem_sup] at this
  rwa [sup_comm 𝔞, sup_right_comm]

variable [IsLocalRing A] [IsNoetherianRing A]

theorem flatOver_of_triv (hp : p.Prime) (pg : IsPGroup p G) (pm : (p : A) ∈ maximalIdeal A) (rp : Reg 𝔞 (p : A))
    (H : Triv χ (𝔞 ⊔ span {(p : A)})) : FlatOver 𝔞 χ := by
  classical
  obtain ⟨X, e, su, inj⟩ := exists_basis hp pg (mem_sup_right (mem_span_singleton_self _)) H
  let ev : (X →₀ IntegralGroupRing₃ G) →+ A := Finsupp.liftAddHom fun b => (AddMonoidHom.mulRight (e b)).comp (grHom χ).toAddMonoidHom
  have hev : ∀ f, ev f = f.sum fun b r => grHom χ r * e b := fun f => rfl
  have hsc : ∀ (r : IntegralGroupRing₃ G) f, ev (r • f) = grHom χ r * ev f := fun r f => by
    rw [hev, hev, Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
    simp [mul_assoc]
  have suM : ∀ m x, ∃ f, x - ev f ∈ 𝔞 ⊔ span {(p : A) ^ m} := by
    intro m
    induction m with
    | zero => exact fun x => ⟨0, mem_sup.2 ⟨x, by simp⟩⟩
    | succ m ih =>
      intro x
      obtain ⟨f, hf⟩ := su x
      obtain ⟨v, hv⟩ := mem_sup.1 hf
      obtain ⟨f', hf'⟩ := ih v
      obtain ⟨w, hw⟩ := mem_sup.1 hf'
      refine ⟨f + (p : IntegralGroupRing₃ G) • f', mem_sup.2 ⟨w, ?_⟩⟩
      rw [map_add, hsc, map_natCast, hev f]
      convert add_mem hv (𝔞.mul_mem_left (p : A) hw) using 1
      ring
  have injM : ∀ m f, ev f ∈ 𝔞 ⊔ span {(p : A) ^ m} → ∀ b, f b ∈ span {(p : IntegralGroupRing₃ G) ^ m} := by
    intro m
    induction m with
    | zero => exact fun f _ b => by simp
    | succ m ih =>
      intro f hf
      have h1 := inj f ((sup_le_sup_left (span_singleton_le_span_singleton.2 (dvd_pow_self _ (Nat.succ_ne_zero m))) 𝔞) hf)
      choose c hc using fun b => mem_span_singleton'.1 (h1 b)
      let f1 : X →₀ IntegralGroupRing₃ G := Finsupp.onFinset f.support (fun b => if b ∈ f.support then c b else 0) fun b hb => by
        by_contra hn; exact hb (if_neg hn)
      have ef : (p : IntegralGroupRing₃ G) • f1 = f := Finsupp.ext fun b => by
        by_cases hb : b ∈ f.support
        · simp only [Finsupp.smul_apply, f1, Finsupp.onFinset_apply, if_pos hb, smul_eq_mul]
          rw [mul_comm, hc]
        · simp only [Finsupp.smul_apply, f1, Finsupp.onFinset_apply, if_neg hb, smul_zero, Finsupp.notMem_support_iff.1 hb]
      obtain ⟨v, hv⟩ := mem_sup.1 hf
      rw [← ef, hsc, map_natCast] at hv
      have h2 := ih f1 (mem_sup.2 ⟨v, rp _ (by convert hv using 1; ring)⟩)
      intro b
      rw [← ef, Finsupp.smul_apply, smul_eq_mul, pow_succ']
      obtain ⟨d, hd⟩ := mem_span_singleton'.1 (h2 b)
      exact mem_span_singleton'.2 ⟨d, by rw [← hd]; ring⟩
  haveI : Module.Finite ℤ (IntegralGroupRing₃ G) := inferInstance
  haveI : IsNoetherianRing (IntegralGroupRing₃ G) := IsNoetherianRing.of_finite ℤ (IntegralGroupRing₃ G)
  unfold FlatOver
  letI alg : Algebra (IntegralGroupRing₃ G) (A ⧸ 𝔞) := ((Ideal.Quotient.mk 𝔞).comp (grHom χ)).toAlgebra
  show Module.Flat (IntegralGroupRing₃ G) (A ⧸ 𝔞)
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx => ?_
  choose x' hx' using fun i => Ideal.Quotient.mk_surjective (x i)
  have hrel : ∑ i, grHom χ (f i) * x' i ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hfx]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hx']; rfl
  let kerV := {k : Fin l → IntegralGroupRing₃ G // ∑ i, f i * k i = 0}
  let W : Submodule A (Fin l → A) := Submodule.span A (Set.range fun k : kerV => fun i => grHom χ (k.1 i)) ⊔ Submodule.pi Set.univ (fun _ => 𝔞)
  obtain ⟨c, hc⟩ : ∃ c, ∀ m y, (p : IntegralGroupRing₃ G) ^ m * y ∈ span (Set.range f) → (p : IntegralGroupRing₃ G) ^ c * y ∈ span (Set.range f) := by
    let K : ℕ →o Ideal (IntegralGroupRing₃ G) :=
      { toFun := fun m => Submodule.comap (LinearMap.mulLeft (IntegralGroupRing₃ G) ((p : IntegralGroupRing₃ G) ^ m)) (span (Set.range f))
        monotone' := fun m n hmn y hy => by
          show (p : IntegralGroupRing₃ G) ^ n * y ∈ span (Set.range f)
          rw [← Nat.sub_add_cancel hmn, pow_add, mul_assoc]
          exact mul_mem_left _ _ hy }
    obtain ⟨c, hc⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance K
    refine ⟨c, fun m y hy => ?_⟩
    have : y ∈ K (max m c) := K.monotone (le_max_left m c) hy
    rwa [← hc _ (le_max_right m c)] at this
  have hW : x' ∈ W := by
    have ne : span {(p : A)} ≠ ⊤ := fun e => (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (e ▸ (span_singleton_le_iff_mem _).2 pm))
    refine (Submodule.Quotient.mk_eq_zero W).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := (Fin l → A) ⧸ W) _ ne).le ((Submodule.mem_iInf _).2 fun n => ?_))
    choose F hF using fun i => suM (n + c) (x' i)
    have hsum : ev (∑ i, f i • F i) ∈ 𝔞 ⊔ span {(p : A) ^ (n + c)} := by
      rw [map_sum, show (∑ i, ev (f i • F i)) = (∑ i, grHom χ (f i) * x' i) - ∑ i, grHom χ (f i) * (x' i - ev (F i)) by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [hsc]; ring]
      exact sub_mem (mem_sup_left hrel) (Ideal.sum_mem _ fun i _ => mul_mem_left _ _ (hF i))
    have hb : ∀ b, ∃ k : kerV, ∀ i, F i b - k.1 i ∈ span {(p : IntegralGroupRing₃ G) ^ n} := fun b => by
      obtain ⟨y, hy⟩ := mem_span_singleton'.1 (injM _ _ hsum b)
      have hy' : ∑ i, f i * F i b = (p : IntegralGroupRing₃ G) ^ (n + c) * y := by
        rw [mul_comm, hy]; simp
      have hI : (p : IntegralGroupRing₃ G) ^ (n + c) * y ∈ span (Set.range f) := hy' ▸ Ideal.sum_mem _ fun i _ => mul_mem_right _ _ (subset_span ⟨i, rfl⟩)
      obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hc _ _ hI)
      refine ⟨⟨fun i => F i b - (p : IntegralGroupRing₃ G) ^ n * μ i, ?_⟩, fun i => mem_span_singleton'.2 ⟨μ i, by ring⟩⟩
      simp only [mul_sub, Finset.sum_sub_distrib, hy']
      rw [show ∑ i, f i * ((p : IntegralGroupRing₃ G) ^ n * μ i) = (p : IntegralGroupRing₃ G) ^ n * ∑ i, μ i • f i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring, hμ]
      ring
    choose k hk using hb
    let U := Finset.univ.biUnion fun i => (F i).support
    let v : Fin l → A := ∑ b ∈ U, e b • fun i => grHom χ ((k b).1 i)
    have hv : v ∈ W := W.sum_mem fun b _ => W.smul_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨k b, rfl⟩))
    have hd : ∀ i, x' i - v i ∈ 𝔞 ⊔ span {(p : A) ^ n} := fun i => by
      have hevU : ev (F i) = ∑ b ∈ U, grHom χ (F i b) * e b :=
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (F i).support) (Finset.mem_univ i)) _ (by simp)
      rw [show x' i - v i = (x' i - ev (F i)) + ∑ b ∈ U, grHom χ (F i b - (k b).1 i) * e b by
        simp [v, hevU, Finset.sum_apply, mul_sub, mul_comm]]
      refine add_mem (sup_le_sup_left (span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_add_right n c))) 𝔞 (hF i))
        (Ideal.sum_mem _ fun b _ => mul_mem_right _ _ ?_)
      obtain ⟨d, hd⟩ := mem_span_singleton'.1 (hk b i)
      rw [← hd, map_mul, map_pow, map_natCast]
      exact mem_sup_right (mul_mem_left _ _ (mem_span_singleton_self _))
    choose d hd' using fun i => mem_sup.1 (hd i)
    have e0 : (Submodule.Quotient.mk x' : (Fin l → A) ⧸ W) = (p : A) ^ n • Submodule.Quotient.mk d := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      rw [show x' - (p : A) ^ n • d = v + (x' - v - (p : A) ^ n • d) by abel]
      exact add_mem hv (Submodule.mem_sup_right fun i _ => by simpa [mul_comm] using hd' i)
    rw [e0, Ideal.span_singleton_pow]
    exact Submodule.smul_mem_smul (mem_span_singleton_self _) trivial
  obtain ⟨w, hw, z, hz, ewz⟩ := Submodule.mem_sup.1 hW
  obtain ⟨cf, hcf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
  rw [Module.isTrivialRelation_iff_vanishesTrivially]
  refine TensorProduct.VanishesTrivially.of_fintype (κ := ↥cf.support) (fun i k => k.1.1 i) (fun k => Ideal.Quotient.mk 𝔞 (cf k.1)) (fun i => ?_)
    (fun k => by simp only [smul_eq_mul]; exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans k.1.2)
  rw [← hx', ← ewz, Pi.add_apply, map_add, Ideal.Quotient.eq_zero_iff_mem.2 (hz i trivial), add_zero, ← hcf,
    Finsupp.sum, Finset.sum_apply, map_sum, ← Finset.sum_coe_sort cf.support]
  refine Finset.sum_congr rfl fun k _ => ?_
  show _ = Ideal.Quotient.mk 𝔞 (grHom χ _) * Ideal.Quotient.mk 𝔞 _
  rw [← map_mul, Pi.smul_apply, smul_eq_mul, mul_comm]

end ArtinAllFieldsProofs.AugmentedRing
