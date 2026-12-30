import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Derivations
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Defs
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.HigherMoments
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev Sh
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {R R' : Type} [CommRing R] [CommRing R']

variable (S) in
def Fac (U : OpenSubgroup S.LevelClassGroup) (f : F.G → ZMod p) : Prop := ∃ c : S.LevelClassGroup ⧸ U.toSubgroup → ZMod p, f = fun g => c (S.toCl g)

variable (S) in
abbrev monos : Submonoid (F.G → ZMod p) := Submonoid.closure (S.homs (ZMod p) : Set (F.G → ZMod p))

variable (S) in
theorem exists_fac : ∃ U, ∀ f ∈ monos S, Fac S U f := by
  refine ⟨⟨_, IsFiniteZpModule.isOpen_range_pow S.LevelClassGroup 1⟩, fun f hf => ?_⟩
  induction hf using Submonoid.closure_induction with
  | one => exact ⟨1, rfl⟩
  | mul _ _ _ _ a b => obtain ⟨a, rfl⟩ := a; obtain ⟨b, rfl⟩ := b; exact ⟨a * b, rfl⟩
  | mem f hf =>
    obtain ⟨c, hc⟩ := S.mem_homs_iff.1 hf
    exact ⟨fun x => (QuotientGroup.lift _ c (by rintro _ ⟨a, rfl⟩; exact Multiplicative.toAdd.injective (by simp)) x).toAdd, funext hc⟩

theorem continuous_fac {U : OpenSubgroup S.LevelClassGroup} (c : S.LevelClassGroup ⧸ U.toSubgroup → ZMod p) : Continuous fun a : S.LevelClassGroup => ((c a).val : ℤ_[p]) :=
  have := QuotientGroup.discreteTopology U.isOpen'
  (continuous_of_discreteTopology (f := fun a => ((c a).val : ℤ_[p]))).comp continuous_quot_mk

theorem isFn {f} (hf : f ∈ monos S) : S.IsFn fun g => (f g).val := by
  obtain ⟨U, h⟩ := exists_fac S
  obtain ⟨c, rfl⟩ := h f hf
  exact ⟨⟨_, continuous_fac c⟩, rfl⟩

theorem der_fac [PComplete p R] {U : OpenSubgroup S.LevelClassGroup} [Fintype (S.LevelClassGroup ⧸ U.toSubgroup)] (c : S.LevelClassGroup ⧸ U.toSubgroup → ZMod p) (μ : Iwasawa R S.LevelClassGroup) :
    ∃ r, (S.der μ fun g => c (S.toCl g)) = p * r + ∑ a, (Iwasawa.proj U μ).coeff a * (c a).val := by
  obtain ⟨r, h⟩ := pow_dvd_moment_sub_sum μ (continuous_fac c) 1 U (fun a => (c a).val) fun g => by rw [Int.cast_natCast, sub_self]; exact dvd_zero _
  rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _, pow_one] at h
  simp only [Int.cast_natCast] at h
  exact ⟨r, (int_comp μ fun a : S.LevelClassGroup => ((c a).val : ℤ_[p])).trans (eq_add_of_sub_eq h)⟩

theorem exists_groupDer {Q : Type} [CommGroup Q] [Finite Q] {g : R →+* R'} {D : R → R'} (h : IsDer g D) (η : Q → R') (hη : ∀ a b, η (a * b) = η a + η b) :
    ∃ Δ, IsDer (MonoidAlgebra.mapRingHom Q g) Δ ∧ (∀ μ a, (Δ μ).coeff a = D (μ.coeff a) - g (μ.coeff a) * η a) ∧
      ∀ a r, Δ (.single a r) = .single a (D r - g r * η a) := by
  obtain ⟨Δ, e⟩ : ∃ Δ : MonoidAlgebra R Q → MonoidAlgebra R' Q, ∀ μ a, (Δ μ).coeff a = D (μ.coeff a) - g (μ.coeff a) * η a :=
    ⟨fun μ => .ofCoeff (Finsupp.equivFunOnFinite.symm fun a => D (μ.coeff a) - g (μ.coeff a) * η a), fun _ _ => rfl⟩
  have ad (a b) : Δ (a + b) = Δ a + Δ b := by ext; simp [e, h.add]; ring
  have z : Δ 0 = 0 := by simpa using ad 0 0
  have s (a r) : Δ (.single a r) = .single a (D r - g r * η a) := by
    ext b; rw [e]; by_cases k : a = b <;> simp [k, h.zero]
  refine ⟨Δ, ⟨ad, fun a b => ?_⟩, e, s⟩
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [z]
  | add a a' h h' => simp only [add_mul, ad, h, h', map_add]; ring
  | single a r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp [z]
    | add a a' h h' => simp only [mul_add, ad, h, h', map_add]; ring
    | single b t =>
      simp only [MonoidAlgebra.single_mul_single, s, MonoidAlgebra.mapRingHom_single]
      rw [mul_comm b, ← MonoidAlgebra.single_add, h.mul, hη, map_mul]; congr 1; ring

theorem der_L [CharP R' p] [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R'] {g : R →+* R'} {D : R → R'} {f} {x : Pt O (S.Tor N) R}
    (h : IsTwistingDerivation k g D f x) (hU : S.HasSplitArtinAndInjectiveUnits) (lt : k + 1 ≤ N) (near : S.Near (x.pull (head S k N)))
    (near' : S.Near ((x.pull (head S k N)).map g)) (θ : S.BoundedMeasures (x.pull (head S k N)).centre) {φ} (hφ : φ ∈ monos S) :
    D (S.der (θ.L (x.pull (head S (k + 1) N))) φ) = g (S.der (θ.L (x.pull (head S (k + 1) N))) (PadicInt.toZMod ∘ cls f * φ)) := by
  have := near.pComplete
  obtain ⟨U, fac⟩ := exists_fac S
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  obtain ⟨c, rfl⟩ := fac φ hφ
  obtain ⟨η, hη⟩ := fac (PadicInt.toZMod ∘ cls f) (Submonoid.subset_closure ⟨fun g g' => by simp only [Function.comp_apply, (cls_mem f).1, map_add],
    fun g hg => by simp only [Function.comp_apply, (cls_mem f).2 g hg, map_zero]⟩)
  have eη (a : S.LevelClassGroup) : ((η a).cast : R') = padicIntHom p R' (f a).toAdd := by
    rw [← S.toCl_out a, ← congrFun hη, ← padicIntHom_unique ((ZMod.castHom dvd_rfl R').comp PadicInt.toZMod)]; rfl
  obtain ⟨Δ, hΔ, co, si⟩ := exists_groupDer h.der (fun a => (η a).cast) (QuotientGroup.mk_surjective.forall₂.2 fun a b => by
    simp only [← QuotientGroup.mk_mul, eη, map_mul, toAdd_mul, map_add])
  have : CharP (MonoidAlgebra R' (S.LevelClassGroup ⧸ U.toSubgroup)) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (algebraMap R' _), CharP.cast_eq_zero, map_zero])
  have key : Δ (Iwasawa.proj U (θ.L (x.pull (head S (k + 1) N)))) = 0 := by
    refine der_val (der_comp hΔ (Iwasawa.proj U).toRingHom) θ ?_ ?_ fun ⟨t, c⟩ => ?_
    · rw [divTw_fst, head_trunc]; exact BoundedMeasures.over_iwasawa (near.over le_rfl) _
    · rw [divTw_fst, head_trunc, Pt.map_map, show ((MonoidAlgebra.mapRingHom _ g).comp (Iwasawa.proj U).toRingHom).comp (algebraMap R _) =
        (algebraMap R' _).comp g from RingHom.ext fun r => by simp, ← Pt.map_map, map_pt]
      exact complete_of_finite near'.complete (RingHom.finite_algebraMap.2 inferInstance)
    have a : head S (k + 1) N (S.trunc k t) = head S k N t := by
      funext i
      simp only [head_apply, Fld.Lev.Sd.trunc_apply, Fin.snoc]
      split_ifs <;> first | rfl | omega
    have e : tw k N f (head S (k + 1) N (S.trunc k t * (S.glob (Fin.last k) c)⁻¹)) = f c := by
      rw [show S.glob (Fin.last k) c = S.emb _ (S.sec c) from rfl]
      simp only [map_mul, map_inv, a, tw_head, head_emb lt, tw_emb, Fin.val_castLE, Fin.val_last, le_refl, if_true, one_mul, inv_inv, hU.artin_section]
    rw [← Pt.coe_chr, Pt.chr_pull, Pt.coe_chr, Pt.germ_of, divTw_apply, RingHom.map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, proj_algebraMap, proj_of, MonoidAlgebra.single_mul_single, QuotientGroup.mk_one, one_mul, mul_one, si,
      Pt.chr_pull, h.chr, e, eη, sub_self, MonoidAlgebra.single_zero]
  generalize θ.L (x.pull (head S (k + 1) N)) = μ at key ⊢
  have k (a) : D ((Iwasawa.proj U μ).coeff a) = g ((Iwasawa.proj U μ).coeff a) * (η a).cast := by rw [← sub_eq_zero, ← co, key]; rfl
  obtain ⟨r, hr⟩ := der_fac c μ
  obtain ⟨s, hs⟩ := der_fac (η * c) μ
  rw [hη, hr]
  refine .trans ?_ (congrArg g hs).symm
  have su (u : S.LevelClassGroup ⧸ U.toSubgroup → R) : D (∑ a, u a) = ∑ a, D (u a) := map_sum (AddMonoidHom.mk' D h.der.add) _ _
  simp only [h.der.add, su, h.der.mul, h.der.natCast, map_add, map_mul, map_sum, map_natCast, CharP.cast_eq_zero, mul_zero, zero_mul, zero_add, k]
  exact Finset.sum_congr rfl fun a _ => by simp only [ZMod.natCast_val, Pi.mul_apply, ZMod.cast_mul']; ring

theorem leibniz [CharP R p] (μ ν : Iwasawa R S.LevelClassGroup) {f} (hf : f ∈ monos S) (u v : Fin n → F.G → ZMod p)
    (hu : ∀ i, u i ∈ monos S ∧ v i ∈ monos S) (h : ∀ a b, f (a * b) = ∑ i, u i a * v i b) :
    S.der (μ * ν) f = ∑ i, S.der μ (u i) * S.der ν (v i) := by
  have := (isFn hf).dvd_int_mul μ ν (fun i g => (u i g).val) (fun i g => (v i g).val) p (fun i => (hu i).imp isFn isFn) fun a b =>
    Fld.Lev.Sd.p_dvd (by simp only [map_sub, map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val, h, sub_self])
  rwa [CharP.cast_eq_zero, zero_dvd_iff, sub_eq_zero] at this

theorem jet_mul (hU : S.HasSplitArtinAndInjectiveUnits) {K : Type} [Field K] [CharP K p] {v : S.primes} {m : _ → R} {m' : _ → K} (h : IsJet v m) {ι : R →+* K}
    (inj : Function.Injective ι) {μ ν : Iwasawa K S.LevelClassGroup} (hμ : IsUnit μ) (e : ∀ f ∈ monos S, S.der ν f = ι (m f))
    (e' : ∀ f ∈ monos S, m' f = S.der (μ * ν) f) : IsJet v m' := by
  have hc : S.der μ 1 ≠ 0 := by
    simp only [Fld.Lev.der, Pi.one_apply, ZMod.val_one, Nat.cast_one]
    exact (int_one μ).trans_ne (hμ.map _).ne_zero
  have M {η} (h : η ∈ S.homs (ZMod p)) : η ∈ monos S := Submonoid.subset_closure h
  have M2 {η ξ} (h : η ∈ S.homs (ZMod p)) (h' : ξ ∈ S.homs (ZMod p)) := mul_mem (M h) (M h')
  have s := S.σ_mem
  have z0 : S.der ν 1 = 0 := by rw [e _ (one_mem _), h.zero, map_zero]
  have z1 {η} (a : η ∈ S.homs (ZMod p)) : S.der ν η = 0 := by rw [e _ (M a), h.one _ a, map_zero]
  have h2 {η ξ} (a : η ∈ S.homs (ZMod p)) (b : ξ ∈ S.homs (ZMod p)) : m' (η * ξ) = S.der μ 1 * ι (m (η * ξ)) := by
    rw [e' _ (M2 a b), leibniz μ ν (M2 a b) ![1, η, ξ, η * ξ] ![η * ξ, ξ, η, 1] (by simp [Fin.forall_fin_succ, M a, M b, M2 a b])
      fun _ _ => by simp [Fin.sum_univ_succ, a.1, b.1]; ring]
    simp [Fin.sum_univ_succ, z0, z1 a, z1 b, e _ (M2 a b)]
  have h3 {η} (a : η ∈ S.homs (ZMod p)) : m' (η * (F.σ * F.σ)) = S.der μ 1 * ι (m (η * (F.σ * F.σ))) + 2 * S.der μ F.σ * ι (m (η * F.σ)) := by
    have t := mul_mem (M a) (M2 s s)
    rw [e' _ t, leibniz μ ν t ![1, F.σ, F.σ, F.σ * F.σ, η, η * F.σ, η * F.σ, η * (F.σ * F.σ)]
      ![η * (F.σ * F.σ), η * F.σ, η * F.σ, η, F.σ * F.σ, F.σ, F.σ, 1] (by simp [Fin.forall_fin_succ, M a, M s, M2 a s, M2 s s, t])
      fun _ _ => by simp [Fin.sum_univ_succ, a.1, s.1]; ring]
    simp [Fin.sum_univ_succ, z0, z1 a, z1 s, e _ (M2 a s), e _ (M2 s s), e _ t, h.two]; ring
  have k0 (a : S.U₀) := (BaseChange₃.isKummer_kummerClass_of_hypU hU a.2.1).1
  have k1 (a : S.U) := (BaseChange₃.isKummer_kummerClass_of_hypU hU a.2).1
  have ne {r : R} {t : K} (h : r ≠ 0) (e : t = S.der μ 1 ^ 3 * ι r) : t ≠ 0 := e ▸ mul_ne_zero (pow_ne_zero _ hc) ((map_ne_zero_iff ι inj).2 h)
  refine ⟨?_, fun η a => ?_, by rw [h2 s s, h.two]; simp, ?_, fun l η u g a b => ?_⟩
  · rw [e' _ (one_mem _), leibniz μ ν (one_mem _) ![1] ![1] (by simp) (by simp)]; simp [z0]
  · rw [e' _ (M a), leibniz μ ν (M a) ![η, 1] ![1, η] (by simp [M a]) (by simp [a.1])]; simp [z0, z1 a]
  · obtain ⟨a, τ, hτ, d⟩ := h.indep
    refine ⟨a, τ, hτ, ne d ?_⟩
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val, h3 (k0 _), h2 (k0 _) (k0 _), h2 (k0 _) s, map_add, map_sub, map_mul]; ring
  · obtain ⟨τ, hτ, d⟩ := h.hilbert l η u g a b
    refine ⟨τ, hτ, ne d ?_⟩
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [h2 (k0 _) (k0 _), h2 (k0 _) (k1 _), h2 (k0 _) s, map_sub, map_mul]; ring

theorem jet_L (hU : S.HasSplitArtinAndInjectiveUnits) [IsLocalRing R] {x : Pt O (S.Tor (N + 1)) R} {𝔰 : Ideal (S.𝔸 O N)} {θ : S.BoundedMeasures 𝔰} (hθ : Th.IsKatz θ)
    (near : S.Near (x.pull (S.trunc N))) (le : (x.pull (S.trunc N)).centre ≤ 𝔰) (i : Fin N)
    (hz : ∀ l ≠ i, S.zeta ∉ S.ratios x.centre l.castSucc (Fin.last N)) {K : Type} [Field K] (g : R →+* K) (hg : RingHom.ker g = maximalIdeal R)
    {v : S.primes} {𝔭} (h : IsJet v fun f => Ideal.Quotient.mk 𝔭 (S.zetaDifferential f)) (e𝔭 : S.ratios x.centre i.castSucc (Fin.last N) = 𝔭) :
    IsJet v fun f => g (S.der (θ.L x) f) := by
  have := near.pComplete
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast g p).symm.trans (hg.ge (PComplete.mem_maximalIdeal p R)))
  obtain ⟨c, hc⟩ := hθ.reduce S (.refl S)
  have e := hc ((x.germ S.LevelClassGroup).pull (S.divTw S N)) (by rw [divTw_fst]; exact BoundedMeasures.over_iwasawa (near.over le) _)
  simp only [divTw_mulTw] at e
  rw [divTw_fst, map_pt, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← mul_assoc, Ideal.map_iSup] at e
  have u : IsUnit (∏ j ∈ Finset.univ.erase i, (rat x j.castSucc (Fin.last N)).taylor S.zeta) := IsUnit.prod_iff.2 fun j hj => by
    rw [Iwasawa.isUnit_iff, Pt.aug_taylor]
    exact not_not.1 (hz j (Finset.ne_of_mem_erase hj))
  have l : (maximalIdeal R).map (algebraMap R _) ≤ RingHom.ker (mapCoeff S.LevelClassGroup g) :=
    Ideal.map_le_of_le_comap fun r m => by simp [RingHom.mem_ker.1 (hg.ge m)]
  replace e := (RingHom.sub_mem_ker_iff _).1 (l (Ideal.map_mono (iSup_le near.map_globalCharacterIdeal_le_of_near) e))
  obtain rfl : 𝔭 = RingHom.ker ((rat x i.castSucc (Fin.last N)).map g) := by rw [← e𝔭, Pt.map, ← RingHom.comap_ker, hg]; rfl
  refine jet_mul hU h (RingHom.kerLift_injective _) (((c.isUnit.map ((x.germ S.LevelClassGroup).pull (S.divTw S N))).mul u).map (mapCoeff S.LevelClassGroup g))
    (ν := ((rat x i.castSucc (Fin.last N)).map g).taylor S.zeta) (fun f hf => (apply_zetaMul (isFn hf) _).symm) fun f hf => ?_
  rw [Pt.taylor_map, Pt.map_apply, ← RingHom.map_mul, ← e]
  exact map_int _ (isFn hf) g

end ArtinAllFields.EisensteinContinuation₃.WildCollision.HigherMoments
