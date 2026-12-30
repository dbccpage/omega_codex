import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.JacobianCriterion.CotangentDerivation
import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.YSmooth
open ArtinAllFields.Gal Module IsLocalRing

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {I : Ideal R} {d : ℕ} {a : ℕ}

theorem cut_data (h : IsCut p I d) : ∃ (a : ℕ) (π : PS p a →+* R) (n : ℕ) (s : Fin n → PS p a),
    Function.Surjective π ∧ I.comap π = Ideal.span (Set.range s) ∧ n + d ≤ a := by
  obtain ⟨a, π, s, h1, h2, h3⟩ := h
  refine ⟨a, π, s.card, fun i => (s.equivFin.symm i : PS p a), h1, ?_, h3⟩
  rw [h2]
  congr 1
  ext x
  constructor
  · exact fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩
  · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2

section Main
variable {π : PS p a →+* R} (hπ : Function.Surjective π) {n : ℕ} {s : Fin n → PS p a}
  (hk : I.comap π = Ideal.span (Set.range s)) {z : Point R} (hI : I ≤ z.ker) (hp : (p : R) ∈ z.ker)

def jacAt (π : PS p a →+* R) (s : Fin n → PS p a) (z : Point R) : Matrix (Fin n) (Fin a) z.k :=
  .of fun j i => z.f (π (pd i (s j)))

include hk hI in
theorem apply_s (j : Fin n) : z.f (π (s j)) = 0 :=
  hI (show s j ∈ I.comap π by rw [hk]; exact Ideal.subset_span ⟨j, rfl⟩)

include hk in
theorem s_mem (j : Fin n) : π (s j) ∈ I :=
  show s j ∈ I.comap π by rw [hk]; exact Ideal.subset_span ⟨j, rfl⟩

include hπ hp in
theorem der_formula (D : Der z.f (I : Set R)) (f : PS p a) :
    D.1 (π f) = ∑ i, D.1 (π (MvPowerSeries.X i)) * z.f (π (pd i f)) :=
  deriv_eq (z.f.comp π) (by simpa using hp) (fun f => D.1 (π f)) (fun x y => by
    show D.1 (π (x + y)) = _
    rw [map_add]; exact D.2.1 _ _) (fun x y => by
    show D.1 (π (x * y)) = _
    rw [map_mul]; exact D.2.2.1 _ _) f

include hπ hk hI hp in
theorem exists_derEquiv : Nonempty (Der z.f (I : Set R) ≃ₗ[z.k] LinearMap.ker (jacAt π s z).mulVecLin) := by
  let Φ : Der z.f (I : Set R) →ₗ[z.k] (Fin a → z.k) :=
    { toFun := fun D i => D.1 (π (MvPowerSeries.X i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ : ∀ D, Φ D ∈ LinearMap.ker (jacAt π s z).mulVecLin := fun D => by
    rw [LinearMap.mem_ker]
    funext j
    have := der_formula hπ hp D (s j)
    rw [D.2.2.2 _ (s_mem hk j)] at this
    show (jacAt π s z).mulVec (Φ D) j = 0
    rw [this]
    simp only [Matrix.mulVec, dotProduct, jacAt, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨LinearEquiv.ofBijective (Φ.codRestrict _ hΦ) ⟨fun D E h => ?_, fun v => ?_⟩⟩
  · refine Subtype.ext (funext fun r => ?_)
    obtain ⟨f, rfl⟩ := hπ r
    rw [der_formula hπ hp D, der_formula hπ hp E]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show D.1 (π (MvPowerSeries.X i)) = E.1 (π (MvPowerSeries.X i)) from congrFun (congrArg Subtype.val h) i]
  · let D0 : PS p a → z.k := fun f => ∑ i, v.1 i * z.f (π (pd i f))
    have add0 : ∀ x y, D0 (x + y) = D0 x + D0 y := fun x y => by simp [D0, mul_add, Finset.sum_add_distrib]
    have mul0 : ∀ x y, D0 (x * y) = z.f (π x) * D0 y + z.f (π y) * D0 x := fun x y => by
      simp only [D0, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have kill : ∀ f, π f ∈ I → D0 f = 0 := fun f hf => by
      have hf' : f ∈ Ideal.span (Set.range s) := hk ▸ hf
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf'
      change AddMonoidHom.mk' D0 add0 _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      show D0 (c j * s j) = 0
      rw [mul0, apply_s hk hI j, zero_mul, add_zero]
      have hv := congrFun (LinearMap.mem_ker.1 v.2) j
      refine mul_eq_zero_of_right _ ?_
      rw [← show (jacAt π s z).mulVec v.1 j = 0 from hv]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have desc : ∀ f r, π f = r → D0 (Function.surjInv hπ r) = D0 f := fun f r h => by
      have h0 := kill (Function.surjInv hπ r - f) (by rw [map_sub, Function.surjInv_eq hπ, h, sub_self]; exact zero_mem I)
      have := add0 (Function.surjInv hπ r - f) f
      rwa [sub_add_cancel, h0, zero_add] at this
    refine ⟨⟨fun r => D0 (Function.surjInv hπ r), fun x y => ?_, fun x y => ?_, fun x hx => ?_⟩, Subtype.ext (funext fun i => ?_)⟩
    · show D0 _ = D0 _ + D0 _
      rw [desc (Function.surjInv hπ x + Function.surjInv hπ y) _ (by rw [map_add]; simp only [Function.surjInv_eq hπ]), add0]
    · show D0 _ = _ * D0 _ + _ * D0 _
      rw [desc (Function.surjInv hπ x * Function.surjInv hπ y) _ (by rw [map_mul]; simp only [Function.surjInv_eq hπ]), mul0]
      simp only [Function.surjInv_eq hπ]
    · exact kill _ (by rw [Function.surjInv_eq hπ]; exact hx)
    · show D0 (Function.surjInv hπ (π (MvPowerSeries.X i))) = v.1 i
      rw [desc _ _ rfl]
      simp only [D0]
      rw [Finset.sum_eq_single i]
      · simp [pd, MvPowerSeries.pderiv_X_self]
      · exact fun j _ hji => by simp [pd, MvPowerSeries.pderiv_X_of_ne (Ne.symm hji)]
      · simp

include hπ hk hI hp in
theorem tangentDim_add_rank : z.tangentDim (I : Set R) + (jacAt π s z).rank = a := by
  obtain ⟨e⟩ := exists_derEquiv hπ hk hI hp
  have := (jacAt π s z).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  rw [Point.tangentDim, e.finrank_eq, Matrix.rank]
  omega

include hπ hk hI hp in
theorem le_tangentDim (hle : n + d ≤ a) : d ≤ z.tangentDim (I : Set R) := by
  have h1 := tangentDim_add_rank hπ hk hI hp
  have h2 : (jacAt π s z).rank ≤ n := by simpa using (jacAt π s z).rank_le_card_height
  omega

include hπ hk hI hp in
theorem exists_unit_minor (hle : n + d ≤ a) (hs : z.tangentDim (I : Set R) ≤ d) :
    ∃ σ : Fin n → Fin a, π (jac s σ).det ∉ z.ker := by
  have h1 := tangentDim_add_rank hπ hk hI hp
  have h2 : (jacAt π s z).rank ≤ n := by simpa using (jacAt π s z).rank_le_card_height
  obtain ⟨σ, hσ⟩ := exists_minor (jacAt π s z) (by rw [Fintype.card_fin]; omega)
  refine ⟨σ, fun h => hσ ?_⟩
  have h' : (z.f.comp π) (jac s σ).det = 0 := h
  rw [RingHom.map_det] at h'
  exact h'

include hπ hk in
theorem exists_lift {σ : Fin n → Fin a} (hσ : π (jac s σ).det ∉ z.ker) {B : Type} [CommRing B]
    (hB : IsNilpotent (p : B)) {N : Ideal B} (hN : IsNilpotent N) (f : R →+* B ⧸ N) (h0 : I ≤ RingHom.ker f)
    (hu : ∀ a ∉ z.ker, IsUnit (f a)) : ∃ g : R →+* B, I ≤ RingHom.ker g ∧ (Ideal.Quotient.mk N).comp g = f := by
  obtain ⟨g, hg, hgs⟩ := lift hB hN s σ (f.comp π) (fun j => h0 (s_mem hk j)) (hu _ hσ)
  have kill : I.comap π ≤ RingHom.ker g := by
    rw [hk, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hgs j
  have hker : RingHom.ker π ≤ RingHom.ker g := (Ideal.ker_le_comap π).trans kill
  let g1 : R →+* B := RingHom.liftOfSurjective π hπ ⟨g, hker⟩
  have hg1 : ∀ x, g1 (π x) = g x := fun x => RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨g, hker⟩ x
  refine ⟨g1, fun r hr => ?_, RingHom.ext fun r => ?_⟩
  · obtain ⟨x, rfl⟩ := hπ r
    rw [RingHom.mem_ker, hg1]
    exact kill hr
  · obtain ⟨x, rfl⟩ := hπ r
    rw [RingHom.comp_apply, hg1]
    exact RingHom.congr_fun hg x

include hπ hk hp in
theorem span_fields {σ : Fin n → Fin a} (hσ : π (jac s σ).det ∉ z.ker) : Der z.f (I : Set R) ≤ Submodule.span z.k
    ((fun ξ a => Ideal.Quotient.lift I z.f hI (ξ a)) '' (Der (Ideal.Quotient.mk I) I : Set (R → R ⧸ I))) := by
  classical
  intro D hD
  let M := jac s σ
  let c : Fin a → Fin n → PS p a := fun i => Matrix.mulVec M.adjugate fun j => pd i (s j)
  let W : Fin a → PS p a → PS p a := fun i f => M.det * pd i f - ∑ l, c i l * pd (σ l) f
  have Wadd : ∀ i x y, W i (x + y) = W i x + W i y := fun i x y => by
    simp only [W, map_add, mul_add, Finset.sum_add_distrib]; ring
  have Wmul : ∀ i x y, W i (x * y) = x * W i y + y * W i x := fun i x y => by
    have e : ∀ l, c i l * (x * pd (σ l) y + y * pd (σ l) x) = x * (c i l * pd (σ l) y) + y * (c i l * pd (σ l) x) :=
      fun l => by ring
    simp only [W, Derivation.leibniz, smul_eq_mul, e, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have Ws : ∀ i j, W i (s j) = 0 := fun i j => by
    have : Matrix.mulVec M (c i) j = M.det * pd i (s j) := by
      simp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
    show M.det * pd i (s j) - ∑ l, c i l * pd (σ l) (s j) = 0
    rw [← this, sub_eq_zero]
    simp only [Matrix.mulVec, dotProduct, M, jac, Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm (pd (σ l) (s j)) _
  have kill : ∀ i f, π f ∈ I → π (W i f) ∈ I := fun i f hf => by
    have hf' : f ∈ Ideal.span (Set.range s) := hk ▸ hf
    obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf'
    change π (AddMonoidHom.mk' (W i) (Wadd i) _) ∈ I
    rw [map_sum, map_sum]
    refine sum_mem fun j _ => ?_
    show π (W i (t j * s j)) ∈ I
    rw [Wmul, Ws, mul_zero, zero_add, map_mul]
    exact I.mul_mem_right _ (s_mem hk j)
  let ξ : Fin a → R → R ⧸ I := fun i r => Ideal.Quotient.mk I (π (W i (Function.surjInv hπ r)))
  have desc : ∀ i f r, π f = r → ξ i r = Ideal.Quotient.mk I (π (W i f)) := fun i f r h => by
    refine Ideal.Quotient.eq.2 ?_
    have := kill i (Function.surjInv hπ r - f) (by rw [map_sub, Function.surjInv_eq hπ, h, sub_self]; exact zero_mem I)
    have e := Wadd i (Function.surjInv hπ r - f) f
    rw [sub_add_cancel] at e
    rw [e, map_add, add_sub_cancel_right]
    exact this
  have mem : ∀ i, ξ i ∈ Der (Ideal.Quotient.mk I) (I : Set R) := fun i => by
    refine ⟨fun x y => ?_, fun x y => ?_, fun x hx => ?_⟩
    · obtain ⟨x, rfl⟩ := hπ x
      obtain ⟨y, rfl⟩ := hπ y
      rw [desc i x _ rfl, desc i y _ rfl, desc i (x + y) _ (map_add π x y), Wadd, map_add, map_add]
    · obtain ⟨x, rfl⟩ := hπ x
      obtain ⟨y, rfl⟩ := hπ y
      rw [desc i x _ rfl, desc i y _ rfl, desc i (x * y) _ (map_mul π x y), Wmul, map_add, map_add, map_mul, map_mul,
        map_mul, map_mul]
    · obtain ⟨x, rfl⟩ := hπ x
      rw [desc i x _ rfl]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (kill i x hx)
  let Δ : z.k := z.f (π M.det)
  have hΔ : Δ ≠ 0 := hσ
  let t : Fin a → z.k := fun i => D (π (MvPowerSeries.X i))
  have key : D = ∑ i, (Δ⁻¹ * t i) • (fun r => Ideal.Quotient.lift I z.f hI (ξ i r)) := by
    funext r
    obtain ⟨f, rfl⟩ := hπ r
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    simp only [desc _ f _ rfl, Ideal.Quotient.lift_mk]
    have e1 := der_formula hπ hp ⟨D, hD⟩ f
    change D (π f) = ∑ i, t i * z.f (π (pd i f)) at e1
    have e2 : ∀ j, ∑ i, t i * z.f (π (pd i (s j))) = 0 := fun j => by
      rw [← hD.2.2 _ (s_mem hk j)]
      exact (der_formula hπ hp ⟨D, hD⟩ (s j)).symm
    have e3 : ∑ i, t i * z.f (π (W i f)) = Δ * D (π f) := by
      simp only [W, map_sub, map_mul, map_sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have z0 : ∑ i, ∑ l, t i * (z.f (π (c i l)) * z.f (π (pd (σ l) f))) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        simp only [← mul_assoc, ← Finset.sum_mul]
        refine mul_eq_zero_of_left ?_ _
        simp only [c, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        calc ∑ i, t i * (z.f (π (M.adjugate l j)) * z.f (π (pd i (s j))))
            = z.f (π (M.adjugate l j)) * ∑ i, t i * z.f (π (pd i (s j))) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [e2, mul_zero]
      rw [z0, sub_zero, e1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [mul_assoc, ← Finset.mul_sum]
    show D (π f) = Δ⁻¹ * ∑ i, t i * z.f (π (W i f))
    rw [e3, inv_mul_cancel_left₀ hΔ]
  rw [key]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ξ i, mem i, rfl⟩)

end Main

section Regular
variable {π : PS p a →+* R} (hπ : Function.Surjective π) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem unit_of {L : Type} [CommRing L] [IsLocalRing L] {I' : Ideal L} (q : L →+* L ⧸ I') [IsLocalRing (L ⧸ I')]
    (hI' : I' ≤ maximalIdeal L) {x : L} (h : IsUnit (Ideal.Quotient.mk I' x)) : IsUnit x := by
  obtain ⟨c, hc⟩ := h.exists_left_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_mul, ← (Ideal.Quotient.mk I').map_one, Ideal.Quotient.eq] at hc
  by_contra hx
  have := sub_mem ((maximalIdeal L).mul_mem_left c ((mem_maximalIdeal x).2 hx)) (hI' hc)
  rw [sub_sub_cancel] at this
  exact (maximalIdeal.isMaximal L).ne_top ((Ideal.eq_top_iff_one _).2 this)

def cutIdeal (π : PS p a →+* R) (t : ι → PS p a) : Ideal R :=
  (Ideal.span (Set.range t)).map π ⊔ Ideal.span {(p : R)}

include hπ in
theorem minimal_eq {t : ι → PS p a} {σ : ι → Fin a} (hker : RingHom.ker π ≤ Ideal.span (Set.range t))
    {y : Ideal R} [y.IsPrime] (hy : y ∈ (cutIdeal π t).minimalPrimes) (hσ : π (jac t σ).det ∉ y)
    {x : R} (hx : x ∈ y) : ∃ u ∉ y, u * x ∈ cutIdeal π t := by
  classical
  have : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ π hπ
  let J := cutIdeal π t
  let L := Localization.AtPrime y
  let I' : Ideal L := J.map (algebraMap R L)
  suffices algebraMap R L x ∈ I' by
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff y.primeCompl L J x).1 this
  have hI' : I' ≤ maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hy.1.2
  have hne : I' ≠ ⊤ := fun h => (maximalIdeal.isMaximal L).ne_top (top_le_iff.1 (h ▸ hI'))
  have : Nontrivial (L ⧸ I') := Ideal.Quotient.nontrivial_iff.2 hne
  let q : L →+* L ⧸ I' := Ideal.Quotient.mk I'
  have : IsLocalRing (L ⧸ I') := .of_surjective' q Ideal.Quotient.mk_surjective
  have hmem : ∀ w : L, q w ∈ maximalIdeal (L ⧸ I') → w ∈ maximalIdeal L := fun w hw => by
    simp only [mem_maximalIdeal, mem_nonunits_iff] at hw ⊢
    exact fun h => hw (h.map q)
  have nil : ∀ c ∈ maximalIdeal (L ⧸ I'), IsNilpotent c := fun c hc => by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
    have : w ∈ I'.radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro Q ⟨hQ, hQp⟩
      have hQy : y ≤ Q.comap (algebraMap R L) := by
        refine hy.2 ⟨Q.comap_isPrime _, Ideal.map_le_iff_le_comap.1 hQ⟩ ?_
        refine (Ideal.comap_mono (le_maximalIdeal hQp.ne_top)).trans (le_of_eq ?_)
        exact IsLocalization.AtPrime.under_maximalIdeal L y
      refine Ideal.map_le_iff_le_comap.2 hQy ?_
      rw [Localization.AtPrime.map_eq_maximalIdeal]
      exact hmem w hc
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 hk⟩
  have hpC : (p : L ⧸ I') = 0 := by
    rw [← map_natCast (q.comp (algebraMap R L))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have hsq : ∀ c : maximalIdeal (L ⧸ I'), (maximalIdeal (L ⧸ I')).toCotangent c = 0 := by
    intro c
    by_contra hc0
    obtain ⟨l, hl⟩ : ∃ l : Module.Dual (ResidueField (L ⧸ I')) (CotangentSpace (L ⧸ I')),
        l ((maximalIdeal (L ⧸ I')).toCotangent c) ≠ 0 := by
      by_contra! h
      exact hc0 ((Module.forall_dual_apply_eq_zero_iff _ _).1 h)
    obtain ⟨δ, dadd, dmul, dl⟩ := exists_derivation (p := p) hpC l
    rw [← dl] at hl
    obtain ⟨e, he⟩ := nil c.1 c.2
    let K := ResidueField (L ⧸ I')
    let B := Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ (e + 1)}
    let mkB : Polynomial K →+* B := Ideal.Quotient.mk _
    let τ : B := mkB Polynomial.X
    have hτ : τ ^ (e + 1) = 0 := by
      show mkB Polynomial.X ^ (e + 1) = 0
      rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    let C' : K →+* B := mkB.comp Polynomial.C
    let N : Ideal B := Ideal.span {τ ^ 2}
    have hτN : Ideal.Quotient.mk N (τ * τ) = 0 := by
      rw [← sq]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have hN : IsNilpotent N := ⟨e + 1, by
      rw [Ideal.span_singleton_pow, ← pow_mul, mul_comm, pow_mul, hτ, zero_pow two_ne_zero]
      exact Ideal.span_singleton_eq_bot.2 rfl⟩
    have d1 : δ 1 = 0 := by
      have := dmul 1 1
      rw [mul_one, map_one, one_mul] at this
      linear_combination -this
    have d0 : δ 0 = 0 := by
      have := dadd 0 0
      rw [add_zero] at this
      linear_combination -this
    let E : L ⧸ I' →+* B ⧸ N :=
      { toFun := fun c => Ideal.Quotient.mk N (C' (residue _ c) + C' (δ c) * τ)
        map_one' := by simp [d1]
        map_zero' := by simp [d0]
        map_add' := fun c c' => by
          rw [← map_add (Ideal.Quotient.mk N), dadd, map_add (residue _), map_add C', map_add C']
          congr 1; ring
        map_mul' := fun c c' => by
          rw [← map_mul (Ideal.Quotient.mk N), Ideal.Quotient.eq, Ideal.mem_span_singleton]
          refine ⟨-(C' (δ c) * C' (δ c')), ?_⟩
          rw [dmul, map_mul, map_add, map_mul, map_mul, map_mul]
          ring }
    let ψ : PS p a →+* L ⧸ I' := q.comp ((algebraMap R L).comp π)
    have hψ : ∀ j, E (ψ (t j)) = 0 := fun j => by
      have : ψ (t j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩))))
      rw [this, map_zero]
    have hB0 : (p : B) = 0 := by
      rw [← map_natCast C', ← map_natCast (residue (L ⧸ I')), hpC, map_zero, map_zero]
    obtain ⟨g, hg, hgs⟩ := lift (B := B) ⟨1, by rw [pow_one, hB0]⟩ hN t σ (E.comp ψ) hψ
      (((IsLocalization.map_units L (⟨_, hσ⟩ : y.primeCompl)).map q).map E)
    have kill : Ideal.span (Set.range t) ≤ RingHom.ker g := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hgs j
    let g1 : R →+* B := RingHom.liftOfSurjective π hπ ⟨g, hker.trans kill⟩
    have hg1 : ∀ f, g1 (π f) = g f := fun f => RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨g, hker.trans kill⟩ f
    have hg1E : ∀ r, Ideal.Quotient.mk N (g1 r) = E (q (algebraMap R L r)) := fun r => by
      obtain ⟨f, rfl⟩ := hπ r
      rw [hg1]
      exact RingHom.congr_fun hg f
    have units : ∀ u : y.primeCompl, IsUnit (g1 u) := fun u => by
      obtain ⟨v, hv⟩ := (((IsLocalization.map_units L u).map q).map E).exists_left_inv
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
      rw [← hg1E, ← map_mul, ← (Ideal.Quotient.mk N).map_one, Ideal.Quotient.eq] at hv
      have : IsNilpotent (v * g1 u - 1) := by
        obtain ⟨k, hk⟩ := hN
        refine ⟨k, ?_⟩
        have := Ideal.pow_mem_pow hv k
        rwa [hk] at this
      have : IsUnit (v * g1 u) := by simpa using this.isUnit_one_add
      exact isUnit_of_mul_isUnit_right this
    let g2 : L →+* B := IsLocalization.lift (M := y.primeCompl) units
    have hJ : J ≤ RingHom.ker g1 := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun f hf => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
      · show g1 (π f) = 0
        rw [hg1]; exact kill hf
      · rw [RingHom.mem_ker, map_natCast, hB0]
    have hg2 : I' ≤ RingHom.ker g2 := Ideal.map_le_iff_le_comap.2 fun r hr => by
      show g2 (algebraMap R L r) = 0
      rw [IsLocalization.lift_eq]; exact hJ hr
    let g3 : L ⧸ I' →+* B := Ideal.Quotient.lift I' g2 hg2
    have hg3 : (Ideal.Quotient.mk N).comp g3 = E := by
      refine Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext y.primeCompl (RingHom.ext fun r => ?_))
      show Ideal.Quotient.mk N (g2 (algebraMap R L r)) = _
      rw [IsLocalization.lift_eq]; exact hg1E r
    have hc : g3 c.1 - (C' (residue _ c.1) + C' (δ c.1) * τ) ∈ N :=
      Ideal.Quotient.eq.1 (RingHom.congr_fun hg3 c.1)
    rw [(residue_eq_zero_iff _).2 c.2, map_zero, zero_add, Ideal.mem_span_singleton] at hc
    obtain ⟨w, hw⟩ := hc
    have fac : g3 c.1 = τ * (C' (δ c.1) + τ * w) := by linear_combination hw
    have unit : IsUnit (C' (δ c.1) + τ * w) :=
      IsNilpotent.isUnit_add_left_of_commute (⟨e + 1, by rw [mul_pow, hτ, zero_mul]⟩ : IsNilpotent (τ * w))
        ((isUnit_iff_ne_zero.2 hl).map C') (Commute.all _ _)
    have : τ ^ e = 0 := by
      have h := congrArg g3 he
      rw [map_pow, map_zero, fac, mul_pow] at h
      exact (unit.pow e).mul_left_eq_zero.1 h
    change mkB Polynomial.X ^ e = 0 at this
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at this
    simpa using this e (Nat.lt_succ_self e)
  have bot : maximalIdeal (L ⧸ I') = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal (L ⧸ I')) _ (IsNoetherian.noetherian _) ?_
      (le_of_eq (jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm)
    intro c hc
    have := (Ideal.toCotangent_eq_zero _ ⟨c, hc⟩).1 (hsq ⟨c, hc⟩)
    rwa [sq] at this
  have hxm : q (algebraMap R L x) ∈ maximalIdeal (L ⧸ I') := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro h
    have : IsUnit (algebraMap R L x) := (unit_of q hI' h)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff L y x).1 this hx
  rw [bot] at hxm
  exact Ideal.Quotient.eq_zero_iff_mem.1 hxm

include hπ in
theorem not_mem_of_minor {t : Option ι → PS p a} {σ : Option ι → Fin a}
    (hker : RingHom.ker π ≤ Ideal.span (Set.range (t ∘ some))) {y : Ideal R} [y.IsPrime]
    (hp : (p : R) ∈ y) (hty : ∀ i, π (t i) ∈ y) (hσ : π (jac t σ).det ∉ y) {u : R} (hu : u ∉ y) :
    u * π (t none) ∉ cutIdeal π (t ∘ some) := by
  classical
  intro h
  obtain ⟨v, rfl⟩ := hπ u
  let M := jac t σ
  let W : PS p a → PS p a := fun f => ∑ l, M.adjugate l none * pd (σ l) f
  have Wadd : ∀ x y, W (x + y) = W x + W y := fun x y => by simp only [W, map_add, mul_add, Finset.sum_add_distrib]
  have Wmul : ∀ x y, W (x * y) = x * W y + y * W x := fun x y => by
    simp only [W, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have Wt : ∀ i, W (t i) = (M * M.adjugate) i none := fun i =>
    Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [cutIdeal] at h
  obtain ⟨q, hq, w, hw, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨q, hq', rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 hq
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 hw
  obtain ⟨w, rfl⟩ := hπ w
  have hq'' : v * t none - (p : PS p a) * w ∈ Ideal.span (Set.range (t ∘ some)) := by
    have k : v * t none - (p : PS p a) * w - q ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, map_sub, map_mul, map_mul, map_natCast, ← e]; ring
    convert add_mem (hker k) hq' using 1; ring
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hq''
  have h1 : π (W (∑ i, c i • (t ∘ some) i)) ∈ y := by
    show π (AddMonoidHom.mk' W Wadd _) ∈ y
    rw [map_sum, map_sum]
    refine sum_mem fun i _ => ?_
    show π (W (c i * t (some i))) ∈ y
    rw [Wmul, Wt, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply_ne (Option.some_ne_none i), smul_zero,
      mul_zero, zero_add, map_mul]
    exact y.mul_mem_right _ (hty _)
  have h2 : π (W ((p : PS p a) * w)) ∈ y := by
    rw [← nsmul_eq_mul]
    show π (AddMonoidHom.mk' W Wadd (p • w)) ∈ y
    rw [map_nsmul, map_nsmul, nsmul_eq_mul]
    exact y.mul_mem_right _ hp
  have h3 : π (W (v * t none)) ∈ y := by
    rw [show v * t none = (∑ i, c i • (t ∘ some) i) + (p : PS p a) * w by rw [hc]; ring, Wadd, map_add]
    exact add_mem h1 h2
  rw [Wmul, Wt, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, map_add,
    map_mul, map_mul] at h3
  have h4 := y.mul_mem_right (π (W v)) (hty none)
  exact ((‹y.IsPrime›).mem_or_mem ((Submodule.add_mem_iff_left y h4).1 h3)).elim hu hσ

end Regular

section Jacobian
variable {π : PS p a →+* R} (hπ : Function.Surjective π) {n : ℕ} {s : Fin n → PS p a}
  (hk : I.comap π = Ideal.span (Set.range s)) {z : Point R} (hI : I ≤ z.ker) (hp : (p : R) ∈ z.ker)

include hπ hk hI hp in
theorem regular {σ : Fin n → Fin a} (hσ : π (jac s σ).det ∉ z.ker) : IsRegularLocalRing
    (Localization.AtPrime z.ker ⧸ (I ⊔ .span {(p : R)}).map (algebraMap R (Localization.AtPrime z.ker))) := by
  classical
  have : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ π hπ
  let L := Localization.AtPrime z.ker
  let I' : Ideal L := (I ⊔ .span {(p : R)}).map (algebraMap R L)
  have hI' : I' ≤ maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 hp))
  have hne : I' ≠ ⊤ := fun h => (maximalIdeal.isMaximal L).ne_top (top_le_iff.1 (h ▸ hI'))
  have : Nontrivial (L ⧸ I') := Ideal.Quotient.nontrivial_iff.2 hne
  let q : L →+* L ⧸ I' := Ideal.Quotient.mk I'
  have : IsLocalRing (L ⧸ I') := .of_surjective' q Ideal.Quotient.mk_surjective
  let ι0 : R →+* L ⧸ I' := q.comp (algebraMap R L)
  have hιI : ∀ r ∈ I ⊔ Ideal.span {(p : R)}, ι0 r = 0 := fun r hr =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hr)
  have hιu : ∀ r, r ∉ z.ker → IsUnit (ι0 r) := fun r hr =>
    (IsLocalization.map_units L (⟨r, hr⟩ : z.ker.primeCompl)).map q
  have hιm : ∀ r ∈ z.ker, ι0 r ∈ maximalIdeal (L ⧸ I') := fun r hr => by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    exact fun h => (IsLocalization.AtPrime.isUnit_to_map_iff L z.ker r).1 ((unit_of q hI' h)) hr
  have hpT : (p : L ⧸ I') = 0 := by
    rw [← map_natCast ι0]; exact hιI _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  let K := ResidueField (L ⧸ I')
  let S0 : Set (CotangentSpace (L ⧸ I')) :=
    Set.range fun r : z.ker => (maximalIdeal (L ⧸ I')).toCotangent ⟨ι0 r, hιm r r.2⟩
  have top : Submodule.span K S0 = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨⟨c, hc⟩, rfl⟩ := (maximalIdeal (L ⧸ I')).toCotangent_surjective v
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨⟨r, u⟩, e⟩ := IsLocalization.surj z.ker.primeCompl w
    have e' : q w * ι0 u = ι0 r := by simp only [ι0, RingHom.comp_apply, ← map_mul, e]
    have hr : r ∈ z.ker := by
      by_contra hr
      have := hιu r hr
      rw [← e'] at this
      exact (mem_maximalIdeal _).1 hc (isUnit_of_mul_isUnit_left this)
    obtain ⟨v, hv⟩ := (hιu u u.2).exists_right_inv
    have : (⟨q w, hc⟩ : maximalIdeal (L ⧸ I')) = v • ⟨ι0 r, hιm r hr⟩ := Subtype.ext (by
      show q w = v * ι0 r
      rw [← e']; linear_combination -(q w) * hv)
    rw [show (maximalIdeal (L ⧸ I')).toCotangent ⟨_, hc⟩ = _ from congrArg _ this, map_smul,
      ← algebraMap_smul K v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
  obtain ⟨F, hF, hFspan, hFli⟩ := Submodule.exists_fun_fin_finrank_span_eq K S0
  choose g hg using hF
  have hm : Module.finrank K (CotangentSpace (L ⧸ I')) = Module.finrank K (Submodule.span K S0) := by
    rw [top, finrank_top]
  generalize Module.finrank K (Submodule.span K S0) = m at F g hg hFspan hFli hm
  choose G hG using fun j => hπ (g j).1
  have basis : ⊤ ≤ Submodule.span K (Set.range F) := by rw [hFspan, top]
  let b := Module.Basis.mk hFli basis
  let φ : PS p a →+* K := (residue _).comp (ι0.comp π)
  have dual : ∀ j, ∃ D : Fin a → K, (∀ i, ∑ x, D x * φ (pd x (s i)) = 0) ∧
      ∀ i, ∑ x, D x * φ (pd x (G i)) = if i = j then 1 else 0 := by
    intro j
    obtain ⟨δ, dadd, dmul, dl⟩ := exists_derivation (p := p) hpT (b.coord j)
    have hform := deriv_eq φ (by rw [← map_natCast (residue (L ⧸ I')), hpT, map_zero]) (fun f => δ (ι0 (π f)))
      (fun x y => by show δ (ι0 (π (x + y))) = _; rw [map_add, map_add, dadd])
      (fun x y => by show δ (ι0 (π (x * y))) = _; rw [map_mul, map_mul, dmul]; rfl)
    refine ⟨fun x => δ (ι0 (π (MvPowerSeries.X x))), fun i => ?_, fun i => ?_⟩
    · rw [← hform, hιI _ (Ideal.mem_sup_left (s_mem hk i))]
      have := dadd 0 0
      rw [add_zero] at this
      linear_combination -this
    · rw [← hform, hG, dl ⟨_, hιm _ (g i).2⟩]
      show b.coord j _ = _
      rw [show (maximalIdeal (L ⧸ I')).toCotangent ⟨ι0 (g i), hιm _ (g i).2⟩ = b i by
        rw [Module.Basis.mk_apply]; exact hg i]
      simp [Finsupp.single_apply]
  choose D hDs hDG using dual
  let T : Fin n ⊕ Fin m → PS p a := Sum.elim s G
  let A : Matrix (Fin n ⊕ Fin m) (Fin a) K := .of fun i x => φ (pd x (T i))
  have hA : LinearIndependent K A.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcx : ∀ x, (∑ i, c (Sum.inl i) * φ (pd x (s i))) + ∑ i, c (Sum.inr i) * φ (pd x (G i)) = 0 := fun x => by
      have := congrFun hc x
      simpa [Fintype.sum_sum_type, Finset.sum_apply, A, T, Matrix.row] using this
    have cr : ∀ j, c (Sum.inr j) = 0 := fun j => by
      have h : ∑ x, D j x * ((∑ i, c (Sum.inl i) * φ (pd x (s i))) + ∑ i, c (Sum.inr i) * φ (pd x (G i))) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hcx, mul_zero]
      have sw : ∀ (N : ℕ) (v : Fin N → K) (u : Fin N → PS p a),
          ∑ x, D j x * ∑ i, v i * φ (pd x (u i)) = ∑ i, v i * ∑ x, D j x * φ (pd x (u i)) := fun N v u =>
        (Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _).trans (Finset.sum_comm.trans
          (Finset.sum_congr rfl fun i _ => ((Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _).trans
            (Finset.mul_sum _ _ _).symm)))
      simp only [mul_add, Finset.sum_add_distrib, sw] at h
      simpa [hDs, hDG] using h
    have cl : (fun i => c (Sum.inl i)) = 0 := by
      refine Matrix.eq_zero_of_vecMul_eq_zero (M := (jac s σ).map φ) ?_ (funext fun l => ?_)
      · have e : φ (jac s σ).det = ((jac s σ).map φ).det := RingHom.map_det φ _
        rw [← e]
        exact ((hιu _ hσ).map (residue (L ⧸ I'))).ne_zero
      · simpa [Matrix.vecMul, dotProduct, jac, cr] using hcx (σ l)
    rintro (i | j)
    · exact congrFun cl i
    · exact cr j
  have minor : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ → Fin n ⊕ Fin m), Function.Injective e →
      ∃ τ : κ → Fin a, π (jac (T ∘ e) τ).det ∉ z.ker := by
    intro κ _ _ e he
    obtain ⟨τ, hτ⟩ := exists_minor (A.submatrix e id)
      (LinearIndependent.rank_matrix (hA.comp e he))
    refine ⟨τ, fun h => hτ ?_⟩
    have : φ (jac (T ∘ e) τ).det = 0 := (residue_eq_zero_iff _).2 (hιm _ h)
    rw [RingHom.map_det] at this
    exact this
  have chain : ∀ j (hj : j ≤ m) (Q : PrimeSpectrum (L ⧸ I')),
      (∀ i : Fin j, ι0 (π (G (Fin.castLE hj i))) ∈ Q.asIdeal) → (j : ℕ∞) ≤ Order.height Q := by
    intro j
    induction j with
    | zero => intro _ _ _; simp
    | succ j ih =>
      intro hj Q hQ
      have hj' : j ≤ m := Nat.le_of_succ_le hj
      let y := Q.asIdeal.comap ι0
      have yz : y ≤ z.ker := fun r hr => by
        by_contra h
        exact Q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hr (hιu r h))
      let t : Fin n ⊕ Fin j → PS p a := Sum.elim s fun i => G (Fin.castLE hj' i)
      have Jle : I ⊔ Ideal.span {(p : R)} ≤ cutIdeal π t := by
        refine sup_le_sup_right ?_ _
        rw [← Ideal.map_comap_of_surjective π hπ I, hk]
        exact Ideal.map_mono (Ideal.span_mono (Set.range_subset_iff.2 fun i => ⟨Sum.inl i, rfl⟩))
      have Jy : cutIdeal π t ≤ y := by
        refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).2 ?_)
        · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
          rintro _ ⟨i | i, rfl⟩
          · show ι0 (π (s i)) ∈ Q.asIdeal
            rw [hιI _ (Ideal.mem_sup_left (s_mem hk i))]; exact zero_mem _
          · exact hQ (Fin.castLE j.le_succ i)
        · show ι0 p ∈ Q.asIdeal
          rw [map_natCast, hpT]; exact zero_mem _
      obtain ⟨y', hy', y'y⟩ := Ideal.exists_minimalPrimes_le Jy
      have : y'.IsPrime := hy'.1.1
      have hker : RingHom.ker π ≤ Ideal.span (Set.range t) :=
        (Ideal.ker_le_comap π (K := I)).trans (by
          rw [hk]; exact Ideal.span_mono (Set.range_subset_iff.2 fun i => ⟨Sum.inl i, rfl⟩))
      let e1 : Fin n ⊕ Fin j → Fin n ⊕ Fin m := Sum.map id (Fin.castLE hj')
      let e2 : Option (Fin n ⊕ Fin j) → Fin n ⊕ Fin m := fun o => o.elim (Sum.inr ⟨j, hj⟩) e1
      have he1 : Function.Injective e1 := Sum.map_injective.2 ⟨Function.injective_id, Fin.castLE_injective _⟩
      have he2 : Function.Injective e2 := by
        have ne : ∀ x, e1 x ≠ Sum.inr ⟨j, hj⟩ := by
          rintro (i | i) h
          · cases h
          · exact absurd (congrArg Fin.val (Sum.inr.inj h)) (Nat.ne_of_lt i.2)
        rintro (_ | x) (_ | x') h
        · rfl
        · exact absurd h.symm (ne x')
        · exact absurd h (ne x)
        · exact congrArg some (he1 h)
      obtain ⟨τ1, hτ1⟩ := minor e1 he1
      obtain ⟨τ2, hτ2⟩ := minor e2 he2
      have et : T ∘ e1 = t := funext fun x => by cases x <;> rfl
      rw [et] at hτ1
      have et2 : (T ∘ e2) ∘ some = t := et
      have hne' : ι0 (π (G ⟨j, hj⟩)) ∈ Q.asIdeal := hQ (Fin.last j)
      have hlt : ¬ y ≤ y' := fun le => by
        obtain ⟨u, hu, hmem⟩ := minimal_eq hπ hker hy' (fun h => hτ1 (yz (y'y h))) (le hne')
        refine not_mem_of_minor (t := T ∘ e2) hπ (by rw [et2]; exact hker)
          (hy'.1.2 (Jle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))) ?_ (fun h => hτ2 (yz (y'y h))) hu
          (by rw [et2]; exact hmem)
        rintro (_ | x)
        · exact le hne'
        · refine hy'.1.2 (Ideal.mem_sup_left ?_)
          exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨x, (congrFun et x).symm⟩)
      have dis : Disjoint (z.ker.primeCompl : Set R) (y' : Set R) :=
        Set.disjoint_left.2 fun r hr hr' => hr (yz (y'y hr'))
      have : (y'.map (algebraMap R L)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint z.ker.primeCompl L y' ‹_› dis
      have le' : I' ≤ y'.map (algebraMap R L) := Ideal.map_mono (Jle.trans hy'.1.2)
      have kq : RingHom.ker q ≤ y'.map (algebraMap R L) := by rw [Ideal.mk_ker]; exact le'
      let Q' : PrimeSpectrum (L ⧸ I') :=
        ⟨(y'.map (algebraMap R L)).map q, Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective kq⟩
      have hQ' : Q'.asIdeal.comap ι0 = y' := by
        show (((y'.map (algebraMap R L)).map q).comap q).comap (algebraMap R L) = y'
        rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, sup_eq_left.2 kq]
        exact IsLocalization.comap_map_of_isPrime_disjoint z.ker.primeCompl L ‹_› dis
      have lt : Q' < Q := by
        refine lt_of_le_of_ne ?_ fun h => hlt (le_of_eq (by rw [← hQ', h]))
        show Q'.asIdeal ≤ Q.asIdeal
        exact Ideal.map_le_iff_le_comap.2 (Ideal.map_le_iff_le_comap.2 y'y)
      have hrec : (j : ℕ∞) ≤ Order.height Q' := ih hj' Q' fun i => by
        show π (G (Fin.castLE hj' i)) ∈ Q'.asIdeal.comap ι0
        rw [hQ']
        exact hy'.1.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Sum.inr i, rfl⟩)))
      calc ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := Nat.cast_succ j
        _ ≤ Order.height Q' + 1 := add_le_add hrec le_rfl
        _ ≤ Order.height Q := Order.height_add_one_le lt
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hm]
  refine le_trans ?_ (Order.height_le_krullDim (⟨maximalIdeal _, (maximalIdeal.isMaximal _).isPrime⟩ : PrimeSpectrum (L ⧸ I')))
  exact WithBot.coe_le_coe.2 (chain m le_rfl _ fun i => hιm _ (by rw [hG]; exact (g _).2))

end Jacobian

end ArtinAllFieldsProofs.YSmooth
