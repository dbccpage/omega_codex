import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers
noncomputable section
namespace ArtinSoluble.L.Rep
open Matrix Lines Point Charts Module
open scoped symmDiff
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A k ν ι κ : Type} [CommRing A] [CA.IsCNL A]
  [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S T Z : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν k} {ℓ e : ι → ν → k} {d : Finset ι → k} {J : Finset ι}
  {c : Fin (half K ν) → Chain K k ν}

namespace Dual

theorem exists_compl {r : ℕ} {a : Matrix (Fin r) (Fin (2 * r)) k} (ha : Function.Surjective a.mulVecLin) :
    ∃ a' : Matrix (Fin r) (Fin (2 * r)) k, ∀ x, a' *ᵥ x = 0 → ∃ y, y ᵥ* a = x := by
  have h1 : aᵀ.rank = r := by rw [rank_transpose, Matrix.rank, LinearMap.range_eq_top.2 ha]; simp
  have h2 := (LinearMap.range aᵀ.mulVecLin).finrank_quotient_add_finrank
  have f : (_ ⧸ LinearMap.range aᵀ.mulVecLin) ≃ₗ[k] Fin r → k := .ofFinrankEq _ _ (by
    rw [Matrix.rank] at h1; rw [finrank_fin_fun] at h2 ⊢; omega)
  exact ⟨LinearMap.toMatrix' (f.toLinearMap ∘ₗ Submodule.mkQ _), fun x hx => by simpa [mulVec_transpose] using hx⟩

theorem ev_sum (a : κ → k) (e : κ → Chain K k ν) (h) : ev (∑ i, a i • e i) h = a ⬝ᵥ fun i => ev (e i) h := by simp [ev, dotProduct]

theorem ev_rows (i h) : ev (rows Q ℓ c J (.inr i)) h = sf K.toSubgroup Q ℓ h (sel J i) := by
  by_cases a : i ∈ J <;> simp [rows, sel, a]

theorem pminor_eq {G G' : Matrix ι ι k} {u : ι → k} (u0 : ∀ i, u i ≠ 0) (h : ∀ i j, u i * G' i j = u j * G j i) (I) :
    pminor G' I = pminor G I := by
  refine mul_left_cancel₀ (a := ∏ i : I, u i) (Finset.prod_ne_zero_iff.2 fun _ _ => u0 _) ?_
  rw [pminor, pminor, ← det_mul_column, ← det_mul_column, ← det_transpose]
  exact congrArg det (Matrix.ext fun i j => h j i)

variable (A W S Q ℓ c J) in
structure IsChart (d : Finset ι → k) (x : ι → K.toSubgroup → ν → k) : Prop where
  mem : ∀ j, x j ∈ W.cocycles A (S ∪ primes K Q)
  cond : ∀ j i, ev (c i) (x j) = 0
  one : ∀ j i, sf K.toSubgroup Q ℓ (x j) (sel J i) = if i = j then 1 else 0
  minor : ∀ I, d (J ∆ I) = d J * pminor (.of fun i j => sf K.toSubgroup Q ℓ (x j) (complementCoordinate J i)) I

variable (r : TotReg A W S) (hQ : IsNew K S Q) (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) (hc : ∀ i, c i ∈ cycles W)
include r hQ

include hℓ in
theorem mem_cocycles (hT : IsStable K T) (hS : S ⊆ T) {x} (hx : x ∈ W.cocycles A (S ∪ primes K Q))
    (h0 : ∀ i, (Q i).w ∉ T → ℓ i ⬝ᵥ x (inK K (Q i).τ) = 0) : x ∈ W.cocycles A T := by
  refine Lines.lower hx (fun g hg x => by simp [r.rep.unr g (inertiaOff_anti hS hg)]) fun w hw hn => ?_
  obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 (hw.resolve_left fun h => hn (hS h))
  have hi := mt (hT g hg _) hn
  refine ⟨Q i, hQ.deep i, hi, ⟨g, hg, rfl⟩, ?_⟩
  obtain ⟨e, he⟩ := (hℓ i).exists_fixed
  have := Bundle.rel (hQ.deep i) hx
  rw [r.rep.unr _ (Bundle.τ_mem (hQ.deep i) (hQ.not_mem i)), one_mulVec] at this
  rw [Bundle.eq_smul_of_fixed (v := x (inK _ (Q i).τ)) (hℓ i) he (by linear_combination -this), h0 i hi, zero_smul]

include hℓ hc

theorem exists_chart (M : LModel A W S Q) (hJ : M.num Q ℓ c J ≠ 0) : ∃ x, IsChart A S Q W ℓ J c (M.num Q ℓ c) x := by
  choose x hx E using fun j : Fin (half K ν) ⊕ ι => (r.isDet M).surj (rows Q ℓ c J) hJ fun i => (1 : Matrix _ _ k) i j
  have E1 (j i) : ev (c i) (x j) = _ := E j (.inl i)
  have E2 (j i) := (ev_rows i _).symm.trans (E j (.inr i))
  refine ⟨fun j => x (.inr j), fun _ => hx _, by simp [E1], by simp [E2, one_apply], fun I => ?_⟩
  have := (r.isDet M).cross x hx _ _ (rows_closed r.rep hQ hℓ hc (J ∆ I)) (rows_closed r.rep hQ hℓ hc J)
  rw [show (of fun i j => ev (rows Q ℓ c J i) (x j)) = 1 from Matrix.ext fun i j => E j i, det_one, mul_one] at this
  refine this.trans (congrArg (M.num Q ℓ c J * ·) ?_)
  rw [← pluckerVector₂_frame_symmDiff J, ← one_mul (pluckerVector₂ _ _), ← det_one (n := Fin (half K ν)), pluckerVector₂,
    ← det_fromBlocks_zero₁₂ _ (of fun i j => ev (rows Q ℓ c (J ∆ I) (.inr i)) (x (.inl j)))]
  congr 1
  ext (i | i) (j | j)
  · simp [rows, E1, one_apply]
  · simp [rows, E1]
  · rfl
  · by_cases a : i ∈ I <;> simp [ev_rows, chartCoordinate_symmDiff, a, E2, one_apply]

theorem exists_dual (hS : Tame K S) (hp : HasNoResidualInvariantsAboveP A W) (hp' : HasNoResidualInvariantsAboveP A (W.tate A))
    (he : ∀ i, IsLineMat 1 (W.tate A (inK K (Q i).φ)) (e i) 0 0) {t : ι → k} (t0 : ∀ i, t i ≠ 0)
    (ht : ∀ i T, ∀ h ∈ W.cocycles A T, ∀ b ∈ (W.tate A).cocycles A T,
      Tate.pair A (Tate.loc (Q i).w h) (Tate.loc (Q i).w b) = t i * D.Cond.atLine (Q i) (ℓ i) (e i) h b)
    (M : LModel A W S Q) (M' : LModel A (W.tate A) S Q) (hJ : M.num Q ℓ c J ≠ 0) :
    ∃ c' x y, (∀ i, c' i ∈ cycles (W.tate A)) ∧ M'.num Q e c' J ≠ 0 ∧ IsChart A S Q W ℓ J c (M.num Q ℓ c) x ∧
      IsChart A S Q (W.tate A) e J c' (M'.num Q e c') y ∧ ∀ i j, (if i ∈ J then -t i else t i) * sf K.toSubgroup Q e (y j) (complementCoordinate J i) =
        (if j ∈ J then -t j else t j) * sf K.toSubgroup Q ℓ (x i) (complementCoordinate J j) := by
  obtain ⟨u, hu⟩ : ∃ u : ι → k, ∀ i, (if i ∈ J then -t i else t i) = u i := ⟨_, fun _ => rfl⟩
  have u0 (i) : u i ≠ 0 := by rw [← hu]; split <;> simp [t0]
  simp only [hu]
  obtain ⟨f, hf⟩ := exists_indep hS r.rep hp
  obtain ⟨f', hf', R⟩ := r.recip hf
  choose a ha using fun i => hf.exists_coord hS r.rep hp (hc i)
  replace ha (h) (hh : h ∈ W.cocycles A (S ∪ primes K Q)) : of a *ᵥ (fun j => ev (f j) h) = fun i => ev (c i) h := funext fun i => by
    have := (ev_apply _ h).trans (ha i k _ h hh)
    rw [ev, map_sub] at this
    exact ((sub_eq_zero.1 this).trans (ev_sum _ _ h)).symm
  have sur (y : Fin (half K ν) → k) : ∃ h ∈ W.cocycles A (S ∪ primes K Q), (fun i => ev (c i) h) = y :=
    ((r.isDet M).surj _ hJ (Sum.elim y 0)).imp fun h => .imp_right fun E => funext fun i => E (.inl i)
  obtain ⟨a', ha'⟩ := exists_compl (a := of a) fun y => let ⟨h, hh, E⟩ := sur y; ⟨_, (ha h hh).trans E⟩
  obtain ⟨c', hc', key⟩ : ∃ c' : Fin (half K ν) → Chain K k ν, (∀ i, c' i ∈ cycles (W.tate A)) ∧
      ∀ b ∈ (W.tate A).cocycles A (S ∪ primes K Q), (∀ i, ev (c' i) b = 0) → ∃ y, (y = 0 → b ∈ trivialOn (W.tate A).lin (pPlaces p)) ∧
        ∀ h ∈ W.cocycles A (S ∪ primes K Q), y ⬝ᵥ (fun i => ev (c i) h) + ∑ i, (u i * sf K.toSubgroup Q e b (complementCoordinate J i) *
          sf K.toSubgroup Q ℓ h (sel J i) - u i * sf K.toSubgroup Q ℓ h (complementCoordinate J i) * sf K.toSubgroup Q e b (sel J i)) = 0 := by
    refine ⟨fun i => ∑ j, a' i j • f' j, fun i => sum_mem fun j _ => Submodule.smul_mem _ _ (mem_cycles_of_indep hf' j), fun b hb b0 => ?_⟩
    obtain ⟨y, hy⟩ := ha' (fun j => ev (f' j) b) (funext fun i => (ev_sum _ _ b).symm.trans (b0 i))
    refine ⟨y, fun y0 => hf'.trivialOn hS r.tate.rep hp' hb fun i => (ev_apply _ b).symm.trans (by simpa [y0] using congrFun hy.symm i),
      fun h hh => ?_⟩
    rw [← ha h hh, dotProduct_mulVec, hy, ← R ι Q hQ h hh b hb]
    refine congrArg₂ _ (dotProduct_comm _ _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [ht i _ h hh b hb, ← hu, D.Cond.atLine, sel, complementCoordinate]
    split <;> simp only [sf_inl_eq_dotProduct, sf_inr_eq_dotProduct] <;> ring
  obtain ⟨x, hx⟩ := exists_chart r hQ hℓ hc M hJ
  have hJ' : M'.num Q e c' J ≠ 0 := ((r.tate.isDet M').ne_zero_iff _ (rows_closed r.tate.rep hQ he hc' J)).2 fun b hb b0 => by
    obtain ⟨y, y0, hy⟩ := key b hb fun i => b0 (.inl i)
    have b1 (i) := (ev_rows i b).symm.trans (b0 (.inr i))
    have b2 : sf K.toSubgroup Q e b = 0 := ext_chartCoordinate J (funext b1) (funext fun j => by
      simpa [hx.cond, hx.one, b1, u0] using hy _ (hx.mem j))
    refine r.dual_trivial hQ he M (rows_closed r.rep hQ hℓ hc J) hJ ⟨hb, y0 (funext fun i => ?_)⟩ b2
    obtain ⟨h, hh, E⟩ := sur (Pi.single i 1)
    simpa [E, b2] using hy h hh
  obtain ⟨y, hy⟩ := exists_chart r.tate hQ he hc' M' hJ'
  refine ⟨c', x, y, hc', hJ', hx, hy, fun i j => ?_⟩
  obtain ⟨z, -, hz⟩ := key _ (hy.mem j) (hy.cond j)
  simpa [hx.cond, hx.one, hy.one, sub_eq_zero] using hz _ (hx.mem i)

end Dual

theorem Dual.smul_mem_forms [Nonempty ν] (hK : TotallyComplex K.toSubgroup) (hd : d ∈ forms A W S Q ℓ) (a : k) : a • d ∈ forms A W S Q ℓ := by
  obtain ⟨M, c, hc, rfl⟩ := hd
  have i : Fin (half K ν) := ⟨0, Nat.mul_pos Fintype.card_pos (Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (Selmer.two_dvd_index hK)) two_pos)⟩
  refine ⟨M, fun j => (if j = i then a else 1) • c j, fun j => Submodule.smul_mem _ _ (hc j), funext fun J => ?_⟩
  have : a = ∏ j : Fin M.n ⊕ _ ⊕ ι, if j = .inr (.inl i) then a else 1 := by simp
  conv_lhs => rw [this, Pi.smul_apply, smul_eq_mul, GModel.num, GModel.det, ← det_mul_column]
  refine congrArg det ?_
  ext (j | j | j) l
  · simp
  · by_cases b : j = i <;> simp [b, Finsupp.sum_smul_index', smul_vecMul, ← Finsupp.smul_sum]
  · simp

theorem Dual.regular_tate (h : Regular A W S) : Regular A (W.tate A) S := by
  refine ⟨h.odd, h.complex, h.level, h.tame, h.totReg.tate.rep, eq_top_iff.2 fun x _ => ?_, h.totReg.tate.inv⟩
  refine (h.spans ▸ Submodule.span_le.2 ?_ : ⊤ ≤ (Submodule.span k (Set.range (W.tate A))).comap (transposeLinearEquiv ν ν k k).toLinearMap)
    (Submodule.mem_top (x := xᵀ))
  rintro _ ⟨g, rfl⟩
  exact (Submodule.smul_mem_iff (Submodule.span k _) (epsChar K.toSubgroup A k g⁻¹).ne_zero).1
    (Submodule.subset_span ⟨g⁻¹, by simp [MatRep.tate]⟩)

theorem Dual.forms_tate [Nonempty ν] (h : Regular A W S) (hQ : IsNew K S Q) (hI : ∀ i, (Q i).w.I ≤ K)
    (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) (he : ∀ i, IsLineMat 1 (W.tate A (inK K (Q i).φ)) (e i) 0 0) :
    forms A W S Q ℓ ⊆ forms A (W.tate A) S Q e := by
  rintro _ ⟨M, c, hc, rfl⟩
  obtain ⟨M'⟩ := nonempty_lModel h.toTame hQ h.totReg.tate.rep he
  by_cases h0 : M.num Q ℓ c = 0
  · simpa [h0] using Dual.smul_mem_forms (ℓ := e) h.complex ⟨M', 0, fun _ => zero_mem _, rfl⟩ 0
  obtain ⟨J, hJ⟩ := Function.ne_iff.1 h0
  choose t t0 ht using fun i => pair_line h.rep h.level.pPlaces_subset (hQ.deep i) (hI i) (hQ.not_mem i) (hℓ i) (he i)
  obtain ⟨c', x, y, hc', hJ', hx, hy, E⟩ := Dual.exists_dual h.totReg hQ hℓ hc h.toTame h.hasNoResidualInvariants_of_regular (Dual.regular_tate h).hasNoResidualInvariants_of_regular he t0 ht M M' hJ
  convert Dual.smul_mem_forms (ℓ := e) h.complex ⟨M', c', hc', rfl⟩ (M.num Q ℓ c J / M'.num Q e c' J)
  ext I
  rw [Pi.smul_apply, ← symmDiff_symmDiff_cancel_left J I, hx.minor, hy.minor, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hJ']
  exact congrArg _ (Dual.pminor_eq (fun i => by split <;> simp [t0]) E _).symm

theorem Regular.exists_pair (h : Regular A W S) (hQ : IsNew K S Q) (hI : ∀ i, (Q i).w.I ≤ K)
    (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) (he : ∀ i, ℓ i ⬝ᵥ e i = 1 ∧ W (inK K (Q i).φ) *ᵥ e i = e i)
    (hd : d ∈ forms A W S Q ℓ) (hJ : d J ≠ 0) {w} (hw : w ∉ J) (hT : IsStable K T) (hS : S ⊆ T) (hJT : ∀ i ∈ insert w J, (Q i).w ∈ T) :
    ∃ x ∈ W.cocycles A T, ∃ y ∈ (W.tate A).cocycles A T, ℓ w ⬝ᵥ x (inK K (Q w).τ) ≠ 0 ∧ e w ⬝ᵥ y (inK K (Q w).τ) ≠ 0 ∧
      ∀ z, (Q z).w ∉ T → (Q z).w.tame (Q z).τ = 1 → d (J ∆ {w}) * d (J ∆ {z}) - d J * d (J ∆ {w, z}) =
        d J ^ 2 * (ℓ z ⬝ᵥ x (inK K (Q z).φ) * e z ⬝ᵥ y (inK K (Q z).φ)) := by
  obtain ⟨M, c, hc, rfl⟩ := hd
  have hl (i) : IsLineMat 1 (W.tate A (inK K (Q i).φ)) (e i) 0 0 := by
    rw [Bundle.tate_φ (hQ.deep i)]; exact (hℓ i).dual (by simp [← map_mul]) (he i).1 (he i).2
  obtain ⟨M'⟩ := nonempty_lModel h.toTame hQ h.totReg.tate.rep hl
  choose t t0 ht using fun i => pair_line h.rep h.level.pPlaces_subset (hQ.deep i) (hI i) (hQ.not_mem i) (hℓ i) (hl i)
  obtain ⟨s, hs⟩ : ∃ s : ι → k, ∀ i, s i = open Classical in if (Q i).w.tame (Q i).τ = 1 then 1 else t i := ⟨_, fun _ => rfl⟩
  have s0 (i) : s i ≠ 0 := by rw [hs]; split <;> simp [t0]
  obtain ⟨c', x, y, -, -, hx, hy, E⟩ := Dual.exists_dual h.totReg hQ hℓ hc h.toTame h.hasNoResidualInvariants_of_regular (Dual.regular_tate h).hasNoResidualInvariants_of_regular hl s0 (fun i T x hx y hy => by
    rw [hs]; split_ifs with a
    · rw [one_mul]; exact D.Cond.IsLine.pair_eq ⟨⟨hQ.deep i, a⟩, hI i, hQ.not_mem i, hℓ i, (he i).1, (he i).2⟩ h.rep h.level.pPlaces_subset hx hy
    · exact ht i T x hx y hy) M M' hJ
  have out {z} (hz : (Q z).w ∉ T) : z ≠ w ∧ z ∉ J := by simpa using mt (hJT z) hz
  have x1 (z) (hz : z ∉ J) : ℓ z ⬝ᵥ x w (inK K (Q z).τ) = if z = w then 1 else 0 := by simpa [sel, hz] using hx.one w z
  have y1 (z) (hz : z ∉ J) : e z ⬝ᵥ y w (inK K (Q z).τ) = if z = w then 1 else 0 := by simpa [sel, hz] using hy.one w z
  refine ⟨x w, Dual.mem_cocycles h.totReg hQ hℓ hT hS (hx.mem w) fun z hz => by simp [x1, out hz], (s w)⁻¹ • y w,
    Submodule.smul_mem _ _ (Dual.mem_cocycles h.totReg.tate hQ hl hT hS (hy.mem w) fun z hz => by simp [y1, out hz]),
    by simp [x1, hw], by simp [y1, hw, s0], fun z hz tz => ?_⟩
  obtain ⟨zw, zJ⟩ := out hz
  have E := E z w
  simp only [complementCoordinate, hw, zJ, if_false, (hs z).trans (if_pos tz), sf_inr_eq_dotProduct, one_mul] at E
  rw [hx.minor, hx.minor, hx.minor, principalMinor_eq_det_submatrix _ (J := {w, z}) ![w, z] (by simpa [Function.Injective] using ⟨zw.symm, zw⟩)
    (by simp [eq_comm]), det_fin_two]
  simp [complementCoordinate, hw, zJ, E, s0]; ring

end ArtinSoluble.L.Rep
