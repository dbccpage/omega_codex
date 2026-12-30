import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.HolderOverconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WeakTopology
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing.ShVal
open ArtinAllFields ArtinAllFields.EF.An ArtinAllFields.EF.An.Overconvergence ArtinAllFields.EF.An.Circ ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.L.Vec.OverconvergentVectorExistence (compactSubgroupGL)
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}

structure Lip (h : ℕ) (f : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K) : Prop where
  zero : ∀ k ∉ Vec.cpt K N ×ˢ Vec.cpt K N, f k = 0
  cong : ∀ (e : ℕ) k, ∀ u ∈ lev K N (h + e), ∀ v ∈ lev K N (h + e), (p : NormalClosureIntegers K) ^ e ∣ f (k.1 * u, k.2 * v) - f k

variable {h : ℕ} {f : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K}

theorem Lip.translate (H : Lip h f) {a b c d : GL (Fin N) K} (ha : a ∈ compactSubgroupGL K N) (hb : b ∈ compactSubgroupGL K N) (hc : c ∈ compactSubgroupGL K N) (hd : d ∈ compactSubgroupGL K N) :
    Lip h fun k => f (a * k.1 * b, c * k.2 * d) := ⟨fun k n => H.zero _ fun m => n
  ⟨(compactSubgroupGL K N).mul_mem_cancel_left ha |>.1 ((compactSubgroupGL K N).mul_mem_cancel_right hb |>.1 m.1),
    (compactSubgroupGL K N).mul_mem_cancel_left hc |>.1 ((compactSubgroupGL K N).mul_mem_cancel_right hd |>.1 m.2)⟩, fun e k u hu v hv => by
  have := H.cong e (a * k.1 * b, c * k.2 * d) _ (conj_lev (inv_mem hb) hu) _ (conj_lev (inv_mem hd) hv)
  simp only [show a * k.1 * b * (b⁻¹ * u * b⁻¹⁻¹) = a * (k.1 * u) * b by group,
    show c * k.2 * d * (d⁻¹ * v * d⁻¹⁻¹) = c * (k.2 * v) * d by group] at this
  exact this⟩

theorem p_pow_mem {z : NormalClosureIntegers K} {e : ℕ} (d : (p : NormalClosureIntegers K) ^ e ∣ z) : algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) z ∈ E.𝕀 (NormalClosureIntegers K) ^ e := by
  obtain ⟨w, rfl⟩ := d
  rw [map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ArtinAllFieldsProofs.AnalyticPairing.HolderOverconvergence.p_mem e)

theorem alg_sub_mem {x y : NormalClosureIntegers K} {e : ℕ} (d : (p : NormalClosureIntegers K) ^ e ∣ x - y) :
    algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) x - algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) y ∈ E.𝕀 (NormalClosureIntegers K) ^ e :=
  map_sub (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K))) x y ▸ p_pow_mem d

theorem alg_zero {x : NormalClosureIntegers K} (e : x = 0) : algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) x = 0 := (congrArg _ e).trans (map_zero _)

theorem isCont_of {φ : GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)} (z : ∀ x ∉ Vec.cpt K N, φ x = 0)
    (k : ∀ e x, ∀ u ∈ lev K N (h + e), φ (x * u) - φ x ∈ E.𝕀 (NormalClosureIntegers K) ^ e) : IsCont (E.𝕀 (NormalClosureIntegers K)) φ :=
  ⟨.intro Vec.RationalInterpolation.isCompact_cpt z, fun e => (IsLocallyConstant.iff_eventually_eq _).2 fun x => (ev_lev x (h + e)).mono <| by
    rintro _ ⟨u, hu, rfl⟩
    exact Ideal.Quotient.eq.2 (k e x u hu)⟩

theorem mu_sub_mem {φ ψ : GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)} (hφ : IsCont (E.𝕀 (NormalClosureIntegers K)) φ) (hψ : IsCont (E.𝕀 (NormalClosureIntegers K)) ψ) {J : Ideal (E.𝔸 (NormalClosureIntegers K))}
    (k : ∀ x, φ x - ψ x ∈ J) (α) : mu F s S (NormalClosureIntegers K) φ α - mu F s S (NormalClosureIntegers K) ψ α ∈ J := by
  have := mu_mem (F := F) (s := s) (S := S) (MeasureScalarRules.cont_add hφ (MeasureScalarRules.cont_smul hψ (-1))) (I := J) (fun x => by simpa [sub_eq_add_neg] using k x) α
  rw [mu_add hφ (MeasureScalarRules.cont_smul hψ _), mu_smul hψ] at this
  simpa [sub_eq_add_neg] using this

theorem cont_zero : IsCont (E.𝕀 (NormalClosureIntegers K)) (0 : GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)) := isCont_of (h := 0) (fun _ _ => rfl) (fun _ _ _ _ => by simp)

theorem mu_zero (α) : mu F s S (NormalClosureIntegers K) (0 : GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)) α = 0 :=
  Ideal.mem_bot.1 (mu_mem cont_zero (fun _ => Ideal.mem_bot.2 rfl) α)

theorem Lip.cont₁ (H : Lip h f) (x) : IsCont (E.𝕀 (NormalClosureIntegers K)) fun y => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (f (x, y)) :=
  isCont_of (h := h) (fun y n => alg_zero (H.zero _ fun m => n m.2)) fun e y u hu =>
    alg_sub_mem (by simpa using H.cong e (x, y) 1 (one_mem _) u hu)

theorem Lip.zero₂ (H : Lip h f) (β) {x} (n : x ∉ Vec.cpt K N) : mu F s S (NormalClosureIntegers K) (fun y => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (f (x, y))) β = 0 :=
  Ideal.mem_bot.1 (mu_mem (H.cont₁ x) (fun y => Ideal.mem_bot.2 (alg_zero (H.zero _ fun m => n m.1))) β)

theorem Lip.cong₂ (H : Lip h f) (β) (e x) (u) (hu : u ∈ lev K N (h + e)) : mu F s S (NormalClosureIntegers K) (fun y => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (f (x * u, y))) β -
    mu F s S (NormalClosureIntegers K) (fun y => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (f (x, y))) β ∈ E.𝕀 (NormalClosureIntegers K) ^ e :=
  mu_sub_mem (H.cont₁ _) (H.cont₁ _) (fun y => alg_sub_mem (by simpa using H.cong e (x, y) u hu 1 (one_mem _))) β

theorem Lip.cont₂ (H : Lip h f) (β) : IsCont (E.𝕀 (NormalClosureIntegers K)) fun x => mu F s S (NormalClosureIntegers K) (fun y => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (f (x, y))) β :=
  isCont_of (h := h) (fun _ n => H.zero₂ β n) fun e x u hu => H.cong₂ β e x u hu

variable (N K) in
theorem exists_cells (n : ℕ) : ∃ (T : Finset (GL (Fin N) K)) (r : GL (Fin N) K → GL (Fin N) K),
    ∀ x ∈ Vec.cpt K N, r x ∈ T ∧ (r x)⁻¹ * x ∈ lev K N n ∧ ∀ y, x⁻¹ * y ∈ lev K N n → r y = r x := by
  let q : GL (Fin N) K → Set (GL (Fin N) K) := fun x => {y | x⁻¹ * y ∈ lev K N n}
  obtain ⟨C, hC⟩ := Vec.RationalInterpolation.isCompact_cpt.elim_nhds_subcover q fun x _ => (ev_lev x n).mono fun y ⟨u, hu, e⟩ => by
    subst e; simpa [q] using hu
  have ne (x) : (q x).Nonempty := ⟨x, by simp [q]⟩
  let r x := (ne x).some
  have eq {x y} (m : x⁻¹ * y ∈ lev K N n) : q x = q y := Set.ext fun z => by
    change x⁻¹ * z ∈ lev K N n ↔ y⁻¹ * z ∈ lev K N n
    rw [show x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) by group, (lev K N n).mul_mem_cancel_left m]
  have rr {x y} (m : x⁻¹ * y ∈ lev K N n) : r x = r y := by simp only [r, eq m]
  refine ⟨C.image r, r, fun x m => ⟨?_, by simpa [q] using inv_mem (show x⁻¹ * r x ∈ lev K N n from (ne x).some_mem), fun y h => (rr h).symm⟩⟩
  obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.1 (hC.2 m)
  exact Finset.mem_image.2 ⟨c, hc, rr hx⟩

open scoped ArtinAllFields.EF.Op.Weak in
theorem mu_hasSum {I : Type} {φ : I → GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)} {g : GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)} (hφ : ∀ i, IsCont (E.𝕀 (NormalClosureIntegers K)) (φ i))
    (hg : IsCont (E.𝕀 (NormalClosureIntegers K)) g) (z : ∀ i, ∀ x ∉ Vec.cpt K N, φ i x = 0) (z' : ∀ x ∉ Vec.cpt K N, g x = 0)
    (sm : ∀ e x, ∀ u ∈ lev K N (h + e), g (x * u) - g x ∈ E.𝕀 (NormalClosureIntegers K) ^ e ∧ ∀ i, φ i (x * u) - φ i x ∈ E.𝕀 (NormalClosureIntegers K) ^ e)
    (H : ∀ x, HasSum (fun i => φ i x) (g x)) (α) : HasSum (fun i => mu F s S (NormalClosureIntegers K) (φ i) α) (mu F s S (NormalClosureIntegers K) g α) := by
  refine (EF.Op.Weak.tendsto_iff).2 fun e j => ?_
  obtain ⟨T, r, hr⟩ := exists_cells (p := p) N K (h + e)
  let w (t : GL (Fin N) K) : GL (Fin N) K → E.𝔸 (NormalClosureIntegers K) := fun x => if x ∈ Vec.cpt K N ∧ r x = t then 1 else 0
  have hw (t) : IsCont (E.𝕀 (NormalClosureIntegers K)) (w t) := ⟨.intro Vec.RationalInterpolation.isCompact_cpt fun x n => if_neg (n ·.1), fun e' =>
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => (ev_lev x (h + e)).mono <| by
      rintro _ ⟨u, hu, rfl⟩
      have i : x * u ∈ Vec.cpt K N ↔ x ∈ Vec.cpt K N := (compactSubgroupGL K N).mul_mem_cancel_right (Circ.iw_le_cptG (lev_le hu))
      refine congrArg (Ideal.Quotient.mk _) ?_
      simp only [w, i]
      by_cases m : x ∈ Vec.cpt K N
      · rw [(hr x m).2.2 (x * u) (by simpa using hu)]
      · simp [m]⟩
  let Ψ (u : Finset I) : GL (Fin N) K → E.𝔸 (NormalClosureIntegers K) := g + (-1 : E.𝔸 (NormalClosureIntegers K)) • ∑ i ∈ u, φ i
  have cs (u : Finset I) : IsCont (E.𝕀 (NormalClosureIntegers K)) (∑ i ∈ u, φ i) ∧ mu F s S (NormalClosureIntegers K) (∑ i ∈ u, φ i) α = ∑ i ∈ u, mu F s S (NormalClosureIntegers K) (φ i) α := by
    induction u using Finset.cons_induction with
    | empty => simpa using And.intro cont_zero (mu_zero α)
    | cons a u ha ih =>
      simp only [Finset.sum_cons]
      exact ⟨MeasureScalarRules.cont_add (hφ a) ih.1, by rw [mu_add (hφ a) ih.1, Pi.add_apply, ih.2]⟩
  have ws (c : GL (Fin N) K → E.𝔸 (NormalClosureIntegers K)) (U : Finset (GL (Fin N) K)) : IsCont (E.𝕀 (NormalClosureIntegers K)) (∑ t ∈ U, c t • w t) ∧
      mu F s S (NormalClosureIntegers K) (∑ t ∈ U, c t • w t) α = ∑ t ∈ U, c t * mu F s S (NormalClosureIntegers K) (w t) α := by
    induction U using Finset.cons_induction with
    | empty => simpa using And.intro cont_zero (mu_zero α)
    | cons a u ha ih =>
      simp only [Finset.sum_cons]
      exact ⟨MeasureScalarRules.cont_add (MeasureScalarRules.cont_smul (hw a) _) ih.1, by rw [mu_add (MeasureScalarRules.cont_smul (hw a) _) ih.1, Pi.add_apply, ih.2, mu_smul (hw a)]; rfl⟩
  have sums : Tendsto (fun u : Finset I => ∑ t ∈ T, Ψ u t * mu F s S (NormalClosureIntegers K) (w t) α) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := T)]
    refine tendsto_finset_sum _ fun t _ => ?_
    simpa [Ψ, ← sub_eq_add_neg] using (((H t).const_sub (g t))).mul_const (mu F s S (NormalClosureIntegers K) (w t) α)
  filter_upwards [EF.Op.Weak.tendsto_iff.1 sums e j] with u k
  rw [zero_sub, neg_mem_iff] at k
  have c : IsCont (E.𝕀 (NormalClosureIntegers K)) (Ψ u) := MeasureScalarRules.cont_add hg (MeasureScalarRules.cont_smul (cs u).1 _)
  have d := mu_sub_mem (F := F) (s := s) (S := S) c (ws (Ψ u) T).1 (J := E.𝕀 (NormalClosureIntegers K) ^ e) (fun x => ?_) α
  · rw [(ws _ T).2, mu_add hg (MeasureScalarRules.cont_smul (cs u).1 _), Pi.add_apply, mu_smul (cs u).1, Pi.smul_apply, (cs u).2, neg_one_smul, ← sub_eq_add_neg] at d
    simpa using add_mem (EF.Op.Weak.mem_nbd_of_mem_ideal_pow (j := j) d) k
  by_cases m : x ∈ Vec.cpt K N
  · have q := sm e (r x) _ (hr x m).2.1
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (r x) (hr x m).1 fun t _ n => by simp [w, Ne.symm n]]
    simp only [mul_inv_cancel_left] at q
    simp only [Pi.smul_apply, w, m, true_and, if_true, smul_eq_mul, mul_one, Ψ, Pi.add_apply, Finset.sum_apply, neg_one_mul, ← sub_eq_add_neg]
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
    exact sub_mem q.1 (sum_mem fun i _ => q.2 i)
  · simp [Ψ, w, m, z' x m, z _ x m]

variable (F s S) in
abbrev pm (f : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K) (α β : Pole p (F.Idx N)) : E.𝔸 (NormalClosureIntegers K) := PairMeasure F S s (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ f) α β

variable (F) in
abbrev cf (g h : GL (Fin N) K) (α β : Pole p (F.Idx N)) : NormalClosureIntegers K := algebraMap (Z2 p) (NormalClosureIntegers K) (𝔈.mat (F.mulMat g.1 h.1) α β)

open scoped ArtinAllFields.EF.Op.Weak in
theorem Lip.hasSum₁ (H : Lip h f) {a b : GL (Fin N) K} (ha : a ∈ compactSubgroupGL K N) (hb : b ∈ compactSubgroupGL K N) (α β : Pole p (F.Idx N)) :
    HasSum (fun α' => cf F a b α' α • pm F s S f α' β)
      ((E.univ (NormalClosureIntegers K) (S.π (a * b).det)⁻¹ : E.𝔸 (NormalClosureIntegers K)) * pm F s S (fun k => f (a * k.1 * b, k.2)) α β) :=
  EF.Op.wSum_iff_hasSum.1 (mu_translate (H.cont₂ β) a b α)

open scoped ArtinAllFields.EF.Op.Weak in
theorem Lip.hasSum₂ (H : Lip h f) {a b : GL (Fin N) K} (ha : a ∈ compactSubgroupGL K N) (hb : b ∈ compactSubgroupGL K N) (α β : Pole p (F.Idx N)) :
    HasSum (fun β' => cf F a b β' β • pm F s S f α β')
      ((E.univ (NormalClosureIntegers K) (S.π (a * b).det)⁻¹ : E.𝔸 (NormalClosureIntegers K)) * pm F s S (fun k => f (k.1, a * k.2 * b)) α β) := by
  have H' : Lip h fun k => f (k.1, a * k.2 * b) := by simpa using H.translate (one_mem _) (one_mem _) ha hb
  let U : E.𝔸 (NormalClosureIntegers K) := E.univ (NormalClosureIntegers K) (S.π (a * b).det)⁻¹
  let c (β') : E.𝔸 (NormalClosureIntegers K) := algebraMap (NormalClosureIntegers K) _ (cf F a b β' β)
  have := mu_hasSum (F := F) (s := s) (S := S) (h := h)
    (φ := fun β' => c β' • fun x => mu F (!s) S (NormalClosureIntegers K) (fun y => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (f (x, y))) β')
    (g := U • fun x => mu F (!s) S (NormalClosureIntegers K) (fun y => algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (f (x, a * y * b))) β)
    (fun β' => MeasureScalarRules.cont_smul (H.cont₂ β') _) (MeasureScalarRules.cont_smul (H'.cont₂ β) _)
    (fun β' x n => by simp [H.zero₂ β' n]) (fun x n => by simp [H'.zero₂ β n])
    (fun e x u hu => ⟨by simpa [← mul_sub] using Ideal.mul_mem_left _ U (H'.cong₂ (F := F) (s := !s) (S := S) β e x u hu),
      fun β' => by simpa [← mul_sub] using Ideal.mul_mem_left _ (c β') (H.cong₂ (F := F) (s := !s) (S := S) β' e x u hu)⟩)
    (fun x => by simpa [c, U, Algebra.smul_def, ← Units.val_inv_eq_inv_val, ← map_inv] using EF.Op.wSum_iff_hasSum.1 (mu_translate (F := F) (s := !s) (S := S) (H.cont₁ x) a b β)) α
  simp only [mu_smul (H.cont₂ _), mu_smul (H'.cont₂ β), Pi.smul_apply, smul_eq_mul] at this
  simpa [pm, PairMeasure, c, U, Algebra.smul_def, ← Units.val_inv_eq_inv_val, ← map_inv] using this

end ArtinAllFieldsProofs.AnalyticPairing.ShVal
