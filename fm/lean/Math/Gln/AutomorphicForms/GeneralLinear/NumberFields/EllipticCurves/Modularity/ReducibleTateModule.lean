import Gln.AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.SymmetricPowers
open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local ArithmeticRepresentations₂
open FiniteCoverTheory.Statement (GaloisGroup)
open GaussianFoundations.EllipticCurves (IsGood Holds HasTwoFields)
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
namespace Quadratic

theorem residue {F : Type} [CommRing F] [IsDomain F] {p : ℕ} (hp : p.Prime) (h0 : (p : F) = 0) {a D y : ℤ} {d : F} (hd : d * d = D)
    (hy : D * (a ^ 2 - 4 * p) = y * y) (h2 : ¬ (p : ℤ) ∣ 2) (ha : ¬ (p : ℤ) ∣ a) (hD : ¬ (p : ℤ) ∣ D) : -(a * d) ≠ (a * d) ^ p := fun h => by
  have := Fact.mk hp
  have ne (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) : (m : F) ≠ 0 := fun z => by
    obtain ⟨u, w, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hm
    simpa [h0, z] using congrArg (Int.cast : ℤ → F) e
  have fermat (z : ℤ) : (z : F) ^ p = z := by
    obtain ⟨c, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ p - z) p).1 (by simp)
    simpa [h0, sub_eq_zero] using congrArg (Int.cast : ℤ → F) e
  have e := congrArg (Int.cast : ℤ → F) hy
  push_cast at e
  have s : (a * d) * (a * d) = (y : F) * y := by linear_combination (a : F) ^ 2 * hd + e + 4 * (D : F) * h0
  have t : (a * d) ^ p = a * d := by
    rcases mul_self_eq_mul_self_iff.1 s with s | s
    · rw [s, fermat]
    · rw [s, ← Int.cast_neg, fermat]
  refine mul_ne_zero (ne _ h2) (mul_ne_zero (ne _ ha) (ne _ hD)) ?_
  push_cast
  linear_combination (-2 * a : F) * hd - d * h - d * t

theorem fixed {v : Pl K} {σ : GaloisGroup K} (f : IsArithmeticFrobenius v σ) (hp : v.asIdeal.absNorm.Prime) {a D : ℤ} {δ : AlgebraicClosure K} (hδ : (D : AlgebraicClosure K) = δ * δ)
    (hy : IsSquare (D * (a ^ 2 - 4 * v.asIdeal.absNorm))) (h2 : ¬ (v.asIdeal.absNorm : ℤ) ∣ 2) (ha : ¬ (v.asIdeal.absNorm : ℤ) ∣ a)
    (hD : ¬ (v.asIdeal.absNorm : ℤ) ∣ D) : σ δ = δ := by
  obtain ⟨𝔓, p, l, x⟩ := f
  obtain ⟨y, hy⟩ := hy
  refine (mul_self_eq_mul_self_iff.1 (by rw [← map_mul, ← hδ, map_intCast])).resolve_right fun n => ?_
  have i : IsIntegral ℤ δ := IsIntegral.of_pow two_pos (by rw [sq, ← hδ]; exact isIntegral_algebraMap (x := D))
  let d : 𝓞 (AlgebraicClosure K) := ⟨δ, i⟩
  have hd : d * d = D := RingOfIntegers.ext (hδ.symm.trans (map_intCast (algebraMap (𝓞 (AlgebraicClosure K)) (AlgebraicClosure K)) D).symm)
  have nd : σ • d = -d := RingOfIntegers.ext n
  have m : ((v.asIdeal.absNorm : ℕ) : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 := by
    have := Ideal.absNorm_mem v.asIdeal
    rwa [Ideal.mem_of_liesOver 𝔓, map_natCast] at this
  refine residue (F := _ ⧸ 𝔓) (d := Ideal.Quotient.mk 𝔓 d) hp (by rw [← map_natCast (Ideal.Quotient.mk 𝔓)]; exact Ideal.Quotient.eq_zero_iff_mem.2 m)
    (by rw [← map_mul, hd, map_intCast]) hy h2 ha hD ?_
  have := Ideal.Quotient.eq.2 (x (a * d))
  rw [show σ • (a * d) = -(a * d) by rw [← zsmul_eq_mul, smul_comm, nd, smul_neg]] at this
  simpa using this

theorem root {k : Type} [Field k] {A : Matrix (Fin 2) (Fin 2) k} {x : Fin 2 → k} {c : k} (hx : x ≠ 0) (h : A *ᵥ x = c • x) : c ^ 2 - A.trace * c + A.det = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [trace_fin_two, det_fin_two]
  by_contra n
  refine hx (funext fun i => (mul_eq_zero.1 ?_).resolve_left n)
  fin_cases i
  · show _ * x 0 = 0
    linear_combination (A 1 1 - c) * h0 - A 0 1 * h1
  · show _ * x 1 = 0
    linear_combination (A 0 0 - c) * h1 - A 1 0 * h0

theorem line {G k : Type} [Field k] {r : G → GL (Fin 2) k} (h : ¬ Irreducible r) : ∃ x ≠ 0, ∀ g, ∃ c : k, (r g).val *ᵥ x = c • x := by
  obtain ⟨V, s, b, t⟩ : ∃ V, Stable r V ∧ V ≠ ⊥ ∧ V ≠ ⊤ := by simpa [Irreducible, not_or] using h
  obtain ⟨x, hx⟩ := (finrank_le_one_iff (K := k) (V := V)).1 (by simpa [Nat.lt_succ_iff] using Submodule.finrank_lt t)
  refine ⟨x, fun z => b ((Submodule.eq_bot_iff V).2 fun w hw => ?_), fun g => ?_⟩
  · obtain ⟨c, e⟩ := hx ⟨w, hw⟩
    simpa [z] using (congrArg Subtype.val e).symm
  · obtain ⟨c, e⟩ := hx ⟨_, s g x x.2⟩
    exact ⟨c, (congrArg Subtype.val e).symm⟩

theorem double {G k : Type} [Group G] [Field k] {r : G →* GL (Fin 2) k} (h : ¬ Irreducible r) {g g₀ : G} (h₀ : (r g₀).val.trace = 0)
    (h₁ : (r (g * g₀)).val.trace = 0) : (r g).val.trace ^ 2 = 4 * (r g).val.det := by
  obtain ⟨x, hx, e⟩ := line h
  obtain ⟨c, a⟩ := e g
  obtain ⟨c₀, a₀⟩ := e g₀
  have a₁ : (r (g * g₀)).val *ᵥ x = (c₀ * c) • x := by rw [map_mul, Units.val_mul, ← mulVec_mulVec, a₀, mulVec_smul, a, smul_smul]
  have b := root hx a
  have b₀ := root hx a₀
  have b₁ := root hx a₁
  rw [h₁, map_mul, Units.val_mul, det_mul] at b₁
  rw [h₀] at b₀
  have d : (r g).val.det = c ^ 2 := mul_left_cancel₀ (r g₀).det_ne_zero (by linear_combination b₁ - c ^ 2 * b₀)
  refine mul_left_cancel₀ (r g).det_ne_zero ?_
  rw [d] at b ⊢
  linear_combination (-2 * c ^ 2 - (r g).val.trace * c) * b
end Quadratic

open SymPowers Quadratic in
theorem s_field (_G : Given K ℓ) (E : WeierstrassCurve K) (M : ∀ (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ), St_simple C j E) : St_field ℓ E := fun r s P => by
  have := P.elliptic
  have H : Holds E := GaussianFoundations.Fourth.elliptic_curves K E
  refine or_iff_not_imp_left.2 fun red => ?_
  have two : ¬ HasTwoFields E := fun h => by
    obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
    obtain ⟨C⟩ := Chart.nonempty K
    have := ((M C j r s P 1).2 _ _ (H.generic h)).2.2 fun m a _ => by omega
    rw [P.one] at this
    exact red this
  obtain ⟨v₀, ⟨p₀, o₀⟩, g₀, l₀⟩ := (P.ordinary.and_eventually (H.good.and (Tate.away K ℓ))).exists
  have a₀ : av E v₀ ≠ 0 := fun z => o₀ (z ▸ dvd_zero _)
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = av E v₀ ^ 2 - 4 * v₀.asIdeal.absNorm := ⟨_, rfl⟩
  have D0 : D ≠ 0 := fun z => o₀ ((Nat.prime_iff_prime_int.1 p₀).dvd_of_dvd_pow (n := 2) ⟨4, by linear_combination z - hD⟩)
  have sq (v : Pl K) (g : IsGood E v) (a : av E v ≠ 0) : IsSquare (D * (av E v ^ 2 - 4 * v.asIdeal.absNorm)) :=
    hD ▸ not_not.1 fun n => two ⟨v₀, v, g₀, g, a₀, a, n⟩
  refine ⟨D, lt_of_le_of_ne (hD ▸ sub_nonpos.2 (H.hasse g₀).1) D0, ?_, sq⟩
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_eq_mul_self (D : AlgebraicClosure K)
  have zero (σ : GaloisGroup K) (h : σ δ ≠ δ) : (r σ).val.trace = 0 := by
    by_contra t
    have o : IsOpen {σ : GaloisGroup K | σ δ ≠ δ} := (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := K) δ)).isOpen_compl
    obtain ⟨σ, ⟨h, t⟩, v, ⟨⟨g, a⟩, l⟩, p, f⟩ := (dense ((H.good.and (Tate.away K ℓ)).and (large (D.natAbs + 4)))).inter_open_nonempty _
      (o.inter (isOpen_ne_fun (Traces.continuous_trace r) continuous_const)) ⟨σ, h, t⟩
    have n : av E v ≠ 0 := fun z => t (by rw [(frob P.traces g a f).1, z, Int.cast_zero])
    refine h (fixed f p hδ (sq v g n) (fun d => ?_) (not_dvd (by omega) (H.hasse g).1 n) fun d => ?_)
    · have := Int.le_of_dvd two_pos d
      omega
    · have := Nat.le_of_dvd (Int.natAbs_pos.2 D0) (Int.natCast_dvd.1 d)
      omega
  have all (σ₀ : GaloisGroup K) : σ₀ δ = δ := by
    by_contra h₀
    obtain ⟨σ, f⟩ := Traces.frob v₀
    obtain ⟨t, d⟩ := frob P.traces g₀ l₀ f
    by_cases h : σ δ = δ
    · have := double (r := r.toMonoidHom) red (g := σ) (zero σ₀ h₀) (zero _ fun e => h₀ (σ.injective (e.trans h.symm)))
      refine D0 (Int.cast_injective (α := PadicAlgCl ℓ) ?_)
      rw [hD]
      push_cast
      rw [← t, ← d]
      exact sub_eq_zero.2 this
    · exact a₀ (by exact_mod_cast t.symm.trans (zero σ h))
  obtain ⟨x, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) δ).2 all
  exact ⟨x, (algebraMap K (AlgebraicClosure K)).injective (by rw [map_intCast, map_mul, hδ])⟩
end GeneralLinearForms.Reciprocity.Curve
