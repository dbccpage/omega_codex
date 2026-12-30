import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.AutomorphismStatement
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
theorem sub_one_mulVec_eq_zero_of_pow_eq_one {K : Type} [Field K] [CharZero K] {n : ℕ} (Z : Matrix (Fin n) (Fin n) K) {l : ℕ} (hl : 0 < l)
    (hZ : Z ^ l = 1) (x : Fin n → K) (h0 : (Z - 1) *ᵥ ((Z - 1) *ᵥ x) = 0) : (Z - 1) *ᵥ x = 0 := by
  set u := (Z - 1) *ᵥ x
  have hZu : Z *ᵥ u = u := by
    have := h0; rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this; exact this
  have hpow : ∀ i : ℕ, (Z ^ i) *ᵥ u = u := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hZu, ih]
  have hS : (∑ i ∈ Finset.range l, Z ^ i) *ᵥ u = 0 := by
    rw [Matrix.mulVec_mulVec, geom_sum_mul, hZ, sub_self, Matrix.zero_mulVec]
  rw [Matrix.sum_mulVec, Finset.sum_congr rfl (fun i _ => hpow i), Finset.sum_const, Finset.card_range] at hS
  rcases smul_eq_zero.mp hS with h | h
  · omega
  · exact h

theorem commute_inverse_of_commute {R : Type} [Ring R] {x y y' : R} (h1 : y * y' = 1) (h2 : y' * y = 1) (h : x * y = y * x) :
    x * y' = y' * x :=
  calc x * y' = (y' * y) * x * y' := by rw [h2, one_mul]
    _ = y' * (y * x) * y' := by simp only [mul_assoc]
    _ = y' * (x * y) * y' := by rw [h]
    _ = y' * x * (y * y') := by simp only [mul_assoc]
    _ = y' * x := by rw [h1, mul_one]
theorem sub_one_mul_sub_one_comm_of_commute {R : Type} [Ring R] {x y y' : R} (h1 : y * y' = 1) (h2 : y' * y = 1) (h : x * y = y * x) :
    (y - 1) * (y' - 1) * x = x * ((y - 1) * (y' - 1)) := by
  have h' := commute_inverse_of_commute h1 h2 h
  calc (y - 1) * (y' - 1) * x = (y - 1) * ((y' - 1) * x) := mul_assoc _ _ _
    _ = (y - 1) * (x * (y' - 1)) := by rw [sub_mul y' 1 x, ← h', one_mul, ← mul_sub_one]
    _ = ((y - 1) * x) * (y' - 1) := (mul_assoc _ _ _).symm
    _ = (x * (y - 1)) * (y' - 1) := by rw [sub_mul y 1 x, ← h, one_mul, ← mul_sub_one]
    _ = x * ((y - 1) * (y' - 1)) := mul_assoc _ _ _
theorem sub_one_mul_sub_one_comm_of_mul_mul_eq {R : Type} [Ring R] {x y y' : R} (h1 : y * y' = 1) (h2 : y' * y = 1) (h : y * x * y = x) :
    (y - 1) * (y' - 1) * x = x * ((y - 1) * (y' - 1)) := by
  have ha : y' * x = x * y := by
    calc y' * x = y' * (y * x * y) := by rw [h]
      _ = (y' * y) * x * y := by simp only [mul_assoc]
      _ = x * y := by rw [h2, one_mul]
  have hb : y * x = x * y' := by
    calc y * x = (y * x * y) * y' := by rw [mul_assoc (y * x), h1, mul_one]
      _ = x * y' := by rw [h]
  have hee : (y' - 1) * (y - 1) = (y - 1) * (y' - 1) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, h1, h2]; abel
  calc (y - 1) * (y' - 1) * x = (y - 1) * ((y' - 1) * x) := mul_assoc _ _ _
    _ = (y - 1) * (x * (y - 1)) := by rw [sub_mul y' 1 x, ha, one_mul, ← mul_sub_one]
    _ = ((y - 1) * x) * (y - 1) := (mul_assoc _ _ _).symm
    _ = (x * (y' - 1)) * (y - 1) := by rw [sub_mul y 1 x, hb, one_mul, ← mul_sub_one]
    _ = x * ((y' - 1) * (y - 1)) := mul_assoc _ _ _
    _ = x * ((y - 1) * (y' - 1)) := by rw [hee]

theorem exists_equivariant_correspondence_of_automorphism (hTM : ArtinSchreierPicard.TM) (hG : ExistsNormalisedTorsionAutomorphism) : ExistsEquivariantCorrespondence := by
  intro hND hSR l _ Ω F X _ _ _ _ _ j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hGal hA0
  obtain ⟨ζ', J, φ, g, g', ψ, N', hl1, hgal, hza, hJ, hVp, hCr, hN', hRs, hRs', hFu, hψ0, hgn, hgs, hφ⟩ :=
    hG hND hSR l Ω F X j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hGal hA0
  obtain ⟨-, -, h3, h4⟩ := hTM l Ω F T
  have inj : ∀ P Q : Matrix (Fin T.w) (Fin T.w) ℚ_[l],
      P.map (algebraMap ℚ_[l] ℂ_[l]) = Q.map (algebraMap ℚ_[l] ℂ_[l]) → P = Q :=
    fun P Q h => Matrix.map_injective (algebraMap ℚ_[l] ℂ_[l]).injective h
  have hmap1 : (1 : Matrix (Fin T.w) (Fin T.w) ℚ_[l]).map (algebraMap ℚ_[l] ℂ_[l]) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hinvσ : ζ'.σ * (ConstantPreservingAut₃.inv ζ').σ = 1 := by ext x; simp [ConstantPreservingAut₃.inv]
  obtain ⟨u0, hu0⟩ := h3 ζ' (ConstantPreservingAut₃.inv ζ')
  have hu1 : u0.σ = 1 := hu0.trans hinvσ
  have hmu : T.m u0 = 1 := ((h4 u0 u0 u0).1 hu1).2
  have hdep : ∀ s t : ConstantPreservingAut₃ Ω F, t.σ = s.σ → T.m t = T.m s := by
    intro s t h
    have : t.σ = s.σ * u0.σ := by rw [hu1, mul_one, h]
    rw [((h4 s u0 t).2 this).2, hmu, Matrix.mul_one]
  have hm2 : ∀ s s' : ConstantPreservingAut₃ Ω F, s.σ * s'.σ = s'.σ * s.σ → T.m s * T.m s' = T.m s' * T.m s := by
    intro s s' h
    obtain ⟨t, ht⟩ := h3 s s'
    obtain ⟨t', ht'⟩ := h3 s' s
    rw [← ((h4 s s' t).2 ht).2, ← ((h4 s' s t').2 ht').2]
    exact hdep t' t (ht.trans (h.trans ht'.symm))
  set Z := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, Pic.push ζ' (T.b v) = T.b (M *ᵥ v) with hZdef
  set Z' := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, Pic.push (ConstantPreservingAut₃.inv ζ') (T.b v) = T.b (M *ᵥ v) with hZ'def
  have hmZ : T.m ζ' = Z.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  have hmZ' : T.m (ConstantPreservingAut₃.inv ζ') = Z'.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
  have hZZ' : Z * Z' = 1 := inj _ _ (by rw [Matrix.map_mul, ← hmZ, ← hmZ', ← ((h4 ζ' (ConstantPreservingAut₃.inv ζ') u0).2 hu0).2, hmu, hmap1])
  have hZ'Z : Z' * Z = 1 := mul_eq_one_comm.mp hZZ'
  have hpow : ∀ n : ℕ, ∃ t : ConstantPreservingAut₃ Ω F, t.σ = ζ'.σ ^ n ∧ T.m t = T.m ζ' ^ n := by
    intro n; induction n with
    | zero => exact ⟨u0, by rw [hu1, pow_zero], by rw [hmu, pow_zero]⟩
    | succ n ih =>
      obtain ⟨t, ht, hmt⟩ := ih
      obtain ⟨t', ht'⟩ := h3 t ζ'
      exact ⟨t', by rw [ht', ht, pow_succ], by rw [((h4 t ζ' t').2 ht').2, hmt, pow_succ]⟩
  have hZl : Z ^ l = 1 := by
    obtain ⟨t, ht, hmt⟩ := hpow l
    rw [hl1] at ht
    apply inj; rw [Matrix.map_pow, ← hmZ, ← hmt, hmap1]; exact ((h4 t t t).1 ht).2
  have hmq : ∀ v, (mq T (Pic.push ζ') - 1) v = (Z - 1) *ᵥ v := by
    intro v; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  have hmem : ∀ v, v ∈ Vp T a θ ↔ ∃ x, (Z - 1) *ᵥ x = v := by
    intro v; rw [hVp, LinearMap.mem_range]; simp only [hmq]
  have hZc : Z * (Z - 1) = (Z - 1) * Z := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  have hZ'c : Z' * (Z - 1) = (Z - 1) * Z' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hZ'Z, hZZ']
  have hZV : ∀ v ∈ Vp T a θ, Z *ᵥ v ∈ Vp T a θ ∧ Z' *ᵥ v ∈ Vp T a θ := by
    intro v hv
    obtain ⟨x, rfl⟩ := (hmem v).1 hv
    refine ⟨(hmem _).2 ⟨Z *ᵥ x, ?_⟩, (hmem _).2 ⟨Z' *ᵥ x, ?_⟩⟩
    · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hZc]
    · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hZ'c]
  have hsurj : ∀ u ∈ Vp T a θ, ∃ v ∈ Vp T a θ, (Z - 1) *ᵥ v = u := by
    have hmaps : ∀ v ∈ Vp T a θ, Matrix.toLin' (Z - 1) v ∈ Vp T a θ := fun v _ => by
      rw [Matrix.toLin'_apply]; exact (hmem _).2 ⟨v, rfl⟩
    let f : Vp T a θ →ₗ[ℚ_[l]] Vp T a θ := (Matrix.toLin' (Z - 1)).restrict hmaps
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨w, hw⟩ h0
      obtain ⟨x, rfl⟩ := (hmem w).1 hw
      apply Subtype.ext
      have h1 : (Z - 1) *ᵥ ((Z - 1) *ᵥ x) = 0 := by
        have := congrArg Subtype.val h0; rw [← Matrix.toLin'_apply]; exact this
      exact sub_one_mulVec_eq_zero_of_pow_eq_one Z (Fact.out : l.Prime).pos hZl x h1
    have hfs := LinearMap.injective_iff_surjective.mp hf
    intro u hu
    obtain ⟨⟨v, hv⟩, hfv⟩ := hfs ⟨u, hu⟩
    refine ⟨v, hv, ?_⟩
    have := congrArg Subtype.val hfv; rw [← Matrix.toLin'_apply]; exact this
  set Ma := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, a (T.b v) = T.b (M *ᵥ v) with hMadef
  have hMaZ : Ma * Z = Z * Ma := inj _ _ (by rw [Matrix.map_mul, Matrix.map_mul]; exact hza)
  have hecomm : ∀ v ∈ Vp T a θ, ((Z - 1) * (Z' - 1)) *ᵥ mq T a v = mq T a (((Z - 1) * (Z' - 1)) *ᵥ v) ∧
      ∀ σ, IsIsometryFixingField k σ → ((Z - 1) * (Z' - 1)) *ᵥ mq T (Pic.push (τ σ)) v = mq T (Pic.push (τ σ)) (((Z - 1) * (Z' - 1)) *ᵥ v) := by
    intro v _
    refine ⟨?_, fun σ hσ => ?_⟩
    · show ((Z - 1) * (Z' - 1)) *ᵥ (Ma *ᵥ v) = Ma *ᵥ (((Z - 1) * (Z' - 1)) *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_one_mul_sub_one_comm_of_commute hZZ' hZ'Z hMaZ]
    · set Ms := epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, Pic.push (τ σ) (T.b v) = T.b (M *ᵥ v) with hMsdef
      have hmS : T.m (τ σ) = Ms.map (algebraMap ℚ_[l] ℂ_[l]) := rfl
      show ((Z - 1) * (Z' - 1)) *ᵥ (Ms *ᵥ v) = Ms *ᵥ (((Z - 1) * (Z' - 1)) *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rcases hgal σ hσ with hc | hd
      · have h := hm2 (τ σ) ζ' hc
        rw [hmS, hmZ, ← Matrix.map_mul, ← Matrix.map_mul] at h
        rw [sub_one_mul_sub_one_comm_of_commute hZZ' hZ'Z (inj _ _ h)]
      · obtain ⟨t1, ht1⟩ := h3 ζ' (τ σ)
        obtain ⟨t2, ht2⟩ := h3 t1 ζ'
        have e2 : t2.σ = (τ σ).σ := by rw [ht2, ht1, hd]
        have h := hdep (τ σ) t2 e2
        rw [((h4 t1 ζ' t2).2 ht2).2, ((h4 ζ' (τ σ) t1).2 ht1).2, hmS, hmZ, ← Matrix.map_mul, ← Matrix.map_mul] at h
        rw [sub_one_mul_sub_one_comm_of_mul_mul_eq hZZ' hZ'Z (inj _ _ h)]
  have hcomm : ∀ s : ConstantPreservingAut₃ Ω F, Fx J s → T.m s * Z'.map (algebraMap ℚ_[l] ℂ_[l]) = Z'.map (algebraMap ℚ_[l] ℂ_[l]) * T.m s ∧
      T.m s * T.mt a = T.mt a * T.m s := by
    intro s hs
    obtain ⟨hsz, hsa⟩ := hJ s hs
    refine ⟨?_, hsa⟩
    have h := hm2 s ζ' hsz
    rw [hmZ] at h
    exact commute_inverse_of_commute (by rw [← Matrix.map_mul, hZZ', hmap1]) (by rw [← Matrix.map_mul, hZ'Z, hmap1]) h
  have hφ' : ∀ v, v ∈ Vp T a θ → ∃ h : (Z - 1) *ᵥ v ∈ Vp T a θ, φ (T.b v) = T'.b (N' • (ψ ⟨(Z - 1) *ᵥ v, h⟩).1) := by
    intro v hv
    obtain ⟨h, hφv⟩ := hφ v hv
    have e := hmq v
    have h' : (Z - 1) *ᵥ v ∈ Vp T a θ := e ▸ h
    refine ⟨h', ?_⟩
    have : (⟨(mq T (Pic.push ζ') - 1) v, h⟩ : Vp T a θ) = ⟨(Z - 1) *ᵥ v, h'⟩ := Subtype.ext e
    rw [hφv, this]
  exact ⟨φ, J, g, g', ψ, N', Z, Z', hCr, hN', hRs, hRs', hFu, hψ0, hgn, hgs, hZZ', hZ'Z, hZV, hsurj, hecomm, hcomm, hφ'⟩
end PadicSections.G.LocalCurveModels
