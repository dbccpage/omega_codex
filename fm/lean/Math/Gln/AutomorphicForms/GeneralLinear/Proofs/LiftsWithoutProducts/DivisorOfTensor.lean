import Gln.AutomorphicForms.GeneralLinear.Proofs.LiftsWithoutProducts.GammaDivisor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

noncomputable section
namespace GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_c
open GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_a GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_b GeneralLinearForms.Proofs₂.GammaMultiplicativityPair

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem pair (hprep : ExistsPreparedData) (hev : St_ev) (hLz : LocalSeriesHolomorphicExtension) (hmgl : LocalWhittakerFactorModerateGrowth) (hthl : InvolutionPreservesLocalWhittaker) (hactl : TranslatesPreserveLocalWhittaker)
    (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ' (t₀ : v.adicCompletion k) μv V (D : ℂ → ℤ)
    (hm : 0 < m) (hv : v ∈ S) (hUn : WhittakerRays.IsUnramifiedCharacterOff c (S : Set (Pl k))) (hϖ : ∀ u, Unif u (ϖ u)) (hAA : AA c S a Φ) (hAA' : AA (-c) S b Ξ) (hFk : WhittakerFactorsAtPlace₂ v c Φ w κ) (hFk' : WhittakerFactorsAtPlace₂ v (-c) Ξ w' κ')
    (ht0 : t₀ ≠ 0 ∧ ‖t₀‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev v x) = 1) (hSw : IsCongruenceRightInvariant v t₀ w) (hSw' : IsCongruenceRightInvariant v t₀ w')
    (hCut : LocalIntegralIsConstantMultiple v (ϖ v) c t₀ μv V) (hD : HasGammaDivisor (√(q v) : ℂ)⁻¹ (LocalPairPowerSeries v (ϖ v) (act μv w ∘ th) (w' ∘ th) fun _ => 1) D) : HasLocalGammaFactorData v S (tn a b) D := by
  intro _
  obtain ⟨r, Φ₁, κ₁, hPD⟩ := hprep k v m c S a b ϖ Φ Ξ w w' κ κ' t₀ hm hv hUn hϖ hAA hAA' hFk hFk' ht0 hSw hSw'
  have hc0 : c ≠ 0 := hUn.1
  obtain ⟨hWw, hSw1, hWw', hSw1'⟩ := hPD.wh
  have hκ1 : κ₁ ≠ 0 := by
    intro h; apply hPD.zr.2; simp [RamifiedPartIntegral, h]
  have hκ' : κ' ≠ 0 := by
    intro h; apply hPD.zr.2; simp [RamifiedPartIntegral, h]
  have hMw : Mgl v w := hmgl k v (m + 1) r c Φ₁ w κ₁ hPD.isPreparedVector.mg hPD.fk hκ1
  have hMw' : Mgl v w' := hmgl k v m r (-c) Ξ w' κ' hPD.mgX hPD.fk' hκ'
  obtain ⟨p1, p2, t1, ht1, ht1le, p3⟩ := pack hactl v (m + 1) c t₀ w μv ht0.1 hWw hSw1 hMw
  have T1 := hthl k v (m + 1) c t1 (act μv w)
  have T1' := hthl k v m (-c) t1 w'
  obtain ⟨K, ρ₁, f, hρ₁, hf, hfx, -⟩ := hLz k v m c (ϖ v) t1 (act μv w ∘ th) (w' ∘ th) hc0 hm (hϖ v) ht1 (T1.1 p1) (T1.2.1 p3) (T1.2.2.1 p2)
    (T1'.1 hWw') (T1'.2.1 (small_level_mono_of_norm_le hSw1' ht1le)) (T1'.2.2.1 hMw')
  obtain ⟨r1, r2, t2, ht2, ht2le, r3⟩ := pack hactl v (m + 1) c t₀ w (Finsupp.single (th 1)⁻¹ 1) ht0.1 hWw hSw1 hMw
  obtain ⟨s1, s2, t3, ht3, ht3le, s3⟩ := pack hactl v (m + 1) c t2 _ (μv.mapDomain transposeInverse₃) ht2 r1 r3 r2
  obtain ⟨u1, u2, t4, ht4, ht4le, u3⟩ := pack hactl v m (-c) t₀ w' (Finsupp.single (th 1)⁻¹ 1) ht0.1 hWw' hSw1' hMw'
  rw [← act_single] at s1 s2 s3 u1 u2 u3
  obtain ⟨t5, ht5, h53, h54⟩ : ∃ t5 : v.adicCompletion k, t5 ≠ 0 ∧ ‖t5‖ ≤ ‖t3‖ ∧ ‖t5‖ ≤ ‖t4‖ := by
    rcases le_total ‖t3‖ ‖t4‖ with h | h
    · exact ⟨t3, ht3, le_rfl, h⟩
    · exact ⟨t4, ht4, h, le_rfl⟩
  obtain ⟨K', ρ₂, f', hρ₂, hf', hfx', -⟩ := hLz k v m c (ϖ v) t5 (w3 μv w) (fun h => w' (h * (th 1)⁻¹)) hc0 hm (hϖ v) ht5 s1 (small_level_mono_of_norm_le s3 h53) s2
    u1 (small_level_mono_of_norm_le u3 h54) u2
  exact ⟨_, _, _, _, m, hPD.zr.1, hPD.zr.2, ⟨K, ρ₁, f, hρ₁, hf, hfx⟩, ⟨K', ρ₂, f', hρ₂, hf', hfx'⟩, hD,
    fun M T χ e ζ hM hTw hn => hev k v m c S a b r ϖ Φ₁ Ξ w w' κ₁ κ' t₀ μv V M T χ e ζ hPD hCut hM hTw hn⟩

theorem cmp (hz : ArchimedeanConverse.SatakeParameterCrudeBound) (hchi : ExistsInfinitelyManyUnitaryTwists) (hgjY : GodementJacquetEquationIsobaricSum) (he1 : St_e1) (hrt2 : SeriesRationalityNearZero) (hgl : St_gl) (hcore : St_core) (hpdiv : St_pdiv)
    {v : Pl k} {S : Finset (Pl k)} {a : Sys k} {D E : ℂ → ℤ} (hv : v ∈ S) (hP : HasLocalGammaFactorData v S a D) (hI : IsIsobaricWithPoleOrders v S a E) : ∀ z ≠ 0, D z = E z := by
  obtain ⟨Y, o', hY, hGs, hE'⟩ := hI
  obtain ⟨Γ, Γ', bR, bL, m, z1, z2, ⟨K, ρ₁, f, hρ₁, hf, hfx⟩, ⟨K', ρ₂, f', hρ₂, hf', hfx'⟩, ⟨n, P, Q, β, c₁, hP0, hQ0, hβ, hIdn, hD⟩, hev⟩ := hP (Bd_of_isobaric_Sat hz hY)
  obtain ⟨Pg, Qg, A, B, hPg, hQg, hdiv, hG⟩ := hgjY k v S Y a o' hv hY hGs
  obtain ⟨Z, hZinf, hZ⟩ := hchi k v S (m + ∑ i, (Y.f i).n) hv
  have hq := q_gt v
  have key : ∀ ζ ∈ Z, ∃ (T : Finset (Pl k)) (e : Pl k → ℂ) (E₁ E₂ E₃ op j j' : ℂ → ℂ) (σ : ℝ) (Zf : ℂ → ℂ) (cc bb : ℂ) (σ' : ℝ),
      EntireGlobalIntegrals v (S ∪ T) a e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ ∧ GJi v (S ∪ T) a e ζ Pg Qg A B Zf cc bb σ' ∧ ‖ζ‖ = 1 ∧ E₁ ≠ 0 ∧ E₂ ≠ 0 ∧ E₃ ≠ 0 := by
    intro ζ hζ
    obtain ⟨hn, χ, T, e, hTw⟩ := hZ ζ hζ
    obtain ⟨E₁, E₂, E₃, op, j, j', σ, hE⟩ := hev _ T χ e ζ (Nat.le_add_right _ _) hTw hn
    obtain ⟨Zf, cc, bb, σ', hJ⟩ := hG T _ χ e ζ hTw (fun i => le_trans (Finset.single_le_sum (f := fun i => (Y.f i).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_left _ _))
    have hζ0 : ζ ≠ 0 := by
      intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
    obtain ⟨n1, n2, n3⟩ := he1 k v _ _ e ζ _ _ _ _ E₁ E₂ E₃ op j j' σ Pg Qg A B Zf cc bb σ' hE hJ hQg hζ0 z1 z2
    exact ⟨T, e, E₁, E₂, E₃, op, j, j', σ, Zf, cc, bb, σ', hE, hJ, hn, n1, n2, n3⟩
  obtain ⟨ζ₀, hζ₀⟩ := hZinf.nonempty
  obtain ⟨T, e, E₁, E₂, E₃, op, j, j', σ, Zf, cc, bb, σ', hE, hJ, hn, n1, n2, n3⟩ := key ζ₀ hζ₀
  obtain ⟨PΓ, QΓ, ρ', hPΓ, hQΓ, hρ', hrel⟩ := hrt2 k v _ _ e ζ₀ _ _ _ _ E₁ E₂ E₃ op j j' σ Pg Qg A B Zf cc bb σ' K K' (min ρ₁ ρ₂) f f' hE hJ hn n1 n3 (lt_min hρ₁ hρ₂)
    (hf.mono (Metric.ball_subset_ball (min_le_left _ _))) (hf'.mono (Metric.ball_subset_ball (min_le_right _ _)))
    (fun x hx hxn => ⟨hfx x hx (lt_of_lt_of_le hxn (min_le_left _ _)), hfx' x hx (lt_of_lt_of_le hxn (min_le_right _ _))⟩)
  have hcore' := hcore (q v) Pg Qg PΓ QΓ A bR (fun s => B (1 - s)) (fun s => bL (1 - s)) Z hq hPg hQg hPΓ hQΓ hZinf
    (fun ζ hζ => (hZ ζ hζ).1) (by
      intro ζ hζ
      obtain ⟨T, e, E₁, E₂, E₃, op, j, j', σ, Zf, cc, bb, σ', hE, hJ, hn, n1, n2, n3⟩ := key ζ hζ
      obtain ⟨σ'', hGl⟩ := hgl k v _ _ e ζ _ _ _ _ E₁ E₂ E₃ op j j' σ Pg Qg A B Zf cc bb σ' PΓ QΓ ρ' hE hJ hn n1 n2 hρ' hrel
      exact ⟨σ'', _, hGl⟩)
  have hsq : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √(q v) := Real.sqrt_pos.mpr (by linarith)
    exact_mod_cast this.ne'
  obtain ⟨-, hdiv2⟩ := hpdiv n ((√(q v) : ℝ) : ℂ)⁻¹ _ P Q PΓ QΓ β c₁ ρ' (inv_ne_zero hsq) hP0 hQ0 hPΓ hQΓ hβ hρ'
    (fun x hx hxn => by
      have := hrel x hx hxn
      have e : (x * ((√(q v) : ℝ) : ℂ))⁻¹ = ((√(q v) : ℝ) : ℂ)⁻¹ / x := by
        rw [mul_inv, div_eq_mul_inv, mul_comm]
      rw [e] at this
      exact this) hIdn
  intro z hz
  have h1 := hcore' z⁻¹ (inv_ne_zero hz)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hPΓ hPg), Polynomial.rootMultiplicity_mul (mul_ne_zero hQΓ hQg)] at h1
  have h3 : ((PΓ.rootMultiplicity z⁻¹ : ℤ) + Pg.rootMultiplicity z⁻¹) = (QΓ.rootMultiplicity z⁻¹ : ℤ) + Qg.rootMultiplicity z⁻¹ := by exact_mod_cast h1
  rw [hD z hz, ← hdiv2 z hz, ← hE', hdiv z hz]
  linarith

open GeneralLinearForms.Proofs₂.ResidueCardinalityPowersFirst in
theorem rest (v : Pl k) (S : Finset (Pl k)) (f d e1 : Form k) (af ad : Sys k) (A B : ℕ) (z : Fin A → ℝ) (z' : Fin B → ℝ) (o_f o_d o_1 : ℂ → ℤ) (hParf : Par f S af) (hPard : Par d S ad)
    (he1 : ∀ u, Sat u e1.φ {1}) (hGf : HasRationalZetaIntegral v f o_f) (hGd : HasRationalZetaIntegral v d o_d) (hG1 : HasRationalZetaIntegral v e1 o_1) :
    ∃ y : Sys k, (∀ u, tn (ad + pw z) (af + pw z') u = ten (af u) (ad u) + y u) ∧
      IsIsobaricWithPoleOrders v S y fun t => ∑ j, o_f (t * (q v ^ z j : ℝ)) + ∑ i, o_d (t * (q v ^ z' i : ℝ)) + ∑ j, ∑ i, o_1 (t * (q v ^ (z j + z' i) : ℝ)) := by
  obtain ⟨Y, o'', h1, h2, h3⟩ := exists_isobaric_rationalZetaIntegral v S (Fin A ⊕ (Fin B ⊕ Fin A × Fin B))
    (Sum.elim (fun _ => f) (Sum.elim (fun _ => d) fun _ => e1))
    (Sum.elim z (Sum.elim z' fun p => z p.1 + z' p.2))
    (Sum.elim (fun _ => o_f) (Sum.elim (fun _ => o_d) fun _ => o_1))
    (Sum.elim (fun _ => af) (Sum.elim (fun _ => ad) fun _ _ => {1}))
    (fun p => by rcases p with j | i | p <;> simp [hGf, hGd, hG1])
    (fun p u hu => by
      rcases p with j | i | p
      · exact hParf u hu
      · exact hPard u hu
      · exact he1 u)
  refine ⟨_, fun u => ?_, Y, o'', h1, h2, fun t => ?_⟩
  · have hq0 := q_pos u
    show ten (ad u + pw z u) (af u + pw z' u) = _
    rw [tensorMultiset_add_left, tensorMultiset_add_right, tensorMultiset_add_right, multiset_tensor_comm (ad u) (af u), multiset_tensor_comm (ad u) (pw z' u), tensorMultiset_powerSystem, tensorMultiset_powerSystem, tensorMultiset_powerSystem]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    have e : ∑ j, (pw z' u : Multiset ℂ).map (fun w : ℂ => w * (q u ^ (-z j) : ℝ)) = ∑ x : Fin A, ∑ y : Fin B, ({1} : Multiset ℂ).map fun w : ℂ => w * (q u ^ (-(z x + z' y)) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [powerSystem_map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Multiset.map_singleton, one_mul]
      rw [neg_add, Real.rpow_add hq0, Complex.ofReal_mul, mul_comm]
    rw [e]
    abel
  · rw [h3]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    ring

end GeneralLinearForms.Proofs₂.LiftsWithoutProducts_mulS_c
