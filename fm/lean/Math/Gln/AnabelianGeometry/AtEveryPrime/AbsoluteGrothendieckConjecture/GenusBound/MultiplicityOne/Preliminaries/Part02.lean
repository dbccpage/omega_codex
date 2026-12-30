import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Preliminaries.Part02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AnyGenus.CuspClassStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main


namespace AbsoluteGrothendieck.W83.CuspMultiplicityOne
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules Multiplicative in
theorem cuspClassesMultiplicityOne_of_hypotheses_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) : CuspClassesMultiplicityOneAtEveryPrime p := by
  classical
  have htw := twistedConjugationAction_holds₆_atEveryPrime p h
  have hper := perfectnessStatement_holds₃_atEveryPrime p h
  intro X A c0 c t hat hI
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨N0, hN0, hcap⟩ := h.cap X A c0 c t hat hI
  refine ⟨N0, hN0, fun U hU hUN => ?_⟩
  obtain ⟨⟨y, hy⟩, hcap'⟩ := hcap _ hU hUN
  obtain ⟨Y, A', π, hc, hn3, -⟩ := hcap' y hy
  obtain ⟨M', z', hf', hl', hz', hdist⟩ := exists_algebraic_level_separating_atEveryPrime h hper Y A' (by omega)
  obtain ⟨act, cc, up, U', hP', hF', hB', hcz, hG⟩ := (((h.ex.2.2.2 Y).2.2 M').2.2.2.2 z').2
  obtain ⟨q, f, b, hV, hb, hb1, hb2, hf0, hfU, hfu⟩ := h.bas X Y A A' U c t y π hy hc M'.V (CU.capPreimageAtEveryPrime hc M'.V) M'.R M'.b
    M'.ex.1 (fun _ => Iff.rfl) M'.ex.2.1
  have hP := pair_capPreimage_atEveryPrime hc hP'
  obtain ⟨D, U1, hF, hGal⟩ := X.good _ _ hV _ 0 b Fin.elim0 ⟨le_rfl, hb, fun k => k.elim0, fun _ a a' => (a' a).elim⟩
    _ act _ hP hP.2.1
  obtain ⟨H1, T, n1, c', hS⟩ := h.o1 p hp _ _ act cc up hB'.1 _ _ U1 hGal
  have hB : Bare p M'.d M'.e (M'.R + (q + 1)) act cc up U1 T := ⟨hB'.1, act.G, H1, n1, c', hGal, hS⟩
  let M : ModAtEveryPrime X := ⟨CU.capPreimageAtEveryPrime hc M'.V, M'.d, M'.e, M'.R + (q + 1), b, fun v => M'.ab (π v), D, T,
    hV, hb, act, cc, up, U1, hP, hF, hB⟩
  obtain ⟨U0, hU0, halg⟩ := form_capPreimage_galois_equivariant_atEveryPrime hc z' hz'
  have hwc : ∀ j, ContinuousOn (fun v => form (z'.c j) (M.ab v)) M.V := fun j =>
    (continuous_form₂ _).comp_continuousOn (continuousOn_pi.mpr (CU.isHom_ab_apply₅_atEveryPrime M · |>.1))
  have hwa : ∀ j, ∀ v ∈ M.V, ∀ w ∈ M.V, form (z'.c j) (M.ab (v * w)) = form (z'.c j) (M.ab v) + form (z'.c j) (M.ab w) :=
    fun j v hv w hw => by rw [CU.ab_mul₃_atEveryPrime M hv hw, form_apply_add]
  let z : PtAtEveryPrime M := ⟨z'.c, fun j => CU.restrict_mem_weightOneHom₂_atEveryPrime A (w := fun v => form (z'.c j) (M.ab v))
    ⟨hwc j, hwa j, U0, hU0, fun u hu v hv => ⟨(halg u hu v hv).1, (halg u hu v hv).2 j⟩⟩, z'.c_ind, z'.G⟩
  have hconj : ∀ g ∈ U, g * y * g⁻¹ ∈ M.V ∧ M.ab (g * y * g⁻¹) = 0 := fun g hg => by
    obtain ⟨a1, a2⟩ := cap_map_eq_one_of_mem_cyc_conj_atEveryPrime hc hg (self_cyc _)
    exact ⟨⟨a1, a2 ▸ M'.V.one_mem⟩, by
      change M'.ab (π _) = 0
      rw [a2]; exact CU.ab_one_eq_zero hP'.2.2.1⟩
  have hyk : ∀ k, Cyc (f k * y * (f k)⁻¹) = Cyc (f k * t * X.x c * (f k * t)⁻¹) ⊓ U := fun k => by
    ext d
    have e1 : f k * t * X.x c * (f k * t)⁻¹ = f k * (t * X.x c * t⁻¹) * (f k)⁻¹ := by group
    rw [e1, Subgroup.mem_inf, cyc_conj_iff, cyc_conj_iff, hy, Subgroup.mem_inf,
      U.mul_mem_cancel_right (hfU k), U.mul_mem_cancel_left (U.inv_mem (hfU k))]
  choose e H hec he1 hH hHle hex huq hal using fun k => weightOne_cocycle_at_cusp_atEveryPrime h X c (f k * t) _ U M.V act.G (hyk k) hU
    (fun v hv => hv.1) (hconj _ (hfU k)).1 hV act.G_open hP.1 hP.2.1
  choose a ha using fun k j => hal k _ (hwc j) (hwa j) (by rw [(hconj _ (hfU k)).2]; simp [form])
    fun σ hσ v hv => by
      change form _ (M'.ab (π _)) = _
      rw [(CU.cap_map_action_atEveryPrime hc σ ⟨σ, hP'.1 hσ⟩ rfl hv.1).2]
      exact hG.2.2.2 ⟨σ, hP'.1 hσ⟩ hσ _ hv.2 j
  have hHo : IsOpen ((⨅ k, H k : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hH
  have hHk : ∀ k, ⨅ k, H k ≤ H k := fun k => iInf_le _ k
  have hHG : ⨅ k, H k ≤ act.G := (hHk 0).trans (hHle 0)
  have hch : ∀ k (σ : padicInertiaSubgroup p), ∃ g, ∀ hσ : σ ∈ ⨅ k, H k, g ∈ M.V ∧ X.ρ ⟨σ, hP.1 (hHG hσ)⟩ (f k * y * (f k)⁻¹) =
      g * e k (ofAdd (inertiaCyclotomicCharVal p σ)) * g⁻¹ := fun k σ => by
    by_cases hσ : σ ∈ ⨅ k, H k
    · obtain ⟨g, a1⟩ := hex k ⟨σ, hP.1 (hHG hσ)⟩ (hHk k hσ)
      exact ⟨g, fun _ => a1⟩
    · exact ⟨1, fun a1 => (hσ a1).elim⟩
  choose g hg using hch
  have hD : ∀ r, D (b r) = Pi.single r 1 := hF.2.1
  let Φ : Matrix (Fin M'.R) (Fin (M'.R + (q + 1))) (padicIntMvPowerSeries p M'.h) :=
    Matrix.of fun i j => if j = Fin.castAdd _ i then 1 else 0
  have hΦ : ∀ v, Φ.mulVec v = fun i => v (Fin.castAdd _ i) := fun v => funext fun i => by
    simp [Φ, Matrix.mulVec, dotProduct]
  have hβ : z'.β = beta p z'.G.io (fun j => z'.G.θ (Function.Embedding.refl _ j)) cc := funext fun a => by
    simp only [PtAtEveryPrime.β, beta, hcz]
    rfl
  have hadd := h.add hp M'.d M'.e (M'.R + (q + 1)) M'.R (q + 1) act cc up U1 T U' M'.T hB hB' _ Φ
    (fun k => Pi.single (Fin.natAdd M'.R k) 1) (fun k σ => M.ab (g k σ)) a hHo
    (fun σ hσ v => by
      rw [hΦ, hΦ]
      exact funext fun i => isFoxDerivationMatrix_cap_atEveryPrime hc hP' hF' hb hb1 (fun k => by
        rw [hb2]; exact (cap_map_eq_one_of_mem_cyc_conj_atEveryPrime hc (hfU k) (self_cyc _)).2) hF σ (hHG hσ) v i)
    (fun v => ⟨Fin.append v 0, by rw [hΦ]; exact funext fun i => Fin.append_left _ _ i⟩)
    (by
      have := (Pi.basisFun (padicIntMvPowerSeries p M'.h) (Fin (M'.R + (q + 1)))).linearIndependent.comp _
        (Fin.natAdd_injective (q + 1) M'.R)
      have e : (Pi.basisFun (padicIntMvPowerSeries p M'.h) (Fin (M'.R + (q + 1)))) ∘ Fin.natAdd M'.R =
          fun k : Fin (q + 1) => Pi.single (Fin.natAdd M'.R k) 1 := funext fun k => by simp
      rw [e] at this
      exact this)
    (fun v => by
      rw [hΦ]
      constructor
      · intro h0
        rw [← Finset.univ_sum_single v, Fin.sum_univ_add]
        refine add_mem (sum_mem fun i _ => ?_) (sum_mem fun k _ => ?_)
        · rw [congrFun h0 i]; simp
        · have : (Pi.single (Fin.natAdd M'.R k) (v (Fin.natAdd M'.R k)) : Fin (M'.R + (q + 1)) → padicIntMvPowerSeries p M'.h) =
              v (Fin.natAdd M'.R k) • Pi.single (Fin.natAdd M'.R k) 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
          rw [this]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      · intro h0
        funext i
        refine Submodule.span_induction (p := fun w _ => w (Fin.castAdd _ i) = 0) ?_ rfl
          (fun _ _ _ _ a1 a2 => by rw [Pi.add_apply, a1, a2, add_zero])
          (fun _ _ _ a1 => by rw [Pi.smul_apply, a1, smul_zero]) h0
        rintro _ ⟨k, rfl⟩
        exact Pi.single_eq_of_ne (fun h => by
          have := congrArg Fin.val h
          simp at this
          omega) _)
    (fun k σ hσ => ⟨by
      have h1 := hF.2.2.2.2 ⟨σ, hP.1 (hHG hσ)⟩ (hHG hσ) _ (hconj _ (hfU k)).1
      have h2 := CU.foxDerivative_conj_padicPow hV hP.2.2.1 hF.1 hF.2.2.2.1 (e k) (hec k) (he1 k ▸ (hconj _ (hfU k)).1)
        (he1 k ▸ (hconj _ (hfU k)).2) (inertiaCyclotomicCharVal p σ) (hg k σ hσ).1
      rw [(hg k σ hσ).2, h2, he1, ← hb2, hD] at h1
      exact h1.symm, fun j => by
      rw [hcz]
      exact ha k j ⟨σ, _⟩ (hHk k hσ) _ (hg k σ hσ).1 (hg k σ hσ).2⟩)
    _ z'.G (Function.Embedding.refl _) z'.β hβ
  have hdis : ∀ k i, Eqv z'.β (∑ j, z'.G.θ j * z'.G.io (a k j)) (∑ j, z'.G.θ j * z'.G.io (a i j)) → k = i := by
    rintro k i ⟨b0, hb0⟩
    have h1 : ∀ j, a i j = a k j + form (z'.c j) b0 := fun j => by
      have h2 := Fintype.linearIndependent_iff.1 (algebraicIndependent_theta_over_constants (k := ℂ_[p]) z'.G fun s =>
        (z'.G.memIffMemRangeEmbedding _).mpr ⟨s, rfl⟩).linearIndependent (fun j => a i j - (a k j + form (z'.c j) b0)) (by
          rw [← sub_eq_zero, PtAtEveryPrime.β, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at hb0
          refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hb0
          change z'.G.io _ * _ = _
          rw [map_sub, map_add]
          ring) j
      exact sub_eq_zero.mp h2
    have hfU' : f k * (f i)⁻¹ ∈ U := U.mul_mem (hfU k) (U.inv_mem (hfU i))
    have hki : f k * y * (f k)⁻¹ = f k * (f i)⁻¹ * (f i * y * (f i)⁻¹) * (f k * (f i)⁻¹)⁻¹ := by group
    have h3 : π (f k * (f i)⁻¹) ∈ M'.V := by
      by_contra h4
      obtain ⟨M0, k0, W, -, -, a3, a4, a5, a6⟩ := hdist _ h4
      refine a6 (mem_of_twisted_coboundaries_atEveryPrime h htw z' hf' a3 a4 a5 (H := ⨅ k, H k)
        ⟨hHo, hHG.trans hG.2.1, fun σ hσ => hG.2.2.1 σ (hHG hσ), fun u hu => hG.2.2.2 u (hHG hu)⟩
        (a i) (a k) b0 h1 fun σ hσ => ?_)
      obtain ⟨b1, b2⟩ := hg i σ hσ
      obtain ⟨b3, b4⟩ := hg k σ hσ
      refine ⟨_, b1.2, _, b3.2, ?_, fun j => ⟨ha i j ⟨σ, _⟩ (hHk i hσ) _ b1 b2, ha k j ⟨σ, _⟩ (hHk k hσ) _ b3 b4⟩⟩
      obtain ⟨e', c1, c2, c3, c4, -⟩ := exists_conjugators_cyclotomic_power_atEveryPrime h X c (f k * t) _ U (hyk k) hU
      have c5 := CuspGroups₂.padicInt_hom_ext_one p (e k) e' (hec k) c1 ((he1 k).trans c2.symm)
      have c6 := CuspGroups₂.padicInt_hom_ext_one p (e k) ((MulAut.conj (f k * (f i)⁻¹)).toMonoidHom.comp (e i)) (hec k)
        ((continuous_const.mul (hec i)).mul continuous_const) (by
          change _ = f k * (f i)⁻¹ * e i (ofAdd 1) * (f k * (f i)⁻¹)⁻¹
          rw [he1, he1, hki]) (ofAdd (inertiaCyclotomicCharVal p σ))
      change _ = f k * (f i)⁻¹ * e i _ * (f k * (f i)⁻¹)⁻¹ at c6
      obtain ⟨d1, d2⟩ := CU.cap_map_action_atEveryPrime hc ⟨σ, hP.1 (hHG hσ)⟩ σ rfl hfU'
      rw [hki, map_mul, map_mul _ _ (f i * y * (f i)⁻¹), map_inv, b2] at b4
      generalize X.ρ ⟨σ, hP.1 (hHG hσ)⟩ (f k * (f i)⁻¹) = s at b4 d1 d2
      clear hki h4 a5 a6
      generalize f k * (f i)⁻¹ = γ at *
      have hd : (g k σ)⁻¹ * s * g i σ * γ⁻¹ ∈ U :=
        U.mul_mem (U.mul_mem (U.mul_mem (U.inv_mem b3.1) d1) b1.1) (U.inv_mem hfU')
      have c7 := c3 σ ((g k σ)⁻¹ * s * g i σ * γ⁻¹) (by
        have c8 : (g k σ)⁻¹ * s * g i σ * γ⁻¹ * e' (ofAdd (inertiaCyclotomicCharVal p σ)) * ((g k σ)⁻¹ * s * g i σ * γ⁻¹)⁻¹ =
            (g k σ)⁻¹ * (s * (g i σ * e i (ofAdd (inertiaCyclotomicCharVal p σ)) * (g i σ)⁻¹) * s⁻¹) * g k σ := by
          rw [← c5, c6]
          group
        rw [c8, b4, c5]
        simpa [mul_assoc] using c4 _)
      have c9 := (cap_map_eq_one_of_mem_cyc_conj_atEveryPrime hc (hfU k) ((hyk k).symm ▸ Subgroup.mem_inf.mpr ⟨c7, hd⟩)).2
      have c10 : s * g i σ = g k σ * ((g k σ)⁻¹ * s * g i σ * γ⁻¹) * γ := by group
      rw [← d2, ← hc.2.2.2.1 _ d1 _ b1.1, c10, hc.2.2.2.1 _ (U.mul_mem b3.1 hd) _ hfU', hc.2.2.2.1 _ b3.1 _ hd, c9,
        mul_one]
    exact (hfu (f k) (hfU k)).unique (by rw [mul_inv_cancel]; exact one_mem _) ⟨hfU', h3⟩
  have hm : ∀ x : z'.G.CC, z.m x = z'.m x +
      (Finset.univ.filter fun i => Eqv z'.β (∑ j, z'.G.θ j * z'.G.io (a i j)) x).card := fun x => by
    have e1 := ((h.cl X M z).2.2.2.2.2.2.1 x).2.2.1
    have e2 := ((h.cl Y M' z').2.2.2.2.2.2.1 x).2.2.1
    have e3 : z.m x + _ = (z'.m x + _) + _ := e1.symm.trans ((hadd x).trans (congrArg (· + _) e2))
    have e4 : (if Eqv z.β 0 x then 1 else 0 : ℕ) = if Eqv z'.β 0 x then 1 else 0 := rfl
    rw [e4] at e3
    simp only [Function.Embedding.refl_apply] at e3
    omega
  have hy1 : f 0 * y * (f 0)⁻¹ = y := by rw [hf0]; group
  refine ⟨y, M, z, q, f, a, ⨅ k, H k, fun v hv => hv.1, hy1 ▸ (hconj _ (hfU 0)).1, hy, ⟨U0, hU0, halg⟩, hconj,
    fun w hw h0 v hv hab => ?_, hf0, hfU, hfu, hHo, fun i => ⟨?_, fun σ hσ v hv h1 j => ?_⟩, hdis, fun x hx h0 => ?_⟩
  · obtain ⟨w', a1, a2⟩ := exists_weightOne_descent_to_cap_atEveryPrime hc w hw h0
    obtain ⟨U2, b1, b2⟩ := hz'
    obtain ⟨c1, c2, U3, c3, c4⟩ := a1
    rw [a2 v hv.1]
    exact (hf' ⟨π v, hv.2⟩).mp hab _ (CU.restrict_mem_weightOneHom₂_atEveryPrime A' (w := w') ⟨c1.mono fun _ _ => trivial,
      fun a _ b _ => c2 a trivial b trivial, U2 ⊓ U3, b1.inter c3,
      fun u hu a ha => ⟨(b2 u hu.1 a ha).1, (c4 u hu.2 a trivial).2⟩⟩)
  · refine (hm (∑ j, z'.G.θ j * z'.G.io (a i j))).trans ?_
    rw [multiplicity_gaussField_combination_eq_zero_atEveryPrime h z' hl', zero_add, Finset.card_eq_one]
    exact ⟨i, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by
      simp [PtAtEveryPrime.β, form]⟩, fun k hk => hdis k i (Finset.mem_filter.mp hk).2⟩⟩
  · obtain ⟨s, b1, b2⟩ := hex i σ (hHk i hσ)
    have b3 := huq i σ s v (hHk i hσ) b1 hv b2 h1
    have b4 : M.ab (v * s) = 0 := by
      change M'.ab (π _) = 0
      rw [(cap_map_eq_one_of_mem_cyc_conj_atEveryPrime hc (hfU i) b3).2]
      exact CU.ab_one_eq_zero hP'.2.2.1
    have b5 := hwa j v hv s b1
    have b6 := ha i j σ (hHk i hσ) s b1 b2
    have b7 : form (z'.c j) (0 : M.B) = 0 := by simp [form]
    rw [b4, b7] at b5
    change form (z'.c j) (M.ab v) = _
    linear_combination -b5 - b6

  · have h1 : z'.m x = 0 := by
      by_contra h2
      exact hl' x (Nat.pos_of_ne_zero h2) h0
    have h2 : 0 < z.m x := hx
    rw [hm, h1, zero_add, Finset.card_pos] at h2
    obtain ⟨i, hi⟩ := h2
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

end

end AbsoluteGrothendieck.W83.CuspMultiplicityOne
