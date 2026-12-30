import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Zeros

open NumberField Filter RamanujanSelberg Complex Matrix Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Link.G GeneralLinearForms.Main.Top
variable {K : Type} [Field K] [NumberField K] {γ : Sys K} {l : Multiset ℂ} {T : Multiset ℝ}

theorem shifted {S : Finset (Pl K)} {u : ℝ} (W : Whole γ l T) (h : ∀ v ∉ S, lr γ v = {qs v (-(u * I))}) : T = {u} := by
  obtain ⟨μ, N, -, Λ, -, -, h4, h6, -, -, w⟩ := whole_at W
  obtain ⟨o, -, hs, -⟩ := s_GammaMultiplicativity_St_triv K
  obtain ⟨H, u', m, dH, pf, eu, -, -⟩ := std (f := o) (S := S) (a := SatakeSystemBackground.one) fun v _ => hs v
  obtain ⟨rfl, rfl⟩ := pf.2.1.2 fun v _ => by simp [SatakeSystemBackground.one]
  have dH' : Differentiable ℂ fun s => H (s - u * I) := by fun_prop
  refine (poles_on_re_eq_one_unique (h6.mul (loc_diff S (lr γ) μ)).differentiableOn (((pow_diff h4).mul (differentiable_imaginaryAxisPolynomial T)).mul dH').differentiableOn (fun s hs => (w S).1 s (by linarith))
    (fun s hs => mul_ne_zero (mul_ne_zero (pow_ne h4 _) (imaginaryAxisPolynomial_ne_zero T (by linarith))) (pf.2.2 _ (by simp [hs]))) _ _ fun s hs => ?_).symm
  have p : HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (lr γ v) (qs v.1 s))⁻¹) (H (s - u * I) / G.pol {u} s) := by
    convert eu (s - u * I) (by simpa using hs) using 2 with v
    · simp [h _ v.2, SatakeSystemBackground.one, eulerFactorPolynomial, sub_eq_add_neg s, residueCardPow_add₃, mul_comm]
    · simp [G.pol]; ring
  simp only [Pi.mul_apply]
  rw [(w S).2 s _ (by linarith) p, mul_assoc, div_mul_cancel₀ _ (pol_ne _ (by linarith))]; ring

theorem polesSums (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : PolesOfSums K := fun Y γ l T hY W u => by
  have api := (analytic t).systems K
  have f := eventually_cofinite.1 hY.2
  have : ∀ v, ∃ b : Fin Y.r → Multiset ℂ, v ∉ f.toFinset → (∀ i, Sat v (Y.f i).φ (b i)) ∧ γ v = ∑ i, b i := fun v => by
    by_cases s : Y.HasIsobaricSatakeParameters v (γ v)
    · exact ((LocalInverseRoots.sat_iff hY.1).1 s).imp fun b e _ => e
    · exact ⟨0, fun n => absurd (f.mem_toFinset.2 s) n⟩
  choose b hb using this
  have ev := f.toFinset.eventually_cofinite_notMem
  choose L T' _ _ w sat po _ using fun i => ((analytic t).riemann K).2.2.1 (Y.f i) f.toFinset (b · i) fun v hv => (hb v hv).1 i
  have s := Link.Y.Whole.sum api Finset.univ (fun i => (api.sat ⟨1, fun _ => Y.f i, 0⟩ (b · i) ⟨fun _ => rfl, ev.mono fun v hv => ⟨fun _ => b v i, fun _ => (hb v hv).1 i, by simp⟩⟩).1) w
  rw [Whole, ← api.congr γ _ (ev.mono fun v hv => by rw [(hb v hv).2, Finset.sum_apply])] at s
  rw [poles_unique W s, Multiset.count_sum', Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [shifted (S := (eventually_cofinite.1 h).toFinset) (u := u) (w i) fun v hv => (sat i v).2 _ (by simpa using hv), Multiset.count_singleton_self]
  · obtain e | ⟨u', e, -, k⟩ := po i <;> rw [e]
    · rfl
    · exact Multiset.count_eq_zero.2 fun x => h (ev.mono fun v hv => by rw [Multiset.mem_singleton.1 x, ← k v hv]; exact (hb v hv).1 i)

theorem det_eul {d : ℕ} (U : UnitaryMatrixGroup₂ d) (x : ℂ) : (1 - x • U.val).det = eulerFactorPolynomial U.val.charpoly.roots x := by
  obtain ⟨V, l, v1, v2, e⟩ := uni_diag U
  have : 1 - x • (V * diagonal l * Vᴴ) = V * diagonal (fun i => 1 - l i * x) * Vᴴ := by
    rw [← diagonal_sub, diagonal_one, mul_sub, sub_mul, mul_one, v2, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    congr 4; funext i; exact mul_comm _ _
  rw [e, roots_conj v1, this, det_mul_comm, ← mul_assoc, v1, one_mul, det_diagonal, eulerFactorPolynomial, Multiset.map_map]
  rfl

theorem order_one {n : ℕ} {S : Finset (Pl K)} {f : ℂ → ℂ} (W : Whole γ l (Multiset.replicate n 0)) (hf : Meromorphic f)
    (p : ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (lr γ v) (qs v.1 s))⁻¹) (f s)) : meromorphicOrderAt f 1 = (-n : ℤ) := by
  obtain ⟨μ, N, -, Λ, -, -, h4, h6, -, -, w⟩ := whole_at W
  have n0 : ∀ s : ℂ, 0 < s.re → (N : ℂ) ^ (s / 2) * imaginaryAxisPolynomial (Multiset.replicate n 0) s ≠ 0 := fun s hs => mul_ne_zero (pow_ne h4 _) (imaginaryAxisPolynomial_ne_zero _ hs.ne')
  have a := ((h6.mul (loc_diff S (lr γ) μ)).analyticAt 1).div (((pow_diff h4).mul (differentiable_imaginaryAxisPolynomial _)).analyticAt 1) (n0 1 (by simp))
  have m : MeromorphicAt (fun s : ℂ => (s - 1) ^ (-n : ℤ)) 1 := ((MeromorphicAt.id 1).sub (.const 1 1)).zpow _
  refine (meromorphicOrderAt_eq_int_iff (hf 1)).2 ⟨_, a, div_ne_zero ((w S).1 1 (by norm_num)) (n0 1 (by simp)),
    ((hf 1).frequently_eq_iff_eventuallyEq (m.smul a.meromorphicAt)).1 ?_⟩
  have : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ continuous_ofReal.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun x (hx : 1 < x) e => hx.ne' (ofReal_eq_one.1 e))
  refine this.frequently ((eventually_mem_nhdsWithin (s := Set.Ioi 1)).mono fun x (hx : 1 < x) => ?_).frequently
  have n1 := n0 x (one_pos.trans hx)
  have n2 : ((x : ℂ) - 1) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 fun e => hx.ne' (ofReal_eq_one.1 e))
  show f x = ((x : ℂ) - 1) ^ (-n : ℤ) * (Λ x * loc S (lr γ) μ x / ((N : ℂ) ^ ((x : ℂ) / 2) * imaginaryAxisPolynomial (Multiset.replicate n 0) x))
  rw [(w S).2 x _ hx (p x hx), show G.pol (Multiset.replicate n 0) x = (x - 1) ^ n by simp [G.pol], _root_.zpow_neg, zpow_natCast, ← mul_assoc ((N : ℂ) ^ _), mul_assoc _ _ (f x),
    mul_div_cancel_left₀ _ n1, inv_mul_cancel_left₀ n2]

open ModelCorollaries.Statement in
theorem polesArtin (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : PolesOfArtin K := fun N _ _ _ _ d r γ l T fit W => by
  obtain ⟨⟨-, -, an, R, A, par⟩, con⟩ := all_number_fields_of_transfers t
  obtain ⟨Y, -, -, ⟨un, -⟩, -, s, -⟩ := par.strongArtin K N d r
  have hY : Has Y γ := ⟨un, fit.mono fun v => (s v _).2⟩
  have F := s_fr K N
  choose Q hQ using F.onto
  choose σ hσ using fun v => F.ex (Q v)
  simp only [hQ] at hσ
  have z : T = Multiset.replicate T.card 0 := Multiset.eq_replicate_card.2 fun u hu => by
    have := Multiset.count_pos.2 hu
    rw [polesSums t K Y γ l T hY W] at this
    obtain ⟨i, hi⟩ := Finset.card_pos.1 this
    have c : 0 < Nat.card Gal(N/K) := Nat.card_pos
    have e : ∀ᶠ v : Pl K in cofinite, qs v ((-(Nat.card Gal(N/K) * u) : ℝ) * I) = 1 := by
      filter_upwards [(Finset.mem_filter.1 hi).2, hY.2, fit] with v h1 h2 h3
      obtain ⟨b, hb, e⟩ := (LocalInverseRoots.sat_iff un).1 h2
      rw [← (ArtinRepresentations₂.pow_eq_one_iff (r (σ v)) c).1 (by rw [← map_pow, pow_card_eq_one', map_one]) (qs v (-(u * I))) (by
        rw [(h3 _ (hQ v) _).2 (hσ v), e]
        exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, by simp [satake_uniqueness K _ v _ _ (hb i) h1]⟩), qs, qs, ← cpow_nat_mul]
      congr 1; push_cast; ring
    simpa [c.ne'] using (numberFieldPlaces_residueCard_holds K).2.2 (eventually_cofinite.1 e).toFinset (-(Nat.card Gal(N/K) * u)) fun v hv => not_not.1 (mt (eventually_cofinite.1 e).mem_toFinset.2 hv)
  have key : T.card = Set.finrank ℂ {x | ∀ σ, (r σ).val *ᵥ x = x} := by
    obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := FiniteCoverTheory.Main.setting.world
    obtain ⟨Z, C, a⟩ := FiniteCoverTheory.Main.setting.closure Θ
    obtain ⟨⟨Λ⟩, g⟩ := (con.claims K).4 L Θ Z C h a
    obtain ⟨⟨φ, p⟩, g⟩ := (g Λ).2.2 0 Fin.elim0 N
    let ρ : LGroup (E := K) Fin.elim0 N →ₜ* GL (Fin d) ℂ := .comp ⟨Unitary.toUnits.comp r, continuous_of_discreteTopology⟩ (.snd ..)
    obtain ⟨f, ⟨h1, h2, -, -⟩, o⟩ := ((g φ p).2.1 d ρ (eventually_cofinite.1 fit).toFinset (fun v => (1, σ v)) (fun i => i.elim0) fun v _ =>
      ⟨fun i => i.elim0, (Q v).asIdeal, (Q v).isPrime, ⟨(congrArg (·.asIdeal) (hQ v)).symm⟩, hσ v⟩).1
    have top := eq_top ((MonoidHom.snd ..).comp φ.toMonoidHom).range (p.2.mono fun v ⟨⟨u, hu⟩, k⟩ => ⟨_, ⟨u, rfl⟩, (k u hu).2⟩)
    rw [order_one (S := (eventually_cofinite.1 fit).toFinset) (z ▸ W) h2 fun x hx => by
      convert h1 x hx using 3 with v
      have fv : Fits r v (γ v) := by simpa using v.2
      rw [(an.systems K).sat Y γ hY |>.2 _ _ ((s _ _).2 fv), ← (fv _ (hQ v) _).2 (hσ v), ← det_eul, qs, q, ofReal_natCast]
      rfl] at o
    refine (show T.card = fixed fun u => (ρ (φ u)).val by simpa using o).trans (congrArg (Set.finrank ℂ) (Set.ext fun x : Fin d → ℂ => ⟨fun h σ => ?_, fun h u => h _⟩))
    obtain ⟨u, rfl⟩ := MonoidHom.range_eq_top.1 top σ
    exact h u
  refine ⟨key ▸ z, fun irr n => Multiset.card_eq_zero.1 (key.trans ?_)⟩
  let V : Submodule ℂ (Fin d → ℂ) := ⨅ σ, LinearMap.eqLocus (r σ).val.mulVecLin LinearMap.id
  have hV : ∀ x, x ∈ V ↔ ∀ σ, (r σ).val *ᵥ x = x := fun x => by simp [V]
  obtain e | e := irr V fun g x hx => by rwa [show (Unitary.toUnits (r g)).val *ᵥ x = x from (hV x).1 hx g]
  · rw [show {x | ∀ σ, (r σ).val *ᵥ x = x} = V from Set.ext fun x => (hV x).symm, Set.finrank, Submodule.span_eq, e, finrank_bot]
  · exact absurd (MonoidHom.ext fun g => Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using (hV x).1 (e ▸ Submodule.mem_top) g))) n

end GeneralLinearForms.MainTheorems₃.MaassForms₂
