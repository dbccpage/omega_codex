import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Main

open NumberField Filter RamanujanSelberg Matrix Topology
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Fields
open GeneralLinearForms.MainTheorems₃ GeneralLinearForms.MainTheorems₃.MaassForms₂ GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top
variable {K : Type} [Field K] [NumberField K]

open Complex GeneralLinearForms.Link.G ModelCorollaries.Statement in
theorem polesArtinAt {R : Family} {A : ArchFamily} (api : LocalRootRules K) (sa : StrongArtin R A K) (ps : PolesOfSums K) (cl : Claims K) : PolesOfArtin K := fun N _ _ _ _ d r γ l T fit W => by
  obtain ⟨Y, -, -, ⟨un, -⟩, -, s, -⟩ := sa N d r
  have hY : Has Y γ := ⟨un, fit.mono fun v => (s v _).2⟩
  have F := s_fr K N
  choose Q hQ using F.onto
  choose σ hσ using fun v => F.ex (Q v)
  simp only [hQ] at hσ
  have z : T = Multiset.replicate T.card 0 := Multiset.eq_replicate_card.2 fun u hu => by
    have := Multiset.count_pos.2 hu
    rw [ps Y γ l T hY W] at this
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
    obtain ⟨⟨Λ⟩, g⟩ := cl.4 L Θ Z C h a
    obtain ⟨⟨φ, p⟩, g⟩ := (g Λ).2.2 0 Fin.elim0 N
    let ρ : LGroup (E := K) Fin.elim0 N →ₜ* GL (Fin d) ℂ := .comp ⟨Unitary.toUnits.comp r, continuous_of_discreteTopology⟩ (.snd ..)
    obtain ⟨f, ⟨h1, h2, -, -⟩, o⟩ := ((g φ p).2.1 d ρ (eventually_cofinite.1 fit).toFinset (fun v => (1, σ v)) (fun i => i.elim0) fun v _ =>
      ⟨fun i => i.elim0, (Q v).asIdeal, (Q v).isPrime, ⟨(congrArg (·.asIdeal) (hQ v)).symm⟩, hσ v⟩).1
    have top := eq_top ((MonoidHom.snd ..).comp φ.toMonoidHom).range (p.2.mono fun v ⟨⟨u, hu⟩, k⟩ => ⟨_, ⟨u, rfl⟩, (k u hu).2⟩)
    rw [order_one (S := (eventually_cofinite.1 fit).toFinset) (z ▸ W) h2 fun x hx => by
      convert h1 x hx using 3 with v
      have fv : Fits r v (γ v) := by simpa using v.2
      rw [api.sat Y γ hY |>.2 _ _ ((s _ _).2 fv), ← (fv _ (hQ v) _).2 (hσ v), ← det_eul, qs, q, ofReal_natCast]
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

open IsDedekindDomain Polynomial in
theorem rootsArtinAt {R : Family} {A : ArchFamily} (api : LocalRootRules K) (sa : StrongArtin R A K) : RootsOfArtin K := fun d r a fin ha v c hc => by
  obtain ⟨E, _, _, r₀, P, -, hr, fit⟩ := factor' r fin 0
  obtain ⟨Y, γ, T, hY, -, s, fa, -⟩ := sa E d r₀
  have w := api.sat Y γ hY
  rw [← api.congr γ a ((hY.2.and (ha.and fit)).mono fun u k => (w.2 u _ k.1).symm.trans (w.2 u _ ((s u _).2 (k.2.2 _ k.2.1))))] at hc
  have c0 : c ≠ 0 := by
    obtain ⟨_, _, -, -, po⟩ := api.ex γ w.1 v
    rintro rfl
    simpa [hc] using po 0
  have F := s_fr K E
  have inv : OnInvariants r v c := fun 𝔓 _ hv σ hσ => by
    have e : (𝔓.under (𝓞 E)).under (𝓞 K) = v.asIdeal := by rw [Ideal.under_under, ← hv.over]
    let Q : Pl E := ⟨𝔓.under (𝓞 E), inferInstance, fun h0 => v.ne_bot (by rw [← e, h0, Ideal.under_bot])⟩
    have hQ : Q.under (𝓞 K) = v := HeightOneSpectrum.ext e
    have fr := down E (Q := Q) rfl hσ
    have n0 : 0 < Ideal.absNorm v.asIdeal := by have := cross_two v; omega
    have one : IsFr Q 1 (1 : Gal(E/K)) := fun x => by simp
    let J : Subgroup Gal(E/K) := ⟨⟨⟨{τ | IsFr Q 1 τ}, F.mul Q 1 1 _ _ one_pos⟩, one⟩, fun h => by simpa using F.div Q 1 _ _ one h⟩
    generalize hg : AlgEquiv.restrictNormalHom E σ = g at fr
    obtain ⟨x, x0, h1, h2⟩ := eigen_inv ((unitaryGroup (Fin d) ℂ).subtype.comp r₀) J g (fun τ hτ => by
      have p := F.pow Q _ g (orderOf g - 1) n0 fr
      rw [show g ^ (orderOf g - 1) = g⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one])] at p
      have := F.div Q _ _ _ (F.mul Q _ 1 _ τ (pow_pos n0 _) p hτ) (by rwa [mul_one])
      rwa [inv_inv] at this) (β := lr γ v) (fun j => by
      have p := F.pow Q _ g (j + 1) n0 fr
      have := fa Q (j + 1) (Finset.univ.map ⟨fun τ : J => τ * g ^ (j + 1), fun _ _ h => Subtype.ext (mul_right_cancel h)⟩) j.succ_pos fun x => by
        rw [hQ, Finset.mem_map]
        exact ⟨fun ⟨τ, _, h⟩ => h ▸ one_mul (placeAbsNorm₂ v ^ (j + 1)) ▸ F.mul Q 1 _ _ _ one_pos τ.2 p, fun h => ⟨⟨_, F.div Q _ _ _ h p⟩, Finset.mem_univ _, inv_mul_cancel_right _ _⟩⟩
      rwa [hQ, Finset.card_map, Finset.sum_map] at this) hc c0
    have k : ∀ τ, (r τ).val *ᵥ (P⁻¹.val *ᵥ x) = P⁻¹.val *ᵥ ((r₀ (AlgEquiv.restrictNormalHom E τ)).val *ᵥ x) := fun τ => by
      rw [hr, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, mul_assoc, inv_mul_cancel_left]
    refine ⟨P⁻¹.val *ᵥ x, fun z => x0 ?_, fun τ hτ => ?_, ?_⟩
    · rw [← one_mulVec x, ← P.mul_inv, ← mulVec_mulVec, z, mulVec_zero]
    · rw [k]; exact congrArg _ (h1 _ (down E (Q := Q) rfl (by simpa using hτ)))
    · rw [k, hg, ← mulVec_smul]; exact congrArg _ h2
  refine ⟨?_, inv⟩
  obtain ⟨⟨𝔓, p, o⟩, ex⟩ := s_abs K v
  obtain ⟨σ, hσ⟩ := ex 𝔓 p o
  obtain ⟨x, x0, -, h⟩ := inv 𝔓 p o σ hσ
  obtain ⟨m, hm, e⟩ := ArtinRepresentations₂.exists_pow r.toMonoidHom fin
  have pw : ∀ j : ℕ, (r σ ^ j).val *ᵥ x = c ^ j • x := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Units.val_mul, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, smul_left_injective ℂ x0 ?_⟩
  show c ^ m • x = (1 : ℂ) • x
  rw [← pw, show r σ ^ m = 1 from e σ]
  simp

end GeneralLinearForms.Fields
