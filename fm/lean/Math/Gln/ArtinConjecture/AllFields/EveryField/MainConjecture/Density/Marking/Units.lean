import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.PadicFamilies.Soluble.Obstruction.LocalHomomorphisms
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Marking.Linear
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Marking.Stage
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.KummerCocycles
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime]

theorem p_mem_max {B : Type} [CommRing B] [IsCNL B] [PComplete p B] : (p : B) ∈ maximalIdeal B := by
  by_contra h
  have hu : IsUnit (p : B) := (IsLocalRing.mem_maximalIdeal _).not.1 h |> not_not.1
  have htop : Ideal.span {(p : B)} = ⊤ := Ideal.span_singleton_eq_top.2 hu
  have := (PComplete.out (p := p) (A := B)).toIsHausdorff
  rw [htop] at this
  have h1 : (1 : B) = 0 := this.haus 1 fun n => SModEq.sub_mem.2 (by simp [Ideal.top_pow])
  exact one_ne_zero h1

theorem pow_p_sub_one {B : Type} [CommRing B] [IsCNL B] [PComplete p B] {y : B} {i : ℕ}
    (h : y - 1 ∈ maximalIdeal B ^ (i + 1)) : y ^ p - 1 ∈ maximalIdeal B ^ (i + 2) := by
  have h1 : y - 1 ∈ maximalIdeal B := Ideal.pow_le_self (Nat.succ_ne_zero i) h
  have hs : (∑ j ∈ Finset.range p, y ^ j) ∈ maximalIdeal B := by
    have e : (∑ j ∈ Finset.range p, y ^ j) = (p : B) + ∑ j ∈ Finset.range p, (y ^ j - 1) := by
      simp [Finset.sum_sub_distrib]
    rw [e]
    refine add_mem p_mem_max (Submodule.sum_mem _ fun j _ => ?_)
    have := geom_sum_mul y j
    rw [← this]
    exact Ideal.mul_mem_left _ _ h1
  have := Ideal.mul_mem_mul hs h
  rw [← pow_succ', geom_sum_mul] at this
  exact this

theorem pow_prime_pow_sub_one_mem_maximalIdeal_pow {B : Type} [CommRing B] [IsCNL B] [PComplete p B] {y : B}
    (h : y - 1 ∈ maximalIdeal B) (e : ℕ) : y ^ p ^ e - 1 ∈ maximalIdeal B ^ (e + 1) := by
  induction e with
  | zero => simpa using h
  | succ e ih => rw [pow_succ p e, pow_mul]; exact pow_p_sub_one ih

theorem finOrder_mult {a : Multiplicative ℤ_[p]} (h : IsOfFinOrder a) : a = 1 := by
  obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
  have : (n : ℤ_[p]) * a.toAdd = 0 := by
    have := congrArg Multiplicative.toAdd e
    simpa [toAdd_pow, nsmul_eq_mul] using this
  have hn' : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have := (mul_eq_zero.1 this).resolve_left hn'
  exact toAdd_eq_zero.1 this

open ArtinAllFields.Gal in
theorem units_core {E : ImagQuad p} {F : ArtinAllFields.Fld E} (hF : F.F1) (v : F.Prime) (hv : Wild v) {k : Subgroup (𝔾 p)}
    (hk : v.place.D ⊓ k = v.place.D ⊓ F.G) (hdeg : v.place.locDeg k = v.place.locDeg F.G)
    (u0 : ↥(v.place.D ⊓ k) →ₜ* Multiplicative ℤ_[p]) (hu0I : ∀ x : ↥(v.place.D ⊓ k), ↑x ∈ v.place.I → u0 x = 1)
    (hu0F : ∀ x : ↥(v.place.D ⊓ k), (x : 𝔾 p) = (frob v : 𝔾 p) → u0 x = Multiplicative.ofAdd 1) :
    ∃ u : Fin (v.place.locDeg k) → 𝔾 p, ParallelDensity.IsUnits k v.place u := by
  classical
  obtain ⟨B⟩ := nonempty_locBasis hF hv
  have memH : ∀ x : ↥(Dec v), (x.1.1 : 𝔾 p) ∈ v.place.D ⊓ k := fun x => by
    rw [hk]; exact ⟨Subgroup.mem_subgroupOf.1 x.2, x.1.2⟩
  let ι : ↥(Dec v) →* ↥(v.place.D ⊓ k) :=
    { toFun := fun x => ⟨x.1.1, memH x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have ιc : Continuous ι := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have ιsurj : ∀ y : ↥(v.place.D ⊓ k), ∃ x, ι x = y := fun y => by
    have hy : y.1 ∈ v.place.D ⊓ F.G := hk ▸ y.2
    exact ⟨⟨⟨y.1, hy.2⟩, Subgroup.mem_subgroupOf.2 hy.1⟩, rfl⟩
  let L : ↥(Dec v) → Fin (v.place.locDeg F.G + 1) → ℤ_[p] := fun x i => (B.l i x).toAdd
  have Lmul : ∀ x y, L (x * y) = L x + L y := fun x y => funext fun i => by simp [L]
  have L1 : L 1 = 0 := funext fun i => by simp [L]
  have Lc : ∀ i, Continuous fun x => L x i := fun i => continuous_toAdd.comp (B.l i).continuous
  let deg : ↥(Dec v) → ℤ_[p] := fun x => (u0 (ι x)).toAdd
  have degmul : ∀ x y, deg (x * y) = deg x + deg y := fun x y => by simp [deg]
  have deg1 : deg 1 = 0 := by simp [deg]
  have degc : Continuous deg := continuous_toAdd.comp (u0.continuous.comp ιc)
  let c : Fin (v.place.locDeg F.G + 1) → ℤ_[p] := fun i => deg (B.g i)
  have degs : deg B.s = 0 := by
    have memD : ∀ y : ↥v.D, (y : 𝔾 p) ∈ v.place.D ⊓ k := fun y => by rw [hk]; exact y.2
    let ι' : ↥v.D →ₜ* ↥(v.place.D ⊓ k) :=
      { toFun := fun y => ⟨y.1, memD y⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        continuous_toFun := continuous_subtype_val.subtype_mk memD }
    obtain ⟨G, hG⟩ := ArtinAllFields.SL.SolubleObstruction.exists_cl (v := v) (u0.comp ι')
    have hsD : (B.s.1.1 : 𝔾 p) ∈ v.D := ⟨Subgroup.mem_subgroupOf.1 B.s.2, B.s.1.2⟩
    have h1 : IsOfFinOrder (cl v.D Set.univ ((B.s : ↥F.G) : 𝔾 p)) := B.s_mem.2
    have h2 := G.toMonoidHom.isOfFinOrder h1
    have h3 := finOrder_mult h2
    have h3' : G (cl v.D Set.univ ((B.s : ↥F.G) : 𝔾 p)) = 1 := h3
    have h5 : (u0.comp ι') ⟨_, hsD⟩ = 1 := (hG ⟨_, hsD⟩).symm.trans h3'
    have : u0 (ι B.s) = 1 := h5
    simp [deg, this]
  have Ls : L B.s = 0 := funext fun i => by
    simp [L, (B.tors B.s).1 B.s_mem i]
  have Lg : ∀ j, L (B.g j) = fun i => if i = j then 1 else 0 := fun j => funext fun i => by
    simp [L, B.dual i j]
  have C1 : ∀ x, deg x = ∑ i, c i * L x i := by
    intro x
    refine PadicInt.ext_of_toZModPow.1 fun N => ?_
    let χ : ↥(Dec v) →* Multiplicative (ZMod (p ^ N)) :=
      { toFun := fun y => Multiplicative.ofAdd (PadicInt.toZModPow N (deg y - ∑ i, c i * L y i))
        map_one' := by simp [deg1, L1]
        map_mul' := fun y y' => by
          rw [← ofAdd_add, ← map_add, degmul, Lmul]
          congr 2
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring }
    have lc : IsLocallyConstant χ := by
      have hcont : Continuous fun y => deg y - ∑ i, c i * L y i :=
        degc.sub (continuous_finsetSum _ fun i _ => continuous_const.mul (Lc i))
      exact ((Qb.isLocallyConstant_toZModPow N).comp_continuous hcont).comp Multiplicative.ofAdd
    have hp : IsPGroup p χ.range :=
      (IsPGroup.of_card (n := N) (by rw [Nat.card_eq_fintype_card]; simp [ZMod.card])).to_subgroup _
    have hr := B.gen _ χ lc hp
    have hχs : χ B.s = 1 := by
      change Multiplicative.ofAdd _ = 1
      simp [degs, Ls]
    have hχg : ∀ j, χ (B.g j) = 1 := fun j => by
      change Multiplicative.ofAdd _ = 1
      simp [Lg j, c]
    have hbot : Subgroup.closure (insert (χ B.s) (Set.range (χ ∘ B.g))) = ⊥ := by
      rw [Subgroup.closure_eq_bot_iff]
      rintro _ (h | ⟨j, rfl⟩)
      · rw [h, hχs]; rfl
      · exact hχg j
    have hx : χ x ∈ χ.range := ⟨x, rfl⟩
    rw [hr, hbot, Subgroup.mem_bot] at hx
    have := congrArg Multiplicative.toAdd hx
    change PadicInt.toZModPow N (deg x - ∑ i, c i * L x i) = 0 at this
    rwa [map_sub, sub_eq_zero] at this
  have hfrob : deg ⟨frob v, frob_mem v⟩ = 1 := by
    show (u0 (ι ⟨frob v, frob_mem v⟩)).toAdd = 1
    rw [hu0F (ι ⟨frob v, frob_mem v⟩) rfl, toAdd_ofAdd]
  have hc : c ≠ 0 := fun h0 => by
    have := C1 ⟨frob v, frob_mem v⟩
    rw [hfrob] at this
    simp [h0] at this
  have cFG : CompactSpace ↥F.G := isCompact_iff_compactSpace.1 F.K.isClosed.isCompact
  have cDec : CompactSpace ↥(Dec v) := isCompact_iff_compactSpace.1
    (IsClosed.isCompact (show IsClosed ((Dec v : Subgroup ↥F.G) : Set ↥F.G) from v.place.isClosed_D.preimage continuous_subtype_val))
  have cIp : IsCompact {x : ↥(Dec v) | (x.1.1 : 𝔾 p) ∈ v.place.I} :=
    (v.place.isClosed_I.preimage (continuous_subtype_val.comp continuous_subtype_val)).isCompact
  have Lvc : Continuous L := continuous_pi Lc
  let Aset : Set (Fin (v.place.locDeg F.G + 1) → ℤ_[p]) := L '' {x | (x.1.1 : 𝔾 p) ∈ v.place.I}
  have Acl : IsClosed Aset := (cIp.image Lvc).isClosed
  have A0 : (0 : Fin (v.place.locDeg F.G + 1) → ℤ_[p]) ∈ Aset := ⟨1, v.place.I.one_mem, L1⟩
  have Aadd : ∀ a ∈ Aset, ∀ b ∈ Aset, a + b ∈ Aset := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, v.place.I.mul_mem hx hy, Lmul x y⟩
  have Anat : ∀ a ∈ Aset, ∀ n : ℕ, (n : ℤ_[p]) • a ∈ Aset := by
    rintro _ ⟨x, hx, rfl⟩ n
    refine ⟨x ^ n, v.place.I.pow_mem hx n, ?_⟩
    induction n with
    | zero => simp only [pow_zero, Nat.cast_zero, zero_smul]; exact L1
    | succ n ih => rw [pow_succ, Lmul, ih]; push_cast; rw [add_smul, one_smul]
  have Asmul : ∀ (r : ℤ_[p]), ∀ a ∈ Aset, r • a ∈ Aset := fun r a ha =>
    PadicInt.denseRange_natCast.induction_on (p := fun r => r • a ∈ Aset) r
      (Acl.preimage (continuous_id.smul continuous_const)) fun n => Anat a ha n
  let M : Submodule ℤ_[p] (Fin (v.place.locDeg F.G + 1) → ℤ_[p]) :=
    { carrier := Aset, add_mem' := fun ha hb => Aadd _ ha _ hb, zero_mem' := A0, smul_mem' := fun r _ ha => Asmul r _ ha }
  have hM : ∀ y ∈ M, ∑ i, c i * y i = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have h0 : deg x = 0 := by simp only [deg]; rw [hu0I (ι x) hx, toAdd_one]
    rw [← C1 x, h0]
  obtain ⟨n, hn, zv, hzM, hspan⟩ := span_small M c hc hM
  choose xk hxkI hxk using hzM
  have hnk : n ≤ v.place.locDeg k := hdeg ▸ hn
  let u : Fin (v.place.locDeg k) → 𝔾 p := fun a => if h : a.1 < n then ((xk ⟨a.1, h⟩).1.1 : 𝔾 p) else 1
  have uk : ∀ j : Fin n, u ⟨j.1, lt_of_lt_of_le j.2 hnk⟩ = ((xk j).1.1 : 𝔾 p) := fun j => by simp [u, j.2]
  refine ⟨u, ⟨fun a => ?_, ?_⟩⟩
  · simp only [u]
    split_ifs with h
    · exact ⟨hxkI _, (memH _).2⟩
    · exact one_mem _
  · intro B' _ _ _ _ δ hδc hδ1 htors g hgI e
    have hNe : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let π : B' →+* B' ⧸ maximalIdeal B' ^ e := Ideal.Quotient.mk _
    let ψ : ↥(Dec v) →* (B' ⧸ maximalIdeal B' ^ e)ˣ := ((π : B' →* _).comp (δ.comp ι)).toHomUnits
    have ψval : ∀ x, (ψ x : B' ⧸ maximalIdeal B' ^ e) = π (δ (ι x)) := fun x => rfl
    have ψpow : ∀ x, ψ x ^ p ^ e = 1 := fun x => Units.ext (by
      rw [Units.val_pow_eq_pow_val, ψval, ← map_pow, Units.val_one, ← map_one π, Ideal.Quotient.eq]
      exact Ideal.pow_le_pow_right (Nat.le_succ e) (pow_prime_pow_sub_one_mem_maximalIdeal_pow (hδ1 (ι x)) e))
    have hle : ∀ (N : Submodule B' B') (y : B'), y ∈ Ring.jacobson B' ^ e • N → y ∈ maximalIdeal B' ^ e := fun N y hy => by
      have := Submodule.smul_mono (le_refl (Ring.jacobson B' ^ e)) (le_top : N ≤ ⊤) hy
      rwa [Ideal.smul_eq_mul, Ideal.mul_top, IsLocalRing.ringJacobson_eq_maximalIdeal] at this
    have evψ : ∀ x, ∀ᶠ y in nhds x, ψ y = ψ x := fun x => by
      obtain ⟨N, -, -, hN⟩ := hδc
      filter_upwards [ιc.continuousAt.eventually (hN e (ι x))] with y hy
      exact Units.ext (by rw [ψval, ψval]; exact Ideal.Quotient.eq.2 (hle N _ hy))
    let red : ↥(Dec v) → (Fin (v.place.locDeg F.G + 1) → ZMod (p ^ e)) := fun x i => PadicInt.toZModPow e (L x i)
    have reduction_mul₂ : ∀ x y, red (x * y) = red x + red y := fun x y => funext fun i => by simp [red, Lmul]
    have evred : ∀ x, ∀ᶠ y in nhds x, red y = red x := fun x => by
      have : ∀ i, ∀ᶠ y in nhds x, red y i = red x i := fun i =>
        ((Qb.isLocallyConstant_toZModPow e).comp_continuous (Lc i)).eventually_eq x
      filter_upwards [Filter.eventually_all.2 this] with y hy using funext hy
    let Φ : (Fin (v.place.locDeg F.G + 1) → ZMod (p ^ e)) → (B' ⧸ maximalIdeal B' ^ e)ˣ :=
      fun a => ∏ i, ψ (B.g i) ^ (a i).val
    have Φadd : ∀ a b, Φ (a + b) = Φ a * Φ b := fun a b => by
      simp only [Φ, Pi.add_apply, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => pow_val_add (ψpow _) _ _
    have Φ0 : Φ 0 = 1 := by simp [Φ]
    let χ : ↥(Dec v) →* (B' ⧸ maximalIdeal B' ^ e)ˣ :=
      { toFun := fun x => ψ x * (Φ (red x))⁻¹
        map_one' := by
          have : red 1 = 0 := funext fun i => by simp [red, L1]
          simp [this, Φ0]
        map_mul' := fun x y => by
          show ψ (x * y) * (Φ (red (x * y)))⁻¹ = ψ x * (Φ (red x))⁻¹ * (ψ y * (Φ (red y))⁻¹)
          rw [reduction_mul₂, Φadd, map_mul, mul_inv, mul_mul_mul_comm] }
    have χapp : ∀ x, χ x = ψ x * (Φ (red x))⁻¹ := fun x => rfl
    have lcχ : IsLocallyConstant χ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      filter_upwards [evψ x, evred x] with y h1 h2
      rw [χapp, χapp, h1, h2]
    have Φpow : ∀ a, Φ a ^ p ^ e = 1 := fun a => by
      simp only [Φ, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, pow_mul, ψpow, one_pow]
    have hpg : IsPGroup p χ.range := fun y => ⟨e, by
      obtain ⟨x, hx⟩ := y.2
      apply Subtype.ext
      simp only [Subgroup.coe_pow, OneMemClass.coe_one]
      rw [← hx, χapp, mul_pow, inv_pow, ψpow, Φpow, inv_one, mul_one]⟩
    have hr := B.gen _ χ lcχ hpg
    have hψs : ψ B.s = 1 := by
      have hfo : IsOfFinOrder (cl (v.place.D ⊓ k) Set.univ ((ι B.s : ↥(v.place.D ⊓ k)) : 𝔾 p)) := by
        have h1 : IsOfFinOrder (cl v.D Set.univ ((B.s : ↥F.G) : 𝔾 p)) := B.s_mem.2
        have e1 : v.D = v.place.D ⊓ k := hk.symm
        rw [e1] at h1
        exact h1
      exact Units.ext (by rw [ψval, htors _ hfo, map_one]; rfl)
    have reds : red B.s = 0 := funext fun i => by simp [red, Ls]
    have hχs : χ B.s = 1 := by rw [χapp, hψs, reds, Φ0, inv_one, one_mul]
    have hχg : ∀ j, χ (B.g j) = 1 := fun j => by
      have : Φ (red (B.g j)) = ψ (B.g j) := by
        simp only [Φ, red, Lg j]
        rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
        simp only [ite_true, map_one]
        exact pow_val_one (ψpow _)
      rw [χapp, this, mul_inv_cancel]
    have hbot : Subgroup.closure (insert (χ B.s) (Set.range (χ ∘ B.g))) = ⊥ := by
      rw [Subgroup.closure_eq_bot_iff]
      rintro _ (h | ⟨j, rfl⟩)
      · rw [h, hχs]; rfl
      · exact hχg j
    have hψΦ : ∀ x, ψ x = Φ (red x) := fun x => by
      have hx : χ x ∈ χ.range := ⟨x, rfl⟩
      rw [hr, hbot, Subgroup.mem_bot, χapp, mul_inv_eq_one] at hx
      exact hx
    obtain ⟨g', rfl⟩ := ιsurj g
    obtain ⟨a, ha⟩ := hspan (L g') ⟨g', hgI, rfl⟩
    let nk : Fin n → ℕ := fun j => (PadicInt.toZModPow e (a j)).val
    have redi : ∀ i, red g' i = ∑ j, nk j • red (xk j) i := fun i => by
      have h1 := congrFun ha i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      simp only [red]
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, nsmul_eq_mul, ← hxk j, ZMod.natCast_zmod_val]
    have redg : red g' = ∑ j, nk j • red (xk j) := funext fun i => by
      rw [redi i, Finset.sum_apply]; rfl
    have Φsum : ∀ (s : Finset (Fin n)), Φ (∑ j ∈ s, nk j • red (xk j)) = ∏ j ∈ s, Φ (red (xk j)) ^ nk j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Φ0]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.prod_insert hj, Φadd, ih]
        congr 1
        induction nk j with
        | zero => simp [Φ0]
        | succ m ihm => rw [succ_nsmul, Φadd, ihm, pow_succ]
    refine ⟨∏ j, δ (ι (xk j)) ^ nk j, Submonoid.prod_mem _ fun j _ => pow_mem (Submonoid.subset_closure
      (Set.mem_image_of_mem δ (show (ι (xk j)).1 ∈ Set.range u from ⟨⟨j.1, lt_of_lt_of_le j.2 hnk⟩, uk j⟩))) _, ?_⟩
    rw [← Ideal.Quotient.eq]
    have := congrArg Units.val ((hψΦ g').trans (redg ▸ Φsum Finset.univ))
    rw [ψval] at this
    rw [this, map_prod]
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val, map_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hψΦ, ψval]

end ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
