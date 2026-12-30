import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.AnticyclotomicLayers
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.SmoothCochains
noncomputable section
namespace ArtinSoluble.R.LayerTower
open Setting DiscreteCohomology
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : D.Tower} {B C L : D.Layer} {Z : Set (Place p)}
  {A M : Type} [Ring A] [AddCommGroup M] [Module A M] {ρ : Representation A D.GK M}

theorem isPrimeSet_Kc_of_cStable (hZ : IsPrimeSet D.K Z) (hc : D.CStable Z) : IsPrimeSet D.Kc Z :=
  ⟨hc.isStable hZ.stable, hZ.finite⟩

theorem primeSet_Φ (T : D.Tower) (hZ : IsPrimeSet D.Kc Z) : IsPrimeSet D.Kc (Z ∪ T.Φ) :=
  hZ.union (isPrimeSet_Kc_of_cStable T.primeSet T.cStable)

theorem IsAnticyclotomicSplit.unram (h : IsAnticyclotomicSplit Z C) {w : Place p} (hw : w ∈ Z) : w.Unram D.K C.U := fun _ hx =>
  h.split w hw ⟨w.I_le_D hx.1, D.K1_le_Kω (D.K1_unram w ⟨hx.1, D.K_le_F hx.2⟩)⟩

theorem IsAnticyclotomicSplit.ext (h : IsAnticyclotomicSplit (Z ∪ T.Φ) C) (hB : T.Bot B) : T.Ext Z B (B ⊓ C) :=
  ⟨hB.inf_isAnticyclotomic h.isAnticyclotomic fun _ hw => h.unram (.inr hw), inf_le_left,
    fun v hv _ hx => ⟨hx.2, h.split v (.inl hv) ⟨hx.1, B.le_Kω hx.2⟩⟩⟩

theorem exists_bot (T : D.Tower) : ∃ B, T.Bot B ∧ ∀ v ∈ pPlaces p, v.Split D.K B.U := by
  have he : ∀ w ∈ D.R, ∀ g ∈ w.D ⊓ D.K, PadicInt.toZModPow T.n (eps p g : ℤ_[p]) = 1 :=
    fun w hw g hg => by simp [mem_epsKer.1 ((D.R_deep w hw).2 hg)]
  obtain ⟨C, hC, h⟩ := exists_ramified (primeSet_Φ T (isLevel_pPlaces _).1) D.R_primeSet.finite T.n
    fun w hw => ⟨D.R_good hw, fun e => e.elim (D.R_good hw).1 (T.not_mem_R w · hw), he w hw⟩
  refine ⟨C, ⟨⟨hC.isAnticyclotomic, fun w hw => ?_⟩, fun _ hw => hC.unram (.inr hw)⟩, fun v hv x hx =>
    hC.split v (.inl hv) ⟨hx.1, D.K1_le_Kω (D.K1_split v hv ⟨hx.1, D.K_le_F hx.2⟩)⟩⟩
  let f := (tameChar w T.n (w.I ⊓ D.K) fun g hg => he w hw g ⟨w.I_le_D hg.1, hg.2⟩).toMonoidHom
  have hf : Function.Surjective f := fun a => by
    obtain ⟨τ, hτ, e⟩ := Place.tame_surjOn (D.R_good hw).1 (a.toAdd.val : ℤ_[p])
    refine ⟨⟨τ, hτ, I_le_K (D.R_deep w hw).1 hτ⟩, ?_⟩
    show Multiplicative.ofAdd (PadicInt.toZModPow T.n (w.tame τ)) = a
    rw [e, map_natCast, ZMod.natCast_zmod_val]; rfl
  have : f.ker.index = p ^ T.n := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hf, Subgroup.card_top]; simp
  exact this ▸ Subgroup.index_dvd_of_le fun x hx => h w hw x x.2.1 hx

theorem mem_exists_over (hL : T.Mem L) (hB : T.Bot B) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ T.Over B' (L ⊓ B') := by
  obtain ⟨B₁, h₁⟩ := hL
  obtain ⟨C, hC, h⟩ := exists_absorb_abelian (primeSet_Φ T (isLevel_pPlaces _).1) h₁.bot.bottom.isAnticyclotomic.abelian
  refine ⟨_, hC.ext hB, (hC.ext hB).bot, inf_le_right, fun w hw x hx => ⟨h₁.unram w hw ⟨hx.1, ?_⟩, hx.2⟩⟩
  by_cases e : w ∈ T.Φ
  · exact h₁.bot.unram w e ⟨hx.1, C.le_K hx.2.2⟩
  · exact h w hw (fun k => k.elim hw e) ⟨hx.1, hx.2.2⟩

theorem bot_exists_over (hB : T.Bot B) (U : LimitField p) (hN : D.N ≤ U)
    (hU : UnramOutside B.U U (pPlaces p)) : ∃ L, T.Over B L ∧ L.U ≤ U := by
  obtain ⟨V, hV⟩ : ∃ V : Subgroup (𝔾 p), ∀ {x}, x ∈ V ↔ ∀ g ∈ D.Kc, g * x * g⁻¹ ∈ U :=
    ⟨⨅ g ∈ D.Kc, U.toSubgroup.comap (MulAut.conj g).toMonoidHom, by simp⟩
  obtain ⟨W, hW, hn⟩ := U.exists_normal_le
  have ho : IsOpen (V : Set (𝔾 p)) := Subgroup.isOpen_mono (H₁ := W.toSubgroup)
    (fun x hx => hV.2 fun g _ => hW (hn.conj_mem x hx g)) W.isOpen
  have hu : UnramOutside B.U (B.U ⊓ V) (pPlaces p) := fun w hw x hx => ⟨hx.2, hV.2 fun g hg =>
    hU (g • w) (by simpa using hw) ⟨Place.conj_mem_I_smul.2 hx.1, B.conj_mem g hg x hx.2⟩⟩
  exact ⟨⟨B.U ⊓ ⟨V, ho⟩, inf_le_left.trans B.le_Kω,
    fun x hx => ⟨B.N_le hx, hV.2 fun g hg => hN (D.conj_mem_N (D.basicData_Kc_le_F hg) hx)⟩,
    fun g hg x hx => ⟨B.conj_mem g hg x hx.1, hV.2 fun k hk => by
      simpa [mul_assoc] using hV.1 hx.2 _ (mul_mem hk hg)⟩,
    fun w hw hg x hx => hu w hw ⟨hx.1, B.unram w hw hg hx⟩⟩, ⟨hB, fun _ hx => hx.1, hu⟩,
    fun x hx => by simpa using hV.1 hx.2 1 (one_mem _)⟩

theorem exists_bot_subset (T : D.Tower) {C U : Set (𝔾 p)} (hC : IsClosed C) (hU : IsOpen U)
    (h : ∀ g ∈ T.H, g ∈ C → g ∈ U) : ∃ B, T.Bot B ∧ ∀ g ∈ B.U, g ∈ C → g ∈ U := by
  have : Nonempty {B // T.Bot B} := let ⟨B, hB, _⟩ := exists_bot T; ⟨⟨B, hB⟩⟩
  obtain ⟨B, hB⟩ := (hC.sdiff hU).isCompact.elim_directed_family_closed
    (fun B : {B // T.Bot B} => (B.1.U : Set (𝔾 p))) (fun B => B.1.U.isClosed)
    (Set.disjoint_iff_inter_eq_empty.2 <| Set.eq_empty_of_forall_notMem fun g hg => hg.1.2
      (h g (Tower.mem_H.2 fun B hB => Set.mem_iInter.1 hg.2 ⟨B, hB⟩) hg.1.1))
    fun a b => ⟨⟨_, a.2.inf b.2⟩, fun _ h => h.1, fun _ h => h.2⟩
  exact ⟨B, B.2, fun g hg hc => by_contra fun hn => hB.inter_eq.subset ⟨⟨hc, hn⟩, hg⟩⟩

theorem exists_mem_H_rot (T : D.Tower) (a : ZMod p) : ∃ g ∈ T.H, D.rot g = a := by
  obtain ⟨g, hg, e⟩ := D.rot_surj (-a / 2)
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact D.p_ne_two)
  have hσ := D.K_le_F D.σ_mem_K
  have hF := D.K_le_F (D.Kω_le_K (inv_mem hg))
  refine ⟨D.σ * g * D.σ⁻¹ * g⁻¹, Tower.mem_H.2 fun B hB => hB.bottom.isAnticyclotomic.abelian _ D.σ_mem_K _ (D.Kω_le_K hg), ?_⟩
  have := D.rot_mul_Kω hg hF
  rw [mul_inv_cancel, rot_one] at this
  rw [D.rot_mul_Kω (D.conj_mem_Kω hσ hg) hF, D.rot_conj hσ hg, D.ω_σ]
  rw [eq_div_iff h2] at e
  push_cast
  linear_combination -this - e

theorem absorb (hB : T.Bot B) (hZ : IsPrimeSet D.Kc Z) {Q : Set (Place p)}
    (hQ : (Place.char '' Q).Finite) (hnew : ∀ w ∈ Q, D.Good w ∧ w.IsMoving ∧ w ∉ T.Φ ∧ w ∉ Z) :
    ∃ B', T.Ext Z B B' ∧ ∀ w ∈ Q, ∀ x ∈ w.I, x ∈ B'.U → ∃ y ∈ w.I, y ^ p = x := by
  obtain ⟨C, hC, h⟩ := exists_ramified (primeSet_Φ T hZ) hQ 1 fun w hw =>
    ⟨(hnew w hw).1, fun e => e.elim (hnew w hw).2.2.2 (hnew w hw).2.2.1, fun g hg => eps_mod hg.2⟩
  exact ⟨_, hC.ext hB, fun w hw x hx e => exists_root (hnew w hw).2.1 hx (h w hw x hx e.2)⟩

theorem exists_degree (hB : T.Bot B) (hZ : IsPrimeSet D.Kc Z) :
    ∃ B', T.Ext Z B B' ∧ ∀ v ∈ pPlaces p, v ∉ Z → p ∣ B'.U.toSubgroup.relIndex (v.D ⊓ B.U) := by
  have hp : p.Prime := Fact.out
  obtain ⟨C, hC, h⟩ := IsAnticyclotomicSplit.exists_forall (Z := Z ∪ T.Φ) (Q := pPlaces p \ Z)
    ((isLevel_pPlaces _).1.diff hZ.stable).finite (fun v (C : D.Layer) => ∃ x ∈ v.D ⊓ B.U, x ∉ C.U)
    (by
      rintro v _ g hg C C' l ⟨x, hx, hn⟩
      refine ⟨g⁻¹ * x * g, ⟨Place.mem_D_smul.1 hx.1, ?_⟩, fun e => hn ?_⟩
      · simpa using B.conj_mem g⁻¹ (D.setting_le_conjugationFixedField (inv_mem hg)) x hx.2
      · simpa [mul_assoc] using C.conj_mem g (D.setting_le_conjugationFixedField hg) _ (l e))
    (fun v hv => by
      obtain ⟨f, -, hf⟩ := Place.exists_unramChar D.K v
      obtain ⟨φ, hφ⟩ := v.exists_isFrob D.K
      obtain ⟨m, hm, -, hmB⟩ := B.U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero φ
      obtain ⟨C, hC, h⟩ := exists_kill (n := m) rfl (primeSet_Φ T hZ) (.inl hv.1)
        (fun e => e.elim hv.2 (T.tame v · hv.1))
        (ContinuousMonoidHom.comp ⟨(PadicInt.toZModPow m).toAddMonoidHom.toMultiplicative, continuous_toZModPow m⟩ f)
      refine ⟨C, hC, φ ^ m, ⟨pow_mem hφ.mem_D m, hmB⟩, fun e => ?_⟩
      let x : ↥(v.D ⊓ D.K) := ⟨φ, hφ.mem_D, hφ.mem⟩
      have : PadicInt.toZModPow m (f (x ^ m)).toAdd = 0 := h (x ^ m) e
      rw [map_pow, hf x hφ, toAdd_pow, toAdd_ofAdd, nsmul_one, map_natCast, ZMod.natCast_eq_zero_iff] at this
      exact (Nat.lt_pow_self hp.one_lt).not_ge (Nat.le_of_dvd hm this))
  refine ⟨_, hC.ext hB, fun v hv hvZ => by_contra fun hn => ?_⟩
  obtain ⟨x, hx, hxC⟩ := h v ⟨hv, hvZ⟩
  have hG := Layer.isGalPExt (inf_le_left : B ⊓ C ≤ B)
  obtain ⟨k, hk⟩ := hG.pow_mem
  let N := (B ⊓ C).U.toSubgroup.subgroupOf (v.D ⊓ B.U)
  have : N.Normal := ⟨fun n hn g => hG.conj_mem g g.2.2 n hn⟩
  have := (pow_eq_one_iff_of_coprime (a := QuotientGroup.mk' N ⟨x, hx⟩) (hp.coprime_pow_of_not_dvd (m := k) hn)).1
    ⟨pow_card_eq_one', by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 (hk x hx.2)⟩
  exact hxC ((QuotientGroup.eq_one_iff _).1 this).2

theorem module_finite (hρ : T.IsModule ρ) {s : Set M} (hs : s.Finite) :
    ∃ (k : ℕ) (L : D.Layer), T.Mem L ∧ ∀ m ∈ s, p ^ k • m = 0 ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ L.U → ρ g m = m := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact let ⟨B, hB, _⟩ := exists_bot T; ⟨0, B, hB.over.mem, fun _ h => h.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨k, L, hL, h⟩ := ih
    obtain ⟨l, hl⟩ := hρ.torsion a
    obtain ⟨L', hL', h'⟩ := hρ.fixed a
    refine ⟨k + l, _, hL.inf hL', ?_⟩
    rintro m (rfl | hm)
    · exact ⟨by rw [pow_add, mul_smul, hl, smul_zero], fun g hg => h' g hg.2⟩
    · exact ⟨by rw [add_comm, pow_add, mul_smul, (h m hm).1, smul_zero], fun g hg => (h m hm).2 g hg.1⟩

theorem module_exists_over (hρ : T.IsModule ρ) (hL : T.Over B L) {h : D.GK → M} (hh : h ∈ Z1p ρ L.U) :
    ∃ L' ≤ L, T.Over B L' ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ L'.U → h g = 0 := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  obtain ⟨h', hc, e⟩ := exists_continuous hh.1.1
  obtain ⟨k, L₁, -, h₁⟩ := module_finite hρ (isCompact_range hc).finite_of_discrete
  replace h₁ := fun x hx => h₁ (h x) ⟨x, e x hx⟩
  have h1 := Z1.map_one hh.1
  let V : Subgroup D.GK :=
    { carrier := {x | (x : 𝔾 p) ∈ L.U ∧ h x = 0}
      one_mem' := ⟨one_mem _, h1⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by simp [hh.1.2 _ _ a.1 b.1, a.2, b.2]⟩
      inv_mem' := fun {x} a => ⟨inv_mem a.1, by simpa [h1, a.2] using (hh.1.2 x⁻¹ x (inv_mem a.1) a.1).symm⟩ }
  obtain ⟨W, hW⟩ := hh.1.1
  let U : LimitField p := ⟨V.map (Subgroup.subtype _), Subgroup.isOpen_mono (H₁ := L.U ⊓ W.toSubgroup)
    (fun x hx => ⟨⟨x, L.le_K hx.1⟩, ⟨hx.1, by simpa [h1] using hW 1 ⟨x, L.le_K hx.1⟩ (one_mem _) hx.1 hx.2⟩, rfl⟩)
    (L.U.isOpen.inter W.isOpen)⟩
  have hU : ∀ x : D.GK, (x : 𝔾 p) ∈ U ↔ (x : 𝔾 p) ∈ L.U ∧ h x = 0 := fun x =>
    Subgroup.mem_map_iff_mem (K := V) (Subgroup.subtype_injective _)
  let i : (L ⊓ L₁).U.toSubgroup →* D.GK := Subgroup.inclusion (L ⊓ L₁).le_K
  let f : (L ⊓ L₁).U.toSubgroup →* Multiplicative M := MonoidHom.mk' (fun x => .ofAdd (h (i x))) fun a b => by
    rw [map_mul, hh.1.2 (i a) (i b) a.2.1 b.2.1, (h₁ (i b) b.2.1).2 (i a) a.2.2]; rfl
  have hf : ∀ x, f x = 1 ↔ x.1 ∈ (L ⊓ L₁).U ⊓ U := fun x =>
    ⟨fun e => ⟨x.2, (hU (i x)).2 ⟨x.2.1, e⟩⟩, fun e => ((hU (i x)).1 e.2).2⟩
  have hG : IsGalPExt p (L ⊓ L₁).U.toSubgroup ((L ⊓ L₁).U ⊓ U).toSubgroup :=
    ⟨OpenSubgroup.isOpen _, fun _ h => h.1, fun g hg x hx => (hf (MulAut.conj (⟨g, hg⟩ : (L ⊓ L₁).U.toSubgroup) ⟨x, hx.1⟩)).1 (by
      rw [MulAut.conj_apply, map_mul, map_mul, (hf ⟨x, hx.1⟩).2 hx]; simp), k,
      fun g hg => (hf (⟨g, hg⟩ ^ p ^ k)).1 (by rw [map_pow]; exact (h₁ (i ⟨g, hg⟩) hg.1).1)⟩
  obtain ⟨L', hL', l⟩ := bot_exists_over hL.bot U (fun x hx => (D.N_le_of_isGalPExt (L ⊓ L₁).N_le hG hx).2)
    fun w hw x hx => (hU ⟨x, B.le_K hx.2⟩).2 ⟨hL.unram w hw hx, hh.2 w hw _ hx.1 (hL.unram w hw hx)⟩
  exact ⟨L', fun x hx => ((hU ⟨x, L'.le_K hx⟩).1 (l hx)).1, hL', fun g hg => ((hU g).1 (l hg)).2⟩

end ArtinSoluble.R.LayerTower
