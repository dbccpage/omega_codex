import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.GradedParts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open ValLat PeriodBoundGradedLattices PP
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G) {ι κ Ω : ExponentialSizeIndexSets b} {θ : Mat R κ ι}
theorem indexMapMatrix_map {k k' ι κ : Type} [CommRing k] [CommRing k'] (f : k →+* k') (e : ι → κ) : (mx k e).map f = mx k' e :=
  Matrix.ext fun a c => by by_cases h : a = e c <;> simp [mx, h]
theorem hs_ite {L ι κ : Type} [Field L] {θ : Matrix κ ι (𝓞 L)} (h : ∀ a c, θ a c = 1 ∨ θ a c = 0) (H : ℝ) : HasEntriesOfHouseLe (0 * H) θ :=
  fun a c σ => by rcases h a c with e | e <;> simp [e]
theorem sim_cancel (h : (ι.mul Ω).Sim (κ.mul Ω)) : ι.Sim κ := Tendsto.congr (fun j => by
  have := ι.pos j; have := Ω.pos j; simp only [card_prod, Nat.cast_mul]; field_simp) h
theorem quasiIso_of_val_ker_nonpos (s : ι.Sim κ) (h : val ((S.U ι).cls fun j => cmT S (θ j) ⊥) ≤ 0) : S.AsymptoticMatrixCondition θ := UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨s, by
  refine Tendsto.congr (fun j => ?_) (h.antisymm (RkLat.val_nonneg _) ▸ (S.U ι).tendsto_val fun j => cmT S (θ j) ⊥)
  have := length_eq_map_add_ker (θ j) (⊤ : (S.M j).Sub _)
  rw [length_top_eq, S.mass, mul_one, top_inf_eq, ← S.rk_eq] at this
  rw [S.val_e, equiv_levelComap_eq_comap, OrderIso.map_bot, div_eq_inv_mul]
  exact congrArg _ (sub_eq_iff_eq_add'.2 this).symm⟩
theorem quasiIso_of_one_le_val_map_top (s : ι.Sim κ) (h : 1 ≤ val ((S.U κ).cls fun j => S.mp (θ j) ⊤)) : S.AsymptoticMatrixCondition θ := UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨s, by
  have t := ((S.U κ).tendsto_val fun j => S.mp (θ j) ⊤).const_sub 1
  rw [← h.antisymm ((RkLat.val_le_mass _).trans_eq S.mass_N), sub_self] at t
  refine (ExponentialSizeIndexSets.Lil.add s (s.isNegligibleSize (f := fun j => card (κ.ι j) - S.rk (θ j)) (t.congr fun j => ?_))).congr fun j => by ring
  have := κ.pos j
  rw [S.val_e, S.e_mp, OrderIso.map_top, ← S.rk_eq]; field_simp⟩
theorem rel_map_eq_of_inf {L L' : Type} [RkLat L] [RkLat L'] {f : LengthPreservingMonotoneMap L L'} (h : f.Inf) (x y) : rel (f.f x) (f.f y) = rel x y := by rw [rel, rel, ← h, f.hv, f.hv]
theorem card_sub_card_le_length_vanishingOnSubmodule {k ι : Type} [CommRing k] [Fintype ι] {M : FiniteLengthSystem.{0} k} (m : M.mass = 1) (E : ι → Prop) : card ι - card {a // E a} ≤ lg (vanishingOnSubmodule M E) := by
  have a := length_eq_map_add_ker (pjR k E) (⊤ : M.Sub ι)
  have c : ((⊤ : M.Sub ι).map (pjR k E) : M.Sub ι) ≤ (⊤ : M.Sub {a // E a}).map (mx k Subtype.val) := by
    rintro _ ⟨x, -, rfl⟩
    refine ⟨fun a => x a.1, trivial, funext fun a => ?_⟩
    have := act_matrixOfMap (M := M) (Subtype.val_injective (p := E)) fun a => x a.1
    rw [act_pjR]; split_ifs with h
    exacts [this.1 ⟨a, h⟩, this.2 a fun c e => h (e ▸ c.2)]
  rw [length_top_eq, m, top_inf_eq] at a
  linarith [sub_length_mono c, length_map_le₆ (mx k (Subtype.val (p := E))) (⊤ : M.Sub _), sub_length_le_card m (⊤ : M.Sub {a // E a}), show lg (vanishingOnSubmodule M E) = lg (Sub.comap (pjR k E) ⊥ : M.Sub ι) from rfl]
variable {c : ∀ j, ℕ → (S.M j).Sub Unit} {n : ℕ → ℕ}
def chT (c : ∀ j, ℕ → (S.M j).Sub Unit) (ι : ExponentialSizeIndexSets b) (j k : ℕ) : S.T ι j := S.e.symm ((c j k).pow _)
theorem e_chT {j k} : S.e (chT S c ι j k) = (c j k).pow _ := S.e.apply_symm_apply _
theorem val_chain_eq_length {j k} : val (chT S c ι j k) = lg (c j k) := by rw [S.val_e, e_chT, length_pow₃, inv_mul_cancel_left₀ (ι.pos j).ne']
theorem chain_transfer_curve_box {j} (h : Chn (L := (S.M j).Sub Unit) (c j) (n j)) : Chn (chT S c ι j) (n j) :=
  ⟨fun _ _ l => S.e.symm.monotone (Sub.pow_mono (h.1 l)), RkLat.eq_top_of_val (by
    rw [val_chain_eq_length, h.2.1]; exact S.mass_T.le.trans (by rw [length_top_eq, S.mass]; simp)), RkLat.eq_bot_of_val (by rw [val_chain_eq_length, h.2.2]; exact length_bot₂.le)⟩
theorem tendsto_chain_val_sup (g : GrW S c n) (x y) : Tendsto (fun j => jt (chT S c ι j) (n j) (x j) (y j)) b.U
    (𝓝 (val ((um (S.U ι) (g.S'.U ι) (g.D.v ι)).f ((S.U ι).cls x) ⊔ (um (S.U ι) (g.S'.U ι) (g.D.v ι)).f ((S.U ι).cls y)))) := by
  rw [ultraproductMap_class, ultraproductMap_class, ← SupHomClass.map_sup]
  refine ((g.S'.U ι).tendsto_val _).congr fun j => ?_
  rw [Pi.sup_apply, UltrafilterModuleSystem.val_e, OrderIso.map_sup, Dg.e_v, Dg.e_v, GrW.jt, inv_mul_eq_iff_eq_mul₀ (ι.pos j).ne',
    ← PeriodBoundGradedLattices.Ov.graded_join_term_map_of_scaling S.e _ (OrderIso.map_sup _) (OrderIso.map_inf _) fun x => by rw [UltrafilterModuleSystem.val_e, mul_inv_cancel_left₀ (ι.pos j).ne']; rfl]
  exact congrArg (jt · _ _ _) (funext fun i => (e_chT S).symm)
end
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {W : BoundedHeightWordSystem dg b (cF K)}
structure CurveBoxChainData (m : LevelwiseModuleStructure W.L) where
  hW : W.Laws
  f : P2 K
  n : ℕ → ℕ
  δ : ℕ
  ne : ∀ j, Nonempty (Fin (n j) × Fin δ)
  small : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (card (Fin (n j) × Fin δ)) ≤ C * b.H₀ j
  H : ℕ → ℝ
  bud : Bud b H
  wt : ℕ → ℝ
  ch : Chain
  le : ∀ j, 1 ≤ wt j ∧ (2 * ch.n j : ℕ) ≤ wt j
  g : GrW m.ms (m.chn ch) fun j => 2 * ch.n j
variable {m : LevelwiseModuleStructure W.L} (d : CurveBoxChainData m) {ι κ ν : ExponentialSizeIndexSets b}
abbrev CurveBoxChainData.ix : ExponentialSizeIndexSets b := { ι := fun j => Fin (d.n j) × Fin d.δ, ne := d.ne, small := d.small }
structure CurveBoxReadingData where
  ϱ : Rdg W
  ρ : ∀ j, 𝓞 K →+* ϱ.R j
  D : DgL m ϱ.S ρ
  red : ∀ ι (x : W.L.X ι), ϱ.red x = D.red x
  on : ∀ᶠ j in (b.U : Filter ℕ), ϱ.ψ j d.f = 0 ∧ ∀ a, ϱ.ψ j (.C a) = ρ j a • 1
  fine : Fine ϱ.S ρ D.v d.H fun j => d.wt j * card (d.ix.ι j)
  g : GrW ϱ.S (fun j k => D.r j Unit (m.chn d.ch j k)) fun j => 2 * d.ch.n j
namespace CurveBoxReadingData
variable {d} (i : CurveBoxReadingData d) {j : ℕ}
def vl (ι : ExponentialSizeIndexSets b) (j : ℕ) : i.ϱ.S.T (ι.mul d.ix) j →o i.ϱ.S.T (ι.mul i.ϱ.Ω) j :=
  ⟨fun x => i.ϱ.S.e.symm (valueOnModule (i.ϱ.ψ j) (i.ϱ.S.e x)), fun _ _ l => i.ϱ.S.e.symm.monotone (volume_mono₂ (i.ϱ.S.e.monotone l))⟩
theorem value_eq_valueOnModule (x) : i.ϱ.S.e (i.vl ι j x) = valueOnModule (i.ϱ.ψ j) (i.ϱ.S.e x) := i.ϱ.S.e.apply_symm_apply _
def ev (ι : ExponentialSizeIndexSets b) (j : ℕ) : W.L.T (ι.mul d.ix) j →o i.ϱ.S.T (ι.mul i.ϱ.Ω) j := (i.vl ι j).comp (i.D.v (ι.mul d.ix) j).f
theorem e_ev (x) : i.ϱ.S.e (i.ev ι j x) = valueOnModule (i.ϱ.ψ j) (i.D.r j _ (m.e x)) := (i.value_eq_valueOnModule _).trans (congrArg _ (i.D.e_v x))
theorem rel_le {x y z ε} (h : d.wt j * card (d.ix.ι j) * rel ((i.D.v (ι.mul d.ix) j).f x) y ≤ ε) (l : i.vl ι j y ≤ z) : d.wt j * rel (i.ev ι j x) z ≤ ε := by
  refine le_trans ?_ h
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((rel_anti_right _ l).trans ?_) (zero_le_one.trans (d.le j).1)
  refine (rel_e _ (i.vl ι j _) _).trans_le ?_
  rw [value_eq_valueOnModule, value_eq_valueOnModule, rel_e]
  refine (mul_le_mul_of_nonneg_left rel_valueOnModule_le (inv_pos.2 ((ι.mul i.ϱ.Ω).pos j)).le).trans_eq ?_
  have := ι.pos j; have := i.ϱ.Ω.pos j; have := d.ix.pos j
  rw [card_prod (ι.ι j), card_prod (ι.ι j), Nat.cast_mul, Nat.cast_mul]; field_simp
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem r_bot : i.D.r j ι ⊥ = ⊥ := RkLat.eq_bot_of_val (show lg _ ≤ 0 by rw [i.D.preserves_length, length_bot₂])
theorem r_cm (θ : Matrix κ ι (𝓞 K)) (x) : i.D.r j ι (Sub.comap (up θ) x) ≤ (i.D.r j κ x).comap (θ.map (i.ρ j)) :=
  Sub.map_le_iff.1 ((i.D.r_map j θ _).trans ((i.D.r j κ).monotone (Sub.map_le_iff.2 le_rfl)))
theorem reduction_map_select_le (e : κ → ι) {x y} (h : Sub.map (sel K e) x ≤ y) : (i.D.r j ι x).map (sel _ e) ≤ i.D.r j κ y := by
  have := i.D.r_map j (sel _ e) x
  rw [selectionMatrix_map₄, selectionMatrix_map₄] at this
  exact this.trans ((i.D.r j κ).monotone h)
theorem r_pi (x) : i.D.r j (ι × κ) (Sub.pi fun _ => x) ≤ Sub.pi fun _ => i.D.r j ι x := le_pi.2 fun q => i.reduction_map_select_le _ ((le_pi (S := fun _ => x)).1 le_rfl q)
theorem r_pow (U) : i.D.r j ι (Sub.pow ι U) ≤ (i.D.r j _ U).pow ι := fun x hx => Sub.mem_pow.2 fun a =>
  i.reduction_map_select_le (fun _ : Unit => a) ((Sub.map_pow_le _ _).trans (Sub.pow_unit _).le) (Sub.mem_map_selection_iff.2 ⟨x, hx, rfl⟩)
end
def BoxFamilyCondition (ι : ExponentialSizeIndexSets b) (F : ∀ j, Set (W.L.T (ι.mul d.ix) j)) : Prop := ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ x ∈ F j, d.wt j * (val x - val (i.ev ι j x)) ≤ ε
end CurveBoxReadingData
def CurveBoxChainData.gen : Set (Set (CurveBoxReadingData d)) := {s | ∃ ι C F, (∀ j, (F j).Finite) ∧ (∀ᶠ j in (b.U : Filter ℕ), F j ⊆ (W.g d.H _).Low C j) ∧ s = {i | i.BoxFamilyCondition ι F}}
def CurveBoxChainData.Φ : Filter (CurveBoxReadingData d) := .countableGenerate d.gen
instance : CountableInterFilter d.Φ := by unfold CurveBoxChainData.Φ; infer_instance
abbrev CurveBoxChainData.E (ι : ExponentialSizeIndexSets b) : NearJoinPreservingMaps b.U d.Φ d.wt where
  T := W.L.T (ι.mul d.ix)
  N := W.L.N (ι.mul d.ix)
  U := W.L.U _
  g := W.g d.H _
  T' i := i.ϱ.S.T (ι.mul i.ϱ.Ω)
  N' i := i.ϱ.S.N (ι.mul i.ϱ.Ω)
  U' i := i.ϱ.S.U _
  ev i := i.ev ι
  one j := (d.le j).1
  mass i := m.ms.mass_N.trans i.ϱ.S.mass_N.symm
  bot i j := le_bot_iff.1 (i.ϱ.S.le_of ((i.e_ev _).trans_le (valueOnModule_le_iff.2 fun w => by rw [OrderIso.map_bot, i.r_bot, Sub.map_bot]; exact bot_le)))
  lb C F a h := CountableGenerateSets.basic ⟨ι, C, F, a, h, rfl⟩
  sup i C C' ε e := (i.fine.sup _ C C' ε e).mono fun j k x a y c => i.rel_le (k x a y c) (i.ϱ.S.le_of (by
    rw [i.value_eq_valueOnModule, OrderIso.map_sup, OrderIso.map_sup]; exact valueOnModule_sup_le.trans_eq (congrArg₂ _ (i.value_eq_valueOnModule _).symm (i.value_eq_valueOnModule _).symm)))
def CurveBoxChainData.gd (ι : ExponentialSizeIndexSets b) : (d.E ι).Gd where
  n j := 2 * d.ch.n j
  c := chT m.ms (m.chn d.ch) _
  c' i := chT i.ϱ.S (fun j k => i.D.r j Unit (m.chn d.ch j k)) _
  le j := (d.le j).2
  chn j := by
    have h := Gd.isChain_filtrationChain (A.F (d.ch.x j)) _ (d.ch.pos j)
    have h' : Chn (L := (m.ms.M j).Sub Unit) (m.chn d.ch j) (2 * d.ch.n j) := ⟨fun _ _ l => OrderHomClass.mono (m.mo j).up (h.1 l),
      (congrArg (m.mo j).up h.2.1).trans (TopHomClass.map_top _), (congrArg (m.mo j).up h.2.2).trans (BotHomClass.map_bot _)⟩
    refine ⟨chain_transfer_curve_box m.ms (n := fun j => 2 * d.ch.n j) h', fun i => ⟨chain_transfer_curve_box _ (n := fun j => 2 * d.ch.n j) ⟨fun _ _ l => (i.D.r j _).monotone (h'.1 l),
      (congrArg (i.D.r j _) h'.2.1).trans (RkLat.eq_top_of_val (show lg ⊤ ≤ lg _ by rw [i.D.preserves_length, length_top_eq, length_top_eq, UltrafilterModuleSystem.mass, UltrafilterModuleSystem.mass])),
      (congrArg (i.D.r j _) h'.2.2).trans i.r_bot⟩, fun k => ⟨i.ϱ.S.le_of ((i.e_ev _).trans_le ?_), ?_⟩⟩⟩
    · exact (volume_mono₂ ((congrArg _ (e_chT m.ms)).trans_le (i.r_pow _))).trans ((valueOnModule_pow_le _).trans ((i.ϱ.S.e (ι := ι.mul i.ϱ.Ω)).apply_symm_apply _).ge)
    · exact (val_chain_eq_length _).trans ((i.D.preserves_length _ _ _).trans (val_chain_eq_length m.ms).symm)
  lo := (d.hW.low_directSum₂ d.H _).imp fun C h => h.mono fun j h k => by
    have e : ∀ U, m.e ((W.L.dsV (ι.mul d.ix) j).f fun _ => U) = ((m.mo j).up U).pow _ := fun U =>
      (m.mo j).inj ((m.ε_e _).trans ((W.L.lattice_directSum_eq fun _ => U).trans ((m.mo j).ε_pow _).symm))
    exact Set.mem_of_eq_of_mem (m.e.symm_apply_eq.2 (e _).symm) (h (fun _ => chn (A.F (d.ch.x j)) (d.ch.n j) k) fun _ => Ww.stp d.ch j k)
  M := d.g.S'.N _
  M' i := i.g.S'.N _
  G := um (m.ms.U _) (d.g.S'.U _) (d.g.D.v _)
  G' i := um (i.ϱ.S.U _) (i.g.S'.U _) (i.g.D.v _)
  jt := tendsto_chain_val_sup m.ms d.g
  jt' i := tendsto_chain_val_sup i.ϱ.S i.g

end TranscendenceDegreeOne.E
