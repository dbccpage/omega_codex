import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainTheorems.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.StableLevels

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A A₁ A₂ : CurveWithCusps X} {e b : X.Au → ℤ_[p]} {d d₁ d₂ : SheetWithZero 2 X} {a a' : ℂ_[p]} (p2 : p ≠ 2)
theorem isClosed_of_le_of_relIndex_ne_zero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K L : Subgroup G} (c : IsClosed (K : Set G)) (l : K ≤ L) (i : K.relIndex L ≠ 0) : IsClosed (L : Set G) := by
  have := (K.subgroupOf L).fintypeOfIndexNeZero i
  convert isClosed_iUnion_of_finite fun q : L ⧸ K.subgroupOf L => c.preimage (continuous_const_mul (q.out : G)⁻¹) using 1
  exact Set.ext fun g => ⟨fun m => Set.mem_iUnion.2 ⟨(⟨g, m⟩ : L), (QuotientGroup.eq (s := K.subgroupOf L) (b := ⟨g, m⟩)).1 (QuotientGroup.out_eq' _)⟩, fun m => (Set.mem_iUnion.1 m).elim fun q o => (mul_mem_cancel_left (inv_mem q.out.2)).1 (l o)⟩
theorem relIndex_map_snd_inf_comap_fst_ne_zero {G Q : Type} [Group G] [Group Q] (Γ : Subgroup (G × Q)) {J K : Subgroup G} (i : J.relIndex K ≠ 0) : ((Γ ⊓ J.comap (.fst _ _)).map (.snd _ _)).relIndex ((Γ ⊓ K.comap (.fst _ _)).map (.snd _ _)) ≠ 0 := fun o => by
  rw [← Subgroup.relIndex_comap] at o
  refine Subgroup.relIndex_comap_ne_zero (MonoidHom.fst G Q) i (Subgroup.relIndex_eq_zero_of_le_right (inf_le_right (a := Γ)) ((Subgroup.inf_relIndex_right _ _).symm.trans (Subgroup.relIndex_eq_zero_of_le_left ?_ o)))
  exact fun g m => ⟨g, ⟨m.2.1, m.1⟩, rfl⟩
theorem liesOverPoint_trans (l : A.IsCoveringWithSameCusps A₁) (x : LiesOverPoint₃ A d d₁) (y : LiesOverPoint₃ A₁ d₁ d₂) : LiesOverPoint₃ A d d₂ := by
  obtain ⟨s, m, a, u, v, w⟩ := x
  obtain ⟨s', m', a', u', v', w'⟩ := y
  exact ⟨_, mul_mem m (l.1.1 m'), a' + a, by rw [u', u, map_add]; ring, by rw [mul_smul]; exact (Set.smul_set_mono v').trans v, by rw [← w, ← w', add_assoc]; exact congrArg _ (map_add (algebraMap (Qb p) ℂ_[p]) _ _)⟩
include p2
theorem Az_unique (x : HasValueAtPoint₂ A b d a) (y : HasValueAtPoint₂ A b d a') : a = a' := x.elim fun _ u => y.elim fun _ v => by rw [← u.2, ← v.2, (localForm_unique p2 u.1 v.1).2]
theorem exists_Lz_of_Zo_of_Hz (z : IsSimpleZeroOffCusps A e d) (h : A.IsPadicClass p b) : ∃ φ, IsFormSeriesOnSheet A b d φ := by
  obtain ⟨c, φ, o⟩ := z.2.2.2.2.2 b h
  obtain rfl := (((l1_holds p X p2 A _ _ _ _ o.2.1).2 p X.ζ _ X.ep h).2 c _ o.2).1.2 fun s m r => Hz_apply_eq_zero_of_mem_K h (Subgroup.mem_sInf.2 fun H k => k.2.2 _ o.2.1.2.2.2.1.2.1.1.1 z.2.2.2.1 s m r)
  exact ⟨φ, o⟩
theorem exists_hasValueAtPoint_of_isSimpleZeroOffCusps (z : IsSimpleZeroOffCusps A e d) (h : A.IsPadicClass p b) : ∃ a, HasValueAtPoint₂ A b d a := (exists_Lz_of_Zo_of_Hz p2 z h).elim fun φ o => ⟨_, φ, o, rfl⟩
theorem Az_smul (x : HasValueAtPoint₂ A b d a) (c : ℤ_[p]) : HasValueAtPoint₂ A (c • b) d (zC p c * a) := by
  obtain ⟨φ, o, rfl⟩ := x
  refine ⟨zC p c • φ, by simpa [sub_smul, IsFormSeriesOnSheet] using l2_add p2 o o (c - 1), ?_⟩
  simp only [dv, ser, ← tsum_mul_left, Pi.smul_apply, smul_eq_mul]
  exact tsum_congr fun k => by ring
theorem exists_le_normalized_by_fixing_transcendental {t} (ht : Transcendental (Qb p) t) (l : A₁.IsCoveringWithSameCusps A₂) : ∃ A₃, A₂.IsCoveringWithSameCusps A₃ ∧ ∀ g, A₁.NormalisesGroupAndCusps g → g t = t → A₃.NormalisesGroupAndCusps g := by
  let G : Subgroup X.Au := curveStabilizer A₁ ⊓ MulAction.stabilizer _ t
  let H : Subgroup X.Au := ⨅ u : G, A₂.J.comap (MulAut.conj u.1).toMonoidHom
  have mH : ∀ s, s ∈ H ↔ ∀ u ∈ G, u * s * u⁻¹ ∈ A₂.J := fun s => Subgroup.mem_iInf.trans Subtype.forall
  have le : H ≤ A₂.J := fun s m => by simpa using (mH s).1 m 1 (one_mem _)
  have fx : ∀ (u s : X.Au) (W : X.ValuationRings), s • W = W → (u * s * u⁻¹) • u • W = u • W := fun u s W e => by rw [mul_smul, inv_smul_smul, mul_smul, e]
  obtain ⟨S, fS, hS⟩ := l.1.2.1
  have op : A₁.IsCoveringGroup H := by
    refine ⟨le.trans l.1.1, ⟨_, fS.biUnion fun f _ => finite_orbit_Fx_singleton ev_holds₂ p2 ht f, fun s m => (mH s).2 fun u w => hS _ (mem_Fx_iff_forall_apply_eq.2 fun x o => ?_)⟩,
      fun W w c s m e => (mH s).2 fun u x => l.1.2.2 _ (Pl_smul_valuationSubring w u) (mt (x.1.2 W).1 c) _ ((x.1.1 s).2 m) (fx u s W e)⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 m (u⁻¹ x) (o.imp (fun o => Set.mem_biUnion o ⟨u⁻¹, mem_Fx_iff_forall_apply_eq.2 fun y e => e ▸ (inv_mem w).2, rfl⟩) fun ⟨c, e⟩ => ⟨_, e ▸ c_res_eq_apply_c _ c⟩)]
    exact u.apply_symm_apply x
  obtain ⟨A₃, l3, e3⟩ := (levelsRanksParameters_holds p X p2 A₁).1 H op
  refine ⟨A₃, ⟨(((levelsRanksParameters_holds p X p2 A₁).2.1 A₂ l).2.2.2.2 _).2 ⟨l3.1, e3.le.trans le⟩, l3.2.trans l.2.symm⟩, fun g nm gt => ⟨fun s => ?_, fun W => by rw [l3.2]; exact nm.2 W⟩⟩
  have gG : g ∈ G := ⟨nm, gt⟩
  rw [e3, mH, mH]
  exact ⟨fun o u x => by simpa [mul_assoc] using o _ (mul_mem x (inv_mem gG)), fun o u x => by simpa [mul_assoc] using o _ (mul_mem x gG)⟩
theorem hz_le (l : A.IsCoveringWithSameCusps A₁) (k : A₁.IsCoveringWithSameCusps A₂) : A.IsCoveringWithSameCusps A₂ := ⟨((((levelsRanksParameters_holds p X p2 A).2.1 A₁ l).2.2.2.2 _).1 k.1).1, k.2.trans l.2⟩
theorem exists_Zo_Ly_of_Le (lf : LF) (z : IsSimpleZeroOffCusps A e d) (l : A.IsCoveringWithSameCusps A₁) : ∃ e₁ d₁, IsSimpleZeroOffCusps A₁ e₁ d₁ ∧ LiesOverPoint₃ A d d₁ := by
  obtain ⟨u, v⟩ := lf p X p2 A e 1 (fun _ => d) A₁ (fun _ => ⟨z, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩) l
  obtain ⟨j, e₁, x, -, y⟩ := u one_ne_zero
  obtain ⟨D, r, s⟩ := v j e₁ x y
  have i : Fin (1 * A₁.J.relIndex A.J) := ⟨0, by simpa [Nat.pos_iff_ne_zero] using ((levelsRanksParameters_holds p X p2 A).2.1 A₁ l).2.2.2.1⟩
  exact ⟨e₁, D i, (r i).1, (s i).elim fun _ => id⟩
theorem hasValueAtPoint_indicator_of_liesOverPoint (ly : ValuesAtPointsOverPoint₂) {e₁} (z : IsSimpleZeroOffCusps A e d) (l : A.IsCoveringWithSameCusps A₁) (z₁ : IsSimpleZeroOffCusps A₁ e₁ d₁) (y : LiesOverPoint₃ A d d₁) (x : HasValueAtPoint₂ A b d a) : HasValueAtPoint₂ A₁ (Set.indicator A₁.J b) d₁ a := by
  obtain ⟨φ, o, rfl⟩ := x
  exact (exists_Lz_of_Zo_of_Hz p2 z₁ (hom_indicator_of_le o.2.2.1 l)).imp fun ψ u => ⟨u, congrFun ((ly p X p2 A e d A₁ e₁ d₁ z l z₁ y).1 b φ ψ o u) 0⟩
def hzG (z : IsSimpleZeroOffCusps A e d) : Subgroup (X.Au × padicAbsGaloisGroup p) where
  carrier := {g | A.NormalisesGroupAndCusps g.1 ∧ ∃ u ≠ 0, ∀ b a, HasValueAtPoint₂ A b d a → HasValueAtPoint₂ A (cj ℤ_[p] g.1 b) d (u * g.2 • a)}
  mul_mem' := fun {g h} ⟨m, u, u0, x⟩ ⟨n, v, v0, y⟩ => ⟨normalizes_mul₂ m n, u * g.2 • v, mul_ne_zero u0 (by rwa [← norm_ne_zero_iff, norm_padicAbsGalois_smul, norm_ne_zero_iff]), fun b a o => by
    have := x _ _ (y b a o)
    rwa [← cj_mul₂, padicComplex_galois_smul_mul₂, ← padicGalois_mul_smul, ← mul_assoc] at this⟩
  one_mem' := ⟨(curveStabilizer A).one_mem, 1, one_ne_zero, fun b a o => by rwa [one_mul, Prod.fst_one, cj_eq_self_of_mem_J o.choose_spec.1.2.2.1 (one_mem _), show (1 : X.Au × padicAbsGaloisGroup p).2 • a = a from instMulSemiringActionAbsGaloisPadicComplex.one_smul a]⟩
  inv_mem' := fun {g} ⟨m, u, u0, x⟩ => ⟨normalizes_inv m, g.2⁻¹ • u⁻¹, by rw [← norm_ne_zero_iff, norm_padicAbsGalois_smul, norm_ne_zero_iff]; exact inv_ne_zero u0, fun b a o => by
    obtain ⟨c, k⟩ := exists_hasValueAtPoint_of_isSimpleZeroOffCusps p2 z (hom_conjAction_normalizer o.choose_spec.1.2.2.1 (normalizes_inv m))
    have := x _ _ k
    rw [← cj_mul₂, mul_inv_cancel, cj_eq_self_of_mem_J o.choose_spec.1.2.2.1 (one_mem _)] at this
    rwa [Az_unique p2 o this, Prod.snd_inv, ← padicComplex_galois_smul_mul₂, inv_mul_cancel_left₀ u0, ← padicGalois_mul_smul, inv_mul_cancel, show (1 : padicAbsGaloisGroup p) • c = c from instMulSemiringActionAbsGaloisPadicComplex.one_smul c]⟩
def hzK (z : IsSimpleZeroOffCusps A e d) (J : Subgroup X.Au) : Subgroup (padicAbsGaloisGroup p) := (hzG p2 z ⊓ J.comap (.fst _ _)).map (.snd _ _)
theorem mem_hzK_iff_Rz (z : IsSimpleZeroOffCusps A e d) (σ) : σ ∈ hzK p2 z A.J ↔ FixesValueRatiosAtPoint A d σ := ⟨by
    rintro ⟨g, ⟨⟨-, u, u0, x⟩, m⟩, rfl⟩ b b' a a' o o'
    have k : ∀ b a, HasValueAtPoint₂ A b d a → a = u * g.2 • a := fun b a o => Az_unique p2 o (cj_eq_self_of_mem_J o.choose_spec.1.2.2.1 m ▸ x b a o)
    change g.2 • a * a' = a * g.2 • a'
    linear_combination (exp := 1) g.2 • a * k _ _ o' - g.2 • a' * k _ _ o, fun r => by
  have n : ∀ a : ℂ_[p], σ • a = 0 ↔ a = 0 := fun a => by rw [← norm_eq_zero, norm_padicAbsGalois_smul, norm_eq_zero]
  obtain ⟨u, u0, h⟩ : ∃ u ≠ 0, ∀ b a, HasValueAtPoint₂ A b d a → u * σ • a = a := by
    by_cases h : ∃ b a, HasValueAtPoint₂ A b d a ∧ a ≠ 0
    · obtain ⟨b, a, o, a0⟩ := h
      exact ⟨a / σ • a, div_ne_zero a0 (mt (n a).1 a0), fun b' a' o' => by rw [div_mul_eq_mul_div, ← r _ _ _ _ o o', mul_div_cancel_left₀ _ (mt (n a).1 a0)]⟩
    exact ⟨1, one_ne_zero, fun b a o => by rw [show a = 0 from by_contra fun q => h ⟨b, a, o, q⟩, (n 0).2 rfl, mul_zero]⟩
  exact ⟨(1, σ), ⟨⟨(curveStabilizer A).one_mem, u, u0, fun b a o => by rwa [h b a o, cj_eq_self_of_mem_J o.choose_spec.1.2.2.1 (one_mem _)]⟩, one_mem A.J⟩, rfl⟩⟩
theorem isClosed_subgroup_of_isSimpleZeroOffCusps (z : IsSimpleZeroOffCusps A e d) : IsClosed (hzK p2 z A.J : Set (padicAbsGaloisGroup p)) := isClosed_of_closure_subset fun τ m => (mem_hzK_iff_Rz p2 z τ).2 fun b b' a a' u u' =>
  closure_minimal (t := {τ | τ • a * a' = a * τ • a'}) (fun τ o => (mem_hzK_iff_Rz p2 z τ).1 o b b' a a' u u') (isClosed_eq ((continuous_padicAbsGalois_orbit a).mul continuous_const) (continuous_const.mul (continuous_padicAbsGalois_orbit a'))) m
theorem hzK_relIndex_ne_zero (z : IsSimpleZeroOffCusps A₁ e d) (l : A.IsCoveringWithSameCusps A₁) : (hzK p2 z A₁.J).relIndex (hzK p2 z A.J) ≠ 0 := relIndex_map_snd_inf_comap_fst_ne_zero _ ((levelsRanksParameters_holds p X p2 A).2.1 A₁ l).2.2.2.1
omit p2 in
theorem smallTowerThirdLemma_of_zeroValuesInfiniteOrbits (sm : SmallGroupProperties) (ly : ValuesAtPointsOverPoint₂) (lf : LF) (gz : ZeroValuesInfiniteOrbits) : SmallTowerThirdLemma := by
  intro p hp X p2 A e d ρ hy z h
  obtain ⟨N, n1, n2, n3, -, n4, n5⟩ := gz p X p2 A e d hy z
  have sh := z.2.2.2.2.1
  have jt : ∀ s ∈ A.J, s (d.τ 1) = d.τ 1 := fun s m => mem_Fx_iff_forall_apply_eq.1 (sh.2.1 m) _ rfl
  let I := {x : CurveWithCusps X × (X.Au → ℤ_[p]) × SheetWithZero 2 X // IsSimpleZeroOffCusps x.1 x.2.1 x.2.2 ∧ A.IsCoveringWithSameCusps x.1 ∧ LiesOverPoint₃ A d x.2.2 ∧ ∀ g, A.NormalisesGroupAndCusps g → g (d.τ 1) = d.τ 1 → x.1.NormalisesGroupAndCusps g}
  let H := ⨅ x : I, hzK p2 x.2.1 A.J
  have cH : IsClosed (H : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun x => isClosed_of_le_of_relIndex_ne_zero (isClosed_subgroup_of_isSimpleZeroOffCusps p2 x.2.1) (Subgroup.map_mono (inf_le_inf_left _ (Subgroup.comap_mono x.2.2.1.1.1))) (hzK_relIndex_ne_zero p2 x.2.1 x.2.2.1)
  have rH : ρ ∈ H := Subgroup.mem_iInf.2 fun ⟨⟨A₂, e₂, d₂⟩, z₂, l₂, y₂, s₂⟩ => by
    obtain ⟨A₃, e₃, d₃, u, δ, m, l₃, s₃, z₃, y₃, u0, k⟩ := h A₂ l₂
    obtain ⟨e', d', z', y'⟩ := exists_Zo_Ly_of_Le p2 lf z₂ l₃
    have mv : ∀ e₁ d₁ e₂ d₂, IsSimpleZeroOffCusps A₃ e₁ d₁ → LiesOverPoint₃ A d d₁ → IsSimpleZeroOffCusps A₃ e₂ d₂ → LiesOverPoint₃ A d d₂ → ∃ δ ∈ A.J, ∀ b a, HasValueAtPoint₂ A₃ b d₁ a → HasValueAtPoint₂ A₃ (cj ℤ_[p] δ b) d₂ a := fun e₁ d₁ e₂ d₂ a b c f => by
      have on : ∀ a : ℂ_[p], X.res 1 • a = a := fun a => by rw [map_one]; exact instMulSemiringActionAbsGaloisPadicComplex.one_smul a
      simpa only [on, map_one X.χ, Units.val_one, one_smul, mul_one] using (ly p X p2 A e d A₃ e₁ d₁ z (hz_le p2 l₂ l₃) a b).2 1 e₂ d₂ s₃ c f (curveStabilizer A).one_mem (curveStabilizer A₃).one_mem rfl rfl (on _)
    obtain ⟨γ, g1, g2⟩ := mv _ _ _ _ z' (liesOverPoint_trans l₂ y₂ y') z₃ y₃
    obtain ⟨β, b1, b2⟩ := mv _ _ _ _ z₃ y₃ z' (liesOverPoint_trans l₂ y₂ y')
    have j := mul_mem (mul_mem b1 m) g1
    have nm := s₂ _ (normalizes_of_mem_group j) (jt _ j)
    refine ⟨(β * δ * γ, ρ), ⟨⟨nm, u, u0, fun b a o => ?_⟩, j⟩, rfl⟩
    obtain ⟨c, q⟩ := exists_hasValueAtPoint_of_isSimpleZeroOffCusps p2 z₂ (hom_conjAction_normalizer o.choose_spec.1.2.2.1 nm)
    have := b2 _ _ (k _ _ (g2 _ _ (hasValueAtPoint_indicator_of_liesOverPoint p2 ly z₂ l₃ z' y' o)))
    rw [← cj_mul₂, ← cj_mul₂, show cj ℤ_[p] (β * δ * γ) (Set.indicator A₃.J b) = Set.indicator A₃.J (cj ℤ_[p] (β * δ * γ) b) from funext fun s => by
      classical exact if_congr (classModule_conj_mem_J_iff (s₃ _ j)) rfl rfl] at this
    exact Az_unique p2 (hasValueAtPoint_indicator_of_liesOverPoint p2 ly z₂ l₃ z' y' q) this ▸ q
  obtain ⟨S, fS, hS⟩ := (levelsRanksParameters_holds p X p2 A).2.2.1
  obtain ⟨U, hU⟩ := exists_openSubgroup_res_lift_stabilizer sh.2.2.2.1.2.1.1.1 ((fS.insert (d.τ 1)).insert d.b)
  let M := N ⊓ U.toSubgroup.normalCore
  have cj' : ∀ γ ∈ M, ∀ τ ∈ H, γ * τ * γ⁻¹ ∈ H := fun γ m τ r => Subgroup.mem_iInf.2 fun x => by
    obtain ⟨⟨δ, τ⟩, ⟨a, b⟩, rfl⟩ := Subgroup.mem_iInf.1 r x
    obtain ⟨⟨A₂, e₂, d₂⟩, z₂, l₂, y₂, s₂⟩ := x
    obtain ⟨g, g1, -, rfl⟩ := hU γ (U.toSubgroup.normalCore_le m.2)
    have nm := hS g (Fx_le_Fx_of_subset (by grind) g1)
    have gt := mem_Fx_iff_forall_apply_eq.1 g1 (d.τ 1) (by simp)
    obtain ⟨β, b1, b2⟩ := (ly p X p2 A e d A₂ e₂ d₂ z l₂ z₂ y₂).2 g e₂ d₂ (fun s j => s₂ s (normalizes_of_mem_group j) (jt s j)) z₂ y₂ nm (s₂ g nm gt) gt (mem_Fx_iff_forall_apply_eq.1 g1 _ (by simp)) (n4 _ m.1)
    have k : (β * g, X.res g) ∈ hzG p2 z₂ := ⟨normalizes_mul₂ (s₂ β (normalizes_of_mem_group b1) (jt β b1)) (s₂ g nm gt), zC p (X.χ g)⁻¹.1, ((X.χ g)⁻¹.isUnit.map (zC p)).ne_zero, fun b a o => by
      simpa only [smul_smul, Units.inv_mul, one_smul] using Az_smul p2 (b2 b a o) (X.χ g)⁻¹.1⟩
    exact ⟨_, ⟨(prod_subgroup_pow_mem_and_conj_mem a).2 k, ((normalizes_mul₂ (normalizes_of_mem_group b1) nm).1 δ).2 b⟩, rfl⟩
  have cM : IsClosed (M : Set (padicAbsGaloisGroup p)) := n2.inter (U.toSubgroup.normalCore_isClosed U.isClosed)
  have nM : M.Normal := inferInstance
  have sM : Birational₂.IsSubnormalUpToFiniteIndex 1 M := ⟨cM, ⊤, le_top, .inr inferInstance, rfl⟩
  have b0 : H ⊓ M = ⊥ := by_contra fun o => by
    obtain ⟨A₁, l₁, k⟩ := n5 2 _ (inf_le_right.trans inf_le_left) ⟨cH.inter cM, M, inf_le_right, .inr ⟨fun τ r γ => ⟨cj' γ γ.2 τ r.1, (γ * τ * γ⁻¹).2⟩⟩, sM⟩ o
    obtain ⟨A₂, l₂, s₂⟩ := exists_le_normalized_by_fixing_transcendental p2 sh.1 l₁
    have l := hz_le p2 l₁ l₂
    obtain ⟨e₂, d₂, z₂, y₂⟩ := exists_Zo_Ly_of_Le p2 lf z l
    exact hzK_relIndex_ne_zero p2 z₂ l (Subgroup.relIndex_eq_zero_of_le_right (inf_le_left.trans (iInf_le _ (⟨⟨A₂, e₂, d₂⟩, z₂, l, y₂, s₂⟩ : I))) (k A₂ e₂ d₂ l₂ z₂ y₂ _ fun σ => (mem_hzK_iff_Rz p2 z₂ σ).1))
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨σ, s1, -, s2⟩ := (sm p p2).2.1 M ((sm p p2).1 N M n3 fun o => U.toSubgroup.normalCore.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero ((Subgroup.inf_relIndex_left _ _).symm.trans o))) cM
  refine Birational₂.subnormalCentralizerTrivial_holds p ℚ_[p] (Qb p) (.inr ⟨.refl _⟩) 1 M ρ sM (fun o => s2 (o.le s1)) fun γ m => ?_
  have : ρ * (γ * ρ⁻¹ * γ⁻¹) = 1 := b0.le ⟨mul_mem rH (cj' γ m _ (inv_mem rH)), show _ ∈ M by simpa only [mul_assoc] using mul_mem (nM.conj_mem γ m ρ) (inv_mem m)⟩
  exact commutatorElement_eq_one_iff_commute.1 (by simpa only [commutatorElement_def, mul_assoc] using this)
end ProPGrothendieck.CurvesOverTowers
