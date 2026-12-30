import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.UpperBound
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.JoinsOfFiltrations
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.ModularDescent

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
def FiniteRankModule.md {k S V ν : Type} [CommRing k] [CommRing S] [Fintype ν] [DecidableEq ν] {y : MvPolynomial V k →+* S} (ψ : FiniteRankModule (y.comp C) ν) : PolynomialModuleStructure V k ν :=
  { ψ.1.comp y with commutes' := fun r => (ψ.2 r).trans (Algebra.algebraMap_eq_smul_one r).symm }
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {V : Type} [Fintype V] [DecidableEq V] {ι κ β ν ν' μ : ExponentialSizeIndexSets b}
  {c : Cov R V β} {S : UltrafilterModuleSystem b R G} {e e' r : BoxSides b V} {Ψ : c.CoverModuleFamily ν} {Ψ' : c.CoverModuleFamily ν'} {a a' : S.N ((ι.mul β).mul e.ix)} {F F' : c.FamiliesOverIndex S ι} {s s' : S.N (ι.mul ν)}
  {u u' : S.X ((ι.mul β).mul e.ix)} {z z' : S.X (ι.mul ν)} {t : ℝ}
namespace Cov
section
variable {j : ℕ} {ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {M : FiniteLengthSystem.{0} (R j)} {e : V → ℕ}
  {ψ : FiniteRankModule (c.o j) ν} {w : M.Sub ((ι × β.ι j) × ExponentBox₅ e)}
variable (c j ι) in
def Fr : Matrix ι (ι × β.ι j) (c.S j) := rowS ι (·.1) fun x => c.fr j x.2
theorem gen_eq : c.gen j ι e = c.Fr j ι * (Vl.gen _ _ e).map (c.y j) := Matrix.ext fun i x => by
  rw [Matrix.mul_apply, Finset.sum_eq_single x.1 (fun _ _ z => by simp [Vl.gen, z]) (by simp)]
  simp [gen, Fr, rowS, Vl.gen]
theorem valueSubmodule_gen : ValueSubmodule (c.gen j ι e) w ψ = (Vl.Val (Vl.gen _ _ e) w ψ.md).map (atS ψ (c.Fr j ι)) := by
  rw [Sub.map_map, show atM ψ.md (Vl.gen _ _ e) = atS ψ ((Vl.gen _ _ e).map (c.y j)) from rfl, ← evalOnModule_mul, gen_eq]
theorem fr_mul {θ : Matrix (κ × β.ι j) (ι × β.ι j) (MvPolynomial V (R j))} {t : Matrix κ ι (c.S j)}
    (h : ∀ k i x, t k i * c.fr j x = ∑ x', c.y j (θ (k, x') (i, x)) * c.fr j x') : atS ψ (c.Fr j κ) * atM ψ.md θ = atS ψ t * atS ψ (c.Fr j ι) := by
  rw [show atM ψ.md θ = atS ψ (θ.map (c.y j)) from rfl, ← evalOnModule_mul, ← evalOnModule_mul]
  refine congrArg _ (Matrix.ext fun k x => ?_)
  simpa [Matrix.mul_apply, Fr, rowS, Fintype.sum_prod_type, mul_comm] using (h k x.1 x.2).symm
theorem valueSubmodule_map_mulCoeff {θ : Matrix (κ × β.ι j) (ι × β.ι j) (MvPolynomial V (R j))} {t : Matrix κ ι (c.S j)} {d : V → ℕ}
    (h : ∀ k i x, t k i * c.fr j x = ∑ x', c.y j (θ (k, x') (i, x)) * c.fr j x') (g : ∀ i s v, (θ i s).degreeOf v ≤ d v)
    (z : w ≤ vanishingOnSubmodule M fun s => ¬∀ v, s.2 v < e v - d v) : ValueSubmodule (c.gen j κ e) (w.map (truncatedMulMatrix e e θ) : M.Sub _) ψ = (ValueSubmodule (c.gen j ι e) w ψ).map (atS ψ t) := by
  rw [valueSubmodule_gen, valueSubmodule_gen, value_map_truncatedMul g z, Sub.map_map (atS _ _), fr_mul h, ← Sub.map_map]
theorem valueSubmodule_iSup_le {J : Type} {θ : Matrix κ ι (c.S j)} {x : J → M.Sub ι} {Y} (h : ∀ i, ValueSubmodule θ (x i) ψ ≤ Y) : ValueSubmodule θ (⨆ i, x i) ψ ≤ Y := pi_map_le fun q =>
  Sub.map_le_iff.2 (iSup_le fun i => Sub.map_le_iff.1 ((le_pi_map (S := fun _ => x i) _ q).trans (h i)))
theorem ind (h : ∀ p : β.ι j → _, ∑ i, c.y j (p i) * c.fr j i = 0 → p = 0) (e : V → ℕ) :
    Ind (c.o j) fun x : β.ι j × ExponentBox₅ e => c.fr j x.1 * c.y j (monomial (mon x.2) 1) := fun q z => _root_.funext fun x => by
  have := h (fun i => ∑ m, monomial (mon m) (q (i, m))) (Eq.trans (by
    simp only [Fintype.sum_prod_type, map_sum, Finset.sum_mul, RingHom.comp_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm (c.fr j i), ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]) z)
  simpa [coeff_sum, coeff_monomial, mon_inj] using congrArg (fun p : MvPolynomial V (R j) => p.coeff (mon x.2)) (congrFun this x.1)
end
variable (c) in
def Nice : Prop := ∀ j, Dom (c.o j) ∧ ∀ p : β.ι j → _, ∑ i, c.y j (p i) * c.fr j i = 0 → p = 0
theorem Nice.rk (N : c.Nice) {j} {F : FamilyByValues (ι.ι j) (S.M j) (c.o j)} {x : (S.M j).Sub (((κ.mul β).mul e.ix).ι j)} {r : ℝ}
    (h : ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (ψ : FiniteRankModule (c.o j) ν), lg (F.Φ ψ) + lg (ValueSubmodule (c.gen j _ _) x ψ) ≤ r * card ν) :
    F.Rk (r - lg x / card (((κ.mul β).mul e.ix).ι j) * card (κ.ι j)) := by
  haveI := e.ix.ne j
  have := (N j).1.rk (S.a j) (ind (N j).2 (e.e j)) (p := fun s : (κ.ι j × β.ι j) × ExponentBox₅ (e.e j) => s.1.1) (q := fun s => (s.1.2, s.2))
    (fun a c h => by simp only [Prod.ext_iff] at h ⊢; tauto) h
  have := (κ.pos j).ne'
  convert ‹F.Rk _› using 2
  simp only [card_prod, Nat.cast_mul]; field_simp
theorem cl_sup {y y' : S.SubobjectSequence ι} : cl ι (fun j => y j ⊔ y' j) = cl ι y ⊔ cl ι y' :=
  (congrArg _ (_root_.funext fun _ => S.e.symm.map_sup _ _)).trans (SupHomClass.map_sup (S.U ι).cls _ _)
variable (Ψ F) in
abbrev vc : S.N (ι.mul ν) := cl (ι.mul ν) fun j => (F j).Φ (Ψ.at j)
theorem Gd.val_Φ (g : c.Gd e a F) (Ψ : c.CoverModuleFamily ν) : val (vc Ψ F) ≤ val a :=
  let ⟨_, _, _, l, k⟩ := g; val_cl_le l (k.mono fun _ k => (k.2 _ _).trans_eq (by rw [card_prod, Nat.cast_mul, mul_assoc]))
theorem Gd.two (N : c.Nice) (g : c.Gd e a F) (g' : c.Gd e a' F') : c.Gd e (a ⊔ a') fun j => (F j).two (F' j) := by
  obtain ⟨w, f, rfl, l, k⟩ := g
  obtain ⟨w', f', rfl, l', k'⟩ := g'
  refine ⟨_, _, cl_sup, ((l.add l').sub (cl_val fun j => w j ⊓ w' j)).mono_right (congrArg 𝓝 (by rw [cl_inf]; linarith [ValLat.modular (cl _ w) (cl _ w')])).le,
    (k.and k').mono fun j ⟨k, k'⟩ => ⟨fun _ _ _ ψ => valueSubmodule_sup.trans_le (sup_le_sup (k.1 _ _) (k'.1 _ _)), ?_⟩⟩
  rw [sub_mul]
  exact N.rk fun _ _ _ ψ => (add_le_add le_rfl (sub_length_mono (le_inf ((valueSubmodule_mono inf_le_left).trans (k.1 _ ψ)) ((valueSubmodule_mono inf_le_right).trans (k'.1 _ ψ))))).trans
    ((length_modular₂ _ _).trans_le (by linarith [k.2 _ ψ, k'.2 _ ψ]))
theorem Gd.has (N : c.Nice) (Ψ : c.CoverModuleFamily ν) (g : c.Gd e a F) {y} (h : ∀ᶠ j in (b.U : Filter ℕ), (F j).Has (c.gen j _ _) (y j)) : cl _ y ≤ a := by
  obtain ⟨w, f, rfl, l, k⟩ := g
  refine sup_eq_left.1 (ValLat.eq_of_le_of_val_le le_sup_left ?_).symm
  rw [← cl_sup]
  refine val_cl_le l ((k.and h).mono fun j ⟨k, h⟩ => ?_)
  have := (sub_length_nonneg _).trans (N.rk (F := .cst _ ⊥) (ι := ι) (x := w j ⊔ y j) (fun _ _ _ ψ => (add_le_add (length_copies_eq_card_mul.trans (by rw [length_bot₂, mul_zero])).le
    ((sub_length_mono (valueSubmodule_sup.trans_le (sup_le (k.1 _ ψ) (h _ ψ)))).trans (k.2 _ ψ))).trans_eq (zero_add _)) _ (Ψ.at j))
  rw [← sub_mul, mul_nonneg_iff_of_pos_right (ν.pos j), mul_nonneg_iff_of_pos_right (ι.pos j), sub_nonneg] at this
  exact (div_le_iff₀ (ExponentialSizeIndexSets.pos _ j)).1 this
variable (Ψ) in
def TwoModulesRelated (a : S.N ((ι.mul β).mul e.ix)) (s : S.N (ι.mul ν)) : Prop := val s = val a ∧ ∃ F, c.Gd e a F ∧ vc Ψ F = s
theorem Gd.fl (g : c.Gd e a F) (l : s ≤ vc Ψ F) (h : val a ≤ val s) : TwoModulesRelated Ψ a s :=
  have := ValLat.eq_of_le_of_val_le l ((g.val_Φ Ψ).trans h); ⟨le_antisymm (this ▸ g.val_Φ Ψ) h, F, g, this.symm⟩
theorem TwoModulesRelated.sup (N : c.Nice) (h : TwoModulesRelated Ψ a s) (h' : TwoModulesRelated Ψ a' s') : val (s ⊔ s') ≤ val (a ⊔ a') := by
  obtain ⟨-, F, g, rfl⟩ := h
  obtain ⟨-, F', g', rfl⟩ := h'
  exact (congrArg val cl_sup).ge.trans ((g.two N g').val_Φ Ψ)
theorem Gd.le (N : c.Nice) (g : c.Gd e a F) (l : a ≤ a') (h : TwoModulesRelated Ψ a' s) : vc Ψ F ≤ s := by
  obtain ⟨v, F', g', rfl⟩ := h
  have := (g.two N g').val_Φ Ψ
  rw [sup_eq_right.2 l, ← v] at this
  exact sup_eq_right.1 (ValLat.eq_of_le_of_val_le le_sup_right ((congrArg val cl_sup).ge.trans this)).symm
theorem TwoModulesRelated.mono (N : c.Nice) (h : TwoModulesRelated Ψ a s) (l : a ≤ a') (h' : TwoModulesRelated Ψ a' s') : s ≤ s' := let ⟨_, _, g, p⟩ := h; p ▸ g.le N l h'
theorem TwoModulesRelated.both (N : c.Nice) (h : TwoModulesRelated Ψ a s) {y} (h' : TwoModulesRelated Ψ' a y) : ∃ F, c.Gd e a F ∧ vc Ψ F = s ∧ vc Ψ' F = y := by
  obtain ⟨-, F, g, p⟩ := id h
  obtain ⟨-, F', g', p'⟩ := id h'
  have k := sup_idem a ▸ g.two N g'
  exact ⟨_, k, le_antisymm (k.le N le_rfl h) (p.ge.trans (UltrafilterModuleSystem.cl_mono (.of_forall fun _ => le_sup_left))),
    le_antisymm (k.le N le_rfl h') (p'.ge.trans (UltrafilterModuleSystem.cl_mono (.of_forall fun _ => le_sup_right)))⟩
theorem rat_one (h : ∀ q : ℚ, ∃ s, TwoModulesRelated Ψ (u.step q) s) {y} (hy : cl _ y = u.step t) {ε : ℝ} (p : 0 < ε) : ∃ (F : c.FamiliesOverIndex S ι) (w : S.SubobjectSequence ((ι.mul β).mul e.ix)),
    ∀ᶠ j in (b.U : Filter ℕ), ((F j).Has (c.gen j _ _) (w j) ∧ (F j).Rk ((val (u.step t) + (ε + ε)) * card (ι.ι j))) ∧
      |lg (y j) - lg (y j ⊓ w j)| ≤ ε * card (((ι.mul β).mul e.ix).ι j) ∧ val (u.step t) - ε < lg ((F j).Φ (Ψ.at j)) / card ((ι.mul ν).ι j) := by
  obtain ⟨c', l, n⟩ := left_near u t p
  obtain ⟨q, i, i'⟩ := exists_rat_btwn l
  obtain ⟨_, v, F, ⟨w, f, a, tf, k⟩, o⟩ := h q
  rw [ValLat.rel, inf_eq_right.2 (u.anti l.le)] at n
  have A : val (u.step q) < val (u.step t) + (ε + ε) := by linarith [ValLat.val_mono (u.anti i.le)]
  have B : val (u.step t) - ε < val (vc Ψ F) := by rw [o, v]; linarith [ValLat.val_mono (u.anti i'.le)]
  exact ⟨F, w, ((k.and (tf.eventually_lt_const A)).mono fun j k => ⟨k.1.1, fun _ _ _ ψ => (k.1.2 _ ψ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right k.2.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))⟩).and
      ((ExponentialSizeIndexSets.Lil.iff.1 (UltrafilterModuleSystem.cl_le_iff.1 (hy.trans_le ((u.anti i'.le).trans a.ge))) _ p).and ((cl_val _).eventually_const_lt B))⟩
theorem exists_related_of_rat (h : ∀ q : ℚ, ∃ s, TwoModulesRelated Ψ (u.step q) s) (t) : ∃ s, TwoModulesRelated Ψ (u.step t) s := by
  obtain ⟨y, hy⟩ := cl_surj (u.step t)
  choose F w k using fun K : ℕ => rat_one h hy (Nat.one_div_pos_of_nat (n := K))
  obtain ⟨ρ, T, d⟩ := (slow_top.and (slow_diag k)).exists
  have z : Tendsto (fun j => 1 / ((ρ j : ℝ) + 1)) b.U (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp T
  have d := d.mono fun j d => d _ le_rfl
  have A : cl ((ι.mul β).mul e.ix) (fun j => y j ⊓ w (ρ j) j) = u.step t := (le_antisymm (UltrafilterModuleSystem.cl_mono (.of_forall fun _ => inf_le_left)) (UltrafilterModuleSystem.cl_le_iff.2 (ExponentialSizeIndexSets.Lil.iff.2
    fun ε q => (d.and (z.eventually_lt_const q)).mono fun j a => by
      rw [inf_left_idem]; exact a.1.2.1.trans (mul_le_mul_of_nonneg_right a.2.le (Nat.cast_nonneg _))))).trans hy
  have z₁ := (z.add z).const_add (val (u.step t))
  have z₂ := z.const_sub (val (u.step t))
  rw [add_zero, add_zero] at z₁
  rw [sub_zero] at z₂
  have g : c.Gd e (u.step t) fun j => F (ρ j) j := ⟨_, _, A, z₁, d.mono fun j d => ⟨fun _ _ _ ψ => (valueSubmodule_mono inf_le_right).trans (d.1.1 _ ψ), d.1.2⟩⟩
  exact ⟨_, g.fl le_rfl (le_of_tendsto_of_tendsto z₂ (cl_val _) (d.mono fun j d => d.2.2.le))⟩
theorem val_ex (N : c.Nice) (f : c.Fam S e u) (h : ∀ q : ℚ, ∃ F, c.Gd e (u.step q) F ∧ val (u.step q) ≤ val (vc Ψ F)) : ∃ z, Val Ψ u z := by
  choose s k using exists_related_of_rat fun q => let ⟨_, g, l⟩ := h q; ⟨_, g.fl le_rfl l⟩
  obtain ⟨z, rfl⟩ := fil_ex (s := s) (S.mass_N.trans S.mass_N.symm) (fun _ _ l => (k _).mono N (u.anti l) (k _)) fun t => (k t).1
  exact ⟨z, f, k⟩
theorem Val.fl (h : Val Ψ u z) (t) : TwoModulesRelated Ψ (u.step t) (z.step t) := h.2 t
theorem Val.lip (N : c.Nice) (h : Val Ψ u z) (h' : Val Ψ u' z') : dist z z' ≤ dist u u' :=
  PeriodBoundGradedLattices.joinProperty_holds _ _ _ _ (S.mass_N.trans S.mass_N.symm) (fun t => (h.2 t).1) (fun t => (h'.2 t).1) fun _ _ => (h.fl _).sup N (h'.fl _)
theorem Val.nrm (h : Val Ψ u z) : nrm z = nrm u :=
  (norm_le_of_val_step_eq (S.mass_N.trans S.mass_N.symm) fun t => (h.2 t).1).antisymm (norm_le_of_val_step_eq (S.mass_N.trans S.mass_N.symm) fun t => (h.2 t).1.symm)
theorem colength_vanishingOnSubmodule_little {d : ℕ → V → ℕ} (s : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ v, (d j v : ℝ) ≤ ε * e.e j v) :
    (ι.mul e.ix).Lil fun j => card ((ι.mul e.ix).ι j) - lg (vanishingOnSubmodule (S.M j) fun s : ι.ι j × ExponentBox₅ (e.e j) => ¬∀ v, s.2 v < e.e j v - d j v) :=
  ((share s).mul ι).2.of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_le_card (S.mass j) _), by
    have := card_le_length_vanishingOnSubmodule (S.mass j) (B := fun s : ι.ι j × ExponentBox₅ (e.e j) => ¬∀ v, s.2 v < e.e j v - d j v)
      (f := fun x : ι.ι j × ExponentBox₅ fun v => e.e j v - d j v => (x.1, fun v => (x.2 v).castLE (Nat.sub_le _ _))) (fun x y h =>
        Prod.ext (Prod.ext_iff.1 h).1 (_root_.funext fun v => Fin.castLE_injective (Nat.sub_le _ _) (congrFun (Prod.ext_iff.1 h).2 v))) fun a z => z fun v => (a.2 v).2
    simp only [card_prod, card_pi, Fintype.card_fin, Nat.cast_mul] at this ⊢
    linarith⟩)
theorem Good.deg (g : c.Good e) : ∃ d : ℕ → V → ℕ, (∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ v, (d j v : ℝ) ≤ ε * e.e j v) ∧
    ∀ j i x x' v, (c.a j i x x').degreeOf v ≤ d j v := by
  choose p m h using fun j v => Finset.exists_max_image Finset.univ (fun p : Option (β.ι j) × β.ι j × β.ι j => (c.a j p.1 p.2.1 p.2.2).degreeOf v) Finset.univ_nonempty
  exact ⟨_, fun ε z => eventually_all.2 fun v => (g.1 (fun j => (p j v).1) ε z).mono fun j a => a _ _ v, fun j i x x' v => h j v (i, x, x') (Finset.mem_univ _)⟩
theorem CoverFamilyCondition.fam (N : c.Nice) (Ψ : c.CoverModuleFamily ν) (h : c.CoverFamilyCondition e u) (g : c.Good e) (m : S.Mod e u) : c.Fam S e u := ⟨g, m, into_iff.2 fun t => by
  obtain ⟨d, s, D⟩ := g.deg
  obtain ⟨F, k⟩ := h t
  obtain ⟨w, _, p, -, l⟩ := id k
  refine ⟨_, _, ((UltrafilterModuleSystem.cl_top (colength_vanishingOnSubmodule_little s)).trans p).ge, k.has N Ψ (y := fun j => ⨆ i, (w j ⊓ vanishingOnSubmodule (S.M j) fun s => ¬∀ v, s.2 v < e.e j v - d j v).map
    (truncatedMulMatrix (e.e j) (e.e j) ((1 : Matrix (ι.ι j) (ι.ι j) (MvPolynomial V (R j))) ⊗ₖ c.a j i))) (l.mono fun j l _ _ _ ψ => valueSubmodule_iSup_le fun i => ?_), .of_forall ?_⟩
  · refine (valueSubmodule_map_mulCoeff (t := diagonal fun _ => c.h j * i.elim 1 (c.fr j)) (fun k k' x => ?_) (fun x y v => ?_) inf_le_right).trans_le ?_
    · by_cases q : k = k' <;> simp [q, c.a_eq]
    · by_cases q : x.1 = y.1 <;> simp [q, D, one_apply]
    · rw [evalOnModule_diagonal_eq_kronecker]; exact (Sub.map_mono _ ((valueSubmodule_mono inf_le_left).trans (l.1 _ ψ))).trans ((F j).self _)
  · rintro j ⟨_, _⟩ ⟨rfl, i, rfl⟩
    rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, rnR, (S.a j).one]
    exact le_iSup_of_le i le_rfl⟩
end Cov

end TranscendenceDegreeOne.E
