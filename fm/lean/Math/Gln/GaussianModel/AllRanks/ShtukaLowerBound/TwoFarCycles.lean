import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Preliminaries
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.FarCycle.VolumeGrowth
import Gln.GaussianModel.AllRanks.CountingFunctions.Heights

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Grand.Count FarHeightComposite
open scoped Classical

section
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {H : Count.Sizes k} {X : Sys Ω} {b : ℝ}

theorem tilt_sysMap (h : Height k ⊤) (σ : SitedFieldEmbedding Ω Ω) (X T) : h.tilt (sysMap σ X) T = tiltHt T (h.emb (σ (X.source ⊓ X.kernel))) / X.rank :=
  (h.tilt_sys (N := σ X.source) (A := σ X.kernel) trivial trivial T).trans (by simp [Sys.rank])

theorem size_of_forall (x : X.Over k ⊤) (z : ∀ h ∈ H, Count.Sizes.Size {h} X b) : H.Size X (#H * b) :=
  .of_size x fun h m => (z h m).size (mem_singleton_self h)

end

variable {L : Lin} [World L] [Arith L] {n m : ℕ} [HasField n] {R t : ℝ}

section
variable [NeZero n] (μ : Mirror (matrices L) n) (X : Sys (Sht (matrices L) n)) {ι : Type} [Finite ι] {A : (Sht (matrices L) n).Sub ι}

theorem mirror_const : Sht.consts _ n A → μ A = A := by rintro ⟨C, -, rfl⟩; exact μ.map_const C
omit [NeZero n] in
theorem act_const (g) : Sht.consts _ n A → Sht.act _ g A = A := by rintro ⟨C, -, rfl⟩; exact Sht.act_const C g

theorem mirror_flow (t) : sysMap μ.emb ((Sht.scaling _ n).flow t X) = (Sht.scaling _ n).flow t (sysMap μ.emb X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [μ.map_flow]

theorem widen_mirror (p : 0 < R) : sysMap (Sht.act _ (widen n R).1) (sysMap μ.emb X) =
    sysMap μ.emb ((Sht.scaling _ n).flow (R ^ n) (sysMap (Sht.act _ (widen n R⁻¹).1) X)) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [μ.act_apply _ (widen n R).2, absDet_widen p, inverseTransposeOverField_widen p]

def IsFinite : Prop := ∀ S : Finset (FarHeightComposite L n), ∃ b, (heights S).Size X b

variable {X} {Y : Sys (Sht (matrices L) n)}

theorem IsFinite.over (x : IsFinite X) : X.Over (Sht.consts _ n) ⊤ := (x ∅).choose_spec.over
theorem IsFinite.mul (x : IsFinite X) (y : IsFinite Y) : IsFinite (X * Y) := fun S => ⟨_, (x S).choose_spec.mul (y S).choose_spec⟩
theorem IsFinite.pow (x : IsFinite X) (p : ℕ) : IsFinite (X ^ p) := fun S => ⟨_, (x S).choose_spec.pow p⟩
theorem IsFinite.flow (x : IsFinite X) (p : 0 < t) : IsFinite ((Sht.scaling _ n).flow t X) := fun S => ⟨_, (x S).choose_spec.flow scales_heights p⟩

theorem IsFinite.prod {α : Type*} {s : Finset α} {X : α → Sys (Sht (matrices L) n)} (x : ∀ j, IsFinite (X j)) : IsFinite (∏ j ∈ s, X j) :=
  fun S => ⟨_, .prod fun j _ => (x j S).choose_spec⟩

theorem isFinite_sys {A : (Sht (matrices L) n).Sub Unit} (o : (sys ⊤ A).Over (Sht.consts _ n) ⊤) (b : ∀ s : FarHeightComposite L n, Bdl (s.emb A)) : IsFinite (sys ⊤ A) :=
  fun _ => ⟨_, .of_ht o (forall_heights.2 fun s _ => b s)⟩

end

def Densities.nat : Densities := ⟨hyperfilter ℕ, Nat.hyperfilter_le_atTop, fun i => i + 1, by simp,
  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).mono_left Nat.hyperfilter_le_atTop⟩

def masses : Seminorm ℝ (Exponent n) := mass.comp Exponent.incl + mass.comp (Exponent.incl ∘ₗ Exponent.exponentFieldMirror)

theorem masses_apply (φ : Exponent n) : masses φ = mass φ.val + mass φ.exponentFieldMirror.val := rfl

def edges (e : Fin m → Exponent n) (R : ℝ) : Fin m ⊕ Fin m → Exponent n := Sum.elim (fun j => stretch R (e j)) fun j => (stretch 1 (e j)).exponentFieldMirror

theorem masses_edges (e : Fin m → Exponent n) : ∃ b, ∀ R ≥ 1, ∀ j, masses (edges e R j) ≤ b := by
  refine (Finite.exists_le fun j => masses (Sum.elim e (fun j => (stretch 1 (e j)).exponentFieldMirror) j)).imp fun b h R one j => le_trans ?_ (h j)
  obtain j | j := j
  · simp only [edges, Sum.elim_inl, masses_apply, mass_stretch (one_pos.trans_le one), mass_mirror_stretch (one_pos.trans_le one)]
    grw [div_le_self (apply_nonneg ..) (one_le_pow₀ one)]
  · rfl

namespace FarData
variable [NeZero n] (F : FarData L n m) (μ : Mirror (matrices L) n)

def lines₂ : Finset (FarHeightComposite L n) := univ.image fun i => second (F.H .nat i)
def lines₁ : Finset (FarHeightComposite L n) := univ.image fun i => first μ (F.H .nat i)
def lines : Finset (FarHeightComposite L n) := F.lines₂ ∪ F.lines₁ μ

theorem mem_lines₂ (i) : second (F.H .nat i) ∈ F.lines₂ := mem_image_of_mem _ (mem_univ i)
theorem mem_lines₁ (i) : first μ (F.H .nat i) ∈ F.lines₁ μ := mem_image_of_mem _ (mem_univ i)
theorem lines₂_subset : F.lines₂ ⊆ F.lines μ := subset_union_left
theorem lines₁_subset : F.lines₁ μ ⊆ F.lines μ := subset_union_right

theorem forall_lines {P : _ → Prop} (a : ∀ i, P (second (F.H .nat i))) (b : ∀ i, P (first μ (F.H .nat i))) : ∀ s ∈ F.lines μ, P s :=
  forall_mem_union.2 ⟨forall_mem_image.2 fun i _ => a i, forall_mem_image.2 fun i _ => b i⟩

theorem size_le {φ : Exponent n} {b} (l : masses φ ≤ b) : ∀ s ∈ F.lines μ, (s.ρ φ).Size (F.c⁻¹ * b) 0 :=
  have := F.pos
  F.forall_lines μ (fun i => (F.size _ i φ).mono (by grw [← l]; gcongr; simp [masses_apply]) le_rfl)
    fun i => (F.size _ i φ.exponentFieldMirror).mono (by grw [← l]; gcongr; simp [masses_apply]) le_rfl

theorem gains_mirror {V N} (g : (FarHeightComposite.heights F.lines₂).Gains m N (sysMap μ.emb V) t) (v : V.Over (Sht.consts _ _) ⊤) :
    (FarHeightComposite.heights (F.lines₁ μ)).Gains m (N + m) V t := by
  refine ⟨v, g.pos, fun {X Λ K T} x p full two T0 size => ?_⟩
  have e := hull_sysMap (σ := μ.emb) fun _ => mirror_const μ
  rw [← e, map_mul]
  refine g.le (over_sysMap (fun _ => mirror_const μ) x) p (by rwa [e]) two T0 (le_trans ?_ size)
  have u : (FarHeightComposite.heights F.lines₂).tilt (sysMap μ.emb X) T ≤ ∑ _ : Fin m, (FarHeightComposite.heights (F.lines₁ μ)).tilt X T := by
    rw [Count.Sizes.tilt, FarHeightComposite.heights, lines₂, image_image]
    exact (sum_image_le_of_nonneg fun h _ => h.tilt_nonneg _ T0.le).trans (sum_le_sum fun i _ =>
      (tilt_sysMap ..).trans_le (Count.Sizes.le_tilt _ (mem_heights (F.mem_lines₁ μ i)) X T0.le))
  have w : (m + 1 : ℝ) ≤ K ^ m := by grw [← two]; exact_mod_cast m.lt_two_pow_self
  have z := (FarHeightComposite.heights (F.lines₁ μ)).tilt_nonneg X T0.le
  have K0 : 0 < K := by linarith
  grw [u, pow_add, mul_assoc, ← w]; gcongr; simp; nlinarith

variable [HasFarUnits (matrices L) n] [NeZero m] {ψ : Fin (m + 1) → Test (Fin n) ℝ}

theorem exists_gains_pow (rank : frank n = m + 1) (D : TameData L n) (σ σ' : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n))
    (inv : ∀ {ι : Type} [Finite ι] (A : Lin.Sub _ ι), σ (σ' A) = A ∧ σ' (σ A) = A ∧ (Sht.consts _ _ A → σ' A = A))
    (bdl : ∀ A : Lin.Sub _ Unit, D.T A → ∀ H : FarHeight (matrices L) n, Bdl (H.emb (σ A))) :
    ∃ (K : Fin m → Lin.Sub _ Unit) (N : ℕ), (∀ j, D.T (K j) ∧ (sys ⊤ (K j)).Over (Sht.consts _ _) ⊤) ∧ ∀ t > 0, ∃ p > (0 : ℕ), ∃ R ≥ (1 : ℝ), t ≤ R ^ n ∧
      (FarHeightComposite.heights F.lines₂).Gains m N ((Sht.scaling _ _).flow (t / (p * R ^ n)) (sysMap (Sht.act _ (widen n R).1) (sysMap σ (∏ j, sys ⊤ (K j)))) ^ p) t := by
  obtain ⟨ψ, simplex, z⟩ := exists_simplex n rank
  have one (R : ℕ) : (1 : ℝ) ≤ (R + 1) ^ n := one_le_pow₀ (by simp)
  let d := Densities.nat.stretch _ one
  have c0 := F.pos
  obtain ⟨K, G, tame, g, same, vol⟩ := (F.heights d).exists_big (Sht.rich_shtuka_constants ..) (F.ample d simplex) c0 (fun j ε e =>
      (HasFarUnits.out ⟨ψ j.succ - ψ 0, by simp [z], by simp [MeasureTheory.integral_sub, Test.integrable, simplex.integral]⟩ _ (half_pos e)
        (.range fun i => (F.H d i).sight) (Set.range_subset_iff.2 fun _ => .second _) (Set.finite_range _)).imp fun u h i =>
          ((second (F.H d i)).disc_map u _).trans_lt ((h _ ⟨i, rfl⟩).trans_lt (half_lt_self e)))
    (T := { Mem A := D.T (σ' A), top := by simp, inf a b := by simpa using D.T.inf a b, map a := by simpa using D.T.map a, comap a := by simpa using D.T.comap a })
    (fun _ _ A a => show D.T _ by rw [(inv A).2.2 a]; exact D.le a)
    (fun A ε e => let ⟨B, b, l⟩ := D.dense (σ' A) ε e; ⟨σ B, show D.T _ by rwa [(inv B).2.1], by rwa [← σ'.dist_eq, (inv B).2.1]⟩)
    fun A a i => (inv A).1 ▸ bdl _ a (F.H d i)
  obtain ⟨N, h⟩ := (F.heights .nat).gains_pow (Sht.rich_shtuka_constants ..) (fun i => mem_heights (F.mem_lines₂ i)) scales_heights one
    (fun _ _ a => by rwa [act_const _ a]) (fun R => F.near (R := R + 1) (by simp)) (.prod fun j _ => (tame j).2) (by positivity) g same vol
  refine ⟨fun j => σ' (K j), N, fun j => ⟨(tame j).1, by simpa using over_sysMap (fun A => (inv A).2.2) (tame j).2⟩, fun t t0 => ?_⟩
  obtain ⟨p, p0, h⟩ := h t t0
  obtain ⟨R, h, big⟩ := (h.and (Densities.nat.tendsto.eventually_ge_atTop t)).exists
  exact ⟨p, p0, R + 1, by simp, big.trans (le_self_pow₀ (Densities.one_le ..) (NeZero.ne n)), by simpa [inv] using h⟩

theorem gains_tame (rank : frank n = m + 1) (D : TameData L n) : ∃ N : ℕ, ∀ t ≥ 1, ∃ V, IsFinite V ∧ (FarHeightComposite.heights (F.lines μ)).Size V (N * t) ∧
    (FarHeightComposite.heights (F.lines μ)).Gains (m + m) N V t := by
  have bound {K : Fin m → _} (h : ∀ j, D.T (K j) ∧ (sys ⊤ (K j)).Over (Sht.consts _ _) ⊤) : ∃ b ≥ 0, ∀ R > 0, ∀ s > 0, ∀ p : ℕ,
      let V := (Sht.scaling _ _).flow s (sysMap (Sht.act _ (widen n R).1) (∏ j, sys ⊤ (K j))) ^ p; IsFinite V ∧
      ∀ i, Count.Sizes.Size {(second (F.H .nat i)).height} V (p * s * R ^ n * b) ∧ Count.Sizes.Size {(first μ (F.H .nat i)).height} V (p * s * b) := by
    choose f le using fun p : Fin m × Fin m => D.uniform μ (h p.1).1 (F.excess .nat p.2)
    obtain ⟨b, b0, big⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun p => eventually_ge_atTop (f p / exc ⊤ (K p.1)))).exists
    refine ⟨m * b, by positivity, fun R R0 s s0 p => ?_⟩
    have o (j) : (sys ⊤ (Sht.act _ (widen n R).1 (K j))).Over (Sht.consts _ _) ⊤ := by simpa using over_sysMap (fun _ => act_const (widen n R).1) (h j).2
    have e (j) : exc ⊤ (Sht.act _ (widen n R).1 (K j)) = exc ⊤ (K j) := by simp [excess_top_eq_card_sub_rk]
    simp only [map_prod (sysMap (Sht.act _ _)), sysMap_sys, Lax.map_top]
    have size (S : FarHeightComposite L n) {c} (c0 : 0 ≤ c) (i) (l : ∀ j, ht (S.emb (Sht.act _ (widen n R).1 (K j))) ≤ c * f (j, i)) :=
      ((Count.Sizes.Size.prod (H := {S.height}) (A := univ) (s := fun _ => c * b) fun j _ => (Count.Sizes.Size.of_ht (o j)
        (by simpa using! D.bdl (h j).1 (S.act _))).mono (by
          grw [← big (j, i), sum_singleton, e, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (l j) (exc_nonneg ..))).flow (by simpa using S.scales) s0).pow p
    exact ⟨((IsFinite.prod fun j => isFinite_sys (o j) fun S => D.bdl (h j).1 (S.act _)).flow s0).pow p, fun i =>
      ⟨(size (second (F.H .nat i)) (pow_pos R0 n).le i fun j => (le (j, i) R R0).1).mono (le_of_eq (by simp; ring)),
        (size (first μ (F.H .nat i)) zero_le_one i fun j => (le (j, i) R R0).2.trans (one_mul _).ge).mono (le_of_eq (by simp; ring))⟩⟩
  obtain ⟨K, N, tame, gains⟩ := F.exists_gains_pow rank D (.id _) (.id _) (by simp) fun _ a H => D.bdl a (second H)
  obtain ⟨K', N', tame', gains'⟩ := F.exists_gains_pow rank D μ.emb μ.symm.emb (fun _ => ⟨μ.apply_symm_apply _, μ.symm_apply_apply _, mirror_const _⟩) fun _ a H => D.bdl a (first μ H)
  obtain ⟨b, b0, size⟩ := bound tame
  obtain ⟨b', b0', size'⟩ := bound tame'
  obtain ⟨B, big⟩ := exists_nat_ge (#(FarHeightComposite.heights (F.lines μ)) * (b + b'))
  obtain ⟨C, mul⟩ := Count.Sizes.Gains.mul (k := Sht.consts (matrices L) n) m m (N + N' + m + B)
  refine ⟨B + C, fun t one => ?_⟩
  have t0 := one_pos.trans_le one
  obtain ⟨p, p0, R, R1, large, g⟩ := gains t t0
  obtain ⟨p', p0', R', R1', -, g'⟩ := gains' t t0
  have R0 := one_pos.trans_le R1
  have R0' := one_pos.trans_le R1'
  obtain ⟨v, size⟩ := size R R0 (t / (p * R ^ n)) (by positivity) p
  obtain ⟨v', size'⟩ := size' R'⁻¹ (by positivity) (t / p') (by positivity) p'
  rw [show ∀ X, sysMap (.id (Sht (matrices L) n)) X = X from Sys.sys_source] at g
  rw [widen_mirror μ _ R0', ← mirror_flow, ← map_pow, Scaling.flow_flow _ (by positivity) (by positivity), ← div_div, div_mul_cancel₀ _ (by positivity)] at g'
  have small (i) := (size i).2.mono (t := b) (mul_le_of_le_one_left b0 (by field_simp; exact large))
  refine ⟨_, v.mul v', (size_of_forall (b := t * b + t * b') (v.mul v').over (forall_heights.2 (F.forall_lines μ (fun i => ?_) fun i => ?_))).mono ?_,
    (mul _ _ _ _ _ t (Sht.rich_shtuka_constants ..) (heights_mono (F.lines₂_subset μ)) (heights_mono (F.lines₁_subset μ)) (g.mono le_rfl (by omega))
      ((F.gains_mirror μ g' v'.over).mono le_rfl (by omega)) ?_).mono le_rfl (C.le_add_left B)⟩
  · exact ((size i).1.mul (size' i).1).mono (by grw [inv_le_one_of_one_le₀ R1', one_pow]; exact le_of_eq (by field_simp))
  · exact ((small i).mul (size' i).2).mono (by field_simp; nlinarith)
  · grw [← B.le_add_right C, ← big]; exact le_of_eq (by ring)
  · grw [(size_of_forall v.over (forall_heights.2 (forall_mem_image.2 fun i _ => small i) : ∀ h ∈ FarHeightComposite.heights (F.lines₁ μ), _)).le t0.le, ← B.le_add_left, ← big]
    gcongr; exacts [heights_mono (F.lines₁_subset μ), by linarith]

omit [HasFarUnits (matrices L) n]
variable {e : Fin m → Exponent n} (simplex : IsSimplex ψ) (eq : ∀ j, (e j).val = ψ j.succ - ψ 0)
include simplex eq
local notation "𝕜" => Sht.consts (matrices L) n
local notation "φ" => Sht.scaling (matrices L) n

theorem gains_stretch : ∃ N, ∀ R > 0, ∀ (v : Fin m → ℕ → _) (P : Fin m → ℕ → _), (∀ j, Tracks F.lines₂ (hyperfilter ℕ) (v j) fun _ => stretch R (e j)) →
    (∀ j i, IsPair 𝕜 (P j i) (v j i)) → ∀ a : ℕ, ∀ᶠ i in hyperfilter ℕ, (FarHeightComposite.heights F.lines₂).Gains m N (Scaling.box φ (∏ j, P j i) 0 a) (2 ^ a) := by
  have r := Sht.rich_shtuka_constants (matrices L) n
  have c0 := F.pos
  obtain ⟨b, le⟩ := Finite.exists_le fun j => mass (e j).val
  obtain ⟨N, main⟩ := (F.heights .nat).gains_box r (fun i => mem_heights (F.mem_lines₂ i)) scales_heights c0 (2 * ∑ _ : Fin m, (#(FarHeightComposite.heights F.lines₂) * (F.c⁻¹ * b) + 1))
  rw [Fintype.card_fin] at main
  refine ⟨N, fun R R0 v P h pair => main (hyperfilter ℕ) (fun j i => (second (F.H .nat i)).ρ (stretch R (e j))) v P ?_ pair
    (fun j i => ((h j).gap (F.mem_lines₂ i)).congr fun _ => (disc_map ..).symm) (fun j i => (h j).agree_pow (F.mem_lines₂ i)) fun T T0 => ?_⟩
  · simpa only [stretch, Exponent.val_smul, Exponent.val_act, eq, smul_sub] using F.ample .nat (simplex.stretch R0)
  have size (j) : ∀ h ∈ FarHeightComposite.heights F.lines₂, h.matrixSizes.Within (hyperfilter ℕ) (v j) (F.c⁻¹ * b) := forall_heights.2 <| forall_mem_image.2 fun i _ =>
    (h j).within (F.mem_lines₂ i) fun _ => (F.size .nat i (stretch R (e j))).mono (by grw [mass_stretch R0, le j]) le_rfl
  filter_upwards [eventually_all.2 fun j => Volume.within_pairSys (size j) T0.le (lt_add_one _)] with i h
  grw [Count.Sizes.tilt_prod_le _ (fun j _ => (pair j i).over r) T0.le]; gcongr with j
  exact (((pair j i).tilt_eq r T0.le).trans ((isPair_pairSys r _).tilt_eq r T0.le).symm).trans_le (h j).2

theorem gains_edges (even : ∀ j, (e j).exponentFieldMirror.exponentFieldMirror = e j) : ∃ N, ∀ a : ℕ, ∀ R ≥ 2 ^ a, ∀ v : _ → ℕ → _, (∀ j, Tracks (F.lines μ) (hyperfilter ℕ) (v j) fun _ => edges e R j) →
    ∀ᶠ i in hyperfilter ℕ, (FarHeightComposite.heights (F.lines μ)).Gains (m + m) N (Scaling.box φ (cubeSys 𝕜 v i) 0 a) (2 ^ a) := by
  have r := Sht.rich_shtuka_constants (matrices L) n
  have c0 := F.pos
  obtain ⟨b, le⟩ := Finite.exists_le fun j => mass (e j).exponentFieldMirror.val
  obtain ⟨N, side⟩ := F.gains_stretch simplex eq
  obtain ⟨B, big⟩ := exists_nat_ge (4 * m * (#(FarHeightComposite.heights (F.lines₁ μ)) * (F.c⁻¹ * b) + 1))
  refine (Count.Sizes.Gains.mul (k := 𝕜) m m (N + m + B)).imp fun C mul a R large v h => ?_
  have R1 := (one_le_pow₀ one_le_two).trans large
  have R0 := one_pos.trans_le R1
  have mirror (j) : Tracks F.lines₂ (hyperfilter ℕ) (fun i => InvertibleMatrixClass.emb μ.emb (v (.inr j) i)) fun _ => stretch 1 (e j) :=
    forall_mem_image.2 fun i _ t p => (h (.inr j) _ (F.lines₁_subset μ (F.mem_lines₁ μ i)) t p).congr fun x => (Sight.gap_comp ..).trans <| congrArg₂ _
      (by rw [← InvertibleMatrixClass.emb_comp, ← InvertibleMatrixClass.emb_comp]; exact emb_congr (fun A => μ.map_flow A _) _)
      (by rw [map_smul, edges, Sum.elim_inr, Operator.fmirror_apply, ← Exponent.val_exponentFieldMirror, mirror_mirror_stretch one_pos, even])
  have size (j) : ∀ h ∈ FarHeightComposite.heights (F.lines₁ μ), h.matrixSizes.Within (hyperfilter ℕ) (v (.inl j)) (F.c⁻¹ * b / 2 ^ a) := forall_heights.2 <| forall_mem_image.2 fun i _ =>
    (h (.inl j)).within (F.lines₁_subset μ (F.mem_lines₁ μ i)) fun _ => (F.size .nat i (stretch R (e j)).exponentFieldMirror).mono
      (by grw [mass_mirror_stretch R0, ← le j, mul_div_assoc]; gcongr _ * (_ / ?_); exact large.trans (le_self_pow₀ R1 (NeZero.ne n))) le_rfl
  filter_upwards [side R R0 _ _ (fun j => (h (.inl j)).mono (F.lines₂_subset μ)) (fun _ _ => isPair_pairSys r _) a,
    side 1 one_pos _ _ mirror (fun j i => (isPair_pairSys r (v (.inr j) i)).map μ.emb fun a => by rwa [mirror_const μ a]) a,
    within_cubeSys size (pow_pos two_pos a).le ((mul_div_assoc ..).symm.trans_lt (div_lt_div_of_pos_right (lt_add_one _) (pow_pos two_pos a)))] with i g g' small
  have g' := F.gains_mirror μ (V := Scaling.box φ (cubeSys 𝕜 (fun j => v (.inr j)) i) 0 a) (N := N) (t := 2 ^ a)
    (by simpa only [Scaling.box, cubeSys, map_prod, mirror_flow] using g') (Scaling.over_box _ (over_cubeSys r ..) ..)
  have := mul _ _ _ _ _ _ r (heights_mono (F.lines₂_subset μ)) (heights_mono (F.lines₁_subset μ)) (g.mono le_rfl (by omega)) (g'.mono le_rfl (by omega)) <|
    (Count.Sizes.tilt_box scales_heights small.1 _ _ (by positivity)).trans <| by
      grw [zpow_zero, div_one, small.2, ← B.le_add_left, ← big, zpow_natCast, Fintype.card_fin]; exact le_of_eq (by field_simp; ring)
  simpa only [Scaling.box, cubeSys, Fintype.prod_sum_type, map_mul, prod_mul_distrib] using this

end FarData
end Grand.Lower
