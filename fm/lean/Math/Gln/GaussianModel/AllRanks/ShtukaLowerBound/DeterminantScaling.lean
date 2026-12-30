import Gln.GaussianModel.AllRanks.ShtukaLowerBound.TwoFarCycles
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Character
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.SelfDualCharacter

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Grand.Count FarHeightComposite 𝔸
open scoped Classical

section
variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {d : ℕ} {X Y Z : Numbers E d}

def Proportional (Y Z : Numbers E d) : Prop := ∃ c > (0 : ℝ), Y.num = c • Z.num

theorem Proportional.symm : Proportional Y Z → Proportional Z Y | ⟨c, p, e⟩ => ⟨c⁻¹, inv_pos.2 p, by rw [e, inv_smul_smul₀ p.ne']⟩
theorem Proportional.trans : Proportional X Y → Proportional Y Z → Proportional X Z | ⟨_, p, e⟩, ⟨_, q, f⟩ => ⟨_, mul_pos p q, by rw [e, f, smul_smul]⟩
theorem Proportional.comap (h : Proportional Y Z) (f : E' →+ E) : Proportional (Y.comap f) (Z.comap f) := h.imp fun _ h => ⟨h.1, by ext; simp [h.2]⟩

@[simp] theorem comap_id (Y : Numbers E d) : Y.comap (.id E) = Y := by ext; simp

theorem push_cube {β : Type} [Fintype β] (f : E →+ E') (e : β → E) : push f (cube e) = cube fun j => f (e j) := by ext; simp [cube, push, Toric.seg]

theorem vol_of_num {c : ℝ} (h : Y.num = c • Z.num) (P) : Volume.vol Y P = c * Volume.vol Z P := by simp [Volume.vol, h, mul_div_assoc]

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 𝓖' : Setting L n) (γ : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n))

theorem compare (const : ∀ {κ : Type} [Finite κ] (A : Lin.Sub _ κ), Sht.consts _ n A → γ A = A)
    (comm : ∀ (A : Lin.Sub _ Unit) ξ, γ (Sht.flow _ n ξ A) = Sht.flow _ n ξ (γ A)) (f f' : Exponent n →+ Exponent n)
    (rel : ∀ s' ∈ 𝓖'.sights, ∃ s ∈ 𝓖.sights, (∀ (A : Lin.Sub _ Unit) T, tiltHt T (s'.emb (γ A)) = tiltHt T (s.emb A)) ∧
      ∀ v ψ, s'.gap (InvertibleMatrixClass.emb γ v) (f' ψ) = s.gap v (f ψ)) (onto : ∀ j, ∃ ψ, f ψ = 𝓖.edge j) (onto' : ∀ j, ∃ ψ, f' ψ = 𝓖'.edge j) :
    Proportional (𝓖'.numbers.comap f') (𝓖.numbers.comap f) := by
  choose e eq using onto
  choose e' eq' using onto'
  have q := (isPolytope_cube e).add (isPolytope_cube e')
  have pos (𝓖 : Setting L n) (f : Exponent n →+ Exponent n) {a} (eq : ∀ j, f (a j) = 𝓖.edge j) (l : cube a ≤ cube e + cube e') :=
    lt_of_lt_of_le (a := 0) (show 0 < Volume.vol 𝓖.numbers (push f (cube a)) by simp only [push_cube f a, eq, 𝓖.vol_cube, one_pos]) (vol_mono 𝓖.numbers ((isPolytope_cube a).comp f) (q.comp f) fun _ => l _)
  refine numbers_comap _ _ _ _ γ f f' const (fun _ _ A => comm A _) (fun Z z δ p => ?_) (fun ψ => forall_heights.2 fun s' m => ?_) q
    (add_nonneg (cube_nonneg _) (cube_nonneg _)) (pos 𝓖 f eq (le_add_of_nonneg_right (cube_nonneg _))) (pos 𝓖' f' eq' (le_add_of_nonneg_left (cube_nonneg _)))
  · obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p (#(heights 𝓖'.sights))
    refine Eventually.mono (z ε e) fun i h => ⟨over_sysMap const h.1, (sum_le_card_nsmul _ _ ε (forall_heights.2 fun s' m => ?_)).trans (by simpa using small.le)⟩
    obtain ⟨s, m, eq, -⟩ := rel s' m
    exact ((tilt_sysMap ..).trans (congrArg (· / _) (eq ..))).trans_le ((Count.Sizes.le_tilt _ (mem_heights m) _ zero_le_one).trans h.2)
  obtain ⟨s, m', -, eq⟩ := rel s' m
  exact (s'.agree_of_gap (ψ := fun _ => f' ψ) (Tendsto.congr (fun _ => (eq ..).symm) (𝓖.agrees m' (f ψ))) (𝓖'.agrees m _)).comp (f := id) Nat.hyperfilter_le_atTop

theorem vol_le_of_gauge : ∃ k, ∀ b, ∃ C, ∀ e : Fin (2 * frank n) → Exponent n, (∀ j, (e j).gauge k ≤ b * (𝓖.edge j).gauge k) → Volume.vol 𝓖.numbers (cube e) ≤ C := by
  choose k C C0 size using fun s : FarHeightComposite L n => s.ρ.size_of_gauge
  refine ⟨𝓖.sights.sup k, fun b => ?_⟩
  obtain ⟨B, le⟩ := Finite.exists_le fun p : 𝓖.sights × _ => C p.1 * (b * (𝓖.edge p.2).gauge (𝓖.sights.sup k))
  exact (vol_cube_le _ 𝓖.isUnits 𝓖.stable B).imp fun _ h e small => h e fun j => forall_heights.2 fun s m => ((𝓖.tracks _).within m fun _ => (size s _).mono
    ((mul_le_mul_of_nonneg_left ((Test.gauge_mono _ (le_sup m)).trans (small j)) (C0 s)).trans (le (⟨s, m⟩, j))) le_rfl).comp (f := id) Nat.hyperfilter_le_atTop

theorem exists_character (G : Type) [Group G] [DistribMulAction G (Exponent n)]
    (h : ∀ g : G, Proportional (𝓖.numbers.comap (DistribSMul.toAddMonoidHom _ g)) 𝓖.numbers) : ∃ χ : G →* ℝ, ∀ g, 0 < χ g ∧
      (𝓖.numbers.comap (DistribSMul.toAddMonoidHom _ g)).num = χ g • 𝓖.numbers.num ∧
      ∀ e : Fin (2 * frank n) → Exponent n, Volume.vol 𝓖.numbers (cube fun j => g • e j) = χ g * Volume.vol 𝓖.numbers (cube e) := by
  choose χ pos eq using h
  have v (g) (e : Fin (2 * frank n) → Exponent n) := vol_of_num (eq g) (cube e)
  simp only [vol_comap _ _ (isPolytope_cube _), push_cube, DistribSMul.toAddMonoidHom_apply] at v
  exact ⟨⟨⟨χ, by simpa [𝓖.vol_cube] using (v 1 𝓖.edge).symm⟩, fun g h => by simpa [mul_smul, v, 𝓖.vol_cube] using (v (g * h) 𝓖.edge).symm⟩, fun g => ⟨pos g, eq g, v g⟩⟩

variable (big : ∀ S, ∃ 𝓖 : Setting L n, S ⊆ 𝓖.sights)
include big

theorem proportional : Proportional 𝓖.numbers 𝓖'.numbers := by
  obtain ⟨𝓗, le⟩ := big (𝓖.sights ∪ 𝓖'.sights)
  have this (𝓖 : Setting L n) (le : 𝓖.sights ⊆ 𝓗.sights) := compare 𝓗 𝓖 (.id _) (by simp) (by simp) (.id _) (.id _) (fun s m => ⟨s, le m, by simp⟩) (by simp) (by simp)
  simpa using (this 𝓖 (subset_union_left.trans le)).trans (this 𝓖' (subset_union_right.trans le)).symm

theorem proportional_comap (const : ∀ {κ : Type} [Finite κ] (A : Lin.Sub _ κ), Sht.consts _ n A → γ A = A)
    (comm : ∀ (A : Lin.Sub _ Unit) ξ, γ (Sht.flow _ n ξ A) = Sht.flow _ n ξ (γ A)) {f : Exponent n →+ Exponent n} {F : Operator n}
    (far : ∀ s : FarHeightComposite L n, (s.comp γ F).IsFar) (eq : ∀ ψ, (f ψ).val = F ψ) (onto : Function.Surjective f) : Proportional (𝓖.numbers.comap f) 𝓖.numbers := by
  obtain ⟨𝓗, le⟩ := big (𝓖.sights.image fun s => ⟨_, far s⟩)
  exact (compare 𝓗 𝓖 γ const comm (.id _) f (fun s m => ⟨_, le (mem_image_of_mem _ m), fun _ _ => rfl, fun v ψ => eq ψ ▸ (s.gap_comp ..).symm⟩) (by simp)
    fun _ => onto _).trans (by simpa using proportional 𝓗 𝓖 big)

theorem vol_smul {t : ℝ} (p : 0 < t) (e : Fin (2 * frank n) → Exponent n) : Volume.vol 𝓖.numbers (cube fun j => t • e j) = t ^ (2 * frank n) * Volume.vol 𝓖.numbers (cube e) := by
  let i : Far.Pos →* ℝ := ⟨⟨(↑), rfl⟩, fun _ _ => rfl⟩
  let _ := DistribMulAction.compHom (Exponent n) i
  obtain ⟨χ, h⟩ := exists_character 𝓖 Far.Pos fun t => proportional_comap 𝓖 _ big (fun _ => (Sht.scaling _ n).emb_const t) (by simp [Sht.flow_flow, add_comm])
    (fun s => s.isFar.flow t.1.log) (fun ψ => by rw [Operator.smul_apply, Real.exp_log t.2]; rfl) (MulAction.surjective t)
  have v (t : Far.Pos) : χ t = Volume.vol 𝓖.numbers (cube fun j => t.1 • 𝓖.edge j) := by simpa only [𝓖.vol_cube, mul_one] using! ((h t).2.2 𝓖.edge).symm
  obtain ⟨k, le⟩ := vol_le_of_gauge 𝓖
  obtain ⟨C, le⟩ := le 2
  have small (t : Far.Pos) (l : t.1 ≤ 2) : χ t ≤ C := (v t).trans_le (le _ fun j => by grw [Exponent.gauge, Exponent.val_smul, Test.gauge_smul, Real.norm_of_nonneg t.2.le, l]; exact Test.gauge_nonneg ..)
  have two : χ ⟨2, two_pos⟩ = 2 ^ (2 * frank n) := by
    rw [v, show (cube fun j => (2 : ℝ) • 𝓖.edge j) = 2 • cube 𝓖.edge by ext; simp [cube, Toric.seg, two_smul ℝ, ← two_mul, mul_sum, mul_max_of_nonneg], vol_nsmul _ (by fun_prop)]
    simp [𝓖.vol_cube]
  refine ((h ⟨t, p⟩).2.2 e).trans (congrArg (· * _) (eq_of_div_eq_one ?_))
  exact eq_one_of_two ⟨⟨fun t => χ t / t.1 ^ (2 * frank n), by simp⟩, by simp [mul_pow, div_mul_div_comm]⟩ (fun t => (div_pos (h t).1 (pow_pos t.2 _)).le) (by simp [two])
    (fun t m => (div_le_self (h t).1.le (one_le_pow₀ m.1)).trans (small t m.2)) ⟨t, p⟩

theorem num_comap {μ} (shape : ∀ s ∈ 𝓖.sights, ∃ H, s = second H ∨ s = first μ H) {g : GL (Fin n) 𝔸} (lin : g ∈ linearGL n) :
    (𝓖.numbers.comap (DistribSMul.toAddMonoidHom _ g)).num = absDet g ^ frank n • 𝓖.numbers.num := by
  obtain ⟨χ, h⟩ := exists_character 𝓖 (linearGL n) fun g => proportional_comap 𝓖 _ big (fun _ => act_const g.1) (fun _ _ => Sht.act_flow ..) (fun s => s.isFar.act g)
    (fun _ => rfl) (MulAction.surjective g)
  obtain ⟨𝓗, le⟩ := big (𝓖.sights.attach.biUnion fun s => {first μ.symm (shape s s.2).choose, second (shape s s.2).choose})
  obtain ⟨c, c0, mirror⟩ := (compare 𝓗 𝓖 μ.symm.emb (fun _ => mirror_const _) μ.symm.map_flow (Exponent.exponentFieldMirror ∘ₗ Exponent.exponentFieldMirror).toAddMonoidHom
    Exponent.exponentFieldMirror.toAddMonoidHom (fun s m => by
      have i := insert_subset_iff.1 (biUnion_subset.1 le ⟨s, m⟩ (mem_attach ..))
      have e := (shape s m).choose_spec
      generalize (shape s m).choose = H at i e
      obtain rfl | rfl := e
      · exact ⟨_, i.1, fun _ _ => rfl, fun v ψ => ((Sight.gap_comp ..).trans (congrArg _ (mirror_cube ψ.val))).symm⟩
      refine ⟨_, singleton_subset_iff.1 i.2, by simp, fun v ψ => (Sight.gap_comp ..).trans ?_⟩
      rw [← InvertibleMatrixClass.emb_comp, emb_congr (σ := μ.emb.comp μ.symm.emb) (σ' := .id _) μ.apply_symm_apply, InvertibleMatrixClass.emb_id]; rfl)
    (fun j => ⟨_, 𝓗.even j⟩) fun j => ⟨_, 𝓖.even j⟩).trans ((proportional 𝓗 𝓖 big).comap _)
  have act (g : linearGL n) (φ : Exponent n) : (g • φ).exponentFieldMirror = absDet g.1 • dual g • φ.exponentFieldMirror := Exponent.fmirror_act g.1 φ
  have det (g : linearGL n) : absDet (dual g).1 = (absDet g.1)⁻¹ := absDet_inverseTransposeOverField _
  have key (g : linearGL n) : absDet g.1 ^ (2 * frank n) * (χ (dual g) * Volume.vol 𝓖.numbers (cube fun j => (𝓖.edge j).exponentFieldMirror)) = c * χ g := by
    have even (j) : (g • 𝓖.edge j).exponentFieldMirror.exponentFieldMirror = g • 𝓖.edge j := by rw [act, map_smul, act, det, smul_inv_smul₀ (absDet_pos g.1).ne', 𝓖.even, dual_dual]
    have := vol_of_num mirror (cube fun j => g • 𝓖.edge j)
    simp only [vol_comap _ _ (isPolytope_cube _), push_cube, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, even] at this
    simpa only [act, vol_smul 𝓖 big (absDet_pos g.1), (h _).2.2, 𝓖.vol_cube, mul_one] using this
  have one := key 1
  simp only [OneMemClass.coe_one, map_one, one_pow, one_mul, mul_one] at one
  refine (h ⟨g, lin⟩).2.1.trans ?_; congr 1
  refine eq_of_div_eq_one (eq_one_of_dual ⟨⟨fun g => χ g / absDet g.1 ^ frank n, by simp⟩, by simp [mul_pow, div_mul_div_comm, -Subtype.forall]⟩
    (fun g => (div_pos (h g).1 (pow_pos (absDet_pos g.1) _)).le) (fun g => ?_) ⟨g, lin⟩)
  have := key g
  have p := absDet_pos g.1
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, det, one, inv_pow] at this ⊢; field_simp at this ⊢; rw [← this]; ring

end Grand.Lower
