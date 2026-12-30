import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Defs
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystem

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gd
section
variable {R G ι κ μ ν ν' : Type} [CommRing R] [Group G] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype ν'] {M : FiniteLengthSystem.{0} R} {α : FiniteLengthSystem.Act G M}
abbrev rnR (α : FiniteLengthSystem.Act G M) (g : G) (S : M.Sub ι) : M.Sub ι := (α.hom g).app ι S
theorem act_pjR (E : ι → Prop) (x : ι → M.W) (a) : act M.W (pjR R E) x a = if E a then x a else 0 := by
  by_cases h : E a <;> simp [act_apply, pjR, h, ite_smul]
def vanishingOnSubmodule (M : FiniteLengthSystem.{0} R) (E : ι → Prop) : M.Sub ι := Sub.comap (pjR R E) ⊥
theorem mem_vanishingOnSubmodule {E : ι → Prop} {x} : x ∈ (vanishingOnSubmodule M E).1 ↔ ∀ a, E a → x a = 0 := by
  change act M.W _ x = 0 ↔ _
  simp [funext_iff, act_pjR]
theorem translate_vanishingOnSubmodule (g) (E : ι → Prop) : rnR α g (vanishingOnSubmodule M E) = vanishingOnSubmodule M E := by unfold rnR; rw [vanishingOnSubmodule, Hom.app_comap, Hom.app_bot]
variable {d : ι → ℕ} {c : ℕ} {S S' : M.Sub ι} {ρ : ι → G}
theorem mem_gradedPiece_iff {y} : y ∈ (pcR d c S).1 ↔ ∃ x ∈ S.1, (∀ a, d a < c → x a = 0) ∧ ∀ a, y a = if d a = c then x a else 0 :=
  ⟨fun ⟨x, h, e⟩ => ⟨x, h.1, mem_vanishingOnSubmodule.1 h.2, fun a => by rw [← e, act_pjR]; congr⟩,
    fun ⟨x, h, h', e⟩ => ⟨x, ⟨h, mem_vanishingOnSubmodule.2 h'⟩, funext fun a => by rw [e, act_pjR]; congr⟩⟩
theorem translate_gradedPiece (g) : rnR α g (pcR d c S) = pcR d c (rnR α g S) := by unfold rnR; rw [pcR, pcR, Hom.app_map, Hom.app_inf, Hom.app_comap, Hom.app_bot]
theorem gradedPiece_mono₂ (h : S ≤ S') : pcR d c S ≤ pcR d c S' := Sub.map_mono _ (inf_le_inf_right _ h)
theorem gradedPiece_le_vanishingOnSubmodule : pcR d c S ≤ vanishingOnSubmodule M (d · ≠ c) := fun _ h => let ⟨_, _, _, e⟩ := mem_gradedPiece_iff.1 h; mem_vanishingOnSubmodule.2 fun a n => (e a).trans (if_neg n)
theorem le_gradedPiece (h : S' ≤ S) (h' : S' ≤ vanishingOnSubmodule M (d · ≠ c)) : S' ≤ pcR d c S := fun x hx =>
  mem_gradedPiece_iff.2 ⟨x, h hx, fun a l => mem_vanishingOnSubmodule.1 (h' hx) a l.ne, fun a => by split_ifs with e; exacts [rfl, mem_vanishingOnSubmodule.1 (h' hx) a e]⟩
theorem gradedTranslateSubmodule_mono (h : S ≤ S') : gradedTranslateSubmodule α d ρ S ≤ gradedTranslateSubmodule α d ρ S' := iSup_mono fun _ => Hom.mono _ (gradedPiece_mono₂ h)
theorem le_grR (a) : rnR α (ρ a) (pcR d (d a) S) ≤ gradedTranslateSubmodule α d ρ S := le_iSup (fun a => rnR α (ρ a) (pcR d (d a) S)) a
theorem rn_grR (g g') : rnR α g (gradedTranslateSubmodule α d ρ (rnR α g' S)) = gradedTranslateSubmodule α d (fun a => g * ρ a * g') S := by
  refine ((α.toAct.orderIso g ι).map_iSup _).trans (iSup_congr fun a => ?_)
  rw [← translate_gradedPiece, α.mul, α.mul]; rfl
theorem grR_congr {d' : ι → ℕ} (h : ∀ a a', d' a ≤ d' a' ↔ d a ≤ d a') : gradedTranslateSubmodule α d' ρ S = gradedTranslateSubmodule α d ρ S := iSup_congr fun a => by
  have e : (fun x => d' x < d' a) = fun x => d x < d a := funext fun x => by simp only [← not_le, h]
  have e' : (fun x => d' x = d' a) = fun x => d x = d a := funext fun x => by simp only [le_antisymm_iff, h]
  rw [pcR, pcR, e, e']
theorem length_graded_over_ring (h : ∀ a a', d a = d a' → ρ a = ρ a') : lg (gradedTranslateSubmodule α d ρ S) = lg S := by
  have key : ∀ n, lg (⨆ a : {a // d a < n}, rnR α (ρ a) (pcR d (d a) S)) + lg (S ⊓ vanishingOnSubmodule M (d · < n)) = lg S := by
    intro n
    induction n with
    | zero =>
      haveI : IsEmpty {a // d a < 0} := ⟨fun a => Nat.not_lt_zero _ a.2⟩
      rw [iSup_of_empty, length_bot₂, zero_add, inf_eq_left.2 fun _ _ => mem_vanishingOnSubmodule.2 fun _ h => absurd h (Nat.not_lt_zero _)]
    | succ n ih =>
      have e : S ⊓ vanishingOnSubmodule M (d · < n) ⊓ vanishingOnSubmodule M (d · = n) = S ⊓ vanishingOnSubmodule M (d · < n + 1) := Sub.ext fun x => by
        simp only [Sub.coe_inf, Submodule.mem_inf, mem_vanishingOnSubmodule, Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and, and_assoc]
      have l : lg (S ⊓ vanishingOnSubmodule M (d · < n)) = lg (pcR d n S) + lg (S ⊓ vanishingOnSubmodule M (d · < n + 1)) := e ▸ length_eq_map_add_ker _ _
      obtain ⟨g, hg⟩ : ∃ g, ∀ a, d a = n → ρ a = g := by
        by_cases x : ∃ a, d a = n
        · exact ⟨ρ x.choose, fun a e => h _ _ (e.trans x.choose_spec.symm)⟩
        · exact ⟨1, fun a e => (x ⟨a, e⟩).elim⟩
      have z : rnR α g (pcR d n S) ≤ vanishingOnSubmodule M (d · ≠ n) := translate_gradedPiece (S := S) g ▸ gradedPiece_le_vanishingOnSubmodule
      have m := length_modular₂ (⨆ a : {a // d a < n}, rnR α (ρ a) (pcR d (d a) S)) (rnR α g (pcR d n S))
      have i : (⨆ a : {a // d a < n}, rnR α (ρ a) (pcR d (d a) S)) ≤ vanishingOnSubmodule M (d · = n) := iSup_le fun a => by
        rw [translate_gradedPiece]; exact fun x hx => mem_vanishingOnSubmodule.2 fun i e => mem_vanishingOnSubmodule.1 (gradedPiece_le_vanishingOnSubmodule hx) i (e ▸ a.2.ne')
      rw [le_bot_iff.1 ((inf_le_inf i z).trans fun x hx => funext fun a =>
        (Classical.em (d a = n)).elim (mem_vanishingOnSubmodule.1 hx.1 a) (mem_vanishingOnSubmodule.1 hx.2 a)), length_bot₂, α.lg] at m
      have u : (⨆ a : {a // d a < n + 1}, rnR α (ρ a) (pcR d (d a) S)) =
          (⨆ a : {a // d a < n}, rnR α (ρ a) (pcR d (d a) S)) ⊔ rnR α g (pcR d n S) := by
        refine le_antisymm (iSup_le fun a => ?_) (sup_le (iSup_le fun a => le_iSup_of_le ⟨a, a.2.trans n.lt_succ_self⟩ le_rfl) ?_)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 a.2 with l | l
          · exact le_sup_of_le_left (le_iSup_of_le ⟨a, l⟩ le_rfl)
          · rw [hg _ l, l]; exact le_sup_right
        · by_cases x : ∃ a, d a = n
          · obtain ⟨a, e⟩ := x
            exact le_iSup_of_le ⟨a, e ▸ n.lt_succ_self⟩ (by rw [hg _ e, e])
          · exact (z.trans fun y hy => funext fun a => mem_vanishingOnSubmodule.1 hy a fun e => x ⟨a, e⟩ : _ ≤ ⊥).trans bot_le
      rw [u]; linarith
  have b : ∀ a, d a < Finset.univ.sup d + 1 := fun a => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))
  have := key (Finset.univ.sup d + 1)
  rw [le_bot_iff.1 (inf_le_right.trans fun x hx => funext fun a => mem_vanishingOnSubmodule.1 hx a (b a) : S ⊓ _ ≤ ⊥), length_bot₂, add_zero] at this
  rw [← this]
  exact congrArg _ (le_antisymm (iSup_le fun a => le_iSup_of_le ⟨a, b a⟩ le_rfl) (iSup_le fun a => le_grR a.1))
theorem map_gradedPiece_le_of_triangular {d' : κ → ℕ} {t t₀ : Matrix κ ι R} (h : Tri d' d t t₀) : (pcR d c S).map t₀ ≤ pcR d' c (S.map t : M.Sub κ) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, z, e⟩ := mem_gradedPiece_iff.1 hy
  have z' : ∀ a b, d' a ≤ c → (d b ≠ c ∨ d' a < c) → t a b • x b = 0 := fun a b l n => by
    by_cases u : d b < c
    · rw [z b u, _root_.smul_zero]
    · rw [(h a b).1 (by omega), zero_smul]
  refine mem_gradedPiece_iff.2 ⟨_, ⟨x, hx, rfl⟩, fun a l => Finset.sum_eq_zero fun b _ => z' a b l.le (.inr l), fun a => ?_⟩
  rw [act_apply, act_apply]
  split_ifs with u
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [e, (h a b).2, u]
    by_cases v : d b = c
    · rw [if_pos v, if_pos v.symm]
    · rw [if_neg v, _root_.smul_zero, z' a b u.le (.inl v)]
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [e, (h a b).2]
    by_cases v : d b = c
    · rw [if_neg (v ▸ u), zero_smul]
    · rw [if_neg v, _root_.smul_zero]
theorem map_gradedTranslateSubmodule_le_of_triangular {d' : κ → ℕ} {ρ' : κ → G} {t t₀ : Matrix κ ι R} (f : ∀ a a', d a = d a' → ρ a = ρ a') (h : Tri d' d t t₀)
    (r : ∀ a' a, t₀ a' a ≠ 0 → ρ' a' = ρ a) : (gradedTranslateSubmodule α d ρ S).map t₀ ≤ gradedTranslateSubmodule α d' ρ' (S.map t : M.Sub κ) := by
  refine Sub.map_le_iff.2 (iSup_le fun a => Sub.map_le_iff.1 ?_)
  rw [← Hom.app_map]
  by_cases x : ∃ a' b, t₀ a' b ≠ 0 ∧ d b = d a
  · obtain ⟨a', b, n, e⟩ := x
    have u : d' a' = d a := by_contra fun u => n (by rw [(h a' b).2, e, if_neg u])
    rw [← f _ _ e, ← r _ _ n, ← u]
    exact (Hom.mono _ (map_gradedPiece_le_of_triangular h)).trans (le_grR a')
  · have : (pcR d (d a) S).map t₀ ≤ (⊥ : M.Sub κ) := by
      rintro _ ⟨y, hy, rfl⟩
      refine funext fun a' => Finset.sum_eq_zero fun b _ => ?_
      by_cases v : d b = d a
      · rw [(by_contra fun n => x ⟨a', b, n, v⟩ : t₀ a' b = 0), zero_smul]
      · rw [mem_vanishingOnSubmodule.1 (gradedPiece_le_vanishingOnSubmodule hy) b v, _root_.smul_zero]
    rw [le_bot_iff.1 this, Hom.app_bot]; exact bot_le
theorem gradedTranslateSubmodule_mul_le_comp {d' : ι → ℕ} {ρ' : ι → G} (h : ∀ a a', d a = d a' → d' a = d' a') :
    gradedTranslateSubmodule α d (ρ' * ρ) S ≤ gradedTranslateSubmodule α d' ρ' (gradedTranslateSubmodule α d ρ S) := iSup_le fun a => by
  refine le_trans ?_ (le_grR a)
  rw [Pi.mul_apply, α.mul]
  refine Hom.mono _ (le_gradedPiece (le_grR a) ?_)
  rw [show (α.hom (ρ a)).app ι _ = _ from translate_gradedPiece _]
  exact fun x hx => mem_vanishingOnSubmodule.2 fun i n => mem_vanishingOnSubmodule.1 (gradedPiece_le_vanishingOnSubmodule hx) i fun e => n (h _ _ e)
theorem sub_map_add_le_sup (s t : Matrix κ ι R) (S : M.Sub ι) : S.map (s + t) ≤ S.map s ⊔ S.map t := by
  rintro _ ⟨x, h, rfl⟩
  rw [act_add]; exact Submodule.add_mem_sup ⟨x, h, rfl⟩ ⟨x, h, rfl⟩
theorem sub_map_smul_le (c : R) (t : Matrix κ ι R) (S : M.Sub ι) : S.map (c • t) ≤ S.map t := by
  rintro _ ⟨x, h, rfl⟩
  exact ⟨c • x, S.1.smul_mem c h, by ext a; simp [act_apply, smul_smul, mul_comm]⟩
theorem sub_map_le_of_mem_span {s : Set (Matrix κ ι R)} {Y : M.Sub κ} (h : ∀ t ∈ s, S.map t ≤ Y) {t} (ht : t ∈ Submodule.span R s) : S.map t ≤ Y :=
  Submodule.span_induction h ((Sub.map_zero_matrix _).trans_le bot_le) (fun _ _ _ _ a c => (sub_map_add_le_sup _ _ _).trans (sup_le a c))
    (fun _ _ _ a => (sub_map_smul_le _ _ _).trans a) ht
theorem sub_length_nonneg (S : M.Sub ι) : 0 ≤ lg S := RkLat.val_nonneg S
theorem sub_length_mono (h : S ≤ S') : lg S ≤ lg S' := ValLat.val_mono h
theorem sub_length_le_card (m : M.mass = 1) (S : M.Sub ι) : lg S ≤ card ι := (sub_length_mono le_top).trans_eq (by rw [length_top_eq, m, mul_one])
theorem sub_length_sup_le (S S' : M.Sub ι) : lg (S ⊔ S') ≤ lg S + lg S' := by linarith [length_modular₂ S S', sub_length_nonneg (S ⊓ S')]
theorem length_map_sup_map_le_add_length_map_sub (t t' : Matrix κ ι R) (S : M.Sub ι) :
    lg (S.map t ⊔ S.map t' : M.Sub _) ≤ lg (S.map t' : M.Sub _) + lg ((⊤ : M.Sub ι).map (t - t') : M.Sub _) := by
  have := sub_map_add_le_sup t' (t - t') S
  rw [add_sub_cancel] at this
  exact ((sub_length_mono (sup_le this le_sup_left)).trans (sub_length_sup_le _ _)).trans (add_le_add_right (sub_length_mono (Sub.map_mono _ le_top)) _)
theorem length_le_length_map_add_colength (m : M.mass = 1) (t : Matrix κ ι R) (S : M.Sub ι) :
    lg S ≤ lg (S.map t : M.Sub _) + (card ι - lg ((⊤ : M.Sub ι).map t : M.Sub _)) := by
  have a := length_eq_map_add_ker t S
  have c := length_eq_map_add_ker t (⊤ : M.Sub ι)
  rw [length_top_eq, m] at c
  linarith [sub_length_mono (inf_le_inf_right (Sub.comap t ⊥) (le_top (a := S)))]
theorem pi_map_le {S : ν → M.Sub ι} {t : Matrix κ (ι × ν) R} {Y : M.Sub κ} (h : ∀ q, (S q).map (.of fun a' a => t a' (a, q)) ≤ Y) :
    (Sub.pi S).map t ≤ Y := by
  rintro _ ⟨x, hx, rfl⟩
  rw [show act M.W t x = ∑ q, act M.W (.of fun a' a => t a' (a, q)) fun p => x (p, q) from by
    ext a; simp only [act_apply, Finset.sum_apply, Fintype.sum_prod_type_right]; rfl]
  exact Submodule.sum_mem _ fun q _ => h q ⟨_, Sub.mem_pi.1 hx q, rfl⟩
theorem map_le_pi {t : Matrix (κ × ν) ι R} {Y : ν → M.Sub κ} (h : ∀ q, S.map (.of fun a' a => t (a', q) a) ≤ Y q) : S.map t ≤ Sub.pi Y := by
  rintro _ ⟨x, hx, rfl⟩
  exact Sub.mem_pi.2 fun q => h q ⟨x, hx, rfl⟩
theorem pi_map_pi {S : ν → M.Sub ι} {Y : ν' → M.Sub κ} {t : Matrix (κ × ν') (ι × ν) R}
    (h : ∀ q' q, (S q).map (.of fun a' a => t (a', q') (a, q)) ≤ Y q') : (Sub.pi S).map t ≤ Sub.pi Y :=
  pi_map_le fun q => map_le_pi fun q' => h q' q
end
namespace UltrafilterModuleSystem
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G) {ι κ μ ν : ExponentialSizeIndexSets b} {j : ℕ}
theorem le_of {x y : S.T ι j} (h : S.e x ≤ S.e y) : x ≤ y := S.e.le_iff_le.1 h
theorem ext' {x y : S.T ι j} (h : S.e x = S.e y) : x = y := S.e.injective h
theorem copies_apply_eq_pi (s) (x : S.T ι j) : S.e ((S.cpV ι ν j s).f x) = Sub.pi fun q => rnR (S.a j) (s q) (S.e x) :=
  (congrArg _ (S.cp_eq _ _)).trans ((S.e_pi _).trans (congrArg _ (funext fun _ => S.e_rn _ _)))
theorem embed_copies_one_eq_pi (x : S.T ι j) : S.e ((S.cpV ι ν j ((1 : Rg G ν) j)).f x) = Sub.pi fun _ => S.e x :=
  (S.copies_apply_eq_pi _ _).trans (congrArg _ (funext fun _ => (S.a j).one _ _))
theorem rn_inf (g) : (S.rnV ι j g).Inf := fun x y => S.ext' (by simp only [S.e_rn, OrderIso.map_inf, Hom.app_inf])
theorem pi_inf : (S.piV ι ν j).Inf := fun x y => S.ext' (by
  rw [OrderIso.map_inf, S.e_pi, S.e_pi, S.e_pi, ← Sub.pi_inf]; exact congrArg _ (funext fun q => S.e.map_inf (x q) (y q)))
theorem copy_inf₂ (s) : (S.cpV ι ν j s).Inf := fun x y => S.ext' (by simp only [S.copies_apply_eq_pi, OrderIso.map_inf, Hom.app_inf, Sub.pi_inf])
theorem mp_sup (θ : Matrix (κ.ι j) (ι.ι j) (R j)) (x y) : S.mp θ (x ⊔ y) = S.mp θ x ⊔ S.mp θ y :=
  S.ext' (by simp only [OrderIso.map_sup, S.e_mp, Sub.map_sup])
theorem op_inf (θ : Mat R κ ι) (h) : (S.opV θ h).Inf := inf_of_sup ((S.U ι).surj.forall₂.2 fun x y => by
  rw [← SupHomClass.map_sup (S.U ι).cls, S.op_cls, S.op_cls, S.op_cls, ← SupHomClass.map_sup]
  exact congrArg _ (funext fun j => S.mp_sup _ _ _))
theorem op_eq {θ : Mat R κ ι} (h : S.AsymptoticMatrixCondition θ) : S.op θ = (S.opV θ h).fil := funext fun _ => dif_pos h
theorem cls_le {x y : ∀ j, S.T ι j} (h : ∀ᶠ j in (b.U : Filter ℕ), S.e (x j) ≤ S.e (y j)) : (S.U ι).cls x ≤ (S.U ι).cls y :=
  cls_mono _ (h.mono fun _ => S.le_of)
theorem cls_le_iff {x y : ∀ j, S.T ι j} : (S.U ι).cls x ≤ (S.U ι).cls y ↔ ι.Lil fun j => lg (S.e (x j) ⊔ S.e (y j)) - lg (S.e (y j)) := by
  rw [(S.U ι).cls_le_cls, ExponentialSizeIndexSets.Lil]
  refine tendsto_congr fun j => ?_
  rw [ValLat.rel_eq_sup, S.val_e, S.val_e, OrderIso.map_sup, ← mul_sub, div_eq_inv_mul]
theorem hull_le {𝒱 : RenamingMatrixPairSets R G κ ι} {u : ∀ j, S.T ι j} {Y} :
    S.e (S.hull 𝒱 u j) ≤ Y ↔ ∀ p ∈ 𝒱 j, (rnR (S.a j) p.1 (S.e (u j))).map p.2 ≤ Y := by
  simp only [hull, OrderIso.map_iSup, iSup_le_iff, S.e_mp, S.e_rn]
theorem mass_T : AbcFoundations.mass (S.T ι j) = 1 := by
  rw [AbcFoundations.mass, S.val_e, OrderIso.map_top, length_top_eq, S.mass, mul_one, inv_mul_cancel₀ (ι.pos j).ne']
theorem mass_N : AbcFoundations.mass (S.N ι) = 1 := tendsto_nhds_unique (S.U ι).tendsto_mass (tendsto_const_nhds.congr fun _ => S.mass_T.symm)
section
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (t t' : Matrix κ ι (R j)) (s : Matrix μ κ (R j))
theorem rk_nn : 0 ≤ S.rk t := S.rk_eq t ▸ sub_length_nonneg _
theorem rk_le : S.rk t ≤ card ι ∧ S.rk t ≤ card κ := S.rk_eq t ▸ ⟨(length_map_le₆ _ _).trans (sub_length_le_card (S.mass j) _), sub_length_le_card (S.mass j) _⟩
theorem rk_add : S.rk (t + t') ≤ S.rk t + S.rk t' := by simp only [S.rk_eq]; exact (sub_length_mono (sub_map_add_le_sup _ _ _)).trans (sub_length_sup_le _ _)
theorem rk_smul (c : R j) : S.rk (c • t) ≤ S.rk t := by simp only [S.rk_eq]; exact sub_length_mono (sub_map_smul_le _ _ _)
theorem rk_sub : S.rk (t - t') ≤ S.rk (t' - t) := by simpa using S.rk_smul (t' - t) (-1)
theorem rk_mul : S.rk (s * t) ≤ S.rk s ∧ S.rk (s * t) ≤ S.rk t ∧ S.rk s + S.rk t ≤ S.rk (s * t) + card κ := by
  simp only [S.rk_eq, ← Sub.map_map]
  exact ⟨sub_length_mono (Sub.map_mono _ le_top), length_map_le₆ _ _, by linarith [length_le_length_map_add_colength (S.mass j) s ((⊤ : (S.M j).Sub ι).map t)]⟩
theorem rk_one [DecidableEq ι] : S.rk (1 : Matrix ι ι (R j)) = card ι := by rw [S.rk_eq, Sub.map_one, length_top_eq, S.mass, mul_one]
theorem rk_zero : S.rk (0 : Matrix κ ι (R j)) = 0 := by rw [S.rk_eq, Sub.map_zero_matrix, length_bot₂]
end
variable {S} {θ θ' θ'' : Mat R κ ι}
theorem AsymptoticMatrixCondition.sim (h : S.AsymptoticMatrixCondition θ) : ι.Sim κ := ExponentialSizeIndexSets.Lil.abs_le h (.of_forall fun j => by
  have := S.rk_le (θ j); refine le_trans (abs_le.2 ⟨?_, ?_⟩) (le_abs_self _) <;> linarith)
theorem AsymptoticMatrixCondition.iff : S.AsymptoticMatrixCondition θ ↔ ι.Sim κ ∧ ι.Lil fun j => card (ι.ι j) - S.rk (θ j) := by
  refine ⟨fun h => ⟨h.sim, ExponentialSizeIndexSets.Lil.of_le h (.of_forall fun j => ?_)⟩, fun ⟨s, h⟩ => ?_⟩
  · have := S.rk_le (θ j); constructor <;> linarith
  · exact ((h.add h).add (s.isNegligibleSize s.symm)).congr fun _ => by ring
theorem AsymptoticMatrixCondition.of_rk (h : S.AsymptoticMatrixCondition θ) (l : ∀ᶠ j in (b.U : Filter ℕ), S.rk (θ j) ≤ S.rk (θ' j)) : S.AsymptoticMatrixCondition θ' := ExponentialSizeIndexSets.Lil.of_le h (l.mono fun j a => by
  have := S.rk_le (θ' j); constructor <;> linarith)
theorem AsymptoticMatrixCondition.left (s : ι.Sim κ) (h : ∀ᶠ j in (b.U : Filter ℕ), ∃ φ : Matrix (ι.ι j) (κ.ι j) (R j), φ * θ j = 1) : S.AsymptoticMatrixCondition θ :=
  AsymptoticMatrixCondition.iff.2 ⟨s, ExponentialSizeIndexSets.Lil.zero.of_le (h.mono fun j ⟨φ, a⟩ => by
    have := (S.rk_mul (θ j) φ).2.1; rw [a, S.rk_one] at this; have := (S.rk_le (θ j)).1; constructor <;> linarith)⟩
theorem AsymptoticMatrixCondition.one : S.AsymptoticMatrixCondition (ι := ι) (κ := ι) fun _ => 1 := .left (.refl _) (.of_forall fun _ => ⟨1, one_mul _⟩)
theorem AsymptoticMatrixCondition.mul {φ : Mat R μ κ} (h' : S.AsymptoticMatrixCondition φ) (h : S.AsymptoticMatrixCondition θ) : S.AsymptoticMatrixCondition fun j => φ j * θ j :=
  AsymptoticMatrixCondition.iff.2 ⟨h.sim.trans h'.sim, ((AsymptoticMatrixCondition.iff.1 h).2.add (h.sim.isNegligibleSize (AsymptoticMatrixCondition.iff.1 h').2)).of_le (.of_forall fun j => by
    have := (S.rk_le (φ j * θ j)).1; have := (S.rk_mul (θ j) (φ j)).2.2; constructor <;> linarith)⟩
theorem AsymptoticMatrixCondition.of_mul {φ : Mat R μ κ} (h : S.AsymptoticMatrixCondition fun j => φ j * θ j) (s : ι.Sim κ) : S.AsymptoticMatrixCondition φ ∧ S.AsymptoticMatrixCondition θ := by
  refine ⟨AsymptoticMatrixCondition.iff.2 ⟨s.symm.trans h.sim, (ExponentialSizeIndexSets.Lil.add s.symm (s.symm.isNegligibleSize (AsymptoticMatrixCondition.iff.1 h).2)).of_le (.of_forall fun j => ?_)⟩,
    AsymptoticMatrixCondition.iff.2 ⟨s, (AsymptoticMatrixCondition.iff.1 h).2.of_le (.of_forall fun j => ?_)⟩⟩
  · have := S.rk_le (φ j); have := (S.rk_mul (θ j) (φ j)).1; constructor <;> linarith
  · have := S.rk_le (θ j); have := (S.rk_mul (θ j) (φ j)).2.1; constructor <;> linarith
theorem AsymptoticMatrixCondition.nr (h : S.AsymptoticMatrixCondition θ) (n : S.AreNearMatrices θ θ') : S.AsymptoticMatrixCondition θ' := AsymptoticMatrixCondition.iff.2 ⟨h.sim, ((AsymptoticMatrixCondition.iff.1 h).2.add n).of_le (.of_forall fun j => by
  have := S.rk_le (θ' j); have := S.rk_add (θ j - θ' j) (θ' j); rw [sub_add_cancel] at this; constructor <;> linarith)⟩
theorem AsymptoticMatrixCondition.mx {e : ∀ j, ι.ι j → κ.ι j} (h : ∀ᶠ j in (b.U : Filter ℕ), Function.Injective (e j)) (s : ι.Sim κ) :
    S.AsymptoticMatrixCondition fun j => mx (R j) (e j) := .left s (h.mono fun j a => ⟨(MumfordTateTateForms.N.mx (R j) (e j))ᵀ, by
      ext x y; simp [mul_apply, MumfordTateTateForms.N.mx, one_apply, a.eq_iff, eq_comm]⟩)
theorem AsymptoticMatrixCondition.equiv (e : ∀ j, ι.ι j ≃ κ.ι j) : S.AsymptoticMatrixCondition fun j => MumfordTateTateForms.N.mx (R j) (e j) :=
  AsymptoticMatrixCondition.mx (.of_forall fun j => (e j).injective) (.of_eq (.of_forall fun j => card_congr (e j)))
theorem AreNearMatrices.of_eq (h : ∀ᶠ j in (b.U : Filter ℕ), θ j = θ' j) : S.AreNearMatrices θ θ' := ExponentialSizeIndexSets.Lil.zero.abs_le (h.mono fun j a => by simp [a, S.rk_zero])
theorem AreNearMatrices.symm (h : S.AreNearMatrices θ θ') : S.AreNearMatrices θ' θ := ExponentialSizeIndexSets.Lil.of_le h (.of_forall fun _ => ⟨S.rk_nn _, S.rk_sub _ _⟩)
theorem AreNearMatrices.trans (h : S.AreNearMatrices θ θ') (h' : S.AreNearMatrices θ' θ'') : S.AreNearMatrices θ θ'' := (ExponentialSizeIndexSets.Lil.add h h').of_le (.of_forall fun j => ⟨S.rk_nn _, by
  have := S.rk_add (θ j - θ' j) (θ' j - θ'' j); rwa [sub_add_sub_cancel] at this⟩)
theorem AreNearMatrices.mul {φ φ' : Mat R μ κ} (s : ι.Sim κ) (h' : S.AreNearMatrices φ φ') (h : S.AreNearMatrices θ θ') : S.AreNearMatrices (fun j => φ j * θ j) fun j => φ' j * θ' j :=
  (ExponentialSizeIndexSets.Lil.add (s.isNegligibleSize h') h).of_le (.of_forall fun j => ⟨S.rk_nn _, by
    have := (S.rk_add ((φ j - φ' j) * θ j) (φ' j * (θ j - θ' j))).trans (add_le_add (S.rk_mul _ _).1 (S.rk_mul _ _).2.1)
    rwa [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at this⟩)
theorem mp_nr (s : ι.Sim κ) (n : S.AreNearMatrices θ θ') (x : ∀ j, S.T ι j) :
    (S.U κ).cls (fun j => S.mp (θ j) (x j)) ≤ (S.U κ).cls fun j => S.mp (θ' j) (x j) :=
  S.cls_le_iff.2 ((s.symm.isNegligibleSize n).of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_mono le_sup_right), by
    rw [S.e_mp, S.e_mp, S.rk_eq]; exact sub_le_iff_le_add'.2 (length_map_sup_map_le_add_length_map_sub _ _ _)⟩))
end UltrafilterModuleSystem

end JetModuleSystems
