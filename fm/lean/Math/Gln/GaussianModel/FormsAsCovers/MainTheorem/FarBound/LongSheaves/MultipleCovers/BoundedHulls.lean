import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.SubspaceFiltration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.ApproximatelyExactProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.FixedAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.GeneratedLattice

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Double

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Diagonal.Seeds
open Diagonal.LatticeTranslates (spanned_keeps)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {h : (Summit.convex P).Convex} {θ δ : ℝ} {m : ℝ≥0} {D : P → ℝ}

open Summit.Model in
theorem wild_smul (g : 𝔖) (s) : wild X (g • s) = g • wild X s := by
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective tripleUltrafilter s
  simp only [UltraPower.smul_mk, wild_mk, map_smul]; exact (smul_mk₃ g _).symm

open Summit.Model Summit.Model.Over in
theorem wild_copy (cv : IsConvex D) {s} (m : wild X s ∈ X.self.wideSec D) : ∀ g : 𝔖, wild X (g • s) ∈ X.self.wideSec D := by
  obtain ⟨y, e, t⟩ := (mem_wideSec cv).1 m
  rw [(X.self.hasBasis_nearby D).tendsto_right_iff] at t
  exact fun g => (mem_wideSec cv).2 ⟨(g • y ·), by rw [wild_smul, ← e, smul_mk₃], (X.self.hasBasis_nearby D).tendsto_right_iff.2 fun ε p => (t ε p).mono fun q ⟨τ, a, β, b, k⟩ =>
    let ⟨τ', a, (x : X.self.fn τ' = g • X.self.fn τ)⟩ := Model.Over.smul_mem_sections_of_mem g ⟨τ, a, rfl⟩
    let ⟨β', b, (z : X.self.fn β' = g • X.self.fn β)⟩ := Model.Over.smul_mem_sections_of_mem g ⟨β, b, rfl⟩
    ⟨τ', a, β', b, by simpa only [x, z, ← smul_mul', ← smul_sub, Laurent.rank_smul] using k⟩⟩

variable [NeZero d] {A : Native X} (L : A.Limit) {U V : A.Sub}

theorem lim_square (keeps : ∀ ⦃Z⦄, A.Full Z → 𝔤 Z ⊥ ≠ ∞ → 𝔤 Z ⊥ ≤ 𝔤 (L.lim Z) ⊥) {π : Module.End A.R A.N} {π' : Module.End L.R L.N}
    (comm : ∀ (c : X.self.C) v, π (A.y (emb _ _ c) v) = A.y (emb _ _ c) (π v)) (lift : ∀ Z, (L.lim Z).map π' = L.lim (Z.map π))
    (u : A.Full U) (v : A.Full V) (a : 𝔤 U ⊥ ≠ ∞) (b : 𝔤 V ⊥ ≠ ∞) :
    L.lim (U ⊓ V.comap π) ≤ L.lim U ⊓ (L.lim V).comap π' ∧ 𝔤 (L.lim U ⊓ (L.lim V).comap π') (L.lim (U ⊓ V.comap π)) = 0 := by
  have le : L.lim (U ⊓ V.comap π) ≤ L.lim U ⊓ (L.lim V).comap π' :=
    le_inf (L.mono inf_le_left) (Submodule.map_le_iff_le_comap.1 ((lift _).trans_le (L.mono (Submodule.map_le_iff_le_comap.2 inf_le_right))))
  obtain ⟨x, y⟩ := ENNReal.add_ne_top.1 ((Wide.gauge_square 𝔤 π U V).trans_ne (ENNReal.add_ne_top.2 ⟨a, b⟩))
  have p := keeps (Wide.full_inf u (V := V.comap π) fun c w m => by simpa only [Submodule.mem_comap, comm] using v c m) x
  have q := keeps (Wide.full_join (U := U.map π) (fun c => Submodule.map_le_iff_le_comap.2 fun w m => ⟨_, u c m, comm c w⟩) v) y
  refine ⟨le, nonpos_iff_eq_zero.1 (Wide.gauge_le_of_le _ le (ne_top_of_le_ne_top x (L.gauge_bot _)) (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top y (L.gauge_bot _)) ?_))⟩
  calc _ = 𝔤 (L.lim U) ⊥ + 𝔤 (L.lim V) ⊥ := by rw [L.sup, ← lift, Wide.gauge_square]
    _ ≤ 𝔤 U ⊥ + 𝔤 V ⊥ := add_le_add (L.gauge_bot _) (L.gauge_bot _)
    _ ≤ _ := by rw [← Wide.gauge_square 𝔤 π, add_zero]; exact add_le_add p q

theorem hull_step {a : Deg h} (up : 0 ≤ h.1) (θ0 : 0 < θ) (above : IsConvex (a.1 - θ • h.1)) (pos : 0 < δ) (small : 2 * d * δ ≤ 1) (size : 𝔤 (L.hull V a) ⊥ ≤ m) :
    𝔤 (L.hull V (a + δ • θ • h.1)) (L.hull V a) ≤ .ofReal (2 * d * δ * m) := by
  obtain ⟨K, x, y⟩ := ((Transport.IsAmple.polar (A := X.self.all.rich h)).smul θ0 |>.eventually a).exists
  exact L.hull_gap (h := ⟨θ • h.1, Divisors.smul_mem θ0.le h.2⟩) (a := ⟨a.1, K, by first | exact ⟨x, y⟩ | exact ⟨y, x⟩⟩) pos small above
    (le_add_of_nonneg_right (smul_nonneg pos.le (smul_nonneg θ0.le up))) size le_rfl

variable {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ}

variable (f : Subquotient₃.ScaledKernel κ t) {𝔅 : (P → ℝ) → Set X.self.Fn} (spans : B.Spans 𝔅 wide) {l : Filter I} {E : I → B.cone} (deep : Tendsto E l B.deep)
  {h : I → (Summit.convex P).Convex} (under : ∀ᶠ i in l, (E i).1 ≤ (h i).1) {A : I → Native X} (L : ∀ i, (A i).Limit) {V : ∀ i, (A i).Sub} {a : ∀ i, Deg (h i)} (pos : 0 < θ)
  (above : ∀ᶠ i in l, IsConvex ((a i).1 - θ • (h i).1)) (size : ∀ᶠ i in l, (Grand.ParametrisedFamilies.gauge _) ((L i).hull (V i) (a i)) ⊥ ≤ m)

include spans deep under pos above size

theorem isDeep_moved (j : UltraPower X.F tripleUltrafilter →+* UltraPower X.F tripleUltrafilter) (copy : ∀ s, ∃ g : 𝔖, g • s = j s) :
    Pairing.IsDeep (𝓢 := fun i => f.scene { (L i).host with y := (L i).host.y.comp j }) l fun i => (L i).hull (V i) (a i) := by
  have moved {D s} (cv : IsConvex D) (m : wild X s ∈ X.self.wideSec D) : wild X (j s) ∈ X.self.wideSec D := (copy s).elim fun g e => e ▸ wild_copy cv m g
  refine ⟨fun i c mem v k => ?_, ⟨m, size⟩, fun E₀ => ENNReal.tendsto_nhds_zero.2 fun ε p => ?_⟩
  · obtain ⟨x, e⟩ := f.flows.consts c mem
    exact spanned_keeps (F := X.self.wide) (w := (L i).w) (s := wild X (j (f.ψ c))) (by rw [sub_self, ← e]; exact moved (zero_mem (Summit.convex P).Convex) (wild_const x)) k
  have tiny (c : ℝ) : Tendsto (fun δ : ℝ => 2 * d * δ * c) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨δ, q, small, le⟩ := (((tiny 1).eventually_le_const one_pos).and ((ENNReal.tendsto_ofReal (tiny m)).eventually_le_const (u := ε) (by simpa))).exists_gt
  obtain ⟨n, maps⟩ := f.flows.wide E₀
  have z := mul_pos q pos
  filter_upwards [under, above, size, deep.eventually (spans.wide n _ z), deep.eventually (B.eventually_le 0 one_pos)] with i under above size based up
  let : Module (L i).R (Subquotient₃.ScaledKernel.Space { (L i).host with y := (L i).host.y.comp j } f) := (L i).module
  refine le_trans (Gauge.mono_left 𝔤 (iSup₂_le fun s mem => Submodule.map_le_iff_le_comap.2 ?_))
    ((hull_step (L i) (le_trans (by simpa using up) under) pos above q (by simpa using small) size).trans le)
  have k := moved (Divisors.smul_mem z.le (B.convex (E i).2)) ((based _ (maps mem)).mem (fun _ => spans.exact) (B.convex (E i).2) z.le)
  exact spanned_keeps (w := (L i).w) (s := wild X (j (f.ψ s)))
    (Model.Over.wideSec_mono (by rw [add_sub_cancel_left, smul_smul]; exact smul_le_smul_of_nonneg_left under z.le) k)

theorem isDeep_hull : Pairing.IsDeep (𝓢 := fun i => f.scene (L i).host.even) l fun i => (L i).hull (V i) (a i) :=
  isDeep_moved f spans deep under L pos above size ev fun _ => ⟨_, rfl⟩

theorem isDeep_ambient : Pairing.IsDeep (𝓢 := fun i => f.scene (L i).host) l fun i => (L i).hull (V i) (a i) :=
  isDeep_moved f spans deep under L pos above size (.id _) fun _ => ⟨1, one_smul ..⟩

end FormsAsCovers.Summit.Far.Double
