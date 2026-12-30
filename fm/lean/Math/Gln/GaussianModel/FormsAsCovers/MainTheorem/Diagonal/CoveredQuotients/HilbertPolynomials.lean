import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.WideRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.WildTensor

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.SheafComparison

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Tests.Filtration Robustness.Ranks
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (tw)

variable {P A A' R R' : Type} [Divisors P] [Ring A] [Ring A'] [Ring R] [BigLength R] [Ring R'] [BigLength R'] {d K K' : ℕ} {F : Tests.Filtration (convex P) d A}
  {F' : Tests.Filtration (convex P) d A'} {H : (convex P).Convex} {M N : GrMod (F.deg H) (Spaces R)} {η δ : ℝ} {p : Deg H → ℝ} {g : Deg H}

inductive Close (g : Deg H) (K : ℕ) : ℝ → GrMod (F.deg H) (Spaces R) → GrMod (F.deg H) (Spaces R) → Prop
  | hom {M N : GrMod (F.deg H) (Spaces R)} {η : ℝ} (f : M ⟶ N) : 0 ≤ η → (∀ n ∈ Icc 1 K, isoError (f.app (n • g)) ≤ η) → Close g K η M N
  | symm {M N : _} {η : ℝ} : Close g K η M N → Close g K η N M
  | trans {M N O : _} {η δ : ℝ} : Close g K η M N → Close g K δ N O → Close g K (η + δ) M O

namespace Close

theorem iso (e : M ≅ N) (z : 0 ≤ η) : Close g K η M N := .hom e.hom z fun n _ => (isoError_of_isIso ((GrMod.eval _ _ (n • g)).mapIso e).hom).trans_le z

theorem abs_le (h : Close g K η M N) (σ : _ → ℝ) {c : ℝ}
    (near : ∀ {M N : GrMod (F.deg H) (Spaces R)} {η} (f : M ⟶ N), 0 ≤ η → (∀ n ∈ Icc 1 K, isoError (f.app (n • g)) ≤ η) → |σ M - σ N| ≤ c * η) : |σ M - σ N| ≤ c * η := by
  induction h with
  | hom f z l => exact near f z l
  | symm _ l => rwa [abs_sub_comm]
  | trans _ _ a b => exact (abs_sub_le ..).trans ((add_le_add a b).trans (mul_add ..).ge)

theorem nonneg (h : Close g K η M N) : 0 ≤ η := by simpa using h.abs_le 0 (c := 1) (by simp +contextual)

theorem map (h : Close g K η M N) (Φ : GrMod (F.deg H) (Spaces R) ⥤ GrMod (F'.deg H) (Spaces R'))
    (same : ∀ n ∈ Icc 1 K', ∃ m ∈ Icc 1 K, ∀ {M N} (f : M ⟶ N), isoError ((Φ.map f).app (n • g)) = isoError (f.app (m • g))) : Close g K' η (Φ.obj M) (Φ.obj N) := by
  induction h with
  | hom f z l => exact .hom (Φ.map f) z fun n k => let ⟨m, k, e⟩ := same n k; (e f).trans_le (l m k)
  | symm _ l => exact l.symm
  | trans _ _ a b => exact a.trans b

theorem mono (h : Close g K η M N) (k : K' ≤ K) (l : η ≤ δ) : Close g K' δ M N :=
  add_sub_cancel η δ ▸ (h.map (𝟭 _) fun n m => ⟨n, Icc_subset_Icc_right k m, fun _ => rfl⟩).trans (iso (.refl _) (sub_nonneg.2 l))

theorem twist (h : Close g K η M N) (k : ℕ) (l : K' + k ≤ K) : Close g K' η (M.twist (k • g)) (N.twist (k • g)) :=
  h.map (GrMod.twistF _ _ (k • g)) fun n m => ⟨n + k, by grind, fun _ => by rw [add_smul]⟩

end Close

def Thick (g : Deg H) (Q : (F.axes H).Mod R) : Prop := Tendsto (fun θ : ℝ => loss g (θ • g) (F.of (θ • g) 1) Q) (𝓝[>] 0) (𝓝 0)

def Shape (g : Deg H) (K : ℕ) (η : ℝ) (M : GrMod (F.deg H) (Spaces R)) (p : Deg H → ℝ) : Prop :=
  ∃ Q : (F.axes H).Mod R, Thick g Q ∧ Q.obj.chi = p ∧ Close g K η M (coh 0 Q) ∧ ∀ n ∈ Icc 1 K, irreg Q (n • g) ≤ η

theorem Thick.of_thin {U} {Q : (F.axes H).Mod R} (mem : ∀ θ > (0 : ℝ), F.of (θ • g) 1 ∈ U) (t : Tendsto (fun θ : ℝ => thin U g (θ • g) Q) (𝓝[>] 0) (𝓝 0)) : Thick g Q :=
  squeeze_zero' (.of_forall fun _ => loss_nonneg ..) (eventually_mem_nhdsWithin.mono fun θ z => loss_le_thin (mem θ z) (of_mem ..)) t

theorem Thick.twist [NeZero d] [F.IsWhole] {Q : (F.axes H).Mod R} (t : Thick g Q) (cv : g ∈ (F.rich H).nef) (x : ℝ) : Thick g ((tw _ _ (x • g)).obj Q) :=
  squeeze_zero (fun _ => loss_nonneg ..) (fun _ => loss_tw (A := F.rich H) cv (.of_abs cv (le_refl |x|)) ..) (by simpa using t.const_mul (cost d |x|))

namespace Shape
variable (h : Shape g K η M p)
include h

theorem nonneg : 0 ≤ η := h.elim fun _ h => h.2.2.1.nonneg

theorem mono (k : K' ≤ K) (l : η ≤ δ) : Shape g K' δ M p := h.imp fun _ ⟨t, e, c, r⟩ => ⟨t, e, c.mono k l, fun n m => (r n (Icc_subset_Icc_right k m)).trans l⟩

theorem close (k : Close g K δ N M) : Shape g K (δ + η) N p := h.imp fun _ ⟨t, e, c, r⟩ => ⟨t, e, k.trans c, fun n m => le_add_of_nonneg_of_le k.nonneg (r n m)⟩

theorem iso (e : M ≅ N) : Shape g K η N p := zero_add η ▸ h.close (.iso e.symm le_rfl)

theorem map (Φ : GrMod (F.deg H) (Spaces R) ⥤ GrMod (F'.deg H) (Spaces R')) (same : ∀ {M N} (f : M ⟶ N) a, isoError ((Φ.map f).app a) = isoError (f.app a))
    (Ψ : (F.axes H).Mod R → (F'.axes H).Mod R') (rows : ∀ Q, Nonempty (coh 0 (Ψ Q) ≅ Φ.obj (coh 0 Q))) (len : ∀ Q j a, len ((coh j (Ψ Q)).obj a) = len ((coh j Q).obj a))
    (rank : ∀ Q j a, ∀ θ > (0 : ℝ), rank ((coh j (Ψ Q)).act a (a + θ • g) (F'.of (θ • g) 1)) = rank ((coh j Q).act a (a + θ • g) (F.of (θ • g) 1))) :
    Shape g K η (Φ.obj M) p := by
  obtain ⟨Q, t, rfl, c, r⟩ := h
  refine ⟨Ψ Q, t.congr' (eventually_mem_nhdsWithin.mono fun θ z => by simp only [loss, isoError_eq, len, rank _ _ _ θ z]), funext fun a => ?_,
    add_zero η ▸ (c.map Φ fun n m => ⟨n, m, (same · _)⟩).trans (.iso (rows Q).some.symm le_rfl), fun n m => le_of_eq_of_le ?_ (r n m)⟩
  · obtain ⟨_, u, v⟩ := ((Frame.chi_eq_sum (Ψ Q) a).and (Frame.chi_eq_sum Q a)).exists
    simp only [u, v, len]
  · simp only [irreg, ← (hasSum_row ..).tsum_eq, len]

theorem res [F'.IsWhole] (pos : 0 ≤ g.1) {ρ : A' →+* A} {mem} (k : PartialClassEmbedding.Proper (F.axes H) (F'.axes H) (Map.alg (F := F') (F' := F) ⟨.id _, ρ, mem⟩)) :
    Shape g K η (Map.res (F := F') (H := H) ⟨.id _, ρ, mem⟩ M) p :=
  let f : Grand.AxesMap (F'.axes H) (F.axes H) := ⟨.id _, _, Map.alg_mem (F := F') (F' := F) ⟨.id _, ρ, mem⟩, k.central, k.noZero⟩
  h.map (GrMod.restrictF _ _ _ f.mem) (fun _ _ => rfl) (Far.Line.direct f) (Far.Line.coh_direct f 0) (fun _ _ _ => Far.Line.len_direct ..) fun Q j a θ z =>
    (Far.Line.rank_direct f (by simpa using of_mem ..) j Q).trans (by simp only [f]; rw [Map.alg_of _ (F'.one (smul_nonneg z.le pos)), map_one]; rfl)

theorem twist [NeZero d] [F.IsWhole] (cv : g ∈ (F.rich H).nef) (k : ℕ) (l : K' + k ≤ K) : Shape g K' η (M.twist (k • g)) (p <| · + k • g) := by
  obtain ⟨Q, t, rfl, c, r⟩ := h
  refine ⟨(tw _ _ (k • g)).obj Q, Nat.cast_smul_eq_nsmul ℝ k g ▸ t.twist cv k, by ext; simp [Large.chi], add_zero η ▸ 
    (c.twist k l).trans (.iso (Rate.Fast.rows_tw 0 _ Q).some.symm le_rfl), fun n m => ?_⟩
  rw [Frame.irreg_tw, ← add_smul]; exact r _ (by grind)

theorem irregularity_le_of_same_axes (𝔸 : Axes (F.deg H) d) [Same (F.axes H) 𝔸] (e : 𝔸.h = g) {n} (one : 1 ≤ n) (l : n + d < K) : koszulHomologyLength₃ 𝔸 M (n • g) ≤ 2 * (2 ^ (d + 1) * (d + 2) * η) := by
  obtain ⟨Q, -, -, c, r⟩ := h
  have sum {f : Deg H → ℝ} {η} (h : ∀ n ∈ Icc 1 K, f (n • g) ≤ η) : 2 ^ (d + 1) * ∑ j ∈ range (d + 2), f (n • g + j • 𝔸.h) ≤ 2 ^ (d + 1) * (d + 2) * η := by
    grw [e, sum_le_card_nsmul _ _ η fun j m => add_smul n j g ▸ h _ (by grind)]; simp [mul_assoc]
  linarith [le_of_abs_le (c.abs_le (koszulHomologyLength₃ 𝔸 · (n • g)) fun f _ h => (abs_koszulHomologyLength_sub_le_sum_isoError f).trans (sum (f := (isoError <| f.app ·)) h)),
    (defect_coh_le_sum_irreg (𝔸 := 𝔸) Q).trans (sum r)]

end Shape

theorem Shape.succ [NeZero d] [F.IsWhole] {k : ℕ} (h : Shape g (K + 1) η (M.twist (k • g)) (p <| · + k • g)) (cv : g ∈ (F.rich H).nef) :
    Shape g K η (M.twist ((k + 1) • g)) (p <| · + (k + 1) • g) := by
  have e (c) : c + 1 • g + k • g = c + (k + 1) • g := by module
  simpa only [e] using (h.twist cv 1 le_rfl).iso (N := M.twist ((k + 1) • g)) (Hom.isoMk' (fun c => castIso M (e c)) fun a b _ _ => Hom.cast_comm M (e a) (e b) rfl rfl rfl)

variable (d) [NeZero d]

theorem exists_unique : ∃ K : ℕ, ∀ {P R : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] {X : Model P d} {H} {M : GrMod (X.self.all.deg H) (Spaces R)} {t : Test H}
    {g a η δ p q}, IsAmple (X.self.all.rich H) g → 0 ≤ g.1 → 0 ≤ a → (∀ Q : (X.self.all.axes H).Mod R, Thick g Q → |t Q.obj.chi| ≤ a * size g Q) → Shape g K η M p → Shape g K δ M q →
      |t p - t q| ≤ 2 * a * K * (η + δ) := by
  refine (Far.Line.exists_isTestExtension d).exists.imp fun K worth P R _ _ _ _ X H M t g a η δ p q am pos z bound u v => ?_
  have same {Q : (X.self.all.axes H).Mod R} := tendsto_congr' (l₂ := 𝓝 0) (eventually_mem_nhdsWithin (a := 0) (s := .Ioi 0) |>.mono fun (θ : ℝ) (p : 0 < θ) =>
    Far.Line.thin_equations (h := g) (g := θ • g) (E := Q) (smul_nonneg p.le pos))
  obtain ⟨σ, w⟩ := @worth ⟨⟨X.self.all.rich H, ⟨R⟩⟩, Frame.moves X.self H, g, am, Far.Line.equations _ H, ∅, ∅⟩ (t ·.obj.chi) a rfl
    ⟨fun _ => False.elim, fun _ => False.elim⟩ (fun _ _ _ x _ _ _ => (congrArg t (funext fun a => chi_additive _ _ a x)).trans (map_add ..)) z fun Q k => bound Q (same.1 k.thick)
  have key {η p} : Shape g K η M p → |σ M - t p| ≤ a * K * η + a * (K * η) := fun ⟨Q, thick, e, c, r⟩ => (abs_sub_le ..).trans
    (add_le_add (c.abs_le σ fun f _ l => (w.near f l).trans (mul_assoc ..).ge) (e ▸ w.rows ⟨same.2 thick, fun _ => False.elim, fun _ => False.elim⟩ r))
  linarith [key u, key v, abs_sub_le (t p) (σ M) (t q), abs_sub_comm (t p) (σ M)]

end FormsAsCovers.Summit.Diagonal.SheafComparison
