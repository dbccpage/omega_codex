import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.FineSheaves.FreeThickening
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.QuotientComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open CategoryTheory QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Finset Seeds PartialClassEmbedding Robustness.Ranks ZeroObject
open Robustness (Sub)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem PartialClassEmbedding.related_le {r N : ℕ} {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Stage r} {T : ∀ i, Test (L i).𝔸} {σ} {a m : ℝ} {η ζ : ℝ≥0} {x : ι → ℝ} {G : ∀ i, _}
    (rank : Robustness.Ranks.IsRank 𝒰 (L := L) N σ) (suits : ∀ i, (T i).Suits (L i)) (pos : 0 ≤ a) (related : ∀ᶠ i in 𝒰, (T i).Related N m η ζ (x i) (G i))
    (link : ∀ ⦃M⦄ ⦃x : ι → ℝ⦄, (∀ᶠ i in 𝒰, ∃ V ρ Γ Z b, G i V ρ Γ ∧ (T i).Pair N Γ Z m (x i + b) b η ∧ M i = Γ.sp Z) → ∀ᶠ i in 𝒰, |a * σ M - x i| ≤ N * η) :
    ∀ᶠ i in 𝒰, |x i| ≤ 2 * (N * η + a * (N * (N * ζ))) := by
  have unit (i) := (suits i).unit
  have data : ∀ᶠ i in 𝒰, ∃ (M : (L i).Mod) (y : Bool → ℝ), y true - y false = x i ∧ ∀ k, ∃ (M' : (L i).Mod) (f : M ⟶ M'),
      (∃ V ρ Γ Z b, G i V ρ Γ ∧ (T i).Pair N Γ Z m (y k + b) b η ∧ M' = Γ.sp Z) ∧ ∀ n ∈ Icc 1 N, len (M'.obj (n • (L i).h)) ≤ m ∧ isoError (f.app (n • (L i).h)) ≤ ζ := by
    filter_upwards [related] with i ⟨V, ρ, Φ, W, y, fin, e, h⟩
    refine ⟨Φ.sp W, y, e, fun k => ?_⟩
    obtain ⟨Γ, Z, f, b, p, ⟨comm, good⟩, into, size⟩ := h k
    obtain ⟨g, eq⟩ := fin.exists_hom (C := W) (C' := Z) p.finite comm (into · |>.1) (into · |>.2)
    refine ⟨_, g, ⟨V, ρ, Γ, Z, b, good, p, rfl⟩, fun n o => ⟨p.finite.len_sp_obj_eq_toReal.trans_le ((ENNReal.toReal_mono (p.finite _) ((𝔤).anti_right bot_le)).trans
      (p.bounded _ ((suits i).h ▸ sub_mem_nef (L i).A (mem_Icc.1 o).2))), ?_⟩⟩
    have top (D) := ne_top_of_le_ne_top (p.finite.ne_top (Z.row D)) ((𝔤).mono_left (into D).1)
    have k := ENNReal.toReal_le_add (size n o) (ENNReal.mul_ne_top (by simp) (top _)) (by simp)
    rw [ENNReal.toReal_add (a := 𝔤 _ _) (b := 𝔤 _ _) (fin.ne_top _) (p.finite.ne_top _), ENNReal.toReal_mul] at k
    rw [Far.Line.isoError_eq_sub, eq, fin.len_sp_obj_eq_toReal, p.finite.len_sp_obj_eq_toReal]; exact sub_le_iff_le_add'.2 k
  obtain ⟨s, mem : ∀ᶠ i in 𝒰, i ∈ s, data⟩ := data.exists_mem
  have _ (i) : Nonempty (L i).Mod := ⟨0⟩
  choose! M y diff M' data using data
  choose! f pair near using data
  have key (k) : ∀ᶠ i in 𝒰, |a * σ M - y i k| ≤ N * η + a * (N * (N * ζ)) := by
    have fit : IsFit 𝒰 N (M' · k) := ⟨m, mem.mono fun i o n l => ⟨(near i o k n l).1, by simp [Kind.Inverts, unit]⟩⟩
    have close := rank.near (η := N * ζ) (f · k) ((isFit_iff unit (f · k) (mem.mono (near · · k · · |>.2))).2 fit) fit
      (mem.mono fun i o => (sum_le_sum (near i o k · · |>.2)).trans (by simp))
    refine (link (M := (M' · k)) (x := (y · k)) (mem.mono (pair · · k))).mono fun i h => ?_
    grw [abs_sub_le _ (a * σ (M' · k)), h, ← mul_sub, abs_mul, abs_of_nonneg pos, close, add_comm]
  filter_upwards [mem, key true, key false] with i o p q
  rw [← diff i o]; rw [abs_le] at p q ⊢; constructor <;> linarith

variable {P I κ : Type} [Divisors P] {d N : ℕ} [NeZero d] {X : Model P d} {wide : ℕ → Set (GaussianFoundations.Laurent.UltraPower X.F tripleUltrafilter)}

theorem TrueValuedModule.bedded {A : TrueValuedModule X} {h δ ν η U V ρ M} (c : A.host.Covered (h := h) wide N δ ν η U V ρ M) (big : 0 ≤ h.1) (odd : ∀ k, A.Odd wide (U k)) :
    SheafComparison.AdaptedToRay (flatGroundFieldEmbedding A.Y) N ν η M := by
  obtain ⟨k, F, p, comm, finite, bound, image⟩ := c
  obtain ⟨B, ι, all, shows, hall⟩ := exists_freeCoverSubspace_hall F (odd k) big (finite (odd k).full (odd k).finite) (δ • (convex P).polar h)
  refine ⟨B, _, ι, fun _ => p ∘ₗ Submodule.subtype _, all, shows, hall, fun x m => ?_, fun a b x m v =>
    (comm _ _).trans (congrArg (ρ · _) (DirectSum.decompose_of_mem_same (X.self.all.deg h) m)), fun n m => by
      erw [LinearMap.range_comp, Submodule.range_subtype]; exact image n (mem_Icc.1 m).2⟩
  refine (shows.reach (all ▸ trivial) (all ▸ trivial) (B.R.one _)).ge.trans (ENNReal.toReal_le_coe_of_le_coe ((Rk.mono_left le_top).trans ((Rk.top_bot_subtype _).trans_le ?_)))
  refine (Rk.mono_left fun v k => ?_).trans ((gauge_is_Rk ..).ge.trans bound)
  simpa using F.lattice _ (b := (N + δ) • (convex P).polar h) 1 (one_mem_secs_of_nonneg ((smul_nonneg (sub_nonneg.2 m.2) big).trans_eq
    (show _ = (N + δ) • h.1 - (x • h.1 + δ • h.1) by module))) v k

theorem SheafComparison.HasLinks.compares (links : HasLinks d N) {B : Base X} {H : P → ℝ} {l : Filter I} {E : I → B.cone} {h : I → (convex P).Convex}
    {eq : ∀ i, (h i).1 = H + E i} {deep : Tendsto E l B.deep} {A : I → TrueValuedModule X} {T : ∀ i, Test (X.self.all.axes (h i))}
    {g : ∀ i, κ → Deg (h i)} {a : ℝ} {U : ∀ i, Bool → (A i).host.Sub} (large : ∀ i, IsLarge (h i).1) (plain : ∀ i, X.IsBig (h i) ∧ (T i).IsPlain)
    (norm : Transport.Deep X l (H := h) (T · |>.lin) (fun i => Subtype.val '' Set.range (g i)) (fun i => (convex P).polar (h i)) a)
    (inside : ∀ᶠ i in l, (∀ j, 0 ≤ (g i j).1) ∧ ∀ k, (A i).Odd wide (U i k)) :
    Deep.Compares (B := B) (H := H) (l := l) ⟨E, h, eq, deep, (A · |>.host)⟩ wide T g N (2 * (N * (N + 1))) a U := by
  intro 𝒰 le δ m ν η ζ x _ suits small mem pos related
  replace inside := inside.filter_mono le
  obtain ⟨σ, rank, link⟩ := links (𝒰 := 𝒰) (fun i => flatGroundFieldEmbedding (A i).Y) (𝒦 := (.range <| g ·)) (T := T) large (fun i => ⟨(plain i).1, (plain i).2, suits i⟩)
    ((inside.and small).mono fun i k => Set.forall_mem_range.2 fun j => ⟨k.1.1 j, k.2.1 _ ⟨_, ⟨j, rfl⟩, rfl⟩⟩) mem fun _ lim ε p =>
      let ⟨ι, f, b, θ, x, y, z⟩ := norm lim ε p; ⟨ι, f, b, θ, x, y, le z⟩
  refine (related_le rank suits mem.1.le related fun M x h => link (m := m) (ν := ν) pos ?_).mono fun i k => k.trans ?_
  · filter_upwards [h, inside] with i ⟨V, ρ, Γ, Z, b, covered, pair, e⟩ ⟨_, odd⟩
    exact ⟨V, ρ, Γ, Z, b, pair, TrueValuedModule.bedded covered (plain i).1.nonneg odd, e⟩
  have := mem.1
  push_cast; linarith [show (0 : ℝ) ≤ N * (N * η + a * ζ) by positivity]

end FormsAsCovers.Summit.Diagonal
