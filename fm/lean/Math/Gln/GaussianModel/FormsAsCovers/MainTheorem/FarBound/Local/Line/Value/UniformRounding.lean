import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Pencil
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.SpanExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.ApproximateRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.NoCommonZero

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset GenericFibreTheory.Rational Function Robustness.Ranks Tests.Filtration
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor points irreg irreg_nonneg)

section
variable {P A : Type} [Ring A] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} [F.IsWhole] {H : S.Convex} {a g g' : S.under H} {V : P → ℝ} {t t' : A}

theorem generates_unit (v : V ∈ S.Convex) (e : g.1 = 0 ⊔ V) (m : t ∈ F.sec g) (m' : t' ∈ F.sec (-V)) (inv : t * t' = 1) (c : (a + g - (d + 1) ^ 2 • g).1 ∈ S.Convex) :
    Generates (F.deg H) (F.of g 1) (F.of g t) a g := fun _ mem => by
  obtain ⟨s, k, rfl⟩ := exists_of mem
  obtain ⟨x, -, mem, ex⟩ := F.params (nsmul_mem (S.sup_mem (zero_mem _) v) (d + 1))
  choose p u q w _ _ sum using fun i => F.skoda (zero_mem _) v (mem i)
  simp only [← e, IsWhole.zero, zero_smul, add_zero] at ex u w sum
  obtain ⟨b, n, rfl⟩ := Summit.Model.exists_sum_of_koszul (x := x) (s := s) (N := fun n => F.sec (↑(a + g - (d + 1) ^ 2 • g) + n • (d + 1) • g.1))
    (by convert k using 2; push_cast; module) fun z m k => let ⟨b, _, m, _, e⟩ := ex _ c z 0 m (fun _ => zero_mem _) k; ⟨b, m, e⟩
  have one : ∑ i, p i * b i ∈ F.sec a := sum_mem fun i _ => by convert F.mul (u i) (n i) using 2; push_cast; module
  have two : t' * ∑ i, q i * b i ∈ F.sec a := by convert F.mul m' (sum_mem fun i _ => F.mul (w i) (n i)) using 2; push_cast; module
  have pos : 1 ∈ F.sec g := F.one (e ▸ le_sup_left)
  refine ⟨_, of_mem .., _, of_mem .., (congrArg₂ _ (of_mul pos one rfl) (of_mul m two rfl)).symm.trans ((of_add (g := g + a) (F.mul pos one) (F.mul m two)).symm.trans ?_)⟩
  simp only [← mul_assoc, inv, one_mul, ← sum_add_distrib, ← add_mul, sum, Subring.mem_center_iff.1 (x _).2, add_comm g]

theorem noZero_unit (z : g.1 ⊓ g'.1 = 0) (m : t ∈ F.sec g) (m' : t' ∈ F.sec ↑(g' - g)) (inv : t' * t = 1) : (F.axes H).NoZero {F.of g 1, F.of g t} := fun j =>
  ((F.cox H).apart z j).imp fun _ k => Ideal.span_le.2 (Set.pair_subset (Ideal.subset_span (.inl rfl))
    (Set.mem_of_eq_of_mem (inv ▸ of_mul m' m (sub_add_cancel ..) : F.of g' 1 = _) (Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr rfl))))) k

end

variable {G B S ι : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] [Fintype ι] [DecidableEq ι] {a b c g : G} {Z A : GrMod 𝒜 (Spaces R)} {Q : 𝔸.Mod R}

theorem isFreeAt_pair {n le x y p q} {N : GrMod 𝒜 (ModuleCat.{0} R)} (h : (Family.pair (n := n) (g := g) le x y p q).Exact N (c + g)) : IsFreeAt N x.1 y.1 c g := by
  replace h : ((Family.pair le x y p q).op N (c + g) (c + g + g)).ker ≤ ((Family.pair le x y p q).op N (c + g - g) _).range := h
  rw [add_sub_cancel_right] at h
  refine ⟨fun v => ?_, fun {u v} z => ?_⟩
  · obtain ⟨w, e⟩ := @h ![0, 0, 0, v] (funext fun i => (Family.op_apply ..).trans <| by fin_cases i <;> simp [Fin.sum_univ_four])
    exact ⟨-w 2, w 1, by simpa [Fin.sum_univ_four, add_comm] using (Family.op_apply ..).symm.trans (congrFun e 3)⟩
  obtain ⟨w, e⟩ := @h ![0, v, -u, 0] (funext fun i => (Family.op_apply ..).trans <| by fin_cases i <;> simp [Fin.sum_univ_four, (add_comm ..).trans z])
  exact ⟨w 0, by simpa [Fin.sum_univ_four] using And.intro ((Family.op_apply ..).symm.trans (congrFun e 2)) ((Family.op_apply ..).symm.trans (congrFun e 1))⟩

variable (u : Z ⟶ A) (v : Z ⟶ coh 0 Q)

def spanError (c : G) : ℝ := isoError (u.app c) + isoError (v.app c) + irreg Q c

theorem spanError_unit {t t' : B} (m : t ∈ 𝒜 (b - a)) (e : t' * t = 1) (e' : t * t' = 1) : spanError u v a = spanError u v b := by
  let i (M : GrMod 𝒜 (Spaces R)) : M.obj a ≅ M.obj b := ⟨M.act a b t, M.act b a t', by rw [M.act_comp m, e, M.act_one], by rw [M.act_comp' m, e', M.act_one]⟩
  have k {M N : GrMod 𝒜 (Spaces R)} (φ : M ⟶ N) : isoError (φ.app a) = isoError (φ.app b) := (isoError_eq_sub _).trans <| .trans
    congr($(len_congr (i M)) + $(len_congr (i N)) - 2 * $(rank_congr (f := φ.app a) (i M) (i N) (φ.comm ..))) (isoError_eq_sub _).symm
  rw [spanError, k, k, irreg, len_congr (i _), (hasSum_row Q a).unique (by simpa only [len_congr (i _)] using hasSum_row Q b)]; rfl

set_option maxHeartbeats 800000 in
theorem exists_stretch [Module ℝ G] {x y : ι → Form 𝒜} (deg : ∀ i, (y i).g = (x i).g) (no : ∀ i, 𝔸.NoZero {(x i).x, (y i).x}) (𝔹 : Axes 𝒜 r) (b : G) {N D top : ℕ} {e : ℝ}
    (gen : ∀ (j : ℕ) n i, D < n i → Generates 𝒜 (x i).x (y i).x (node x (j • 𝔹.h) n) (x i).g) (mono : ∀ c i, Mono (A.act c (c + (x i).g) (x i).x))
    (free : ∀ j < N, ∀ n ≤ fun _ => top, ∀ i, IsFreeAt ((rowModuleFunctor R 𝒜).obj A) (x i).x (y i).x (node x (b + j • 𝔹.h) n) (x i).g)
    (size : ∀ j < N, ∃ (α β : ι → ℝ) (γ : ℝ), ∀ n ≤ fun _ => top, len (A.obj (node x (b + j • 𝔹.h) n)) = (∏ i, (α i + n i * β i)) * γ)
    (near : ∀ j < N, ∀ n ≤ fun _ => D + 1, ∀ c, c = node x (b + j • 𝔹.h) n → IsIso (u.app c) ∧ isoError (v.app c) + irreg Q c ≤ e ∧ koszulHomologyLength₃ 𝔹 A (c - r • 𝔹.h) ≤ e) :
    ∃ (Γ : _) (u : Γ ⟶ A) (v : Γ ⟶ coh 0 Q), ∀ j < N, ∀ o ∈ Icc 1 top,
      spanError u v (node x (b + j • 𝔹.h) fun _ => o) ≤ 2 * ((8 * (top + 1)) ^ Fintype.card ι * (((r + 2) ^ N + 2) * e)) := by
  obtain ⟨Γ, s, h⟩ := exists_grown (biprod.lift u v) biprod.fst b
  refine ⟨Γ, s ≫ biprod.fst, s ≫ biprod.snd, fun j l o m => ?_⟩
  obtain ⟨one, le⟩ := mem_Icc.1 m
  have bij {c} (_ : IsIso (u.app c)) : Bijective fun z => ((rowModuleFunctor R 𝒜).map biprod.fst).app c (((rowModuleFunctor R 𝒜).map (biprod.lift u v)).app c z) := by
    have := ConcreteCategory.bijective_of_isIso (((isFinite R).ι ⋙ points R).map (u.app c))
    rwa [← GrMod.congr_app (biprod.lift_fst u v) c, GrMod.comp_app, Functor.map_comp] at this
  have inj n (k : n ≤ fun _ => o) : Mono ((s ≫ biprod.fst).app (node x (b + j • 𝔹.h) n)) := (h _).2.1 <| grown_injective (D := D) deg (free j l)
    (bij (near j l 0 zero_le _ (by simp [node])).1).2 (fun n i k => ⟨by convert gen 0 n i k using 1; simp [node], by convert gen j n i k using 1; simp [node, add_assoc]⟩)
    (fun n k => (bij (near j l n k _ rfl).1).1) fun i => (k i).trans le
  have first (n) (k : n ≤ 1) (j) (l : j < N) : rank ((cokernel.π (s ≫ biprod.fst)).app (node x (b + j • 𝔹.h) n)) ≤ (r + 2) ^ j * e ∧ 0 ≤ e := by
    have reg j l := (near j l n (fun i => (k i).trans le_add_self) _ rfl).2.2
    have pos := koszulHomologyLength_nonneg₂.trans (reg j l)
    refine ⟨?_, pos⟩
    induction j with
    | zero =>
      have free := free 0 l
      rw [zero_smul, add_zero] at free ⊢
      have := (h _).2.2 (grown_onto free (bij (near 0 l 0 zero_le _ (by simp [node])).1).2 n fun i => (k i).trans (one.trans le))
      rwa [rank_cokernel, rank_of_epi, sub_self, pow_zero, one_mul]
    | succ j ih =>
      have := rank_app_le_mul_add_koszulHomologyLength (𝔸 := 𝔹) (c := node x (b + j • 𝔹.h) n - r • 𝔹.h) (cokernel.π (s ≫ biprod.fst))
      grw [sub_add_cancel, ih (by omega), reg j (by omega), show node x (b + j • 𝔹.h) n - r • 𝔹.h + (r + 1) • 𝔹.h = node x (b + (j + 1) • 𝔹.h) n by unfold node; module] at this
      exact this.trans (by linear_combination le_mul_of_one_le_left pos (one_le_pow₀ (a := (r + 2 : ℝ)) (n := j) (by norm_cast; omega)))
  have := inj _ le_rfl
  refine (le_spanError₂ _ (s ≫ biprod.fst) _).trans (mul_le_mul_of_nonneg_left (box_le (b := fun n => spanError₂ A (s ≫ biprod.snd) (node x (b + j • 𝔹.h) n)) (fun _ => one)
    (fun n k => ?_) fun n k i ε p q => ?_) two_pos.le)
  · obtain ⟨⟨small, pos⟩, iso, k, -⟩ := And.intro (first n k j l) (near j l n (fun i => (k i).trans le_add_self) _ rfl)
    generalize node x (b + j • 𝔹.h) n = c at *
    have eq : (s ≫ biprod.snd).app c = (s ≫ biprod.fst).app c ≫ inv (u.app c) ≫ v.app c := by
      simpa [sub_eq_zero] using (h c).1 ((biprod.snd (X := A) (Y := coh 0 Q)).app c - (biprod.fst (X := A) (Y := coh 0 Q)).app c ≫ inv (u.app c) ≫ v.app c)
        (by rw [Preadditive.comp_sub, ← GrMod.comp_app, ← GrMod.comp_app_assoc]; simp)
    have s := rank_sylvester ((s ≫ biprod.fst).app c) (inv (u.app c) ≫ v.app c)
    rw [← eq, rank_epi_comp] at s
    grw [rank_cokernel, pow_le_pow_right₀ (show (1 : ℝ) ≤ r + 2 by norm_cast; omega) l.le] at small
    rw [isoError_eq_sub, len_congr (asIso (u.app c))] at k
    have f := And.intro (abs_le.1 (Frame.abs_chi_le Q c)) (And.intro ((rank_le_src (v.app c)).trans_eq (len_congr (asIso (u.app c)))) (rank_le_tgt (v.app c)))
    have : |len (A.obj c) - Q.obj.chi c| ≤ e := by refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [f, k]
    rw [spanError₂]; linarith only [this, f, k, s, small]
  have low (z) (l : z ≤ 1) : update n i z ≤ fun _ => o := update_le_iff.2 ⟨l.trans one, fun j _ => k j⟩
  have eq z : node x (b + j • 𝔹.h) (update n i z) = node x (b + j • 𝔹.h) (update n i 0) + z • (x i).g := by rw [← node_add]; congr 1; ext; simp only [Pi.add_apply]; grind
  obtain ⟨α, β, γ, size⟩ := size j l
  replace size z (l : update n i z ≤ fun _ => o) : len (A.obj (node x (b + j • 𝔹.h) (update n i z))) = (α i + z * β i) * (∏ i ∈ univ.erase i, (α i + n i * β i)) * γ := by
    rw [size _ fun i => (l i).trans le, ← mul_prod_erase _ _ (mem_univ i), update_self, prod_congr rfl fun _ m => by rw [update_of_ne (ne_of_mem_erase m)]]
  have next := (eq 1).trans (congrArg _ (one_smul ..))
  have pos : 0 ≤ ε := le_trans (add_nonneg (add_nonneg (irreg_nonneg ..) (sub_nonneg.2 (rank_le_tgt _))) (abs_nonneg _)) p
  have := misfit_le (no i) (deg i) _ (s ≫ biprod.fst) ⟨inj _ (low 0 zero_le_one), next ▸ inj _ (low 1 le_rfl), mono ..⟩ p (next ▸ q) (j := n i)
    (by rw [← eq, ← next, size _ (by simpa), size _ (low 0 zero_le_one), size _ (low 1 le_rfl)]; ring)
  grw [← eq, update_eq_self, show n i ≤ top from (k i).trans le] at this; exact this

end FormsAsCovers.Summit.Far.Line
