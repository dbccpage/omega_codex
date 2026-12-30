import Gln.GaussianModel.AllRanks.Descent.ShortDirectionSolutions
import Gln.GaussianModel.AllRanks.Descent.Slabs
import Gln.GaussianModel.AllRanks.Heights.ShortVectors.ShortDirectionMarks
import Gln.GaussianModel.AllRanks.Line.GenericFarLine

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Far Descent
open RankTwoForms.Planes (Width)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n]

abbrev FarModel.kernels (T : FarModel Ω n) (w : Pos) (E : Divisor (FarGroup n) (Fin n → 𝔸)) : Ω.Sub Unit := T w (E.divisorProfile, w)

namespace Descent

theorem le_model_sup {Q : Width τ} [Q.Linear] (F : RankTwoForms.Planes.Frame W Q) {α : Type} {S : Finset α} {s : α → Qbar} {ψ : α → ℝ} {θ : ℝ} {X Y : L.Sub Unit}
    (o : On F.sitesᶜ Y) (i : Set.InjOn s S) (h : ∀ t ∈ S, ψ t ≤ θ ∧ X ≤ F.kernel Unit 1 (s t) θ ⊔ Y) : X ≤ F.model 1 S s ψ ⊔ Y := by
  classical
  rw [F.model_eq_finsetInf (by simp) fun _ a _ b n => by simpa using i.ne a b n, F.polys_eq_top (by simp), top_inf_eq]
  clear i
  induction S using Finset.induction with
  | empty => simp
  | insert t S _ ih =>
    obtain ⟨⟨l, a⟩, h⟩ := forall_mem_insert _ _ _ |>.1 h
    have := inf_sup_pow (On.indep_compl (F.on_kernel (κ := Unit) (v := 1) (c := s t) (ε := ψ t)) o)
      (On.indep_compl (X := S.inf fun t => F.kernel Unit 1 (s t) (ψ t)) (Class.finsetInf _ fun _ _ => F.on_kernel) o)
    rw [pow_unit] at this
    rw [inf_insert, this]
    refine le_inf (a.trans (sup_le_sup_right (inf_le_inf_left _ fun x z => ?_) _)) (ih h)
    rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at z ⊢
    rw [← F.cut_jet (.adm _) l, z, map_zero]

omit [NeZero n] in
theorem exists_cube {X : ℕ} (p : 0 < X) {t} (h : address (shrink n X) t ∈ unitBox n) : ∃ u ∈ cube n X, (fun i => (u i : ℚ)) = t := by
  have p : (0 : ℝ) < X := by simpa
  simp only [unitBox, Set.mem_univ_pi, address_shrink p.ne', Set.mem_prod, SetLike.mem_coe, 𝔸.algebraMap_mem_Zhat] at h
  choose h u e using h
  refine ⟨u, mem_cube.2 fun i => ?_, funext e⟩
  have := h i
  rw [← e, Set.mem_Ioo, div_lt_one p, div_pos_iff_of_pos_right p] at this
  exact_mod_cast this.imp_left le_of_lt

variable (W n) in
theorem exists_hasMany {c : ℝ} (pc : 0 < c) : ∃ R, ∀ {Ω : Lin} [Tensor Ω] {j} {T : FarModel Ω n}, IsGeneric W j T → HasMany j T.kernels (unitBox n) n R c := by
  have pε : 0 < c / 10 := by positivity
  obtain ⟨C, short⟩ := Pencil.exists_short_marks n (3 ^ n / (5 / 8)) pε
  refine (exists_rk_cube W n pc ⌈C⌉₊).imp fun R many Ω _ j T h I _ E M Y finite neutral tilt marks => ?_
  let w : Pos := ⟨5 / 8, by norm_num⟩
  let f : FarFormula L n Unit := solFormula w (fun i => ((E i).divisorProfile, w)) M
  let K : Set (Fin n → 𝔸) := .pi .univ fun _ => Set.Icc (-1) 1 ×ˢ 𝔸.Zhat
  have t : Tendsto (fun x : FarPoint n => f.rank (constants L).incl (x.model W)) (generic W n) (𝓝 (f.rank j T)) := by
    rw [Formula.rank, h, h]; exact ((tendsto_count W f.domain).sub (tendsto_count W f.kernel)).add_const _
  obtain ⟨X, ⟨a₀, near, inj⟩, many, pX⟩ := (((tendsto_shrink_stableRecedingFilter.comp tendsto_natCast_atTop_atTop).eventually (eventually_exists_int W
    ((t.eventually_le_const (lt_add_of_pos_right _ pε)).and (eventually_injOn W (K := K) (isCompact_univ_pi fun _ => isCompact_Icc.prod 𝔸.isCompact_Zhat))))).and
    (many.and (eventually_gt_atTop 0))).exists
  have p : (0 : ℝ) < X := by simpa
  dsimp only [Function.comp] at near inj
  generalize intDir a₀ = a at near inj
  let F₀ := (levels W).frame (w * density (shrink n X))
  obtain ⟨A, count, on⟩ := Site.exists_large (finite.eventually_all.2 fun Z _ => eventually_on Z)
  obtain ⟨g, rank, fr⟩ := ((f.eventually_rank (constants L).incl (FarPoint.model W ⟨shrink n X, a⟩)).and (eventually_isFresh (count.union F₀.finite.countable))).exists
  let F := F₀.move (g ())
  have off u : On F.sitesᶜ (Y u) := On.compl (on _ ⟨u, rfl⟩)
    (F₀.sites_move _ ▸ ((fr.disjoint ()).mono Set.subset_union_left (Set.image_mono Set.subset_union_right)).symm)
  have scale : 0 < ((levels W).width (w * density (shrink n X))).scale := by
    have := mul_pos w.2 (density_pos (shrink n X)); rwa [(levels W).scale_width this]
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Icc (-X : ℤ) X
  have mem {t} : t ∈ S ↔ ∀ i, |t i| ≤ X := by simp [S, abs_le]
  let Z (t : Fin n → ℤ) := if t ∈ cube n X then Y (address (shrink n X) (t ·)) else ⊤
  obtain ⟨α, distinct, small, le⟩ := short F scale X 1 S (fun _ => 1 / (5 / 8 * X ^ n)) Z (by simpa) (fun t m i => by exact_mod_cast mem.1 m i) (fun _ _ => by positivity)
    (by
      have : (#S : ℝ) ≤ (3 * X) ^ n := by norm_cast; simp only [S, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]; gcongr; simp; omega
      grw [sum_const, nsmul_eq_mul, this, mul_pow]; apply le_of_eq; field_simp)
    (fun t _ => by dsimp only [Z]; split; exacts [off _, Class.top _]) a fun t i u k e => by
      have key {t} (m : t ∈ S) : address (shrink n X) (t ·) ∈ K := fun i _ => by
        rw [address_shrink p.ne']
        exact ⟨abs_le.1 (by rw [abs_div, Nat.abs_cast, div_le_one p]; exact_mod_cast mem.1 m i), 𝔸.algebraMap_mem_Zhat.2 ⟨_, rfl⟩⟩
      simpa [funext_iff] using inj (key i) (key k) (by simpa [FarPoint.site, dotProduct, mul_comm] using e)
  have lo := many (.mk' (α ⬝ᵥ ·) (dotProduct_add α)) (fun t => Y (address (shrink n X) t)) F scale (fun d l =>
    ⟨by exact_mod_cast (small d (mem.2 l)).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)),
      fun z => distinct (mem.2 l) (mem.2 (by simp)) (by simpa using z)⟩) (fun _ => ⟨neutral _, off _⟩) (tilt.comp (address (shrink n X)).toAddMonoidHom)
  have h₁ := lo.trans (rk_mono (b := Pencil.solutions F 1 S (fun _ => 1 / (5 / 8 * X ^ n)) Z (α ·)) (le_inf (by simp [F.polys_eq_top]) (Finset.le_inf fun t _ => by
    dsimp only [Z]; split
    · exact (inf_le ‹_›).trans (by simp [dotProduct])
    simp)))
  have h₂ : Pencil.solutions F 1 S (fun _ => 1 / (5 / 8 * X ^ n)) Z a ≤ f.eval (constants L).incl (FarPoint.model W ⟨shrink n X, a⟩) g := by
    rw [eval_solFormula]
    refine Finset.le_inf fun i _ => ?_
    simp only [FarPoint.model, FarPoint.frame, ← RankTwoForms.Planes.Frame.model_move, div_self w.2.ne']
    have key {t} (m : t ∈ vectors (shrink n X) (E i).divisorProfile) := marks i _ (Divisor.apply_pos.2 (mem_vectors.1 m))
    obtain z | ⟨t, m⟩ := (vectors (shrink n X) (E i).divisorProfile).eq_empty_or_nonempty
    · rw [z, RankTwoForms.Planes.Acts.model_of_nonpos _ (by simp), RankTwoForms.Planes.Acts.polys_eq_top _ (by simp)]; simp
    refine le_model_sup F (θ := 1 / (5 / 8 * X ^ n)) ((key m).2.2 ▸ off _)
      (inj.mono fun t m => Set.pi_mono (fun _ _ => Set.prod_mono_left (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by simp)))) (key m).2.1) fun t m => ?_
    obtain ⟨one, box, e⟩ := key m
    obtain ⟨u, k, rfl⟩ := exists_cube pX box
    refine ⟨by rw [density_shrink p]; exact div_le_div_of_nonneg_right one (by positivity),
      inf_le_of_right_le ((inf_le (b := u) (mem.2 fun i => by have := mem_cube.1 k i; rw [abs_le]; omega)).trans ?_)⟩
    simp only [Z, k, ↓reduceIte, e]; simp [FarPoint.site, dotProduct, mul_comm]
  change _ ≤ f.rank j T
  linarith [rk_mono h₂]

end Descent

theorem SameCounts.kernels {k Ω' : Lin} [Sited k] [Sited Ω] [Sited Ω'] {j : SitedFieldEmbedding k Ω} {j' : SitedFieldEmbedding k Ω'} {T : FarModel Ω n} {T' : FarModel Ω' n}
    (h : SameCounts j T j' T') : SameCounts j T.kernels j' T'.kernels := h.relabel id fun w (E : Divisor (FarGroup n) _) => (E.divisorProfile, w.1)

theorem IsGeneric.sameCounts_kernels [Tensor Ω] {j} {T : FarModel Ω n} (h : IsGeneric W j T) (t : Pos) : SameCounts j T.kernels j fun w E => T.kernels (t * w) (t.1 • E) := by
  have this w (E : Divisor (FarGroup n) (Fin n → 𝔸)) : T.kernels (t * w) (t.1 • E) = (T.scale t.1.log).kernels w E := by
    simp only [FarModel.kernels, FarModel.scale]
    congr 1 <;> ext <;> simp [Real.exp_log t.2, t.2.le]
  simpa only [this] using (h.sameCounts (h.scale t.1.log)).kernels

end Grand
