import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.LargerConstants.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankGrowth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LosTheorem
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibreTorusProduct

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Toric (seg)
open Submodule (span subset_span span_le mem_sup)
open scoped Pointwise ENNReal

local notation "I" => ℕ × ℕ × ℕ

variable {P P' ι : Type} [Divisors P] [Divisors P'] {d d' n : ℕ} {X : Model P d} {X' : Model P' d'} {D U : P → ℝ} {ε δ r s : ℝ}

theorem excess_hom {K F K' F' : Type} [OpField K] [OpField F] [OpField K'] [OpField F'] [Consts K F] [Consts K' F'] (φ : F →ₒ F')
    (h : ∀ a, φ (emb K F a) ∈ range (emb K' F')) (p : 0 < r) (N : Set F) : excess K' r (φ '' N) ∅ ≤ excess K r N ∅ := le_of_forall_gt fun _ lt => by
  obtain ⟨⟨y, s, s0, rank, lt⟩, j, e⟩ := And.intro (exists_of_excess_lt lt) (exists_lift (emb K' F') (φ.comp (emb K F)) h)
  refine ((HasFewFunctions.map (K := K) (r := r * s) j.toRingHom φ.toRingHom (e · |>.symm) ⟨by positivity, y, le_rfl, by simpa using rank⟩).excess_le p).trans_lt ?_
  rwa [mul_div_cancel_left₀ _ p.ne']

section
variable {B : Fibration X} (Z : B.Seed) (S : B.Square) {A : I → Set X.F}

def scale (k : ℕ+) : B.Seed := ⟨Z.A, (k * Z.κ ·), Z.finite, (Nat.mul_pos k.2 <| Z.pos ·), fun {D ε} c p =>
  let ⟨b, s, h⟩ := Z.sharp (ε := ε * k) c (by positivity)
  ⟨b, s / k, by simpa only [Nat.cast_mul, ← mul_assoc, sub_mul, div_mul_cancel₀ s (by positivity : (k : ℝ) ≠ 0)] using h⟩⟩

theorem size_scale (cv : IsConvex D) (k : ℕ+) : size (scale Z k) D = size Z D / k := by
  have iff {r} : RankLe₂ (scale Z k) D r ↔ RankLe₂ Z D (r * k) := by simp [RankLe₂, scale, mul_assoc]
  have p : (0 : ℝ) < k := by positivity
  exact le_antisymm (size_le _ (div_nonneg (size_nonneg Z) p.le) fun r l => iff.2 (le_of_size Z cv ((div_lt_iff₀ p).1 l)))
    ((div_le_iff₀ p).2 (size_le Z (mul_nonneg (size_nonneg _) p.le) fun r l => div_mul_cancel₀ r p.ne' ▸ iff.1 (le_of_size _ cv ((lt_div_iff₀ p).2 l))))

variable (fin : ∀ q, (A q).Finite) (few : ∀ η > 0, ∀ᶠ q : ℕ × ℕ × ℕ in tripleUltrafilter, HasFewFunctions B.L η (s * Z.κ q.2.2) (A q))
include fin few

theorem span_gens : span _ (gens Z S A) = Z.of S fun q => od '' (S.x '' A q) := by
  have rest (s : X.F) := (Free.rest_spec s 0).1
  refine le_antisymm (span_le.2 (image_subset_iff.2 fun z m => S.mem_of.2 ⟨_, fun q => ?_, rfl⟩)) fun v mem => ?_
  · simpa only [image_image, rest, map_ev, map_oddEmbedding] using S.mem_span (span_tower B.ground_le (Free.rest_mem (m q)))
  obtain ⟨z, m, rfl⟩ := S.mem_of.1 mem
  obtain ⟨n, n0, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop s)).exists
  obtain ⟨x, k⟩ := exists_diagonal_choice_eventually (p := fun k q (x : (Fin n → X.F) × (Fin n → X.k) × X.F) => (∀ j, x.1 j ∈ span X.kᵐᵒᵖ (ev '' A q)) ∧ ‖x.2.2‖ ≤ 1 / (k + 1) ∧
      ∃ c, S.Solves ⟨(Free.rest <| x.1 ·), x.2.1, x.2.2, ∅⟩ (Z.κ q.2.2) (z q) c) fun j => (few _ (Nat.one_div_pos_of_nat (n := j))).mono fun q h => by
    obtain ⟨T, f, sub, rank, y, small, le⟩ := h.exists_basis B.ground_le (fin _)
    obtain ⟨u, e, mu, -, gen⟩ := exists_sources (Y := fat X.k (Z.κ q.2.2) ∅ (0 : X.F)) (Submodule.fg_span (f.image ev))
      (by simpa only [fat, image_empty, Submodule.span_empty, bot_sup_eq] using (Free.saturated_ideal _).comap _) n0 (by
        have := Z.pos q.2.2
        grw [Rk_fat_le_inv_mul, Rk.anti_right bot_le, rank, ← ENNReal.ofReal_mul (by positivity), mul_comm, mul_inv_cancel_right₀ (by positivity)]; simpa)
    let x : B.Packing n := ⟨(Free.rest <| u ·), (Free.rest <| e ·), od y, ∅⟩
    refine ⟨(u, x.e, od y), fun k l => ⟨fun j => span_le.2 (image_subset_iff.2 fun _ m => ev_mem_span (sub m)) (mu j),
      (norm_hom ..).trans_le (small.trans (Nat.one_div_le_one_div l)), S.exists_solves (x := x) ?_ (m q)⟩⟩
    rintro _ ⟨_, ⟨_, ⟨a, i, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨b, i, d⟩ := mem_share.1 (le (subset_span i))
    refine (S.exists_solves (x := x) (κ := Z.κ q.2.2) ?_ (ev_mem_span (od_mem_span_image (S.mem_span i)))).imp fun c h => ?_
    · rintro _ ⟨_, ⟨_, ⟨a, i, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨_, m, w, d, eq⟩ := mem_sup.1 (gen (subset_span ⟨a, i, rfl⟩))
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
      replace d : cut X.k X.F (Z.κ q.2.2) * w = 0 := by simpa using Free.mem_fat_iff_cut_mul_dvd.1 d
      refine ⟨fun j => emb X.k X.F (Free.rest (c j).unop), dvd_zero _ |>.trans (Eq.dvd (.symm ?_))⟩
      simpa [x, eq_sub_of_add_eq' eq, rest, (Free.rest_spec _ (0 : X.F)).2.1, Free.rest_emb, S.x_emb, mul_assoc] using congr(S.x (Free.rest $d))
    · have := (map_dvd ev (map_dvd od (map_dvd S.x d))).mul_right (S.y (cut X.k X.F (Z.κ q.2.2)))
      rw [map_oddEmbedding, (commute_evenEmbedding_oddEmbedding ..).eq] at this
      simp only [Fibration.Square.Solves, x, map_oddEmbedding] at h ⊢
      simpa only [map_sub, ← mul_add, sub_add_sub_cancel] using dvd_add this h
  obtain ⟨c, e⟩ := ((k 0).mono fun _ h => h.2.2).choice
  obtain ⟨u, same⟩ := (Filter.skolem (α := fun q : I => Fin n → span X.kᵐᵒᵖ (ev '' A q)) (P := fun q u => (x q).1 = (u · |>.1))).1
    ((k 0).mono fun _ h => ⟨fun j => ⟨_, h.1 j⟩, rfl⟩)
  rw [S.vec_of_solves (x := fun q => ⟨(Free.rest <| u q ·), (x q).2.1, (x q).2.2, ∅⟩) (c := c) (Metric.tendsto_nhds.2 fun ε p =>
    let ⟨j, l⟩ := exists_nat_one_div_lt p; (k j).mono fun _ h => by simpa using h.2.1.trans_lt l) ((e.and same).mono fun _ h => by simpa only [h.2] using h.1)]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨_, fun q => (u q j).2, rfl⟩)

theorem le_Rk_gens {M : Set X.F} (f : M.Finite) (p : 0 < δ) (no : ∀ᶠ q : I in tripleUltrafilter, ¬HasFewFunctions B.L δ (r * Z.κ q.2.2) (tens M (A q))) :
    .ofReal r ≤ Rk (span (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (image2 (fun a v => twice S.x (X.self.embed a) • v) M (gens Z S A))) ⊥ := by
  obtain ⟨t, z, e⟩ := exists_real (K := B.L) f ⊥
  refine (S.le_Rk (s := t * s) (Z.pos ·.2.2) (finite_tens f <| fin ·) (S.dimLe (Z.pos ·.2.2) fun η p => (few η p).mono fun _ h =>
    (HasFewFunctions.tens (ε := 0) ⟨z, 0, by simp, by simp [e]⟩ h).weaken (by simp) (mul_assoc ..).ge) p no).trans (Rk.mono_left ?_)
  clear no e
  induction M, f using Finite.induction_on with
  | empty => simp [Ambient.of_empty]
  | @insert a M _ _ ih =>
    rw [image2_insert_left, Submodule.span_union]
    refine le_trans (le_of_eq ?_) (sup_le_sup (Submodule.map_span (DistribSMul.toLinearMap _ _ (twice S.x (X.self.embed a))) _).le ih)
    change _ = ev (raise (twice S.x (mk₂ fun _ => a))) • span _ (gens Z S A) ⊔ Z.of S _
    rw [twice_mk, raise_mk, ev_mk, span_gens Z S fin few, Z.smul_of, ← Z.of_union]
    exact congrArg _ (funext fun q => by rw [← single_tens, image_tens, image_tens, image_insert_eq, ← singleton_union, tens, image_union, union_mul]; rfl)

end

namespace Half

variable {π : (P → ℝ) →ₗ[ℝ] P' → ℝ} (h : Half X X' π)

local notation "𝚽" => UltraPower X'.F tripleUltrafilter
local notation "𝕂" => UltraPower X'.k tripleUltrafilter

instance : Consts X'.F h.square.G := h.square.consts

instance : Serves X'.F h.square.G := h.square.serves

structure Flows where
  hom : ℚ → X'.F →ₒ X'.F
  inv {t} : 0 < t → ∀ a, hom t⁻¹ (hom t a) = a
  const {t} : 0 < t → ∀ a, hom t (emb X'.k X'.F a) ∈ range (emb X'.k X'.F)
  base {t} : 0 < t → ∀ a, hom t (emb h.B.L (moved X X' h.change).F a) ∈ range (emb h.B.L (moved X X' h.change).F)
  systems {t : ℚ} {D} : 0 < t → IsConvex D → Tendsto (hom t '' ·) (X'.systems D) (X'.systems ((t : ℝ) • D))

structure IsFreeOverOtherHalf (S : Loom X') : Prop where
  finite {D : P → ℝ} : IsConvex D → Rk (span 𝚽ᵐᵒᵖ (⋃ E : h.cone, S.near (π D + E))) ⊥ ≠ ∞
  bases {D : P → ℝ} {ε : ℝ} : IsConvex D → 0 < ε → ∃ b ≥ (0 : ℝ), S.HasBases h.cone (π D) ε (b • π h.B.Z)
  agree (a : h.B.L) : letI c := X'.self.embed (emb h.B.L (moved X X' h.change).F a); S.x c = emb 𝚽 S.E (raise c)
  hull {N : Set (moved X X' h.change).F} {Λ : ℝ} : N.Finite → 0 < Λ → excess h.B.L Λ N ∅ ≤ excess 𝚽 Λ (S.x '' (X'.self.embed '' N)) ∅
  base : (S.base : Set X'.F) = range (emb h.B.L (moved X X' h.change).F)
  pure : S.IsPure
  terms {z : ℕ × ℕ → X'.F} : (∀ p, z p ∈ S.base) → S.x (mk₂ z) = emb 𝚽 S.E (raise (mk₂ z))

namespace Flows

variable {h} (f : h.Flows) (Z : h.B.Seed) {t : ℚ} (pos : 0 < t) (R : ℕ × ℕ → Set X'.F)
include pos

theorem right (a) : f.hom t (f.hom t⁻¹ a) = a := by simpa using f.inv (inv_pos.2 pos) a

theorem map_right : ∀ a : 𝚽, UltraPower.map tripleUltrafilter (f.hom t) (UltraPower.map tripleUltrafilter (f.hom t⁻¹) a) = a := (UltraPower.mk_surjective _).forall.2 (by simp [f.right pos])

theorem twice_hom_mem_sections_of_isConvex {D} (cv : IsConvex D) {s} (m : s ∈ X'.self.secs D ∨ s ∈ secs X' D) : twice (f.hom t) s ∈ secs X' ((t : ℝ) • D) := by
  obtain ⟨s, rfl⟩ := mk₂_surjective s
  exact mem_of_eq_of_mem (twice_mk ..) ((mk_mem_secs_iff_tendsto (Divisors.smul_mem (mod_cast pos.le) cv)).2
    (((f.systems pos cv).comp ((mk_mem_secs_iff_tendsto cv).1 (m.elim (mem_secs_of_mem_self_secs cv) id))).congr (by simp)))

def flowPairing : Loom X' where
  E := UltraPower h.square.G tripleUltrafilter
  U := Z.AmbientModule₂ h.square
  consts := ⟨(emb 𝚽 (UltraPower h.square.G tripleUltrafilter)).comp (UltraPower.map tripleUltrafilter (f.hom t))⟩
  serves := @Serves.mk _ _ _ _ (_) fun g T x c k => by
    obtain ⟨θ, unit, off, e⟩ := Serves.out (K := 𝚽) g T x c k
    exact ⟨UltraPower.map tripleUltrafilter (f.hom t⁻¹) θ, unit.map _, (OpHom.lies_iff _).2 off, by rwa [← f.map_right pos θ] at e⟩
  left := .compHom (Z.AmbientModule₂ h.square) (ev : UltraPower h.square.G tripleUltrafilter →+* _)
  right := .compHom (Z.AmbientModule₂ h.square) (UltraPower.map tripleUltrafilter (f.hom t)).toRingHom.op
  comm := @SMulCommClass.mk _ _ _ (_) (_) fun a c (u : Z.AmbientModule₂ h.square) => smul_comm (ev a) (op (UltraPower.map tripleUltrafilter (f.hom t) c.unop)) u
  x := raise.comp ((twice h.square.x).comp (twice (f.hom t)))
  gens := gens Z h.square (Z.times R)
  base := (emb h.B.L (moved X X' h.change).F).toRingHom.range
  const_mem c := h.B.ground_le ⟨c, rfl⟩
  copy_mem g _ := fun ⟨a, e⟩ => ⟨g • a, (map_smul (emb h.B.L (moved X X' h.change).F) ..).trans (congrArg (g • ·) e)⟩
  on := (UltraPower.mk_surjective _).forall.2 fun c => forall_mem_image.2 fun z _ => by
    change ev (emb 𝚽 (UltraPower h.square.G tripleUltrafilter) (UltraPower.map tripleUltrafilter (f.hom t) (.mk _ c))) • Z.vec h.square _ =
      op (UltraPower.map tripleUltrafilter (f.hom t) (ev (ev (.mk _ c)))) • Z.vec h.square _
    simp only [UltraPower.map_mk, emb_mk, ev_mk, h.square.mk_smul_vec, h.square.op_vec, map_ev, Fibration.Seed.x_rest, (Free.rest_spec _ _).2.2.eq]
  agree := mk₂_surjective.forall.2 fun c => by
    change raise (twice h.square.x (twice (f.hom t) _)) = emb 𝚽 (UltraPower h.square.G tripleUltrafilter) (UltraPower.map tripleUltrafilter (f.hom t) _)
    simp only [emb_mk₂, twice_mk, raise_mk, UltraPower.map_mk, emb_mk]
    exact congrArg _ (funext fun q => let ⟨a, e⟩ := f.const pos (c (outer q)); e ▸ h.square.x_emb a)
  turn γ := by
    obtain ⟨τ, e⟩ : ∃ τ : Z.AmbientModule₂ h.square →+ Z.AmbientModule₂ h.square, ∀ z, τ (Z.vec h.square z) = Z.vec h.square (spare (spare γ) • z ·) :=
      ⟨(Z.vec _).liftOfSurjective h.square.vec_surjective ⟨(Z.vec _).comp (DistribSMul.toAddMonoidHom (I → h.square.G) (spare (spare γ))), fun z m =>
        h.square.vec_eq_zero.2 ((h.square.vec_eq_zero.1 m).congr fun q => by rw [← excess_copy (spare (spare γ))]; simp [spare_smul])⟩,
        AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _⟩
    refine ⟨τ, (UltraPower.mk_surjective _).forall.2 fun a => h.square.vec_surjective.forall.2 fun z => ?_,
      (UltraPower.mk_surjective _).forall.2 fun a => h.square.vec_surjective.forall.2 fun z => ?_, forall_mem_image.2 fun z _ => ?_⟩
    · change τ (ev (UltraPower.mk tripleUltrafilter a) • Z.vec h.square z) = ev (γ • UltraPower.mk tripleUltrafilter a) • τ (Z.vec h.square z)
      simp only [UltraPower.smul_mk, ev_mk, h.square.mk_smul_vec, e, smul_mul', spare_smul]
    · change τ (op (UltraPower.map tripleUltrafilter (f.hom t) (.mk _ a)) • Z.vec h.square z) = op (UltraPower.map tripleUltrafilter (f.hom t) (spare (spare γ) • .mk _ a)) • τ (Z.vec h.square z)
      simp only [UltraPower.smul_mk, UltraPower.map_mk, h.square.op_vec, e, smul_mul', map_smul]
    · simp only [e, Fibration.Seed.x_rest, spare_rest]

theorem Rk_eq (L : Set (Z.AmbientModule₂ h.square)) : Rk (span 𝚽ᵐᵒᵖ (M := (f.flowPairing Z pos R).U) L) ⊥ = Rk (span 𝚽ᵐᵒᵖ L) ⊥ := by
  refine le_antisymm (le_of_eq_of_le ?_ (Rk_image_le (UltraPower.map tripleUltrafilter (f.hom t⁻¹)).toRingHom (show Z.AmbientModule₂ h.square →+ (f.flowPairing Z pos R).U from .id _)
    (fun a u => congrArg (op · • u) (f.map_right pos a).symm) L (Y' := ⊥) fun _ => id))
    (le_of_eq_of_le ?_ (Rk_image_le (UltraPower.map tripleUltrafilter (f.hom t)).toRingHom (show (f.flowPairing Z pos R).U →+ Z.AmbientModule₂ h.square from .id _) (fun _ _ => rfl) L (Y' := ⊥) fun _ => id)) <;>
  · congr 2; exact (image_id L).symm

theorem hull {N : Set (moved X X' h.change).F} {Λ : ℝ} (fin : N.Finite) (p : 0 < Λ) : excess h.B.L Λ N ∅ ≤ excess 𝚽 Λ ((f.flowPairing Z pos R).x '' (X'.self.embed '' N)) ∅ := by
  have first := excess_hom (K := h.B.L) (K' := h.B.L) (F := (moved X X' h.change).F) (F' := (moved X X' h.change).F) _ (f.base (inv_pos.2 pos)) p (f.hom t '' N)
  simp only [image_image, f.inv pos, image_id'] at first
  obtain ⟨φ, const, same⟩ : ∃ φ : (f.flowPairing Z pos R).E →ₒ UltraPower h.square.G tripleUltrafilter, (∀ a, φ (emb 𝚽 _ a) ∈ range (emb 𝚽 (UltraPower h.square.G tripleUltrafilter))) ∧
      ∀ a, φ ((f.flowPairing Z pos R).x (X'.self.embed a)) = raise (twice h.square.x (twice (f.hom t) (mk₂ fun _ => a))) :=
    ⟨.id _, fun a => ⟨UltraPower.map tripleUltrafilter (f.hom t) a, rfl⟩, fun _ => rfl⟩
  refine first.trans ((h.square.le (fin.image _) p).trans (((Change.ultra X'.F h.square.G tripleUltrafilter).excess _ ((fin.image _).image _) Λ p).ge.trans
    (le_of_eq_of_le (congrArg (excess 𝚽 Λ · ∅) ?_) (excess_hom φ const p _))))
  simp only [image_image, same, twice_mk, raise_mk]
  rfl

theorem isPure : (f.flowPairing Z pos R).IsPure := by
  refine ⟨fun W e _ m => Ambient.saturated_bot ((f.Rk_eq Z pos R (W : Set (f.flowPairing Z pos R).U)).symm.trans ((congrArg (Rk · ⊥) W.span_eq).trans e)) (subset_span m), ?_⟩
  intro _ ι J _ _ Y j s c A B v k apart odd
  refine .comap (M' := Z.AmbientModule₂ h.square) (j' := (j.comp (UltraPower.map tripleUltrafilter (f.hom t⁻¹))).toRingHom) (UltraPower.map tripleUltrafilter (f.hom t)).toRingHom (⟨_, f.map_right pos ·⟩)
    (show (f.flowPairing Z pos R).U →+ Z.AmbientModule₂ h.square from .id _) (fun _ _ => id) (fun _ _ => rfl) (fun a => congrArg j (by simpa using f.map_right (inv_pos.2 pos) a)) ?_
  exact h.reflects Z (f.inv pos) (f.const pos) (R := Z.times R) (v := v) k apart odd

theorem exists_split [Finite ι] {E : ι → h.cone} {v : ι → Z.AmbientModule₂ h.square} (cv : IsConvex D) (m : ∀ i, v i ∈ (f.flowPairing Z pos R).near (π D + E i)) :
    ∃ (N : _) (l : X'.self.Fnˣ), Tendsto N iteratedPairUltrafilter ((moved X X' h.change).systems ((t : ℝ) • D)) ∧ ∀ i, twice h.square.x l.1 • v i ∈ h.part Z R N ((t : ℝ) • (E i).1) := by
  choose s m ξ seed eq using m
  obtain ⟨N, l, lim, mem⟩ := h.split (E := fun i => ⟨(t : ℝ) • (E i).1, h.cone.smul_mem (mod_cast pos.le) (E i).2⟩) (Divisors.smul_mem (c := t) (mod_cast pos.le) cv)
    fun i => by simpa only [smul_add, map_smul] using f.twice_hom_mem_sections_of_isConvex pos (Divisors.add_mem (h.pull cv) (h.convex (E i).2)) (m i)
  exact ⟨N, l, lim, fun i => ⟨_, mem i, ξ i, seed i, by rw [← eq i]; simp only [map_mul]; exact mul_smul (β := Z.AmbientModule₂ h.square) ..⟩⟩

variable {R} (lim : Tendsto R iteratedPairUltrafilter ((moved X X' h.change).systems U)) (cU : IsConvex U)
include lim cU

theorem rank_le (cv : IsConvex D) (lt : size Z ((t : ℝ) • D + U) < r) : Rk (span 𝚽ᵐᵒᵖ (⋃ E : h.cone, (f.flowPairing Z pos R).near (π D + E))) ⊥ ≤ .ofReal r := by
  refine ((f.Rk_eq Z pos R _).trans (congrArg (Rk · ⊥) (Submodule.span_eq_iSup_of_singleton_spans _))).trans_le (gauge_biSup_le _ fun L sub fin => ?_)
  have := fin.to_subtype
  choose E m using fun v : L => mem_iUnion.1 (sub v.2)
  obtain ⟨N, l, top, mem⟩ := f.exists_split Z pos R (E := E) cv m
  refine le_trans (Rk.mono_left (iSup₂_le fun v i => span_le.2 (singleton_subset_iff.2 ?_))) ((gauge_smul_le Rk (twice h.square.x l⁻¹.1) _).trans
    ((Rk.anti_right Ambient.of_empty.le).trans (Ambient.Rk_of_le (h.square.dimLe (V := fun q => tens (od '' N (outer q)) (Z.times R q)) (Z.pos ·.2.2) fun η p => ?_))))
  · exact ⟨_, h.part_subset Z (mem ⟨v, i⟩), by simp [smul_smul, ← map_mul]⟩
  refine eventually_outer.2 ?_
  filter_upwards [(systems_tens top lim).eventually (le_of_size Z (Divisors.add_mem (Divisors.smul_mem (mod_cast pos.le) cv) cU) lt η p),
    top.eventually (systems_finite _)] with i k fin
  exact k.mono fun _ k => k.of ((Under.assoc ..).left (((Under.move odd fin).tens_right _).tens_right _))

theorem weaves : h.IsFreeOverOtherHalf (f.flowPairing Z pos R) := by
  have t0 : (0 : ℝ) < t := mod_cast pos
  refine ⟨fun cv => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (f.rank_le Z pos lim cU cv (lt_add_one _)), fun {D ε} cv p => ?_, fun a => ?_, f.hull Z pos R, rfl, f.isPure Z pos R,
    fun {z} m => by
    change raise (twice h.square.x (twice (f.hom t) _)) = emb 𝚽 (UltraPower h.square.G tripleUltrafilter) (UltraPower.map tripleUltrafilter (f.hom t) _)
    simp only [twice_mk, raise_mk, UltraPower.map_mk, emb_mk]
    refine congrArg _ (funext fun q => ?_)
    obtain ⟨a, e⟩ := m (outer q)
    obtain ⟨b, k⟩ := mem_of_eq_of_mem (congrArg (f.hom t) e.symm) (f.base pos a)
    exact (congrArg h.square.x k.symm).trans ((h.square.agree b).trans (congrArg _ k))⟩
  · obtain ⟨b, k⟩ := h.exists_mixed Z (Divisors.add_mem (Divisors.smul_mem t0.le cv) cU) p
    refine ⟨b / t, by positivity, fun {ι _ E} (v : ι → Z.AmbientModule₂ h.square) m => ?_⟩
    obtain ⟨N, l, top, mem⟩ := f.exists_split Z pos R (E := E) (v := v) cv m
    obtain ⟨n, u, e, sum, k⟩ := k (systems_tens top lim) (twice h.square.x l.1 • span 𝚽ᵐᵒᵖ (range v))
    have : ∀ c : 𝕂, ∃ a, emb 𝕂 𝚽 a = UltraPower.map tripleUltrafilter (f.hom t⁻¹) (emb 𝕂 𝚽 c) := (UltraPower.mk_surjective _).forall.2 fun c =>
      ⟨.mk _ fun q => (f.const (inv_pos.2 pos) (c q)).choose, by simp only [emb_mk, UltraPower.map_mk, (f.const (inv_pos.2 pos) _).choose_spec]⟩
    choose g same using this
    refine ⟨n, (twice h.square.x l⁻¹.1 • u · : _ → Z.AmbientModule₂ h.square), g ∘ e, le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun j _ => by simpa using congr(‖$(same (e j))‖)))
      (sum.trans (add_le_add ((gauge_smul_le ..).trans (f.Rk_eq Z pos R _).ge) le_rfl)), fun i => ?_⟩
    obtain ⟨x, m, eq⟩ := k _ _ (mem i) ⟨_, subset_span ⟨i, rfl⟩, rfl⟩
    refine ⟨(UltraPower.map tripleUltrafilter (f.hom t⁻¹) <| x ·), fun j => ?_, ?_⟩
    · obtain ⟨z, ⟨top, low⟩, e⟩ := m j
      refine ⟨(f.hom t⁻¹ <| z ·), ⟨?_, low.mono fun _ ⟨a, e⟩ => mem_of_eq_of_mem (congrArg (f.hom t⁻¹) e.symm) (f.base (inv_pos.2 pos) a)⟩, by simp [← e]⟩
      simpa [smul_smul, t0.ne', inv_mul_eq_div, Function.comp_def] using
        (f.systems (inv_pos.2 pos) (h.convex (add_mem (h.cone.smul_mem b.cast_nonneg h.box) (h.cone.smul_mem t0.le (E i).2)))).comp top
    change v i = ∑ j, op (UltraPower.map tripleUltrafilter (f.hom t) (emb 𝕂 𝚽 (g (e j)) * UltraPower.map tripleUltrafilter (f.hom t⁻¹) (x j))) • twice h.square.x l⁻¹.1 • u j
    simp only [same, map_mul, f.map_right pos, ← smul_comm (twice h.square.x l⁻¹.1), ← Finset.smul_sum, ← eq]
    rw [smul_smul, ← map_mul, l.inv_mul, map_one, one_smul]
  · obtain ⟨b, e⟩ := f.base pos a
    change raise (twice h.square.x (twice (f.hom t) (mk₂ fun _ => _))) = emb 𝚽 (UltraPower h.square.G tripleUltrafilter) (UltraPower.map tripleUltrafilter (f.hom t) (raise (mk₂ fun _ => _)))
    simp only [twice_mk, raise_mk, UltraPower.map_mk, emb_mk]
    exact congrArg _ (funext fun _ => e ▸ h.square.agree b)

end Flows

def Tends (S : ℕ → Loom X') (e : ℕ) (Q C : P → ℝ) (μ : ℝ) : Prop := ∀ t > (0 : ℝ), (∀ r > μ * t ^ e, ∀ᶠ k in atTop, (S k).rank h.cone (π (t • Q)) ≤ .ofReal r) ∧
  ∀ r < μ * t ^ e, ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, .ofReal r ≤ Rk (span 𝚽ᵐᵒᵖ ((S k).lat (π (t • Q + δ • C)))) ⊥

set_option maxHeartbeats 800000 in
theorem Flows.exists_tends {h : Half X X' π} (f : h.Flows) {Z : h.B.Seed} (rich : NearlyContainsRichSystem Z) {e : ℕ} (dim : e + h.B.e = d) [Fintype ι] {Q} (q : IsPolytope Q) (z : 0 ≤ Q)
    {φ : ι → X.E n} (le : Q ≤ ∑ i, seg (φ i)) {K : ℝ} (big : X.IsBig (Q ∘ X.val n + K • h.B.Z))
    (common : ∀ ψ ∈ span ℚ (range φ), X'.self.embed (h.change.hom ((X.chart n).x ψ)) ∈ X'.self.secs (π (X.val n · ψ)) ∧
      ∀ t > 0, f.hom t (h.change.hom ((X.chart n).x ψ)) = h.change.hom ((X.chart n).x (t • ψ))) :
    ∃ m > (0 : ℝ), ∃ A U, (∀ i, Set.Finite (A i)) ∧ IsConvex U ∧ Tendsto A iteratedPairUltrafilter ((moved X X' h.change).systems U) ∧ ∀ ⦃R U⦄, IsConvex U → Tendsto R iteratedPairUltrafilter ((moved X X' h.change).systems U) → A ≤ R → (∀ i, (R i).Finite) →
      ∀ ⦃κ : ℕ → ℕ+⦄ ⦃μ : ℝ⦄, 0 < μ → Tendsto (fun k : ℕ => κ k / (m * (k + 1) ^ e)) atTop (𝓝 μ⁻¹) →
        h.Tends (fun k => f.flowPairing (scale Z (κ k)) (t := k + 1) (by positivity) R) e (Q ∘ X.val n) (cube X (-φ)) μ := by
  obtain ⟨N, R, near, cube, tiles⟩ := exists_tiles (moved X X' h.change) q le
  obtain ⟨m, m0, low, up⟩ := rich.exists_limit dim near.1 (K := K) ⟨big.1, big.2, big.3⟩
  obtain ⟨⟨C, c⟩, T, first⟩ := And.intro ((moved X X' h.change).exists_near (Divisors.add_mem (isConvex_margin h.B) (isConvex_margin h.B)))
    ((moved X X' h.change).exists_near (moved X X' h.change).isConvex_first)
  have top := tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
  refine ⟨m, m0, (moved X X' h.change).tailChartSectionSet (C + T + R), _, fun _ => Pads.finite_pad .., ((c.add first).add cube).1, ((c.add first).add cube).tendsto_pad, fun A U cU seed inside finite κ μ μ0 lim t p => ⟨fun r lt => ?_, fun r lt δ δ0 => ?_⟩⟩
  · obtain ⟨a, one, lt⟩ := exists_between ((one_lt_div (by positivity)).2 lt)
    filter_upwards [(top.atTop_mul_const p).eventually (up cU (m * a) (lt_mul_right m0 one)), (lim.const_mul r).eventually_const_lt (u := a * t ^ e)
      (by field_simp at lt ⊢; linarith)] with k lt large
    refine (Rk.mono_left (Submodule.span_mono (iUnion_mono fun _ => Loom.lat_subset ..))).trans (f.rank_le _ _ seed cU (Divisors.smul_mem p.le near.1) ?_)
    rw [smul_smul, size_scale _ (Divisors.add_mem (Divisors.smul_mem (by positivity) near.1) cU), div_lt_iff₀ (by positivity)]
    push_cast
    exact lt.trans (by rw [mul_pow]; field_simp at large; linarith)
  have floor := (tendsto_nat_floor_mul_div_atTop p.le).comp top
  filter_upwards [((floor.pow e).div lim (by positivity)).eventually_const_lt (u := r) (by simpa [mul_comm] using lt), (tendsto_nat_floor_atTop.comp (top.const_mul_atTop p)).eventually_gt_atTop 0,
    (top.atTop_mul_const δ0).eventually_ge_atTop 1] with k lt j0 far
  obtain neg | r0 := le_total r 0
  · simp [ENNReal.ofReal_of_nonpos neg]
  have below := Nat.floor_le (by positivity : 0 ≤ t * (k + 1))
  dsimp only [Function.comp, Pi.div_apply] at lt j0
  generalize ⌊t * (k + 1)⌋₊ = j at lt j0 below
  obtain ⟨S, fS, deg, tiles⟩ := tiles j j0
  have no := mt (size_le (scale Z (κ k)) r0) (not_le.2 (lt.trans_le (le_of_le_of_eq (by
    grw [add_comm (_ + _), ← add_assoc, ← low j (by positivity), div_pow]; apply le_of_eq; field_simp) (size_scale Z (c.add (near.nat j)).1 _).symm)))
  push Not at no
  obtain ⟨s, lt, no⟩ := no
  replace no := mt (le_of_pads _ (c.add (near.nat j)) first (vol_first _)) no
  simp only [not_forall, ← Ultrafilter.eventually_not] at no
  obtain ⟨η, η0, no⟩ := no
  refine (ENNReal.ofReal_le_ofReal lt.le).trans ((le_Rk_gens (scale Z (κ k)) h.square (A := Z.times A)
    (fun _ => finite_tens (finite _) (Z.finite _)) (fun η p => eventually_outer.2 (seed.eventually (le_of_size (scale Z (κ k)) cU (lt_add_one _) η p)))
    (fS.image ((moved X X' h.change).chart n).x) η0 (eventually_outer.2 ?_)).trans ((Rk.mono_left (Submodule.span_mono ?_)).trans (f.Rk_eq ..).ge))
  · filter_upwards [no, tiles (c.add first)] with i no sub
    rw [add_right_comm] at sub
    exact no.mono fun _ no few => no (few.of ((((Under.of_subset (sub.trans (mul_subset_mul_left (inside i)))).left ((bare_scalars S).tens_left _ ▸ .under_move_image odd ((fS.image _).mul (finite i)))).tens_right _).left
      (.assoc' ..)))
  rintro _ ⟨_, ⟨ψ, i, rfl⟩, v, mem, rfl⟩
  obtain ⟨sec, flow⟩ := common ((k + 1 : ℚ)⁻¹ • ψ) (Submodule.smul_mem _ _ (Submodule.closure_subset_span (deg ψ i).1))
  refine ⟨_, Over.IsCleared.sections_le_of_le (h.mono fun x => ?_) sec, v, mem, congrArg (fun a => twice h.square.x a • v) ((twice_mk _ fun _ => _).trans ?_)⟩
  · simp only [map_rat_smul, Rat.smul_def]
    push_cast
    grw [inv_mul_le_iff₀ (by positivity), show X.val n x ψ ≤ j * Q (X.val n x) + Halves.cube X (-φ) x from (deg ψ i).2 x]
    dsimp
    nlinarith [show 0 ≤ Q (X.val n x) from z _, show 0 ≤ Halves.cube X (-φ) x from Finset.sum_nonneg fun _ _ => le_max_right ..]
  · exact congrArg X'.self.embed ((flow (k + 1) (by positivity)).trans (congrArg (h.change.hom <| (X.chart n).x ·) (smul_inv_smul₀ (by positivity) ψ)))

end Half

end FormsAsCovers.Summit.Far.Halves
