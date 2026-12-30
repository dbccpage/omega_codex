import Gln.GaussianModel.AllRanks.Variety.Amalgam
import Gln.GaussianModel.AllRanks.Variety.LimitDimensions
import Gln.GaussianModel.AllRanks.Volume.FiniteOperatorSets
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ShadowSubspace
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Converse.Main

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise
open Grand.Volume (tail sp Sep)
open scoped Grand.Volume

variable {K K' F G : Type} [OpField K] [OpField K'] [OpField F] [OpField G] [Consts K F] {Λ : ℝ}

theorem apart_map (i : F →ₒ G) {s t : F} (h : s ⫫ t) : i s ⫫ i t :=
  ((h.symm.of fun g e => by rw [← map_smul, e]).symm).of fun g e => by rw [← map_smul, e]

theorem exists_shadow (j : K →ₒ K') (a : K') {T : Set GaussianFoundations.Site} (c : T.Countable) : ∃ b : K, ‖b‖ = ‖a‖ ∧ ∀ x, Lies T x → ‖x * b‖ ≤ ‖j x * a‖ := by
  obtain ⟨σ, e⟩ : ∃ σ : GaussianFoundations.Galois.SitedFieldEmbedding (GaussianFoundations.Laurent.lin K) (GaussianFoundations.Laurent.lin K'), ∀ x, OpHom.ofFEmb σ (toOp K x) = toOp K' (j x) :=
    ⟨((toOp K').comp (j.comp (ofOp K))).toSitedFieldEmbedding, by simp⟩
  obtain ⟨S, s, o, -⟩ := Maass.Sys.exists_sites (toOp K' a).range ⊤
  obtain ⟨Y, -, dom⟩ := Tuples.exists_dominates (W := (S ∪ T)ᶜ) Products.out.packings σ o s
    (fun f => not_countable_univ (union_compl_self (S ∪ T) ▸ (s.union c).union f.countable)) (disjoint_compl_right.mono_left subset_union_left)
  obtain ⟨b, -, -, rfl⟩ := Products.out.exists_proj (show (⊤ : GaussianFoundations.Galois.SubField _) Y from trivial)
  obtain ⟨b, rfl⟩ := toOp_surjective b
  refine ⟨b, by simpa using dom.rk_eq, fun x l => ?_⟩
  have : Lies (S ∪ T) (toOp K x).ker := (l.mono subset_union_right).of fun g e => by
    conv_rhs => rw [← e, map_smul]
    simp; rfl
  have := dom.le (C := (toOp K x).ker) (by rwa [compl_compl])
  rw [← (toOp K).rank_map, ← (toOp K').rank_map, map_mul, map_mul, ← Volume.exc_range_ker_eq_norm_mul, ← Volume.exc_range_ker_eq_norm_mul, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, dom.rk_eq, ← e]
  exact sub_le_sub_left (by rwa [show (OpHom.ofFEmb σ (toOp K x)).ker = σ (toOp K x).ker by simp [Op.ker]]) _

theorem exists_spanning (V : Finset F) : ∃ (e : K) (z : F), 0 < ‖e‖ ∧ Sep V {emb K F e} ∧ z ∈ sp K (emb K F e • V) ∧
    ∀ Λ, tail K Λ (emb K F e • V) ≤ excess K Λ {z} ∅ := by
  obtain ⟨g, a⟩ := exists_apart_copy (emb K F (corner K (V.card + 1))) ((↑) : V → F)
  obtain ⟨e, n, a⟩ : ∃ e : K, ‖e‖ = (V.card + 1 : ℝ)⁻¹ ∧ Sep V {emb K F e} :=
    ⟨g • corner K (V.card + 1), by simp [(corner_spec ..).2], by simpa [Volume.Sep] using fun s m => a.symm.apply ⟨s, m⟩⟩
  obtain ⟨w, r⟩ := OpField.regular e
  have small (S : Finset F) (l : S ⊆ V) : Rk (sp K (emb K F e • S)) ⊥ ≤ S.card * .ofReal ‖e‖ := by
    induction S using Finset.induction with
    | empty => simp [sp]
    | insert s S new ih =>
      rw [Finset.insert_subset_iff] at l
      rw [Finset.smul_finset_insert, sp, Finset.coe_insert, Submodule.span_insert, Finset.card_insert_of_notMem new, Nat.cast_succ, add_one_mul, add_comm]
      refine (Rk.sup_le_add ..).trans (add_le_add ?_ (ih l.2))
      rw [← rank_quasi_mul r, smul_eq_mul, ← (a s l.1 _ (by simp)).commute.eq]
      exact Rk_span_le_norm (by simp [mul_assoc s, ← map_mul, ← mul_assoc e, r])
  obtain ⟨z, m, all⟩ := exists_generators (K := K) (n := 1) (X := sp K (emb K F e • V)) (Y := ⊥) ⟨_, rfl⟩ one_pos <| by
    grw [small V subset_rfl, n, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp), Nat.cast_one, ENNReal.ofReal_le_one, mul_inv_le_iff₀ (by positivity)]
    simp
  refine ⟨e, z 0, by rw [n]; positivity, a, m 0, fun Λ => (excess_triangle _ {z 0} _).trans (add_le_of_nonpos_left ?_)⟩
  simpa using excess_le (K := K) (Λ := Λ) (S := (emb K F e • V : Finset F)) (T := {z 0}) (y := 0) le_rfl (by simpa [range_unique, sp] using all)

theorem exists_extension' (F) [OpField F] [Consts K F] [HasPoints K F] (j : K →ₒ K') : ∃ (G : Type) (_ : OpField G) (_ : Consts K' G) (i : F →ₒ G),
    (HasPoints K' G ∧ ∃ (I : Type) (U : Ultrafilter I) (p : I → G → K'), IsPoints U p ∧ ∀ ω s, p ω (i s) ∈ range j) ∧
    (∀ a, i (emb K F a) = emb K' G (j a)) ∧ (∀ V : Set F, V.Finite → ∀ Λ > 0, excess K' Λ (i '' V) ∅ = excess K Λ V ∅) ∧
    ∀ {α : Type} (s : Finset α) (w : α → K') (v : K'), (∀ (a : α → K) b, ‖b‖ ≤ ‖v * j b + ∑ l ∈ s, w l * j (a l)‖) →
      ∀ (a : α → F) b, ‖b‖ ≤ ‖emb K' G v * i b + ∑ l ∈ s, emb K' G (w l) * i (a l)‖ := by
  obtain ⟨I, U, p, _, h⟩ := HasPoints.exists_unbounded K F
  obtain ⟨φ, rep, const⟩ := h.exists_hom j
  obtain ⟨ψ, rep', const'⟩ := h.exists_hom (.id K)
  obtain ⟨G, _, ι, c, r⟩ := SubAux.exists_served (Power.diag U (R := K'))
  obtain ⟨κ, e⟩ := exists_lift ι (Power.diag U) fun a => r.ge (SubAux.map_mem_served a)
  let _ : Consts K' G := ⟨κ⟩
  have : Serves K' G := ⟨fun g T x n f => by
    obtain ⟨θ, m, u, l, h⟩ := CField.swaps_const g T x n f
    obtain ⟨a, k⟩ := c.le ⟨θ, m, rfl⟩
    obtain rfl := ι.injective ((e a).trans k)
    exact ⟨a, by simpa [isUnit_iff_rank] using u, κ.lies_iff.1 l, h⟩⟩
  obtain ⟨i, eq⟩ := exists_lift ι φ fun s => r.ge fun g => by
    obtain ⟨θ, u, -, k⟩ := Serves.out (K := K) g ∅ (fun _ => s) countable_empty nofun
    exact ⟨j θ, u.map j, by simpa [const] using congrArg φ (k 0)⟩
  have same a : i (emb K F a) = emb K' G (j a) := ι.injective ((eq _).trans ((const a).trans (e _).symm))
  have one (z : F) {Λ} (pos : 0 < Λ) : excess K Λ {z} ∅ ≤ excess K' Λ {i z} ∅ := le_excess fun y r r0 l => le_of_forall_pos_le_add fun ε e0 => by
    rw [Submodule.span_empty, bot_sup_eq] at l
    obtain ⟨a, small, w, dvd⟩ := exists_of_Rk_lt (r := Λ * (r + ε)) (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by gcongr; simpa)))
    obtain ⟨T, -, t, lies⟩ := (h.lies z).exists_countable
    obtain ⟨b, rank, le⟩ := exists_shadow j (1 - a) t
    have : ‖z * emb K F b‖ ≤ ‖y‖ := by
      refine le_trans ?_ (dvd ▸ rank_mul_le_left y w)
      rw [← ψ.rank_map, ← ι.rank_map, smul_eq, ← mul_one_sub, ← map_one (emb K' G), ← map_sub, map_mul, map_mul, const', eq, show ι (emb K' G _) = _ from e _]
      exact le_of_tendsto_of_tendsto' ((rep' z).mul (.const b)).tendsto ((rep z).mul (.const _)).tendsto fun ω => le _ (lies.apply ω)
    obtain ⟨v, reg⟩ := OpField.regular b
    have : excess K Λ {z} ∅ ≤ r + ε + ‖z * emb K F b‖ := excess_le (by positivity) <|
      (Rk_span_le_norm (a := 1 - b * v) (Submodule.mem_sup_right (by simp [mul_sub, ← mul_assoc]))).trans <| ENNReal.ofReal_le_ofReal <| by
        have idem : b * v * (b * v) = b * v := by rw [← mul_assoc, reg]
        linarith [rank_sylvester (b * v) (1 - b * v), show ‖b * v * (1 - b * v)‖ = 0 by simp [mul_sub, idem], reg ▸ rank_mul_le_left (b * v) b,
          norm_sub_norm_le 1 a, norm_one (α := K')]
    linarith
  refine ⟨G, _, inferInstance, i, ?_, same, fun V f Λ pos => le_antisymm (by simpa using excess_image_le j.toRingHom i.toRingHom same V ∅) ?_,
    fun s w v le a b => by
      rw [← ψ.rank_map, ← ι.rank_map, ← s.sum_coe_sort]
      simp only [map_add, map_sum, map_mul, eq, show ∀ a, ι (emb K' G a) = _ from e]
      exact le_of_tendsto_of_tendsto' (rep' b).tendsto (((Rep.const v).mul (rep b)).add (.sum fun l : s => (Rep.const (w l)).mul (rep (a l)))).tendsto
        fun ω => (le (p ω <| a ·) _).trans_eq (by rw [← s.sum_coe_sort]; rfl)⟩
  · have (s : G) : ∃ y, Rep y (ι s) ∧ (s ∈ range i → ∀ ω, y ω ∈ range j) := by
      by_cases m : s ∈ range i
      · obtain ⟨s, rfl⟩ := m; exact ⟨_, eq s ▸ rep s, by simp⟩
      · exact (exists_rep (ι s)).imp fun _ h => ⟨h, (absurd · m)⟩
    choose y val old using this
    have pts : IsPoints U fun ω s => y s ω := ⟨fun a => ((val _).eq_iff (.const a)).1 (e a), fun s t => ((val _).eq_iff ((val s).add (val t))).1 (map_add ..),
      fun s t => ((val _).eq_iff ((val s).mul (val t))).1 (map_mul ..), fun g s => ((val _).eq_iff ((val s).smul g)).1 (map_smul ..), fun s => (val s).1⟩
    exact ⟨⟨_, _, _, pts⟩, _, _, _, pts, fun ω s => old _ ⟨s, rfl⟩ ω⟩
  lift V to Finset F using f
  obtain ⟨b, z, n, a, m, le⟩ := exists_spanning (K := K) V
  refine le_of_mul_le_mul_left ?_ n
  calc ‖b‖ * tail K Λ V ≤ _ := by simpa using Volume.le_tail_smul (K := K) pos a.symm
    _ ≤ _ := (le Λ).trans (one z pos)
    _ ≤ tail K' Λ (emb K' G (j b) • V.image i) := excess_le_of_span (by
      simpa [← image_smul, image_image, same] using map_mem_span j.toRingHom i.toRingHom.toAddMonoidHom (by simp [same]) m) (empty_subset _)
    _ ≤ _ := by
      simpa [tail] using Volume.tail_const_le (S := V.image i) (e := j b) pos (Finset.forall_mem_image.2 fun s m t n => by
        rw [Finset.mem_singleton.1 n, ← same]; exact apart_map i (a s m _ (by simp)))

theorem exists_extension (F) [OpField F] [Consts K F] [HasPoints K F] (j : K →ₒ K') : ∃ (G : Type) (_ : OpField G) (_ : Consts K' G) (i : F →ₒ G), HasPoints K' G ∧
    (∀ a, i (emb K F a) = emb K' G (j a)) ∧ ∀ V : Set F, V.Finite → ∀ Λ > 0, excess K' Λ (i '' V) ∅ = excess K Λ V ∅ :=
  have ⟨G, _, _, i, a, b, c, _⟩ := exists_extension' F j
  ⟨G, _, _, i, a.1, b, c⟩

end FormsAsCovers.Powers
