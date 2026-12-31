import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.MonomialSystems
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Defs

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Vol
open Grand.Volume (Exact vol ofMap Rep Monos)
open Grand.Variety (late)
open Grand.Toric (points mem_points)
open scoped Pointwise Grand.Volume

theorem Vol.points_comp {E E' : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {P : Val E → ℝ} (p : IsPolytope P) (f : E →+ E') :
    points (fun G => P (G.comp f)) = f '' points P := by
  classical
  obtain ⟨A, a, b⟩ := isPolytope_iff.1 p
  rw [Toric.points_eq (s := A.image f) (Finset.forall_mem_image.2 fun ψ m G => a ψ m (G.comp f)) fun G => by simpa using b (G.comp f), Finset.coe_image, Toric.points_eq a b]
  exact (f.toRatLinearMap.image_convexHull _).symm

abbrev Factor.monos (𝓕 : Factor) := 𝓕.isUnits.monos 𝓕.stable

namespace Compositum
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} {J : Type} [Fintype J] {𝓕 : J → Factor} {φ : Flow k} (𝓚 : Compositum 𝓕 φ) {δ : ℝ}

abbrev op (j : J) : Op (𝓕 j).F →ₒ Op Ω := .ofFEmb (𝓚.emb j)

def word (a : ∀ j, ℕ → Op (𝓕 j).F) : ℕ → Op Ω := (Finset.univ.toList.map fun j => 𝓚.op j ∘ a j).prod

def unit (ψ : ∀ j, (𝓕 j).E) : ℕ → Op Ω := 𝓚.word fun j n => ofMap ((𝓕 j).u (ψ j) n).rep.1

variable [Exact k]

omit [Fintype J] in
theorem row_op {j X S} : Variety.Cover.Row (𝓕 j).k X S → Variety.Cover.Row k (sysMap (𝓚.emb j) X) (𝓚.op j '' S) := fun ⟨_, _, q, r, o, e⟩ =>
  ⟨_, _, const_emb (𝓚.const j) q, map_mul (sysMap (𝓚.emb j)) _ _ ▸ rep_emb (𝓚.const j) r, Finset.mem_image.2 ⟨1, o, map_one _⟩, by simp [e]⟩

theorem tinySet_op {j R} (z : 0 ≤ δ) : Variety.Cover.Tiny (𝓕 j).H (δ / 2) R → 𝓚.smallness.TinySet δ (insert 1 (𝓚.op j '' R)) := fun ⟨X, _, r, s, h⟩ =>
  (Smallness.TinySet.of_row (𝓚.small_emb j (X := fun _ => X) (.of_forall fun _ => h)).exists.choose_spec z (𝓚.row_op r)).subset
    (Set.insert_subset (𝓚.row_op r).one_mem (Set.image_mono s))

theorem isRow (R : ∀ j, (𝓕 j).Ruler) : 𝓚.smallness.IsRow late (𝓚.ruler R) := by
  have this n : ∃ V, Rep k (𝓚.ruler R n) V ∧ 1 ∈ V := by
    rw [ruler, family, prod_apply]
    refine Finset.prod_induction _ (fun X => ∃ V, Rep k X V ∧ 1 ∈ V) (fun _ _ ⟨V, r, o⟩ ⟨W, s, e⟩ => ?_) ⟨1, .one, by simp⟩ fun j _ => ?_
    · obtain ⟨g, a⟩ := Volume.exists_sep W V
      exact ⟨_, r.mul (s.copy g) a.symm, by simpa using Finset.mul_mem_mul o (Finset.smul_mem_smul_finset (a := g) e)⟩
    · obtain ⟨V, r, o, -⟩ := (R j).fills.holds
      exact ⟨_, rep_emb (𝓚.const j) (r n), Finset.mem_image.2 ⟨1, Finset.one_subset.1 (o n), map_one _⟩⟩
  choose V r o using this
  exact ⟨𝓚.bounded_family fun j => (R j).bounded, V, r, fun n => Finset.one_subset.2 (o n)⟩

variable {W : ℕ → Sys Ω} (𝓢 : 𝓚.smallness.Stable late W)

theorem same_op {j} {a b c : ℕ → ℕ → Op (𝓕 j).F} (u : IsUnit (c * a)) (e : b * c = 1)
    (t : ∀ δ > 0, ∀ᶠ m in late, ∀ᶠ n in late, Variety.Cover.Tiny (𝓕 j).H δ (.range fun _ : Unit => c m n * a m n)) :
    Same 𝓢.counter (fun m => 𝓚.op j ∘ a m) fun m => 𝓚.op j ∘ b m := by
  let f := ((𝓚.op j).toRingHom.compLeft ℕ).compLeft ℕ
  refine ⟨f (c * a), ⟨u.map f, 𝓢.small_of_tiny (by simp) fun δ p => (t _ (half_pos p)).mono fun m h => h.mono fun n h => (𝓚.tinySet_op p.le h).subset ?_⟩,
    (map_mul f b _).symm.trans (by rw [← mul_assoc, e, one_mul]; rfl)⟩
  simp [f, ← Set.singleton_one, Set.pair_comm]

theorem agree_op {j ψ a b} (h : (𝓕 j).monos.Mono ψ a) (h' : (𝓕 j).monos.Mono ψ b) : Vol.Agree 𝓢.counter (𝓚.op j ∘ a) (𝓚.op j ∘ b) := by
  have unit {ψ a} (h : (𝓕 j).monos.Mono ψ a) (n) : IsUnit (a n) := by obtain ⟨a, -, rfl⟩ := h; exact (a n).isUnit.map ofMap
  obtain ⟨c, m, e, -⟩ := (𝓕 j).monos.inv h'
  have same {a : ℕ → ℕ → _} (h : ∀ i, (𝓕 j).monos.Mono ψ (a i)) := 𝓚.same_op 𝓢 (a := a) (b := fun _ => b) (c := fun _ => c)
    (Pi.isUnit_iff.2 fun i => Pi.isUnit_iff.2 fun n => (unit m n).mul (unit (h i) n)) (funext fun _ => e) fun δ p => .of_forall fun i => by
      obtain ⟨x, z, e⟩ := neg_add_cancel ψ ▸ (𝓕 j).monos.mul m (h i)
      simpa only [congrFun e, Pi.mul_apply] using Variety.Cover.tiny_row (𝓕 j).isUnits (fun _ : Unit => z) p
  have later {a} (h : (𝓕 j).monos.Mono ψ a) := 𝓚.same_op 𝓢 (a := fun m _ => a m) (b := fun _ => b) (c := fun _ => c)
    (Pi.isUnit_iff.2 fun i => Pi.isUnit_iff.2 fun n => (unit m n).mul (unit h i)) (funext fun _ => e) fun δ p =>
      Variety.Cover.eventually_tiny (𝓕 j).isUnits (𝓕 j).stable (𝓕 j).cauchy (fun _ : Unit => m) (fun _ => (neg_neg ψ).symm ▸ h) p
  refine ⟨⟨Pi.isUnit_iff.2 fun _ => Pi.isUnit_iff.2 fun n => (unit h' n).map (𝓚.op j), fun g => ?_⟩, same fun _ => h, later h, later h'⟩
  convert same fun i => (𝓕 j).monos.copy h' (g i) using 1
  exact funext₂ fun _ _ => (map_smul (𝓚.op j) ..).symm

def monos : Monos (∀ j, (𝓕 j).E) 𝓢.counter := Vol.monos 𝓚.unit fun ψ χ =>
  have h (ψ : ∀ j, (𝓕 j).E) j : (𝓕 j).monos.Mono (ψ j) fun n => ofMap ((𝓕 j).u (ψ j) n).rep.1 := ⟨_, (𝓕 j).isUnits.agrees_rep _, rfl⟩
  (Vol.Agree.list_mul (fun j => 𝓚.agree_op 𝓢 (h ψ j) (h ψ j)) (fun j => 𝓚.agree_op 𝓢 (h χ j) (h χ j)) _).symm.trans <| .list_prod (fun j => by
    convert 𝓚.agree_op 𝓢 ((𝓕 j).monos.mul (h ψ j) (h χ j)) (h (ψ + χ) j) using 1
    exact funext fun _ => (map_mul ..).symm) _

theorem mono_word {ψ : ∀ j, (𝓕 j).E} {a} (h : ∀ j, (𝓕 j).monos.Mono (ψ j) (a j)) : (𝓚.monos 𝓢).Mono ψ (𝓚.word a) :=
  Vol.Agree.list_prod (fun j => 𝓚.agree_op 𝓢 (h j) ⟨_, (𝓕 j).isUnits.agrees_rep _, rfl⟩) _

theorem mono_unit (ψ) : (𝓚.monos 𝓢).Mono ψ (𝓚.unit ψ) := 𝓚.mono_word 𝓢 fun j => ⟨_, (𝓕 j).isUnits.agrees_rep _, rfl⟩

variable [DecidableEq J]

theorem mono_op {j ψ a} (h : (𝓕 j).monos.Mono ψ a) : (𝓚.monos 𝓢).Mono (Pi.single j ψ) (𝓚.op j ∘ a) := by
  convert 𝓚.mono_word 𝓢 (ψ := Pi.single j ψ) (a := Pi.mulSingle j a) fun i => ?_
  · rw [word, List.prod_map_eq_pow_single j _ fun i n _ => funext (by simp [n]), List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]; simp
  · obtain rfl | n := eq_or_ne i j
    exacts [by simpa, by simpa [n] using (𝓕 i).monos.one]

theorem exists_row (j) {s : Finset (𝓕 j).E} (o : 0 ∈ s) : ∃ X, (𝓕 j).isUnits.Fills (𝓕 j).stable X s ∧ (𝓕 j).H.Bounded late X ∧
    Fills (𝓚.monos 𝓢) (sysMap (𝓚.emb j) ∘ X) (AddMonoidHom.single (fun j => (𝓕 j).E) j '' s) := by
  let U := (𝓕 j).isUnits
  have (ψ : s) : ∃ a, U.Agrees ψ a ∧ (ψ.1 = 0 → a = 1) := by
    by_cases e : ψ.1 = 0; exacts [⟨1, e ▸ U.agrees_one, by simp⟩, ⟨_, U.agrees_rep ψ, by simp [e]⟩]
  choose a agree one using this
  have : Nonempty s := ⟨0, o⟩
  choose X r using fun n => Lower.exists_spans (Exact.rich (𝓕 j).k) fun b => (a b n).1
  refine ⟨X, by simpa using U.fills_row (𝓕 j).stable agree (one ⟨0, o⟩ rfl) fun n => .of_spans (r n), U.bounded_row agree ⟨0, o⟩ r, ?_⟩
  rw [Set.image_eq_range]
  refine fills_row (β := s) (a := fun b n => 𝓚.op j (ofMap (a b n).1)) (o := ⟨0, o⟩) (fun t p b => ?_) (funext (by simp [one])) fun n => ?_
  · convert 𝓚.mono_op 𝓢 ⟨_, (agree b).flow (𝓕 j).stable p, rfl⟩ using 1
    · simp [Pi.single_smul]
    · exact funext fun n => Op.graph_inj.1 (by simp only [Function.comp, Volume.ofMap_hom, graph_ofFEmb, 𝓚.flow j (Rat.cast_pos.2 p)])
  · simpa only [Finset.image_image] using! rep_emb (𝓚.const j) (.of_spans (r n))

omit [Complete Ω] [Products Ω] [Exact k] [DecidableEq J] in
theorem family_eq_prod (X) : 𝓚.family X = ∏ j, sysMap (𝓚.emb j) ∘ X j := by ext1; simp [family, prod_apply]

theorem sized (w : 𝓚.smallness.IsRow late W) : Sized (𝓚.monos 𝓢) where
  ruler := w
  row {s} o := by
    have (ψ : s) j : ∃ a, (𝓕 j).isUnits.Agrees (ψ.1 j) a ∧ (ψ.1 = 0 → a = 1) := by
      by_cases e : ψ.1 = 0; exacts [⟨1, e ▸ (𝓕 j).isUnits.agrees_one, by simp⟩, ⟨_, (𝓕 j).isUnits.agrees_rep _, by simp [e]⟩]
    choose a agree one using this
    choose X r using fun n => Volume.exists_sys k (.image (fun b => 𝓚.word (fun j n => ofMap (a b j n).1) n) .univ)
    have := fills_row (𝓜 := 𝓚.monos 𝓢) (ψ := fun b : s => b.1) (o := ⟨0, o⟩) (fun t p b => ?_) (List.prod_eq_one (List.forall_mem_map.2 fun _ _ => funext (by simp [one]))) r
    · exact ⟨X, by simpa using this⟩
    convert 𝓚.mono_word 𝓢 (ψ := t • b.1) fun j => ⟨_, (agree b j).flow (𝓕 j).stable p, rfl⟩ using 1
    refine (map_list_prod ((OpHom.ofFEmb (φ.emb t)).toRingHom.compLeft ℕ) _).trans (congrArg _ ?_)
    rw [List.map_map]
    exact List.map_congr_left fun j _ => funext fun n => Op.graph_inj.1 <| show (OpHom.ofFEmb _ _).graph = _ by
      simp only [Function.comp, Volume.ofMap_hom, graph_ofFEmb, 𝓚.flow j (Rat.cast_pos.2 p)]
  near {P U} p u := by
    classical
    obtain ⟨δ, q, mem⟩ := 𝓢.exists_tiny u
    have poly j := (p.comp (Pi.evalAddMonoidHom (fun j => (𝓕 j).E) j)).sup .zero
    choose Y fills bounded using fun j => (𝓕 j).isUnits.exists_fills (𝓕 j).stable (poly j) le_sup_right
    filter_upwards [𝓚.bounded_family bounded (δ / 2 / 3) (by positivity), eventually_mem_nhdsWithin] with t small (pos : 0 < t) s sub
    choose X x _ f using fun j => 𝓚.exists_row 𝓢 j (Finset.mem_insert_self 0 (s.image (· j)))
    obtain ⟨Z, z, under⟩ := 𝓚.le_of_holds (fun j => (poly j).ratCast_smul pos.le) (fun j => (x j).holds)
      (Y := fun j n => (𝓕 j).φ.flow t (Y j n)) (fun j => by rw [Volume.points_smul pos]; exact fills j t pos) fun j => by
        rw [Volume.points_smul pos, Finset.coe_insert, Finset.coe_image]
        refine Set.insert_subset (Set.zero_mem_smul_set (by simp [mem_points])) (Set.image_subset_iff.2 (sub.trans (Set.smul_set_subset_iff.2 fun ψ m => ?_)))
        exact Set.smul_mem_smul_set (b := ψ j) fun G => le_sup_of_le_left (m (G.comp (Pi.evalAddMonoidHom (fun j => (𝓕 j).E) j)))
    obtain ⟨V, r, o, f⟩ := Holds.prod (s := .univ) fun j => f j 1 one_pos
    simp only [φ.along_one, one_smul, ← family_eq_prod] at r f
    refine ⟨V, mem V o (Eventually.mono (((z _ (by positivity)).mul (𝓚.along_family pos Y ▸ small)).under q
      (.of_forall fun n => (r n).over (Finset.one_subset.1 (o n))) under) fun n t => ⟨_, _, r n, Finset.one_subset.1 (o n), subset_rfl, t⟩), fun ψ m => f.2 ψ ?_⟩
    exact (Set.mem_fintype_sum ..).2 ⟨fun j => Pi.single j (ψ j), fun j => ⟨ψ j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem (· j) m), rfl⟩, Finset.univ_sum_single ψ⟩

end Compositum
end FormsAsCovers.Powers
