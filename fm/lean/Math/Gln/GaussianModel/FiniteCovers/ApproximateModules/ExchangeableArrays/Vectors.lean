import Gln.GaussianModel.FiniteCovers.ApproximateModules.ExchangeableArrays.Copies
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.SeparablyClosed

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Set Equiv Function MeasureTheory Arrays
open scoped RealInnerProductSpace

variable {K : Lin} [Tensor K] {B : Spins} {U : Label K Arr} {r : ℕ}

namespace Arrays

def third (t n : ℕ) : ℕ := 3 * n + t + 2

theorem third_inj (t) : Injective (third t) := fun _ _ => by simp [third]

def front : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => third 0 n

theorem front_injective : Injective front := by rintro (_ | _ | m) (_ | _ | n) <;> simp [front, third]

structure Vectors (B : Spins) (U : Label K Arr) (W : Label K (Arr × Vec r × Vec r)) : Prop where
  array : W.map (·.1) = U.map (res front)
  lies : (W.map (·.2.1)).In (On (B.sites {0}))
  copy : (W.map (·.2.1)).image (B.copy 1) = W.map (·.2.2)
  inv {F : Lin} [Tensor F] (j : SitedFieldEmbedding K F) {X : F.Sub Unit} : On (B.sites (Ici 2))ᶜ X → (U.image j.toEmb).Inv X → (W.image j.toEmb).Inv X

end Arrays

namespace IsArray
variable (u : IsArray B U) (Φ : Frames U.law r)
include u

theorem on_point (t) {i} (l : i < 2) : (U.map (Φ.point (third t) i)).In (On (B.sites (insert i (range (third t))))) :=
  u.on_map (Φ.point_res (f := fun | 0 => i | n + 1 => third t n) (by rintro (_ | m) (_ | n) <;> simp [third] <;> omega) Nat.succ_injective 0)
    (by rintro (_ | n) <;> simp)

theorem isCocycle {g} (l : Lifts B (· + 1) g) : (U.map (Φ.turn (third 0) (third 1))).IsCocycle (B.sites (range (third 0))) g := by
  obtain ⟨f, inj, a, b⟩ : ∃ f : ℕ → ℕ, Injective f ∧ (∀ n, f (third 0 n) = third 0 n) ∧ ∀ n, f (third 1 n) = third 2 n :=
    ⟨fun n => if n % 3 = 0 then n + 1 else if n % 3 = 1 then n - 1 else n, fun _ _ => by dsimp; split_ifs <;> omega, by simp [third], by grind [third]⟩
  obtain ⟨k, m⟩ := exists_lifts B inj
  have e {f} (i : Injective f) := Φ.turn_res i (third_inj 0) (third_inj 1)
  refine isCocycle_of_one (h := g) (k := k) (by simp) ?_ ?_ (fun s x => ?_) ?_
  · rw [l.image]; exact B.disjoint_sites (by simp [disjoint_left, third]; omega)
  · rw [l.image, ← B.sites_union]
    refine u.on_map (f := fun n => third (n % 2) (n / 2)) (φ := Φ.turn (2 * ·) (2 * · + 1)) ?_ fun n => ?_
    · filter_upwards [Φ.turn_res (f := fun n => third (n % 2) (n / 2)) (a := (2 * ·)) (b := (2 * · + 1))
        (fun _ _ => by simp only [third]; omega) (fun _ _ => by simp) fun _ _ => by simp] with ω e
      rw [e]; congr 1 <;> ext <;> simp only [comp, third] <;> omega
    · obtain e | e := n.mod_two_eq_zero_or_one <;> rw [e]
      exacts [.inl ⟨_, rfl⟩, .inr ⟨_, ⟨n / 2, rfl⟩, rfl⟩]
  · obtain ⟨_, ⟨n, rfl⟩, q, rfl⟩ := B.mem_sites.1 x
    refine ⟨rfl, by rw [m.eq, a], ?_⟩
    rw [l.eq, l.eq, m.eq]; exact congr(B.site ($(b n), q)).symm
  · rw [u.image_map l (ψ := Φ.turn (third 1) (third 2)) (n := by fun_prop) (e l.inj),
      u.image_map m (ψ := Φ.turn (third 0) (third 2)) (n := by fun_prop) (by simpa only [comp_def, a, b] using e inj)]
    exact ⟨U.map fun ω => (Φ.turn (third 0) (third 1) ω, Φ.turn (third 1) (third 2) ω), by simp, by simp, by
      rw [Label.map_map]; congr; ext1; simp [Frames.turn]⟩

theorem exists_vectors [Complete K] (cl : Closed K) : ∃ W : Label K (Arr × Vec r × Vec r), Vectors B U W ∧ ∀ᵐ p ∂W.law, ⟪p.2.1, p.2.2⟫ = gram (Φ.X p.1) 0 1 := by
  obtain ⟨g, l⟩ := exists_lifts B (add_left_injective 1)
  obtain ⟨v, -, o, mul⟩ := (Imaginaries.isClosure_range cl.rich cl.closed (.id K)).exists_solution (cl.rich.packings.image (.id K)) (u.isCocycle Φ l)
    fun _ => (SitedFieldEmbedding.id K).range_self _
  have o' : (v.image (perm g)).In (On (B.sites (range (third 1)))) := by
    have := o.copy g; rwa [l.image, ← range_comp] at this
  generalize v.image (perm g) = v' at o' mul
  obtain ⟨comm, mul⟩ := Label.isMul_iff.1 mul
  obtain ⟨W, a, rfl⟩ := Label.Commute.exists_joint (u := U.map fun ω => (res front ω, Φ.turn (third 0) (third 1) ω)) (v := v') <|
    .symm <| .joint (by
      rw [Label.map_map]; refine o'.commute (u.on_res front) (B.disjoint_sites (disjoint_left.2 ?_))
      rintro _ ⟨m, rfl⟩ ⟨_ | _ | n, e⟩ <;> simp only [front, third] at e <;> omega) (by simpa using comm.symm)
  have up {T : Type} [MeasurableSpace T] (φ : Arr × Rot r → T) (m : Measurable φ) :
      W.map (φ ·.1) (m.comp measurable_fst) = U.map (fun ω => φ (res front ω, Φ.turn (third 0) (third 1) ω)) (m.comp (by fun_prop)) := by
    simpa only [Label.map_map] using congr(Label.map $a φ m)
  replace mul : W.map (fun p => p.1.2 * p.2) = v := by
    rw [← mul, ← Label.map_mul_map (m := by fun_prop) (k := measurable_snd), up Prod.snd measurable_snd]
  let x (i) (p : (Arr × Rot r) × Rot r) := Φ.point (· + 2) i p.1.1
  have e {i} (l : i < 2) : ∀ᵐ ω ∂U.law, Φ.point (· + 2) i (res front ω) = Φ.point (third 0) i ω := by
    have := Φ.point_res front_injective (add_left_injective 2) i; interval_cases i <;> exact this
  have point {i} (l : i < 2) : W.map (x i) = U.map (Φ.point (third 0) i) := (up (Φ.point (· + 2) i ·.1) (by fun_prop)).trans (Label.map_congr_ae (e l))
  let Z (i) := W.map fun p => (p.1.2 * p.2, x i p)
  have m : Measurable fun p : Rot r × Vec r => p.1⁻¹ • p.2 := by fun_prop
  refine ⟨W.map fun p => (p.1.1, (p.1.2 * p.2)⁻¹ • x 0 p, (p.1.2 * p.2)⁻¹ • x 1 p), ⟨?_, ?_, ?_, fun j X off i => ?_⟩, ?_⟩
  · rw [Label.map_map]; exact up Prod.fst measurable_fst
  · have both (t) (Z : Label K (Rot r × Vec r)) (o : (Z.map Prod.fst).In (On (B.sites (range (third t))))) (e : Z.map Prod.snd = U.map (Φ.point (third t) 0)) :
        (Z.map _ m).In (On (B.sites (insert 0 (range (third t))))) :=
      .map (Label.in_of_coordinates (On.closed _) (o.subset (B.sites_mono (subset_insert ..))) (e ▸ u.on_point Φ t two_pos))
    have one := both 0 (Z 0) (by simpa only [Z, Label.map_map, mul]) (by simpa only [Z, Label.map_map] using point two_pos)
    have two := both 1 (W.map fun p => (p.2, p.1.2⁻¹ • x 0 p)) (by simpa only [Label.map_map]) <| by
      rw [Label.map_map]; refine (up (fun p => p.2⁻¹ • Φ.point (· + 2) 0 p.1) (by fun_prop)).trans (Label.map_congr_ae ?_)
      filter_upwards [e two_pos] with ω e
      rw [e]; simp [Frames.point, Frames.turn, mul_smul]
    simp only [Z, Label.map_map, mul_inv_rev, mul_smul] at one two ⊢
    refine fun V => B.on_mono (B.sites_inter .. ▸ On.inter (one V) (two V)) ?_
    rintro n ⟨h | ⟨_, h⟩, k | ⟨_, k⟩⟩ <;> simp only [third, mem_singleton_iff] at h k ⊢ <;> omega
  · have : (Z 0).image (B.copy 1) = Z 1 := by
      refine Label.ext_prod ?_ ?_ <;> rw [← Label.image_map] <;> simp only [Z, Label.map_map]
      · rw [mul]; exact o.fixed (B.move_fix (by rintro _ ⟨n, rfl⟩; simp [third, swap_apply_def]))
      · rw [point two_pos, point one_lt_two]
        exact u.image_map (lifts_move B _) (Φ.point_res (Equiv.swap 0 1).injective (third_inj 0) 0)
    simpa only [Z, Label.image_map, Label.map_map] using congr(Label.map $this _ m)
  · rw [Label.image_map]; refine Label.inv_le_map _ (Label.inv_of_coordinates ?_ ?_) <;> rw [← Label.image_map]
    · rw [a, Label.image_map]; exact Label.inv_le_map _ i
    · exact Label.inv_of_indep fun V => (On.indep_compl (B.on_mono (o'.emb j V) (by rintro _ ⟨n, rfl⟩; simp [third])) off).symm
  · refine (ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by unfold gram; fun_prop))).2 (.of_forall fun p => ?_)
    simp [x, Frames.point, gram]

end IsArray
end FiniteCoverTheory.ApproximateModules
