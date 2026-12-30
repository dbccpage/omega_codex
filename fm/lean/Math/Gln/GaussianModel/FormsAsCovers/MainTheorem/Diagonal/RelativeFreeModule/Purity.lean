import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.LargerConstants.Main

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open MulOpposite (op)
local notation "I" => ℕ × ℕ × ℕ
open Diagonal.True (hom_move)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} [Fintype ι]

set_option maxHeartbeats 800000 in
theorem reflects_of_point {F : Fibration X} (Q : F.Square) (Z : F.Seed)
    (point : ∃ (Ω : Type) (_ : Countable Ω) (𝒰 : Ultrafilter Ω) (φ : Q.G →ₒ UltraPower X.F 𝒰), ∀ a, φ (Q.y a) = .diag 𝒰 a) {f g : X.F →ₒ X.F} (inv : ∀ a, g (f a) = a)
    (keeps : ∀ a, f (emb X.k X.F a) ∈ range (emb X.k X.F)) {J : Type} [Fintype J] {Y : X.Over} {j s R} {c : ι → Y.flat.C} {A B : Site ↪ Site} {v : J → Z.AmbientModule₂ Q}
    (k : Loom.IsCombination Y j s c) (apart : Disjoint (range A) (range B)) (odd : ∀ l, ∃ a, ∃ u ∈ gens Z Q R, twice Q.x (twice f (move B a)) • u = v l) :
    Large.Reflects (j.comp (UltraPower.map tripleUltrafilter g)).toRingHom (fun i l => twice Q.x (twice f (move A (s i))) • v l) (fun i => emb _ _ (ev (ev (move A (c i))))) v := by
  obtain ⟨⟨Ω, _, 𝒰, φ, fix⟩, ⟨s, rfl⟩, c, rfl⟩ := And.intro point (And.intro (mk₂_surjective.comp_left s) ((mk₃_surjective (R := Y.C)).comp_left c))
  obtain ⟨same, ⟨D, cv, mem⟩, unit⟩ := k
  let e : Change X.k X.F Y.C Y.Fn := Y.change.trans ((Change.ultra _ _ late).trans (.ultra _ _ late))
  let E : Large.Extension Y.Fn Y.flat.Fn 𝒰 Q := ⟨φ, fix, e.hom.comp g, mk₃, mk₃_surjective, tendsto_mk₃, (j.comp (UltraPower.map tripleUltrafilter g)).toRingHom,
    fun _ => (congrArg j (UltraPower.map_mk ..)).trans (same _)⟩
  replace same (z) : j (.mk tripleUltrafilter z) = E.lim (e.hom <| z ·) := same z
  have const (a : I → Y.C) : emb Y.flat.C Y.flat.Fn (mk₃ a) = E.lim (emb Y.C Y.Fn <| a ·) := emb_mk₃ a
  have act (A a z) : twice Q.x (twice f (move A (mk₂ a))) • Z.vec Q z = Z.vec Q fun q => ev (ev (move A (Q.x (f (a (outer q)))))) * z q := by
    rw [move_mk₂, twice_mk, twice_mk, Z.smul_vec]; simp only [hom_move]
  have this (l) : ∃ z : I → Q.G, Z.vec Q z = v l ∧ ∀ a q, Commute (ev (ev (move A a))) (E.up (z q)) := by
    obtain ⟨a, _, ⟨w, -, rfl⟩, k⟩ := mk₂_surjective.exists.1 (odd l)
    refine ⟨_, (act ..).symm.trans k, fun b q => ?_⟩
    simp only [map_mul, map_ev, hom_move]
    exact .mul_right ((((lies_move A (Nominal.lies b)).apart (lies_move B (Nominal.lies _)) (by simpa)).commute.map ev).map ev)
      (by simpa [Free.rest, map_smul] using (Free.rest_spec (move A b) (E.up (Q.x (w q)))).2.2)
  choose z val comm using this
  obtain rfl := funext val
  have moved (J) (a : I → Y.Fn) : move J (E.lim a) = E.lim (move J <| a ·) := move_mk₃ J a
  have even (a : I → Y.Fn) : ev (E.lim a) = E.lim (ev <| a ·) := moved _ a
  simp only [Function.comp, act, hom_move (emb Y.flat.C Y.flat.Fn), map_ev (emb Y.flat.C Y.flat.Fn)]
  simp only [const, moved, even]
  refine E.reflects (Z.pos ·.2.2) (z := z) (g := fun i q => ev (move A (Q.x (f (s i (outer q)))))) (t := fun i q => ev (move A (emb Y.C Y.Fn (c i q))))
    (fun i l q => by simpa only [map_ev, hom_move] using comm l _ q) <|
    (Large.tendsto_norm e ((UltraPower.map 𝒰 g).comp (φ.comp (Q.x.comp f))) (fun a => ?_) cv (s := s) (mem_secs_of_mem_self_secs cv <| mem ·) (t := c) ?_).congr fun q => ?_
  · obtain ⟨b, k⟩ := keeps a
    simp only [OpHom.comp_apply]
    rw [← k, show Q.x (emb X.k X.F b) = _ from Q.x_emb b, fix, UltraPower.map_diag]
    exact congrArg _ ((congrArg _ k).trans (inv _))
  · simp only [Function.comp, raise_mk, same, const, ← map_mul E.lim, ← map_sum E.lim, Finset.sum_fn] at unit
    obtain ⟨w, one⟩ := unit.exists_right_inv
    exact (E.norm _).trans (congrArg 𝓝 ((Laurent.rank_le_one _).antisymm (((congrArg (‖·‖) one).trans norm_one).ge.trans (rank_mul_le_left _ w)))).le
  rw [← norm_hom (ev.comp (moveHom A))]
  simp only [map_sum, map_mul, map_ev, hom_move, Large.Extension.up, E, ← UltraPower.map_comp_map]; rfl

end FormsAsCovers.Summit.Far.Halves
