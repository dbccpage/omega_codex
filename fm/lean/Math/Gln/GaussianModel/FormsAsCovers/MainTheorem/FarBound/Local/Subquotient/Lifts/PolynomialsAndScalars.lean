import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.BasisWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.RuleProperties

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Summit.Diagonal FormsAsCovers.Summit.Diagonal.Pairing FormsAsCovers.Summit.Far.Line Finset
open Grand.Limit (Divisors IsConvex)
open Words (length)

variable {P P' K Ψ V A α : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Fintype V]
  {S : Pairing X'} {ℓ : Link X X'} {Λ : Degrees K Ψ} {δ : ℓ.Lowering S Λ} {D₀ : P → ℝ} {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : S.Scene c} {H : (Summit.convex P).Convex}
  {μ : X.self.Fn →+* X.self.Fn} {𝓐 : Set S.E} [AddCommGroup A]

theorem closure_keeps {R : Type} [Ring R] [Module R A] (G : Gauge R) {U W : Submodule R A} {f : Module.End R A} (l : U ≤ W.comap f) : G.closure U ≤ (G.closure W).comap f :=
  Submodule.map_le_iff_le_comap.1 (le_iSup₂_of_le ((G.closure U).map f) (by rw [G.map_left, G.closure_left, G.eq_zero l]) le_rfl)

theorem exists_isBlur [Algebra ℚ 𝓢.R] [RamanujanBound.BigLength 𝓢.R] [Module 𝓢.R A] (δ : ℓ.Lowering S Λ) (M : Sheet A X H (valuesOf 𝓢)) {π : 𝓢.T.A →ₗ[𝓢.R] A}
    (onto : Function.Surjective π) (count : 𝓐.Countable) (poly : ∀ f ∈ 𝓐, ∃ D, f ∈ S.poly D D)
    (comm : ∀ ⦃D s⦄, s ∈ secs X D → (∃ D, S.x (ℓ.fn (μ s)) ∈ S.poly D D) ∧ ∀ v, π (S.x (ℓ.fn (μ s)) • v) = M.u s (π v))
    (stable : ∀ a, IsStable ℓ 𝓢 𝓐 ((M.row a).hi.comap π) ∧ IsStable ℓ 𝓢 𝓐 ((M.row a).lo.comap π)) :
    ∃ N : Sheet 𝓢.T.A X H (valuesOf 𝓢), (∀ J, IsBlur ℓ 𝓢 N μ J 𝓐) ∧ (∀ ⦃x y⦄ (f : x ⟶ y), N.rank f = M.rank f) ∧
      ∀ a, (N.row a).hi = (length (valuesOf 𝓢)).closure ((M.row a).hi.comap π) ∧ (N.row a).lo = (length (valuesOf 𝓢)).closure ((M.row a).lo.comap π) := by
  have null (W : Submodule 𝓢.R 𝓢.T.A) : Sheet.Equal (𝒱 := valuesOf 𝓢) ((length (valuesOf 𝓢)).closure W) W :=
    ⟨(Gauge.closure_left ..).trans (Gauge.eq_zero _ le_rfl), Gauge.eq_zero _ (Gauge.le_closure ..)⟩
  let u := (Module.toModuleEnd 𝓢.R (S := S.E) 𝓢.T.A).comp ((S.x.comp ℓ.fn).toRingHom.comp μ)
  have keeps {D s} (m : s ∈ secs X D) {U W : Submodule 𝓢.R A} (l : U ≤ W.comap (M.u s)) := closure_keeps (length (valuesOf 𝓢)) (U := U.comap π) (W := W.comap π) (f := u s)
    fun v i => (congrArg (· ∈ W) ((comm m).2 v)).mpr (l i)
  refine ⟨⟨u, .of u, fun a => ⟨_, _, ne_top_of_le_ne_top (M.row a).finite (((null ((M.row a).hi.comap π)).congr (null ((M.row a).lo.comap π))).trans_le
    (((length _).map_left ..).ge.trans ((length _).mono_left (Submodule.map_comap_le ..))))⟩, fun m => ⟨keeps m (M.sends m).hi, keeps m (M.sends m).lo⟩⟩,
    fun J => ⟨fun _ => rfl, count, fun a k => ⟨closure_keeps _ ((stable a).1 _ k), closure_keeps _ ((stable a).2 _ k)⟩,
      fun f m => δ.exists_undo J (count.union (f.image _).countable) ?_⟩,
    fun _ _ => Sheet.rank_congr _ π (fun _ _ m => (comm m).2) (fun a => ?_) fun _ => null _, fun _ => ⟨rfl, rfl⟩⟩
  · rintro _ (k | ⟨s, k, rfl⟩)
    exacts [poly _ k, (m s k).elim fun _ m => (comm m).1]
  simpa only [Submodule.map_comap_eq_of_surjective onto] using (null ((M.row a).hi.comap π)).map π

section
variable {deg : Fin 6 × V → P → ℝ} {cv : ∀ v, IsConvex (deg v + D₀)} (b : (δ.lattices cv).Basis) {t : Fin 6} {L : List (X.self.Fn × X'.self.Fn)}

theorem coords_wild [Algebra ℚ 𝓢.R] [RamanujanBound.BigLength 𝓢.R] {M : Sheet 𝓢.T.A X H (valuesOf 𝓢)} (h : IsBlur ℓ 𝓢 M μ b.J 𝓐) {θ : X.self.Cˣ} (undo) {s}
    (base : S.x (ℓ.fn (μ s)) = S.y (ℓ.fn (μ s))) (v x) : coords 𝓢 b v (b.wild 𝓢 (ℓ.fn (μ s)) x) = (h.corner (θ := θ) undo b.off b.n).u s (coords 𝓢 b v x) := funext fun i => by
  change b.coord 𝓢 _ _ = moveHom b.J (S.x (ℓ.fn (μ s))) • b.coord 𝓢 _ _
  rw [b.coord_wild, base, moveHom_apply, moveHom_apply, ← map_move _ _ (map_smul S.y)]

theorem send_onTwist [Algebra ℚ 𝓢.R] [RamanujanBound.BigLength 𝓢.R] [DecidableEq α] (k : Block α) : k.send (𝒱 := valuesOf 𝓢) (onTwist 𝓢 b t L) =
    (L.map fun p => (b.base 𝓢 (∑ j, b.act (t, j) (2, j) p.1)).compLeft _ * k.send (𝒱 := valuesOf 𝓢) (b.wild 𝓢 p.2)).sum := by
  induction L with
  | nil => simp [onTwist, Lattices.Basis.poly, Block.send]
  | cons p L ih =>
  rw [List.map_cons, List.sum_cons, ← ih]
  refine LinearMap.ext fun v => funext fun i => ?_
  cases i <;> simp [onTwist, Lattices.Basis.poly, Block.send, sum_add_distrib]

theorem commute_onTwist {i j s} (m : ∀ k, s ∈ secs X (deg (k, j) - deg (k, i))) (letters : ∀ v, ∀ p ∈ L, p.1 ∈ secs X (deg (2, v) - deg (t, v)))
    (apart : ∀ p ∈ L, Commute p.1 s ∧ ∀ k, b.act (k, i) (k, j) s ⫫ ev p.2) : Commute (onTwist 𝓢 b t L) (∑ k, b.base 𝓢 (b.act (k, i) (k, j) s)) := by
  classical
  have mul {u v} (v' w t) {s} (m : s ∈ secs X (deg v - deg u)) : b.act v' w t * b.act u v s = if v' = v then b.act u w (t * s) else 0 := by
    split_ifs with e; exacts [by rw [e]; exact b.frame.mul w t m, b.frame.orth _ _ s t e]
  induction L with
  | nil => simp [onTwist, Lattices.Basis.poly]
  | cons p L ih =>
  rw [show onTwist 𝓢 b t (p :: L) = b.base 𝓢 (∑ v, b.act (t, v) (2, v) p.1) * b.wild 𝓢 p.2 + onTwist 𝓢 b t L by simp [onTwist, Lattices.Basis.poly, sum_add_distrib, sum_mul]]
  refine .add_left (.mul_left ?_ (.sum_right _ _ _ fun k _ => (b.commute_wild 𝓢 ((apart p (.head _)).2 k)).symm)) (ih (letters · · <| .tail _ ·) (apart · <| .tail _ ·))
  rw [← map_sum]
  refine .map (show _ = _ from ?_) _
  simp [sum_mul_sum, mul _ _ _ (m _), mul _ _ _ (letters _ p (.head _)), ite_and, (apart p (.head _)).1.eq]

end

theorem poly_onPairs {G T : Type} {𝒱} [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) A] {W : Words.Pair A 𝒱} {e : T → _} {a : G → (RamanujanBound.Ops.mk (spaceOf W) e ⟶ ⟨spaceOf W, e⟩)}
    {ω : G → Module.End 𝒱.R A} (h : ∀ g, Sends W W (ω g) ∧ (a g).f = onPairs W W (ω g)) (y) :
    Sends W W (FreeRing.lift ω y) ∧ RamanujanBound.Ops.Hom.f (Lift.Worlds.poly a y) = onPairs W W (FreeRing.lift ω y) := by
  have s (x : W.ring) : Sends W W x.1 := ⟨x.2.1, x.2.2⟩
  let u := Sheet.onSpace W
  let v : End (RamanujanBound.Ops.mk (spaceOf W) e) →+* End (spaceOf W) := ⟨⟨⟨(·.f), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  let w : FreeRing G →+* W.ring := FreeRing.lift fun g => ⟨ω g, (h g).1.hi, (h g).1.lo⟩
  rw [show FreeRing.lift ω = W.ring.subtype.comp w from FreeRing.hom_ext (by simp [w])]
  exact ⟨s _, RingHom.congr_fun (show v.comp (Lift.Worlds.poly a) = u.comp w from FreeRing.hom_ext fun g => by simpa [w] using! (h g).2) y⟩

end FormsAsCovers.Summit.Far.Subquotient₃
