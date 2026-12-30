import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Square

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Grand Grand.Volume Grand.Place Grand.Toric FarHeightComposite FormsAsCovers.Graph FormsAsCovers.Graph.JointVariety FormsAsCovers.Period.Over
open Grand.Limit (IsConvex)
open scoped Grand.Volume

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Laurent.Products Ω] {k : SubField Ω} [Exact k] {H : Count.Sizes k} {φ : Count.Scaling k} {E : Type} [AddCommGroup E] [Module ℚ E]
  {u : E → ℕ → InvertibleMatrixClass Ω} (U : IsUnits φ H (hyperfilter ℕ) u) (S : ModeratePlaces (listed H) (hyperfilter ℕ))
include U

theorem scalarlike (ψ) : IsBoundedSelfAgreeing (listed H) (hyperfilter ℕ) (u ψ) := by
  choose s w using fun h => U.bounded (listed_mem h) ψ
  exact ⟨fun _ => InvertibleMatrixClass.over_top, (Finite.exists_le s).imp fun _ l h => (w h).mono (l h), fun h => by simpa using U.agrees_rep ψ _ (listed_mem h)⟩

theorem order_smul (t : ℚ) (ψ) : ∀ᵐ x ∂S.μ, S.order (u (t • ψ)) x = t • S.order (u ψ) x := by
  refine (exists_val (v := fun ψ => S.order (u ψ)) (s := {t • ψ, ψ}) (fun a b => ?_) (by simp)).mono fun x ⟨G, e⟩ => by rw [← e _ (by simp), ← e _ (by simp), map_rat_smul]
  filter_upwards [S.order_mul (scalarlike U a) (scalarlike U b), S.order_congr ((scalarlike U a).mul (scalarlike U b)) (fun _ => InvertibleMatrixClass.over_top) fun h => U.add (listed_mem h) a b]
    with x p q using q.trans p

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [Subsingleton (NumberField.InfinitePlace (Fld n))] {𝓖 : Setting L n} {𝓗 : Setting L (base n)}
  {𝓒 : Powers.Factor} {f : (ℕ →₀ ℝ) →+ 𝓒.E} (J : Total 𝓖 𝓗 𝓒 f) {t : Set (ℕ →₀ ℝ)}

theorem livesOn_of_moderate {T : Set (Val (Wide n))} (ct : t.Countable)
    (holds : ∀ S : ModeratePlaces (listed 𝓒.H) (hyperfilter ℕ), ∀ᵐ x ∂S.μ, ∀ G : Val (Wide n), (∀ χ ∈ t, G (0, χ) = S.order (𝓒.u (f χ)) x) → G ∈ T) : LivesOn J.numbers T := by
  obtain ⟨R⟩ := J.nonempty_room
  have x (φ : Wide n) := 𝓖.isUnits.agrees_rep (-φ.1.1)
  have y (φ : Wide n) := 𝓗.isUnits.agrees_rep (-φ.1.2)
  have z (φ : Wide n) := 𝓒.isUnits.agrees_rep (f (-φ.2))
  have mul {a b x y} (e : Laurent.UltraPower.mk (hyperfilter ℕ) a = R.j.hom x) (e' : Laurent.UltraPower.mk _ b = R.j.hom y) :
      Laurent.UltraPower.mk _ (a * b) = R.j.hom (x * y) := by rw [map_mul, map_mul, e, e']
  have eq (φ) := mul (mul ((J.holds_left.exists_orders R _).1 (x φ)) ((J.holds_right.exists_orders R _).1 (y φ))) ((J.holds_third.exists_orders R _).1 (z φ))
  have mono (φ) := J.monos.mul (J.monos.mul (J.mono_left (x φ)) (J.mono_right (y φ))) (J.mono_third (z φ))
  refine livesOn_of_ambient Joined.two_mul_frank R.polytope R.nonneg R.big R.dense (fun φ => ?_)
    (fun φ => R.sec (isPolytope_lin φ) (eq φ) (.of_mono (mono φ) (by simp))) fun μ _ mod s count => ?_
  · obtain ⟨b, -, i, -⟩ := J.monos.inv (mono φ)
    exact (QuaternionForms.SubAux.isUnit_map R.j.hom).1 (eq φ ▸ .of_mul_eq_one _ (map_mul_eq_one _ i))
  replace mod : R.Moderate 1 μ := by simpa [Room.Moderate, IsModerate] using mod
  obtain ⟨-, _, -, h⟩ := J.holds_third.exists_orders R 𝓒.isUnits
  obtain ⟨-, S, g, lim, pure⟩ := h 1 one_pos μ mod
  filter_upwards [J.ae_pair R mod (count.image (-·.1)), J.ae_third R mod ((count.image fun φ => f (-φ.2)).union (ct.image f)), (ae_ball_iff count).2 fun φ _ =>
    (mod.ae_finite (R.lim (ops J.left fun i => (𝓖.u (-φ.1.1) i).rep))).and <| (mod.ae_finite (R.lim (ops J.right fun i => (𝓗.u (-φ.1.2) i).rep))).and <|
      mod.ae_finite (R.lim (ops J.third fun i => (𝓒.u (f (-φ.2)) i).rep)), lim.eventually (holds S), (ae_ball_iff ct).2 fun χ _ => pure (𝓒.isUnits.agrees_rep (f χ))]
    with p ⟨c, v⟩ ⟨G, w⟩ fin holds pure
  refine ⟨c.val.coprod (G.comp f), holds _ fun χ m => by simpa using (w _ (.inr ⟨χ, m, rfl⟩)).mean_pure.symm.trans (pure χ m).mean_pure, fun φ m => ?_⟩
  obtain ⟨i, j, k⟩ := fin φ m
  rw [(special p).map_mul (mul_mem i j) k, (special p).map_mul i j, ← map_neg]
  exact ((v _ ⟨φ, m, rfl⟩).1.mul (v _ ⟨φ, m, rfl⟩).2).mul (w _ (.inl ⟨φ, m, rfl⟩))

variable {J} in
theorem almost_of_moderate {P : Type} [Meets (2 * frank n - 1) P] {x : P → _} {T} (r : Period.Over.Realises x J.numbers T) {ι : Type} [Countable ι] [Nonempty ι]
    {Δ : ι → Val (Wide n) → ℝ} (toric : ∀ i, IsToric (Δ i)) (ct : t.Countable) (holds : ∀ S : ModeratePlaces (listed 𝓒.H) (hyperfilter ℕ), ∀ᵐ x ∂S.μ, ∀ G : Val (Wide n),
      (∀ χ ∈ t, G (0, χ) = S.order (𝓒.u (f χ)) x) → ∀ ε > 0, ∃ i, Δ i G ≤ ε) : ∀ᶠ p in almost P, ∀ ε > 0, ∃ i, Δ i (val (x p)) ≤ ε := by
  obtain ⟨e, onto⟩ := exists_surjective_nat ι
  let D : ℕ → Val (Wide n) → ℝ := Nat.rec (Δ (e 0) ⊔ 0) fun k D => D ⊓ (Δ (e k) ⊔ 0)
  have good (k) : IsToric (D k) ∧ 0 ≤ D k := k.rec ⟨(toric _).sup .zero, le_sup_right⟩ fun _ h => ⟨h.1.inf ((toric _).sup .zero), le_inf h.2 le_sup_right⟩
  have anti : Antitone D := antitone_nat_of_succ_le fun _ => inf_le_left
  have bdd (G) : BddBelow (Set.range (D · G)) := ⟨0, Set.forall_mem_range.2 fun k => (good k).2 G⟩
  suffices ∀ᶠ p in almost P, ⨅ k, D k (val (x p)) ≤ 0 from this.mono fun p l ε pos => by
    by_contra! no
    exact pos.not_ge (le_trans (le_ciInf fun k => k.rec (le_max_of_le_left (no _).le) fun _ h => le_min h (le_max_of_le_left (no _).le)) l)
  refine almost_nonpos fun H poly ε pos => ?_
  have shape (i) : ∃ Δ, IsPolytope Δ ∧ H i = fun p => Δ (val (x p)) := by
    obtain ⟨s, n, u, e⟩ := poly i
    choose! ψ k using fun v m => (r.mem_units v).1 (u v m)
    exact ⟨_, .fun_finsetSup' n fun v _ => isPolytope_unit (ψ v), funext fun p => (e p).trans (Finset.sup'_congr n rfl fun v m => (congrFun (k v m) p).symm)⟩
  choose Q q eq using shape
  obtain ⟨k, small⟩ := ((livesOn_of_moderate J ct holds (good · |>.1) (good · |>.2) anti (fun G h => tendsto_order.2 ⟨fun _ l => .of_forall fun k => l.trans_le ((good k).2 G),
    fun δ p => let ⟨k, l⟩ := onto.exists.1 (h _ (half_pos p)); (eventually_ge_atTop (k + 1)).mono fun _ le =>
      ((anti le).trans inf_le_right G).trans_lt (max_lt (by linarith) p)⟩) (prod_mem (t := .univ) fun i _ => of_mem_nef (q i))).eventually_le_const pos).exists
  refine ⟨fun p => D k (val (x p)), ?_, fun _ => (good k).2 _, fun _ => ciInf_le (bdd _) k, le_trans (le_of_eq ?_) small⟩
  · have convex {Δ} : IsPolytope Δ → IsConvex fun p => Δ (val (x p)) :=
      fun ⟨_, h, e⟩ => e ▸ .sup' h (f := fun φ p => val (x p) φ) fun φ _ => .of_unit ((r.mem_units _).2 ⟨φ, rfl⟩)
    obtain ⟨_, _, a, b, e⟩ := (good k).1
    exact e ▸ (convex a).isDivisor.sub (convex b).isDivisor
  · simpa [Fin.prod_univ_succ, eq] using r.computes (D := Fin.cons (D k) Q) (Fin.cases (good k).1 fun i => (q i).toric)

end FormsAsCovers.Cover.Hartogs
