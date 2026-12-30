import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.DeterminantBound

noncomputable section
namespace FormsAsCovers.Summit
open Filter Topology Grand Grand.Limit

namespace Diagonal.True
variable {P G : Type} [Divisors P] {l : Filter G} {ρ : G → P → P} {w u v : P → ℝ}

variable (l ρ w u) in
def HasConvexEnvelope : Prop := ∀ ε > 0, ∃ W, IsConvex W ∧ (∀ p, W p ≤ u p + ε * w p) ∧ ∀ᶠ g in l, ∀ p, u (ρ g p) ≤ W p

namespace HasConvexEnvelope

theorem add (a : HasConvexEnvelope l ρ w u) (b : HasConvexEnvelope l ρ w v) : HasConvexEnvelope l ρ w (u + v) := fun ε z => by
  obtain ⟨⟨_, a, x, h⟩, _, b, y, k⟩ := And.intro (a _ (half_pos z)) (b _ (half_pos z))
  exact ⟨_, Divisors.add_mem a b, fun p => by dsimp; linarith [x p, y p], (h.and k).mono fun _ h p => add_le_add (h.1 p) (h.2 p)⟩

theorem sup (a : HasConvexEnvelope l ρ w u) (b : HasConvexEnvelope l ρ w v) : HasConvexEnvelope l ρ w (u ⊔ v) := fun ε z => by
  obtain ⟨⟨_, a, x, h⟩, _, b, y, k⟩ := And.intro (a _ z) (b _ z)
  exact ⟨_, Divisors.sup_mem a b, fun p => (max_le_max (x p) (y p)).trans (max_add ..).ge, (h.and k).mono fun _ h p => max_le_max (h.1 p) (h.2 p)⟩

theorem smul (a : HasConvexEnvelope l ρ w u) (le : majorant ≤ w) {t : ℝ} (k : 0 ≤ t) : HasConvexEnvelope l ρ w (t • u) := fun ε z => by
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z t
  obtain ⟨_, a, x, h⟩ := a δ pos
  exact ⟨_, Divisors.smul_mem k a, fun p => by have := (majorant_pos p).trans_le (le p); dsimp; grw [x, ← small]; linarith,
    h.mono fun _ h p => mul_le_mul_of_nonneg_left (h p) k⟩

theorem limit (m : HasConvexEnvelope l ρ w majorant) (le : majorant ≤ w) (h : ∀ ε > 0, ∃ v, HasConvexEnvelope l ρ w v ∧ ∀ p, |u p - v p| ≤ ε * majorant p) : HasConvexEnvelope l ρ w u := fun ε z => by
  have pos := div_pos z three_pos
  obtain ⟨v, a, near⟩ := h _ pos
  refine (a.add (m.smul le pos.le) _ pos).imp fun W => .imp_right <| .imp (fun x p => (x p).trans ?_) fun h => h.mono fun g h p => le_trans ?_ (h p) <;> dsimp
  · linarith [abs_le.1 (near p), mul_le_mul_of_nonneg_left (le p) pos.le]
  linarith [abs_le.1 (near (ρ g p))]

theorem comp {Q : Type} [Divisors Q] {π : Q → P} {σ : G → Q → Q} {w'} (a : HasConvexEnvelope l ρ w u) (pulls : Exact.Pulls π) (same : ∀ g q, π (σ g q) = ρ g (π q))
    (le : ∀ q, w (π q) ≤ w' q) : HasConvexEnvelope l σ w' (u ∘ π) := fun ε z =>
  let ⟨_, c, x, h⟩ := a ε z; ⟨_, pulls c, fun q => (x _).trans (by grw [le]; rfl), h.mono fun _ h q => (congrArg u (same ..)).trans_le (h _)⟩

theorem line {d} {X : Model P d} (h : ∀ {u}, IsConvex u → HasConvexEnvelope l ρ X.weak u) {u} (c : IsConvex u) : HasConvexEnvelope l (fun g => Prod.map (ρ g) id) X.line.weak u := by
  have old {u} (c : IsConvex u) : HasConvexEnvelope l (fun g => Prod.map (ρ g) id) X.line.weak (u ∘ Prod.fst) :=
    (h c).comp (fun _ => FormsAsCovers.Near.Line.Gen.old) (fun _ _ => rfl) fun q => le_add_of_nonneg_right (abs_nonneg q.2)
  have unit (t : ℝ) : HasConvexEnvelope l (fun g => Prod.map (ρ g) id) X.line.weak (t • Prod.snd) := fun ε z =>
    ⟨_, FormsAsCovers.Near.Line.Gen.unit t, fun p => le_add_of_nonneg_right (mul_pos z (X.line.weak_pos p)).le, .of_forall fun _ _ => le_rfl⟩
  induction c with
  | old c => exact old c
  | unit t => exact unit t
  | add _ _ a b => exact a.add b
  | smul z _ a => exact a.smul X.line.le_weak z
  | sup _ _ a b => exact a.sup b
  | limit v _ near a =>
    exact limit ((congrArg (HasConvexEnvelope _ _ _) (by ext; simp [Line.majorant_eq, abs_eq_max_neg])).mp ((old Divisors.majorant_mem).add ((unit 1).sup (unit (-1)))))
      X.line.le_weak fun ε z => ⟨_, a ε z, near ε z⟩

end HasConvexEnvelope
end Diagonal.True

namespace Total
open FormsAsCovers.Graph NumberField Diagonal.True
open GaussianFoundations (Lin World)
open FormsAsCovers.Cover.Model (Special)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S)

theorem isConvex_of_below {W : T.P → ℝ} {M : ℝ} (le : ∀ p, W p ≤ M * majorant p) (h : ∀ ε > 0, ∃ F, IsConvex F ∧ ∀ p, F p ≤ W p ∧ W p ≤ F p + ε * weak p) : IsConvex W := by
  refine (T.places.convex_iff W).2 ⟨fun ε z => ?_, ?_⟩
  · obtain ⟨F, c, near⟩ := h _ (half_pos z)
    refine (((T.places.convex_iff F).1 c).1 _ (half_pos z)).imp fun Δ => .imp_right fun l p => ?_
    constructor <;> linarith [l p, near p, mul_pos z (majorant_pos p)]
  obtain ⟨F, c, near⟩ := h 1 one_pos
  obtain ⟨N, l⟩ := Divisors.exists_le c
  exact ⟨max M N, fun p => by rw [max_mul_of_nonneg _ _ (majorant_pos p).le]; have := near p; have := le p; have := l p; grind⟩

theorem envelops {α : Type} (i : α) {H} (c : IsConvex H) : HasConvexEnvelope (𝓝 (1 : α → Special n)) (fun g (p : T.P) => (g i)⁻¹ • p) weak H := fun ε z => by
  obtain ⟨A⟩ := T.counted.models.nonempty_of_neBot
  have const : Tendsto (fun (g : Special n) (_ : Unit) => g⁻¹) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (funext fun _ => inv_one)
  have near {H} (c : IsConvex H) {ε : ℝ} (z : 0 < ε) : ∀ᶠ g : Special n in 𝓝 1, ∀ p : T.P, H (g • p) ≤ H p + ε * weak p :=
    (const.eventually (IsBoundedNearIdentity.convex (X := A.model) (T.glides ()) c z)).mono fun g l p => sub_le_iff_le_add'.1 (inv_inv g ▸ le_of_abs_le (l p))
  have : LocallyCompactSpace (Special n) := ((isClosedEmbedding_restrictScalarsGL n).comp Matrix.SpecialLinearGroup.isClosedEmbedding_toGL).locallyCompactSpace
  obtain ⟨⟨C, -, bound⟩, M, M0, le⟩ := And.intro (T.exists_label_bound ()) c.isDivisor.exists_le
  obtain ⟨K, mem, sub, compact⟩ := local_compact_nhds ((near c z).and (const.eventually bound))
  have : Nonempty K := ⟨1, mem_of_mem_nhds mem⟩
  have above {g} (m : g ∈ K) (p : T.P) : H (g • p) ≤ ⨆ k : K, H (k.1 • p) := le_ciSup (f := fun k : K => H (k.1 • p)) ⟨_, Set.forall_mem_range.2 fun k => (sub k.2).1 p⟩ ⟨g, m⟩
  refine ⟨fun p => ⨆ k : K, H (k.1 • p), T.isConvex_of_below (M := M * C) (fun p => ciSup_le fun k => ?_) fun δ pos => ?_, fun p => ciSup_le fun k => (sub k.2).1 p,
    ((Continuous.tendsto' (f := fun g : α → Special n => (g i)⁻¹) (by fun_prop) 1 1 inv_one).eventually_mem mem).mono fun _ => above⟩
  · grw [le_of_abs_le (le _), mul_assoc, show majorant (k.1 • p) ≤ C * majorant p by simpa using ((sub k.2).2 p).1]
  obtain ⟨s, inside, cover⟩ := compact.elim_nhds_subcover (fun k => {g | ∀ p : T.P, H (g • p) ≤ H (k • p) + δ * weak p}) fun k _ =>
    (((continuous_const_mul k⁻¹).tendsto' k 1 (inv_mul_cancel k)).eventually (near (T.moves.convex k c) pos)).mono fun g l p => by simpa [mul_smul] using l p
  have ne : s.Nonempty := (Set.mem_iUnion₂.1 (cover (mem_of_mem_nhds mem))).imp fun _ h => h.1
  refine ⟨_, Finset.sup'_induction ne (fun k p => H (k • p)) (p := IsConvex) (fun _ a _ => Divisors.sup_mem a) fun k _ => T.moves.convex k c, fun p => ?_⟩
  rw [Finset.sup'_apply]
  refine ⟨s.sup'_le _ _ fun k m => above (inside k m) p, ciSup_le fun g => ?_⟩
  obtain ⟨k, m, l⟩ := Set.mem_iUnion₂.1 (cover g.2)
  exact (l p).trans (add_le_add (s.le_sup' (fun k => H (k • p)) m) le_rfl)

theorem envelops_twin {u} (c : IsConvex u) : HasConvexEnvelope (𝓝 1) (turn (T := T) ·⁻¹) Twin.weak u := by
  have pull {u} (i) (c : IsConvex u) : HasConvexEnvelope (𝓝 1) (turn (T := T) ·⁻¹) Twin.weak (u ∘ Twin.π i) :=
    (T.envelops i c).comp (fun _ => Twin.Cone.pull i) (fun _ _ => rfl) fun x => Finset.single_le_sum (fun j _ => (weak_pos (Twin.π j x)).le) (Finset.mem_univ i)
  have le : majorant ≤ Twin.weak (b := T.under) := fun _ => Finset.sum_le_sum fun _ _ => Meets.le_weak _
  induction c with
  | pull i c => exact pull i c
  | add _ _ a b => exact a.add b
  | smul z _ a => exact a.smul le z
  | sup _ _ a b => exact a.sup b
  | limit v _ near a =>
    exact .limit ((congrArg (HasConvexEnvelope _ _ _) (funext fun x => Fin.sum_univ_two fun i => majorant (Twin.π i x))).mpr
      ((pull 0 Divisors.majorant_mem).add (pull 1 Divisors.majorant_mem))) le fun ε z => ⟨_, a ε z, near ε z⟩

end Total

end FormsAsCovers.Summit
