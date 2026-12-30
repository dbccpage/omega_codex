import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ThickPointRank
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Main

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Blur.Thick FormsAsCovers.Blur.Thick.Ladder
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.True (ground)
open FormsAsCovers.Blur.Contact (value)
open FormsAsCovers.Blur.Dense (SquareField SameFibre Thin)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

section
variable {k F Q V : Type} [OpField k] [OpField F] [OpField Q] [Consts k F] [Consts F Q] [VField V] {x : F →ₒ Q} {X Y : F →ₒ V}

theorem poly_induction {p : poly x → Prop} (a : ∀ s, p (px x s)) (b : ∀ s, p (py x s)) (add : ∀ g h, p g → p h → p (g + h)) (mul : ∀ g h, p g → p h → p (g * h))
    (h) : p h := Subring.closure_induction (p := fun g m => p ⟨g, m⟩) (by rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩); exacts [a s, b s]) ((py x).map_zero ▸ b 0 : p 0)
  ((py x).map_one ▸ b 1 : p 1) (fun _ _ _ _ => add _ _) (fun _ _ k => by simpa using! mul _ _ (b (-1)) k) (fun _ _ _ _ => mul _ _) h.2

theorem exists_valued (same : ∀ c, x (emb k F c) = emb F Q (emb k F c)) (same' : ∀ c, X (emb k F c) = Y (emb k F c)) (spec : ∀ a b, ‖X a * Y b‖ ≤ ‖x a * emb F Q b‖)
    (near : ∀ (a : F) (T : Set Site), T.Countable → a ∈ closure (span kᵐᵒᵖ {b : F | Lies Tᶜ b})) : ∃ z : poly x →+* V, ∀ s, z (px x s) = X s ∧ z (py x s) = Y s := by
  let S := (polys x (emb F Q) X Y).topologicalClosure
  have gen (a b) : (x a * emb F Q b, X a * Y b) ∈ S := subset_closure (mem_polys a b)
  have keeps {g} (h : ∀ a b, (x a * emb F Q b, X a * Y b) * g ∈ S) : ∀ r ∈ S, r * g ∈ S := AddSubgroup.topologicalClosure_minimal _ (t := S.comap (.mulRight g))
    (by rintro _ ⟨ι, _, a, b, rfl⟩; rw [prod_mk_sum]; exact sum_mem fun i _ => h (a i) (b i)) (isClosed_closure.preimage (continuous_mul_const g))
  have (h : poly x) : ∃ w, ∀ r ∈ S, r * (h.1, w) ∈ S := by
    refine poly_induction (p := fun h => ∃ w, ∀ r ∈ S, r * (h.1, w) ∈ S) (fun s => ⟨X s, keeps fun a b => ?_⟩) (fun s => ⟨Y s, keeps fun a b => by simpa [mul_assoc] using gen a (b * s)⟩)
      (fun _ _ ⟨v, a⟩ ⟨w, b⟩ => ⟨v + w, fun r m => (mul_add r .. ▸ add_mem (a r m) (b r m) :)⟩) (fun _ _ ⟨v, a⟩ ⟨w, b⟩ => ⟨v * w, fun r m => (mul_assoc r .. ▸ b _ (a r m) :)⟩) h
    obtain ⟨T, n, l⟩ := exists_lies b
    refine closure_minimal (t := {s | (x a * emb F Q b, X a * Y b) * (x s, X s) ∈ S}) (fun s m => ?_) (isClosed_closure.preimage (by fun_prop)) (near s T n)
    obtain ⟨_, c, u, rfl⟩ := Submodule.mem_span_set'.1 m
    rw [mem_setOf, map_sum, map_sum, prod_mk_sum, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have ap := l.apart (u i).2 disjoint_compl_right
    simpa [same, same', mul_assoc, (x.apart ((emb F Q).apart ap).symm).commute.left_comm, (X.apart (Y.apart ap).symm).commute.left_comm]
      using gen (a * u i) (b * emb k F (c i).unop)
  choose z h using this
  have mem (g : poly x) : (g.1, z g) ∈ S := by simpa using h g _ (gen 1 1)
  have eq {g : poly x} {w} (m : (g.1, w) ∈ S) : z g = w := by
    simpa [sub_eq_zero] using closure_minimal (t := {r : Q × V | ‖r.2‖ ≤ ‖r.1‖}) (fun _ => norm_le_of_mem same same' spec) 
      (isClosed_le continuous_snd.norm continuous_fst.norm) (S.sub_mem (mem g) m)
  exact ⟨.mk' ⟨⟨z, eq (by simpa using gen 1 1)⟩, fun a b => eq (h b _ (mem a))⟩ fun a b => eq (S.add_mem (mem a) (mem b)),
    fun s => ⟨eq (by simpa using gen s 1), eq (by simpa using gen 1 s)⟩⟩

theorem copy_valued {R : Type} [OpField R] {X Y : F →ₒ R} {z : poly x →+* R} (e : ∀ s, z (px x s) = X s ∧ z (py x s) = Y s) {g : 𝔖} {a b : poly x} (h : g • a.1 = b) :
    g • z a = z b := by
  obtain ⟨c, p, q⟩ := poly_induction (p := fun a : poly x => ∃ c : poly x, g • a.1 = c.1 ∧ g • z a = z c) (fun s => ⟨px x (g • s), by simp [e]⟩) (fun s => ⟨py x (g • s), by simp [e]⟩)
    (fun _ _ ⟨c, p⟩ ⟨d, q⟩ => ⟨c + d, by simp [p, q]⟩) (fun _ _ ⟨c, p⟩ ⟨d, q⟩ => ⟨c * d, by simp [p, q]⟩) a
  rw [q, Subtype.ext (p.symm.trans h)]

theorem Valued.move (t : Valued x) (J) (a : poly x) : t.z ⟨_, move_mem x J a.2⟩ = move J (t.z a) := by
  obtain ⟨g, e⟩ := exists_move_eq J (a.1, t.z a)
  rw [move_pair, Prod.smul_mk, Prod.mk.injEq] at e
  exact (e.2.trans (t.copy e.1.symm)).symm

theorem Valued.thin_corner (t : Valued x) {θ γ} {N : Set (poly x)} (h : Thin θ γ (t.z '' N)) {J : Site ↪ Site} {p : F} (off : Lies (range J)ᶜ p) {u}
    (m : u ∈ multiples (poly x) ((QuaternionForms.move J · * emb F Q p) '' (Subtype.val '' N))) : ∃ g : poly x, g = u ∧ rks θ (t.z g) ≤ γ * ‖p‖ := by
  have ap (a : t.V) : QuaternionForms.move J a ⫫ t.z (py x p) :=
    (lies_move J (Nominal.lies a)).apart (off.of fun _ e => t.copy (by simp [-map_smul, ← map_smul, e])) (disjoint_compl_right.mono_left (image_subset_range ..))
  obtain ⟨g, m, e⟩ := (AddSubgroup.closure_le ((multiples ⊤ ((fun a : poly x => ⟨_, move_mem x J a.2⟩ * py x p) '' N)).map (poly x).subtype.toAddMonoidHom)).2
    (by rintro _ ⟨_, ⟨_, ⟨a, i, rfl⟩, rfl⟩, b, j, rfl⟩; exact ⟨_, mul_mem_multiples (b := ⟨b, j⟩) (mem_image_of_mem _ i) trivial, rfl⟩) m
  obtain ⟨w, n, h⟩ := h
  refine ⟨g, e, (thin_multiples t.int ⟨QuaternionForms.move J w * t.z (py x p), ?_, forall_mem_image.2 (forall_mem_image.2 fun a i => ?_)⟩).rks_le (mem_image_of_mem _ m)⟩
  · grw [(ap w).rank_mul, ← t.z.comp_apply, norm_hom, ← moveHom_apply, norm_hom, n]
  obtain ⟨b, l⟩ := h _ ⟨a, i, rfl⟩
  refine ⟨QuaternionForms.move J b, ?_⟩
  grw [map_mul, t.move, ← (ap b).commute.right_comm, ← sub_mul, rks_mul_int_le (t.int _)]
  simp only [← moveHom_apply, ← map_mul, ← map_sub]; rwa [moveHom_apply, QuaternionForms.move, rks_smul]

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {β : Set (Blur.Diagonal.Label n)}

local notation "𝔽" => Op (Sht (matrices L) n)

abbrev Legs (𝓖 : Grand.Setting L n) : Type := Op (ground 𝓖).k.lin

abbrev sqX (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n] := OpHom.ofFEmb (SquareField.fst L n)

scoped instance : Consts 𝔽 (Op (SquareField L n)) := ⟨.ofFEmb (SquareField.snd L n)⟩

theorem isPair_sq (𝓖 : Grand.Setting L n) : IsPair (Legs 𝓖) (sqX L n).toRingHom (emb 𝔽 _).toRingHom := by
  refine ⟨same_const SquareField.isSquare.same, free_hom _, fun {z ω r} p rich c => ?_⟩
  obtain ⟨Z, best, fix⟩ := Blur.True.exists_fixed_best (ground 𝓖).k (.ofFEmb (SquareField.snd L n)) (sqX L n z) (inv_pos.2 p).le
  obtain ⟨a, e⟩ := Volume.exists_range (ground 𝓖).k (N := Z) <| Blur.Dense.legFunctions_iff.2 fun γ => fix _ fun c => by
    have same (γ) : SameFibre (L := L) (.id _) (Sht.act _ (resGL n (RamanujanBound.Cusp.global γ))) := fun _ _ _ m => (Blur.Dense.legFunctions_iff.1 m γ).symm
    obtain ⟨φ, h⟩ := Ladder.exists_lift (SquareField.isSquare.comp (τ := .id _) rfl (by ext; simp) (same γ) (same γ⁻¹) fun m => ⟨m, m⟩)
    rw [← φ.rank_map (sqX L n z * OpHom.ofFEmb (SquareField.snd L n) c), map_mul, (h _).1, (h _).2]; simp only [OpHom.ofFEmb_comp (SquareField.snd L n), OpHom.comp_apply]; rfl
  have := mul_le_mul_of_nonneg_left (best _ c e) p.le
  rw [← same_const SquareField.isSquare.same, ← map_mul] at this
  simp only [OpHom.rank_map, mul_add, mul_inv_cancel_left₀ p.ne'] at this
  show _ ≤ ‖sqX L n z * OpHom.ofFEmb (SquareField.snd L n) c‖; linarith [rich a]

theorem exists_touch (t : Touch L n) : ∃ z : poly (sqX L n) →+* t.E, ∀ s, z (px _ s) = Embed.values t.y s ∧ z (py _ s) = Embed.values t.x s := by
  obtain ⟨𝓖⟩ : Nonempty (Grand.Setting L n) := inferInstance
  refine exists_valued (k := Legs 𝓖) (same_const SquareField.isSquare.same) (fun c => congrArg (ofOp t.E) (same_const t.same c)) (fun a b => ?_) fun a T c =>
    Metric.mem_closure_iff.2 fun ε q => (exists_near_single 𝓖 a c (half_pos q)).imp fun _ => .imp_right fun l => by rw [dist_eq_norm]; linarith
  refine le_of_eq_of_le ?_ ((SquareField.isSquare.excess_le_excess_generic t.same b.range a.ker).trans (norm_mul_eq_excess ..).ge)
  rw [← norm_mul_eq_excess, ← (ofOp t.E).rank_map, map_mul]; rfl

abbrev touch (t : Touch L n) : Valued (sqX L n) := have e := (exists_touch t).choose_spec
  ⟨t.E, (exists_touch t).choose, poly_induction (fun s => (e s).1 ▸ (Embed.exact_y t).v_nonneg s) (fun s => (e s).2 ▸ t.isContact.right.v_nonneg s)
    (fun _ _ a b => by rw [map_add]; exact (𝒪.mk _ a + 𝒪.mk _ b).v_nonneg) fun _ _ a b => by rw [map_mul]; exact v_mul_nonneg a b, copy_valued e⟩

@[simp] theorem touch_value_firstPoint (t : Touch L n) (s) : (touch t).z (px _ s) = value t.y s := ((exists_touch t).choose_spec s).1
@[simp] theorem touch_value_secondPoint (t : Touch L n) (s) : (touch t).z (py _ s) = value t.x s := ((exists_touch t).choose_spec s).2

def touches (L : Lin) [World L] [Arith L] (β : Set (Blur.Diagonal.Label n)) : Set (Valued (sqX L n)) := touch '' {t | t.label ∈ β}

theorem eventually_congruent (a : 𝔽) {ε : ℝ} (p : 0 < ε) : ∀ᶠ t in atTop, ∀ᶠ β in (𝓝 1).smallSets, ∀ θ > 0, Congruent (touches L β) (θ / t) ε (flow θ a) := by
  filter_upwards [congruent a p, eventually_gt_atTop 0] with t h z
  refine (eventually_smallSets_forall.2 h).mono fun β h θ q => forall_mem_image.2 fun c m => (h _ m c rfl θ q).rks_le (mem_range.2 ⟨(), ?_⟩)
  show value c.y (flow _ (flow t a)) - ∑ _ : Unit, value c.y (flow _ 1) * value c.x (flow _ (flow t a)) = _
  rw [Fintype.sum_unique, map_one, map_one, one_mul, flow_mul (div_pos q z) z, div_mul_cancel₀ _ z.ne', map_sub, touch_value_firstPoint, touch_value_secondPoint]

theorem mean_le {μ : Law L n} (w : μ.Within β) {f g h : ∀ t : Touch L n, t.E} {s r u : ℝ} (a b c : ℝ)
    (l : ∀ t, t.label ∈ β → rks s (f t) ≤ a + b * rks r (g t) + c * rks u (h t)) :
    μ.mean (rks s <| f ·) ≤ a + b * μ.mean (rks r <| g ·) + c * μ.mean (rks u <| h ·) :=
  have lim (s f) := Embed.tendsto_mean μ (Embed.bdd_rks s f)
  le_of_tendsto_of_tendsto (lim s f) ((((lim r g).const_mul b).const_add a).add ((lim u h).const_mul c)) <| Eventually.mono w fun z k =>
    (Finset.expect_le_expect fun i _ => l _ (k i)).trans_eq (by simp [Finset.expect_add_distrib, Finset.mul_expect])

open Classical in
def meanRank (μ : Law L n) (s : ℝ) (a : Op (SquareField L n)) : ℝ := if m : a ∈ poly (sqX L n) then μ.mean fun t => rks s ((touch t).z ⟨a, m⟩) else 0

theorem meanRank_eq (μ : Law L n) (s) (a : poly (sqX L n)) : meanRank μ s a = μ.mean fun t => rks s ((touch t).z a) := dite_eq_left a.2

theorem meanRank_le (μ : Law L n) (f g h : poly (sqX L n)) (s r u a b c : ℝ)
    (l : ∀ t : Valued (sqX L n), rks s (t.z f) ≤ a + b * rks r (t.z g) + c * rks u (t.z h)) : meanRank μ s f ≤ a + b * meanRank μ r g + c * meanRank μ u h := by
  simp only [meanRank_eq]; exact mean_le (β := univ) (.of_forall (by simp)) a b c fun t _ => l (touch t)

abbrev Depths.of {F Q : Type} [OpField F] [OpField Q] [Consts F Q] {x : F →ₒ Q} (ν : ℝ → Q → ℝ) (h : ∀ (f g h : poly x) (s r u a b c : ℝ),
    (∀ t : Valued x, rks s (t.z f) ≤ a + b * rks r (t.z g) + c * rks u (t.z h)) → ν s f ≤ a + b * ν r g + c * ν u h) : Depths x where
  ν := ν
  mono {s r a} m l := by simpa using h ⟨a, m⟩ ⟨a, m⟩ 0 s r 0 0 1 0 fun t => by simpa using rks_mono _ l
  zero s := by simpa using h 0 0 0 s 0 0 0 0 0
  copy s J a m := by simpa using h ⟨a, m⟩ ⟨_, move_mem x J m⟩ 0 s s 0 0 1 0 fun t => by rw [t.move J ⟨a, m⟩]; simp [move]
  add s a b m k := by simpa using h (⟨a, m⟩ + ⟨b, k⟩) ⟨a, m⟩ ⟨b, k⟩ s s s 0 1 1 fun t => by rw [map_add]; simp [rks_add_le]
  left s a b m k := by simpa using h (⟨a, m⟩ * ⟨b, k⟩) ⟨b, k⟩ 0 s s 0 0 1 0 fun t => by rw [map_mul]; simp [rks_int_mul_le, t.int]
  right s a b m k := by simpa using h (⟨a, m⟩ * ⟨b, k⟩) ⟨a, m⟩ 0 s s 0 0 1 0 fun t => by rw [map_mul]; simp [rks_mul_int_le, t.int]
  cancel {p g a} s r z m k idem off d := (h ⟨a, k⟩ ⟨g, m⟩ (⟨g, m⟩ * ⟨a, k⟩) s r (s + r) ‖p‖ (-‖p‖) 1 fun t => by
    have ap := t.apart (a := py x p) (b := ⟨g, m⟩) ((emb F Q).apart off)
    have e : t.z (py x p) * t.z ⟨a, k⟩ = t.z ⟨a, k⟩ :=
      (map_mul ..).symm.trans (congrArg t.z (Subtype.ext (by obtain ⟨w, e⟩ := d; simp only [Subring.coe_mul, val_secondPoint, e, ← mul_assoc, ← map_mul, idem])))
    have := rks_sylvester r s (t.z (py x p) * t.z ⟨g, m⟩ + (1 - t.z (py x p)) * 1) (t.z ⟨a, k⟩)
    rw [rks_mix (by rw [← map_mul, ← map_mul, idem]) (t.int _) ap Apart.one.symm, add_mul, mul_one, one_sub_mul _ (t.z _), ap.commute.eq, mul_assoc, e, sub_self, add_zero,
      ← t.z.comp_apply, norm_hom, rks_one, ite_eq_left z, add_comm r] at this
    rw [map_mul]; linarith).trans_eq (by rw [Subring.coe_mul]; ring)

abbrev depths (μ : Law L n) : Depths (sqX L n) := .of _ (meanRank_le μ)

theorem isSlight_of_thin {μ : Law L n} (w : μ.Within β) {γ} {N : Set (poly (sqX L n))} (h : ∀ t ∈ touches L β, Thin 1 γ (t.z '' N)) :
    (depths μ).IsSlight γ (Subtype.val '' N) := by
  refine ⟨Subtype.coe_image_subset .., fun J p _ off u m => ?_⟩
  obtain ⟨s, k⟩ := Eventually.exists w
  obtain ⟨g, rfl, -⟩ := Valued.thin_corner _ (h _ ⟨_, k 0, rfl⟩) off m
  refine (meanRank_eq ..).trans_le ((mean_le (g := 0) (h := 0) (r := 0) (u := 0) w (γ * ‖p‖) 0 0 fun t k => ?_).trans_eq (by ring))
  obtain ⟨f, e, l⟩ := Valued.thin_corner _ (h _ ⟨_, k, rfl⟩) off m
  rw [← Subtype.ext e]; linarith

end FormsAsCovers.Summit.Diagonal.True
