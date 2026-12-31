import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ProductThickPoint
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Defs

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {Ω L F I : Type} [OpField Ω] [OpField L] [OpField F] [Consts L F] [Consts Ω F] [Countable I] {ε δ C μ : ℝ}

variable (L F) in
structure Amalgam where
  G : Type
  [field : OpField G]
  [consts : Consts F G]
  swaps : Swaps (range (emb F G <| emb L F ·))
  x : F →ₒ G
  agree (a : L) : x (emb L F a) = emb F G (emb L F a)
  shadow (S : Finset F) (t : F) : ∃ b : L, ‖b‖ = ‖t‖ ∧ ∀ s ∈ S, ‖s * emb L F b‖ ≤ ‖x s * emb F G t‖

attribute [instance] Amalgam.field Amalgam.consts

theorem shadow_of_point {U : Ultrafilter I} {Ψ : F →ₒ UltraPower F U} (fix : ∀ a, Ψ (emb Ω F a) = .diag U (emb Ω F a)) {s : Set F}
    (h : ∀ a ∈ s, Ψ a ∈ range (UltraPower.map U (emb Ω F))) {S : Set F} (f : S.Finite) (sub : S ⊆ field (range (emb Ω F) ∪ s)) (t : F) :
    ∃ b : Ω, ‖b‖ = ‖t‖ ∧ ∀ a ∈ S, ‖a * emb Ω F b‖ ≤ ‖Ψ a * .diag U t‖ := by
  refine (exists_shadow_lim (emb Ω F) ((f.image Ψ).countable.preimage (UltraPower.map U (emb Ω F)).injective) t).imp fun b => .imp_right fun l a m => ?_
  obtain ⟨w, (e : UltraPower.map U (emb Ω F) w = Ψ a)⟩ := field_le ((isSub_range (UltraPower.map U (emb Ω F)).toRingHom).comap Ψ.toRingHom)
    (union_subset (range_subset_iff.2 fun a => ⟨.diag U a, by simp [fix]⟩) h) (sub m)
  grw [← e, ← l w ⟨a, m, e.symm⟩, ← Ψ.rank_map, ← (UltraPower.map U (emb Ω F)).rank_map, map_mul, map_mul, e, fix, UltraPower.map_diag]

theorem Product.nonempty_amalgam {k F₀ ι : Type} [OpField k] [OpField F₀] [Consts k F₀] [Serves L F] (T : Product k F₀ L F ι) {U : Ultrafilter I}
    {Ψ : F →ₒ UltraPower F U} (fix : ∀ a, Ψ (emb L F a) = .diag U (emb L F a)) (h : ∀ s ∈ range T.z ∪ ⋃ i, range (T.f i), Ψ s ∈ range (UltraPower.map U (emb L F))) :
    Nonempty (Amalgam L F) := by
  obtain ⟨G, _, _, ι, _, -, -, lift⟩ := exists_serves ((UltraPower.diag U).comp (emb L F))
  obtain ⟨⟨x, a, b⟩, y, c, d⟩ := And.intro (lift F Ψ fix) (lift F (UltraPower.diag U) fun _ => rfl)
  let _ : Consts F G := ⟨y⟩
  exact ⟨G, (swaps_range L G).mono (range_subset_iff.2 fun t => ⟨t, d t⟩), x, fun t => (b t).trans (d t).symm, fun S t =>
    (shadow_of_point fix h S.finite_toSet (by simp [← union_assoc, T.top]) t).imp fun _ => .imp_right fun l s m => (l s m).trans_eq (by rw [← a, ← c, ← map_mul, ι.rank_map]; rfl)⟩

theorem exists_place {α β : Type} [MulAction 𝔖 α] [MulAction 𝔖 β] [Nominal α] [Nominal β] (a : α) (b : β) {T : Set Site} (c : T.Countable) :
    ∃ γ g : 𝔖, Lies Tᶜ (γ • b) ∧ a ⫫ γ • b ∧ g • a = move TestsBoundedBy.even a ∧ g • γ • b = move TestsBoundedBy.odd b := by
  obtain ⟨A, n, l⟩ := exists_lies a
  obtain ⟨γ, off⟩ := exists_copy_off b (c.union n)
  have ap := l.apart off (disjoint_compl_right.mono_left subset_union_right)
  obtain ⟨⟨u, e⟩, v, o⟩ := And.intro (exists_move_eq TestsBoundedBy.even a) (exists_move_eq TestsBoundedBy.odd b)
  obtain ⟨g, x, y⟩ := ap.exists_glue (g := u) (h := v * γ⁻¹) <| by
    rw [mul_smul, inv_smul_smul, ← e, ← o]
    exact (lies_move _ l).apart (lies_move _ (Nominal.lies b)) (disjoint_halves.mono (image_subset_range ..) (image_subset_range ..))
  exact ⟨γ, g, off.mono (by simp), ap, x.trans e.symm, by rw [y, o, mul_smul, inv_smul_smul]⟩

theorem move_apply {ι α : Type} [Finite ι] [MulAction 𝔖 α] [Nominal α] (J) (a : ι → α) (i) : move J a i = move J (a i) := map_move J (fun a : ι → α => a i) (fun _ _ => rfl) a

namespace Amalgam

variable (S : Amalgam L F) (P : Rep L F) {g h : S.G} {r r' : P.R} {N M : Set S.G}

abbrev y : F →ₒ S.G := emb F S.G

instance : Serves F S.G := (S.swaps.mono (range_comp_subset_range ..)).serves (.id _)

abbrev change : Change L F F S.G :=
  ⟨emb L F, S.x, S.agree, fun t s _ q => (S.shadow s t).imp fun _ h => ⟨by linarith, fun a m => by linarith [h.2 a m]⟩⟩

def values : AddSubgroup (S.G × P.R) where
  carrier := {r | ∃ (ι : Type) (_ : Fintype ι) (a b : ι → F), (∑ i, S.x (a i) * S.y (b i), ∑ i, P.e (a i) * P.c (b i)) = r}
  zero_mem' := ⟨Empty, inferInstance, 0, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨ι, _, a, b, rfl⟩ ⟨κ, _, c, d, rfl⟩; exact ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d, by simp⟩
  neg_mem' := by rintro _ ⟨ι, _, a, b, rfl⟩; exact ⟨ι, ‹_›, -a, b, by simp⟩

def Slight (ε : ℝ) (N : Set S.G) : Prop := ∀ M : Finset S.G, ↑M ⊆ N → ∃ w : P.R, ‖w‖ ≤ ε ∧ ∀ g ∈ M, ∃ r, (g, w * r) ∈ S.values P

variable {S P}

theorem mem_values (a b) : (S.x a * S.y b, P.e a * P.c b) ∈ S.values P := ⟨Unit, inferInstance, fun _ => a, fun _ => b, by simp⟩

theorem mul_values (s t) : (g, r) ∈ S.values P → (S.x s * g * S.y t, P.e s * r * P.c t) ∈ S.values P := by
  rintro ⟨ι, _, a, b, ⟨⟩⟩; exact ⟨ι, ‹_›, (s * a ·), (b · * t), by simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]⟩

theorem exists_value (m : g ∈ span Fᵐᵒᵖ (range S.x)) : ∃ r, (g, r) ∈ S.values P := by
  obtain ⟨n, c, u, rfl⟩ := Submodule.mem_span_set'.1 m
  choose a e using fun i => (u i).2
  exact ⟨_, Fin n, inferInstance, a, (c · |>.unop), Prod.ext (by simp [e]) rfl⟩

theorem slight_of (w : P.R) (l : ‖w‖ ≤ ε) (h : ∀ g ∈ N, ∃ r, (g, r) ∈ S.values P ∧ w ∣ r) : S.Slight P ε N :=
  fun _ s => ⟨w, l, fun g m => let ⟨_, v, r, e⟩ := h g (s m); ⟨r, e ▸ v⟩⟩

theorem slight_one : S.Slight P 1 (span Fᵐᵒᵖ (range S.x)) := slight_of 1 norm_one.le fun _ m => (exists_value m).imp fun _ => (⟨·, one_dvd _⟩)

theorem slight_left (w : F) (h : N ⊆ span Fᵐᵒᵖ (range S.x)) : S.Slight P ‖w‖ ((S.x w * ·) '' N) := slight_of (P.e w) (by simp) <| forall_mem_image.2 fun _ m =>
  let ⟨r, v⟩ := exists_value (P := P) (h m); ⟨P.e w * r, by simpa using mul_values w 1 v, by simp⟩

theorem slight_right (w : F) (h : g ∈ span Fᵐᵒᵖ (range S.x)) : S.Slight P ‖w‖ {g * S.y w} := let ⟨r, v⟩ := exists_value (P := P) h
  slight_of (r * P.c w) (by grw [rank_mul_le_right, norm_hom]) fun _ (e : _ = _) => ⟨_, by simpa [e] using mul_values 1 w v, dvd_rfl⟩

namespace Slight

theorem mono (h : S.Slight P ε N) (l : ε ≤ δ) (s : M ⊆ N) : S.Slight P δ M := fun A a => (h A (a.trans s)).imp fun _ => .imp_left l.trans'

theorem poly (h : S.Slight P ε N) : N ⊆ span Fᵐᵒᵖ (range S.x) := fun g m => by
  obtain ⟨_, -, h⟩ := h {g} (by simpa)
  obtain ⟨_, _, _, a, b, e⟩ := h g (by simp)
  exact (Prod.mk.inj e).1 ▸ sum_mem fun i _ => Submodule.smul_mem _ (MulOpposite.op (b i)) (subset_span (mem_range_self (a i)))

theorem union (h : S.Slight P ε N) (k : S.Slight P δ M) : S.Slight P (ε + δ) (N ∪ M) := fun A s => by
  classical
  obtain ⟨⟨u, a, h⟩, v, b, k⟩ := And.intro (h (A.filter (· ∈ N)) (by simp +contextual [subset_def])) (k (A.filter (· ∈ M)) (by simp +contextual [subset_def]))
  obtain ⟨w, p, q, l⟩ := exists_gcd u v
  exact ⟨w, by linarith, fun g m => (s m).elim (fun i => let ⟨r, h⟩ := h g (by simp [*]); ⟨u * r, by rwa [← mul_assoc, p]⟩)
    fun i => let ⟨r, h⟩ := k g (by simp [*]); ⟨v * r, by rwa [← mul_assoc, q]⟩⟩

protected theorem span (h : S.Slight P ε N) : S.Slight P ε (span Fᵐᵒᵖ N) := fun A s => by
  obtain ⟨B, b, s⟩ := Submodule.subset_span_finite_of_subset_span s
  exact (h B b).imp fun w => .imp_right fun h g m => Submodule.span_induction h ⟨0, by rw [mul_zero]; exact zero_mem _⟩
    (fun _ _ _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [mul_add]; exact add_mem p q⟩) (fun t _ _ ⟨a, p⟩ => ⟨a * P.c t.unop, by simpa [mul_assoc] using mul_values 1 t.unop p⟩) (s m)

theorem mul (h : S.Slight P ε N) (a : F) : S.Slight P ε ((S.x a * ·) '' N) := fun A s => by
  classical
  obtain ⟨B, b, rfl⟩ := Finset.subset_set_image_iff.1 s
  obtain ⟨w, l, h⟩ := h B b
  exact ⟨P.e a * w, by grw [rank_mul_le_right, l], Finset.forall_mem_image.2 fun g m => (h g m).imp fun _ v => by simpa [mul_assoc] using mul_values a 1 v⟩

theorem copy (h : S.Slight P ε N) (γ : 𝔖) : S.Slight P ε ((γ • ·) '' N) := fun A s => by
  obtain ⟨f, sub⟩ := countable_iff_exists_subset_range.1 (A.countable_toSet.preimage (MulAction.injective γ))
  obtain ⟨_, ⟨θ, rfl⟩, u, -, e⟩ := S.swaps γ ∅ f countable_empty nofun
  obtain ⟨θ, rfl⟩ : IsUnit θ := by simpa [isUnit_iff_rank] using u
  refine (h.mul (emb L F θ)).span A fun _ m => ?_
  obtain ⟨g, k, rfl⟩ := s m
  obtain ⟨i, rfl⟩ := sub m
  convert Submodule.smul_mem _ (MulOpposite.op (emb L F θ⁻¹.1)) (subset_span (mem_image_of_mem (S.x (emb L F θ) * ·) k)) using 1
  rw [S.agree, e]; simp [mul_assoc, ← map_mul]

variable [Serves L F]

theorem corner (h : S.Slight P ε N) (p : F) : S.Slight P (ε * ‖p‖) (tens N {S.y p}) := fun A s => by
  classical
  rw [tens_eq, image2_singleton_right] at s
  obtain ⟨B, b, rfl⟩ := Finset.subset_set_image_iff.1 s
  obtain ⟨w, l, h⟩ := h B b
  choose r ι _ a b e using fun g : B => h g g.2
  obtain ⟨⟨T, n, fresh⟩, V, -, m, on⟩ := And.intro (P.fresh w) (lies_pi.2 fun i : Sigma ι => Nominal.lies (a i.1 i.2, b i.1 i.2)).exists_countable
  obtain ⟨γ, g, off, -, x, y⟩ := exists_place ((↑) : B → S.G) p (n.union m)
  refine (slight_of (N := (· * S.y (γ • p)) '' B) (P.c (γ • p) * w) ?_ (forall_mem_image.2 (Subtype.forall'.2 fun u => ?_))).copy g _ ?_
  · grw [(fresh _ (off.mono (by simp))).rank_mul, norm_hom, rank_smul, l, mul_comm]
  · refine ⟨w * r u * P.c (γ • p), by simpa using mul_values 1 (γ • p) ⟨_, _, _, _, e u⟩, r u, ?_⟩
    rw [mul_assoc _ w, ← (Prod.mk.inj (e u)).2]
    refine Commute.sum_left _ _ _ fun i _ => ?_
    have := lies_prod.1 (on.apply ⟨u, i⟩)
    exact (P.commute (off.apart this.1 (by simp [disjoint_left]))).symm.mul_left ((this.2.apart off (by simp +contextual [disjoint_left])).commute.map P.c)
  rw [Finset.coe_image, image_image]
  exact (image_congr fun u i => by rw [smul_mul', ← map_smul, y, hom_move, show g • u = _ from (congrFun x ⟨u, i⟩).trans (move_apply ..)]; rfl).ge

theorem times (h : S.Slight P ε N) : S.Slight P ε (tens N (span Fᵐᵒᵖ (range S.x))) := by
  classical
  refine Slight.mono (Slight.span fun A s => ?_) le_rfl (tens_subset_span subset_span le_rfl)
  rw [tens_eq, ← image_univ, image2_image_right] at s
  obtain ⟨B, D, b, -, s⟩ := Finset.subset_set_image₂ s
  obtain ⟨w, l, h⟩ := h B b
  choose r ι _ a b e using fun g : B => h g g.2
  obtain ⟨V, -, m, on⟩ := (lies_pi.2 fun i : Sigma ι => Nominal.lies (b i.1 i.2)).exists_countable
  obtain ⟨γ, g, off, -, x, y⟩ := exists_place ((↑) : B → S.G) ((↑) : D → F) m
  refine (slight_of (N := range fun u : B × D => u.1.1 * S.x (γ • u.2.1)) w l (forall_mem_range.2 fun (u, t) =>
    ⟨w * r u * P.e (γ • t.1), ⟨ι u, inferInstance, (a u · * γ • t.1), b u, ?_⟩, by simp [mul_assoc]⟩)).copy g _ fun _ k => ?_
  · have ap (i) : b u i ⫫ γ • t.1 := (on.apply ⟨u, i⟩).apart (off.apply t) disjoint_compl_right
    simp only [← Prod.mk.inj (e u), Finset.sum_mul, map_mul, fun i => (P.commute (ap i)).right_comm, fun i => (S.x.apart (S.y.apart (ap i)).symm).commute.right_comm]
  obtain ⟨u, i, t, j, rfl⟩ := Finset.mem_image₂.1 (s k)
  refine ⟨_, mem_range_self (⟨u, i⟩, ⟨t, j⟩), ?_⟩
  beta_reduce
  rw [smul_mul', ← map_smul, show g • u = _ from (congrFun x ⟨u, i⟩).trans (move_apply ..),
    show g • γ • t = _ from (congrFun y ⟨t, j⟩).trans (move_apply ..), hom_move]; rfl

end Slight

theorem eq_zero {a b : F} (h : S.x a * S.y b = 0) : P.e a * P.c b = 0 := by
  let f : L →ₗ[Lᵐᵒᵖ] F := ⟨⟨(a * emb L F ·), by simp [mul_add]⟩, by simp [mul_assoc]⟩
  obtain ⟨q, idem, ker⟩ := saturated_iff_img.1 (show Rk.Closed f.ker from fun _ z t m => show a * emb L F t = 0 from norm_le_zero_iff.1 <| le_of_forall_gt_imp_ge_of_dense fun ε p => by
    obtain ⟨e, l, (k : a * emb L F (t - t * e) = 0)⟩ := exists_of_Rk_lt (((Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 m)).trans z.le).trans_lt (ENNReal.ofReal_pos.2 p))
    rw [map_sub, mul_sub, sub_eq_zero] at k
    grw [k, rank_mul_le_right, OpHom.rank_map, rank_mul_le_right, l])
  have kill : a * emb L F q = 0 := ker.ge (Submodule.mem_span_singleton_self q)
  obtain ⟨w, reg⟩ := OpField.regular ((1 - emb L F q) * b)
  have id := IsIdempotentElem.map idem (emb L F)
  obtain ⟨t, rank, l⟩ := S.shadow {a} (emb L F q + (1 - emb L F q) * b * w * (1 - emb L F q))
  have zero : S.x a * S.y (emb L F q) = 0 := by rw [← S.agree, ← map_mul, kill, map_zero]
  rw [← (mem_img_idem idem).1 (ker.le (show a * emb L F t = 0 by simpa [mul_add, ← mul_assoc, mul_sub, zero, h] using l)),
    rank_add_of_blocks id.eq (by simp [← mul_assoc, id.mul_one_sub_self]) id.eq (by simp [mul_assoc, id.one_sub_mul_self]), OpHom.rank_map] at rank
  have : (1 - emb L F q) * b * w * (1 - emb L F q) = 0 := norm_le_zero_iff.1 (by linarith [rank_mul_le_left q t])
  rw [← mul_assoc, this, zero_mul, one_sub_mul, eq_comm, sub_eq_zero] at reg
  rw [reg, map_mul, ← P.same, ← mul_assoc, ← map_mul, kill]; simp

theorem value_unique (m : (g, r) ∈ S.values P) (m' : (g, r') ∈ S.values P) : r = r' := by
  classical
  obtain ⟨ι, _, a, b, e⟩ := (S.values P).sub_mem m m'
  rw [Prod.mk_sub_mk, sub_self, Prod.mk.injEq] at e
  rw [← sub_eq_zero, ← e.2]
  cases isEmpty_or_nonempty ι; simp
  obtain ⟨E, mul, one, -⟩ := exists_matrix_units (R := L) ι
  obtain ⟨γ, ap⟩ := exists_apart_copy E a
  replace ap (i j l) : Commute (emb L F (γ • E i j)) (a l) := ((emb L F).apart (((ap.apply i).apply j).symm.apply l).symm).commute
  have key {R : Type} [Ring R] (x y : F →+* R) (same : ∀ t, x (emb L F t) = y (emb L F t)) (o) :
      x (∑ i, a i * emb L F (γ • E o i)) * y (∑ i, emb L F (γ • E i o) * b i) = x (emb L F (γ • E o o)) * ∑ i, x (a i) * y (b i) := by
    rw [map_sum, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul y, ← same, ← mul_assoc, ← map_mul x, (ap ..).eq]
    simp only [mul_assoc (a i), ← map_mul (emb L F), ← smul_mul', mul]
    exact (Fintype.sum_eq_single i fun j h => by simp [h.symm]).trans (by simp)
  rw [← one_mul (Finset.sum ..), show (1 : P.R) = P.e (emb L F (γ • ∑ i, E i i)) by simp [one], Finset.smul_sum, map_sum, map_sum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun o _ => key _ _ P.same o ▸ eq_zero (S := S) ((key S.x.toRingHom S.y.toRingHom S.agree o).trans (by simp [e.1]))

variable [Serves L F] {A : Set F}

theorem le_Rk (thick : IsThick L P.e P.c δ C μ A) (pos : 0 < μ) (h : S.Slight P ε N) (w : F) {B} (under : Under L 0 A B) :
    .ofReal ((1 - δ - ε - ‖w‖) * μ) ≤ Rk (span Fᵐᵒᵖ (S.x '' B)) (span Fᵐᵒᵖ N ⊔ ideal F (S.x w)) := by
  obtain ⟨⟨n, p, idem, rank, -, z, m, fills⟩, d, o, unit, null, under⟩ := And.intro thick under
  obtain rfl := norm_le_zero_iff.1 null
  obtain ⟨u, reg⟩ := OpField.regular w
  have p0 : 0 < ‖p‖ := pos_of_mul_pos_right (rank ▸ one_pos) n.cast_nonneg
  have map {A a} (m : a ∈ span Lᵐᵒᵖ A) : S.x a ∈ span Fᵐᵒᵖ (S.x '' A) := map_mem_span (emb L F).toRingHom S.x.toRingHom.toAddMonoidHom (by simp [S.agree]) m
  let f := lmul F (S.x (1 - w * u))
  refine le_trans (b := Rk (span Fᵐᵒᵖ (S.x '' (((1 - w * u) * d * ·) '' A))) (span Fᵐᵒᵖ (f '' N))) (le_of_not_gt fun l => ?_) ((Rk.map_le f ..).trans' (Rk.mono
    (span_le.2 (forall_mem_image.2 (forall_mem_image.2 fun a i => let ⟨b, i, e⟩ := under a i; ⟨_, map i, by rw [← sub_eq_zero.1 (zero_dvd_iff.1 e), mul_assoc, map_mul _ (1 - _)]; rfl⟩)))
    (by rw [Submodule.map_sup, Submodule.map_span]; exact sup_le le_rfl (by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; simp [f, ← mul_assoc, ← map_mul, sub_mul, reg]))))
  obtain ⟨r, r0, l, small⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  obtain ⟨s, lt, small⟩ := exists_between ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg r0).1 small)
  obtain ⟨-, o, null, l⟩ := close_corner (δ := 0) ⟨r0, 0, by simp, (Rk.anti_right le_sup_left).trans l.le⟩ (IsIdempotentElem.map idem (emb L F))
  obtain rfl : o = 0 := by simpa using null
  have mem := map (left_mem_tens m fun _ => mem_image_of_mem ((1 - w * u) * d * ·))
  rw [image_tens, image_singleton, S.agree] at mem
  obtain ⟨a, low, i⟩ := exists_of_Rk_lt (r := ‖p‖ * s) (((Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 mem)).trans l).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 (by rw [OpHom.rank_map]; gcongr)))
  rw [sup_eq_left.2 (by rintro _ ⟨_, rfl⟩; simp)] at i
  obtain ⟨v, le, h⟩ := ((h.mul (1 - w * u)).corner (emb L F p)).span {_} (Finset.singleton_subset_set_iff.2 i)
  obtain ⟨t, h⟩ := h _ (Finset.mem_singleton_self _)
  replace h := value_unique (mem_values (S := S) (P := P) (ev ((1 - w * u) * d) * z) (1 - a)) (by rwa [map_sub S.y, map_one, mul_one_sub])
  obtain ⟨b, e⟩ := Blur.ModuleRanks.Models.dvd_of_span m
  have : ‖ev (w * u * d) * z‖ ≤ ‖w‖ * ‖p‖ := by
    grw [e, ← mul_assoc, rank_mul_le_left, (evenEmbedding_apart_oddEmbedding ..).rank_mul, norm_hom, norm_hom, OpHom.rank_map, rank_mul_le_left, rank_mul_le_left]
  replace fills := sub_le_iff_le_add.1 (fills (1 - a))
  grw [← rank_unit_mul ((unit.map ev).map P.e), show P.e (ev d) * (P.e z * P.c (1 - a)) = v * t + P.e (ev (w * u * d) * z) * P.c (1 - a) by
      rw [← h]; simp only [map_mul, map_sub, map_one]; noncomm_ring,
    norm_add_le, rank_mul_le_left v, le, rank_mul_le_left (P.e _), norm_hom P.e, this, OpHom.rank_map,
    show 1 - ‖1 - a‖ ≤ ‖p‖ * s by linarith [norm_sub_norm_le 1 a, norm_one (α := F)], mul_div_assoc] at fills
  nlinarith [(div_lt_iff₀ pos).2 small]

end Amalgam
end FormsAsCovers.Summit.Diagonal.True
