import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.EffectiveSpans
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.ConcaveDivisors
import Gln.GaussianModel.FormsAsCovers.Period.Summands
import Gln.GaussianModel.FormsAsCovers.Period.Local.DisjointFibres

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves Filter Grand.Limit
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (Inside IsFinite Small on)

variable {P : Type} [Divisors P] {Ω : Set P} {Z u H : P → ℝ} {d : ℕ} [NeZero d]

theorem eventually_theories_of_rich {p : Sheaves P → Prop} (h : ∀ᶠ T in (whole P).rich, p T) : ∀ᶠ T in theories P d, p T := h.filter_mono inf_le_left

theorem eventually_theories {p : Sheaves P → Prop} : (∀ᶠ T in theories P d, p T) ↔ ∀ᶠ T in (whole P).rich, IsTrue d T → p T := eventually_inf_principal

theorem eventually_true : ∀ᶠ T in theories P d, IsTrue d T := eventually_theories.2 (.of_forall fun _ => id)

theorem eventually_summands : ∀ᶠ T in theories P d, ∃ ρ, Period.HasSummands T ρ := eventually_true.mono (by
  rintro _ ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact Period.exists_hasSummands ..)

variable (Ω Z) in
structure IsNode : Prop where
  out : ∃ u ∈ units P, ∃ v ∈ units P, Z = (u ⊔ 0) ⊓ (v ⊔ 0)
  mem (p) : 0 < Z p → p ∈ Ω

theorem unit_convex (m : u ∈ units P) : u ∈ (whole P).Convex := Divisors.unit_mem m

namespace IsNode
variable (h : IsNode Ω Z)
include h

theorem nonneg : 0 ≤ Z := by obtain ⟨_, _, _, _, rfl⟩ := h.1; exact le_inf le_sup_right le_sup_right

theorem exists_poles : ∃ K ∈ (whole P).Convex, K - Z ∈ (whole P).Convex ∧ K ⊓ Z = 0 := by
  obtain ⟨u, a, v, b, rfl⟩ := h.1
  have c := (whole P).sup_mem (unit_convex (neg_mem a)) (unit_convex (neg_mem b))
  refine ⟨_, (whole P).sup_mem c (zero_mem _), Set.mem_of_eq_of_mem ?_ c, ?_⟩ <;> ext p <;>
    simp only [Pi.sub_apply, Pi.inf_apply, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply] <;> grind

theorem div : Z ∈ (whole P).Div := let ⟨_, a, b, _⟩ := h.exists_poles; by simpa using sub_mem (Tests.Space.mem_div a) (Tests.Space.mem_div b)

theorem hasAngles : ∀ᶠ T in theories P d, T.HasAngles Z := by
  have k {u} (m : u ∈ units P) := ((whole P).eventually_nef (unit_convex (neg_mem m))).and
    (((whole P).eventually_nef ((whole P).sup_mem (unit_convex (neg_mem m)) (zero_mem _))).and ((whole P).eventually_nef (unit_convex m)))
  have div := h.div
  obtain ⟨u, a, v, b, rfl⟩ := h.1
  rw [eventually_theories]
  filter_upwards [k a, k b, Tests.Space.eventually_div div] with T a b m
  rintro ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  exact Cox.IsLeg.hasAngles a b m

theorem isFinite : ∀ᶠ T in theories P d, IsFinite (whole P) T Ω (T.LiesOn Z) (Infinity.True.Finite.const d 0) := by
  obtain ⟨K, a, b, z⟩ := h.exists_poles
  rw [eventually_theories]
  filter_upwards [(whole P).eventually_nef a, (whole P).eventually_nef b] with T x y
  rintro ⟨_, _, Y, F, H, R, _, _, _, rfl⟩
  clear a b
  obtain ⟨⟨k, a, rfl⟩, g, b, e⟩ := And.intro x y
  obtain rfl : Z = (F.cox H).ord (k - g) := by rw [map_sub]; exact eq_sub_of_add_eq' (add_eq_of_eq_sub e)
  have := (Infinity.True.Finite.isClosed_nil (R := R) (F.cox H) (g := k - g) a (by simpa using b) z).isFinite
    (Infinity.True.Finite.isSharp_nil F (whole P) h.nonneg h.mem) (F.regular H)
  convert this using 2 with M
  conv_lhs => rw [← Cox.isoClass_out M]
  exact (F.cox H).liesOn_ord h.nonneg

end IsNode

variable (Ω Z d) in
structure Inner where
  S : Sheaves P
  V : Submodule ℝ (P → ℝ)
  T : Sheaves Ω
  ι : T.Ob → S.Ob
  inside : Inside (S.LiesOn Z) V ι
  const : T.C = Infinity.True.Finite.const d 0
  mem : Z ∈ V
  nonneg : 0 ≤ Z
  angles : T.HasAngles (on Ω Z)

variable (P) in
def spaces : Filter (Submodule ℝ (P → ℝ)) := countableGenerate ((fun u => {V | u ∈ V}) '' (whole P).Div)

variable (Ω Z d) in
def inner : Filter (Inner Ω Z d) := (theories P d).comap Inner.S ⊓ ((space Ω).rich.comap Inner.T ⊓ (spaces P).comap Inner.V)

instance : CountableInterFilter (inner Ω Z d) := by unfold inner spaces; infer_instance

theorem inner_whole {p : Sheaves P → Prop} (h : ∀ᶠ T in theories P d, p T) : ∀ᶠ I in inner Ω Z d, p I.S := (h.comap _).filter_mono inf_le_left

theorem eventually_inner_of_rich {p : Sheaves Ω → Prop} (h : ∀ᶠ T in (space Ω).rich, p T) : ∀ᶠ I in inner Ω Z d, p I.T := (h.comap _).filter_mono (inf_le_right.trans inf_le_left)

theorem inner_mem (m : u ∈ (whole P).Div) : ∀ᶠ I in inner Ω Z d, u ∈ I.V :=
  have h : ∀ᶠ V in spaces P, u ∈ V := CountableGenerateSets.basic (Set.mem_image_of_mem (fun u => {V : Submodule ℝ (P → ℝ) | u ∈ V}) m)
  (h.comap _).filter_mono (inf_le_right.trans inf_le_right)

theorem IsNode.exists_inner (node : IsNode Ω Z) {p : Inner Ω Z d → Prop} (h : ∀ᶠ I in inner Ω Z d, p I) (cH : IsConvex H) :
    ∀ᶠ S in theories P d, ∀ R > (0 : ℝ), R • S.H - H ∈ S.Nef → ∃ I, I.S = S ∧ (2 * R) • I.T.H - on Ω H ∈ I.T.Nef ∧ p I := by
  obtain ⟨_, ⟨x, hx, lx⟩, _, k, l⟩ := mem_inf_iff_superset.1 h
  obtain ⟨_, ⟨y, hy, ly⟩, _, ⟨z, hz, lz⟩, l'⟩ := mem_inf_iff_superset.1 k
  obtain ⟨t, sub, few, hy⟩ := Tests.Space.exists_countable_of_eventually_rich (Q := (· ∈ y)) hy
  obtain ⟨s, div, count, hz⟩ : ∃ s ⊆ ((whole P).Div : Set (P → ℝ)), s.Countable ∧ ∀ V : Submodule ℝ _, s ⊆ V → V ∈ z := by
    obtain ⟨S, a, b, c⟩ := mem_countableGenerate_iff.1 hz
    choose! f m e using a
    exact ⟨f '' S, Set.image_subset_iff.2 m, b.image f, fun V l => c fun A k => e k ▸ l ⟨A, k, rfl⟩⟩
  choose! f cf ef using fun v (m : v ∈ t) => sub m
  obtain ⟨G, cG, dom⟩ := Tests.exists_dominates (few.image f) (Set.forall_mem_image.2 cf)
  choose! c pos dom using dom
  let A := insert G (insert H (f '' t))
  have cA : A.Countable := ((few.image f).insert _).insert _
  have all : ∀ v ∈ A, IsConvex v := Set.forall_mem_insert.2 ⟨cG, Set.forall_mem_insert.2 ⟨cH, Set.forall_mem_image.2 cf⟩⟩
  obtain ⟨W, dW, cW, le, tame⟩ := Infinity.True.Finite.exists_tame Ω ((count.insert Z).union cA)
    (Set.union_subset (Set.insert_subset node.div div) fun v m => Tests.Space.mem_div (all v m))
  replace le := le.trans (Submodule.subset_span (R := ℝ))
  filter_upwards [hx, node.isFinite, node.hasAngles, eventually_theories_of_rich ((eventually_countable_ball cW).2 fun _ m => Tests.Space.eventually_div (dW m)),
    eventually_theories_of_rich ((eventually_countable_ball cA).2 fun v m => (whole P).eventually_nef (all v m)),
    eventually_theories_of_rich ((eventually_countable_ball (few.image f)).2 fun v m => (whole P).eventually_nef (dom v m)), eventually_theories_of_rich (Tests.Space.eventually_absorbs (Y := whole P) cG)]
    with S hx fin angles inS nef dom ⟨R', one, big⟩ R pR big'
  have nG := S.Nef.smul_mem (r := (2 * R')⁻¹) (by positivity) (nef G (.inl rfl))
  have nH := S.Nef.smul_mem (r := (2 * R)⁻¹) (by positivity) (nef H (.inr (.inl rfl)))
  have mG := Submodule.smul_mem _ (2 * R')⁻¹ (le (.inr (.inl rfl)))
  let m : Small (whole P) S Ω (S.LiesOn Z) _ := ⟨_, _, fin, Submodule.span_le.2 dW, tame, Submodule.span_le.2 inS,
    add_mem mG (Submodule.smul_mem _ _ (le (.inr (.inr (.inl rfl))))), add_mem nG nH, by
      convert add_mem (S.Nef.smul_mem (r := (2 * R')⁻¹) (by positivity) big) (S.Nef.smul_mem (r := (2 * R)⁻¹) (by positivity) big') using 1
      match_scalars <;> field_simp; norm_num⟩
  have mZ : Z ∈ m.V := le (.inl (.inl rfl))
  refine ⟨⟨S, _, m.sheaves, _, m.inside, rfl, mZ, node.nonneg, m.inside.hasAngles mZ node.nonneg (fun _ => id) angles⟩, rfl, ?_,
    l ⟨lx hx, l' ⟨ly (hy _ fun v k => ?_), lz (hz _ fun _ k => le (.inl (.inr k)))⟩⟩⟩
  · refine ⟨_, m.cone.smul_mem (r := 2 * R) (by positivity) ⟨mG, nG, 1, by simpa [m] using nH⟩, ?_⟩
    ext q; change 2 * R * ((2 * R')⁻¹ * G q) = 2 * R * ((2 * R')⁻¹ * G q + (2 * R)⁻¹ * H q) - H q; field_simp; ring
  have i := Set.mem_image_of_mem f k
  have := pos _ i
  refine ⟨f v, ⟨le (.inr (.inr (.inr i))), nef _ (.inr (.inr i)), c (f v) * (2 * R'), ?_⟩, (ef v k).symm⟩
  convert add_mem (dom _ i) (S.Nef.smul_mem (r := c (f v) * (2 * R')) (by positivity) nH) using 1
  simp only [m]; match_scalars <;> field_simp

theorem IsNode.of_inner (node : IsNode Ω Z) {p : Sheaves P → Prop} (h : ∀ᶠ I in inner Ω Z d, p I.S) : ∀ᶠ S in theories P d, p S :=
  (node.exists_inner h (whole P).Convex.zero_mem).mono fun S h => let ⟨_, e, _, k⟩ := h 1 one_pos (by simpa using S.nef); e ▸ k

namespace Inner
variable (I : Inner Ω Z d) {a : ℝ} {t : I.S.Ob → ℝ}

theorem liesOn (M) : I.T.LiesOn (on Ω Z) M := (I.inside.liesOn I.mem I.nonneg).2 (I.inside.mem M)

theorem forall_iff {p : I.S.Ob → Prop} : (∀ M, I.S.LiesOn Z M → p M) ↔ ∀ M, p (I.ι M) := by simp [I.inside.range]

theorem additive_iff : I.T.Additive (I.T.LiesOn (on Ω Z)) (t ∘ I.ι) ↔ I.S.Additive (I.S.LiesOn Z) t := by
  refine ⟨fun h => ?_, fun h _ _ _ e _ _ _ => h (I.inside.ext.2 e) (I.inside.mem _) (I.inside.mem _) (I.inside.mem _)⟩
  simp only [Objects.Additive, I.inside.range]
  rintro _ _ _ e ⟨A, rfl⟩ ⟨B, rfl⟩ ⟨C, rfl⟩
  exact h (I.inside.ext.1 e) (I.liesOn _) (I.liesOn _) (I.liesOn _)

theorem isTest_iff : I.T.IsTest (I.T.LiesOn (on Ω Z)) a (t ∘ I.ι) ↔ I.S.IsTest (I.S.LiesOn Z) a t :=
  ⟨fun h => ⟨I.additive_iff.1 h.1, h.2, fun m => by obtain ⟨M, rfl⟩ := I.inside.range.1 m; exact I.inside.mass M ▸ h.le (I.liesOn M)⟩,
    (I.inside.isTest · fun M _ => I.inside.mem M)⟩

def extend (s : I.T.Ob → ℝ) : I.S.Ob → ℝ := Function.extend I.ι s 0

@[simp] theorem extend_apply (s M) : I.extend s (I.ι M) = s M := I.inside.injective.extend_apply ..

@[simp] theorem extend_comp (s) : I.extend s ∘ I.ι = s := funext (I.extend_apply s)

end Inner
end FormsAsCovers.Summit.Fibres
